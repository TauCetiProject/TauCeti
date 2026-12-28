/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Sampling
import TauCeti.Analysis.SierpinskiGasket.PoissonEquation

/-!
# Sampled right-hand sides for Poisson's equation on the Sierpiński gasket

Let `L_m` be the Laplacian of the level-`m` network of the gasket and `μ` the self-similar
probability measure with weights `1/3`. The solution of `Δf = φ` with zero corner values solves, at
every level `m`, the system `-(L_m f)(x) = ∫ ψ_x φ dμ` at the vertices `x` of level `m` other than
the corners, where `ψ_x` is the piecewise harmonic tent function of level `m` at `x`. Since
`∫ ψ_x dμ = (2/3) 3^(-m)`, one may be tempted to replace the integral by the sample
`(2/3) 3^(-m) φ(x)`, that is, to solve `-(3/2) 3^m (L_m g)(x) = φ(x)` (`IsSampledSolution`). This
file computes both solutions for one right-hand side `φ`. The solutions of the sampled systems of
different levels `m, n ≥ 1` are not restrictions of one function, so that the integrals cannot be
replaced.

Let `qᵢ` be the midpoint of the side opposite the corner `pᵢ` (`sideMidpoint`), and let `φ` be the
tent function of level `1` at one of them, `qⱼ`: it is `1` at `qⱼ`, `0` at the other vertices of
level `1`, and harmonic on each cell of level `1`.

* The integrals of the products of the tent functions of level `1` are `14/135` on the diagonal and
  `4/135` off it (`integral_tentFunction_mul_tentFunction`). The solutions with zero corner values
  of the systems with integrated right-hand side have the same value `-1/45` at `qⱼ` at every level
  `m ≥ 1` (`apply_sideMidpoint_of_levelNetwork_laplacian_mulVec_eq_neg_integral`). This is also the
  value of the solution of `Δf = φ` (`apply_sideMidpoint_of_isLaplacianOn`), which solves all these
  systems.
* The sampled system of level `m ≥ 1` has a solution (`exists_isSampledSolution`), and its value at
  `qⱼ` is `-1/45 - (4/45) 5^(-m)` (`IsSampledSolution.apply_sideMidpoint`). For `m = 1, 2, 3, 4`
  this is `-1/25`, `-29/1125`, `-43/1875` and `-629/28125`
  (`IsSampledSolution.apply_sideMidpoint_values`). No two levels `m, n ≥ 1` give the same value
  (`IsSampledSolution.apply_sideMidpoint_ne`).
* At `qⱼ`, where `φ` is `1`, the scaled integral `(3/2) 3^m ∫ ψ φ dμ` is `1 - (8/9) (3/5)^m`
  for `m ≥ 1` (`mul_integral_tentFunction_sideMidpoint`): the two right-hand sides differ at
  every level `m ≥ 1`, by an amount that tends to `0`.

Everything is read off from the comparison of the two systems for piecewise harmonic right-hand
sides (`IsLaplacianOn.eqOn_sub_smul_of_sampled`) and the inverse of the level-`1` system
(`apply_sideMidpoint_eq`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.1 and Theorem 5.8 (2), for the level systems with integrated
  right-hand side.
-/

public section

noncomputable section

namespace TauCeti.Examples.SierpinskiGasketSampledRightHandSide

open TauCeti SierpinskiGasket Finset MeasureTheory
open scoped Matrix

/-! ### The vertices of level `1` -/

/-- The midpoint `qᵢ` of the side opposite the corner `pᵢ`. -/
abbrev sideMidpoint (i : Fin 3) : Plane := midpoint ℝ (corner (i + 1)) (corner (i + 2))

/-- The midpoints of the sides are vertices of level `1`. -/
theorem sideMidpoint_mem_vertices (i : Fin 3) : sideMidpoint i ∈ vertices 1 := by
  simpa using wordMap_midpoint_mem_vertices_succ (m := 0) Fin.elim0 i

/-- The midpoints of the sides are not corners. -/
theorem sideMidpoint_notMem_vertices_zero (i : Fin 3) : sideMidpoint i ∉ vertices 0 := by
  simpa using wordMap_midpoint_notMem_vertices (m := 0) Fin.elim0 i

/-- The midpoints of the three sides are different. -/
theorem sideMidpoint_injective : Function.Injective sideMidpoint := fun i j hij ↦
  congrArg Prod.snd (wordMap_midpoint_injective 0 (a₁ := (Fin.elim0, i)) (a₂ := (Fin.elim0, j))
    (by simpa using hij))

/-- The corner `Fₐ(pⱼ)` of a cell of level `1` is `pₐ` for `j = a`, and otherwise the midpoint of
the side opposite the third corner, whose index is `2 * (a + j)` in `Fin 3`. -/
theorem cellMap_corner_eq (a j : Fin 3) :
    cellMap a (corner j) = if j = a then corner a else sideMidpoint (2 * (a + j)) := by
  have h (x y : Plane) := midpoint_comm (R := ℝ) x y
  fin_cases a <;> fin_cases j <;> simp only [cellMap_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Fin.reduceAdd, Fin.reduceMul, one_ne_zero,
    zero_ne_one, ite_true, ite_false, midpoint_self, sideMidpoint] <;> exact h _ _

/-- The indicator of `qᵢ` at the corners of the cells of level `1`. -/
private theorem single_sideMidpoint_cellMap_corner (i a j : Fin 3) :
    (Pi.single (sideMidpoint i) 1 : Plane → ℝ) (cellMap a (corner j)) =
      if j ≠ a ∧ 2 * (a + j) = i then 1 else 0 := by
  rw [cellMap_corner_eq, Pi.single_apply]
  by_cases h : j = a
  · simp only [h, ite_true, ne_eq, not_true_eq_false, false_and, ite_false]
    exact ite_eq_right fun h' : corner a = sideMidpoint i ↦
      sideMidpoint_notMem_vertices_zero i (h' ▸ corner_mem_vertices 0 a)
  · simp [h, sideMidpoint_injective.eq_iff]

/-- The Laplacian of the level-`1` network at the midpoint of a side. -/
theorem levelNetwork_one_laplacian_mulVec_sideMidpoint (f : Plane → ℝ) (i : Fin 3) :
    ((levelNetwork 1).laplacian *ᵥ fun y ↦ f y) ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩ =
      5 / 3 * (5 * f (sideMidpoint i) - ∑ j, f (sideMidpoint j) - ∑ j, f (corner j) +
        f (corner i)) := by
  have hf (a j : Fin 3) : f (cellMap a (corner j)) =
      if j = a then f (corner a) else f (sideMidpoint (2 * (a + j))) := by
    rw [cellMap_corner_eq, apply_ite f]
  rw [← energyForm_single_left_of_mem, energyForm_succ]
  simp only [energyForm_zero, Function.comp_apply, hf, single_sideMidpoint_cellMap_corner]
  generalize sideMidpoint = q
  generalize corner = p
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- **The inverse of the level-`1` system.** A function vanishing at the corners is determined at
the midpoints of the sides by its level-`1` Laplacian there. -/
theorem apply_sideMidpoint_eq {f : Plane → ℝ} (hf : ∀ i, f (corner i) = 0) (i : Fin 3) :
    f (sideMidpoint i) = 3 / 50 *
      (2 * ((levelNetwork 1).laplacian *ᵥ fun y ↦ f y)
          ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩ +
        ∑ j, ((levelNetwork 1).laplacian *ᵥ fun y ↦ f y)
          ⟨sideMidpoint j, sideMidpoint_mem_vertices j⟩) := by
  simp only [levelNetwork_one_laplacian_mulVec_sideMidpoint, hf, sum_const_zero, Fin.sum_univ_three]
  ring

/-! ### Sampled right-hand sides -/

/-- `g` vanishes at the corners and solves the level-`m` system of `Δf = φ` whose right-hand side
is obtained by sampling: `-(3/2) 3^m (L_m g)(x) = φ(x)` at every vertex `x` of level `m` other than
the corners. The left-hand side is the scaled level Laplacian of `IsLaplacianOn`. -/
def IsSampledSolution (m : ℕ) (φ g : Plane → ℝ) : Prop :=
  (∀ i, g (corner i) = 0) ∧ ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
    -(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x = φ x

/-- The defining property of `IsSampledSolution`. -/
theorem isSampledSolution_iff {m : ℕ} {φ g : Plane → ℝ} :
    IsSampledSolution m φ g ↔ (∀ i, g (corner i) = 0) ∧
      ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
        -(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x = φ x :=
  Iff.rfl

/-- The sampled systems are solvable for every right-hand side. -/
theorem exists_isSampledSolution (m : ℕ) (φ : Plane → ℝ) : ∃ g, IsSampledSolution m φ g := by
  classical
  obtain ⟨g, ⟨hg₀, hg⟩, -⟩ := existsUnique_levelNetwork_laplacian_mulVec_eq m 0
    fun x ↦ -(3 / 2 * 3 ^ m : ℝ)⁻¹ * φ x
  refine ⟨Function.extend Subtype.val g 0, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Subtype.val_injective.extend_apply g 0 ⟨corner i, corner_mem_vertices m i⟩]
    exact hg₀ _ (corner_mem_vertices 0 i)
  · simp only [Subtype.val_injective.extend_apply, hg x hx]
    field_simp

/-! ### The tent function of the midpoint of a side as right-hand side -/

variable {i j : Fin 3} {m n : ℕ} {g g₁ g₂ : Plane → ℝ}

/-- The values at the midpoints of the sides of the tent function of level `1` at `qⱼ`. -/
theorem tentFunction_sideMidpoint_sideMidpoint (i j : Fin 3) :
    tentFunction 1 (sideMidpoint j) (sideMidpoint i) = if i = j then 1 else 0 := by
  rw [eqOn_tentFunction 1 _ (sideMidpoint_mem_vertices i), Pi.single_apply]
  simp only [sideMidpoint_injective.eq_iff]

/-- The level-`1` Laplacian at the midpoints of the sides of the tent function of level `1` at
`qⱼ`. -/
theorem levelNetwork_one_laplacian_mulVec_tentFunction (i j : Fin 3) :
    ((levelNetwork 1).laplacian *ᵥ fun y ↦ tentFunction 1 (sideMidpoint j) y)
      ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩ = if i = j then 20 / 3 else -5 / 3 := by
  simp only [levelNetwork_one_laplacian_mulVec_sideMidpoint,
    tentFunction_apply_corner (sideMidpoint_notMem_vertices_zero j),
    tentFunction_sideMidpoint_sideMidpoint, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> norm_num

section Integral

variable {K : Set Plane} {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- **The integrals of the products of the tent functions of level `1`** at the midpoints of the
sides are `14/135` on the diagonal and `4/135` off it. -/
theorem integral_tentFunction_mul_tentFunction (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (i j : Fin 3) :
    ∫ y, tentFunction 1 (sideMidpoint i) y * tentFunction 1 (sideMidpoint j) y ∂μ =
      if i = j then 14 / 135 else 4 / 135 := by
  rw [(followsRuleFrom_tentFunction 1 (sideMidpoint j)).integral_tentFunction_mul hK hμ
    (continuousOn_tentFunction hK 1 _) ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩
    (sideMidpoint_notMem_vertices_zero i), levelNetwork_one_laplacian_mulVec_tentFunction,
    tentFunction_sideMidpoint_sideMidpoint]
  split_ifs <;> norm_num

/-- **The scaled integral at `qⱼ`.** For the tent function `φ` of level `1` at `qⱼ`, for which
`φ(qⱼ) = 1`, the scaled integral `(3/2) 3^m ∫ ψ φ dμ` against the tent function `ψ` of level `m ≥ 1`
at `qⱼ` is `1 - (8/9) (3/5)^m`, so it differs from the sample by `(8/15) (3/5)^(m-1)`. -/
theorem mul_integral_tentFunction_sideMidpoint (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hm : 1 ≤ m) (j : Fin 3) :
    3 / 2 * 3 ^ m *
        ∫ y, tentFunction m (sideMidpoint j) y * tentFunction 1 (sideMidpoint j) y ∂μ =
      1 - 8 / 9 * (3 / 5) ^ m := by
  have hr := followsRuleFrom_tentFunction 1 (sideMidpoint j)
  have hq := monotone_vertices hm (sideMidpoint_mem_vertices j)
  -- The Laplacian of `φ` at `qⱼ` is the same at every level from `1` on.
  have hL : ((levelNetwork m).laplacian *ᵥ fun y ↦ tentFunction 1 (sideMidpoint j) y)
      ⟨sideMidpoint j, hq⟩ = 20 / 3 := by
    rw [← energyForm_single_left_of_mem hq, hr.energyForm_eq hm,
      energyForm_single_left_of_mem (sideMidpoint_mem_vertices j),
      levelNetwork_one_laplacian_mulVec_tentFunction, ite_eq_left rfl]
  rw [(hr.mono hm).integral_tentFunction_mul hK hμ (continuousOn_tentFunction hK 1 _)
    ⟨sideMidpoint j, hq⟩ (sideMidpoint_notMem_vertices_zero j), hL,
    tentFunction_self (sideMidpoint_mem_vertices j), div_pow]
  field_simp
  ring

/-- **The solutions of the integrated systems at `qⱼ`.** Let `φ` be the tent function of level `1`
at `qⱼ`. If `g` vanishes at the corners and solves the system `-(L_m g)(x) = ∫ ψ_x φ dμ` of one
level `m ≥ 1`, then `g` has the value `-1/45` at `qⱼ`, whatever `m` is. -/
theorem apply_sideMidpoint_of_levelNetwork_laplacian_mulVec_eq_neg_integral
    (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hm : 1 ≤ m)
    (hg : ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x =
        -∫ y, tentFunction m x y * tentFunction 1 (sideMidpoint j) y ∂μ)
    (hg₀ : ∀ i, g (corner i) = 0) : g (sideMidpoint j) = -1 / 45 := by
  -- By consistency `g` also solves the system of level `1`, whose integrals are known.
  have h (i : Fin 3) := (levelNetwork_laplacian_mulVec_eq_neg_integral_of_le hK (hK.ae_mem hμ)
    (hK.integrable_of_continuousOn hμ (continuousOn_tentFunction hK 1 (sideMidpoint j))) hm hg
    ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩ (sideMidpoint_notMem_vertices_zero i)).trans
      (congrArg _ (integral_tentFunction_mul_tentFunction hK hμ i j))
  rw [apply_sideMidpoint_eq hg₀]
  simp only [h, Fin.sum_univ_three]
  fin_cases j <;> norm_num

end Integral

/-- **The solution of Poisson's equation at `qⱼ`.** The solution of `Δg = φ` with zero corner
values, for `φ` the tent function of level `1` at `qⱼ`, has the value `-1/45` at `qⱼ`. -/
theorem apply_sideMidpoint_of_isLaplacianOn {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    (hg : IsLaplacianOn K g (tentFunction 1 (sideMidpoint j))) (hg₀ : ∀ i, g (corner i) = 0) :
    g (sideMidpoint j) = -1 / 45 := by
  obtain ⟨μ, ⟨hμ, hμs⟩, -⟩ := hK.existsUnique_isSelfSimilarMeasure (p := fun _ ↦ 3⁻¹)
    (by simp [ENNReal.mul_inv_cancel])
  exact apply_sideMidpoint_of_levelNetwork_laplacian_mulVec_eq_neg_integral hK hμs le_rfl
    (hg.levelNetwork_laplacian_mulVec_eq_neg_integral hK hμs) hg₀

namespace IsSampledSolution

/-- **The solution of the sampled system at `qⱼ`.** For the tent function of level `1` at `qⱼ` as
right-hand side, the solution of the sampled system of level `m ≥ 1` has the value
`-1/45 - (4/45) 5^(-m)` at `qⱼ`. -/
theorem apply_sideMidpoint (hm : 1 ≤ m)
    (hg : IsSampledSolution m (tentFunction 1 (sideMidpoint j)) g) :
    g (sideMidpoint j) = -1 / 45 - 4 / 45 * (5 ^ m : ℝ)⁻¹ := by
  obtain ⟨K, hK, -⟩ := sierpinskiIFS.existsUnique_isAttractor
  obtain ⟨f, hf, hf₀⟩ := exists_isLaplacianOn hK (continuousOn_tentFunction hK 1 (sideMidpoint j)) 0
  -- The right-hand side vanishes at the corners, so the harmonic correction is `0`.
  have h := hf.eqOn_sub_smul_of_sampled (h := fun _ ↦ 0) hK
    ((followsRuleFrom_tentFunction 1 _).mono hm)
    (isHarmonic_def.1 (isHarmonic_const 0) m) (fun x hx ↦ by
      obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx
      exact (tentFunction_apply_corner (sideMidpoint_notMem_vertices_zero j) 1 i).symm)
    (fun x hx ↦ by
      obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx
      exact (hg.1 i).trans (hf₀ i).symm) hg.2 (monotone_vertices hm (sideMidpoint_mem_vertices j))
  simpa [apply_sideMidpoint_of_isLaplacianOn hK hf hf₀,
    tentFunction_self (sideMidpoint_mem_vertices j)] using h

/-- The values at `qⱼ` of the solutions of the sampled systems of levels `1` to `4`. -/
theorem apply_sideMidpoint_values {g : ℕ → Plane → ℝ}
    (hg : ∀ m, 1 ≤ m → m ≤ 4 → IsSampledSolution m (tentFunction 1 (sideMidpoint j)) (g m)) :
    g 1 (sideMidpoint j) = -1 / 25 ∧ g 2 (sideMidpoint j) = -29 / 1125 ∧
      g 3 (sideMidpoint j) = -43 / 1875 ∧ g 4 (sideMidpoint j) = -629 / 28125 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [(hg _ (by norm_num) (by norm_num)).apply_sideMidpoint (by norm_num)] <;> norm_num

/-- **Sampling is not consistent.** For the tent function of level `1` at `qⱼ` as right-hand side,
the solutions of the sampled systems of two different levels `m, n ≥ 1` disagree at `qⱼ`. So they
are not the restrictions of one function. -/
theorem apply_sideMidpoint_ne (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (h₁ : IsSampledSolution m (tentFunction 1 (sideMidpoint j)) g₁)
    (h₂ : IsSampledSolution n (tentFunction 1 (sideMidpoint j)) g₂) :
    g₁ (sideMidpoint j) ≠ g₂ (sideMidpoint j) := by
  rw [h₁.apply_sideMidpoint hm, h₂.apply_sideMidpoint hn]
  simpa using hmn

end IsSampledSolution

end TauCeti.Examples.SierpinskiGasketSampledRightHandSide

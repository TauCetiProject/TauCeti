/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.LevelForm
public import TauCeti.Analysis.SierpinskiGasket.ProductIntegral
public import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Algebra.BigOperators.Fin

/-!
# Sampled right-hand sides for Poisson's equation on the Sierpiński gasket

Let `L_m` be the Laplacian of the level-`m` network of the gasket and `μ` the self-similar
probability measure with weights `1/3`. The solution of `Δf = φ` with zero corner values solves, at
every level `m`, the system `-(L_m f)(x) = ∫ ψ_x φ dμ` at the vertices `x` of level `m` other than
the corners, where `ψ_x` is the piecewise harmonic tent function of level `m` at `x`. Since
`∫ ψ_x dμ = (2/3) 3^(-m)`, one may be tempted to replace the integral by the sample
`(2/3) 3^(-m) φ(x)`, that is, to solve `-(3/2) 3^m (L_m g)(x) = φ(x)` (`IsSampledSolution`). This
file shows on an example that the solutions of the sampled systems of different levels are not
restrictions of one function, so that the integrals cannot be replaced.

Let `qᵢ` be the midpoint of the side opposite the corner `pᵢ` (`sideMidpoint`), and let `φ` be the
tent function of level `1` at one of them, `qⱼ`: it is `1` at `qⱼ`, `0` at the other vertices of
level `1`, and follows the `(2/5, 2/5, 1/5)` rule on each cell of level `1`.

* The sampled system of level `1` has a solution with value `-1/25` at `qⱼ`, and that of level `2`
  one with value `-29/1125` (`IsSampledSolution.apply_sideMidpoint_one`,
  `IsSampledSolution.apply_sideMidpoint_two`). These systems are solvable
  (`exists_isSampledSolution`), and their solutions disagree at `qⱼ`
  (`IsSampledSolution.apply_sideMidpoint_ne`).
* The integrals of the products of the tent functions of level `1` are `14/135` on the diagonal and
  `4/135` off it (`integral_tent_mul_tent`), by the formula for the integral of a product of
  harmonic functions. With these right-hand sides the solution of the level-`1` system has the value
  `-1/45` at `qⱼ` (`apply_sideMidpoint_of_integral`).

Both computations use the inverse of the level-`1` system: a function vanishing at the corners is
determined at the midpoints by its level-`1` Laplacian (`apply_sideMidpoint_eq`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorem 5.8 (2) and Theorem 6.9.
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

/-- The level-`m` Laplacian of `v` at `x` as a combination of its level-`(m + 1)` Laplacians. The
weights are the values of the rule extension of the indicator of `x`. -/
private theorem levelNetwork_laplacian_mulVec_eq_add_sum {m : ℕ} (v : Plane → ℝ) {x : Plane}
    (hx : x ∈ vertices m) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) ⟨x, hx⟩ =
      ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y)
          ⟨x, vertices_subset_vertices_succ m hx⟩ +
        ∑ p : (Fin m → Fin 3) × Fin 3,
          ruleExtension m (Pi.single x 1)
              (sierpinskiIFS.wordMap (List.ofFn p.1) (sideMidpoint p.2)) *
            ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y)
              ⟨_, wordMap_midpoint_mem_vertices_succ p.1 p.2⟩ := by
  set u : Plane → ℝ := Pi.single x 1
  let q (p : (Fin m → Fin 3) × Fin 3) : Plane :=
    sierpinskiIFS.wordMap (List.ofFn p.1) (sideMidpoint p.2)
  have hq : Function.Injective q := wordMap_midpoint_injective m
  have hqm (p) : q p ∉ vertices m := wordMap_midpoint_notMem_vertices p.1 p.2
  -- On the vertices of level `m + 1` the rule extension is a combination of indicators.
  have hsplit : Set.EqOn (ruleExtension m u)
      (u + ∑ p, ruleExtension m u (q p) • Pi.single (q p) (1 : ℝ)) (vertices (m + 1)) := by
    intro y hy
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    obtain hy | ⟨w, i, hwi⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hy
    · rw [eqOn_ruleExtension m u hy, sum_eq_zero, add_zero]
      exact fun p _ ↦ by rw [ite_eq_right fun h : y = q p ↦ hqm p (h ▸ hy), mul_zero]
    · obtain rfl : q (w, i) = y := hwi
      have hu : u (q (w, i)) = 0 :=
        Pi.single_eq_of_ne (fun h : q (w, i) = x ↦ hqm (w, i) (h ▸ hx)) _
      simp [hu, hq.eq_iff]
  have hc (w : Fin m → Fin 3) (j : Fin 3) :
      ruleExtension m u (sierpinskiIFS.wordMap (List.ofFn w) (corner j)) =
        u (sierpinskiIFS.wordMap (List.ofFn w) (corner j)) :=
    eqOn_ruleExtension m u (mem_vertices.2 ⟨w, j, rfl⟩)
  rw [← energyForm_single_left_of_mem hx, ← energyForm_congr (eqOn_ruleExtension m u)
      (Set.eqOn_refl v _),
    ← energyForm_succ_of_rule_left (fun w i ↦ by rw [ruleExtension_wordMap_midpoint, hc, hc, hc]),
    energyForm_congr hsplit (Set.eqOn_refl v _), map_add, LinearMap.add_apply, map_sum,
    LinearMap.sum_apply, energyForm_single_left_of_mem (vertices_subset_vertices_succ m hx)]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    energyForm_single_left_of_mem (wordMap_midpoint_mem_vertices_succ p.1 p.2)]

/-- The values at the new vertices of level `2` of the tent function of level `1` at `qᵢ`. -/
private theorem ruleExtension_one_single_apply (i : Fin 3) (w : Fin 1 → Fin 3) (k : Fin 3) :
    ruleExtension 1 (Pi.single (sideMidpoint i) 1)
        (sierpinskiIFS.wordMap (List.ofFn w) (sideMidpoint k)) =
      if w 0 = i then 0 else if k = w 0 then 2 / 5 else if k = i then 2 / 5 else 1 / 5 := by
  rw [ruleExtension_wordMap_midpoint]
  simp only [List.ofFn_succ, List.ofFn_zero, IFS.wordMap_cons, IFS.wordMap_nil,
    Function.comp_apply, id_eq, sierpinskiIFS_apply, single_sideMidpoint_cellMap_corner]
  generalize w 0 = a
  fin_cases i <;> fin_cases a <;> fin_cases k <;> simp

variable {φ g g₁ g₂ : Plane → ℝ} {j : Fin 3}

namespace IsSampledSolution

/-- **The sampled system of level `1`.** If `φ` is `1` at `qⱼ` and `0` at the two other midpoints
of the sides, the solution of the sampled system of level `1` has the value `-1/25` at `qⱼ`. -/
theorem apply_sideMidpoint_one
    (hφ : Set.EqOn φ (Pi.single (sideMidpoint j) 1) (vertices 1))
    (hg : IsSampledSolution 1 φ g) : g (sideMidpoint j) = -1 / 25 := by
  have h (i : Fin 3) : ((levelNetwork 1).laplacian *ᵥ fun y ↦ g y)
      ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩ = if i = j then -2 / 9 else 0 := by
    have := hg.2 ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩
      (sideMidpoint_notMem_vertices_zero i)
    simp only [hφ (sideMidpoint_mem_vertices i), Pi.single_apply,
      sideMidpoint_injective.eq_iff] at this
    split_ifs at this ⊢ <;> linarith
  rw [apply_sideMidpoint_eq hg.1]
  simp only [h, sum_ite_eq', mem_univ, ite_true]
  norm_num

/-- **The sampled system of level `2`.** If `φ` agrees on the vertices of level `2` with the tent
function of level `1` at `qⱼ`, the solution of the sampled system of level `2` has the value
`-29/1125` at `qⱼ`. -/
theorem apply_sideMidpoint_two
    (hφ : Set.EqOn φ (ruleExtension 1 (Pi.single (sideMidpoint j) 1)) (vertices 2))
    (hg : IsSampledSolution 2 φ g) : g (sideMidpoint j) = -29 / 1125 := by
  have h2 (x : ↥(vertices 2)) (hx : (x : Plane) ∉ vertices 0) :
      ((levelNetwork 2).laplacian *ᵥ fun y ↦ g y) x =
        -(2 / 27) * ruleExtension 1 (Pi.single (sideMidpoint j) 1) x := by
    have := hg.2 x hx
    rw [hφ x.property] at this
    linarith
  have h (i : Fin 3) : ((levelNetwork 1).laplacian *ᵥ fun y ↦ g y)
      ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩ =
        -(2 / 27) * if i = j then 43 / 25 else 8 / 25 := by
    rw [levelNetwork_laplacian_mulVec_eq_add_sum, h2 _ (sideMidpoint_notMem_vertices_zero i),
      eqOn_ruleExtension 1 _ (sideMidpoint_mem_vertices i), Pi.single_apply]
    simp only [sideMidpoint_injective.eq_iff]
    rw [sum_congr rfl fun p _ ↦ by rw [h2 _ fun h ↦ wordMap_midpoint_notMem_vertices p.1 p.2
        (monotone_vertices (Nat.zero_le 1) h)], Fintype.sum_prod_type, Fintype.sum_piFinSucc]
    simp only [ruleExtension_one_single_apply, Fin.cons_zero]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
  rw [apply_sideMidpoint_eq hg.1]
  simp only [h, Fin.sum_univ_three]
  fin_cases j <;> norm_num

/-- **Sampling is not consistent.** For the tent function of level `1` at `qⱼ` as right-hand side,
the solutions of the sampled systems of levels `1` and `2` disagree at `qⱼ`. So they are not the
restrictions of one function. -/
theorem apply_sideMidpoint_ne
    (hφ : Set.EqOn φ (ruleExtension 1 (Pi.single (sideMidpoint j) 1)) (vertices 2))
    (h₁ : IsSampledSolution 1 φ g₁) (h₂ : IsSampledSolution 2 φ g₂) :
    g₁ (sideMidpoint j) ≠ g₂ (sideMidpoint j) := by
  rw [h₁.apply_sideMidpoint_one fun x hx ↦ (hφ (vertices_subset_vertices_succ 1 hx)).trans
    (eqOn_ruleExtension 1 _ hx), h₂.apply_sideMidpoint_two hφ]
  norm_num

end IsSampledSolution

/-! ### Integrated right-hand sides -/

section Integral

variable {K : Set Plane} {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- **The integrals of the products of the tent functions of level `1`.** Let `ψ` and `φ` be
continuous on the gasket and follow the `(2/5, 2/5, 1/5)` rule on each cell of level `1`, and let
their values on the vertices of level `1` be those of the indicators of `qᵢ` and `qⱼ`. Then
`∫ ψ φ dμ` is `14/135` for `i = j` and `4/135` for `i ≠ j`. -/
theorem integral_tent_mul_tent (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) {ψ : Plane → ℝ} {i : Fin 3}
    (hψc : ContinuousOn ψ K) (hψ : ∀ a, FollowsRule (ψ ∘ cellMap a))
    (hψ₁ : Set.EqOn ψ (Pi.single (sideMidpoint i) 1) (vertices 1))
    (hφc : ContinuousOn φ K) (hφ : ∀ a, FollowsRule (φ ∘ cellMap a))
    (hφ₁ : Set.EqOn φ (Pi.single (sideMidpoint j) 1) (vertices 1)) :
    ∫ x, ψ x * φ x ∂μ = if i = j then 14 / 135 else 4 / 135 := by
  have hV (a k : Fin 3) := cellMap_mem_vertices_succ a (corner_mem_vertices 0 k)
  rw [integral_mul_eq_of_comp_wordMap hK hμ 1 (fun w ↦ by simpa using hψ (w 0))
    (fun w ↦ by simpa using hφ (w 0)) hψc hφc, Fintype.sum_piFinSucc]
  simp only [List.ofFn_succ, List.ofFn_zero, IFS.wordMap_cons, IFS.wordMap_nil,
    Function.comp_apply, id_eq, sierpinskiIFS_apply, Fin.cons_zero, hψ₁ (hV _ _), hφ₁ (hV _ _),
    single_sideMidpoint_cellMap_corner, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **The level-`1` system with integrated right-hand side.** Let `ψ i` be the tent function of
level `1` at `qᵢ`, that is, `ψ i` is continuous on the gasket, follows the `(2/5, 2/5, 1/5)` rule on
each cell of level `1` and has on the vertices of level `1` the values of the indicator of `qᵢ`. The
function vanishing at the corners with `-(L₁ g)(qᵢ) = ∫ ψᵢ ψⱼ dμ` for every `i` has the value
`-1/45` at `qⱼ`. -/
theorem apply_sideMidpoint_of_integral (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) {ψ : Fin 3 → Plane → ℝ}
    (hψc : ∀ i, ContinuousOn (ψ i) K) (hψ : ∀ i a, FollowsRule (ψ i ∘ cellMap a))
    (hψ₁ : ∀ i, Set.EqOn (ψ i) (Pi.single (sideMidpoint i) 1) (vertices 1))
    (hg₀ : ∀ i, g (corner i) = 0)
    (hg : ∀ i, -((levelNetwork 1).laplacian *ᵥ fun y ↦ g y)
      ⟨sideMidpoint i, sideMidpoint_mem_vertices i⟩ = ∫ x, ψ i x * ψ j x ∂μ) :
    g (sideMidpoint j) = -1 / 45 := by
  have h (i : Fin 3) := neg_eq_iff_eq_neg.1 ((hg i).trans (integral_tent_mul_tent hK hμ
    (hψc i) (hψ i) (hψ₁ i) (hψc j) (hψ j) (hψ₁ j)))
  rw [apply_sideMidpoint_eq hg₀]
  simp only [h, Fin.sum_univ_three]
  fin_cases j <;> norm_num

end Integral

end TauCeti.Examples.SierpinskiGasketSampledRightHandSide

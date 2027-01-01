/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.RapidDecay
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Contraction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Compact.Powers
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Height

/-!
# Cusp forms on `GLₙ` over the adeles of `ℚ` are rapidly decreasing

Write `𝔸_f` for the finite adeles of `ℚ` and `ℤ̂` for the integral ones, and let `Σₙ(u, t)` be a
Siegel domain in `GLₙ(ℝ)`. Let `H` be a height on `GLₙ(ℝ) × GLₙ(𝔸_f)` and let `f` be a cusp form,
with moderate growth measured by `H`. This file shows that on the points of `Σₙ(u, t) × GLₙ(ℤ̂)`
with real component of determinant `±1`, for every `u` and every `t > 0`, the function `f` and all
its derivatives have rapid decay with respect to `H`. By reduction theory
(`TauCeti.RealSiegel.rationalSubgroup_mul_standardDomain_prod_range_integralGL`), for `u ≥ 1 / 2`
and `t ≤ 1 / √2` every point of `GLₙ(ℝ) × GLₙ(𝔸_f)` is a translate, by a matrix in `GLₙ(ℚ)`, of a
point of `Σₙ(u, t) × GLₙ(ℤ̂)`; multiplying the real component by a positive scalar then makes its
determinant `±1`.

This follows from the general criterion of
`TauCeti.adelicSmoothFunctions.hasRapidDecay_representation_of_mem_cuspForms`: at every such point
the unipotent radical `N` of one of the standard maximal parabolic subgroups is contracted into
`H ^ (-ε) • B`, for a fixed compact set `B`. At the real place this is
`TauCeti.RealSiegel.exists_isCompact_forall_conj_eq_smul`, for the elements of `N` with bounded real
component. By strong approximation (`TauCeti.AdelicGL.exists_mul_mem_of_mem_unipotentRadical`)
every element of `N` can be moved by a rational one to an element with bounded real component and
finite component in a given open subgroup.

## Main results

* `TauCeti.AdelicGL.exists_forall_isContractedAt_unipotentRadical`: the contraction on Siegel
  domains.
* `TauCeti.AdelicGL.hasRapidDecay_representation_of_mem_cuspForms`: the rapid decay of cusp forms.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge Tracts
  in Mathematics 113 (1995), §I.2.
-/

public section

noncomputable section

open Matrix Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator Pointwise TensorProduct

namespace TauCeti

namespace AdelicGL

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {n : ℕ} {t : ℝ}

/-! ### Contraction and rapid decay on Siegel domains -/

attribute [local instance] Matrix.l2OpNormedAlgebraReal normedAlgebraRatOfReal

/-- A bound for the product of `1 + ‖y‖ + ‖y⁻¹‖` and `r ^ n` bounds the product of `r` and a
positive power of the height `H` at `(y, κ)`, for `κ` in `GLₙ(ℤ̂)`. -/
private theorem exists_forall_mul_rpow_le (hn : 0 < n)
    (H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, ∃ c₁ : ℝ, ∀ (y : GL (Fin n) ℝ),
      ∀ κ ∈ (integralGL (R := ℤ) ℚ (Fin n)).range, ∀ r : ℝ, 0 < r →
        (1 + ‖(y : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(↑y⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖) * r ^ n ≤ c →
          r * H (y, κ) ^ ε ≤ c₁ := by
  obtain ⟨k, hk, C, hC, hHk⟩ :=
    hasModerateGrowth_iff.1 H.restrictFst.hasModerateGrowth_generalLinearGroup
  obtain ⟨C', hC', hHC⟩ := H.exists_forall_mem_le_restrictFst
    (isCompact_range_integralGL (R := ℤ) ℚ (Fin n))
  have : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨(n * (k + 1))⁻¹, by positivity, fun c ↦
    ⟨(C' * C * c ^ (k + 1)) ^ ((n * (k + 1))⁻¹ : ℝ), fun y κ hκ r hr hrc ↦ ?_⟩⟩
  set H₀ := 1 + ‖(y : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(↑y⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ with hH₀
  have h1 : 1 ≤ H₀ := by
    rw [hH₀, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hHy : H.restrictFst y ≤ C * H₀ ^ (k + 1) := (le_abs_self _).trans <| (hHk y).trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC
  have h2 : r ^ (n * (k + 1)) * H (y, κ) ≤ C' * C * c ^ (k + 1) :=
    calc r ^ (n * (k + 1)) * H (y, κ) ≤ r ^ (n * (k + 1)) * (C' * (C * H₀ ^ (k + 1))) := by
          gcongr
          exact (hHC y κ hκ).1.trans (mul_le_mul_of_nonneg_left hHy hC'.le)
      _ = C' * C * (H₀ * r ^ n) ^ (k + 1) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hr.le, Real.rpow_natCast]
          ring
      _ ≤ _ := by gcongr
  calc r * H (y, κ) ^ ((n * (k + 1))⁻¹ : ℝ) =
        (r ^ (n * (k + 1)) * H (y, κ)) ^ ((n * (k + 1))⁻¹ : ℝ) := by
        rw [Real.mul_rpow (by positivity) (H.nonneg _), ← Real.rpow_mul hr.le,
          mul_inv_cancel₀ (by positivity), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (by positivity) (H.nonneg _)) h2 (by positivity)

/-- A block unipotent matrix `v` with `y⁻¹ (v - 1) y = X` satisfies `v y = y exp X`, since `X` has
square zero. The Lie algebra of the unit group `GLₙ(ℝ)` is by definition the algebra of matrices,
and the matrix `X` is used as an element of it, as in `mulInvariantExp_eq_expUnit`. -/
private theorem mul_eq_mul_mulInvariantExp {j : Fin n} {v y : GL (Fin n) ℝ}
    (hv : ((v : Matrix (Fin n) (Fin n) ℝ) - 1).StrictBlockTriangular fun l ↦ decide (¬ l < j))
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : (↑y⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ((v : Matrix (Fin n) (Fin n) ℝ) - 1) * y = X) :
    v * y = y * mulInvariantExp (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (G := GL (Fin n) ℝ) X := by
  have hsq : X ^ 2 = 0 := by
    rw [← hX, Units.conj_pow', sq, hv.mul_eq_zero hv, Matrix.mul_zero, Matrix.zero_mul]
  refine Eq.trans (Units.ext ?_) (congrArg (y * ·) (mulInvariantExp_eq_expUnit X).symm)
  rw [Units.val_mul, Units.val_mul, expUnit_coe, NormedSpace.exp_eq_one_add_of_sq_eq_zero ℝ hsq,
    ← hX]
  simp [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc, -coe_units_inv]

/-- **The unipotent radicals are contracted on the Siegel domains of `GLₙ`**, for `n ≥ 2`. Let `H`
be a height on `GLₙ(ℝ) × GLₙ(𝔸_f)`. There is `ε > 0` such that for every open subgroup `J` of
`GLₙ(𝔸_f)` there is a compact set `B` of matrices as follows: at every point `x` of
`Σₙ(u, t) × GLₙ(ℤ̂)` with real component of determinant `±1`, the unipotent radical of one of the
standard maximal parabolic subgroups is contracted into `H x ^ (-ε) • B`. -/
theorem exists_forall_isContractedAt_unipotentRadical [Nontrivial (Fin n)]
    (H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))
    (u : ℝ) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : Subgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]), IsOpen (J : Set (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) →
      ∃ B : Set (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)), IsCompact B ∧
        ∀ x : GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ], x.1 ∈ RealSiegel.standardDomain n u t →
          |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
            x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range →
              ∃ j : {j : Fin n // ¬ IsMin j},
                IsContractedAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n))
                  (unipotentRadical (· < j.val)) J (H x ^ (-ε) • B) x := by
  obtain ⟨ε, hε, hHε⟩ := exists_forall_mul_rpow_le (Fin.pos (Classical.arbitrary (Fin n))) H
  refine ⟨ε, hε, fun J hJ ↦ ?_⟩
  obtain ⟨L, hL⟩ := exists_mul_mem_of_mem_unipotentRadical hJ
  obtain ⟨B, c, hB, h⟩ := RealSiegel.exists_isCompact_forall_conj_eq_smul (n := n) u ht (L + 1)
  obtain ⟨c₁, hc₁⟩ := hHε c
  have hB' : IsCompact ((fun p : ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 • p.2) '' (Icc 0 c₁ ×ˢ B)) :=
    (isCompact_Icc.prod hB).image continuous_smul
  -- The Lie algebra of the unit group `GLₙ(ℝ)` is by definition the algebra of matrices, with the
  -- same topology and scalar multiplication. So `hB'` is also compactness in the Lie algebra, and
  -- the multiples of matrices below are multiples in the Lie algebra.
  refine ⟨_, hB', ?_⟩
  rintro ⟨y, κ⟩ hy hdet hκ
  obtain ⟨i, j, hij, r, hr, hrc, hZ⟩ := h y hy hdet
  refine ⟨⟨j, hij.lt.not_isMin⟩, isContractedAt_iff.2 fun g hg ↦ ?_⟩
  obtain ⟨γ, hγ, hγJ, -, hγL⟩ := hL (· < j) g hg κ hκ
  have hγg := mem_unipotentRadical_iff.1 ((unipotentRadical (· < j)).mul_mem hγ.2 hg)
  have hstrict : (((γ * g).1 : Matrix (Fin n) (Fin n) ℝ) - 1).StrictBlockTriangular
      fun l ↦ decide (¬ l < j) := by
    simpa using mem_strictBlockTriangularSubmodule.1
      (unitriangularHomeomorph ℝ _ ⟨(γ * g).1, hγg.1⟩).property
  obtain ⟨Y, hY, hYZ⟩ := hZ (((γ * g).1 : Matrix (Fin n) (Fin n) ℝ) - 1) (fun l m ↦ by
      rw [Matrix.sub_apply]
      refine (abs_sub _ _).trans (add_le_add (hγL l m) ?_)
      rw [Matrix.one_apply]
      split_ifs <;> simp) fun l m hlm ↦ hstrict <| by
        by_cases hl : l < j <;> by_cases hm : m < j <;> simp_all
  have hYr : H (y, κ) ^ (-ε) • ((r * H (y, κ) ^ ε) • Y) = r • Y := by
    rw [smul_smul, mul_left_comm, ← Real.rpow_add (H.pos _), neg_add_cancel, Real.rpow_zero,
      mul_one]
  exact ⟨γ, hγ, H (y, κ) ^ (-ε) • ((r * H (y, κ) ^ ε) • Y), smul_mem_smul_set ⟨(_, Y),
    ⟨⟨mul_nonneg hr.le (Real.rpow_nonneg (H.nonneg _) _), hc₁ y κ hκ r hr hrc⟩, hY⟩, rfl⟩,
      κ⁻¹ * (γ * g).2 * κ, hγJ, Prod.ext (mul_eq_mul_mulInvariantExp hstrict (hYZ.trans hYr.symm))
        (by simp [mul_assoc])⟩

/-- **Cusp forms on `GLₙ` are rapidly decreasing on Siegel domains**, together with all their
derivatives. Let `H` be a height on `GLₙ(ℝ) × GLₙ(𝔸_f)` and let `f` be a cusp form for `GLₙ(ℚ)`: an
automorphic form, for the maximal compact subgroup of a Cartan datum `C` of `GLₙ(ℝ)` and with
moderate growth measured by `H`, whose constant terms along the standard maximal parabolic subgroups
vanish. Then on the points of `Σₙ(u, t) × GLₙ(ℤ̂)` with real component of determinant `±1`, every
derivative of `f` has rapid decay with respect to the same height `H`. For `n ≤ 1` there are no
proper parabolic subgroups, and the statement holds because the set in question is compact.

For `u ≥ 1 / 2` and `t ≤ 1 / √2`, the translates of `Σₙ(u, t) × GLₙ(ℤ̂)` by `GLₙ(ℚ)` cover
`GLₙ(ℝ) × GLₙ(𝔸_f)`, by
`TauCeti.RealSiegel.rationalSubgroup_mul_standardDomain_prod_range_integralGL`. -/
theorem hasRapidDecay_representation_of_mem_cuspForms
    {H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
    (C : Lie.ReductiveCartanDatum 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))
    {f : adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
    (hf : f ∈ adelicSmoothFunctions.cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (rationalSubgroup (Fin n)) C.fixedSubgroup
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le)
    (u : ℝ) (ht : 0 < t)
    (X : UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))) :
    HasRapidDecay (fun x : {x : GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ] |
        x.1 ∈ RealSiegel.standardDomain n u t ∧ |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧
          x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range} ↦ H x)
      (Set.domRestrict _ (UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions
        𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) X f).val) := by
  rcases subsingleton_or_nontrivial (Fin n) with hn | hn
  · -- the set is contained in the product of two compact sets
    have hK := (GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det (ι := Fin n) 1
      one_pos).prod (isCompact_range_integralGL (R := ℤ) ℚ (Fin n))
    refine hasRapidDecay_iff.2 fun k ↦ ?_
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn
      ((H.continuous.pow k).mul (adelicSmoothFunctions.continuous
        (UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions
          𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) X
            f)).norm).continuousOn
    refine ⟨c, fun ⟨x, _, hdet, hx⟩ ↦ (le_abs_self _).trans
      (hc x ⟨⟨fun i j ↦ ?_, hdet.ge⟩, hx⟩)⟩
    rw [← hdet, det_eq_elem_of_subsingleton _ i, Subsingleton.elim j i]
  obtain ⟨ε, hε, h⟩ := exists_forall_isContractedAt_unipotentRadical H u ht
  refine adelicSmoothFunctions.hasRapidDecay_representation_of_mem_cuspForms C hf hε
    (fun J hJ ↦ ?_) X
  obtain ⟨B, hB, hx⟩ := h J hJ
  exact ⟨B, hB, fun x hxS ↦ hx x hxS.1 hxS.2.1 hxS.2.2⟩

end AdelicGL

end TauCeti

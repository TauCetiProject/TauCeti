/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Card
public import TauCeti.LinearAlgebra.QuadraticForm.Orthogonal.IteratedQuotient
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Successive isotropic reductions and their fibres

Reducing a maximal isotropic subspace by `X` and then by `Y / X` agrees with reducing
by `Y` under the canonical isometry of the quotients. In a weakly metabolic space over
a finite field this factors a fibre into successive choices along a flag. Each choice
has the same number of possibilities independently of the point in the quotient, so
reduction by any totally isotropic subspace preserves the uniform law.

## References

* B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*,
  J. Amer. Math. Soc. 25 (2012), §2.1, Remark 2.4, Proposition 2.6(a) and Remark 2.7.
-/

public section

namespace QuadraticMap

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {X Y : Submodule K V}

/-- Isotropic reduction by nested subspaces composes, after identifying the orthogonal
quotients. The ambient space need not be nondegenerate. -/
@[simp]
theorem isotropicReduction_isotropicReduction [FiniteDimensional K X] [FiniteDimensional K Y]
    [FiniteDimensional K (Q.polarBilin.symplecticNormalSubmodule X Y)]
    (hY : Q.IsTotallyIsotropic Y) (hXY : X ≤ Y) (W : Q.maxIsotropicSubspaces) :
    (Q.orthogonalQuotientForm X (hY.mono hXY)).isotropicReduction
      (hY.symplecticNormalSubmodule (hY.mono hXY)) (Q.isotropicReduction (hY.mono hXY) W) =
      (hY.orthogonalQuotientTowerIsometry hXY).maxIsotropicSubspacesEquiv
        (Q.isotropicReduction hY W) := by
  apply Subtype.ext
  simp only [coe_isotropicReduction, IsometryEquiv.coe_maxIsotropicSubspacesEquiv_apply,
    hY.map_orthogonalQuotientTowerIsometry_symplecticNormalSubmodule hXY]

variable [FiniteDimensional K V]

/-- Passing from reduction by `X` to reduction by `Y` costs `dim Y - dim X` dimensions. -/
theorem finrank_isotropicReduction_of_le (hY : Q.IsTotallyIsotropic Y) (hXY : X ≤ Y)
    (W : Q.maxIsotropicSubspaces) :
    finrank K (Q.isotropicReduction hY W).val =
      finrank K (Q.isotropicReduction (hY.mono hXY) W).val - (finrank K Y - finrank K X) := by
  rw [finrank_isotropicReduction, finrank_isotropicReduction]
  have := Submodule.finrank_mono hXY
  omega

-- Decompose the fibre over `U` into equal-sized fibres indexed by the residual reduction.
omit [FiniteDimensional K V] in
private theorem natCard_isotropicReduction_fiber_eq_mul [FiniteDimensional K X]
    [FiniteDimensional K Y] [FiniteDimensional K (Q.polarBilin.symplecticNormalSubmodule X Y)]
    (hY : Q.IsTotallyIsotropic Y) (hXY : X ≤ Y)
    (U : (Q.orthogonalQuotientForm Y hY).maxIsotropicSubspaces) {d : ℕ}
    (hcard : ∀ T, Nat.card {Z : Q.maxIsotropicSubspaces //
      Q.isotropicReduction (hY.mono hXY) Z = T} = d) :
    Nat.card {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hY Z = U} =
      d * Nat.card {T : (Q.orthogonalQuotientForm X (hY.mono hXY)).maxIsotropicSubspaces //
        (Q.orthogonalQuotientForm X (hY.mono hXY)).isotropicReduction
          (hY.symplecticNormalSubmodule (hY.mono hXY)) T =
          (hY.orthogonalQuotientTowerIsometry hXY).maxIsotropicSubspacesEquiv U} := by
  let e := (hY.orthogonalQuotientTowerIsometry hXY).maxIsotropicSubspacesEquiv
  let f := (Q.orthogonalQuotientForm X (hY.mono hXY)).isotropicReduction
    (hY.symplecticNormalSubmodule (hY.mono hXY))
  have h : ∀ Z, Q.isotropicReduction hY Z = U ↔
      f (Q.isotropicReduction (hY.mono hXY) Z) = e U := by
    intro Z
    simp only [f, e, isotropicReduction_isotropicReduction hY hXY, Equiv.apply_eq_iff_eq]
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype
    (Q.isotropicReduction (hY.mono hXY)) (q := fun T ↦ f T = e U) h)]
  exact Nat.card_sigma_of_forall_card_eq fun T ↦ hcard T.val

/-- **Fibres of isotropic reduction.** In a weakly metabolic space of dimension `2n`
over a field of order `q`, every fibre of reduction by a `k`-dimensional totally
isotropic subspace has cardinality `∏_{i=1}^k (q^(n-i) + 1)`. -/
theorem IsWeaklyMetabolic.natCard_isotropicReduction_fiber [Finite K]
    (hQ : Q.IsWeaklyMetabolic) {n : ℕ} (hV : finrank K V = 2 * n)
    (hY : Q.IsTotallyIsotropic Y) (U : (Q.orthogonalQuotientForm Y hY).maxIsotropicSubspaces) :
    Nat.card {Z : Q.maxIsotropicSubspaces // Q.isotropicReduction hY Z = U} =
      ∏ i ∈ Finset.range (finrank K Y), (Nat.card K ^ (n - (i + 1)) + 1) := by
  induction hk : finrank K Y generalizing V n with
  | zero =>
    obtain rfl := Submodule.finrank_eq_zero.mp hk
    rw [Finset.prod_range_zero, Nat.card_eq_one_iff_exists]
    obtain ⟨W, hW, huniq⟩ := existsUnique_le_and_isotropicReduction_eq hY U
    exact ⟨⟨W, hW.2⟩, fun Z ↦ Subtype.ext (huniq Z.val ⟨bot_le, Z.property⟩)⟩
  | succ k ih =>
    have hne : Y ≠ ⊥ := by simp [← Submodule.finrank_eq_zero, hk]
    obtain ⟨v, hvY, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let X := K ∙ v
    have hXY : X ≤ Y := (Submodule.span_singleton_le_iff_mem ..).mpr hvY
    have hX := hY.mono hXY
    have hX1 : finrank K X = 1 := finrank_span_singleton hv
    have hdim : finrank K (Q.polarBilin.SymplecticNormal X) = 2 * (n - 1) := by
      have := hQ.finrank_symplecticNormal_add_two_mul_finrank hX
      omega
    have hres : finrank K (Q.polarBilin.symplecticNormalSubmodule X Y) = k := by
      have h := LinearMap.finrank_map_comap_symplecticNormal hX.le_orthogonal_polarBilin
        (Q.polarBilin.symplecticNormalSubmodule X Y)
      rw [hY.map_comap_symplecticNormalSubmodule_of_le hXY, hX1, hk] at h
      exact Nat.succ.inj h.symm
    rw [natCard_isotropicReduction_fiber_eq_mul hY hXY U (fun T ↦
      hQ.natCard_isotropicReduction_fiber_of_finrank_eq_one hX T hV hX1),
      ih (hQ.orthogonalQuotientForm hX) hdim (hY.symplecticNormalSubmodule hX) _ hres,
      Finset.prod_range_succ', mul_comm]
    simp [Nat.sub_sub, add_comm]

end QuadraticMap

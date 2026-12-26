/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.InvariantLattice
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra

/-!
# Newton slopes and the cyclic lattice

A cyclic module of rank `n` has full multiplicity at `t` exactly when its system
determinant has valuation `-n * t` and Frobenius increases the weight cutoff by
`t` in the cyclic basis with weights `-i * t`. The last column recovers all the
cyclic coefficients below the leading term.

At slope zero the span of the cyclic basis over the valuation ring is invariant
under Frobenius and its inverse. This gives the regular singularity criterion
in the direction from slopes to lattices.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang,
  [Local analytic classification of q-difference equations](https://arxiv.org/abs/0903.0853),
  §2.2.2 (slope zero and Fuchsian modules).
* M. van der Put and M. Reversat,
  [Galois theory of q-difference equations](https://arxiv.org/abs/math/0507098),
  §1.2 (the invariant lattice characterization).

Here the cyclic basis and determinant give the lattice directly, without passing
to a constant system or requiring a contracting dilation.
-/

public section

open CategoryTheory Module Multiplicative SkewMonoidAlgebra

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
attribute [local instance] skewLaurentNatAction

open scoped ChangeOfRings ModuleCat.Algebra
universe u
variable {K : Type u} [Field K] [MulSemiringAction (Multiplicative ℤ) K]
local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))

variable (v : ShiftInvariantValuation K) {M : FrobeniusModuleCat
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ)) : K →+* K)}
    {n : ℕ} {x : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n x)

/-- Slope `t` has full multiplicity iff the constant coefficient has valuation `n * t`
and each coefficient `j < n` has valuation at least `(n - j) * t`. -/
theorem slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff (t : ℝ) :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n ↔
      v.val ((cyclicOperator h).coeff 0) = ↑((n : ℝ) * t) ∧
      ∀ j : Fin n, ↑(((n : ℝ) - j.val) * t) ≤ v.val ((cyclicOperator h).coeff j.val) := by
  let P := SkewPolynomial.toLaurent K (cyclicOperator h)
  have hc := SkewPolynomial.coeff_toLaurent_natCast (cyclicOperator h)
  have h0 : P.coeff (ofAdd 0) = (cyclicOperator h).coeff 0 := by simpa using hc 0
  have hn : v.val (P.coeff (ofAdd (n : ℤ))) = 0 := by
    rw [hc, coeff_cyclicOperator_self, AddValuation.map_one]
  have line (j : ℕ) : (n : ℝ) * t + -t * ((j : ℤ) : ℝ) = ((n : ℝ) - j) * t := by
    push_cast; ring
  conv_lhs => rhs; rw [← degWidth_toLaurent_cyclicOperator h]
  rw [slopeMultiplicity_eq_of_isCyclicVector v h,
    newtonSlopeMultiplicity_eq_degWidth_iff_exists_forall_le_of_exists_ne_top
      (exists_valuation_coeff_ne_top (toLaurent_cyclicOperator_ne_zero h) v.val),
    laurentInfDegree_toLaurent_cyclicOperator, laurentSupDegree_toLaurent_cyclicOperator, h0, hn]
  simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_natCast, ← WithTop.coe_zero,
    WithTop.coe_eq_coe]
  constructor
  · rintro ⟨c, hz, he, hb⟩
    obtain rfl : c = (n : ℝ) * t := by linarith
    refine ⟨hz, fun j ↦ ?_⟩
    simpa only [line, hc] using hb (j.val : ℤ)
  · rintro ⟨hz, hb⟩
    refine ⟨_, hz, by ring, fun i ↦ ?_⟩
    by_cases hi : P.coeff (ofAdd i) = 0
    · rw [hi, AddValuation.map_zero]; exact le_top
    have H := laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hi
    simp only [P, laurentInfDegree_toLaurent_cyclicOperator,
      laurentSupDegree_toLaurent_cyclicOperator] at H
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le H.1
    rw [line]
    by_cases hj : j = n
    · subst j; simp
    rw [hc]
    exact hb ⟨j, by omega⟩

private theorem last_column_bound_iff (t : ℝ) (i j : Fin n) (hj : j.val.succ = n) :
    ↑(-((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t) ≤
      v.val (h.basis.repr (M.frobenius (h.basis j)) i) ↔
    ↑(((n : ℝ) - i.val) * t) ≤ v.val ((cyclicOperator h).coeff i.val) := by
  rw [h.basis_apply_frobenius, ← Function.iterate_succ_apply' M.frobenius j.val x, hj,
    coeff_cyclicOperator, dite_eq_left i.isLt, AddValuation.map_neg]
  rw [show -((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t = ((n : ℝ) - i.val) * t by
    rw [← congrArg (Nat.cast : ℕ → ℝ) hj, Nat.cast_succ]; ring]

/-- If slope `t` has full multiplicity `n`, the cyclic basis has weights `-i * t`
making Frobenius raise the weight cutoff by `t`. -/
private theorem le_valuation_repr_frobenius_basis_of_slopeMultiplicity_eq (t : ℝ)
    (hm : M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n)
    (i j : Fin n) :
    ↑(-((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t) ≤
      v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  by_cases hne : h.basis.repr (M.frobenius (h.basis j)) i = 0
  · simp [hne]
  by_cases hj : j.val + 1 < n
  · let k : Fin n := ⟨j.val + 1, hj⟩
    rw [h.basis_apply_frobenius, ← Function.iterate_succ_apply' M.frobenius j.val x] at hne ⊢
    rw [← h.basis_apply_frobenius k, Basis.repr_self, Finsupp.single_apply] at hne ⊢
    have hi : k = i := by_contra fun hn ↦ hne (ite_eq_right (Ne.symm hn))
    subst i
    simp [k, AddValuation.map_one, add_mul]
  · exact (last_column_bound_iff v h t i j (by omega)).mpr
      (((slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff v h t).mp hm).2 i)

/-- Full slope multiplicity is detected by the determinant and the growth of
Frobenius in the cyclic basis with weights `-i * t`. -/
theorem slopeMultiplicity_eq_iff_valuation_det_systemMatrix_eq_and_forall_le (t : ℝ) :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n ↔
      v.val (M.systemMatrix h.basis).val.det = ↑(-((n : ℝ) * t)) ∧
      ∀ i j, ↑(-((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t) ≤
        v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  have he := newtonDegree_eq_untop₀_valuation_cyclicOperator_coeff_zero v h
  rw [newtonDegree_eq_neg_untop₀_valuation_det_systemMatrix_of_isCyclicVector v h h.basis] at he
  have hdet := v.val.ne_top_of_isUnit (Matrix.isUnits_det_units (M.systemMatrix h.basis))
  have hconst := (AddValuation.ne_top_iff v.val).mpr (coeff_cyclicOperator_zero_ne_zero h)
  constructor
  · intro hm
    refine ⟨?_, le_valuation_repr_frobenius_basis_of_slopeMultiplicity_eq v h t hm⟩
    rw [((slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff v h t).mp hm).1,
      WithTop.untop₀_coe] at he
    rw [← he, neg_neg]; exact (WithTop.coe_untop₀_of_ne_top hdet).symm
  · rintro ⟨hd, hF⟩
    rw [hd, WithTop.untop₀_coe, neg_neg] at he
    refine (slopeMultiplicity_eq_iff_valuation_cyclicOperator_coeff v h t).mpr
      ⟨by rw [he, WithTop.coe_untop₀_of_ne_top hconst], fun i ↦ ?_⟩
    have hn := i.isLt
    let j : Fin n := ⟨n - 1, by omega⟩
    have hj : j.val.succ = n := by simp only [j]; omega
    exact (last_column_bound_iff v h t i j hj).mp (hF i j)

/-- A cyclic module has only slope zero exactly when Frobenius preserves the
lattice of its cyclic basis and the system determinant has valuation zero. -/
theorem slopeMultiplicity_zero_eq_iff_valuation_det_systemMatrix_eq_zero_and_forall_nonneg :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) 0 = n ↔
      v.val (M.systemMatrix h.basis).val.det = 0 ∧
      ∀ i j, 0 ≤ v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  simpa using slopeMultiplicity_eq_iff_valuation_det_systemMatrix_eq_and_forall_le v h 0

/-- If all slopes are zero, the cyclic basis generates an invariant lattice over any
coefficient ring whose image contains the valuation ring. -/
theorem invariant_span_of_slopeMultiplicity_zero_eq
    {R : Type*} [CommRing R] [Algebra R K]
    (hR : ∀ z : K, 0 ≤ v.val z → z ∈ (algebraMap R K).range)
    (hm : M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) 0 = n) :
    Set.MapsTo M.frobenius (Submodule.span R (Set.range h.basis))
        (Submodule.span R (Set.range h.basis)) ∧
      Set.MapsTo M.frobeniusEquiv.symm (Submodule.span R (Set.range h.basis))
        (Submodule.span R (Set.range h.basis)) := by
  obtain ⟨hd, hf⟩ :=
    (slopeMultiplicity_zero_eq_iff_valuation_det_systemMatrix_eq_zero_and_forall_nonneg v h).mp hm
  let A := M.systemMatrix h.basis
  let S : Subalgebra R K := ⊥
  have memS {z : K} : z ∈ S ↔ z ∈ (algebraMap R K).range :=
    Algebra.mem_bot.trans RingHom.mem_range'.symm
  have hS (z : K) (hz : 0 ≤ v.val z) : z ∈ S := memS.mpr (hR z hz)
  have he (i j : Fin n) : (A⁻¹).val i j ∈ S := by
    rw [show A = M.systemMatrix h.basis from rfl, coe_systemMatrix_inv_eq_toMatrix,
      Basis.toMatrix_apply, Function.comp_apply]
    exact hS _ (hf i j)
  obtain ⟨B, hB⟩ :=
    (Matrix.GeneralLinearGroup.mem_range_map_val_iff_inv_det_mem S A⁻¹).mpr
      ⟨he, by rw [map_inv, inv_inv, Matrix.GeneralLinearGroup.val_det_apply]; exact hS _ hd.ge⟩
  have hσ (z : K) : z ∈ S.toSubring ↔ σ z ∈ S.toSubring :=
    ⟨v.val.mem_of_le_of_mem (S := S.toSubring) hS (v.prop (ofAdd 1) z).ge,
      v.val.mem_of_le_of_mem (S := S.toSubring) hS (v.prop (ofAdd 1) z).le⟩
  let ρ := RingEquiv.restrict σ S.toSubring S.toSubring hσ
  have hs : Function.Surjective (algebraMap R S) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, hr⟩ := RingHom.mem_range'.mp (memS.mp hz)
    exact ⟨r, Subtype.ext ((Subalgebra.coe_algebraMap S r).trans hr)⟩
  rw [← Submodule.restrictScalars_span R S hs]
  have hρ : Function.Semiconj (algebraMap S K) ρ σ := by
    intro z
    rw [Subalgebra.algebraMap_apply, Subalgebra.algebraMap_apply]
    exact RingEquiv.restrict_apply_coe σ S.toSubring S.toSubring hσ z
  apply invariant_span_of_systemMatrix_eq_map hρ h.basis B⁻¹
  rw [map_inv, ← inv_inj, inv_inv]
  exact hB.symm

/-- A cyclic module with full multiplicity at zero admits an invariant lattice
over the valuation ring, without a discreteness assumption. -/
theorem hasInvariantLattice_of_slopeMultiplicity_zero_eq
    (hm : M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) 0 = n) :
    M.HasInvariantLattice (τ := σ) v.val.toValuation.integer := by
  let R := v.val.toValuation.integer
  refine hasInvariantLattice_iff.mpr ⟨Submodule.span R (Set.range h.basis), inferInstance,
    invariant_span_of_slopeMultiplicity_zero_eq v h ?_ hm⟩
  exact fun z hz ↦ ⟨⟨z, (AddValuation.mem_integer_toValuation_iff v.val).mpr hz⟩, rfl⟩

end TauCeti.FrobeniusModuleCat

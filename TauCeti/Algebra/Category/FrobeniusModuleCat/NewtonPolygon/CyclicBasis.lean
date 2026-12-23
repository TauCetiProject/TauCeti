/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon
public import TauCeti.LinearAlgebra.Matrix.Determinant.AddValuation
import TauCeti.LinearAlgebra.Determinant.Update
import Mathlib.Tactic.Linarith

/-!
# Newton slopes from a weighted cyclic basis

The cyclic determinant measures the loss in passing from entrywise growth bounds
to coefficient bounds on the cyclic operator. Cramer's rule compares the determinant
of the first iterates with the determinant after moving one column to the next iterate.
If the determinant attains the bound, the coefficients lie above the predicted line.
When the constant term also lies on this line the Newton face has full width.

Conversely, full multiplicity at `t` gives such a basis with weights `-i * t`
(`slopeMultiplicity_eq_iff_exists_weighted_basis`). At zero slope this is equivalent
to integrality of Frobenius in the cyclic basis and valuation zero of the system
determinant (`slopeMultiplicity_zero_eq_iff_cyclicBasis`).
-/

public section

open CategoryTheory Module Multiplicative SkewMonoidAlgebra

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
attribute [local instance] skewLaurentNatAction

open scoped ChangeOfRings
universe u
variable {K : Type u} [Field K] [MulSemiringAction (Multiplicative ℤ) K]
local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))

variable (v : ShiftInvariantValuation K) {M : FrobeniusModuleCat
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ)) : K →+* K)}
    {n : ℕ} {x : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n x)

/-- Moving column `j` to the next iterate increases its lower bound by at least
`(n - j) * t` whenever all row slopes are at least `t`. -/
theorem le_valuation_det_mul_cyclicOperator_coeff (B : Basis (Fin n) K M.carrier)
    (b s : Fin n → ℝ)
    (hD : ∀ i j, B.repr (M.frobenius (B j)) i ≠ 0 →
      ↑(b i - b j + s i) ≤ v.val (B.repr (M.frobenius (B j)) i) ∧ s i ≤ s j)
    (hx : ∀ i, ↑(b i) ≤ v.val (B.repr x i)) (t : ℝ) (ht : ∀ i, t ≤ s i) (j : Fin n) :
    ↑((∑ i, b i) + ((n : ℝ) - 1) / 2 * ∑ i, s i - (∑ i, ∑ k, |s i - s k|) / 4 +
      ((n : ℝ) - j.val) * t) ≤ v.val (B.det h.basis * (cyclicOperator h).coeff j.val) := by
  rw [coeff_cyclicOperator, dite_eq_left j.isLt, mul_neg, AddValuation.map_neg,
    ← Basis.coord_apply, Basis.det_mul_coord_eq_det_update, Basis.det_apply]
  let d : Fin n → ℝ := fun k ↦ if k = j then ((n : ℝ) - j.val) * t else 0
  rw [show ((n : ℝ) - j.val) * t = ∑ k, d k by simp [d]]
  apply Matrix.le_addValuation_det_of_affine_le_add v.val _ b s d
  intro i k
  have hg := B.le_addValuation_repr_iterate v.val (σ : K →+* K)
    (fun z ↦ (v.prop (ofAdd (1 : ℤ)) z).symm.le) M.frobenius b s hD x hx
  rw [Basis.toMatrix_apply]
  by_cases hk : k = j
  · subst k
    rw [Function.update_self]
    refine le_trans ?_ (hg n i)
    rw [WithTop.coe_le_coe]
    simp only [d, ite_true]
    nlinarith [ht i, show (j.val : ℝ) < n by exact_mod_cast j.isLt]
  · rw [Function.update_of_ne hk, h.basis_apply_frobenius]
    simpa only [d, ite_eq_right hk, add_zero] using hg k.val i

/-- A cyclic relation whose endpoints lie on the line of slope `-t` and whose other
coefficients lie above it has full slope multiplicity at `t`. -/
theorem slopeMultiplicity_eq_of_le_valuation_cyclicOperator_coeff (t : ℝ)
    (h0 : v.val ((cyclicOperator h).coeff 0) = ↑((n : ℝ) * t))
    (hc : ∀ j : Fin n, ↑(((n : ℝ) - j.val) * t) ≤ v.val ((cyclicOperator h).coeff j.val)) :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n := by
  let P := SkewPolynomial.toLaurent K (cyclicOperator h)
  have he (j : ℕ) : P.coeff (ofAdd (j : ℤ)) = (cyclicOperator h).coeff j :=
    SkewPolynomial.coeff_toLaurent_natCast _ _
  have hb (j : ℤ) (hj : P.coeff (ofAdd j) ≠ 0) : 0 ≤ j ∧ j ≤ n := by
    have H := laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hj
    simpa only [P, laurentInfDegree_toLaurent_cyclicOperator,
      laurentSupDegree_toLaurent_cyclicOperator] using H
  have hn : v.val (P.coeff (ofAdd (n : ℤ))) = ↑((n : ℝ) * t + -t * (n : ℤ)) := by
    rw [he, coeff_cyclicOperator_self, AddValuation.map_one, Int.cast_natCast, neg_mul, mul_comm t,
      add_neg_cancel, WithTop.coe_zero]
  have hs : intSupportingValue (fun i ↦ v.val (P.coeff (ofAdd i))) (-t) = ↑((n : ℝ) * t) := by
    refine intSupportingValue_eq_of_forall_le_of_eq ?_ hn
    intro i
    by_cases hz : P.coeff (ofAdd i) = 0
    · simp [hz]
    obtain ⟨hl, hu⟩ := hb i hz
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    by_cases hj : j = n
    · subst j; exact hn.ge
    rw [he, Int.cast_natCast, neg_mul, mul_comm t, ← sub_eq_add_neg, ← sub_mul]
    exact hc ⟨j, by omega⟩
  have hl : IsLeast (P.newtonFace v.val (-t)) 0 := by
    refine ⟨(mem_newtonFace_iff_of_intSupportingValue_eq hs).mpr ?_, fun i hi ↦
      (hb i (coeff_ne_zero_of_mem_newtonFace hi)).1⟩
    simpa using (congrArg v.val (he 0)).trans h0
  have hu : IsGreatest (P.newtonFace v.val (-t)) (n : ℤ) :=
    ⟨(mem_newtonFace_iff_of_intSupportingValue_eq hs).mpr hn, fun i hi ↦
      (hb i (coeff_ne_zero_of_mem_newtonFace hi)).2⟩
  rw [slopeMultiplicity_eq_of_isCyclicVector v h,
    newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu, sub_zero, Int.toNat_natCast]

/-- The excess valuation of the cyclic determinant above the row bound is nonnegative.
It bounds the possible shortfall of every coefficient below the predicted line. -/
theorem exists_nonneg_le_valuation_cyclicOperator_coeff
    (B : Basis (Fin n) K M.carrier) (b s : Fin n → ℝ)
    (hD : ∀ i j, B.repr (M.frobenius (B j)) i ≠ 0 →
      ↑(b i - b j + s i) ≤ v.val (B.repr (M.frobenius (B j)) i) ∧ s i ≤ s j)
    (hx : ∀ i, ↑(b i) ≤ v.val (B.repr x i)) (t : ℝ) (ht : ∀ i, t ≤ s i) :
    ∃ d : ℝ, 0 ≤ d ∧
        v.val (B.det h.basis) =
          ↑((∑ i, b i) + ((n : ℝ) - 1) / 2 * ∑ i, s i - (∑ i, ∑ k, |s i - s k|) / 4 + d) ∧
        ∀ j : Fin n, ↑(((n : ℝ) - j.val) * t - d) ≤ v.val ((cyclicOperator h).coeff j.val) := by
  let c := (∑ i, b i) + ((n : ℝ) - 1) / 2 * ∑ i, s i - (∑ i, ∑ k, |s i - s k|) / 4
  have hl : ↑c ≤ v.val (B.det h.basis) := by
    rw [show ⇑h.basis = fun i ↦ M.frobenius^[i.val] x from funext h.basis_apply_frobenius]
    exact B.le_addValuation_det_iterate v.val (σ : K →+* K)
      (fun z ↦ (v.prop (ofAdd (1 : ℤ)) z).symm.le) M.frobenius b s hD x hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    ((AddValuation.ne_top_iff v.val).mpr (B.isUnit_det h.basis).ne_zero)
  rw [← hr, WithTop.coe_le_coe] at hl
  refine ⟨r - c, sub_nonneg.mpr hl, ?_, fun j ↦ ?_⟩
  · rw [← hr, WithTop.coe_eq_coe]
    exact (add_sub_cancel c r).symm
  have hu := le_valuation_det_mul_cyclicOperator_coeff v h B b s hD hx t ht j
  rw [AddValuation.map_mul, ← hr] at hu
  apply WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := r))
  rw [← WithTop.coe_add, show r + (((n : ℝ) - j.val) * t - (r - c)) =
    c + ((n : ℝ) - j.val) * t by ring]
  exact hu

/-- A full-width Newton face forces the two endpoint contacts and the affine
lower bound on every intermediate coefficient. -/
theorem valuation_cyclicOperator_coeff_of_slopeMultiplicity_eq (t : ℝ)
    (hm : M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n) :
    v.val ((cyclicOperator h).coeff 0) = ↑((n : ℝ) * t) ∧
      ∀ j : Fin n, ↑(((n : ℝ) - j.val) * t) ≤ v.val ((cyclicOperator h).coeff j.val) := by
  let P := SkewPolynomial.toLaurent K (cyclicOperator h)
  let F := P.newtonFace v.val (-t)
  have he (j : ℕ) : P.coeff (ofAdd (j : ℤ)) = (cyclicOperator h).coeff j :=
    SkewPolynomial.coeff_toLaurent_natCast _ _
  have hb (j : ℤ) (hj : j ∈ F) : 0 ≤ j ∧ j ≤ n := by
    have H := laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero
      (coeff_ne_zero_of_mem_newtonFace hj)
    simpa only [P, laurentInfDegree_toLaurent_cyclicOperator,
      laurentSupDegree_toLaurent_cyclicOperator] using H
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace
    (toLaurent_cyclicOperator_ne_zero h) v.val (-t)
  rw [slopeMultiplicity_eq_of_isCyclicVector v h, newtonSlopeMultiplicity_def] at hm
  change (sSup F - sInf F).toNat = n at hm
  have ha := hb _ hl.1
  have hz := hb _ hu.1
  change 0 ≤ sInf F ∧ sInf F ≤ n at ha
  change 0 ≤ sSup F ∧ sSup F ≤ n at hz
  have hn : (n : ℤ) ∈ F := (show sSup F = n by omega) ▸ (show sSup F ∈ F from hu.1)
  have h0 : (0 : ℤ) ∈ F := (show sInf F = 0 by omega) ▸ (show sInf F ∈ F from hl.1)
  obtain ⟨c, hc, hn'⟩ := mem_newtonFace.mp hn
  rw [he, coeff_cyclicOperator_self, AddValuation.map_one, Int.cast_natCast,
    ← WithTop.coe_zero, WithTop.coe_eq_coe] at hn'
  have heq : c = (n : ℝ) * t := by linarith
  subst c
  constructor
  · have H := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mp h0
    simpa using (congrArg v.val (he 0)).symm.trans (by simpa using H)
  · intro j
    have H := coe_le_intSupportingValue_iff.mp hc.ge (j.val : ℤ)
    rw [he, Int.cast_natCast, neg_mul, mul_comm t, ← sub_eq_add_neg, ← sub_mul] at H
    exact H

private theorem sum_cyclic_weights (n : ℕ) (t : ℝ) :
    (∑ i : Fin n, -((i.val : ℝ) * t)) + ((n : ℝ) - 1) / 2 * (n * t) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith

/-- At slope `t`, a cyclic basis has weights `-i * t` making Frobenius raise the
weight cutoff by `t`. -/
theorem le_valuation_frobenius_cyclicBasis_of_slopeMultiplicity_eq (t : ℝ)
    (hm : M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n)
    (i j : Fin n) (hne : h.basis.repr (M.frobenius (h.basis j)) i ≠ 0) :
    ↑(-((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t) ≤
      v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  rw [h.basis_apply_frobenius, ← Function.iterate_succ_apply' M.frobenius j.val x] at hne ⊢
  by_cases hj : j.val + 1 < n
  · let k : Fin n := ⟨j.val + 1, hj⟩
    rw [← h.basis_apply_frobenius k, Basis.repr_self, Finsupp.single_apply] at hne ⊢
    have hi : k = i := by_contra fun hn ↦ hne (ite_eq_right (Ne.symm hn))
    subst i
    simp [k, AddValuation.map_one, add_mul]
  · have H := (valuation_cyclicOperator_coeff_of_slopeMultiplicity_eq v h t hm).2 i
    rw [coeff_cyclicOperator, dite_eq_left i.isLt, AddValuation.map_neg] at H
    have he : j.val.succ = n := by omega
    rw [he, show -((i.val : ℝ) * t) - -((j.val : ℝ) * t) + t = ((n : ℝ) - i.val) * t by
      rw [← congrArg (Nat.cast : ℕ → ℝ) he, Nat.cast_succ]; ring]
    exact H

/-- A cyclic module has full multiplicity at `t` exactly when the endpoint has degree
`n * t` and there is a weighted basis with Frobenius growth at least `t` for which
the cyclic determinant attains the valuation bound. -/
theorem slopeMultiplicity_eq_iff_exists_weighted_basis (t : ℝ) :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) t = n ↔
      v.val ((cyclicOperator h).coeff 0) = ↑((n : ℝ) * t) ∧
      ∃ (B : Basis (Fin n) K M.carrier) (b : Fin n → ℝ),
        (∀ i j, B.repr (M.frobenius (B j)) i ≠ 0 →
          ↑(b i - b j + t) ≤ v.val (B.repr (M.frobenius (B j)) i)) ∧
        (∀ i, ↑(b i) ≤ v.val (B.repr x i)) ∧
        v.val (B.det h.basis) = ↑((∑ i, b i) + ((n : ℝ) - 1) / 2 * (n * t)) := by
  constructor
  · intro hm
    refine ⟨(valuation_cyclicOperator_coeff_of_slopeMultiplicity_eq v h t hm).1,
      h.basis, fun i ↦ -((i.val : ℝ) * t),
      le_valuation_frobenius_cyclicBasis_of_slopeMultiplicity_eq v h t hm, ?_, ?_⟩
    · intro i
      let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      have he : x = h.basis z := by rw [h.basis_apply_frobenius]; rfl
      rw [congrArg h.basis.repr he, Basis.repr_self, Finsupp.single_apply]
      split
      · rename_i hi; simp [show i.val = 0 from congrArg Fin.val hi, AddValuation.map_one]
      · simp
    · rw [Basis.det_self, AddValuation.map_one, sum_cyclic_weights, WithTop.coe_zero]
  · rintro ⟨h0, B, b, hD, hx, hd⟩
    obtain ⟨d, _, he, hc⟩ := exists_nonneg_le_valuation_cyclicOperator_coeff v h B b
      (fun _ ↦ t) (fun i j hne ↦ ⟨hD i j hne, le_rfl⟩) hx t (fun _ ↦ le_rfl)
    simp only [hd, sub_self, abs_zero, Finset.sum_const_zero, zero_div, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      WithTop.coe_eq_coe] at he
    have hz : d = 0 := by linarith
    apply slopeMultiplicity_eq_of_le_valuation_cyclicOperator_coeff v h t h0
    simpa only [hz, sub_zero] using hc

/-- A cyclic module has only slope zero exactly when Frobenius preserves the
lattice of its cyclic basis and the system determinant has valuation zero. -/
theorem slopeMultiplicity_zero_eq_iff_cyclicBasis :
    M.slopeMultiplicity v (hasCyclicPresentation_of_isCyclicVector h) 0 = n ↔
      v.val (M.systemMatrix h.basis).val.det = 0 ∧
      ∀ i j, 0 ≤ v.val (h.basis.repr (M.frobenius (h.basis j)) i) := by
  have he := newtonDegree_eq_untop₀_valuation_cyclicOperator_coeff_zero v h
  rw [newtonDegree_eq_neg_untop₀_valuation_det_systemMatrix_of_isCyclicVector v h h.basis] at he
  have hdet := v.val.ne_top_of_isUnit ((M.systemMatrix h.basis).isUnit.map Matrix.detMonoidHom)
  have hconst := (AddValuation.ne_top_iff v.val).mpr (coeff_cyclicOperator_zero_ne_zero h)
  constructor
  · intro hm
    have hc := (valuation_cyclicOperator_coeff_of_slopeMultiplicity_eq v h 0 hm).1
    simp only [mul_zero, WithTop.coe_zero] at hc
    constructor
    · rw [hc, WithTop.untop₀_zero, neg_eq_zero] at he
      exact (WithTop.untop₀_eq_zero.mp he).resolve_right hdet
    intro i j
    by_cases hz : h.basis.repr (M.frobenius (h.basis j)) i = 0
    · simp [hz]
    simpa using le_valuation_frobenius_cyclicBasis_of_slopeMultiplicity_eq v h 0 hm i j hz
  · rintro ⟨hd, hF⟩
    rw [hd, WithTop.untop₀_zero, neg_zero] at he
    apply (slopeMultiplicity_eq_iff_exists_weighted_basis v h 0).mpr
    refine ⟨?_, h.basis, fun _ ↦ 0, fun i j _ ↦ by simpa using hF i j, ?_, ?_⟩
    · rw [mul_zero, WithTop.coe_zero]
      exact (WithTop.untop₀_eq_zero.mp he.symm).resolve_right hconst
    · intro i
      let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      have hx : x = h.basis z := by rw [h.basis_apply_frobenius]; rfl
      rw [congrArg h.basis.repr hx, Basis.repr_self, Finsupp.single_apply]
      split <;> simp [AddValuation.map_one]
    · simp [Basis.det_self, AddValuation.map_one]

end TauCeti.FrobeniusModuleCat

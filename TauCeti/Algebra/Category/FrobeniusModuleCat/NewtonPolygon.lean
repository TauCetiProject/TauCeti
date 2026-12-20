/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.CyclicVector
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Companion
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Presentation
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Module
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Polygon
import Mathlib.CategoryTheory.Abelian.ShortExact
import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Newton slopes and degree of difference modules

For a difference module `M` over a commutative ring `K` with a `Multiplicative ℤ`-action and
an additive valuation `v : AddValuation K (WithTop ℝ)`, the *slope multiplicity*
`M.slopeMultiplicity v μ` reads off the horizontal length of the lower Newton face of a cyclic
presentation `D ⧸ D P` at geometric slope `-μ`, and `M.newtonDegree v` is the slope-weighted sum
`∑ᶠ μ, μ * M.slopeMultiplicity v μ`.

Over a field whose shift preserves `v`, the multiplicities are independent of the cyclic
presentation (`slopeMultiplicity_eq_of_cyclicPresentation`) and invariant under isomorphism
(`slopeMultiplicity_eq_of_iso`). For a finite-dimensional module over an infinite-order shift,
the cyclic vector theorem supplies a presentation and yields:

* `finite_support_slopeMultiplicity` and `exists_rat_eq_and_den_dvd_slopeMultiplicity`;
* `finsum_slopeMultiplicity_eq_finrank`: the multiplicities sum to `finrank K M.carrier`;
* `newtonDegree_eq_neg_val_det_systemMatrix`: `M.newtonDegree v = -(v (det A)).untop₀` for any
  basis and system matrix `A`;
* `slopeMultiplicity_eq_add_of_shortExact` and `slopeMultiplicity_biprod` (and for degrees);
* `slopeMultiplicity_extendScalars` and `newtonDegree_extendScalars`: valuation scaling by `r > 0`
  multiplies slopes and degree by `r`;
* `slopeMultiplicity_ofCompanion`: the companion system of `p` has the slopes of `p`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1 and Theorem 2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public noncomputable section

open CategoryTheory Limits Module Multiplicative SkewMonoidAlgebra
open scoped ChangeOfRings ZeroObject

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
attribute [local instance] skewLaurentNatAction

/-! ### Slope multiplicities and presentation independence -/

section Defs

variable {K : Type u} [CommRing K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "Diff" => FrobeniusModuleCat (σ : K →+* K)
local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

/-- The multiplicity of the slope `μ` of a difference module `M` with respect to an additive
valuation `v`. It is read at geometric slope `-μ` from a cyclic presentation `D ⧸ D P` when one
exists, and is zero otherwise. -/
def slopeMultiplicity (v : AddValuation K (WithTop ℝ)) (M : Diff) (μ : ℝ) : ℕ :=
  open Classical in
  if h : ∃ P : D, Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M)
  then h.choose.newtonSlopeMultiplicity v (-μ)
  else 0

/-- The Newton degree of a difference module `M`, defined as the slope-weighted sum of its
slope multiplicities. -/
def newtonDegree (v : AddValuation K (WithTop ℝ)) (M : Diff) : ℝ :=
  ∑ᶠ μ : ℝ, μ * (M.slopeMultiplicity v μ : ℝ)

theorem newtonDegree_def (v : AddValuation K (WithTop ℝ)) (M : Diff) :
    M.newtonDegree v = ∑ᶠ μ : ℝ, μ * (M.slopeMultiplicity v μ : ℝ) := (rfl)

end Defs

section Field

variable {K : Type u} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "Diff" => FrobeniusModuleCat (σ : K →+* K)
local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

/-- Slope multiplicities are independent of the chosen cyclic presentation when the shift
preserves the valuation. -/
theorem slopeMultiplicity_eq_of_cyclicPresentation
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {P : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M) (μ : ℝ) :
    M.slopeMultiplicity v μ = P.newtonSlopeMultiplicity v (-μ) := by
  have hex : ∃ Q : D,
      Nonempty ((D ⧸ Ideal.span {Q}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M) := ⟨P, ⟨e⟩⟩
  rw [slopeMultiplicity, dite_eq_left hex]
  obtain ⟨e'⟩ := hex.choose_spec
  exact newtonSlopeMultiplicity_eq_of_quotientEquiv hv (e'.trans e.symm) (-μ)

/-- Slope multiplicities can be read from the cyclic operator of any cyclic vector. -/
theorem slopeMultiplicity_eq_of_isCyclicVector
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) (μ : ℝ) :
    M.slopeMultiplicity v μ =
      (SkewPolynomial.toLaurent K (cyclicOperator h)).newtonSlopeMultiplicity v (-μ) :=
  slopeMultiplicity_eq_of_cyclicPresentation hv (cyclicPresentation h) μ

/-- Isomorphic difference modules have identical slope multiplicities. -/
theorem slopeMultiplicity_eq_of_iso
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M N : Diff} (e : M ≅ N) (μ : ℝ) :
    M.slopeMultiplicity v μ = N.slopeMultiplicity v μ := by
  let eD : (skewLaurentEquivalence K).functor.obj M ≃ₗ[D]
      (skewLaurentEquivalence K).functor.obj N :=
    ((skewLaurentEquivalence K).functor.mapIso e).toLinearEquiv
  by_cases hM : ∃ P : D,
      Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M)
  · obtain ⟨P, ⟨φ⟩⟩ := hM
    rw [slopeMultiplicity_eq_of_cyclicPresentation hv φ,
      slopeMultiplicity_eq_of_cyclicPresentation hv (φ.trans eD)]
  · have hN : ¬ ∃ P : D,
        Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj N) := by
      rintro ⟨P, ⟨φ⟩⟩
      exact hM ⟨P, ⟨φ.trans eD.symm⟩⟩
    rw [slopeMultiplicity, dite_eq_right hM, slopeMultiplicity, dite_eq_right hN]

/-- Isomorphic difference modules have the same Newton degree. -/
theorem newtonDegree_eq_of_iso
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M N : Diff} (e : M ≅ N) :
    M.newtonDegree v = N.newtonDegree v :=
  finsum_congr fun μ ↦ by rw [slopeMultiplicity_eq_of_iso hv e μ]

/-- Any subsingleton difference module has zero multiplicity at every slope. -/
theorem slopeMultiplicity_of_subsingleton
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} [Subsingleton M.carrier] (μ : ℝ) :
    M.slopeMultiplicity v μ = 0 := by
  have : Subsingleton (D ⧸ Ideal.span {(1 : D)}) :=
    Submodule.subsingleton_quotient_span_singleton_of_isUnit isUnit_one
  have : Subsingleton ((skewLaurentEquivalence K).functor.obj M) :=
    M.skewLaurentObjAddEquiv.symm.injective.subsingleton
  let e : (D ⧸ Ideal.span {(1 : D)}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  rw [slopeMultiplicity_eq_of_cyclicPresentation hv e μ, newtonSlopeMultiplicity_one]

/-- The zero difference module has zero multiplicity at every slope. -/
@[simp]
theorem slopeMultiplicity_zero
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) (μ : ℝ) :
    (0 : Diff).slopeMultiplicity v μ = 0 := by
  have : Subsingleton ((0 : Diff).carrier) :=
    ModuleCat.subsingleton_of_isZero ((forget _).map_isZero (isZero_zero Diff))
  exact slopeMultiplicity_of_subsingleton hv μ

/-- Any subsingleton difference module has Newton degree zero. -/
theorem newtonDegree_of_subsingleton
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} [Subsingleton M.carrier] : M.newtonDegree v = 0 := by
  simp [newtonDegree_def, slopeMultiplicity_of_subsingleton hv]

/-- The zero difference module has Newton degree zero. -/
@[simp]
theorem newtonDegree_zero
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) :
    (0 : Diff).newtonDegree v = 0 := by
  simp [newtonDegree_def, slopeMultiplicity_zero hv]

/-! ### Support finiteness, rank sum, determinant formula, and rationality -/

/-- Only finitely many slopes of a difference module have positive multiplicity. -/
theorem finite_support_slopeMultiplicity (v : AddValuation K (WithTop ℝ)) (M : Diff) :
    (Function.support (M.slopeMultiplicity v)).Finite := by
  unfold slopeMultiplicity
  split_ifs with h
  · exact (finite_support_newtonSlopeMultiplicity h.choose v).preimage
      (Equiv.neg ℝ).injective.injOn
  · simp [Function.support]

/-- For an integer-valued valuation, every slope of positive multiplicity is rational and its
reduced denominator divides its multiplicity. -/
theorem exists_rat_eq_and_den_dvd_slopeMultiplicity
    {v : AddValuation K (WithTop ℝ)}
    (hint : ∀ x : K, x ≠ 0 → ∃ z : ℤ, v x = ((z : ℝ) : WithTop ℝ))
    {M : Diff} {μ : ℝ} (hμ : M.slopeMultiplicity v μ ≠ 0) :
    ∃ q : ℚ, (q : ℝ) = μ ∧ q.den ∣ M.slopeMultiplicity v μ := by
  unfold slopeMultiplicity at hμ ⊢
  split_ifs at hμ ⊢ with h
  · obtain ⟨q, hq, hdvd⟩ := exists_rat_eq_and_den_dvd_newtonSlopeMultiplicity hint hμ
    exact ⟨-q, by push_cast; linarith, by simpa [Rat.neg_den] using hdvd⟩
  · exact (hμ rfl).elim

private theorem laurent_cyclicOperator_props
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    let P := SkewPolynomial.toLaurent K (cyclicOperator h)
    P ≠ 0 ∧ P.laurentInfDegree = 0 ∧ P.laurentSupDegree = n ∧ P.degWidth = n := by
  let P := SkewPolynomial.toLaurent K (cyclicOperator h)
  have hlead : P.coeff (ofAdd (n : ℤ)) = 1 := by simp [P]
  have hP0 : P ≠ 0 := by rintro hz; rw [hz] at hlead; simp at hlead
  have hconst : P.coeff (ofAdd 0) ≠ 0 := by
    rw [show (ofAdd (0 : ℤ) : Multiplicative ℤ) = ofAdd ((0 : ℕ) : ℤ) by rfl,
      SkewPolynomial.coeff_toLaurent_natCast]
    exact coeff_cyclicOperator_zero_ne_zero h
  have hinf : P.laurentInfDegree = 0 :=
    (laurentInfDegree_eq_iff hP0).mpr ⟨hconst, fun i hi ↦
      SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ hi⟩
  have hsup : P.laurentSupDegree = n :=
    (laurentSupDegree_eq_iff hP0).mpr ⟨by simp [hlead], fun i hi ↦ by
      rw [SkewPolynomial.coeff_toLaurent_of_nonneg _ (by omega)]
      exact coeff_cyclicOperator_eq_zero_of_lt h (by omega)⟩
  have hw : P.degWidth = n := by
    rw [degWidth_eq_toNat_sub, hsup, hinf, sub_zero, Int.toNat_natCast]
  exact ⟨hP0, hinf, hsup, hw⟩

/-- For a cyclic vector of length `n`, the slope multiplicities sum to `n`. -/
theorem finsum_slopeMultiplicity_eq_of_isCyclicVector
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    ∑ᶠ μ : ℝ, M.slopeMultiplicity v μ = n := by
  simp_rw [slopeMultiplicity_eq_of_isCyclicVector hv h]
  have hcomp := finsum_comp_equiv (Equiv.neg ℝ)
    (f := (SkewPolynomial.toLaurent K (cyclicOperator h)).newtonSlopeMultiplicity v)
  simp only [Equiv.neg_apply] at hcomp
  rw [hcomp, finsum_newtonSlopeMultiplicity_eq_degWidth]
  exact (laurent_cyclicOperator_props h).2.2.2

/-- The slope multiplicities of a finite-dimensional difference module sum to its rank. -/
theorem finsum_slopeMultiplicity_eq_finrank
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ) (M : Diff) [FiniteDimensional K M.carrier] :
    ∑ᶠ μ : ℝ, M.slopeMultiplicity v μ = finrank K M.carrier := by
  obtain ⟨e, he⟩ := exists_cyclicVector M hσ
  exact finsum_slopeMultiplicity_eq_of_isCyclicVector hv he

private theorem det_systemMatrix_reindex (M : Diff)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K M.carrier) (e : ι ≃ κ) :
    (M.systemMatrix (b.reindex e)).val.det = (M.systemMatrix b).val.det := by
  let A := M.systemMatrix b
  let U : GL κ K :=
    { val := Matrix.reindex e e A.val
      inv := Matrix.reindex e e A.inv
      val_inv := by
        simp only [Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv A.val A.inv e.symm e.symm e.symm, A.val_inv,
          Matrix.submatrix_one_equiv]
      inv_val := by
        simp only [Matrix.reindex_apply]
        rw [Matrix.submatrix_mul_equiv A.inv A.val e.symm e.symm e.symm, A.inv_val,
          Matrix.submatrix_one_equiv] }
  have hU : M.systemMatrix (b.reindex e) = U :=
    (M.systemMatrix_eq_iff (b.reindex e) U).mpr fun k ↦ by
      rw [Basis.reindex_apply, M.frobenius_basis b (e.symm k)]
      exact Fintype.sum_equiv e (fun j ↦ (A⁻¹).val j (e.symm k) • b j)
        (fun j' ↦ (U⁻¹).val j' k • (b.reindex e) j') fun j ↦ by
          simp [U, Units.inv_mk, Matrix.reindex_apply, Basis.reindex_apply]
  rw [hU, Matrix.det_reindex_self]

/-- The valuation of the determinant of the system matrix is independent of the choice of basis
when the shift preserves the valuation. -/
theorem val_det_systemMatrix_eq
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (M : Diff) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K M.carrier) (b' : Basis κ K M.carrier) :
    v (M.systemMatrix b).val.det = v (M.systemMatrix b').val.det := by
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← finrank_eq_card_basis b', ← finrank_eq_card_basis b]
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard
  rw [← det_systemMatrix_reindex M b' e]
  have hdet := congrArg v (det_systemMatrix_mul_det_basis_toMatrix (b'.reindex e) b)
  have hσv : v ((σ : K →+* K) (b.toMatrix (b'.reindex e)).det) =
      v (b.toMatrix (b'.reindex e)).det := hv (ofAdd (1 : ℤ)) _
  rw [v.map_mul, v.map_mul, hσv] at hdet
  have hne : v (b.toMatrix (b'.reindex e)).det ≠ ⊤ :=
    v.ne_top_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp
      ⟨⟨b.toMatrix (b'.reindex e), (b'.reindex e).toMatrix b,
        b.toMatrix_mul_toMatrix_flip (b'.reindex e),
        (b'.reindex e).toMatrix_mul_toMatrix_flip b⟩, rfl⟩).ne_zero
  exact WithTop.add_right_cancel hne (by simpa only [add_comm] using hdet)

/-- For a cyclic vector of positive length, the Newton degree equals the valuation of the constant
coefficient of its cyclic operator. -/
private theorem newtonDegree_eq_untop_val_coeff_zero
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {m : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom (m + 1) e) :
    M.newtonDegree v = (v ((cyclicOperator h).coeff 0)).untop₀ := by
  obtain ⟨_, hinf, hsup, _⟩ := laurent_cyclicOperator_props h
  rw [newtonDegree_def]
  simp_rw [slopeMultiplicity_eq_of_isCyclicVector hv h]
  let f : ℝ → ℝ := fun τ ↦
    τ * ((SkewPolynomial.toLaurent K (cyclicOperator h)).newtonSlopeMultiplicity v τ : ℝ)
  have hrewrite : (fun μ : ℝ ↦
        μ * ((SkewPolynomial.toLaurent K (cyclicOperator h)).newtonSlopeMultiplicity v (-μ)
          : ℝ)) = fun μ : ℝ ↦ -f (-μ) := by funext μ; dsimp [f]; ring
  rw [hrewrite, finsum_neg_distrib]
  have hcomp := finsum_comp_equiv (Equiv.neg ℝ) (f := f)
  simp only [Equiv.neg_apply] at hcomp
  rw [hcomp]
  dsimp [f]
  rw [finsum_mul_newtonSlopeMultiplicity, hsup, hinf,
    show (ofAdd (0 : ℤ) : Multiplicative ℤ) = ofAdd ((0 : ℕ) : ℤ) from rfl,
    SkewPolynomial.coeff_toLaurent_natCast, SkewPolynomial.coeff_toLaurent_natCast,
    coeff_cyclicOperator_self, v.map_one, WithTop.untop₀_zero, zero_sub, neg_neg]

/-- For a cyclic vector of length `n`, the Newton degree equals `-v(det A)` for any basis and
system matrix `A`. -/
theorem newtonDegree_eq_neg_val_det_systemMatrix_of_isCyclicVector
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K M.carrier) :
    M.newtonDegree v = -(v (M.systemMatrix b).val.det).untop₀ := by
  rw [val_det_systemMatrix_eq hv M b h.basis]
  cases n with
  | zero =>
    have : FiniteDimensional K M.carrier := Module.Finite.of_basis h.basis
    have : Subsingleton M.carrier := by
      have := finrank_eq_card_basis h.basis
      simp only [Fintype.card_fin] at this
      exact Module.finrank_zero_iff.mp this
    rw [newtonDegree_of_subsingleton hv]
    have hdet : (M.systemMatrix h.basis).val.det = 1 := by simp [Matrix.det_isEmpty]
    rw [hdet, v.map_one]
    simp
  | succ m =>
    have hdeg := newtonDegree_eq_untop_val_coeff_zero hv h
    have hcomp : ((M.systemMatrix h.basis)⁻¹).val = (cyclicOperator h).companion (m + 1) :=
      (systemMatrix_inv_val_eq_companion_iff (cyclicOperator h) h).mpr fun i ↦ by
        simp [coeff_cyclicOperator, i.isLt]
    have hdet_inv : v (((M.systemMatrix h.basis)⁻¹).val.det) =
        v ((cyclicOperator h).coeff 0) := by
      rw [hcomp, SkewPolynomial.det_companion_succ, v.map_mul, v.map_pow, v.map_neg, v.map_one]
      simp
    have hmul : v (((M.systemMatrix h.basis)⁻¹).val.det) +
        v (M.systemMatrix h.basis).val.det = 0 := by
      rw [← v.map_mul, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, v.map_one]
    have hne1 : v (((M.systemMatrix h.basis)⁻¹).val.det) ≠ ⊤ :=
      fun ht ↦ by rw [ht, WithTop.top_add] at hmul; exact WithTop.top_ne_zero hmul
    have hne2 : v (M.systemMatrix h.basis).val.det ≠ ⊤ :=
      fun ht ↦ by rw [ht, WithTop.add_top] at hmul; exact WithTop.top_ne_zero hmul
    have huntop : (v (((M.systemMatrix h.basis)⁻¹).val.det)).untop₀ +
        (v (M.systemMatrix h.basis).val.det).untop₀ = 0 := by
      rw [← WithTop.untop₀_add hne1 hne2, hmul]; rfl
    rw [hdeg, ← hdet_inv]
    linarith

/-- For a finite-dimensional difference module over an infinite-order shift, the Newton degree
equals `-v(det A)` for any basis and system matrix `A`. -/
theorem newtonDegree_eq_neg_val_det_systemMatrix
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ) (M : Diff)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K M.carrier) :
    M.newtonDegree v = -(v (M.systemMatrix b).val.det).untop₀ := by
  have : FiniteDimensional K M.carrier := Module.Finite.of_basis b
  obtain ⟨e, he⟩ := exists_cyclicVector M hσ
  exact newtonDegree_eq_neg_val_det_systemMatrix_of_isCyclicVector hv he b

/-! ### Additivity in short exact sequences and direct sums -/

/-- Slope multiplicities are additive in short exact sequences of finite-dimensional difference
modules over an infinite-order shift. -/
theorem slopeMultiplicity_eq_add_of_shortExact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ)
    {S : ShortComplex Diff} (hS : S.ShortExact) [FiniteDimensional K S.X₂.carrier] (μ : ℝ) :
    S.X₂.slopeMultiplicity v μ =
      S.X₁.slopeMultiplicity v μ + S.X₃.slopeMultiplicity v μ := by
  have hSF : (S.map (forget (σ : K →+* K))).ShortExact := hS.map_of_exact (forget (σ : K →+* K))
  have hfinj : Function.Injective S.f.hom.f.hom :=
    (ModuleCat.mono_iff_injective S.f.hom.f).mp hSF.mono_f
  have hgsurj : Function.Surjective S.g.hom.f.hom :=
    (ModuleCat.epi_iff_surjective S.g.hom.f).mp hSF.epi_g
  have : FiniteDimensional K S.X₁.carrier := Module.Finite.of_injective S.f.hom.f.hom hfinj
  have : FiniteDimensional K S.X₃.carrier := Module.Finite.of_surjective S.g.hom.f.hom hgsurj
  have hSD : (S.map (skewLaurentEquivalence K).functor).ShortExact :=
    hS.map_of_exact (skewLaurentEquivalence K).functor
  have hi : Function.Injective ((skewLaurentEquivalence K).functor.map S.f).hom :=
    (ModuleCat.mono_iff_injective _).mp hSD.mono_f
  have hp : Function.Surjective ((skewLaurentEquivalence K).functor.map S.g).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSD.epi_g
  have hex : LinearMap.range ((skewLaurentEquivalence K).functor.map S.f).hom =
      LinearMap.ker ((skewLaurentEquivalence K).functor.map S.g).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker
      (S.map (skewLaurentEquivalence K).functor)).mp hSD.exact
  obtain ⟨e₁, he₁⟩ := exists_cyclicVector S.X₁ hσ
  obtain ⟨e₂, he₂⟩ := exists_cyclicVector S.X₂ hσ
  obtain ⟨e₃, he₃⟩ := exists_cyclicVector S.X₃ hσ
  rw [slopeMultiplicity_eq_of_isCyclicVector hv he₁,
    slopeMultiplicity_eq_of_isCyclicVector hv he₂,
    slopeMultiplicity_eq_of_isCyclicVector hv he₃]
  exact newtonSlopeMultiplicity_eq_add_of_exact hv hi hp hex
    (laurent_cyclicOperator_props he₂).1
    (cyclicPresentation he₁) (cyclicPresentation he₂) (cyclicPresentation he₃) (-μ)

/-- The Newton degree is additive in short exact sequences of finite-dimensional difference
modules over an infinite-order shift. -/
theorem newtonDegree_eq_add_of_shortExact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ)
    {S : ShortComplex Diff} (hS : S.ShortExact) [FiniteDimensional K S.X₂.carrier] :
    S.X₂.newtonDegree v = S.X₁.newtonDegree v + S.X₃.newtonDegree v := by
  have hterm (μ : ℝ) : μ * (S.X₂.slopeMultiplicity v μ : ℝ) =
      μ * (S.X₁.slopeMultiplicity v μ : ℝ) + μ * (S.X₃.slopeMultiplicity v μ : ℝ) := by
    rw [slopeMultiplicity_eq_add_of_shortExact hv hσ hS μ, Nat.cast_add, mul_add]
  have hf1 : (Function.support (fun μ : ℝ ↦ μ * (S.X₁.slopeMultiplicity v μ : ℝ))).Finite :=
    (finite_support_slopeMultiplicity v S.X₁).subset fun μ hμ ↦ fun hz ↦ hμ (by simp [hz])
  have hf3 : (Function.support (fun μ : ℝ ↦ μ * (S.X₃.slopeMultiplicity v μ : ℝ))).Finite :=
    (finite_support_slopeMultiplicity v S.X₃).subset fun μ hμ ↦ fun hz ↦ hμ (by simp [hz])
  simp_rw [newtonDegree_def, hterm]
  exact finsum_add_distrib hf1 hf3

/-- Slope multiplicities are additive on direct sums. -/
theorem slopeMultiplicity_biprod
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ) (M N : Diff)
    [FiniteDimensional K M.carrier] [FiniteDimensional K N.carrier] (μ : ℝ) :
    (M ⊞ N).slopeMultiplicity v μ =
      M.slopeMultiplicity v μ + N.slopeMultiplicity v μ := by
  have : FiniteDimensional K (M ⊞ N).carrier :=
    Module.Finite.of_basis (biprodBasis (Module.finBasis K M.carrier)
      (Module.finBasis K N.carrier))
  exact slopeMultiplicity_eq_add_of_shortExact hv hσ
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact μ

/-- The Newton degree is additive on direct sums. -/
theorem newtonDegree_biprod
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ) (M N : Diff)
    [FiniteDimensional K M.carrier] [FiniteDimensional K N.carrier] :
    (M ⊞ N).newtonDegree v = M.newtonDegree v + N.newtonDegree v := by
  have : FiniteDimensional K (M ⊞ N).carrier :=
    Module.Finite.of_basis (biprodBasis (Module.finBasis K M.carrier)
      (Module.finBasis K N.carrier))
  exact newtonDegree_eq_add_of_shortExact hv hσ
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact

/-! ### Companion systems -/

section Companion

/-- The companion difference module of a monic skew polynomial `p` of degree `n + 1` with unit
constant coefficient has the slopes of `p`. -/
theorem slopeMultiplicity_ofCompanion
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {p : SkewPolynomial K} {n : ℕ}
    (hmonic : p.coeff (n + 1) = 1) (hdeg : ∀ j, n + 1 < j → p.coeff j = 0)
    (h₀ : IsUnit (p.coeff 0)) (μ : ℝ) :
    (MatrixDifferenceSystem.ofCompanion p n (σ : K →+* K) h₀).toFrobeniusModule.slopeMultiplicity
        v μ = (SkewPolynomial.toLaurent K p).newtonSlopeMultiplicity v (-μ) := by
  let M := (MatrixDifferenceSystem.ofCompanion p n (σ : K →+* K) h₀).toFrobeniusModule
  have hcyc : IsCyclicVector K M.frobenius.toAddMonoidHom (n + 1) (Pi.basisFun K (Fin (n + 1)) 0) :=
    MatrixDifferenceSystem.isCyclicVector_ofCompanion p h₀
  rw [slopeMultiplicity_eq_of_isCyclicVector hv hcyc μ]
  have hsum : M.frobenius^[n + 1] (Pi.basisFun K (Fin (n + 1)) 0) =
      ∑ i : Fin (n + 1), -p.coeff i • hcyc.basis i := by
    refine (MatrixDifferenceSystem.ofCompanion_iterate_succ p h₀).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (-p.coeff i • ·)
      ((MatrixDifferenceSystem.ofCompanion_iterate_basis p h₀ i).symm.trans
        (by rw [hcyc.basis_apply i]; rfl))
  have hp : p = cyclicOperator hcyc := SkewPolynomial.ext fun j ↦ by
    rw [coeff_cyclicOperator hcyc j]
    by_cases hj : j < n + 1
    · rw [dite_eq_left hj, hsum, Basis.repr_sum_self, neg_neg]
    · rw [dite_eq_right hj]
      by_cases heq : j = n + 1
      · rw [ite_eq_left heq, heq, hmonic]
      · rw [ite_eq_right heq, hdeg j (by omega)]
  rw [← hp]

end Companion

end Field

/-! ### Equivariant scalar extension and ramification -/

section ExtendScalars

variable {K L : Type u} [Field K] [Field L]
  [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]

local notation "σK" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "σL" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (ofAdd (1 : ℤ))

/-- Package a ring homomorphism intertwining the shift generators as a `Multiplicative ℤ`-
equivariant ring homomorphism. -/
private def mulSemiringActionHomOfComp (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f) :
    K →+*[Multiplicative ℤ] L where
  toRingHom := f
  map_smul' j x := by
    have h1 (y : K) : f (ofAdd (1 : ℤ) • y) = ofAdd (1 : ℤ) • f y :=
      congrArg (fun g : K →+* L ↦ g y) hf
    exact apply_smul_of_apply_ofAdd_one_smul h1 j x

/-- Extending scalars along a shift-equivariant field embedding sends a cyclic vector `e` to the
cyclic vector `1 ⊗ e`, and applies the coefficient map to its cyclic operator. -/
private theorem isCyclicVector_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    letI := f.toAlgebra
    ∃ h' : IsCyclicVector L ((extendScalars f hf).obj M).frobenius.toAddMonoidHom n
        ((1 : L) ⊗ₜ[K] e),
      SkewPolynomial.toLaurent L (cyclicOperator h') =
        SkewMonoidAlgebra.mapRingHom (mulSemiringActionHomOfComp f hf)
          (SkewPolynomial.toLaurent K (cyclicOperator h)) := by
  let := f.toAlgebra
  let eL : ((extendScalars f hf).obj M).carrier := (1 : L) ⊗ₜ[K] e
  have hiter (j : ℕ) :
      ((extendScalars f hf).obj M).frobenius^[j] eL = (1 : L) ⊗ₜ[K] (M.frobenius^[j] e) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hstep : ((extendScalars f hf).obj M).frobenius
          (((extendScalars f hf).obj M).frobenius^[j] eL) =
          (1 : L) ⊗ₜ[K] (M.frobenius (M.frobenius^[j] e)) := by
        rw [ih]
        have hf' := extendScalars_frobenius_tmul f hf M 1 (M.frobenius^[j] e)
        have h1 : (σL : L →+* L) 1 = 1 := map_one _
        rw [h1] at hf'
        exact hf'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep]
  let bL : Basis (Fin n) L (((extendScalars f hf).obj M).carrier) := h.basis.baseChange L
  have hbL (j : Fin n) : bL j = ((extendScalars f hf).obj M).frobenius^[j.val] eL := by
    have h1 : bL j = (1 : L) ⊗ₜ[K] h.basis j := h.basis.baseChange_apply L j
    have h2 : h.basis j = M.frobenius^[j.val] e := h.basis_apply j
    rw [h1, h2, ← hiter j.val]
  have h' : IsCyclicVector L ((extendScalars f hf).obj M).frobenius.toAddMonoidHom n eL :=
    IsCyclicVector.of_basis bL fun j ↦
      (hbL j).trans
        (congrFun (AddMonoid.End.coe_pow _
          (((extendScalars f hf).obj M).frobenius.toAddMonoidHom) j.val) eL).symm
  refine ⟨h', ?_⟩
  ext a
  rw [coeff_mapRingHom, ← ofAdd_toAdd a]
  by_cases ha : 0 ≤ a.toAdd
  · rw [SkewPolynomial.coeff_toLaurent_of_nonneg _ ha,
      SkewPolynomial.coeff_toLaurent_of_nonneg _ ha,
      coeff_cyclicOperator h' a.toAdd.toNat, coeff_cyclicOperator h a.toAdd.toNat]
    by_cases hlt : a.toAdd.toNat < n
    · rw [dite_eq_left hlt, dite_eq_left hlt, map_neg]
      congr 1
      have hbasis_eq : h'.basis = bL :=
        Basis.eq_of_apply_eq fun j ↦ (h'.basis_apply j).trans (hbL j).symm
      rw [hbasis_eq, hiter n]
      exact (h.basis.baseChange_repr_tmul L 1 (M.frobenius^[n] e) ⟨a.toAdd.toNat, hlt⟩).trans
        (mul_one _)
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      split_ifs <;> simp
  · rw [SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha),
      SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ (not_le.mp ha), map_zero]

/-- Extending scalars along an equivariant field embedding that scales valuations by `r > 0`
scales all slope multiplicities by `r`. -/
theorem slopeMultiplicity_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    (hvK : ∀ (a : Multiplicative ℤ) (x : K), vK (a • x) = vK x)
    (hvL : ∀ (a : Multiplicative ℤ) (x : L), vL (a • x) = vL x)
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (hσK : ¬ IsOfFinOrder σK)
    (M : FrobeniusModuleCat (σK : K →+* K)) [FiniteDimensional K M.carrier] (μ : ℝ) :
    ((extendScalars f hf).obj M).slopeMultiplicity vL (r * μ) = M.slopeMultiplicity vK μ := by
  obtain ⟨e, he⟩ := exists_cyclicVector M hσK
  obtain ⟨h', hmap⟩ := isCyclicVector_extendScalars f hf he
  rw [slopeMultiplicity_eq_of_isCyclicVector hvL h' (r * μ),
    slopeMultiplicity_eq_of_isCyclicVector hvK he μ, hmap,
    show -(r * μ) = r * (-μ) by ring]
  exact newtonSlopeMultiplicity_mapRingHom (mulSemiringActionHomOfComp f hf) hr hval _ (-μ)

/-- Extending scalars along an equivariant field embedding that scales valuations by `r > 0`
multiplies the Newton degree by `r`. -/
theorem newtonDegree_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    (hvK : ∀ (a : Multiplicative ℤ) (x : K), vK (a • x) = vK x)
    (hvL : ∀ (a : Multiplicative ℤ) (x : L), vL (a • x) = vL x)
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (hσK : ¬ IsOfFinOrder σK)
    (M : FrobeniusModuleCat (σK : K →+* K)) [FiniteDimensional K M.carrier] :
    ((extendScalars f hf).obj M).newtonDegree vL = r * M.newtonDegree vK := by
  rw [newtonDegree_def, newtonDegree_def, ← finsum_comp_equiv (Equiv.mulLeft₀ r hr.ne')]
  have hterm (μ : ℝ) :
      (Equiv.mulLeft₀ r hr.ne' μ) *
          (((extendScalars f hf).obj M).slopeMultiplicity vL (Equiv.mulLeft₀ r hr.ne' μ) : ℝ) =
        r * (μ * (M.slopeMultiplicity vK μ : ℝ)) := by
    simp only [Equiv.mulLeft₀_apply, slopeMultiplicity_extendScalars f hf hvK hvL hr hval hσK M μ]
    ring
  simp_rw [hterm]
  exact (mul_finsum _ _).symm

end ExtendScalars

end TauCeti.FrobeniusModuleCat

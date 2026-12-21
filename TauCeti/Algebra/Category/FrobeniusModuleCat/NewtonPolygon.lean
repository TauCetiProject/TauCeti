/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.CyclicVector
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Companion.Presentation
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Valuation
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Module
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Polygon
import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Quotient
import TauCeti.LinearAlgebra.Quotient.SpanSingleton
public import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Newton slopes and degree of difference modules

For a difference module `M` over a commutative ring `K` with a `Multiplicative ℤ`-action and
a shift-invariant additive valuation `v : AddValuation K (WithTop ℝ)`, the *slope multiplicity*
`M.slopeMultiplicity v hv hM μ` reads off the horizontal length of the lower Newton face of a cyclic
presentation `D ⧸ D P` at geometric slope `-μ`. The Newton degree `M.newtonDegree v hv hM` is
the slope-weighted sum
`∑ᶠ μ, μ * M.slopeMultiplicity v hv hM μ`.

Here `hM` witnesses a cyclic presentation and `hv` records shift invariance. Without these, use
`newtonSlopeMultiplicity` on a specific operator. Over a field whose shift preserves `v`,
the multiplicities are independent of the cyclic presentation
(`slopeMultiplicity_eq_of_cyclicPresentation`) and invariant under isomorphism
(`slopeMultiplicity_eq_of_iso`). Over any commutative coefficient ring the support is finite
(`finite_support_slopeMultiplicity`), and for integer-valued valuations every supported slope
is rational (`exists_rat_eq_and_den_dvd_slopeMultiplicity`).

For finite-dimensional modules over a field with infinite-order, valuation-preserving shift,
the cyclic vector theorem supplies a presentation and yields:

* `finsum_slopeMultiplicity_eq_finrank`: the multiplicities sum to `finrank K M.carrier`;
* `newtonDegree_eq_neg_val_det_systemMatrix`: `M.newtonDegree v hv hM = -(v (det A)).untop₀` for any
  basis and system matrix `A`;
* `slopeMultiplicity_eq_add_of_shortExact` and `slopeMultiplicity_biprod` (and for degrees);
* `slopeMultiplicity_extendScalars` and `newtonDegree_extendScalars`: valuation scaling by `r > 0`
  multiplies slopes and degree by `r`;
* `slopeMultiplicity_ofCompanion`: the multiplicity at module slope `μ` of the companion
  system of a monic polynomial `p` of degree `n + 1` with unit constant coefficient equals the
  multiplicity at geometric slope `-μ` of `p`.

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

/-- Multiplicity at geometric slope `-μ` in a chosen cyclic presentation. Over fields the
shift-invariance hypothesis ensures independence of the presentation. -/
def slopeMultiplicity (v : AddValuation K (WithTop ℝ))
    (_hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (M : Diff) (hM : M.HasCyclicPresentation) (μ : ℝ) : ℕ :=
  (Exists.choose hM).newtonSlopeMultiplicity v (-μ)

theorem slopeMultiplicity_def (v : AddValuation K (WithTop ℝ))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) (M : Diff)
    (hM : M.HasCyclicPresentation) (μ : ℝ) :
    M.slopeMultiplicity v hv hM μ = (Exists.choose hM).newtonSlopeMultiplicity v (-μ) := (rfl)

/-- The Newton degree is the slope-weighted sum of the multiplicities. -/
def newtonDegree (v : AddValuation K (WithTop ℝ))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (M : Diff) (hM : M.HasCyclicPresentation) : ℝ :=
  ∑ᶠ μ : ℝ, μ * (M.slopeMultiplicity v hv hM μ : ℝ)

theorem newtonDegree_def (v : AddValuation K (WithTop ℝ))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) (M : Diff)
    (hM : M.HasCyclicPresentation) :
    M.newtonDegree v hv hM = ∑ᶠ μ : ℝ, μ * (M.slopeMultiplicity v hv hM μ : ℝ) := (rfl)

/-- Only finitely many slopes of a cyclically presented module have positive multiplicity. -/
theorem finite_support_slopeMultiplicity (v : AddValuation K (WithTop ℝ))
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) (M : Diff)
    (hM : M.HasCyclicPresentation) :
    (Function.support (M.slopeMultiplicity v hv hM)).Finite :=
  (finite_support_newtonSlopeMultiplicity (Exists.choose hM) v).preimage
    (Equiv.neg ℝ).injective.injOn

/-- For an integer-valued valuation, every slope of positive multiplicity is rational and its
reduced denominator divides its multiplicity. -/
theorem exists_rat_eq_and_den_dvd_slopeMultiplicity
    {v : AddValuation K (WithTop ℝ)}
    (hint : ∀ x : K, v x ≠ ⊤ → ∃ z : ℤ, v x = ((z : ℝ) : WithTop ℝ))
    {M : Diff} {hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x}
    {hM : M.HasCyclicPresentation} {μ : ℝ} (hμ : M.slopeMultiplicity v hv hM μ ≠ 0) :
    ∃ q : ℚ, (q : ℝ) = μ ∧ q.den ∣ M.slopeMultiplicity v hv hM μ := by
  unfold slopeMultiplicity at hμ ⊢
  obtain ⟨q, hq, hdvd⟩ := exists_rat_eq_and_den_dvd_of_newtonSlopeMultiplicity_ne_zero
    hint hμ
  exact ⟨-q, by push_cast; linarith, by simpa [Rat.neg_den] using hdvd⟩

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
    M.slopeMultiplicity v hv ⟨P, ⟨e⟩⟩ μ = P.newtonSlopeMultiplicity v (-μ) := by
  have hex : M.HasCyclicPresentation := ⟨P, ⟨e⟩⟩
  rw [slopeMultiplicity_def]
  obtain ⟨e'⟩ := Exists.choose_spec hex
  exact newtonSlopeMultiplicity_eq_of_quotientEquiv hv (e'.trans e.symm) (-μ)

/-- Slope multiplicities can be read from the cyclic operator of any cyclic vector. -/
theorem slopeMultiplicity_eq_of_isCyclicVector
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) (μ : ℝ) :
    M.slopeMultiplicity v hv (hasCyclicPresentation_of_isCyclicVector h) μ =
      (SkewPolynomial.toLaurent K (cyclicOperator h)).newtonSlopeMultiplicity v (-μ) :=
  slopeMultiplicity_eq_of_cyclicPresentation hv (cyclicPresentation h) μ

/-- Isomorphic difference modules have identical slope multiplicities. -/
theorem slopeMultiplicity_eq_of_iso
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M N : Diff} (hM : M.HasCyclicPresentation) (hN : N.HasCyclicPresentation)
    (e : M ≅ N) (μ : ℝ) :
    M.slopeMultiplicity v hv hM μ = N.slopeMultiplicity v hv hN μ := by
  let eD : (skewLaurentEquivalence K).functor.obj M ≃ₗ[D]
      (skewLaurentEquivalence K).functor.obj N :=
    ((skewLaurentEquivalence K).functor.mapIso e).toLinearEquiv
  obtain ⟨P, ⟨φ⟩⟩ := hM
  rw [slopeMultiplicity_eq_of_cyclicPresentation hv φ,
    slopeMultiplicity_eq_of_cyclicPresentation hv (φ.trans eD)]

/-- Isomorphic difference modules have the same Newton degree. -/
theorem newtonDegree_eq_of_iso
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M N : Diff} (hM : M.HasCyclicPresentation) (hN : N.HasCyclicPresentation)
    (e : M ≅ N) :
    M.newtonDegree v hv hM = N.newtonDegree v hv hN :=
  finsum_congr fun μ ↦ by rw [slopeMultiplicity_eq_of_iso hv hM hN e μ]

/-- Any subsingleton difference module has zero multiplicity at every slope. -/
theorem slopeMultiplicity_of_subsingleton {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} [Subsingleton M.carrier] (hM : M.HasCyclicPresentation) (μ : ℝ) :
    M.slopeMultiplicity v hv hM μ = 0 := by
  have : Subsingleton (D ⧸ Ideal.span {(1 : D)}) :=
    Submodule.subsingleton_quotient_span_singleton_of_isUnit isUnit_one
  have : Subsingleton ((skewLaurentEquivalence K).functor.obj M) :=
    M.skewLaurentObjAddEquiv.symm.injective.subsingleton
  let e := LinearEquiv.ofSubsingleton (R := D) (D ⧸ Ideal.span {(1 : D)})
    ((skewLaurentEquivalence K).functor.obj M)
  rw [slopeMultiplicity_eq_of_cyclicPresentation hv e]
  exact newtonSlopeMultiplicity_eq_zero_of_degWidth_eq_zero degWidth_one v (-μ)

/-- The zero difference module has zero multiplicity at every slope. -/
@[simp] theorem slopeMultiplicity_zero {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hM : (0 : Diff).HasCyclicPresentation) (μ : ℝ) :
    (0 : Diff).slopeMultiplicity v hv hM μ = 0 := by
  have : Subsingleton ((0 : Diff).carrier) :=
    ModuleCat.subsingleton_of_isZero ((forget _).map_isZero (isZero_zero Diff))
  exact slopeMultiplicity_of_subsingleton hv hM μ

/-- Any subsingleton difference module has Newton degree zero. -/
theorem newtonDegree_of_subsingleton {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} [Subsingleton M.carrier] (hM : M.HasCyclicPresentation) :
    M.newtonDegree v hv hM = 0 := by
  simp [newtonDegree_def, slopeMultiplicity_of_subsingleton]

/-- The zero difference module has Newton degree zero. -/
@[simp] theorem newtonDegree_zero {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hM : (0 : Diff).HasCyclicPresentation) : (0 : Diff).newtonDegree v hv hM = 0 := by
  simp [newtonDegree_def]

/-! ### Support finiteness, rank sum, determinant formula, and rationality -/

/-- For a cyclic vector of length `n`, the slope multiplicities sum to `n`. -/
theorem finsum_slopeMultiplicity_eq_of_isCyclicVector
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    ∑ᶠ μ : ℝ, M.slopeMultiplicity v hv (hasCyclicPresentation_of_isCyclicVector h) μ = n := by
  simp_rw [slopeMultiplicity_eq_of_isCyclicVector hv h]
  have hcomp := finsum_comp_equiv (Equiv.neg ℝ)
    (f := (SkewPolynomial.toLaurent K (cyclicOperator h)).newtonSlopeMultiplicity v)
  simp only [Equiv.neg_apply] at hcomp
  rw [hcomp, finsum_newtonSlopeMultiplicity_eq_degWidth, degWidth_toLaurent_cyclicOperator h]

/-- The sum of the multiplicities of a cyclically presented module equals its rank. -/
theorem finsum_slopeMultiplicity_eq_finrank
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (M : Diff) (hM : M.HasCyclicPresentation) :
    ∑ᶠ μ : ℝ, M.slopeMultiplicity v hv hM μ = finrank K M.carrier := by
  obtain ⟨P, ⟨φ⟩⟩ := hM
  simp_rw [slopeMultiplicity_eq_of_cyclicPresentation hv φ]
  have hcomp := finsum_comp_equiv (Equiv.neg ℝ) (f := P.newtonSlopeMultiplicity v)
  simp only [Equiv.neg_apply] at hcomp
  rw [hcomp, finsum_newtonSlopeMultiplicity_eq_degWidth, ← finrank_quotient_span_eq_degWidth]
  let e : (D ⧸ Ideal.span {P}) ≃ₗ[K] M.carrier :=
    { φ.toAddEquiv.trans M.skewLaurentObjAddEquiv.symm with
      map_smul' := fun a x ↦ by
        change M.skewLaurentObjAddEquiv.symm (φ (a • x)) = a • M.skewLaurentObjAddEquiv.symm (φ x)
        rw [← M.skewLaurentObjAddEquiv_symm_single_one_smul, ← map_smul]
        have ha : a • (1 : D) = single 1 a := by rw [one_def, smul_single, smul_eq_mul, mul_one]
        rw [← ha, smul_assoc, one_smul] }
  exact e.finrank_eq

/-- For a cyclic vector, the Newton degree equals the valuation of the constant
coefficient of its cyclic operator. -/
theorem newtonDegree_eq_untop_val_coeff_zero
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    M.newtonDegree v hv (hasCyclicPresentation_of_isCyclicVector h) =
       (v ((cyclicOperator h).coeff 0)).untop₀ := by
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
  have hlo : (SkewPolynomial.toLaurent K (cyclicOperator h)).coeff
      (ofAdd (SkewPolynomial.toLaurent K (cyclicOperator h)).laurentInfDegree) =
      (cyclicOperator h).coeff 0 := by
    simp only [laurentInfDegree_toLaurent_cyclicOperator]
    simpa only [Nat.cast_zero] using SkewPolynomial.coeff_toLaurent_natCast (cyclicOperator h) 0
  have hhi : (SkewPolynomial.toLaurent K (cyclicOperator h)).coeff
      (ofAdd (SkewPolynomial.toLaurent K (cyclicOperator h)).laurentSupDegree) = 1 := by
    simp only [laurentSupDegree_toLaurent_cyclicOperator, SkewPolynomial.coeff_toLaurent_natCast,
      coeff_cyclicOperator_self]
  simp only [f, finsum_mul_newtonSlopeMultiplicity, hlo, hhi, v.map_one, WithTop.untop₀_zero,
    zero_sub, neg_neg]

/-- For a cyclic vector of length `n`, the Newton degree equals `-v(det A)` for any basis and
system matrix `A`. -/
theorem newtonDegree_eq_neg_val_det_systemMatrix_of_isCyclicVector
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K M.carrier) :
    M.newtonDegree v hv (hasCyclicPresentation_of_isCyclicVector h) =
       -(v (M.systemMatrix b).val.det).untop₀ := by
  rw [val_det_systemMatrix_eq (fun x ↦ hv (ofAdd (1 : ℤ)) x) M b h.basis]
  cases n with
  | zero =>
    have : FiniteDimensional K M.carrier := Module.Finite.of_basis h.basis
    have : Subsingleton M.carrier := by
      have := finrank_eq_card_basis h.basis
      simp only [Fintype.card_fin] at this
      exact Module.finrank_zero_iff.mp this
    rw [newtonDegree_of_subsingleton]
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
      simp [hcomp, SkewPolynomial.det_companion_succ]
    rw [hdeg, ← hdet_inv, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv,
      Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply, v.map_inv,
      WithTop.untop₀_neg]

/-- For a finite-dimensional difference module over an infinite-order shift, the Newton degree
equals `-v(det A)` for any basis and system matrix `A`. -/
theorem newtonDegree_eq_neg_val_det_systemMatrix
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ) (M : Diff)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K M.carrier) :
    M.newtonDegree v hv (@hasCyclicPresentation_of_not_isOfFinOrder K _ _ M
      (Module.Finite.of_basis b) hσ) = -(v (M.systemMatrix b).val.det).untop₀ := by
  have : FiniteDimensional K M.carrier := Module.Finite.of_basis b
  obtain ⟨e, he⟩ := exists_cyclicVector M hσ
  exact newtonDegree_eq_neg_val_det_systemMatrix_of_isCyclicVector hv he b

/-! ### Additivity in short exact sequences and direct sums -/

variable {v : AddValuation K (WithTop ℝ)}

/-- In a short exact sequence of cyclically presented modules, a nonzero middle operator
suffices for additivity, even when the shift has finite order. -/
theorem slopeMultiplicity_eq_add_of_shortExact_of_presentation
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {S : ShortComplex Diff} (hS : S.ShortExact)
    (h₁ : S.X₁.HasCyclicPresentation) (h₃ : S.X₃.HasCyclicPresentation)
    {P : D} (hP : P ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj S.X₂) (μ : ℝ) :
    S.X₂.slopeMultiplicity v hv ⟨P, ⟨e⟩⟩ μ =
      S.X₁.slopeMultiplicity v hv h₁ μ + S.X₃.slopeMultiplicity v hv h₃ μ := by
  obtain ⟨P₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨P₃, ⟨e₃⟩⟩ := h₃
  have hSD := hS.map_of_exact (skewLaurentEquivalence K).functor
  rw [slopeMultiplicity_eq_of_cyclicPresentation hv e,
    slopeMultiplicity_eq_of_cyclicPresentation hv e₁,
    slopeMultiplicity_eq_of_cyclicPresentation hv e₃]
  exact newtonSlopeMultiplicity_eq_add_of_exact hv
    hSD.moduleCat_injective_f hSD.moduleCat_surjective_g hSD.exact.moduleCat_range_eq_ker
    hP e₁ e e₃ (-μ)

/-- Degree additivity for a short exact sequence with a nonzero middle operator. -/
theorem newtonDegree_eq_add_of_shortExact_of_presentation
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {S : ShortComplex Diff} (hS : S.ShortExact)
    (h₁ : S.X₁.HasCyclicPresentation) (h₃ : S.X₃.HasCyclicPresentation)
    {P : D} (hP : P ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj S.X₂) :
    S.X₂.newtonDegree v hv ⟨P, ⟨e⟩⟩ = S.X₁.newtonDegree v hv h₁ + S.X₃.newtonDegree v hv h₃ := by
  have hterm (μ : ℝ) :
      μ * (S.X₂.slopeMultiplicity v hv ⟨P, ⟨e⟩⟩ μ : ℝ) =
      μ * (S.X₁.slopeMultiplicity v hv h₁ μ : ℝ) + μ * (S.X₃.slopeMultiplicity v hv h₃ μ : ℝ) := by
    rw [slopeMultiplicity_eq_add_of_shortExact_of_presentation hv hS h₁ h₃ hP e μ,
      Nat.cast_add, mul_add]
  have hf1 : (Function.support (fun μ : ℝ ↦ μ * (S.X₁.slopeMultiplicity v hv h₁ μ : ℝ))).Finite :=
    (finite_support_slopeMultiplicity v hv S.X₁ h₁).subset fun μ hμ ↦ fun hz ↦ hμ (by simp [hz])
  have hf3 : (Function.support (fun μ : ℝ ↦ μ * (S.X₃.slopeMultiplicity v hv h₃ μ : ℝ))).Finite :=
    (finite_support_slopeMultiplicity v hv S.X₃ h₃).subset fun μ hμ ↦ fun hz ↦ hμ (by simp [hz])
  simp_rw [newtonDegree_def, hterm]
  exact finsum_add_distrib hf1 hf3

/-- The slopeMultiplicity formula for a direct sum presented by a nonzero operator. -/
theorem slopeMultiplicity_biprod_of_presentation
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M N : Diff} (hM : M.HasCyclicPresentation) (hN : N.HasCyclicPresentation)
    {P : D} (hP : P ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj (M ⊞ N)) (μ : ℝ) :
    (M ⊞ N).slopeMultiplicity v hv ⟨P, ⟨e⟩⟩ μ =
      M.slopeMultiplicity v hv hM μ + N.slopeMultiplicity v hv hN μ :=
  slopeMultiplicity_eq_add_of_shortExact_of_presentation hv
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact hM hN hP e μ

/-- The newtonDegree formula for a direct sum presented by a nonzero operator. -/
theorem newtonDegree_biprod_of_presentation
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M N : Diff} (hM : M.HasCyclicPresentation) (hN : N.HasCyclicPresentation)
    {P : D} (hP : P ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj (M ⊞ N)) :
    (M ⊞ N).newtonDegree v hv ⟨P, ⟨e⟩⟩ =
      M.newtonDegree v hv hM + N.newtonDegree v hv hN :=
  newtonDegree_eq_add_of_shortExact_of_presentation hv
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact hM hN hP e

private theorem hasCyclicPresentation_left (hσ : ¬ IsOfFinOrder σ)
    {S : ShortComplex Diff} (hS : S.ShortExact) [FiniteDimensional K S.X₂.carrier] :
    S.X₁.HasCyclicPresentation := by
  have := Module.Finite.of_injective S.f.hom.f.hom
    (hS.map_of_exact (forget (σ : K →+* K))).moduleCat_injective_f
  exact S.X₁.hasCyclicPresentation_of_not_isOfFinOrder hσ

private theorem hasCyclicPresentation_right (hσ : ¬ IsOfFinOrder σ)
    {S : ShortComplex Diff} (hS : S.ShortExact) [FiniteDimensional K S.X₂.carrier] :
    S.X₃.HasCyclicPresentation := by
  have := Module.Finite.of_surjective S.g.hom.f.hom
    (hS.map_of_exact (forget (σ : K →+* K))).moduleCat_surjective_g
  exact S.X₃.hasCyclicPresentation_of_not_isOfFinOrder hσ

private theorem finiteDimensional_biprod_carrier (M N : Diff)
    [FiniteDimensional K M.carrier] [FiniteDimensional K N.carrier] :
    FiniteDimensional K (M ⊞ N).carrier :=
  Module.Finite.of_basis (biprodBasis (Module.finBasis K M.carrier) (Module.finBasis K N.carrier))

/-- Slope multiplicities are additive in short exact sequences of finite-dimensional difference
modules over an infinite-order shift. -/
theorem slopeMultiplicity_eq_add_of_shortExact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ)
    {S : ShortComplex Diff} (hS : S.ShortExact) [FiniteDimensional K S.X₂.carrier]
    (h₁ : S.X₁.HasCyclicPresentation := by exact hasCyclicPresentation_left hσ hS)
    (h₃ : S.X₃.HasCyclicPresentation := by exact hasCyclicPresentation_right hσ hS) (μ : ℝ) :
    S.X₂.slopeMultiplicity v hv (S.X₂.hasCyclicPresentation_of_not_isOfFinOrder hσ) μ =
      S.X₁.slopeMultiplicity v hv h₁ μ + S.X₃.slopeMultiplicity v hv h₃ μ := by
  obtain ⟨e, he⟩ := exists_cyclicVector S.X₂ hσ
  exact slopeMultiplicity_eq_add_of_shortExact_of_presentation hv hS h₁ h₃
    (toLaurent_cyclicOperator_ne_zero he) (cyclicPresentation he) μ

/-- The Newton degree is additive in short exact sequences of finite-dimensional difference
modules over an infinite-order shift. -/
theorem newtonDegree_eq_add_of_shortExact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ)
    {S : ShortComplex Diff} (hS : S.ShortExact) [FiniteDimensional K S.X₂.carrier]
    (h₁ : S.X₁.HasCyclicPresentation := by exact hasCyclicPresentation_left hσ hS)
    (h₃ : S.X₃.HasCyclicPresentation := by exact hasCyclicPresentation_right hσ hS) :
    S.X₂.newtonDegree v hv (S.X₂.hasCyclicPresentation_of_not_isOfFinOrder hσ) =
      S.X₁.newtonDegree v hv h₁ + S.X₃.newtonDegree v hv h₃ := by
  obtain ⟨e, he⟩ := exists_cyclicVector S.X₂ hσ
  exact newtonDegree_eq_add_of_shortExact_of_presentation hv hS h₁ h₃
    (toLaurent_cyclicOperator_ne_zero he) (cyclicPresentation he)

/-- Slope multiplicities are additive on direct sums of finite-dimensional difference modules
with an infinite-order, valuation-preserving shift. -/
theorem slopeMultiplicity_biprod
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ) (M N : Diff)
    [FiniteDimensional K M.carrier] [FiniteDimensional K N.carrier]
    (hMN : (M ⊞ N).HasCyclicPresentation := by
      have := finiteDimensional_biprod_carrier M N
      exact (M ⊞ N).hasCyclicPresentation_of_not_isOfFinOrder hσ) (μ : ℝ) :
    (M ⊞ N).slopeMultiplicity v hv hMN μ =
      M.slopeMultiplicity v hv (M.hasCyclicPresentation_of_not_isOfFinOrder hσ) μ +
        N.slopeMultiplicity v hv (N.hasCyclicPresentation_of_not_isOfFinOrder hσ) μ := by
  have := finiteDimensional_biprod_carrier M N
  exact slopeMultiplicity_eq_add_of_shortExact hv hσ
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact
    (M.hasCyclicPresentation_of_not_isOfFinOrder hσ)
    (N.hasCyclicPresentation_of_not_isOfFinOrder hσ) μ

/-- The Newton degree is additive on direct sums of finite-dimensional difference modules with an
infinite-order, valuation-preserving shift. -/
theorem newtonDegree_biprod
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (hσ : ¬ IsOfFinOrder σ) (M N : Diff)
    [FiniteDimensional K M.carrier] [FiniteDimensional K N.carrier]
    (hMN : (M ⊞ N).HasCyclicPresentation := by
      have := finiteDimensional_biprod_carrier M N
      exact (M ⊞ N).hasCyclicPresentation_of_not_isOfFinOrder hσ) :
    (M ⊞ N).newtonDegree v hv hMN =
      M.newtonDegree v hv (M.hasCyclicPresentation_of_not_isOfFinOrder hσ) +
        N.newtonDegree v hv (N.hasCyclicPresentation_of_not_isOfFinOrder hσ) := by
  have := finiteDimensional_biprod_carrier M N
  exact newtonDegree_eq_add_of_shortExact hv hσ
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact
    (M.hasCyclicPresentation_of_not_isOfFinOrder hσ)
    (N.hasCyclicPresentation_of_not_isOfFinOrder hσ)

/-! ### Companion systems -/

section Companion

/-- The companion difference module of a monic skew polynomial `p` of degree `n + 1` with unit
constant coefficient has, at module slope `μ`, the multiplicity of the geometric slope
`-μ` of `p`. -/
theorem slopeMultiplicity_ofCompanion
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {p : SkewPolynomial K} {n : ℕ}
    (hmonic : p.coeff (n + 1) = 1) (hdeg : ∀ j, n + 1 < j → p.coeff j = 0)
    (h₀ : IsUnit (p.coeff 0)) (μ : ℝ) :
    (MatrixDifferenceSystem.ofCompanion p n (σ : K →+* K) h₀).toFrobeniusModule.slopeMultiplicity
        v hv (hasCyclicPresentation_of_isCyclicVector
          (MatrixDifferenceSystem.isCyclicVector_ofCompanion p h₀)) μ =
      (SkewPolynomial.toLaurent K p).newtonSlopeMultiplicity v (-μ) := by
  let M := (MatrixDifferenceSystem.ofCompanion p n (σ : K →+* K) h₀).toFrobeniusModule
  have hcyc : IsCyclicVector K M.frobenius.toAddMonoidHom (n + 1) (Pi.basisFun K (Fin (n + 1)) 0) :=
    MatrixDifferenceSystem.isCyclicVector_ofCompanion p h₀
  rw [slopeMultiplicity_eq_of_isCyclicVector hv hcyc μ]
  rw [MatrixDifferenceSystem.cyclicOperator_isCyclicVector_ofCompanion hmonic hdeg h₀]

end Companion

end Field

/-! ### Equivariant scalar extension and ramification -/

section ExtendScalars

variable {K L : Type u} [Field K] [Field L]
  [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]

local notation "σK" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "σL" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (ofAdd (1 : ℤ))

/-- A cyclic vector over a field gives a presentation after extension to any commutative ring. -/
theorem hasCyclicPresentation_extendScalars_of_not_isOfFinOrder
    {R : Type u} [CommRing R] [MulSemiringAction (Multiplicative ℤ) R]
    (f : K →+* R)
    (hf : f.comp (σK : K →+* K) =
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) R (ofAdd (1 : ℤ)) : R →+* R).comp f)
    (M : FrobeniusModuleCat (σK : K →+* K)) [FiniteDimensional K M.carrier]
    (hσK : ¬ IsOfFinOrder σK) : ((extendScalars f hf).obj M).HasCyclicPresentation := by
  obtain ⟨e, he⟩ := exists_cyclicVector M hσK
  exact hasCyclicPresentation_of_isCyclicVector (isCyclicVector_extendScalars f hf he)

/-- Given a cyclic vector, equivariant scalar extension scaling valuations by `r > 0`
preserves the multiplicity at each slope after scaling the slope by `r`. -/
theorem slopeMultiplicity_extendScalars_of_isCyclicVector (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    (hvL : ∀ (a : Multiplicative ℤ) (x : L), vL (a • x) = vL x)
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (he : IsCyclicVector K M.frobenius.toAddMonoidHom n e) (μ : ℝ) :
    ((extendScalars f hf).obj M).slopeMultiplicity vL hvL
        (hasCyclicPresentation_of_isCyclicVector (isCyclicVector_extendScalars f hf he)) (r * μ) =
      M.slopeMultiplicity vK
        (AddValuation.smul_eq_of_equivariant_scalar_extension f hf hvL hr.ne' hval)
        (hasCyclicPresentation_of_isCyclicVector he) μ := by
  have h' := isCyclicVector_extendScalars f hf he
  have hmap := toLaurent_cyclicOperator_extendScalars f hf he
  rw [slopeMultiplicity_eq_of_isCyclicVector hvL h' (r * μ),
    slopeMultiplicity_eq_of_isCyclicVector
      (AddValuation.smul_eq_of_equivariant_scalar_extension f hf hvL hr.ne' hval) he μ,
    hmap,
    show -(r * μ) = r * (-μ) by ring]
  exact newtonSlopeMultiplicity_mapRingHom (mulSemiringActionHomOfComp f hf) hr
    (fun x ↦ by rw [mulSemiringActionHomOfComp_apply]; exact hval x) _ (-μ)

/-- For finite-dimensional modules with infinite-order shift and invariant target valuation,
equivariant scalar extension scaling valuations by `r > 0`
preserves the multiplicity at each slope after scaling the slope by `r`. -/
theorem slopeMultiplicity_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    (hvL : ∀ (a : Multiplicative ℤ) (x : L), vL (a • x) = vL x)
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (hσK : ¬ IsOfFinOrder σK)
    (M : FrobeniusModuleCat (σK : K →+* K)) [FiniteDimensional K M.carrier] (μ : ℝ) :
    ((extendScalars f hf).obj M).slopeMultiplicity vL hvL
        (hasCyclicPresentation_extendScalars_of_not_isOfFinOrder f hf M hσK) (r * μ) =
      M.slopeMultiplicity vK
        (AddValuation.smul_eq_of_equivariant_scalar_extension f hf hvL hr.ne' hval)
        (hasCyclicPresentation_of_not_isOfFinOrder M hσK) μ := by
  obtain ⟨e, he⟩ := exists_cyclicVector M hσK
  exact slopeMultiplicity_extendScalars_of_isCyclicVector f hf hvL hr hval he μ

/-- Given a cyclic vector, equivariant scalar extension scaling valuations by `r > 0`
multiplies the Newton degree by `r`. -/
theorem newtonDegree_extendScalars_of_isCyclicVector (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    (hvL : ∀ (a : Multiplicative ℤ) (x : L), vL (a • x) = vL x)
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    {M : FrobeniusModuleCat (σK : K →+* K)} {n : ℕ} {e : M.carrier}
    (he : IsCyclicVector K M.frobenius.toAddMonoidHom n e) :
    ((extendScalars f hf).obj M).newtonDegree vL hvL
        (hasCyclicPresentation_of_isCyclicVector (isCyclicVector_extendScalars f hf he)) =
      r * M.newtonDegree vK
        (AddValuation.smul_eq_of_equivariant_scalar_extension f hf hvL hr.ne' hval)
        (hasCyclicPresentation_of_isCyclicVector he) := by
  let hL := hasCyclicPresentation_of_isCyclicVector (isCyclicVector_extendScalars f hf he)
  let hK := hasCyclicPresentation_of_isCyclicVector he
  let hvK := AddValuation.smul_eq_of_equivariant_scalar_extension f hf hvL hr.ne' hval
  rw [newtonDegree_def, newtonDegree_def, ← finsum_comp_equiv (Equiv.mulLeft₀ r hr.ne')]
  have hterm (μ : ℝ) :
      (Equiv.mulLeft₀ r hr.ne' μ) *
          (((extendScalars f hf).obj M).slopeMultiplicity vL hvL hL
            (Equiv.mulLeft₀ r hr.ne' μ) : ℝ) =
        r * (μ * (M.slopeMultiplicity vK hvK hK μ : ℝ)) := by
    simp only [Equiv.mulLeft₀_apply,
      slopeMultiplicity_extendScalars_of_isCyclicVector f hf hvL hr hval he μ]
    ring
  simp_rw [hterm]
  exact (mul_finsum _ _).symm

/-- For finite-dimensional modules with infinite-order shift and invariant target valuation,
equivariant scalar extension scaling valuations by `r > 0`
multiplies the Newton degree by `r`. -/
theorem newtonDegree_extendScalars (f : K →+* L)
    (hf : f.comp (σK : K →+* K) = (σL : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    (hvL : ∀ (a : Multiplicative ℤ) (x : L), vL (a • x) = vL x)
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (hσK : ¬ IsOfFinOrder σK)
    (M : FrobeniusModuleCat (σK : K →+* K)) [FiniteDimensional K M.carrier] :
    ((extendScalars f hf).obj M).newtonDegree vL hvL
        (hasCyclicPresentation_extendScalars_of_not_isOfFinOrder f hf M hσK) =
      r * M.newtonDegree vK
        (AddValuation.smul_eq_of_equivariant_scalar_extension f hf hvL hr.ne' hval)
        (hasCyclicPresentation_of_not_isOfFinOrder M hσK) := by
  obtain ⟨e, he⟩ := exists_cyclicVector M hσK
  exact newtonDegree_extendScalars_of_isCyclicVector f hf hvL hr hval he

end ExtendScalars

end TauCeti.FrobeniusModuleCat

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.CyclicVector
public import TauCeti.Algebra.Category.FrobeniusModuleCat.LaurentModule
public import TauCeti.LinearAlgebra.Matrix.Companion
import TauCeti.Algebra.SkewPolynomial.Basic

/-!
# Cyclic presentations and companion difference systems

Every cyclic vector `v` of a finite-dimensional difference module `(M, Φ)` of rank `n` over `(K, σ)`
has an associated monic skew polynomial annihilator `P = Φⁿ + ∑_{j < n} cⱼ Φʲ`
(`TauCeti.FrobeniusModuleCat.cyclicAnnihilator`) with nonzero constant term `c₀`
(`TauCeti.FrobeniusModuleCat.cyclicAnnihilator_coeff_zero_ne_zero`). Because `v` generates `M` over
`D = K[Φ, Φ⁻¹; σ]` and any skew Laurent relation reduces modulo `P` after clearing negative
powers of `Φ`, `M` is isomorphic as a left `D`-module to the cyclic quotient `D ⧸ D P`
(`TauCeti.FrobeniusModuleCat.cyclicPresentationEquiv`).

In the Krylov basis `(v, Φ(v), ..., Φⁿ⁻¹(v))`, the Frobenius `Φ` acts by the companion matrix
`TauCeti.companionMatrix c` with explicit inverse `companionMatrixInv` when
`n > 0` and `c₀` is a unit, giving an invertible system matrix `companionSystemMatrix` and a
difference module isomorphism `TauCeti.FrobeniusModuleCat.cyclicCompanionIso` with
`TauCeti.FrobeniusModuleCat.companionModule`. Conversely, for any monic skew polynomial
`P = Φⁿ + ∑_{j < n} cⱼ Φʲ` with `n > 0` and `c₀ ≠ 0`, the standard first coordinate vector is
cyclic in `companionModule` with annihilator `P` and cyclic presentation
`TauCeti.FrobeniusModuleCat.companionPresentationEquiv`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), Lemma 2.1.1.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup. 36
  (2003), §1.1.2.
-/

public section

noncomputable section

open Matrix Module Multiplicative SkewMonoidAlgebra

universe u

namespace TauCeti.FrobeniusModuleCat

section CyclicAnnihilator

variable {K : Type u} [Field K] {σ : K →+* K}

-- Convert the additive endomorphism powers in `IsCyclicVector.coe_basis` to Frobenius iterates.
private theorem cyclicBasis_apply (M : FrobeniusModuleCat σ) {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (j : Fin (finrank K M.carrier)) : hv.basis j = M.frobenius^[j.val] v :=
  congrFun hv.coe_basis j

/-- The monic skew polynomial annihilator `Φⁿ + ∑_{j < n} cⱼ Φʲ` of a cyclic vector `v` in a
finite-dimensional difference module `(M, Φ)` of rank `n`, where `Φⁿ(v) = ∑_{j < n} (-cⱼ) Φʲ(v)`. -/
def cyclicAnnihilator (M : FrobeniusModuleCat σ)
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    SkewPolynomial K :=
  SkewPolynomial.monomial (finrank K M.carrier) 1 +
    ∑ j : Fin (finrank K M.carrier),
      SkewPolynomial.monomial j.val
        (-(hv.basis.repr (M.frobenius^[finrank K M.carrier] v) j))

@[simp]
theorem cyclicAnnihilator_coeff_lt (M : FrobeniusModuleCat σ)
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (j : Fin (finrank K M.carrier)) :
    (cyclicAnnihilator M hv).coeff j.val =
      -(hv.basis.repr (M.frobenius^[finrank K M.carrier] v) j) := by
  simp [cyclicAnnihilator, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial,
    SkewPolynomial.coeff_sum_monomial_fin, j.isLt, j.isLt.ne.symm]

@[simp]
theorem cyclicAnnihilator_coeff_finrank (M : FrobeniusModuleCat σ)
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    (cyclicAnnihilator M hv).coeff (finrank K M.carrier) = 1 := by
  simp [cyclicAnnihilator, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial,
    SkewPolynomial.coeff_sum_monomial_fin]

@[simp]
theorem cyclicAnnihilator_coeff_gt (M : FrobeniusModuleCat σ)
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    {k : ℕ} (hk : finrank K M.carrier < k) :
    (cyclicAnnihilator M hv).coeff k = 0 := by
  simp [cyclicAnnihilator, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial,
    SkewPolynomial.coeff_sum_monomial_fin, hk.ne, Nat.not_lt_of_ge hk.le]

private theorem frobenius_iterate_finrank_eq_sum (M : FrobeniusModuleCat σ) {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    M.frobenius^[finrank K M.carrier] v =
      ∑ j : Fin (finrank K M.carrier),
        (hv.basis.repr (M.frobenius^[finrank K M.carrier] v) j) • M.frobenius^[j.val] v := by
  simpa only [cyclicBasis_apply] using
    (hv.basis.sum_repr (M.frobenius^[finrank K M.carrier] v)).symm

/-- Over an invertible shift, the constant term of `cyclicAnnihilator M hv` is nonzero (when
`finrank K M = 0`, the constant term is `1`). -/
theorem cyclicAnnihilator_coeff_zero_ne_zero {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    (cyclicAnnihilator M hv).coeff 0 ≠ 0 := by
  by_cases hn : 0 < finrank K M.carrier
  · have : NeZero (finrank K M.carrier) := ⟨hn.ne'⟩
    have hfun : ⇑M.frobeniusEquiv = ⇑M.frobenius := funext M.frobeniusEquiv_apply
    have hzero : (0 : ℕ) = (0 : Fin (finrank K M.carrier)).val := rfl
    rw [hzero, cyclicAnnihilator_coeff_lt]
    refine neg_ne_zero.mpr ?_
    simpa only [hfun] using M.frobeniusEquiv.repr_iterate_zero_ne_zero hv.basis
      (fun i ↦ by rw [cyclicBasis_apply, hfun])
  · have h0 : finrank K M.carrier = 0 := Nat.eq_zero_of_not_pos hn
    rw [← h0, cyclicAnnihilator_coeff_finrank]
    exact one_ne_zero

/-- The cyclic annihilator over an invertible shift has unit constant coefficient. -/
theorem isUnit_cyclicAnnihilator_coeff_zero {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    IsUnit ((cyclicAnnihilator M hv).coeff 0) :=
  IsUnit.mk0 _ (cyclicAnnihilator_coeff_zero_ne_zero M hv)

end CyclicAnnihilator

section Presentation

variable {K : Type u} [Field K] (σ : K ≃+* K) [MulSemiringAction (Multiplicative ℤ) K]

-- The Laurent module has the same elements as M.carrier. In Laurent scalar products,
-- provide that carrier as the expected type of v so elaboration selects the Laurent action.

/-- A cyclic vector is annihilated by the image of its cyclic annihilator polynomial in the skew
Laurent operator ring. -/
theorem toLaurent_cyclicAnnihilator_smul_eq_zero
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    letI := TauCeti.skewLaurentNatAction K
    SkewPolynomial.toLaurent K (cyclicAnnihilator M hv) •
        (show (toSkewLaurentModule σ hσ).obj M from v) = 0 := by
  let := TauCeti.skewLaurentNatAction K
  let v₀ : (toSkewLaurentModule σ hσ).obj M := v
  -- Name the Laurent carrier representative for the subsequent scalar products and sums.
  change SkewPolynomial.toLaurent K (cyclicAnnihilator M hv) • v₀ = 0
  rw [cyclicAnnihilator, _root_.map_add, _root_.map_sum, add_smul, Finset.sum_smul,
    toSkewLaurentModule_toLaurent_monomial_smul, one_smul]
  have hsum : ∑ j : Fin (finrank K M.carrier),
      SkewPolynomial.toLaurent K (SkewPolynomial.monomial j.val
        (-(hv.basis.repr (M.frobenius^[finrank K M.carrier] v) j))) • v₀ =
      -(M.frobenius^[finrank K M.carrier] v) := by
    calc _ = ∑ j : Fin (finrank K M.carrier),
          (-(hv.basis.repr (M.frobenius^[finrank K M.carrier] v) j)) •
            M.frobenius^[j.val] v :=
          Finset.sum_congr rfl fun j _ ↦ toSkewLaurentModule_toLaurent_monomial_smul σ hσ M _ _ v₀
      _ = -(∑ j : Fin (finrank K M.carrier),
          (hv.basis.repr (M.frobenius^[finrank K M.carrier] v) j) •
            M.frobenius^[j.val] v) := by simp only [neg_smul, Finset.sum_neg_distrib]
      _ = -(M.frobenius^[finrank K M.carrier] v) :=
        congrArg Neg.neg (frobenius_iterate_finrank_eq_sum M hv).symm
  rw [hsum]
  exact add_neg_cancel _

private def cyclicPresentationMap
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    letI := TauCeti.skewLaurentNatAction K
    (SkewMonoidAlgebra K (Multiplicative ℤ) ⧸
      (SkewMonoidAlgebra K (Multiplicative ℤ) ∙
        SkewPolynomial.toLaurent K (cyclicAnnihilator M hv))) →ₗ[
      SkewMonoidAlgebra K (Multiplicative ℤ)] (toSkewLaurentModule σ hσ).obj M :=
  letI := TauCeti.skewLaurentNatAction K
  let v₀ : (toSkewLaurentModule σ hσ).obj M := v
  Submodule.liftQSpanSingleton _ (LinearMap.toSpanSingleton _ _ v₀)
    (toLaurent_cyclicAnnihilator_smul_eq_zero σ hσ M hv)

private theorem cyclicPresentationMap_mk
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K)) {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (d : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    letI := TauCeti.skewLaurentNatAction K
    cyclicPresentationMap σ hσ M hv (Submodule.Quotient.mk d) =
      d • (show (toSkewLaurentModule σ hσ).obj M from v) := by
  let := TauCeti.skewLaurentNatAction K
  let v₀ : (toSkewLaurentModule σ hσ).obj M := v
  exact Submodule.liftQSpanSingleton_apply _ (LinearMap.toSpanSingleton _ _ v₀)
    (toLaurent_cyclicAnnihilator_smul_eq_zero σ hσ M hv) d

private theorem cyclicPresentationMap_surjective
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    Function.Surjective (cyclicPresentationMap σ hσ M hv) := by
  let := TauCeti.skewLaurentNatAction K
  intro y
  let y₀ : M.carrier := y
  refine ⟨Submodule.Quotient.mk (∑ j : Fin (finrank K M.carrier),
    single (ofAdd (j.val : ℤ)) (hv.basis.repr y₀ j)), ?_⟩
  rw [cyclicPresentationMap_mk]
  let v₀ : (toSkewLaurentModule σ hσ).obj M := v
  -- Evaluate the quotient map in the Laurent carrier and use coordinates of y in M.carrier.
  change (∑ j : Fin (finrank K M.carrier),
    single (ofAdd (j.val : ℤ)) (hv.basis.repr y₀ j)) • v₀ = y₀
  rw [Finset.sum_smul]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hv.basis.sum_repr y₀)
  rw [toSkewLaurentModule_single_natCast_smul]
  rw [cyclicBasis_apply M hv j]

private theorem rem_eq_zero_of_toLaurent_smul
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    {rem : SkewPolynomial K}
    (hrem_hi : ∀ k, finrank K M.carrier ≤ k → rem.coeff k = 0)
    (hrem_smul : (letI := TauCeti.skewLaurentNatAction K;
      SkewPolynomial.toLaurent K rem • (show (toSkewLaurentModule σ hσ).obj M from v) = 0)) :
    rem = 0 := by
  let := TauCeti.skewLaurentNatAction K
  have hrem_sum : ∑ j : Fin (finrank K M.carrier), rem.coeff j.val • M.frobenius^[j.val] v = 0 := by
    rw [SkewPolynomial.eq_sum_monomial_of_coeff_ge rem hrem_hi, _root_.map_sum,
      Finset.sum_smul] at hrem_smul
    refine Eq.trans ?_ hrem_smul
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (toSkewLaurentModule_toLaurent_monomial_smul σ hσ M j.val (rem.coeff j.val)
      (show (toSkewLaurentModule σ hσ).obj M from v)).symm
  rw [SkewPolynomial.eq_sum_monomial_of_coeff_ge rem hrem_hi]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hind : LinearIndependent K (fun i : Fin (finrank K M.carrier) ↦ M.frobenius^[i.val] v) :=
    (TauCeti.isCyclicVector_iff.mp hv).1
  rw [Fintype.linearIndependent_iff.mp hind _ hrem_sum j, SkewPolynomial.monomial_zero_right]

private theorem cyclicPresentationMap_injective
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    Function.Injective (cyclicPresentationMap σ hσ M hv) := by
  let := TauCeti.skewLaurentNatAction K
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, cyclicPresentationMap_mk] at hq
  obtain ⟨k, r, hkx⟩ := SkewMonoidAlgebra.exists_shiftUnit_pow_mul_mem_range_toLaurent x
  have hr0 : SkewPolynomial.toLaurent K r •
      (show (toSkewLaurentModule σ hσ).obj M from v) = 0 := by
    rw [← hkx, mul_smul, hq, smul_zero]
  obtain ⟨q', rem, hrdecomp, hrem_hi⟩ := SkewPolynomial.exists_eq_mul_add_of_coeff_eq_one
    (cyclicAnnihilator_coeff_finrank M hv) (fun m hm ↦ cyclicAnnihilator_coeff_gt M hv hm) r
  have hrem_smul : SkewPolynomial.toLaurent K rem •
      (show (toSkewLaurentModule σ hσ).obj M from v) = 0 := by
    have hmul : SkewPolynomial.toLaurent K (q' * cyclicAnnihilator M hv) •
        (show (toSkewLaurentModule σ hσ).obj M from v) = 0 := by
      rw [map_mul, mul_smul, toLaurent_cyclicAnnihilator_smul_eq_zero, smul_zero]
    rw [hrdecomp, map_add, add_smul, hmul, zero_add] at hr0
    exact hr0
  have hrem_zero := rem_eq_zero_of_toLaurent_smul σ hσ M hv hrem_hi hrem_smul
  rw [hrem_zero, add_zero] at hrdecomp
  let uinv : SkewMonoidAlgebra K (Multiplicative ℤ) := (((shiftUnit K)⁻¹ ^ k : _) : _)
  refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton.mpr
    ⟨uinv * SkewPolynomial.toLaurent K q', ?_⟩)
  have hinv : uinv * ((shiftUnit K : SkewMonoidAlgebra K (Multiplicative ℤ)) ^ k) = 1 := by
    dsimp [uinv]
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    rw [inv_pow, inv_mul_cancel, Units.val_one]
  calc (uinv * SkewPolynomial.toLaurent K q') • SkewPolynomial.toLaurent K (cyclicAnnihilator M hv)
      = (uinv * SkewPolynomial.toLaurent K q') *
          SkewPolynomial.toLaurent K (cyclicAnnihilator M hv) := smul_eq_mul _ _
    _ = uinv * (((shiftUnit K : SkewMonoidAlgebra K (Multiplicative ℤ)) ^ k) * x) := by
        rw [mul_assoc, ← map_mul, ← hrdecomp, hkx]
    _ = x := by rw [← mul_assoc, hinv, one_mul]

/-- **Cyclic quotient presentation.** A cyclic vector `v` induces a left `K[Φ, Φ⁻¹; σ]`-module
isomorphism `K[Φ, Φ⁻¹; σ] ⧸ K[Φ, Φ⁻¹; σ] P ≃ₗ (toSkewLaurentModule σ hσ).obj M` sending `[1]`
to `v`, where `P = cyclicAnnihilator M hv`. -/
def cyclicPresentationEquiv
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v) :
    letI := TauCeti.skewLaurentNatAction K
    (SkewMonoidAlgebra K (Multiplicative ℤ) ⧸
      (SkewMonoidAlgebra K (Multiplicative ℤ) ∙
        SkewPolynomial.toLaurent K (cyclicAnnihilator M hv))) ≃ₗ[
      SkewMonoidAlgebra K (Multiplicative ℤ)] (toSkewLaurentModule σ hσ).obj M :=
  LinearEquiv.ofBijective (cyclicPresentationMap σ hσ M hv)
    ⟨cyclicPresentationMap_injective σ hσ M hv, cyclicPresentationMap_surjective σ hσ M hv⟩

@[simp]
theorem cyclicPresentationEquiv_mk
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (d : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    letI := TauCeti.skewLaurentNatAction K
    cyclicPresentationEquiv σ hσ M hv (Submodule.Quotient.mk d) =
      d • (show (toSkewLaurentModule σ hσ).obj M from v) := by
  exact cyclicPresentationMap_mk σ hσ M hv d

end Presentation

section CompanionSystems

open CategoryTheory

/-- The matrix difference system associated to the companion operator `Φⁿ + ∑_{j < n} cⱼ Φʲ`
with `n > 0` and unit constant term `c₀`. -/
abbrev companionSystem {R : Type u} [Ring R] (σ : R →+* R) {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) : MatrixDifferenceSystem σ :=
  ⟨n, companionSystemMatrix hn c hc⟩

-- Exposed so that `(companionModule σ hn c hc).carrier` is `ModuleCat.of R (Fin n → R)`.
/-- The difference module associated to the companion operator `Φⁿ + ∑_{j < n} cⱼ Φʲ` on
`Fin n → R`, where `Φ` shifts `e₀ ↦ e₁ ↦ ... ↦ e_{n-1} ↦ ∑ (-cⱼ) eⱼ`. -/
@[expose]
def companionModule {R : Type u} [CommRing R] (σ : R →+* R) {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) : FrobeniusModuleCat σ :=
  (companionSystem σ hn c hc).toFrobeniusModule

instance {R : Type u} [CommRing R] (σ : R →+* R) {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    Module.Finite R (companionModule σ hn c hc).carrier :=
  Module.Finite.of_basis (Pi.basisFun R (Fin n))

/-- A companion module on `Fin n → R` has rank `n`. -/
@[simp]
theorem finrank_companionModule {R : Type u} [CommRing R] [StrongRankCondition R]
    (σ : R →+* R) {n : ℕ} (hn : 0 < n) (c : Fin n → R) (hc : IsUnit (c ⟨0, hn⟩)) :
    finrank R (companionModule σ hn c hc).carrier = n :=
  Module.finrank_fin_fun R

/-- In standard coordinates, the system matrix of a companion module is its defining matrix. -/
@[simp]
theorem systemMatrix_companionModule {R : Type u} [CommRing R] (σ : R →+* R) {n : ℕ}
    (hn : 0 < n) (c : Fin n → R) (hc : IsUnit (c ⟨0, hn⟩)) :
    (companionModule σ hn c hc).systemMatrix (Pi.basisFun R (Fin n)) =
      companionSystemMatrix hn c hc :=
  MatrixDifferenceSystem.systemMatrix_toFrobeniusModule (companionSystem σ hn c hc)

/-- Frobenius sends each standard basis vector to the corresponding companion matrix column. -/
theorem companionModule_frobenius_single {R : Type u} [CommRing R] (σ : R →+* R) {n : ℕ}
    (hn : 0 < n) (c : Fin n → R) (hc : IsUnit (c ⟨0, hn⟩)) (j : Fin n) :
    (companionModule σ hn c hc).frobenius (Pi.single j (1 : R)) =
      ∑ i, companionMatrix c i j • Pi.single i (1 : R) := by
  let M := companionModule σ hn c hc
  let b : Basis (Fin n) R M.carrier := Pi.basisFun R (Fin n)
  have h := M.frobenius_basis b j
  have hsys : M.systemMatrix b = companionSystemMatrix hn c hc :=
    systemMatrix_companionModule σ hn c hc
  rw [hsys, companionSystemMatrix_inv] at h
  exact (congrArg M.frobenius (Pi.basisFun_apply R (Fin n) j).symm).trans
    (h.trans (Finset.sum_congr rfl fun i _ ↦
      congrArg (companionMatrix c i j • ·) (Pi.basisFun_apply R (Fin n) i)))

/-- In `companionModule σ hn c hc`, the `k`-th iterate of `Φ` sends the first standard basis
vector `e₀` to `eₖ` for every `k < n`. -/
theorem frobenius_iterate_companionModule {R : Type u} [CommRing R] (σ : R →+* R) {n : ℕ}
    (hn : 0 < n) (c : Fin n → R) (hc : IsUnit (c ⟨0, hn⟩)) :
    ∀ k (hk : k < n),
      (companionModule σ hn c hc).frobenius^[k] (Pi.single ⟨0, hn⟩ (1 : R)) =
        Pi.single ⟨k, hk⟩ (1 : R)
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < n := Nat.lt_of_succ_lt hk
    let M := companionModule σ hn c hc
    let v₀ : M.carrier := Pi.single ⟨0, hn⟩ (1 : R)
    have hiter : M.frobenius^[k + 1] v₀ = M.frobenius (M.frobenius^[k] v₀) :=
      Function.iterate_succ_apply' _ k v₀
    rw [hiter, frobenius_iterate_companionModule σ hn c hc k hk']
    refine (companionModule_frobenius_single σ hn c hc ⟨k, hk'⟩).trans ?_
    rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
    · rw [companionMatrix_apply, ite_eq_left hk, ite_eq_left rfl, one_smul]
    · intro j _ hj
      have hjk : j.val ≠ k + 1 := Fin.val_ne_of_ne hj
      simp [companionMatrix_apply, hk, hjk]
    · simp

section Comparison

variable {K : Type u} [Field K] {σ : K ≃+* K}

/-- In the cyclic basis `(v, Φ(v), ..., Φⁿ⁻¹(v))`, the system matrix of `M` is the companion
system matrix of `cyclicAnnihilator M hv`. -/
theorem systemMatrix_cyclicBasis (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (hn : 0 < finrank K M.carrier) :
    M.systemMatrix hv.basis =
      companionSystemMatrix hn (fun j ↦ (cyclicAnnihilator M hv).coeff j.val)
        (isUnit_cyclicAnnihilator_coeff_zero M hv) := by
  refine (M.systemMatrix_eq_iff hv.basis _).mpr fun i ↦ ?_
  rw [companionSystemMatrix_inv]
  simp only [cyclicBasis_apply]
  rw [← Function.iterate_succ_apply' M.frobenius i.val v]
  by_cases hi : i.val + 1 < finrank K M.carrier
  · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp [companionMatrix_apply, hi]
    · intro j _ hj
      have hij : j.val ≠ i.val + 1 := Fin.val_ne_of_ne hj
      simp [companionMatrix_apply, hi, hij]
    · simp
  · have hin : i.val.succ = finrank K M.carrier := by omega
    rw [hin, frobenius_iterate_finrank_eq_sum M hv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [companionMatrix_apply, hi, cyclicAnnihilator_coeff_lt]

/-- **Cyclic companion isomorphism.** Any nonzero finite-dimensional difference module `(M, Φ)`
over `(K, σ)` with a cyclic vector `v` is isomorphic to the companion difference module of
`cyclicAnnihilator M hv`. -/
def cyclicCompanionIso (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (hn : 0 < finrank K M.carrier) :
    companionModule (σ : K →+* K) hn (fun j ↦ (cyclicAnnihilator M hv).coeff j.val)
      (isUnit_cyclicAnnihilator_coeff_zero M hv) ≅ M :=
  have hsys : companionSystem (σ : K →+* K) hn (fun j ↦ (cyclicAnnihilator M hv).coeff j.val)
        (isUnit_cyclicAnnihilator_coeff_zero M hv) =
      ⟨finrank K M.carrier, M.systemMatrix hv.basis⟩ :=
    MatrixDifferenceSystem.ext rfl (heq_of_eq (systemMatrix_cyclicBasis M hv hn).symm)
  (eqToIso (congrArg (MatrixDifferenceSystem.realization (σ : K →+* K)).obj hsys)) ≪≫
    MatrixDifferenceSystem.realizationIso M hv.basis

/-- The underlying map of the cyclic companion isomorphism is the cyclic basis realization. -/
theorem cyclicCompanionIso_hom_hom_f (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (hn : 0 < finrank K M.carrier) :
    (cyclicCompanionIso M hv hn).hom.hom.f =
      (MatrixDifferenceSystem.realizationIso M hv.basis).hom.hom.f := by
  let A := companionModule (σ : K →+* K) hn (fun i ↦ (cyclicAnnihilator M hv).coeff i.val)
    (isUnit_cyclicAnnihilator_coeff_zero M hv)
  let B := (MatrixDifferenceSystem.realization (σ : K →+* K)).obj
    ⟨finrank K M.carrier, M.systemMatrix hv.basis⟩
  have hAB : A = B := congrArg (MatrixDifferenceSystem.realization (σ : K →+* K)).obj
    (MatrixDifferenceSystem.ext rfl (heq_of_eq (systemMatrix_cyclicBasis M hv hn).symm))
  -- Both realizations have the same size, so the equality transports coordinates by the identity.
  have he : (eqToHom hAB).hom.f = 𝟙 A.carrier := by
    exact (forget_map _).symm.trans (eqToHom_map (forget _) hAB)
  -- The definition composes the carrier transport with the cyclic basis realization.
  have hcomp : (cyclicCompanionIso M hv hn).hom =
      eqToHom hAB ≫ (MatrixDifferenceSystem.realizationIso M hv.basis).hom := (rfl)
  rw [hcomp, comp_hom_f]
  exact (congrArg (· ≫ (MatrixDifferenceSystem.realizationIso M hv.basis).hom.hom.f) he).trans
    (Category.id_comp _)

/-- The cyclic companion isomorphism sends the standard basis vectors to the Frobenius orbit. -/
@[simp]
theorem cyclicCompanionIso_hom_apply_single (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier}
    (hv : TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier) v)
    (hn : 0 < finrank K M.carrier) (j : Fin (finrank K M.carrier)) :
    (cyclicCompanionIso M hv hn).hom.hom.f (Pi.single j (1 : K)) = M.frobenius^[j.val] v := by
  rw [cyclicCompanionIso_hom_hom_f, MatrixDifferenceSystem.realizationIso_hom_hom_f,
    ← Pi.basisFun_apply K (Fin (finrank K M.carrier)) j]
  exact ((Pi.basisFun K _).equiv_apply j hv.basis (Equiv.refl _)).trans (cyclicBasis_apply M hv j)

/-- The first standard coordinate vector `e₀` is cyclic in `companionModule σ hn c hc` when
`n > 0`. -/
theorem isCyclicVector_companionModule (σ : K →+* K) {n : ℕ} (hn : 0 < n) (c : Fin n → K)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    let M := companionModule σ hn c hc
    TauCeti.IsCyclicVector K M.frobenius.toAddMonoidHom (finrank K M.carrier)
      (Pi.single ⟨0, hn⟩ (1 : K)) := by
  intro M
  have hfin : finrank K M.carrier = n := finrank_companionModule σ hn c hc
  have hind : LinearIndependent K
      (fun j : Fin n ↦ M.frobenius^[j.val] (Pi.single ⟨0, hn⟩ (1 : K))) := by
    have hfun : (fun j : Fin n ↦ M.frobenius^[j.val] (Pi.single ⟨0, hn⟩ (1 : K))) =
        Pi.basisFun K (Fin n) := by
      funext j
      rw [frobenius_iterate_companionModule σ hn c hc j.val j.isLt, Pi.basisFun_apply]
    rw [hfun]
    exact (Pi.basisFun K (Fin n)).linearIndependent
  exact (isCyclicVector_iff_linearIndependent M _).mpr
    (hind.comp (Fin.cast hfin) (Fin.cast_injective hfin))

/-- The first coordinate vector of a companion module satisfies the defining monic relation. -/
theorem companionModule_frobenius_finrank {R : Type u} [CommRing R] (σ : R →+* R) {n : ℕ}
    (hn : 0 < n) (c : Fin n → R) (hc : IsUnit (c ⟨0, hn⟩)) :
    let M := companionModule σ hn c hc
    let v₀ : M.carrier := Pi.single ⟨0, hn⟩ (1 : R)
    M.frobenius^[n] v₀ = ∑ j : Fin n, (-c j) • M.frobenius^[j.val] v₀ := by
  intro M v₀
  have hm : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hstep : M.frobenius^[n] v₀ = M.frobenius (M.frobenius^[n - 1] v₀) := by
    have hpow : M.frobenius^[n] = M.frobenius^[n - 1 + 1] := congrArg (M.frobenius^[·]) hm.symm
    rw [hpow, Function.iterate_succ_apply']
  rw [hstep, frobenius_iterate_companionModule σ hn c hc (n - 1) (Nat.sub_lt hn Nat.one_pos),
    companionModule_frobenius_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobenius_iterate_companionModule σ hn c hc j.val j.isLt]
  simp only [companionMatrix_apply, hm, lt_self_iff_false, ↓reduceIte]
  exact congrArg (fun i : Fin n ↦ (-c j) • Pi.single i (1 : R)) (Fin.eta j j.isLt).symm

private theorem cyclicAnnihilator_companionModule_coeff_lt (σ : K →+* K) {n : ℕ} (hn : 0 < n)
    (c : Fin n → K) (hc : IsUnit (c ⟨0, hn⟩)) {k : ℕ} (hk : k < n) :
    (cyclicAnnihilator (companionModule σ hn c hc)
      (isCyclicVector_companionModule σ hn c hc)).coeff k = c ⟨k, hk⟩ := by
  let M := companionModule σ hn c hc
  let v₀ : M.carrier := Pi.single ⟨0, hn⟩ (1 : K)
  let hv := isCyclicVector_companionModule σ hn c hc
  have hfin : finrank K M.carrier = n := finrank_companionModule σ hn c hc
  have hstep : M.frobenius^[finrank K M.carrier] v₀ =
      ∑ j : Fin (finrank K M.carrier), (-c (j.cast hfin)) • hv.basis j := by
    have hpow : M.frobenius^[finrank K M.carrier] v₀ = M.frobenius^[n] v₀ :=
      congrArg (M.frobenius^[·] v₀) hfin
    rw [hpow, companionModule_frobenius_finrank σ hn c hc]
    exact (Fintype.sum_equiv (finCongr hfin) _ _ fun j ↦
      congrArg (-c (Fin.cast hfin j) • ·) (cyclicBasis_apply M hv j)).symm
  have hlt : k < finrank K M.carrier := hfin.symm ▸ hk
  calc (cyclicAnnihilator M hv).coeff k
      = -(hv.basis.repr (M.frobenius^[finrank K M.carrier] v₀) ⟨k, hlt⟩) :=
        cyclicAnnihilator_coeff_lt M hv ⟨k, hlt⟩
    _ = c ⟨k, hk⟩ := by
        rw [← Basis.equivFun_apply]
        rw [hstep, _root_.map_sum]
        simp only [map_smul, Basis.equivFun_self, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single ⟨k, hlt⟩]
        · simp
        · intro j _ hj'
          simp [hj']
        · simp

/-- The cyclic annihilator of `e₀` in `companionModule σ hn c hc` is `Φⁿ + ∑_{j < n} cⱼ Φʲ`. -/
theorem cyclicAnnihilator_companionModule (σ : K →+* K) {n : ℕ} (hn : 0 < n) (c : Fin n → K)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    cyclicAnnihilator (companionModule σ hn c hc)
        (isCyclicVector_companionModule σ hn c hc) =
      SkewPolynomial.monomial n 1 + ∑ j : Fin n, SkewPolynomial.monomial j.val (c j) := by
  let M := companionModule σ hn c hc
  let hv := isCyclicVector_companionModule σ hn c hc
  have hfin : finrank K M.carrier = n := finrank_companionModule σ hn c hc
  apply SkewPolynomial.ext
  intro k
  rw [SkewPolynomial.coeff_add, SkewPolynomial.coeff_sum_monomial_fin,
    SkewPolynomial.coeff_monomial]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [cyclicAnnihilator_companionModule_coeff_lt σ hn c hc hk, hk, hk.ne.symm]
  · simpa [← hfin] using cyclicAnnihilator_coeff_finrank M hv
  · simp only [ite_eq_right hk.ne, dite_eq_right (Nat.not_lt_of_ge hk.le), add_zero]
    exact cyclicAnnihilator_coeff_gt M hv (hfin.symm ▸ hk)

/-- **Cyclic presentation of a companion module.** When `σ` is an automorphism, `companionModule`
of `P = Φⁿ + ∑_{j < n} cⱼ Φʲ` (`n > 0`, `c₀ ≠ 0`) is isomorphic as a left `K[Φ, Φ⁻¹; σ]`-module
to `K[Φ, Φ⁻¹; σ] ⧸ K[Φ, Φ⁻¹; σ] P`. -/
def companionPresentationEquiv [MulSemiringAction (Multiplicative ℤ) K]
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    {n : ℕ} (hn : 0 < n) (c : Fin n → K) (hc : IsUnit (c ⟨0, hn⟩)) :
    letI := TauCeti.skewLaurentNatAction K
    (SkewMonoidAlgebra K (Multiplicative ℤ) ⧸
      (SkewMonoidAlgebra K (Multiplicative ℤ) ∙
        SkewPolynomial.toLaurent K
          (SkewPolynomial.monomial n 1 + ∑ j : Fin n, SkewPolynomial.monomial j.val (c j)))) ≃ₗ[
      SkewMonoidAlgebra K (Multiplicative ℤ)]
      (toSkewLaurentModule σ hσ).obj (companionModule (σ : K →+* K) hn c hc) :=
  letI := TauCeti.skewLaurentNatAction K
  (Submodule.quotEquivOfEq _ _
    (by rw [cyclicAnnihilator_companionModule (σ : K →+* K) hn c hc])).trans
    (cyclicPresentationEquiv σ hσ (companionModule (σ : K →+* K) hn c hc)
      (isCyclicVector_companionModule (σ : K →+* K) hn c hc))

/-- The companion presentation sends the class of an operator to its action on the first
standard basis vector. -/
@[simp]
theorem companionPresentationEquiv_mk [MulSemiringAction (Multiplicative ℤ) K]
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    {n : ℕ} (hn : 0 < n) (c : Fin n → K) (hc : IsUnit (c ⟨0, hn⟩))
    (d : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    letI := TauCeti.skewLaurentNatAction K
    companionPresentationEquiv hσ hn c hc (Submodule.Quotient.mk d) =
      d • (show (toSkewLaurentModule σ hσ).obj (companionModule (σ : K →+* K) hn c hc) from
        Pi.single ⟨0, hn⟩ (1 : K)) := by
  simp only [companionPresentationEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact cyclicPresentationEquiv_mk σ hσ _ (isCyclicVector_companionModule σ hn c hc) d

end Comparison

end CompanionSystems

end TauCeti.FrobeniusModuleCat


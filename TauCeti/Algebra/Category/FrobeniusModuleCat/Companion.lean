/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.CyclicVector
public import TauCeti.Algebra.Category.FrobeniusModuleCat.LaurentModule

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
`TauCeti.FrobeniusModuleCat.companionMatrix c` with explicit inverse `companionMatrixInv` when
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

/-- The monic skew polynomial annihilator `Φⁿ + ∑_{j < n} cⱼ Φʲ` of a cyclic vector `v` in a
finite-dimensional difference module `(M, Φ)` of rank `n`, where `Φⁿ(v) = ∑_{j < n} (-cⱼ) Φʲ(v)`. -/
def cyclicAnnihilator (M : FrobeniusModuleCat σ) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) : SkewPolynomial K :=
  SkewPolynomial.monomial (finrank K M.carrier) 1 +
    ∑ j : Fin (finrank K M.carrier),
      SkewPolynomial.monomial j.val
        (-((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v) j))

private theorem coeff_finset_sum_skew {R : Type*} [Ring R] {ι : Type*} (s : Finset ι)
    (f : ι → SkewPolynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, SkewPolynomial.coeff_add, Finset.sum_insert ha, ih]

@[simp]
theorem cyclicAnnihilator_coeff_lt (M : FrobeniusModuleCat σ) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) (j : Fin (finrank K M.carrier)) :
    (cyclicAnnihilator M hv).coeff j.val =
      -((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v) j) := by
  rw [cyclicAnnihilator, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial,
    coeff_finset_sum_skew, Finset.sum_eq_single j]
  · simp [SkewPolynomial.coeff_monomial, j.isLt.ne.symm]
  · intro i _ hi
    simp [SkewPolynomial.coeff_monomial, Fin.val_ne_of_ne hi]
  · simp

@[simp]
theorem cyclicAnnihilator_coeff_finrank (M : FrobeniusModuleCat σ) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) :
    (cyclicAnnihilator M hv).coeff (finrank K M.carrier) = 1 := by
  rw [cyclicAnnihilator, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial,
    coeff_finset_sum_skew, Finset.sum_eq_zero]
  · simp
  · intro j _
    simp [SkewPolynomial.coeff_monomial, j.isLt.ne]

@[simp]
theorem cyclicAnnihilator_coeff_gt (M : FrobeniusModuleCat σ) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) {k : ℕ} (hk : finrank K M.carrier < k) :
    (cyclicAnnihilator M hv).coeff k = 0 := by
  rw [cyclicAnnihilator, SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial,
    coeff_finset_sum_skew, Finset.sum_eq_zero]
  · simp [hk.ne]
  · intro j _
    simp [SkewPolynomial.coeff_monomial, (j.isLt.trans hk).ne]

/-- Over an invertible shift, the constant term of `cyclicAnnihilator M hv` is nonzero (when
`finrank K M = 0`, the constant term is `1`). -/
theorem cyclicAnnihilator_coeff_zero_ne_zero {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) :
    (cyclicAnnihilator M hv).coeff 0 ≠ 0 := by
  by_cases hn : 0 < finrank K M.carrier
  · have hzero : (0 : ℕ) = (⟨0, hn⟩ : Fin (finrank K M.carrier)).val := rfl
    rw [hzero, cyclicAnnihilator_coeff_lt]
    have hdep : M.frobenius^[finrank K M.carrier] v =
        ∑ j : Fin (finrank K M.carrier),
          ((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v) j) •
            M.frobenius^[j.val] v := by
      have hsum := (cyclicBasis M hv).sum_repr (M.frobenius^[finrank K M.carrier] v)
      simpa only [cyclicBasis_apply] using hsum.symm
    exact neg_ne_zero.mpr (frobenius_iterate_repr_zero_ne_zero M hn v hv _ hdep)
  · have h0 : finrank K M.carrier = 0 := Nat.eq_zero_of_not_pos hn
    rw [← h0, cyclicAnnihilator_coeff_finrank]
    exact one_ne_zero

end CyclicAnnihilator

section Presentation

variable {K : Type u} [Field K] (σ : K ≃+* K) [MulSemiringAction (Multiplicative ℤ) K]

/-- A cyclic vector is annihilated by the image of its cyclic annihilator polynomial in the skew
Laurent operator ring. -/
theorem toLaurent_cyclicAnnihilator_smul_eq_zero
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) :
    letI := TauCeti.skewLaurentNatAction K
    SkewPolynomial.toLaurent K (cyclicAnnihilator M hv) •
        (show (toSkewLaurentModule σ hσ).obj M from v) = 0 := by
  let := TauCeti.skewLaurentNatAction K
  let v₀ : (toSkewLaurentModule σ hσ).obj M := v
  change SkewPolynomial.toLaurent K (cyclicAnnihilator M hv) • v₀ = 0
  rw [cyclicAnnihilator, _root_.map_add, _root_.map_sum, add_smul, Finset.sum_smul,
    toSkewLaurentModule_toLaurent_monomial_smul, one_smul]
  have hsum : ∑ j : Fin (finrank K M.carrier),
      SkewPolynomial.toLaurent K (SkewPolynomial.monomial j.val
        (-((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v) j))) • v₀ =
      -(M.frobenius^[finrank K M.carrier] v) := by
    calc _ = ∑ j : Fin (finrank K M.carrier),
          (-((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v) j)) •
            M.frobenius^[j.val] v :=
          Finset.sum_congr rfl fun j _ ↦ toSkewLaurentModule_toLaurent_monomial_smul σ hσ M _ _ v₀
      _ = -(∑ j : Fin (finrank K M.carrier),
          ((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v) j) •
            cyclicBasis M hv j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [neg_smul, cyclicBasis_apply]
      _ = -(M.frobenius^[finrank K M.carrier] v) := by
          rw [(cyclicBasis M hv).sum_repr]
  rw [hsum]
  change M.frobenius^[finrank K M.carrier] v + -(M.frobenius^[finrank K M.carrier] v) = 0
  exact add_neg_cancel _

private theorem skewPolynomial_eq_sum_of_coeff_ge {R : Type*} [Ring R] {n : ℕ}
    (rem : SkewPolynomial R) (hrem : ∀ k, n ≤ k → rem.coeff k = 0) :
    rem = ∑ j : Fin n, SkewPolynomial.monomial j.val (rem.coeff j.val) := by
  apply SkewPolynomial.ext
  intro k
  rw [coeff_finset_sum_skew]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [SkewPolynomial.coeff_monomial]
    · intro j _ hj
      simp [SkewPolynomial.coeff_monomial, Fin.val_ne_of_ne hj]
    · simp
  · rw [hrem k (Nat.not_lt.mp hk), Finset.sum_eq_zero]
    intro j _
    simp [SkewPolynomial.coeff_monomial, (Nat.lt_of_lt_of_le j.isLt (Nat.not_lt.mp hk)).ne]

private def cyclicPresentationMap
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) :
    letI := TauCeti.skewLaurentNatAction K
    (SkewMonoidAlgebra K (Multiplicative ℤ) ⧸
      (SkewMonoidAlgebra K (Multiplicative ℤ) ∙
        SkewPolynomial.toLaurent K (cyclicAnnihilator M hv))) →ₗ[
      SkewMonoidAlgebra K (Multiplicative ℤ)] (toSkewLaurentModule σ hσ).obj M :=
  letI := TauCeti.skewLaurentNatAction K
  let v₀ : (toSkewLaurentModule σ hσ).obj M := v
  let f : SkewMonoidAlgebra K (Multiplicative ℤ) →ₗ[SkewMonoidAlgebra K (Multiplicative ℤ)]
      (toSkewLaurentModule σ hσ).obj M :=
    { toFun d := d • v₀
      map_add' _ _ := add_smul _ _ v₀
      map_smul' _ _ := mul_smul _ _ v₀ }
  Submodule.liftQSpanSingleton _ f (toLaurent_cyclicAnnihilator_smul_eq_zero σ hσ M hv)

private theorem cyclicPresentationMap_surjective
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) :
    Function.Surjective (cyclicPresentationMap σ hσ M hv) := by
  let := TauCeti.skewLaurentNatAction K
  intro y
  let y₀ : M.carrier := y
  refine ⟨Submodule.Quotient.mk (∑ j : Fin (finrank K M.carrier),
    single (ofAdd (j.val : ℤ)) ((cyclicBasis M hv).repr y₀ j)), ?_⟩
  simp only [cyclicPresentationMap, Submodule.liftQSpanSingleton_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  let v₀ : (toSkewLaurentModule σ hσ).obj M := v
  change (∑ j : Fin (finrank K M.carrier),
    (single (ofAdd (j.val : ℤ)) ((cyclicBasis M hv).repr y₀ j))) • v₀ = y₀
  rw [Finset.sum_smul]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ((cyclicBasis M hv).sum_repr y₀)
  rw [toSkewLaurentModule_single_natCast_smul, cyclicBasis_apply]

private theorem rem_eq_zero_of_toLaurent_smul
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K))
    {v : M.carrier} (hv : IsCyclicVector M v) {rem : SkewPolynomial K}
    (hrem_hi : ∀ k, finrank K M.carrier ≤ k → rem.coeff k = 0)
    (hrem_smul : (letI := TauCeti.skewLaurentNatAction K;
      SkewPolynomial.toLaurent K rem • (show (toSkewLaurentModule σ hσ).obj M from v) = 0)) :
    rem = 0 := by
  let := TauCeti.skewLaurentNatAction K
  have hrem_sum : ∑ j : Fin (finrank K M.carrier), rem.coeff j.val • M.frobenius^[j.val] v = 0 := by
    rw [skewPolynomial_eq_sum_of_coeff_ge rem hrem_hi, _root_.map_sum, Finset.sum_smul] at hrem_smul
    refine Eq.trans ?_ hrem_smul
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (toSkewLaurentModule_toLaurent_monomial_smul σ hσ M j.val (rem.coeff j.val)
      (show (toSkewLaurentModule σ hσ).obj M from v)).symm
  rw [skewPolynomial_eq_sum_of_coeff_ge rem hrem_hi]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Fintype.linearIndependent_iff.mp hv _ hrem_sum j, SkewPolynomial.monomial_zero_right]

private theorem cyclicPresentationMap_injective
    (hσ : ∀ r : K, (ofAdd (1 : ℤ) : Multiplicative ℤ) • r = σ r)
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) :
    Function.Injective (cyclicPresentationMap σ hσ M hv) := by
  let := TauCeti.skewLaurentNatAction K
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, cyclicPresentationMap, Submodule.liftQSpanSingleton_apply,
    LinearMap.coe_mk, AddHom.coe_mk] at hq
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
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) :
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
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v)
    (d : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    letI := TauCeti.skewLaurentNatAction K
    cyclicPresentationEquiv σ hσ M hv (Submodule.Quotient.mk d) =
      d • (show (toSkewLaurentModule σ hσ).obj M from v) := by
  simp [cyclicPresentationEquiv, cyclicPresentationMap]

end Presentation

section CompanionMatrix

variable {R : Type*} [Ring R]

/-- The Frobenius companion matrix for the monic operator `Φⁿ + ∑_{j < n} cⱼ Φʲ`: columns
`0 ≤ j < n - 1` shift `eⱼ ↦ e_{j+1}` and the last column is `-c`. This matrix represents
`(M.systemMatrix (cyclicBasis M hv))⁻¹`, so `M.systemMatrix (cyclicBasis M hv)` is its inverse. -/
def companionMatrix {n : ℕ} (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.val + 1 < n then (if i.val = j.val + 1 then 1 else 0) else -c i

/-- The explicit inverse of `companionMatrix c` when `n > 0` and `c₀` is a unit: for `l > 0`
column `l` is `e_{l - 1}`, while column `0` encodes division by `-c₀`. -/
def companionMatrixInv {n : ℕ} (hn : 0 < n) (c : Fin n → R) (hc : IsUnit (c ⟨0, hn⟩)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l ↦
    if l.val = 0 then
      if hk : k.val + 1 < n then -(c ⟨k.val + 1, hk⟩ * (↑hc.unit⁻¹ : R))
      else -(↑hc.unit⁻¹ : R)
    else if k.val + 1 = l.val then 1 else 0

private theorem companionMatrixInv_mul_companionMatrix_last {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) (k j : Fin n) (hj : ¬ j.val + 1 < n) :
    ∑ l : Fin n, companionMatrixInv hn c hc k l * companionMatrix c l j =
      if k = j then 1 else 0 := by
  have hunit_mul : (↑hc.unit⁻¹ : R) * c ⟨0, hn⟩ = 1 :=
    (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
  by_cases hk : k.val + 1 < n
  · have hfirst : companionMatrixInv hn c hc k ⟨0, hn⟩ * companionMatrix c ⟨0, hn⟩ j =
        c ⟨k.val + 1, hk⟩ := by
      simp only [companionMatrixInv, companionMatrix, Matrix.of_apply, hj, hk, ↓reduceIte,
        ↓reduceDIte]
      rw [neg_mul_neg, mul_assoc, hunit_mul, mul_one]
    have hkj : k ≠ j := fun h ↦ absurd (h ▸ hk) hj
    simp only [hfirst, hkj, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨k.val + 1, hk⟩]
    · simp [companionMatrixInv, companionMatrix, hj]
    · intro l hl_mem hl
      have hl0 : l.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hl_mem).1 (Fin.ext h)
      have hlk : k.val + 1 ≠ l.val := fun h ↦ hl (Fin.ext h.symm)
      simp [companionMatrixInv, hl0, hlk]
    · simp
  · have hfirst : companionMatrixInv hn c hc k ⟨0, hn⟩ * companionMatrix c ⟨0, hn⟩ j = 1 := by
      simp only [companionMatrixInv, companionMatrix, Matrix.of_apply, hj, hk, ↓reduceIte,
        ↓reduceDIte]
      rw [neg_mul_neg, hunit_mul]
    have hkj : k = j := Fin.ext (by omega)
    rw [hfirst, Finset.sum_eq_zero, add_zero]
    · simp only [hkj, ↓reduceIte]
    · intro l hl
      have hl0 : l.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
      have hlk : k.val + 1 ≠ l.val := by omega
      simp [companionMatrixInv, hl0, hlk]

/-- Left inverse relation `companionMatrixInv hn c hc * companionMatrix c = 1`. -/
theorem companionMatrixInv_mul_companionMatrix {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    companionMatrixInv hn c hc * companionMatrix c = 1 := by
  ext k j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j.val + 1 < n
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · have hj0 : (⟨j.val + 1, hj⟩ : Fin n).val ≠ 0 := by dsimp; omega
      simp only [companionMatrixInv, companionMatrix, Matrix.of_apply, hj, hj0, ↓reduceIte,
        mul_one]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.val ≠ j.val := Fin.val_ne_of_ne hkj
        simp [hkj, hne]
    · intro l _ hl
      have hlj : l.val ≠ j.val + 1 := Fin.val_ne_of_ne hl
      simp [companionMatrix, hj, hlj]
    · simp
  · exact companionMatrixInv_mul_companionMatrix_last hn c hc k j hj

private theorem companionMatrix_mul_companionMatrixInv_zero {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) (i l : Fin n) (hl : l.val = 0) :
    ∑ k : Fin n, companionMatrix c i k * companionMatrixInv hn c hc k l =
      if i = l then 1 else 0 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hlast_val : last.val = n - 1 := rfl
  have hlast_not : ¬ last.val + 1 < n := by omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have hfirst : companionMatrix c i last * companionMatrixInv hn c hc last l =
      c i * (↑hc.unit⁻¹ : R) := by
    simp only [companionMatrix, companionMatrixInv, Matrix.of_apply, hl, ↓reduceIte, hlast_not,
      dite_false, neg_mul_neg]
  rw [hfirst]
  by_cases hi : i.val = 0
  · have hil : i = l := Fin.ext (hi.trans hl.symm)
    have hl0 : l = ⟨0, hn⟩ := Fin.ext hl
    simp only [hil, ↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    · rw [hl0]
      exact (congrArg (· * (↑hc.unit⁻¹ : R)) hc.unit_spec.symm).trans
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    · intro k hk
      have hklast : k.val ≠ last.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hkn : k.val + 1 < n := by omega
      have hne : l.val ≠ k.val + 1 := by omega
      simp [companionMatrix, hkn, hne]
  · have hil : i ≠ l := fun h ↦ hi (h ▸ hl)
    simp only [hil, ↓reduceIte]
    have him : i.val - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨i.val - 1, him⟩]
    · have hk1 : (⟨i.val - 1, him⟩ : Fin n).val + 1 < n := by dsimp; omega
      have hk2 : (⟨i.val - 1, him⟩ : Fin n).val + 1 = i.val := by dsimp; omega
      have hkfin : (⟨(⟨i.val - 1, him⟩ : Fin n).val + 1, hk1⟩ : Fin n) = i := Fin.ext hk2
      have hcm : companionMatrix c i ⟨i.val - 1, him⟩ = 1 := by
        simp [companionMatrix, hk2]
      have hcmi : companionMatrixInv hn c hc ⟨i.val - 1, him⟩ l = -(c i * (↑hc.unit⁻¹ : R)) := by
        simp [companionMatrixInv, hl, hk1, hkfin]
      rw [hcm, hcmi, one_mul, add_neg_cancel]
    · intro k hk hki
      have hklast : k.val ≠ last.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hkn : k.val + 1 < n := by omega
      have hne : i.val ≠ k.val + 1 := fun h ↦ hki (Fin.ext (by dsimp; omega))
      simp only [companionMatrix, Matrix.of_apply, hkn, hne, ↓reduceIte, zero_mul]
    · intro hmem
      exfalso
      exact hmem (Finset.mem_erase.mpr
        ⟨fun h ↦ absurd (congrArg Fin.val h) (by dsimp [last]; omega), Finset.mem_univ _⟩)

/-- Right inverse relation `companionMatrix c * companionMatrixInv hn c hc = 1`. -/
theorem companionMatrix_mul_companionMatrixInv {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    companionMatrix c * companionMatrixInv hn c hc = 1 := by
  ext i l
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hl : l.val = 0
  · exact companionMatrix_mul_companionMatrixInv_zero hn c hc i l hl
  · have hlm : l.val - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨l.val - 1, hlm⟩]
    · have hk2 : (⟨l.val - 1, hlm⟩ : Fin n).val + 1 = l.val := by dsimp; omega
      simp only [companionMatrix, companionMatrixInv, Matrix.of_apply, hl, hk2, ↓reduceIte,
        mul_one]
      by_cases hil : i = l
      · subst hil; simp [i.isLt]
      · have hne : i.val ≠ l.val := Fin.val_ne_of_ne hil
        simp [hil, hne]
    · intro k _ hkl
      have hkne : k.val + 1 ≠ l.val := fun h ↦ hkl (Fin.ext (by dsimp; omega))
      simp [companionMatrixInv, hl, hkne]
    · simp

-- Exposed so that `.val` and `⁻¹.val` are definitionally `companionMatrixInv` and
-- `companionMatrix`.
/-- The invertible system matrix in `GL (Fin n) R` associated to a monic skew polynomial
`Φⁿ + ∑_{j < n} cⱼ Φʲ` with `n > 0` and unit constant term `c₀`: its underlying matrix is
`companionMatrixInv hn c hc`, whose inverse is `companionMatrix c`. -/
@[expose]
def companionSystemMatrix {n : ℕ} (hn : 0 < n) (c : Fin n → R) (hc : IsUnit (c ⟨0, hn⟩)) :
    GL (Fin n) R where
  val := companionMatrixInv hn c hc
  inv := companionMatrix c
  val_inv := companionMatrixInv_mul_companionMatrix hn c hc
  inv_val := companionMatrix_mul_companionMatrixInv hn c hc

@[simp]
theorem companionSystemMatrix_val {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    (companionSystemMatrix hn c hc).val = companionMatrixInv hn c hc := rfl

@[simp]
theorem companionSystemMatrix_inv {n : ℕ} (hn : 0 < n) (c : Fin n → R)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    ((companionSystemMatrix hn c hc)⁻¹).val = companionMatrix c := rfl

end CompanionMatrix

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
    let d : Basis (Fin n) R M.carrier := Pi.basisFun R (Fin n)
    let v₀ : M.carrier := Pi.single ⟨0, hn⟩ (1 : R)
    have hiter : M.frobenius^[k + 1] v₀ = M.frobenius (M.frobenius^[k] v₀) :=
      Function.iterate_succ_apply' _ k v₀
    rw [hiter, frobenius_iterate_companionModule σ hn c hc k hk']
    have he : (Pi.single ⟨k, hk'⟩ (1 : R) : M.carrier) = d ⟨k, hk'⟩ :=
      (Pi.basisFun_apply R (Fin n) ⟨k, hk'⟩).symm
    rw [he, M.frobenius_basis d ⟨k, hk'⟩]
    have hsys : M.systemMatrix d = companionSystemMatrix hn c hc :=
      MatrixDifferenceSystem.systemMatrix_toFrobeniusModule (companionSystem σ hn c hc)
    rw [hsys, companionSystemMatrix_inv, Finset.sum_eq_single ⟨k + 1, hk⟩]
    · simp only [companionMatrix, Matrix.of_apply, hk, ↓reduceIte, one_smul]
      exact Pi.basisFun_apply R (Fin n) ⟨k + 1, hk⟩
    · intro j _ hj
      have hjk : j.val ≠ k + 1 := Fin.val_ne_of_ne hj
      simp [companionMatrix, hk, hjk]
    · simp

section Comparison

variable {K : Type u} [Field K] {σ : K ≃+* K}

/-- In the cyclic basis `(v, Φ(v), ..., Φⁿ⁻¹(v))`, the system matrix of `M` is the companion
system matrix of `cyclicAnnihilator M hv`. -/
theorem systemMatrix_cyclicBasis (M : FrobeniusModuleCat (σ : K →+* K))
    [Module.Finite K M.carrier] {v : M.carrier} (hv : IsCyclicVector M v)
    (hn : 0 < finrank K M.carrier) :
    M.systemMatrix (cyclicBasis M hv) =
      companionSystemMatrix hn (fun j ↦ (cyclicAnnihilator M hv).coeff j.val)
        (IsUnit.mk0 _ (by simpa using cyclicAnnihilator_coeff_zero_ne_zero M hv)) := by
  refine (M.systemMatrix_eq_iff (cyclicBasis M hv) _).mpr fun i ↦ ?_
  rw [companionSystemMatrix_inv, cyclicBasis_apply,
    (Function.iterate_succ_apply' M.frobenius i.val v).symm]
  by_cases hi : i.val + 1 < finrank K M.carrier
  · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp [companionMatrix, hi, cyclicBasis_apply]
    · intro j _ hj
      have hij : j.val ≠ i.val + 1 := Fin.val_ne_of_ne hj
      simp [companionMatrix, hi, hij]
    · simp
  · have hin : i.val.succ = finrank K M.carrier := by omega
    rw [hin]
    calc M.frobenius^[finrank K M.carrier] v
        = ∑ j : Fin (finrank K M.carrier),
            ((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v) j) •
              cyclicBasis M hv j :=
          ((cyclicBasis M hv).sum_repr _).symm
      _ = ∑ j : Fin (finrank K M.carrier),
            companionMatrix (fun l ↦ (cyclicAnnihilator M hv).coeff l.val) j i •
              cyclicBasis M hv j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [companionMatrix, hi, cyclicAnnihilator_coeff_lt]

/-- **Cyclic companion isomorphism.** Any nonzero finite-dimensional difference module `(M, Φ)`
over `(K, σ)` with a cyclic vector `v` is isomorphic to the companion difference module of
`cyclicAnnihilator M hv`. -/
def cyclicCompanionIso (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    {v : M.carrier} (hv : IsCyclicVector M v) (hn : 0 < finrank K M.carrier) :
    companionModule (σ : K →+* K) hn (fun j ↦ (cyclicAnnihilator M hv).coeff j.val)
      (IsUnit.mk0 _ (by simpa using cyclicAnnihilator_coeff_zero_ne_zero M hv)) ≅ M :=
  have hsys : companionSystem (σ : K →+* K) hn (fun j ↦ (cyclicAnnihilator M hv).coeff j.val)
        (IsUnit.mk0 _ (by simpa using cyclicAnnihilator_coeff_zero_ne_zero M hv)) =
      ⟨finrank K M.carrier, M.systemMatrix (cyclicBasis M hv)⟩ :=
    MatrixDifferenceSystem.ext rfl (heq_of_eq (systemMatrix_cyclicBasis M hv hn).symm)
  (eqToIso (congrArg (MatrixDifferenceSystem.realization (σ : K →+* K)).obj hsys)) ≪≫
    MatrixDifferenceSystem.realizationIso M (cyclicBasis M hv)

/-- The first standard coordinate vector `e₀` is cyclic in `companionModule σ hn c hc` when
`n > 0`. -/
theorem isCyclicVector_companionModule (σ : K →+* K) {n : ℕ} (hn : 0 < n) (c : Fin n → K)
    (hc : IsUnit (c ⟨0, hn⟩)) :
    (companionModule σ hn c hc).IsCyclicVector (Pi.single ⟨0, hn⟩ (1 : K)) := by
  let M := companionModule σ hn c hc
  have hfin : finrank K M.carrier = n := @Module.finrank_fin_fun K _ _ n
  have hind : LinearIndependent K
      (fun j : Fin n ↦ M.frobenius^[j.val] (Pi.single ⟨0, hn⟩ (1 : K))) := by
    have hfun : (fun j : Fin n ↦ M.frobenius^[j.val] (Pi.single ⟨0, hn⟩ (1 : K))) =
        Pi.basisFun K (Fin n) := by
      funext j
      rw [frobenius_iterate_companionModule σ hn c hc j.val j.isLt, Pi.basisFun_apply]
    rw [hfun]
    exact (Pi.basisFun K (Fin n)).linearIndependent
  exact hind.comp (Fin.cast hfin) (Fin.cast_injective hfin)

private theorem companionModule_frobenius_finrank (σ : K →+* K) {n : ℕ} (hn : 0 < n)
    (c : Fin n → K) (hc : IsUnit (c ⟨0, hn⟩)) :
    let M := companionModule σ hn c hc
    let v₀ : M.carrier := Pi.single ⟨0, hn⟩ (1 : K)
    M.frobenius^[n] v₀ = ∑ j : Fin n, (-c j) • M.frobenius^[j.val] v₀ := by
  intro M v₀
  let d : Basis (Fin n) K M.carrier := Pi.basisFun K (Fin n)
  have hm : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hnot : ¬ (n - 1) + 1 < n := by omega
  have hstep : M.frobenius^[n] v₀ = M.frobenius (M.frobenius^[n - 1] v₀) := by
    have hpow : M.frobenius^[n] = M.frobenius^[n - 1 + 1] := congrArg (M.frobenius^[·]) hm.symm
    rw [hpow, Function.iterate_succ_apply']
  rw [hstep, frobenius_iterate_companionModule σ hn c hc (n - 1) (Nat.sub_lt hn Nat.one_pos)]
  have he : (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : K) : M.carrier) =
      d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    (Pi.basisFun_apply K (Fin n) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).symm
  rw [he, M.frobenius_basis d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
  have hsys : M.systemMatrix d = companionSystemMatrix hn c hc :=
    MatrixDifferenceSystem.systemMatrix_toFrobeniusModule (companionSystem σ hn c hc)
  rw [hsys, companionSystemMatrix_inv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobenius_iterate_companionModule σ hn c hc j.val j.isLt]
  simp only [companionMatrix, Matrix.of_apply, hnot, ↓reduceIte]
  exact congrArg ((-c j) • ·)
    ((Pi.basisFun_apply K (Fin n) j).trans (congrArg (Pi.single · 1) (Fin.eta j j.isLt).symm))

private theorem cyclicAnnihilator_companionModule_coeff_lt (σ : K →+* K) {n : ℕ} (hn : 0 < n)
    (c : Fin n → K) (hc : IsUnit (c ⟨0, hn⟩)) {k : ℕ} (hk : k < n) :
    (cyclicAnnihilator (companionModule σ hn c hc)
      (isCyclicVector_companionModule σ hn c hc)).coeff k = c ⟨k, hk⟩ := by
  let M := companionModule σ hn c hc
  let v₀ : M.carrier := Pi.single ⟨0, hn⟩ (1 : K)
  let hv := isCyclicVector_companionModule σ hn c hc
  have hfin : finrank K M.carrier = n := @Module.finrank_fin_fun K _ _ n
  have hstep : M.frobenius^[finrank K M.carrier] v₀ =
      ∑ j : Fin (finrank K M.carrier), (-c (j.cast hfin)) • cyclicBasis M hv j := by
    have hpow : M.frobenius^[finrank K M.carrier] v₀ = M.frobenius^[n] v₀ :=
      congrArg (M.frobenius^[·] v₀) hfin
    rw [hpow, companionModule_frobenius_finrank σ hn c hc]
    exact (Fintype.sum_equiv (finCongr hfin) _ _ fun j ↦
      congrArg (-c (Fin.cast hfin j) • ·) (cyclicBasis_apply M hv j)).symm
  have hlt : k < finrank K M.carrier := hfin.symm ▸ hk
  calc (cyclicAnnihilator M hv).coeff k
      = -((cyclicBasis M hv).repr (M.frobenius^[finrank K M.carrier] v₀) ⟨k, hlt⟩) :=
        cyclicAnnihilator_coeff_lt M hv ⟨k, hlt⟩
    _ = c ⟨k, hk⟩ := by
        change -((cyclicBasis M hv).equivFun (M.frobenius^[finrank K M.carrier] v₀) ⟨k, hlt⟩) =
          c ⟨k, hk⟩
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
  have hfin : finrank K M.carrier = n := @Module.finrank_fin_fun K _ _ n
  apply SkewPolynomial.ext
  intro k
  rw [SkewPolynomial.coeff_add, coeff_finset_sum_skew]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [cyclicAnnihilator_companionModule_coeff_lt σ hn c hc hk, SkewPolynomial.coeff_monomial,
      Finset.sum_eq_single ⟨k, hk⟩]
    · simp [SkewPolynomial.coeff_monomial, hk.ne.symm]
    · intro j _ hj'
      simp [SkewPolynomial.coeff_monomial, Fin.val_ne_of_ne hj']
    · simp
  · have hcoeff : (cyclicAnnihilator M hv).coeff (finrank K M.carrier) = 1 :=
      cyclicAnnihilator_coeff_finrank M hv
    rw [hfin] at hcoeff
    rw [hcoeff, SkewPolynomial.coeff_monomial, Finset.sum_eq_zero]
    · simp
    · intro j _
      simp [SkewPolynomial.coeff_monomial, j.isLt.ne]
  · rw [cyclicAnnihilator_coeff_gt M hv (hfin.symm ▸ hk), SkewPolynomial.coeff_monomial,
      Finset.sum_eq_zero]
    · simp [hk.ne]
    · intro j _
      simp [SkewPolynomial.coeff_monomial, (j.isLt.trans hk).ne]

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

end Comparison

end CompanionSystems

end TauCeti.FrobeniusModuleCat


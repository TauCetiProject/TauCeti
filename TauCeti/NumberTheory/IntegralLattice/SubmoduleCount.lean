/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EffectiveBounds.IdealCount.NormFiber
public import TauCeti.RingTheory.DiscreteValuationRing.SubmoduleCount
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder
import TauCeti.RingTheory.Length

/-!
# Sublattices of given index

Submodules of index `i` contain `i • ⊤`. Chinese remaindering decomposes the quotient
into prime-power parts, which can be counted over the local discrete valuation rings.
-/

public section

open scoped NumberField nonZeroDivisors
open Function Ideal IsDedekindDomain IsLocalRing Module Submodule TensorProduct

namespace TauCeti

private theorem span_natCast_smul_top_le {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (N : Submodule R M) {i : ℕ} (hi : i ≠ 0) (hN : N.cardQuot ∣ i) :
    span {(i : R)} • (⊤ : Submodule R M) ≤ N := by
  have : Finite (M ⧸ N) := finite_quotient_of_cardQuot_ne_zero (ne_zero_of_dvd_ne_zero hi hN)
  refine span_smul_le_iff.mpr (fun r hr x _ ↦ ?_)
  rw [Set.mem_singleton_iff.mp hr, ← Submodule.Quotient.mk_eq_zero N]
  change N.mkQ ((i : R) • x) = 0
  rw [map_smul, Nat.cast_smul_eq_nsmul]
  obtain ⟨k, hk⟩ := hN
  rw [hk, cardQuot_apply, mul_comm, mul_nsmul, card_nsmul_eq_zero']

private def quotientSubmoduleEquiv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : Submodule R M) :
    Submodule R (M ⧸ B) ≃ {N : Submodule R M // B ≤ N} :=
  (comapMkQRelIso B).toEquiv

private theorem cardQuot_quotientSubmoduleEquiv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : Submodule R M) (N : Submodule R (M ⧸ B)) :
    (quotientSubmoduleEquiv B N).val.cardQuot = N.cardQuot :=
  cardQuot_comap_of_surjective B.mkQ_surjective N

private def submoduleEquivOfScalarAction {R A X : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower R A X]
    (h : ∀ a : A, ∃ r : R, ∀ x : X, r • x = a • x) :
    Submodule R X ≃ Submodule A X where
  toFun N :=
    { N.toAddSubmonoid with
      smul_mem' := fun a x hx ↦ by
        obtain ⟨r, hr⟩ := h a
        rw [← hr x]
        exact N.smul_mem r hx }
  invFun N := N.restrictScalars R
  left_inv N := by ext x; rfl
  right_inv N := by ext x; rfl

/-- When every coordinate projection is a scalar action, every submodule splits into its
coordinate submodules. -/
private noncomputable def submodulePiEquiv {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (X : ι → Type*) [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0) :
    Submodule R (∀ k, X k) ≃ (∀ k, Submodule R (X k)) := by
  refine
    { toFun := fun N k ↦ N.comap (LinearMap.single R X k)
      invFun := fun N ↦ Submodule.pi Set.univ N
      left_inv := ?_
      right_inv := ?_ }
  · intro N
    ext x
    simp only [Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.mem_comap,
      LinearMap.single_apply]
    refine ⟨fun hx ↦ ?_, fun hx k ↦ ?_⟩
    · have he : (∑ k, Pi.single k (x k)) = x := by
        funext k
        rw [Finset.sum_apply, Fintype.sum_eq_single k (fun l hl ↦ Pi.single_eq_of_ne hl.symm _),
          Pi.single_eq_same]
      rw [← he]
      exact N.sum_mem fun k _ ↦ hx k
    · obtain ⟨r, hr⟩ := h k
      have he : Pi.single k (x k) = r • x := by
        funext l
        change Pi.single k (x k) l = r • x l
        rw [hr]
        by_cases hl : l = k
        · subst l
          simp
        · simp [hl]
      exact he ▸ N.smul_mem r hx
  · intro N
    funext k
    ext x
    simp only [Submodule.mem_comap, LinearMap.single_apply, Submodule.mem_pi, Set.mem_univ,
      true_implies]
    refine ⟨fun hx ↦ by simpa using hx k, fun hx l ↦ ?_⟩
    by_cases hl : l = k
    · subst l
      simpa using hx
    · simp [Pi.single_eq_of_ne hl]

private theorem cardQuot_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
    (N : ∀ k, Submodule R (X k)) :
    (Submodule.pi Set.univ N).cardQuot = ∏ k, (N k).cardQuot := by
  classical
  simp only [cardQuot_apply, Nat.card_congr (Submodule.quotientPi N).toEquiv, Nat.card_pi]

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
    {M : Type*} [AddCommGroup M] [Module R M]

private abbrev PrimeLocalRing (P : HeightOneSpectrum R) := Localization.AtPrime P.asIdeal

private abbrev Stalk (P : HeightOneSpectrum R) (M : Type*) [AddCommGroup M] [Module R M] :=
  PrimeLocalRing P ⊗[R] M

private abbrev StalkPower (P : HeightOneSpectrum R) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) := maximalIdeal (PrimeLocalRing P) ^ n • (⊤ : Submodule (PrimeLocalRing P) (Stalk P M))

private theorem map_prod_prime_powers {ι : Type*} [Fintype ι]
    (P : ι → HeightOneSpectrum R) (a : ι → ℕ) (hP : Injective P) (k : ι) :
    (∏ l, (P l).asIdeal ^ a l).map (algebraMap R (PrimeLocalRing (P k))) =
      maximalIdeal (PrimeLocalRing (P k)) ^ a k := by
  classical
  change Ideal.mapHom (algebraMap R (PrimeLocalRing (P k))) (∏ l, (P l).asIdeal ^ a l) = _
  rw [map_prod, Finset.prod_eq_single k, Ideal.mapHom_apply, Ideal.map_pow,
    IsLocalization.AtPrime.map_eq_maximalIdeal]
  · intro l _ hl
    have hle : ¬ (P l).asIdeal ≤ (P k).asIdeal := fun h ↦
      hl (hP (HeightOneSpectrum.ext ((P l).isMaximal.eq_of_le (P k).isPrime.ne_top h)))
    obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp hle
    rw [Ideal.mapHom_apply, Ideal.map_pow,
      IsLocalization.map_eq_top_of_not_subset (P k).asIdeal.primeCompl
        (PrimeLocalRing (P k)) (fun h ↦ (h hx) (Ideal.mem_primeCompl_iff.mpr hnx)),
      ← Ideal.one_eq_top, one_pow]
  · simp

private noncomputable def quotientTensorEquivAtPrime (P : HeightOneSpectrum R) (n : ℕ) :
    ((R ⧸ P.asIdeal ^ n) ⊗[R] M) ≃ₗ[R] (Stalk P M ⧸ StalkPower P M n) := by
  let A := PrimeLocalRing P
  let B := A ⧸ maximalIdeal A ^ n
  let e : (R ⧸ P.asIdeal ^ n) ≃ₗ[R] B :=
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow P.asIdeal A n).toLinearEquiv
  exact (TensorProduct.congr e (LinearEquiv.refl R M)).trans
    (((AlgebraTensorModule.cancelBaseChange R A A B M).symm.trans
      ((TensorProduct.comm A B (Stalk P M)).trans
        (tensorQuotEquivQuotSMul (Stalk P M) (maximalIdeal A ^ n)))).restrictScalars R)

private theorem smul_quotient_eq_zero {T X : Type*} [CommRing T] [AddCommGroup X] [Module T X]
    (I : Ideal T) {x : T} (hx : x ∈ I) (y : X ⧸ (I • (⊤ : Submodule T X))) :
    x • y = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact smul_mem_smul hx mem_top

private theorem exists_smul_eq_atPrime (P : HeightOneSpectrum R) (n : ℕ) (s : PrimeLocalRing P) :
    ∃ r : R, ∀ x : Stalk P M ⧸ StalkPower P M n, r • x = s • x := by
  let e := IsLocalization.AtPrime.equivQuotMaximalIdealPow P.asIdeal (PrimeLocalRing P) n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ s))
  refine ⟨r, fun x ↦ ?_⟩
  have hm : algebraMap R (PrimeLocalRing P) r - s ∈ maximalIdeal (PrimeLocalRing P) ^ n :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, ←
      IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk P.asIdeal, hr,
      e.apply_symm_apply, sub_self])
  rw [← algebraMap_smul (PrimeLocalRing P) r, ← sub_eq_zero, ← sub_smul]
  exact smul_quotient_eq_zero _ hm x

private noncomputable def quotientSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Submodule R M} {X : ι → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
    (crt : (M ⧸ B) ≃ₗ[R] (∀ k, X k))
    (hscalar : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0)
    (i : ℕ) :
    {N : Submodule R (M ⧸ B) // N.cardQuot = i} ≃
      {N : ∀ k, Submodule R (X k) // ∏ k, (N k).cardQuot = i} :=
  (((submodulePiEquiv X hscalar).symm.trans (orderIsoMapComap crt.symm).toEquiv).subtypeEquiv
    fun N ↦ by
      change _ ↔ ((Submodule.pi Set.univ N).map crt.symm.toLinearMap).cardQuot = i
      rw [cardQuot_map_equiv, cardQuot_pi]).symm

private noncomputable def localQuotientEquiv (P : HeightOneSpectrum R) (a : ℕ) :
    Submodule R (Stalk P M ⧸ StalkPower P M a) ≃
      {N : Submodule (PrimeLocalRing P) (Stalk P M) // StalkPower P M a ≤ N} :=
  (submoduleEquivOfScalarAction (exists_smul_eq_atPrime (M := M) P a)).trans
    (quotientSubmoduleEquiv (StalkPower P M a))

private theorem cardQuot_localQuotientEquiv (P : HeightOneSpectrum R) (a : ℕ)
    (N : Submodule R (Stalk P M ⧸ StalkPower P M a)) :
    (localQuotientEquiv P a N).val.cardQuot = N.cardQuot := by
  let e : Submodule R (Stalk P M ⧸ StalkPower P M a) ≃
      Submodule (PrimeLocalRing P) (Stalk P M ⧸ StalkPower P M a) :=
    submoduleEquivOfScalarAction (exists_smul_eq_atPrime (M := M) P a)
  exact cardQuot_quotientSubmoduleEquiv (StalkPower P M a) (e N)

/-- Factorization of `(i)` and the Chinese remainder theorem identify the index-`i` fibre with
the tuples of local submodules whose indices multiply to `i`. -/
private noncomputable def indexEquivPi {ι : Type*} [Fintype ι]
    (P : ι → HeightOneSpectrum R) (hP : Injective P) (a : ι → ℕ)
    {i : ℕ} (hi : i ≠ 0) (ha : ∏ k, (P k).asIdeal ^ a k = span {(i : R)}) :
    {N : Submodule R M // N.cardQuot = i} ≃
      {N : ∀ k, Submodule (PrimeLocalRing (P k)) (Stalk (P k) M) //
        ∏ k, (N k).cardQuot = i} := by
  classical
  let I : ι → Ideal R := fun k ↦ (P k).asIdeal ^ a k
  let B : Submodule R M := span {(i : R)} • ⊤
  let X : ι → Type _ := fun k ↦ Stalk (P k) M ⧸ StalkPower (P k) M (a k)
  have hI : Pairwise (IsCoprime on I) := fun k l hkl ↦
    (P k).isCoprime_pow_of_ne (P l) (fun h ↦ hkl (hP h)) _ _
  have hinf : (⨅ k, I k) = span {(i : R)} := by
    rw [← ha]
    simpa only [Finset.mem_univ, iInf_pos] using
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime
        (s := Finset.univ) (hI.set_pairwise _)).symm
  let crt : (M ⧸ B) ≃ₗ[R] (∀ k, X k) :=
    (quotEquivOfEq _ _ (congrArg (fun J : Ideal R ↦ J • (⊤ : Submodule R M)) hinf.symm)).trans
      ((Ideal.quotientSMulTopEquivPiTensorProduct M I hI).trans
        (LinearEquiv.piCongrRight fun k ↦ quotientTensorEquivAtPrime (P k) (a k)))
  -- A Chinese remainder lift of a coordinate idempotent projects onto that coordinate.
  have hscalar (k : ι) : ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0 := by
    let v : ι → R := fun l ↦ if l = k then 1 else 0
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hI v
    refine ⟨r, fun l x ↦ ?_⟩
    have hm := Ideal.mem_map_of_mem (algebraMap R (PrimeLocalRing (P l))) (hr l)
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal, map_sub] at hm
    have hz := smul_quotient_eq_zero (X := Stalk (P l) M) _ hm x
    rw [sub_smul, sub_eq_zero, algebraMap_smul, algebraMap_smul] at hz
    simpa [v, ite_smul] using hz
  let singlePowers (k : ι) := StalkPower (P k) M (a k)
  let e (k : ι) : Submodule R (X k) ≃
      {N : Submodule (PrimeLocalRing (P k)) (Stalk (P k) M) // singlePowers k ≤ N} :=
    localQuotientEquiv (P k) (a k)
  have hcard (N : ∀ k, Submodule R (X k)) :
      (∏ k, (e k (N k)).val.cardQuot) = ∏ k, (N k).cardQuot :=
    Finset.prod_congr rfl fun k _ ↦ cardQuot_localQuotientEquiv (P k) (a k) (N k)
  let eGlobal := (Equiv.subtypeSubtypeEquivSubtype (p := fun N : Submodule R M ↦ B ≤ N)
    (q := fun N ↦ N.cardQuot = i) (fun {N} hN ↦
      span_natCast_smul_top_le N hi (hN ▸ dvd_refl i))).symm
  let eQuot := ((quotientSubmoduleEquiv B).subtypeEquiv
    (p := fun N ↦ N.cardQuot = i) (q := fun N ↦ N.val.cardQuot = i) fun N ↦ by
    rw [cardQuot_quotientSubmoduleEquiv]).symm
  let eLocal := (Equiv.piCongrRight e).subtypeEquiv
    (p := fun N ↦ ∏ k, (N k).cardQuot = i)
    (q := fun N ↦ ∏ k, (N k).val.cardQuot = i) fun N ↦
      (congrArg (· = i) (hcard N)).symm.to_iff
  let eSplit := quotientSplitEquiv (X := X) crt hscalar i
  refine eGlobal.trans (eQuot.trans (eSplit.trans (eLocal.trans ?_)))
  let ePi := (Equiv.subtypePiEquivPi (p := fun k N ↦ singlePowers k ≤ N)).symm.subtypeEquiv
    (p := fun N ↦ ∏ k, (N k).val.cardQuot = i)
    (q := fun N ↦ ∏ k, (N.val k).cardQuot = i) (fun _ ↦ Iff.rfl)
  refine ePi.trans (Equiv.subtypeSubtypeEquivSubtype
    (p := fun N : ∀ k, Submodule (PrimeLocalRing (P k)) (Stalk (P k) M) ↦
      ∀ k, singlePowers k ≤ N k) (q := fun N ↦ ∏ k, (N k).cardQuot = i) (fun {N} hN k ↦ ?_))
  have hd : (N k).cardQuot ∣ i :=
    hN ▸ Finset.dvd_prod_of_mem (fun l ↦ (N l).cardQuot) (Finset.mem_univ k)
  have hm := map_prod_prime_powers P a hP k
  rw [ha, Ideal.map_span, Set.image_singleton, map_natCast] at hm
  change StalkPower (P k) M (a k) ≤ N k
  unfold StalkPower
  rw [← hm]
  exact span_natCast_smul_top_le (N k) hi hd

private theorem absNorm_eq_residueCard [Infinite R] [Ring.HasFiniteQuotients R]
    (P : HeightOneSpectrum R) :
    absNorm P.asIdeal = Nat.card (ResidueField (PrimeLocalRing P)) :=
  (Ideal.absNorm_eq_natCard _).trans (Nat.card_congr
    (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal (PrimeLocalRing P)).toEquiv)

private noncomputable abbrev multiplicityAt (J : Ideal R) (P : HeightOneSpectrum R) :=
  (Associates.mk P.asIdeal).count (Associates.mk J).factors

private theorem prime_power_eq_prod {J : Ideal R} (hJ : J ≠ 0)
    (S : Finset (HeightOneSpectrum R))
    (hS : ∀ P ∉ S, multiplicityAt J P = 0) :
    (∏ P : S, P.val.asIdeal ^ multiplicityAt J P.val) = J := by
  calc
    _ = ∏ P ∈ S, P.asIdeal ^ multiplicityAt J P := Finset.prod_coe_sort _ _
    _ = J := (finprod_eq_finsetProd_of_mulSupport_subset _ (by
      intro P hP
      by_contra hn
      exact hP (by simp [hS P hn]))).symm.trans
        (Ideal.finprod_heightOneSpectrum_factorization hJ)

private theorem multiplicityAt_prod {S : Finset (HeightOneSpectrum R)} (e : S → ℕ) (P : S) :
    multiplicityAt (∏ Q : S, Q.val.asIdeal ^ e Q) P.val = e P := by
  classical
  let e' (Q : HeightOneSpectrum R) := if h : Q ∈ S then e ⟨Q, h⟩ else 0
  have hS : (fun Q : HeightOneSpectrum R ↦ Q.asIdeal ^ e' Q).mulSupport ⊆ S := by
    intro Q hQ
    by_contra hn
    change Q ∉ S at hn
    exact hQ (by simp [e', hn])
  have he := Ideal.count_finprod_asIdeal_pow (Set.Finite.subset S.finite_toSet hS) P.val
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hS, ← Finset.prod_coe_sort] at he
  have h (Q : S) : e' Q.val = e Q := dite_eq_left Q.property
  simpa only [h] using he

private theorem finite_residueField [Ring.HasFiniteQuotients R] (P : HeightOneSpectrum R) :
    Finite (ResidueField (PrimeLocalRing P)) :=
  let _ : Finite (R ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
    (PrimeLocalRing P)).toEquiv

/-- Group local tuples by the ideal whose prime multiplicities are their quotient lengths. -/
private noncomputable def localFiberEquiv
    [Infinite R] [Ring.HasFiniteQuotients R]
    {S : Finset (HeightOneSpectrum R)} (i : ℕ) (hi : i ≠ 0)
    (hS : ∀ J : (Ideal R)⁰, absNorm (J : Ideal R) = i →
      ∀ P ∉ S, multiplicityAt (J : Ideal R) P = 0) :
    {N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M) //
      ∏ P, (N P).cardQuot = i} ≃
    Σ J : {J : (Ideal R)⁰ // absNorm (J : Ideal R) = i}, ∀ P : S,
      {N : Submodule (PrimeLocalRing P.val) (Stalk P.val M) //
        N.cardQuot = absNorm P.val.asIdeal ^ multiplicityAt (J.val : Ideal R) P.val} := by
  classical
  let q (P : S) := absNorm P.val.asIdeal
  let lengthAt (N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M)) (P : S) :=
    (Module.length (PrimeLocalRing P.val) (Stalk P.val M ⧸ N P)).toNat
  let A := {N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M) //
    ∀ P, (N P).cardQuot ≠ 0}
  let f (N : A) : (Ideal R)⁰ :=
    ⟨∏ P : S, P.val.asIdeal ^ lengthAt N.val P,
      mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun P _ ↦ pow_ne_zero _
        P.val.ne_bot)⟩
  have hcard (N : A) (P : S) : (N.val P).cardQuot = q P ^ lengthAt N.val P := by
    have := finite_quotient_of_cardQuot_ne_zero (N.property P)
    rw [cardQuot_apply, show q P = absNorm P.val.asIdeal from rfl, absNorm_eq_residueCard]
    exact natCard_eq_pow_length_toNat
  have hnorm (N : A) : absNorm (f N : Ideal R) = ∏ P, (N.val P).cardQuot := by
    change absNorm (∏ P : S, P.val.asIdeal ^ lengthAt N.val P) = _
    simp only [map_prod, map_pow, hcard, q]
  -- The nonzero local indices are powers of the respective residue cardinalities.
  have hfiber (J : {J : (Ideal R)⁰ // absNorm (J : Ideal R) = i}) (N : A) :
      f N = J.val ↔ ∀ P, (N.val P).cardQuot =
        q P ^ multiplicityAt (J.val : Ideal R) P.val := by
    constructor
    · intro h P
      have hm := multiplicityAt_prod (lengthAt N.val) P
      change multiplicityAt (f N : Ideal R) P.val = _ at hm
      rw [h] at hm
      rw [hcard, hm]
    · intro h
      apply Subtype.ext
      change (∏ P : S, P.val.asIdeal ^ lengthAt N.val P) = _
      rw [← prime_power_eq_prod (mem_nonZeroDivisors_iff_ne_zero.mp J.val.property)
        S (hS J.val J.property)]
      refine Finset.prod_congr rfl fun P _ ↦ ?_
      have := finite_residueField P.val
      have hq : 1 < q P := by
        dsimp [q]
        rw [absNorm_eq_residueCard]
        exact Finite.one_lt_card
      rw [Nat.pow_right_injective hq ((hcard N P).symm.trans (h P))]
  have hnonzero (J : {J : (Ideal R)⁰ // absNorm (J : Ideal R) = i})
      (N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M))
      (hN : ∀ P, (N P).cardQuot = q P ^ multiplicityAt (J.val : Ideal R) P.val) :
      ∀ P, (N P).cardQuot ≠ 0 := fun P ↦ by
    have := finite_residueField P.val
    rw [hN, show q P = Nat.card (ResidueField (PrimeLocalRing P.val)) from absNorm_eq_residueCard _]
    exact pow_ne_zero _ Nat.card_pos.ne'
  have hlocal (N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M))
      (h : ∏ P, (N P).cardQuot = i) :
      ∀ P, (N P).cardQuot ≠ 0 :=
    fun P ↦ Finset.prod_ne_zero_iff.mp (h.symm ▸ hi) P (Finset.mem_univ P)
  let e := (Equiv.subtypeSubtypeEquivSubtype (p := fun N ↦ ∀ P, (N P).cardQuot ≠ 0)
    (q := fun N ↦ ∏ P, (N P).cardQuot = i) (fun {N} h ↦ hlocal N h)).symm
  let g := (Equiv.sigmaSubtypeFiberEquivSubtype f
    (p := fun N ↦ ∏ P, (N.val P).cardQuot = i) (q := fun J ↦ absNorm (J : Ideal R) = i)
    (fun N ↦ by rw [hnorm])).symm
  refine e.trans (g.trans (Equiv.sigmaCongrRight fun J ↦ ?_))
  let t (P : S) (N : Submodule (PrimeLocalRing P.val) (Stalk P.val M)) :=
    N.cardQuot = q P ^ multiplicityAt (J.val : Ideal R) P.val
  exact (Equiv.subtypeEquivRight (hfiber J)).trans
    ((Equiv.subtypeSubtypeEquivSubtype
      (q := fun N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M) ↦
        ∀ P, t P (N P)) (fun {N} ↦ hnonzero J N)).trans
      (Equiv.subtypePiEquivPi (p := t)))

private theorem multiplicityAt_eq_zero_of_notMem {J : Ideal R}
    {P : HeightOneSpectrum R}
    (hP : P ∉ (fun Q : HeightOneSpectrum R ↦ Q.asIdeal ^ multiplicityAt J Q).mulSupport) :
    multiplicityAt J P = 0 := by
  change ¬ P.asIdeal ^ multiplicityAt J P ≠ 1 at hP
  have hpow : P.asIdeal ^ multiplicityAt J P = ⊤ :=
    (not_not.mp hP).trans Ideal.one_eq_top
  exact (Ideal.pow_eq_top_iff.mp hpow).resolve_left P.isPrime.ne_top

private theorem finprod_gaussian_eq_prod (J : Ideal R) (j : ℕ)
    (S : Finset (HeightOneSpectrum R)) (hS : ∀ P ∉ S, multiplicityAt J P = 0) :
    (∏ᶠ P : HeightOneSpectrum R,
      gaussianBinomial (absNorm P.asIdeal) (multiplicityAt J P + j) j) =
      ∏ P : S, gaussianBinomial (absNorm P.val.asIdeal) (multiplicityAt J P.val + j) j := by
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := S) (by
    intro P hP
    by_contra hn
    exact hP (by
      change gaussianBinomial (absNorm P.asIdeal) (multiplicityAt J P + j) j = 1
      rw [hS P hn, zero_add, gaussianBinomial_self]))]
  exact (Finset.prod_coe_sort _ _).symm

private theorem free_stalk [Module.Finite R M] [Module.Projective R M] (P : HeightOneSpectrum R) :
    Module.Free (PrimeLocalRing P) (Stalk P M) :=
  Module.free_of_flat_of_isLocalRing

private theorem finrank_stalk [Module.Finite R M] [Module.Projective R M]
    (P : HeightOneSpectrum R) :
    finrank (PrimeLocalRing P) (Stalk P M) = finrank R M := by
  rw [← rankAtStalk_eq_finrank_tensorProduct ⟨P.asIdeal, P.isPrime⟩,
    ← Ideal.finrank_fiber_eq_rankAtStalk, Ideal.finrank_fiber_eq_finrank]

private theorem finite_local_index [Module.Finite R M] [Module.Projective R M]
    [Ring.HasFiniteQuotients R] (P : HeightOneSpectrum R) (j e : ℕ)
    (h : finrank R M = j) :
    Finite {N : Submodule (PrimeLocalRing P) (Stalk P M) //
      N.cardQuot = Nat.card (ResidueField (PrimeLocalRing P)) ^ e} := by
  have := finite_residueField P
  have := free_stalk (M := M) P
  have : IsDiscreteValuationRing (PrimeLocalRing P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R P.ne_bot _
  let b := finBasisOfFinrankEq (PrimeLocalRing P) (Stalk P M) ((finrank_stalk P).trans h)
  have := IsDiscreteValuationRing.finite_submodule_pi_cardQuot_eq (PrimeLocalRing P) j e
  exact Finite.of_equiv _ (subtypeCardQuotEquiv b.equivFun _).symm

end Dedekind

section NumberField

variable (E : Type*) [Field E] [NumberField E]

/-- A finite projective lattice of rank `j + 1` has a number of submodules of positive index
`i` determined by its rank and the ideals of norm `i`. The factor for a prime of norm `q`
occurring with multiplicity `e` is the Gaussian binomial `[e + j, j]_q`. -/
theorem card_submodule_cardQuot_eq_sum_gaussianBinomial
    (L : Type*) [AddCommGroup L] [Module (𝓞 E) L] [Module.Finite (𝓞 E) L]
    [Module.Projective (𝓞 E) L] {i j : ℕ} (hi : i ≠ 0) (hL : finrank (𝓞 E) L = j + 1) :
    Nat.card {N : Submodule (𝓞 E) L // N.cardQuot = i} =
      ∑ J ∈ normFiber E i, ∏ᶠ P : HeightOneSpectrum (𝓞 E),
        gaussianBinomial (absNorm P.asIdeal)
          ((Associates.mk P.asIdeal).count (Associates.mk (J : Ideal (𝓞 E))).factors + j) j := by
  classical
  let I : Ideal (𝓞 E) := span {(i : 𝓞 E)}
  have hI : I ≠ 0 := fun h ↦ hi (Nat.cast_eq_zero.mp
    ((Ideal.span_singleton_eq_bot (x := (i : 𝓞 E))).mp (h.trans Ideal.zero_eq_bot)))
  let S := (Ideal.hasFiniteMulSupport hI).toFinset
  have hS (P : HeightOneSpectrum (𝓞 E)) (hP : P ∉ S) : multiplicityAt I P = 0 :=
    multiplicityAt_eq_zero_of_notMem
      (fun h ↦ hP ((Set.Finite.mem_toFinset (Ideal.hasFiniteMulSupport hI)).mpr h))
  have hJS (J : (Ideal (𝓞 E))⁰) (hJ : absNorm (J : Ideal (𝓞 E)) = i)
      (P : HeightOneSpectrum (𝓞 E)) (hP : P ∉ S) : multiplicityAt (J : Ideal (𝓞 E)) P = 0 := by
    have hle : I ≤ (J : Ideal (𝓞 E)) := (Ideal.span_singleton_le_iff_mem _).mpr
      (hJ ▸ Ideal.absNorm_mem (J : Ideal (𝓞 E)))
    have hc := Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr hI)
      P.associates_irreducible (Associates.mk_le_mk_iff_dvd.mpr (Ideal.dvd_iff_le.mpr hle))
    exact Nat.eq_zero_of_le_zero (hc.trans (hS P hP).le)
  let global := indexEquivPi (M := L) (fun P : S ↦ P.val) Subtype.val_injective
    (fun P ↦ multiplicityAt I P.val) hi (prime_power_eq_prod hI S hS)
  let fiber := localFiberEquiv (M := L) i hi hJS
  let c := Equiv.subtypeEquivRight
    (fun J : (Ideal (𝓞 E))⁰ ↦ mem_normFiber E (I := J) (n := i))
  let localCount (J : (Ideal (𝓞 E))⁰) (P : S) :=
    {N : Submodule (PrimeLocalRing P.val) (Stalk P.val L) //
      N.cardQuot = absNorm P.val.asIdeal ^ multiplicityAt (J : Ideal (𝓞 E)) P.val}
  have hFinite (J : (Ideal (𝓞 E))⁰) (P : S) : Finite (localCount J P) := by
    unfold localCount
    rw [absNorm_eq_residueCard]
    exact finite_local_index P.val (j + 1) _ hL
  have (J : normFiber E i) : Finite (∀ P : S, localCount J.val P) := by
    have (P : S) := hFinite J.val P
    infer_instance
  let e := Equiv.sigmaCongrLeft
    (β := fun J : normFiber E i ↦ ∀ P : S, localCount J.val P) c.symm
  rw [Nat.card_congr (global.trans (fiber.trans e)), Nat.card_sigma]
  rw [Finset.sum_coe_sort (f := fun J ↦ Nat.card (∀ P : S, localCount J P))]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [Nat.card_pi, finprod_gaussian_eq_prod _ _ S (hJS J ((mem_normFiber E).mp hJ))]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have := finite_residueField P.val
  have := free_stalk (M := L) P.val
  have : IsDiscreteValuationRing (PrimeLocalRing P.val) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 E) P.val.ne_bot _
  unfold localCount
  rw [absNorm_eq_residueCard]
  exact IsDiscreteValuationRing.card_submodule_cardQuot_eq_gaussianBinomial
    ((finrank_stalk P.val).trans hL) _

private theorem gaussian_factor_le_norm_pow (J : Ideal (𝓞 E)) (hJ : J ≠ 0) (j : ℕ) :
    (∏ᶠ P : HeightOneSpectrum (𝓞 E),
      gaussianBinomial (absNorm P.asIdeal) (multiplicityAt J P + j) j) ≤
      absNorm J ^ (j + 1) := by
  classical
  let S := (Ideal.hasFiniteMulSupport hJ).toFinset
  have hS (P : HeightOneSpectrum (𝓞 E)) (hP : P ∉ S) : multiplicityAt J P = 0 :=
    multiplicityAt_eq_zero_of_notMem
      (fun h ↦ hP ((Set.Finite.mem_toFinset (Ideal.hasFiniteMulSupport hJ)).mpr h))
  have hnorm : absNorm J = ∏ P : S, absNorm P.val.asIdeal ^ multiplicityAt J P.val := by
    rw [← prime_power_eq_prod hJ S hS, map_prod]
    simp only [map_pow, prime_power_eq_prod hJ S hS]
  rw [finprod_gaussian_eq_prod _ _ S hS, hnorm, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun P _ ↦ ?_
  rw [← pow_mul]
  apply gaussianBinomial_add_le_pow
  have := finite_residueField P.val
  rw [absNorm_eq_residueCard]
  exact Finite.one_lt_card

/-- For a finite projective lattice of positive rank `j + 1` over the ring of integers of
`E`, the number of submodules of positive index `i` is at most
`i ^ ((j + 1) + log₂ [E : ℚ])`. -/
theorem card_submodule_cardQuot_le_rpow
    (L : Type*) [AddCommGroup L] [Module (𝓞 E) L] [Module.Finite (𝓞 E) L]
    [Module.Projective (𝓞 E) L] {i j : ℕ} (hi : i ≠ 0) (hL : finrank (𝓞 E) L = j + 1) :
    (Nat.card {N : Submodule (𝓞 E) L // N.cardQuot = i} : ℝ) ≤
      (i : ℝ) ^ (((j + 1 : ℕ) : ℝ) + Real.logb 2 (finrank ℚ E)) := by
  classical
  have hsum : Nat.card {N : Submodule (𝓞 E) L // N.cardQuot = i} ≤
      (normFiber E i).card * i ^ (j + 1) := by
    rw [card_submodule_cardQuot_eq_sum_gaussianBinomial E L hi hL,
      ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    rw [← (mem_normFiber E).mp hJ]
    exact gaussian_factor_le_norm_pow E (J : Ideal (𝓞 E))
      (mem_nonZeroDivisors_iff_ne_zero.mp J.property) j
  calc
    _ ≤ ((normFiber E i).card : ℝ) * (i : ℝ) ^ (j + 1) := by exact_mod_cast hsum
    _ ≤ (i : ℝ) ^ Real.logb 2 (finrank ℚ E) * (i : ℝ) ^ (j + 1) := by
      rw [card_normFiber_eq_dedekindZetaCoeff E hi]
      exact mul_le_mul_of_nonneg_right
        (dedekindZetaCoeff_le_rpow_logb_finrank (K := E) hi) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hi), Real.rpow_natCast, mul_comm]

end NumberField

end TauCeti

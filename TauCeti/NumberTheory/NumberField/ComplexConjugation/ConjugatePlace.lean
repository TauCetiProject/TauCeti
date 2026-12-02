/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Friendly.Conjugation
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.CMField.Extension
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# Conjugate and self-conjugate places

Let `K` be a number field. Two finite places `v, v'` of `K` are **conjugate** if, for every CM
subfield `E` of `K`, the complex conjugation `c_E` of `E` carries the place of `E` below `v` to
the place of `E` below `v'`; a place is **self-conjugate** if it is conjugate to itself (Betts–Stix,
Definition 2.17). This is the condition on a place `v` above `p` under which the Hodge–Tate weight
of a `ℚₚ^×`-valued character of `G_K`, pure of weight `n`, is forced to be `n / 2`.

Conjugacy is tested on every CM subfield, but it suffices to test it on the largest one: the CM
subfields of `K` lie in the largest totally real or CM subfield `E_K`
(`TauCeti.NumberField.maximalRealOrCMSubfield`), and contracting a prime from a CM field to a CM
subfield intertwines the two complex conjugations (`NumberField.IsCMField.under_complexConj_smul`).
So if `K` has no CM subfield, any two finite places are conjugate, and otherwise `v, v'` are
conjugate exactly when `c_{E_K}` carries the place of `E_K` below `v` to the one below `v'`
(Betts–Stix, Remark 2.18). Combined with the description of friendly places through complex
conjugation (`IsDedekindDomain.HeightOneSpectrum.isFriendly_iff_complexConj_smul_eq`), the friendly
places of Lawrence–Venkatesh are exactly the self-conjugate places unramified over `ℚ`.

Conjugacy is symmetric but not reflexive: in `ℚ(i)` the two places above `5` are exchanged by
complex conjugation, so they are conjugate to each other while neither is self-conjugate.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.IsConjugate v v'`: the finite places `v, v'` of `K` are
  conjugate.
* `IsDedekindDomain.HeightOneSpectrum.IsSelfConjugate v`: the finite place `v` of `K` is
  self-conjugate.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.IsConjugate.symm`: conjugacy of places is symmetric.
* `IsDedekindDomain.HeightOneSpectrum.isConjugate_of_forall_not_isCMField`: if `K` has no CM
  subfield, any two places are conjugate, so every place is self-conjugate; in particular this
  holds for totally real fields and fields of odd degree.
* `IsDedekindDomain.HeightOneSpectrum.isConjugate_iff_complexConj_smul_eq`: if `E_K` is CM,
  conjugacy is tested on `E_K` alone, and
  `IsDedekindDomain.HeightOneSpectrum.isSelfConjugate_iff_complexConj_smul_eq`: `v` is
  self-conjugate exactly when `c_{E_K}` fixes the place of `E_K` below `v`.
* `IsDedekindDomain.HeightOneSpectrum.isConjugate_iff_complexConj_smul_eq_of_isCMField`: in a CM
  field `K`, `v, v'` are conjugate exactly when `c_K v = v'`.
* `IsDedekindDomain.HeightOneSpectrum.infinite_setOf_isSelfConjugate`: every number field has
  infinitely many self-conjugate places, by the Chebotarev density theorem when it has a CM
  subfield.
* `IsDedekindDomain.HeightOneSpectrum.IsConjugate.of_liesOver`: conjugacy descends along any
  extension of number fields `F → K`, and so does self-conjugacy.
* `IsDedekindDomain.HeightOneSpectrum.isFriendly_iff_ramificationIdx_eq_one_and_isSelfConjugate`:
  a place is friendly exactly when it is unramified over `ℚ` and self-conjugate.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definition 2.17 and
  Remark 2.18.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4,
  Definition 2.7.
-/

public section

open NumberField TauCeti.NumberField

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- Two finite places `v, v'` of a number field `K` are **conjugate** if, for every CM subfield
`E` of `K`, the complex conjugation of `E` carries the place of `E` below `v` to the place of `E`
below `v'` (Betts–Stix, Definition 2.17). If `K` has no CM subfield, any two places are
conjugate. -/
def IsConjugate (v v' : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (E : Subfield K) [IsCMField E],
    IsCMField.complexConj E • v.asIdeal.under (𝓞 E) = v'.asIdeal.under (𝓞 E)

/-- A finite place `v` of a number field `K` is **self-conjugate** if it is conjugate to itself:
for every CM subfield `E` of `K`, the complex conjugation of `E` fixes the place of `E` below
`v` (Betts–Stix, Definition 2.17). -/
def IsSelfConjugate (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  IsConjugate v v

/-- Unfolding lemma for `IsConjugate`. -/
theorem isConjugate_iff {v v' : HeightOneSpectrum (𝓞 K)} :
    IsConjugate v v' ↔ ∀ (E : Subfield K) [IsCMField E],
      IsCMField.complexConj E • v.asIdeal.under (𝓞 E) = v'.asIdeal.under (𝓞 E) :=
  Iff.rfl

/-- A place is self-conjugate exactly when it is conjugate to itself. -/
theorem isSelfConjugate_iff_isConjugate {v : HeightOneSpectrum (𝓞 K)} :
    IsSelfConjugate v ↔ IsConjugate v v :=
  Iff.rfl

/-- **Conjugacy of places is symmetric.** -/
@[symm]
theorem IsConjugate.symm {v v' : HeightOneSpectrum (𝓞 K)} (h : IsConjugate v v') :
    IsConjugate v' v := fun E _ ↦ by
  -- Each complex conjugation is an involution.
  rw [← h E, smul_smul, ← sq, ← IsCMField.orderOf_complexConj E, pow_orderOf_eq_one, one_smul]

/-- Conjugacy of places is symmetric. -/
theorem isConjugate_comm {v v' : HeightOneSpectrum (𝓞 K)} : IsConjugate v v' ↔ IsConjugate v' v :=
  ⟨IsConjugate.symm, IsConjugate.symm⟩

/-- **Fields without CM subfields.** If `K` has no CM subfield, any two finite places of `K` are
conjugate. -/
theorem isConjugate_of_forall_not_isCMField (hK : ∀ E : Subfield K, ¬IsCMField E)
    (v v' : HeightOneSpectrum (𝓞 K)) : IsConjugate v v' :=
  fun E hE ↦ (hK E hE).elim

/-- If `K` has no CM subfield, every finite place of `K` is self-conjugate. -/
theorem isSelfConjugate_of_forall_not_isCMField (hK : ∀ E : Subfield K, ¬IsCMField E)
    (v : HeightOneSpectrum (𝓞 K)) : IsSelfConjugate v :=
  isConjugate_of_forall_not_isCMField hK v v

/-- If `E_K` is not CM, then `K` has no CM subfield, so any two finite places are conjugate. -/
theorem isConjugate_of_not_isCMField (hK : ¬IsCMField (maximalRealOrCMSubfield K))
    (v v' : HeightOneSpectrum (𝓞 K)) : IsConjugate v v' :=
  isConjugate_of_forall_not_isCMField
    (fun E hE ↦ hK (isCMField_maximalRealOrCMSubfield_iff_exists.mpr ⟨E, hE⟩)) v v'

/-- **Totally real fields.** In a totally real field any two finite places are conjugate. -/
@[simp]
theorem isConjugate_of_isTotallyReal [IsTotallyReal K] (v v' : HeightOneSpectrum (𝓞 K)) :
    IsConjugate v v' := by
  refine isConjugate_of_not_isCMField (fun h ↦ ?_) v v'
  rw [isCMField_maximalRealOrCMSubfield_iff_ne_maximalRealSubfield,
    IsTotallyReal.maximalRealSubfield_eq_top] at h
  exact h maximalRealOrCMSubfield_eq_top_of_isTotallyReal

/-- **Fields of odd degree.** A number field of odd degree over `ℚ`, for instance `ℚ(2^(1/3))`,
has no CM subfield, so any two of its finite places are conjugate. -/
theorem isConjugate_of_odd_finrank (h : Odd (Module.finrank ℚ K))
    (v v' : HeightOneSpectrum (𝓞 K)) : IsConjugate v v' :=
  isConjugate_of_not_isCMField (fun hK ↦
    isCMField_maximalRealOrCMSubfield_iff_ne_maximalRealSubfield.mp hK
      (maximalRealOrCMSubfield_eq_maximalRealSubfield_of_odd h)) v v'

/-- If `E_K` is not CM, every finite place of `K` is self-conjugate. -/
theorem isSelfConjugate_of_not_isCMField (hK : ¬IsCMField (maximalRealOrCMSubfield K))
    (v : HeightOneSpectrum (𝓞 K)) : IsSelfConjugate v :=
  isConjugate_of_not_isCMField hK v v

/-- In a totally real field, for instance `ℚ`, every finite place is self-conjugate. -/
@[simp]
theorem isSelfConjugate_of_isTotallyReal [IsTotallyReal K] (v : HeightOneSpectrum (𝓞 K)) :
    IsSelfConjugate v :=
  isConjugate_of_isTotallyReal v v

/-- In a number field of odd degree over `ℚ`, every finite place is self-conjugate. -/
theorem isSelfConjugate_of_odd_finrank (h : Odd (Module.finrank ℚ K))
    (v : HeightOneSpectrum (𝓞 K)) : IsSelfConjugate v :=
  isConjugate_of_odd_finrank h v v

omit [NumberField K] in
/-- **Contraction to a CM subfield.** For CM fields `E → E'` inside `K`, an equation between
contractions of ideals of `𝓞 K` that holds for the complex conjugation of `E'` holds for the
complex conjugation of `E`. -/
private theorem complexConj_smul_under_eq_of_isScalarTower {E E' : Type*} [Field E]
    [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E']
    [Algebra E K] [Algebra E' K] [IsScalarTower E E' K] {P P' : Ideal (𝓞 K)}
    (h : IsCMField.complexConj E' • P.under (𝓞 E') = P'.under (𝓞 E')) :
    IsCMField.complexConj E • P.under (𝓞 E) = P'.under (𝓞 E) := by
  rw [← Ideal.under_under (B := 𝓞 E') P, ← IsCMField.under_complexConj_smul, h, Ideal.under_under]

/-- **Conjugacy is tested on the largest CM subfield.** If the largest totally real or CM
subfield `E_K` of `K` is CM, two finite places `v, v'` of `K` are conjugate exactly when the
complex conjugation of `E_K` carries the place of `E_K` below `v` to the place below `v'`
(Betts–Stix, Remark 2.18). -/
theorem isConjugate_iff_complexConj_smul_eq [IsCMField (maximalRealOrCMSubfield K)]
    {v v' : HeightOneSpectrum (𝓞 K)} :
    IsConjugate v v' ↔ IsCMField.complexConj (maximalRealOrCMSubfield K) •
      v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K)) =
        v'.asIdeal.under (𝓞 (maximalRealOrCMSubfield K)) := by
  refine ⟨fun h ↦ h _, fun h E _ ↦ ?_⟩
  -- A CM subfield `E` lies in `E_K`; contract the equation from `𝓞 E_K` to `𝓞 E`.
  let := (Subfield.inclusion (le_maximalRealOrCMSubfield_iff.mpr (.inr ‹IsCMField E›))).toAlgebra
  have : IsScalarTower E (maximalRealOrCMSubfield K) K := .of_algebraMap_eq fun _ ↦ rfl
  exact complexConj_smul_under_eq_of_isScalarTower h

/-- **Self-conjugacy through the largest CM subfield.** If `E_K` is CM, a finite place `v` of `K`
is self-conjugate exactly when the complex conjugation of `E_K` fixes the place of `E_K` below
`v` (Betts–Stix, Remark 2.18). -/
theorem isSelfConjugate_iff_complexConj_smul_eq [IsCMField (maximalRealOrCMSubfield K)]
    {v : HeightOneSpectrum (𝓞 K)} :
    IsSelfConjugate v ↔ IsCMField.complexConj (maximalRealOrCMSubfield K) •
      v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K)) =
        v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K)) :=
  isConjugate_iff_complexConj_smul_eq

/-- **Every number field has infinitely many self-conjugate finite places** (Betts–Stix,
Remark 2.18). If `K` has a CM subfield, this comes from the Chebotarev density theorem for
`E_K / E_K⁺`. -/
theorem infinite_setOf_isSelfConjugate :
    {v : HeightOneSpectrum (𝓞 K) | IsSelfConjugate v}.Infinite := by
  -- Without a CM subfield every place is self-conjugate. Otherwise, by the Chebotarev density
  -- theorem, infinitely many places of `E_K⁺` have Frobenius the complex conjugation `c` of `E_K`
  -- in `E_K / E_K⁺`; `c` fixes the place of `E_K` above such a place, so every place of `K` above
  -- it is self-conjugate.
  by_cases hK : IsCMField (maximalRealOrCMSubfield K)
  swap
  · simpa [IsSelfConjugate, isConjugate_of_not_isCMField hK] using Set.infinite_univ
  set E := maximalRealOrCMSubfield K
  -- The contractions to `E_K⁺` of the self-conjugate places contain the Chebotarev set of `c`.
  refine Set.Infinite.of_image (fun v : HeightOneSpectrum (𝓞 K) ↦
    v.asIdeal.under (𝓞 (maximalRealSubfield E))) (Set.Infinite.mono ?_
      ((Chebotarev.infinite_frobeniusPrimeSet (maximalRealSubfield E) E
        (ConjClasses.mk (IsCMField.complexConj E))).image asIdeal_injective.injOn))
  rintro _ ⟨𝔭, h𝔭, rfl⟩
  -- `c` is a Frobenius at a prime `Q` of `𝓞 E_K` above `𝔭`, so it fixes `Q`.
  obtain ⟨⟨Q, hQ⟩, hc⟩ := Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
  have := hQ.1
  have := hQ.2
  -- A place `P` of `K` above `Q` is self-conjugate and lies over `𝔭`.
  obtain ⟨⟨P, hP⟩⟩ := Q.nonempty_primesOver (S := 𝓞 K)
  have := hP.1
  have := hP.2
  refine ⟨⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q) P⟩, ?_, ?_⟩
  · refine isSelfConjugate_iff_complexConj_smul_eq.mpr ?_
    dsimp only
    rw [← Ideal.LiesOver.over (P := P) (p := Q)]
    exact hc.mem_stabilizer
  · dsimp only
    rw [← Ideal.under_under (B := 𝓞 E) P, ← Ideal.LiesOver.over (P := P) (p := Q),
      ← Ideal.LiesOver.over (P := Q) (p := 𝔭.asIdeal)]

/-- **Conjugate places of a CM field.** In a CM field `K`, two finite places `v, v'` are
conjugate exactly when complex conjugation carries `v` to `v'`. -/
theorem isConjugate_iff_complexConj_smul_eq_of_isCMField [IsCMField K]
    {v v' : HeightOneSpectrum (𝓞 K)} :
    IsConjugate v v' ↔ IsCMField.complexConj K • v.asIdeal = v'.asIdeal := by
  refine ⟨fun h ↦ ?_, fun h E _ ↦ by rw [← IsCMField.under_complexConj_smul, h]⟩
  -- `E_K = K`, so contraction from `𝓞 K` to `𝓞 E_K` is injective on ideals.
  refine Ideal.comap_injective_of_surjective _
    (RingOfIntegers.algebraMap_surjective_of_eq_top maximalRealOrCMSubfield_eq_top_of_isCMField) ?_
  exact (IsCMField.under_complexConj_smul v.asIdeal).trans (h _)

/-- **Self-conjugate places of a CM field.** In a CM field `K`, a finite place is self-conjugate
exactly when complex conjugation fixes it. -/
theorem isSelfConjugate_iff_complexConj_smul_eq_of_isCMField [IsCMField K]
    {v : HeightOneSpectrum (𝓞 K)} :
    IsSelfConjugate v ↔ IsCMField.complexConj K • v.asIdeal = v.asIdeal :=
  isConjugate_iff_complexConj_smul_eq_of_isCMField

/-- **Conjugacy descends to subfields.** Let `F → K` be an extension of number fields and
`w, w'` the places of `F` below conjugate places `v, v'` of `K`. Then `w, w'` are conjugate. -/
theorem IsConjugate.of_liesOver {F : Type*} [Field F] [NumberField F] [Algebra F K]
    {v v' : HeightOneSpectrum (𝓞 K)} (h : IsConjugate v v') (w w' : HeightOneSpectrum (𝓞 F))
    [v.asIdeal.LiesOver w.asIdeal] [v'.asIdeal.LiesOver w'.asIdeal] : IsConjugate w w' := by
  intro E _
  -- The image `E'` of `E` in `K` is isomorphic to `E`, hence a CM subfield of `K`.
  let f := algebraMap F K
  let E' : Subfield K := E.map f
  let e : E ≃+* E' := E.equivMapOfInjective f f.injective
  let := e.toRingHom.toAlgebra
  have : IsScalarTower E E' K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsTotallyComplex E' := isTotallyComplex_of_algebra E E'
  let := e.symm.toRingHom.toAlgebra
  have : IsCMField E' := IsCMField.of_algebra E' E
  -- Contract the equation for `E'` from `𝓞 E'` to `𝓞 E`, through `𝓞 K`.
  rw [Ideal.LiesOver.over (P := v.asIdeal) (p := w.asIdeal),
    Ideal.LiesOver.over (P := v'.asIdeal) (p := w'.asIdeal), Ideal.under_under, Ideal.under_under]
  exact complexConj_smul_under_eq_of_isScalarTower (h E')

/-- **Self-conjugacy descends to subfields.** For an extension of number fields `F → K`, the
place of `F` below a self-conjugate place of `K` is self-conjugate. -/
theorem IsSelfConjugate.of_liesOver {F : Type*} [Field F] [NumberField F] [Algebra F K]
    {v : HeightOneSpectrum (𝓞 K)} (h : IsSelfConjugate v) (w : HeightOneSpectrum (𝓞 F))
    [v.asIdeal.LiesOver w.asIdeal] : IsSelfConjugate w :=
  IsConjugate.of_liesOver h w w

/-- **Friendly places are the self-conjugate places unramified over `ℚ`.** A finite place `v` of
`K` is friendly in the sense of Lawrence–Venkatesh if and only if it is unramified over `ℚ` and
self-conjugate (Betts–Stix, Remark 2.18). -/
theorem isFriendly_iff_ramificationIdx_eq_one_and_isSelfConjugate (v : HeightOneSpectrum (𝓞 K)) :
    IsFriendly v ↔ v.asIdeal.ramificationIdx ℤ = 1 ∧ IsSelfConjugate v := by
  rw [isFriendly_iff_complexConj_smul_eq]
  refine and_congr_right fun _ ↦ ?_
  by_cases hK : IsCMField (maximalRealOrCMSubfield K)
  · exact ⟨fun h ↦ isSelfConjugate_iff_complexConj_smul_eq.mpr h,
      fun h _ ↦ isSelfConjugate_iff_complexConj_smul_eq.mp h⟩
  · exact ⟨fun _ ↦ isConjugate_of_not_isCMField hK v v, fun _ h ↦ (hK h).elim⟩

/-- A friendly place is self-conjugate. -/
theorem IsFriendly.isSelfConjugate {v : HeightOneSpectrum (𝓞 K)} (h : IsFriendly v) :
    IsSelfConjugate v :=
  ((isFriendly_iff_ramificationIdx_eq_one_and_isSelfConjugate v).mp h).2

end IsDedekindDomain.HeightOneSpectrum

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Height
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.FieldTheory.SquareClassGroup.Real
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.NumberTheory.NumberField.Units.Signature.Basic

import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Data.ZMod.Two
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.NumberTheory.NumberField.SignApproximation
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Equivariance

/-!
# The signature defect of a Selmer group

Let `K` be a field. Pushing a square class forward along the real embedding of each real place `w`
and reading `ℝˣ ⧸ (ℝˣ)²` as `ZMod 2` gives the `ZMod 2`-linear **signature map**
`Kˣ ⧸ (Kˣ)² → (ℤ/2)^{r₁}`, with `(ℤ/2)^{r₁}` written `{w : InfinitePlace K // w.IsReal} → ZMod 2`.
Its component at `w` is `0` on the class of `x` when `x` is positive at `w` and `1` when it is
negative: it is the sign map `NumberField.fieldUnitSignature` of representatives, descended through
squares.

Let `R` be a Dedekind domain with fraction field `K`, such as the ring of integers of a number
field, and let `S` be a set of height-one primes of `R`. The **signature defect** `j` of `S` is the
codimension in `(ℤ/2)^{r₁}` of the image of the Selmer group `K⟮S, 2⟯` under the signature map,
that is, of the signs of the `x ∈ Kˣ` with even valuation at every prime of `R` outside `S`. For
the ring of integers and a finite `S` this is the signature defect of the ring of `S`-integers
`O_S`. The K-book defines it through `H¹(O_S, ℤ/2)`, which Kummer theory identifies with
`K⟮S, 2⟯` when `2` is invertible on `O_S`; that comparison is not made here.

For a number field, `j` is `r₁` minus the dimension of the image, so `0 ≤ j ≤ r₁`, and `j < r₁` when
`r₁ > 0`, because the class of `-1` lies in every Selmer group and is negative at every real place.
Enlarging `S` enlarges the Selmer group, so `j` can only drop as `S` grows. It drops to zero:
weak approximation realizes each of the finitely many sign patterns by an element of `Kˣ`, which
lies in `K⟮S, 2⟯` as soon as `S` contains the finitely many primes at which it has odd valuation.
The defect is also invariant under ring isomorphisms `R ≃+* R'` matching `S` with `S'`, and it
vanishes for `ℚ` and for a totally complex field.

## Main definitions

* `TauCeti.squareClassSignature K`: the signature map `Kˣ ⧸ (Kˣ)² → (ℤ/2)^{r₁}`.
* `TauCeti.selmerSignatureImage K S`: the image of the Selmer group `K⟮S, 2⟯` under the signature
  map.
* `TauCeti.signatureDefect K S`: the codimension of `selmerSignatureImage K S`.

## Main results

* `TauCeti.squareClassSignature_squareClass` and
  `TauCeti.squareClassSignature_squareClass_apply_eq_zero_iff`: the signature map records the signs
  of representatives, as `NumberField.fieldUnitSignature` does.
* `TauCeti.squareClassSignature_surjective`: every sign pattern is realized, by weak approximation.
* `TauCeti.mem_selmerSignatureImage_iff`: the signature image consists of the signatures of the
  units whose odd support lies in `S`.
* `TauCeti.signatureDefect_add_finrank_selmerSignatureImage` and
  `TauCeti.signatureDefect_eq_sub_finrank_selmer`: the defect is `r₁` minus the dimension of the
  signature image.
* `TauCeti.signatureDefect_le_nrRealPlaces` and `TauCeti.signatureDefect_lt_nrRealPlaces`: the
  bounds `j ≤ r₁`, and `j < r₁` when `r₁ > 0`.
* `TauCeti.signatureDefect_rat` and `TauCeti.signatureDefect_of_isTotallyComplex`: the defect
  vanishes for `ℚ` and for a totally complex field.
* `TauCeti.signatureDefect_antitone`: the defect is nonincreasing in `S`.
* `TauCeti.signatureDefect_eq_zero_iff` and `TauCeti.signatureDefect_eventually_eq_zero`: the
  defect vanishes exactly when every sign pattern comes from `K⟮S, 2⟯`, and it vanishes for every
  finite `S` containing a suitable finite set of primes.
* `TauCeti.signatureDefect_eq_of_ringEquiv`: invariance under ring isomorphisms.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.9.6.1 and equations (9.6)–(9.6.2), pp. 520–521, and
  the proof of Corollary VI.9.8, p. 522.
-/

public section

open IsDedekindDomain Module NumberField NumberField.InfinitePlace

namespace TauCeti

section SquareClassSignature

variable (K : Type*) [Field K]

/-- The **signature of a square class**: the `ZMod 2`-linear map `Kˣ ⧸ (Kˣ)² → (ℤ/2)^{r₁}` whose
component at a real place `w` is the sign of the image under the real embedding of `w`, `0` for
positive and `1` for negative (`squareClassSignature_squareClass`). It is the sign map
`x ↦ (sign w(x))_w` on `Kˣ`, descended through squares. -/
noncomputable def squareClassSignature :
    SquareClassGroup K →ₗ[ZMod 2] ({w : InfinitePlace K // w.IsReal} → ZMod 2) :=
  LinearMap.pi fun w ↦
    squareClassGroupRealEquiv.toLinearMap ∘ₗ (embedding_of_isReal w.property).squareClassMap

variable {K}

/-- The signature of the class of `x` has component `0` at the real places where `x` is positive
and `1` at those where `x` is negative. -/
@[simp]
theorem squareClassSignature_squareClass (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    squareClassSignature K (squareClass x) w =
      if 0 < embedding_of_isReal w.property (x : K) then 0 else 1 := by
  rw [squareClassSignature, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, RingHom.squareClassMap_apply,
    squareClassGroupRealEquiv_squareClass]
  exact if_congr (by simp) rfl rfl

/-- The signature of the class of `x` vanishes exactly when `x` is totally positive. -/
theorem squareClassSignature_squareClass_eq_zero_iff (x : Kˣ) :
    squareClassSignature K (squareClass x) = 0 ↔ IsTotallyPositive (x : K) := by
  simp [funext_iff]

/-- The signature of the class of `x` vanishes at `w` exactly when the field-unit signature of `x`
is trivial at `w`: `squareClassSignature` is `NumberField.fieldUnitSignature`, read in `ZMod 2` and
descended through squares. -/
theorem squareClassSignature_squareClass_apply_eq_zero_iff (x : Kˣ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    squareClassSignature K (squareClass x) w = 0 ↔ fieldUnitSignature x w = 1 := by
  simp [QuotientGroup.eq_one_iff]

/-- **Every sign pattern is realized**: by weak approximation at the real places, the signature
map on square classes is surjective. -/
theorem squareClassSignature_surjective [NumberField K] :
    Function.Surjective (squareClassSignature K) := by
  intro f
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_forall_isReal_pos (K := K)
    (fun w ↦ if f w = 0 then 1 else -1) fun w ↦ by split_ifs <;> norm_num
  refine ⟨squareClass (Units.mk0 x hx0), funext fun w ↦ ?_⟩
  have hw := hx w
  rw [squareClassSignature_squareClass, Units.val_mk0]
  rcases ZMod.eq_zero_or_eq_one (f w) with hf | hf
  · simp_all
  · simp only [hf, one_ne_zero, ↓reduceIte, neg_one_mul, neg_pos] at hw
    simp [hf, hw.not_gt]

end SquareClassSignature

section SelmerSignatureImage

variable (K : Type*) [Field K] {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]

/-- The **signature image** of the Selmer group `K⟮S, 2⟯`: the signatures of the classes in
`Kˣ ⧸ (Kˣ)²` with even valuation at every height-one prime of `R` outside `S`, a `ZMod 2`-subspace
of `(ℤ/2)^{r₁}`. -/
noncomputable def selmerSignatureImage (S : Set (HeightOneSpectrum R)) :
    Submodule (ZMod 2) ({w : InfinitePlace K // w.IsReal} → ZMod 2) :=
  (AddSubgroup.toZModSubmodule 2 <| Subgroup.toAddSubgroup' <|
    (selmerGroup (R := R) (K := K) (S := S) (n := 2)).map
      quotientRangePowMonoidHomEquiv.toMonoidHom).map (squareClassSignature K)

variable {K}

/-- A sign pattern lies in the signature image of `K⟮S, 2⟯` exactly when it is the signature of a
unit whose class lies in `K⟮S, 2⟯`. -/
theorem mem_selmerSignatureImage_iff_exists_mk_mem {S : Set (HeightOneSpectrum R)}
    {f : {w : InfinitePlace K // w.IsReal} → ZMod 2} :
    f ∈ selmerSignatureImage K S ↔ ∃ x : Kˣ,
      (QuotientGroup.mk x : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := 2) ∧
      squareClassSignature K (squareClass x) = f := by
  simp only [selmerSignatureImage, Submodule.mem_map, AddSubgroup.mem_toZModSubmodule,
    Subgroup.mem_toAddSubgroup', Subgroup.mem_map]
  constructor
  · rintro ⟨t, ⟨y, hy, hyt⟩, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨x, hy, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, quotientRangePowMonoidHomEquiv_mk] at hyt
    rw [Multiplicative.ofAdd.injective hyt]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, hx, by simp⟩, rfl⟩

/-- A sign pattern lies in the signature image of `K⟮S, 2⟯` exactly when it is the signature of a
unit whose valuation is odd only at primes in `S`. -/
theorem mem_selmerSignatureImage_iff {S : Set (HeightOneSpectrum R)}
    {f : {w : InfinitePlace K // w.IsReal} → ZMod 2} :
    f ∈ selmerSignatureImage K S ↔
      ∃ x : Kˣ, oddSupport R x ⊆ S ∧ squareClassSignature K (squareClass x) = f := by
  simp only [mem_selmerSignatureImage_iff_exists_mk_mem, oddSupport_subset_iff_mk_mem_selmerGroup]

/-- The signature of `-1`, negative at every real place, lies in the signature image of every
Selmer group `K⟮S, 2⟯`. -/
theorem squareClassSignature_squareClass_neg_one_mem_selmerSignatureImage
    (S : Set (HeightOneSpectrum R)) :
    squareClassSignature K (squareClass (-1 : Kˣ)) ∈ selmerSignatureImage K S :=
  mem_selmerSignatureImage_iff.mpr ⟨-1, by simp, rfl⟩

/-- The signature image of `K⟮S, 2⟯` grows with `S`. -/
theorem selmerSignatureImage_mono : Monotone (selmerSignatureImage (R := R) K) := by
  intro S S' h f hf
  obtain ⟨x, hx, rfl⟩ := mem_selmerSignatureImage_iff.mp hf
  exact mem_selmerSignatureImage_iff.mpr ⟨x, hx.trans h, rfl⟩

end SelmerSignatureImage

section SignatureDefect

variable (K : Type*) [Field K] {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]

/-- The **signature defect** `j` of a set `S` of height-one primes of `R`: the codimension in
`(ℤ/2)^{r₁}` of the signature image of the Selmer group `K⟮S, 2⟯`. -/
noncomputable def signatureDefect (S : Set (HeightOneSpectrum R)) : ℕ :=
  finrank (ZMod 2) (({w : InfinitePlace K // w.IsReal} → ZMod 2) ⧸ selmerSignatureImage K S)

variable {K}

/-- The signature defect is the dimension of the quotient of `(ℤ/2)^{r₁}` by the signature image
of `K⟮S, 2⟯`. -/
theorem signatureDefect_def (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S =
      finrank (ZMod 2) (({w : InfinitePlace K // w.IsReal} → ZMod 2) ⧸ selmerSignatureImage K S) :=
  (rfl)

/-- **The image formula**, additively: the signature defect and the dimension of the signature
image of `K⟮S, 2⟯` add up to the number `r₁` of real places. -/
theorem signatureDefect_add_finrank_selmerSignatureImage [NumberField K]
    (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S + finrank (ZMod 2) (selmerSignatureImage K S) = nrRealPlaces K := by
  classical
  rw [signatureDefect_def, Submodule.finrank_quotient_add_finrank,
    Module.finrank_fintype_fun_eq_card]

/-- **The image formula**: the signature defect is `r₁` minus the dimension of the signature image
of `K⟮S, 2⟯`. -/
theorem signatureDefect_eq_sub_finrank_selmer [NumberField K] (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S = nrRealPlaces K - finrank (ZMod 2) (selmerSignatureImage K S) := by
  rw [← signatureDefect_add_finrank_selmerSignatureImage S, Nat.add_sub_cancel]

/-- The signature defect is at most the number `r₁` of real places. -/
theorem signatureDefect_le_nrRealPlaces [NumberField K] (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S ≤ nrRealPlaces K :=
  (signatureDefect_add_finrank_selmerSignatureImage S).le.trans' (Nat.le_add_right _ _)

/-- **The real upper bound**: if `K` has a real place, the signature defect is less than `r₁`,
because the class of `-1` lies in `K⟮S, 2⟯` and is negative at every real place. -/
theorem signatureDefect_lt_nrRealPlaces [NumberField K] (h : 0 < nrRealPlaces K)
    (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S < nrRealPlaces K := by
  classical
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp h
  have hne : selmerSignatureImage K S ≠ ⊥ := fun hbot ↦ by
    have hmem := squareClassSignature_squareClass_neg_one_mem_selmerSignatureImage (K := K) S
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrFun hmem w
  have hpos := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
  have := signatureDefect_add_finrank_selmerSignatureImage (K := K) S
  omega

/-- **The rational case**: every Selmer group `ℚ⟮S, 2⟯` has signature defect zero, since `ℚ` has
one real place and `-1` realizes its nontrivial sign. -/
theorem signatureDefect_rat [Algebra R ℚ] [IsFractionRing R ℚ] (S : Set (HeightOneSpectrum R)) :
    signatureDefect ℚ S = 0 := by
  have h : nrRealPlaces ℚ = 1 := by rw [← IsTotallyReal.finrank, Module.finrank_self]
  have := signatureDefect_lt_nrRealPlaces (h ▸ one_pos) S
  omega

/-- A totally complex field has signature defect zero: it has no real places. -/
theorem signatureDefect_of_isTotallyComplex [IsTotallyComplex K]
    (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S = 0 := by
  have : IsEmpty {w : InfinitePlace K // w.IsReal} :=
    ⟨fun w ↦ not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val) w.property⟩
  have : Subsingleton
      (({w : InfinitePlace K // w.IsReal} → ZMod 2) ⧸ selmerSignatureImage K S) :=
    (Submodule.mkQ_surjective _).subsingleton
  exact finrank_zero_of_subsingleton

/-- **The signature defect is nonincreasing in `S`**: enlarging `S` enlarges the Selmer group
`K⟮S, 2⟯` and hence its signature image. -/
theorem signatureDefect_antitone [NumberField K] :
    Antitone (signatureDefect (R := R) K) := by
  intro S S' h
  have := Submodule.finrank_mono (selmerSignatureImage_mono (K := K) h)
  have := signatureDefect_add_finrank_selmerSignatureImage (K := K) S
  have := signatureDefect_add_finrank_selmerSignatureImage (K := K) S'
  omega

/-- The signature defect vanishes exactly when every sign pattern is the signature of a class in
`K⟮S, 2⟯`. -/
theorem signatureDefect_eq_zero_iff [NumberField K] {S : Set (HeightOneSpectrum R)} :
    signatureDefect K S = 0 ↔ selmerSignatureImage K S = ⊤ := by
  rw [signatureDefect_def, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]

/-- **The signature defect eventually vanishes**: every finite set of primes of `R` containing a
suitable finite set `S₀` has signature defect zero. Weak approximation realizes each of the finitely
many sign patterns by a unit of `K`, and `S₀` collects the primes at which these units have odd
valuation. -/
theorem signatureDefect_eventually_eq_zero [NumberField K] :
    ∀ᶠ S : Finset (HeightOneSpectrum R) in Filter.atTop,
      signatureDefect K (S : Set (HeightOneSpectrum R)) = 0 := by
  have hreal (f : {w : InfinitePlace K // w.IsReal} → ZMod 2) :
      ∃ x : Kˣ, squareClassSignature K (squareClass x) = f := by
    obtain ⟨t, rfl⟩ := squareClassSignature_surjective (K := K) f
    exact ⟨_, congrArg _ (squareClass_toMul_out t)⟩
  choose x hx using hreal
  have hfin : (⋃ f, oddSupport R (x f)).Finite :=
    Set.finite_iUnion fun f ↦ oddSupport_finite (x f)
  refine Filter.eventually_atTop.mpr ⟨hfin.toFinset, fun S hS ↦ ?_⟩
  refine signatureDefect_eq_zero_iff.mpr (eq_top_iff.mpr fun f _ ↦ ?_)
  exact mem_selmerSignatureImage_iff.mpr
    ⟨x f, (Set.subset_iUnion (fun f ↦ oddSupport R (x f)) f).trans (hfin.toFinset_subset.mp hS),
      hx f⟩

/-- **Invariance under isomorphism**: a ring isomorphism `e : R ≃+* R'` of Dedekind domains carrying
`S` onto `S'` preserves the signature defect. -/
theorem signatureDefect_eq_of_ringEquiv {R' K' : Type*} [CommRing R'] [IsDedekindDomain R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    signatureDefect K' S' = signatureDefect K S := by
  set σ : K ≃+* K' := IsFractionRing.ringEquivOfRingEquiv e
  set τ : Kˣ ≃* K'ˣ := Units.mapEquiv σ.toMulEquiv
  let Φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (realEquivOfRingEquiv σ)
  have key (u : Kˣ) :
      Φ (squareClassSignature K' (squareClass (τ u))) = squareClassSignature K (squareClass u) := by
    funext w
    simp [Φ, τ]
  have hsel (u : Kˣ) :
      (QuotientGroup.mk (τ u) : K'ˣ ⧸ (powMonoidHom 2 : K'ˣ →* K'ˣ).range) ∈
          selmerGroup (R := R') (K := K') (S := S') (n := 2) ↔
        (QuotientGroup.mk u : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ∈
          selmerGroup (R := R) (K := K) (S := S) (n := 2) := by
    rw [← QuotientGroup.congrRangePowMonoidHom_mk]
    exact selmerGroup.congrRangePowMonoidHom_mem_iff e hS _
  have hmap : (selmerSignatureImage K' S').map (Φ : _ →ₗ[ZMod 2] _) = selmerSignatureImage K S := by
    ext f
    simp only [Submodule.mem_map, mem_selmerSignatureImage_iff_exists_mk_mem]
    constructor
    · rintro ⟨g, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ := τ.surjective y
      exact ⟨u, (hsel u).mp hy, (key u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨τ u, (hsel u).mpr hu, rfl⟩, key u⟩
  exact (Submodule.Quotient.equiv _ _ Φ hmap).finrank_eq

end SignatureDefect

end TauCeti

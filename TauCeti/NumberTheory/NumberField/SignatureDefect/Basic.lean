/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Height.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
public import TauCeti.NumberTheory.NumberField.Units.Signature.SquareClass

import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Equivariance

/-!
# The signature defect of a Selmer group

Let `R` be a Dedekind domain with fraction field `K`, such as the ring of integers of a number
field, and let `S` be a set of height-one primes of `R`. The signature map
`TauCeti.squareClassSignature K : Kˣ ⧸ (Kˣ)² → (ℤ/2)^{r₁}` records the signs of a square class at
the real places of `K`. Its image on the Selmer group `K⟮S, 2⟯`, the classes of the `x ∈ Kˣ` with
even valuation at every prime of `R` outside `S`, is the **signature image** of `S`. The
**signature defect** `j` of `S` is the `Module.finrank` of the quotient of `(ℤ/2)^{r₁}` by the
signature image. When `K` has finitely many real places, as a number field does, this quotient is
finite-dimensional and `j` is the codimension of the signature image; otherwise `j` is the junk
value `0` of `Module.finrank`.

The K-book defines the signature defect `j(O_S)` of a ring of `S`-integers through
`H¹(O_S, ℤ/2)`. When `R` is the ring of integers of a number field and `S` is finite and contains
every prime above `2`, Kummer theory identifies `H¹(O_S, ℤ/2) = H¹(O_S, μ₂)` with `K⟮S, 2⟯`, so `j`
is `j(O_S)`; that comparison is not made here. Without the primes above `2` the two can differ: for
`R = ℤ` and `S = ∅`, `j = 0`, while `H¹(ℤ, ℤ/2) = 0` has a sign cokernel of dimension one.

When `K` has finitely many real places, `j` is their number minus the dimension of the signature
image, and it can only drop as `S` grows, since enlarging `S` enlarges the Selmer group. For a
number field, `j ≤ r₁`, and `j < r₁` when `r₁ > 0`, because the class of `-1` lies in every Selmer
group and is negative at every real place. The defect also drops to zero for a large finite `S`:
weak approximation realizes each of the finitely many sign patterns by an element of `Kˣ`, which
lies in `K⟮S, 2⟯` as soon as `S` contains the finitely many primes at which it has odd valuation.
The signature image and the defect are invariant under ring isomorphisms `R ≃+* R'` matching `S`
with `S'`, and the defect vanishes for `ℚ` and for a totally complex field.

## Main definitions

* `TauCeti.selmerSignatureImage K S`: the image of the Selmer group `K⟮S, 2⟯` under the signature
  map.
* `TauCeti.signatureDefect K S`: the `Module.finrank` of the quotient of `(ℤ/2)^{r₁}` by
  `selmerSignatureImage K S`, its codimension when `K` has finitely many real places.

## Main results

* `TauCeti.mem_selmerSignatureImage_iff`: the signature image consists of the signatures of the
  units whose odd support lies in `S`.
* `TauCeti.signatureDefect_add_finrank_selmerSignatureImage` and
  `TauCeti.signatureDefect_eq_sub_finrank_selmer`: the defect is the number of real places minus
  the dimension of the signature image, for finitely many real places and for a number field.
* `TauCeti.signatureDefect_le_nrRealPlaces` and `TauCeti.signatureDefect_lt_nrRealPlaces`: the
  bounds `j ≤ r₁`, and `j < r₁` when `r₁ > 0`, for a number field.
* `TauCeti.signatureDefect_rat` and `TauCeti.signatureDefect_of_isTotallyComplex`: the defect
  vanishes for `ℚ` and for a totally complex field.
* `TauCeti.signatureDefect_antitone`: the defect is nonincreasing in `S`.
* `TauCeti.signatureDefect_eq_zero_iff` and `TauCeti.signatureDefect_eventually_eq_zero`: the
  defect vanishes exactly when every sign pattern comes from `K⟮S, 2⟯`, and for a number field it
  vanishes for every finite `S` containing a suitable finite set of primes.
* `TauCeti.map_selmerSignatureImage_of_ringEquiv` and `TauCeti.signatureDefect_eq_of_ringEquiv`:
  invariance of the signature image and of the defect under ring isomorphisms.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.9.6.1 and equations (9.6)–(9.6.2), pp. 520–521, and
  the proof of Corollary VI.9.8, p. 522.
-/

public section

open IsDedekindDomain Module NumberField NumberField.InfinitePlace

namespace TauCeti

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
theorem selmerSignatureImage_monotone : Monotone (selmerSignatureImage (R := R) K) := by
  intro S S' h f hf
  obtain ⟨x, hx, rfl⟩ := mem_selmerSignatureImage_iff.mp hf
  exact mem_selmerSignatureImage_iff.mpr ⟨x, hx.trans h, rfl⟩

/-- **Transport of the signature image**: a ring isomorphism `e : R ≃+* R'` of Dedekind domains
carrying `S` onto `S'` matches the signature images of `K'⟮S', 2⟯` and `K⟮S, 2⟯`, through the
bijection of real places induced by the isomorphism `K ≃+* K'` of fraction fields. -/
theorem map_selmerSignatureImage_of_ringEquiv {R' K' : Type*} [CommRing R'] [IsDedekindDomain R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    (selmerSignatureImage K' S').map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (realEquivOfRingEquiv (IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K')) :
          _ →ₗ[ZMod 2] _) =
      selmerSignatureImage K S := by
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
  ext f
  simp only [Submodule.mem_map, mem_selmerSignatureImage_iff_exists_mk_mem]
  constructor
  · rintro ⟨g, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := τ.surjective y
    exact ⟨u, (hsel u).mp hy, (key u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨τ u, (hsel u).mpr hu, rfl⟩, key u⟩

end SelmerSignatureImage

section SignatureDefect

variable (K : Type*) [Field K] {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]

/-- The **signature defect** `j` of a set `S` of height-one primes of `R`: the `Module.finrank` of
the quotient of `(ℤ/2)^{r₁}` by the signature image of the Selmer group `K⟮S, 2⟯`. When `K` has
finitely many real places, as a number field does, the quotient is finite-dimensional and `j` is
the codimension of the signature image (`signatureDefect_add_finrank_selmerSignatureImage`);
otherwise `j` is the junk value `0` of `Module.finrank`. -/
noncomputable def signatureDefect (S : Set (HeightOneSpectrum R)) : ℕ :=
  finrank (ZMod 2) (({w : InfinitePlace K // w.IsReal} → ZMod 2) ⧸ selmerSignatureImage K S)

variable {K}

/-- The signature defect is, by definition, the `Module.finrank` of the quotient of `(ℤ/2)^{r₁}`
by the signature image of `K⟮S, 2⟯`. -/
theorem signatureDefect_def (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S =
      finrank (ZMod 2) (({w : InfinitePlace K // w.IsReal} → ZMod 2) ⧸ selmerSignatureImage K S) :=
  (rfl)

/-- **The image formula**, additively: if `K` has finitely many real places, the signature defect
and the dimension of the signature image of `K⟮S, 2⟯` add up to their number. -/
theorem signatureDefect_add_finrank_selmerSignatureImage
    [Finite {w : InfinitePlace K // w.IsReal}] (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S + finrank (ZMod 2) (selmerSignatureImage K S) =
      Nat.card {w : InfinitePlace K // w.IsReal} := by
  have := Fintype.ofFinite {w : InfinitePlace K // w.IsReal}
  rw [signatureDefect_def, Submodule.finrank_quotient_add_finrank,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **The image formula**: the signature defect of a number field is `r₁` minus the dimension of
the signature image of `K⟮S, 2⟯`. -/
theorem signatureDefect_eq_sub_finrank_selmer [NumberField K] (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S = nrRealPlaces K - finrank (ZMod 2) (selmerSignatureImage K S) := by
  classical
  rw [nrRealPlaces, ← Nat.card_eq_fintype_card,
    ← signatureDefect_add_finrank_selmerSignatureImage S, Nat.add_sub_cancel]

/-- The signature defect of a number field is at most the number `r₁` of real places. -/
theorem signatureDefect_le_nrRealPlaces [NumberField K] (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S ≤ nrRealPlaces K :=
  (signatureDefect_eq_sub_finrank_selmer S).trans_le (Nat.sub_le _ _)

/-- **The real upper bound**: if the number field `K` has a real place, the signature defect is
less than `r₁`, because the class of `-1` lies in `K⟮S, 2⟯` and is negative at every real place. -/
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
  rw [signatureDefect_eq_sub_finrank_selmer]
  omega

/-- **The rational case**: every Selmer group `ℚ⟮S, 2⟯` has signature defect zero, since `ℚ` has
one real place and `-1` realizes its nontrivial sign. -/
@[simp]
theorem signatureDefect_rat [Algebra R ℚ] [IsFractionRing R ℚ] (S : Set (HeightOneSpectrum R)) :
    signatureDefect ℚ S = 0 := by
  have h : nrRealPlaces ℚ = 1 := by rw [← IsTotallyReal.finrank, Module.finrank_self]
  have := signatureDefect_lt_nrRealPlaces (h ▸ one_pos) S
  omega

/-- A totally complex field has signature defect zero: it has no real places. -/
@[simp]
theorem signatureDefect_of_isTotallyComplex [IsTotallyComplex K]
    (S : Set (HeightOneSpectrum R)) :
    signatureDefect K S = 0 := by
  have : IsEmpty {w : InfinitePlace K // w.IsReal} :=
    ⟨fun w ↦ not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val) w.property⟩
  have : Subsingleton
      (({w : InfinitePlace K // w.IsReal} → ZMod 2) ⧸ selmerSignatureImage K S) :=
    (Submodule.mkQ_surjective _).subsingleton
  exact finrank_zero_of_subsingleton

/-- **The signature defect is nonincreasing in `S`** when `K` has finitely many real places:
enlarging `S` enlarges the Selmer group `K⟮S, 2⟯` and hence its signature image. -/
theorem signatureDefect_antitone [Finite {w : InfinitePlace K // w.IsReal}] :
    Antitone (signatureDefect (R := R) K) := by
  intro S S' h
  have := Submodule.finrank_mono (selmerSignatureImage_monotone (K := K) h)
  have := signatureDefect_add_finrank_selmerSignatureImage (K := K) S
  have := signatureDefect_add_finrank_selmerSignatureImage (K := K) S'
  omega

/-- When `K` has finitely many real places, the signature defect vanishes exactly when every sign
pattern is the signature of a class in `K⟮S, 2⟯`. -/
theorem signatureDefect_eq_zero_iff [Finite {w : InfinitePlace K // w.IsReal}]
    {S : Set (HeightOneSpectrum R)} :
    signatureDefect K S = 0 ↔ selmerSignatureImage K S = ⊤ := by
  rw [signatureDefect_def, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]

/-- **The signature defect eventually vanishes**: for a number field, every finite set of primes of
`R` containing a suitable finite set `S₀` has signature defect zero. Weak approximation realizes
each of the finitely many sign patterns by a unit of `K`, and `S₀` collects the primes at which
these units have odd valuation. -/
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
`S` onto `S'` preserves the signature defect, by `map_selmerSignatureImage_of_ringEquiv`. -/
theorem signatureDefect_eq_of_ringEquiv {R' K' : Type*} [CommRing R'] [IsDedekindDomain R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    signatureDefect K' S' = signatureDefect K S := by
  rw [signatureDefect_def, signatureDefect_def]
  exact (Submodule.Quotient.equiv _ _ _
    (map_selmerSignatureImage_of_ringEquiv (K := K) (K' := K') e hS)).finrank_eq

end SignatureDefect

end TauCeti

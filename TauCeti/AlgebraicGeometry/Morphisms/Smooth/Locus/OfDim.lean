/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.Topology.Sober

/-!
# The smooth locus of dimension `d`

For a scheme `X` locally of finite presentation over `Spec R`, the sheaf of relative
differentials `Ω_{X/R}` is finite locally free on the smooth locus `X_sm` of `X ⟶ Spec R`, so its
rank is a locally constant function there. The smooth locus of dimension `d`, `X_sm^{(d)}`, is
the open subscheme of points of `X_sm` at which this rank is `d`.

On `X_sm^{(d)}` the structure morphism is smooth of relative dimension `d`, and the loci for
different `d` are disjoint and cover `X_sm`. They are compatible with passing to an open
subscheme. Over a field `k`, the rank of `Ω_{X/k}` at a smooth point `x` is the local dimension
`dim_x X`, so `X_sm^{(d)} = X_sm` when `X` is pure of dimension `d`.

## Main declarations

* `TauCeti.AlgebraicGeometry.smoothLocusOfDim`: the smooth locus of dimension `d`.
* `TauCeti.AlgebraicGeometry.smoothLocusOfDim_eq_top_iff`: `X_sm^{(d)}` is all of `X` exactly
  when `X` is smooth of relative dimension `d` over `Spec R`.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_smoothLocusOfDim` and
  `TauCeti.AlgebraicGeometry.rank_relativeDifferentials_smoothLocusOfDim`: `X_sm^{(d)}` is smooth
  of relative dimension `d` over `Spec R`, and its sheaf of differentials has rank `d`.
* `TauCeti.AlgebraicGeometry.isReduced_smoothLocusOfDim`: over a reduced ring `R`, `X_sm^{(d)}` is
  reduced.
* `TauCeti.AlgebraicGeometry.iSup_smoothLocusOfDim_eq_smoothLocus` and
  `TauCeti.AlgebraicGeometry.disjoint_smoothLocusOfDim`: the loci partition `X_sm`.
* `TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_eq`: compatibility with open immersions.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_le_smoothLocusOfDim`: `X_sm^{(d)}` is
  the largest open of `X` smooth of relative dimension `d` over `Spec R`.
* `TauCeti.AlgebraicGeometry.preimage_le_smoothLocusOfDim`: if a morphism to `X` is an isomorphism
  over an open part of `X_sm^{(d)}`, the preimage of that part lies in the smooth locus of dimension
  `d` of the source.
* `TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_of_isOpenImmersion`: density of
  `X_sm^{(d)}` passes to open subschemes.
* `TauCeti.AlgebraicGeometry.isClosed_smoothLocusOfDim`: `X_sm^{(d)}` is closed if `X` is smooth.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_dense_smoothLocusOfDim`: a smooth `X` with
  dense `X_sm^{(d)}` is smooth of relative dimension `d`.
* `TauCeti.AlgebraicGeometry.rank_relativeDifferentials_smoothLocus_eq_topologicalKrullDimAt`:
  over a field, the rank at a smooth point is the local dimension.
* `TauCeti.AlgebraicGeometry.smoothLocusOfDim_eq_smoothLocus` and
  `TauCeti.AlgebraicGeometry.rank_relativeDifferentials_smoothLocus_of_isPureDimensional`: for `X`
  pure of dimension `d`, `X_sm^{(d)} = X_sm`, and `Ω_{X/k}` has rank `d` on `X_sm`.
* `TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim_ι`: for `X`
  pure of dimension `d` and reduced `Z` over `X`, the inverse image of `X_sm^{(d)}` in `Z` is
  scheme-theoretically dense if that of `X_sm` is dense.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_isPureDimensional`: a smooth scheme over a
  field, pure of dimension `d`, is smooth of relative dimension `d`.
* `TauCeti.AlgebraicGeometry.exists_genericPoint_specializes_of_mem_minimalPrimes_stalk`: when
  the smooth locus is dense and `X` is pure of dimension `d`, minimal primes of stalks come from
  generic points in `X_sm^{(d)}`.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_smoothLocus_vanishingIdeal_closure_singleton`:
  the smooth locus of a reduced point closure has relative dimension the ambient dimension
  minus the codimension of the point.
* `TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_iff`: over a field, `X_sm^{(d)}` is dense
  exactly when `X` is pure of dimension `d` and `X_sm` is dense.

## References

* The Stacks Project, *Commutative Algebra*, Lemma 10.140.3 (Tag 00TT).
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

variable (X : Scheme.{u}) [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]

/-- The **smooth locus of dimension `d`** of a scheme `X` locally of finite presentation over
`Spec R`: the open subscheme of points of the smooth locus of `X ⟶ Spec R` at which the finite
locally free sheaf of relative differentials of the smooth locus has rank `d`. -/
def smoothLocusOfDim (d : ℕ) : X.Opens :=
  (X ↘ Spec (.of R)).smoothLocus.ι ''ᵁ
    ((FiniteLocallyFreeSheaf.relativeDifferentials R
      (X ↘ Spec (.of R)).smoothLocus).rankLocus d).toOpens

variable {R X}

/-- A point lies in the smooth locus of dimension `d` exactly when it is a smooth point at which
the sheaf of relative differentials of the smooth locus has rank `d`. -/
theorem mem_smoothLocusOfDim_iff {d : ℕ} {x : X} :
    x ∈ smoothLocusOfDim R X d ↔ ∃ hx : x ∈ (X ↘ Spec (.of R)).smoothLocus,
      (FiniteLocallyFreeSheaf.relativeDifferentials R
        (X ↘ Spec (.of R)).smoothLocus).rank ⟨x, hx⟩ = d := by
  refine ⟨?_, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, FiniteLocallyFreeSheaf.mem_rankLocus.mpr h, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨y.property, FiniteLocallyFreeSheaf.mem_rankLocus.mp hy⟩

/-- On a scheme smooth over `Spec R`, a point lies in the smooth locus of dimension `d` exactly
when the sheaf of relative differentials has rank `d` there. -/
theorem mem_smoothLocusOfDim_iff_of_smooth [Smooth (X ↘ Spec (.of R))] {d : ℕ} {x : X} :
    x ∈ smoothLocusOfDim R X d ↔ (FiniteLocallyFreeSheaf.relativeDifferentials R X).rank x = d := by
  have hx : x ∈ (X ↘ Spec (.of R)).smoothLocus := by
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  rw [mem_smoothLocusOfDim_iff, exists_prop_of_true hx]
  -- The inclusion of the smooth locus sends `⟨x, hx⟩` to `x` by definition.
  exact Eq.congr_left (FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion R
    (X ↘ Spec (.of R)).smoothLocus.ι ⟨x, hx⟩)

/-- The smooth locus of dimension `d` is all of `X` exactly when `X` is smooth of relative
dimension `d` over `Spec R`. -/
theorem smoothLocusOfDim_eq_top_iff {d : ℕ} :
    smoothLocusOfDim R X d = ⊤ ↔ SmoothOfRelativeDimension d (X ↘ Spec (.of R)) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : Smooth (X ↘ Spec (.of R)) := by
      refine Scheme.Hom.smoothLocus_eq_top_iff.mp (eq_top_iff.mpr fun x _ ↦ ?_)
      refine (mem_smoothLocusOfDim_iff (R := R) (d := d).mp ?_).1
      rw [h]
      trivial
    refine smoothOfRelativeDimension_of_forall_rank_relativeDifferentials_eq R fun x ↦ ?_
    rw [← mem_smoothLocusOfDim_iff_of_smooth, h]
    trivial
  · have := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
    exact eq_top_iff.mpr fun x _ ↦ mem_smoothLocusOfDim_iff_of_smooth.mpr
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R d x)

/-- On a scheme smooth of relative dimension `d` over `Spec R`, the smooth locus of dimension `d`
is everything. -/
@[simp]
theorem smoothLocusOfDim_eq_top {d : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of R))] :
    smoothLocusOfDim R X d = ⊤ :=
  smoothLocusOfDim_eq_top_iff.mpr ‹_›

variable (R X)

/-- The smooth locus of dimension `d` lies in the smooth locus. -/
theorem smoothLocusOfDim_le_smoothLocus (d : ℕ) :
    smoothLocusOfDim R X d ≤ (X ↘ Spec (.of R)).smoothLocus :=
  fun _ hx ↦ (mem_smoothLocusOfDim_iff.mp hx).1

/-- The smooth loci of the various dimensions cover the smooth locus. -/
theorem iSup_smoothLocusOfDim_eq_smoothLocus :
    ⨆ d, smoothLocusOfDim R X d = (X ↘ Spec (.of R)).smoothLocus := by
  refine le_antisymm (iSup_le (smoothLocusOfDim_le_smoothLocus R X)) fun x hx ↦ ?_
  exact Opens.mem_iSup.mpr ⟨_, mem_smoothLocusOfDim_iff.mpr ⟨hx, rfl⟩⟩

/-- The smooth loci of different dimensions are disjoint. -/
theorem disjoint_smoothLocusOfDim {d e : ℕ} (h : d ≠ e) :
    Disjoint (smoothLocusOfDim R X d) (smoothLocusOfDim R X e) := by
  refine disjoint_iff_inf_le.mpr fun x hx ↦ ?_
  obtain ⟨hxd, hxe⟩ := Opens.mem_inf.mp hx
  obtain ⟨_, hd⟩ := mem_smoothLocusOfDim_iff.mp hxd
  obtain ⟨_, he⟩ := mem_smoothLocusOfDim_iff.mp hxe
  exact absurd (hd.symm.trans he) h

/-- The smooth locus of dimension `d` is smooth of relative dimension `d` over `Spec R`. -/
instance smoothOfRelativeDimension_smoothLocusOfDim (d : ℕ) :
    SmoothOfRelativeDimension d ((smoothLocusOfDim R X d).toScheme ↘ Spec (.of R)) := by
  set V := smoothLocusOfDim R X d
  set W := (X ↘ Spec (.of R)).smoothLocus
  have hVW : V ≤ W := smoothLocusOfDim_le_smoothLocus R X d
  have : (X.homOfLE hVW).IsOver (Spec (.of R)) := ⟨by
    rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, X.homOfLE_ι_assoc]⟩
  have : Smooth (V.toScheme ↘ Spec (.of R)) := by
    rw [← HomIsOver.comp_over (f := X.homOfLE hVW) (S := Spec (.of R))]
    infer_instance
  refine smoothOfRelativeDimension_of_forall_rank_relativeDifferentials_eq R fun v ↦ ?_
  rw [FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion R (X.homOfLE hVW)]
  obtain ⟨hv, hd⟩ := mem_smoothLocusOfDim_iff.mp v.property
  -- `homOfLE_apply'` describes the image of `v.1` as a point of `W` built from `v.1` and its
  -- membership proof; the type ascription states this for `v` itself, which is that point up to
  -- eta, so that `rw` finds it.
  rwa [show X.homOfLE hVW v = ⟨v.val, hv⟩ from X.homOfLE_apply' hVW v.val v.property]

/-- The smooth locus of dimension `d` is smooth over `Spec R`. -/
instance smooth_smoothLocusOfDim (d : ℕ) :
    Smooth ((smoothLocusOfDim R X d).toScheme ↘ Spec (.of R)) :=
  SmoothOfRelativeDimension.smooth d _

/-- Over a reduced ring `R`, the smooth locus of dimension `d` is reduced, even if `X` is not. -/
instance isReduced_smoothLocusOfDim [_root_.IsReduced R] (d : ℕ) :
    IsReduced (smoothLocusOfDim R X d) :=
  ((smoothLocusOfDim R X d).toScheme ↘ Spec (.of R)).isReduced_of_smooth

/-- The sheaf of relative differentials of the smooth locus of dimension `d` has rank `d` at every
point. -/
@[simp]
theorem rank_relativeDifferentials_smoothLocusOfDim (d : ℕ) (x : smoothLocusOfDim R X d) :
    (FiniteLocallyFreeSheaf.relativeDifferentials R (smoothLocusOfDim R X d)).rank x = d :=
  FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply (X := smoothLocusOfDim R X d) R d x

/-- For an open immersion `f : U ⟶ X` over `Spec R`, the smooth locus of dimension `d` of `U` is
the preimage of that of `X`. -/
@[simp]
theorem preimage_smoothLocusOfDim_eq {U : Scheme.{u}} [U.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (U ↘ Spec (.of R))] (f : U ⟶ X) [IsOpenImmersion f]
    [f.IsOver (Spec (.of R))] (d : ℕ) :
    f ⁻¹ᵁ smoothLocusOfDim R X d = smoothLocusOfDim R U d := by
  have hsm : f ⁻¹ᵁ (X ↘ Spec (.of R)).smoothLocus = (U ↘ Spec (.of R)).smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq]
    simp only [HomIsOver.comp_over]
  -- The restriction `g : U_sm ⟶ X_sm` of `f` is an open immersion over `Spec R`.
  let g := f.resLE (X ↘ Spec (.of R)).smoothLocus (U ↘ Spec (.of R)).smoothLocus hsm.ge
  have : IsOpenImmersion g := by
    dsimp only [g]
    delta Scheme.Hom.resLE
    infer_instance
  have : g.IsOver (Spec (.of R)) := ⟨by
    rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, f.resLE_comp_ι_assoc,
      HomIsOver.comp_over]⟩
  ext u
  simp only [Scheme.Hom.mem_preimage, SetLike.mem_coe, mem_smoothLocusOfDim_iff]
  have hrk (p : (U ↘ Spec (.of R)).smoothLocus.toScheme)
      (hp : f p.val ∈ (X ↘ Spec (.of R)).smoothLocus) :
      (FiniteLocallyFreeSheaf.relativeDifferentials R (U ↘ Spec (.of R)).smoothLocus).rank p =
        (FiniteLocallyFreeSheaf.relativeDifferentials R
          (X ↘ Spec (.of R)).smoothLocus).rank ⟨f p.val, hp⟩ := by
    rw [FiniteLocallyFreeSheaf.rank_relativeDifferentials_of_isOpenImmersion R g]
    exact congrArg _ (Subtype.ext (f.coe_resLE_apply hsm.ge p))
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, fun ⟨hu, h⟩ ↦ ?_⟩
  · have hu : u ∈ (U ↘ Spec (.of R)).smoothLocus := hsm ▸ hx
    exact ⟨hu, (hrk ⟨u, hu⟩ hx).trans h⟩
  · have hx : f u ∈ (X ↘ Spec (.of R)).smoothLocus := (hsm.symm ▸ hu :)
    exact ⟨hx, (hrk ⟨u, hu⟩ hx).symm.trans h⟩

variable {R X} in
/-- An open `U` of `X` is smooth of relative dimension `d` over `Spec R` exactly when it lies in the
smooth locus of dimension `d`. -/
theorem smoothOfRelativeDimension_iff_le_smoothLocusOfDim {d : ℕ} {U : X.Opens} :
    SmoothOfRelativeDimension d (U.toScheme ↘ Spec (.of R)) ↔ U ≤ smoothLocusOfDim R X d := by
  rw [← smoothLocusOfDim_eq_top_iff, ← preimage_smoothLocusOfDim_eq R X U.ι d, ← top_le_iff]
  exact ⟨fun h x hx ↦ h (Set.mem_univ (⟨x, hx⟩ : U)), fun h x _ ↦ h x.property⟩

variable {R X} in
/-- If a morphism `f : Y ⟶ X` over `Spec R` is an isomorphism over an open `V` contained in the
smooth locus of dimension `d` of `X`, then `f⁻¹(V)` is contained in the smooth locus of dimension
`d` of `Y`. -/
theorem preimage_le_smoothLocusOfDim {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (Y ↘ Spec (.of R))] (f : Y ⟶ X) [f.IsOver (Spec (.of R))] {d : ℕ}
    {V : X.Opens} [IsIso (f ∣_ V)] (hV : V ≤ smoothLocusOfDim R X d) :
    f ⁻¹ᵁ V ≤ smoothLocusOfDim R Y d := by
  have h : (f ∣_ V) ≫ (V.toScheme ↘ Spec (.of R)) = (f ⁻¹ᵁ V).toScheme ↘ Spec (.of R) := by
    rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, morphismRestrict_ι_assoc,
      HomIsOver.comp_over]
  rw [← smoothOfRelativeDimension_iff_le_smoothLocusOfDim, ← h,
    MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]
  exact smoothOfRelativeDimension_iff_le_smoothLocusOfDim.mpr hV

/-- In a smooth scheme, the smooth locus of dimension `d` is closed: its complement is the union of
the smooth loci of the other dimensions. -/
theorem isClosed_smoothLocusOfDim [Smooth (X ↘ Spec (.of R))] (d : ℕ) :
    IsClosed (smoothLocusOfDim R X d : Set X) := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_)
  have hx' : x ∈ ⨆ e, smoothLocusOfDim R X e := by
    rw [iSup_smoothLocusOfDim_eq_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial
  obtain ⟨e, he⟩ := Opens.mem_iSup.mp hx'
  have hne : e ≠ d := by rintro rfl; exact hx he
  exact Filter.mem_of_superset ((smoothLocusOfDim R X e).isOpen.mem_nhds he) fun z hze hzd ↦
    (disjoint_smoothLocusOfDim R X hne).le_bot ⟨hze, hzd⟩

variable {R X} in
/-- A smooth scheme whose smooth locus of dimension `d` is dense is smooth of relative
dimension `d`. -/
theorem smoothOfRelativeDimension_of_dense_smoothLocusOfDim [Smooth (X ↘ Spec (.of R))] {d : ℕ}
    (h : Dense (smoothLocusOfDim R X d : Set X)) :
    SmoothOfRelativeDimension d (X ↘ Spec (.of R)) :=
  smoothLocusOfDim_eq_top_iff.mp <| SetLike.coe_injective <|
    (isClosed_smoothLocusOfDim R X d).closure_eq.symm.trans h.closure_eq

variable {R X} in
/-- **Density of the smooth locus passes to open subschemes.** For an open immersion
`f : U ⟶ X` over `Spec R`, the smooth locus of dimension `d` of `U` is the preimage of that of
`X`, so it is dense in `U` when `X_sm^{(d)}` is dense in `X`. -/
theorem dense_smoothLocusOfDim_of_isOpenImmersion {d : ℕ} {U : Scheme.{u}}
    [U.Over (Spec (.of R))] [LocallyOfFinitePresentation (U ↘ Spec (.of R))] (f : U ⟶ X)
    [IsOpenImmersion f] [f.IsOver (Spec (.of R))]
    (hX : Dense (smoothLocusOfDim R X d : Set X)) :
    Dense (smoothLocusOfDim R U d : Set U) := by
  rw [← preimage_smoothLocusOfDim_eq R X f d]
  exact hX.preimage f.isOpenEmbedding.isOpenMap

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- Over a field `k`, the rank of `Ω_{X/k}` at a smooth point `x` is the local dimension
`dim_x X`. -/
theorem rank_relativeDifferentials_smoothLocus_eq_topologicalKrullDimAt
    (x : (X ↘ Spec (.of k)).smoothLocus.toScheme) :
    ((FiniteLocallyFreeSheaf.relativeDifferentials k
      (X ↘ Spec (.of k)).smoothLocus).rank x : WithBot ℕ∞) =
      topologicalKrullDimAt X ((X ↘ Spec (.of k)).smoothLocus.ι x) := by
  obtain ⟨n, hn⟩ : ∃ n,
      (FiniteLocallyFreeSheaf.relativeDifferentials k (X ↘ Spec (.of k)).smoothLocus).rank x = n :=
    ⟨_, rfl⟩
  set V := smoothLocusOfDim k X n
  have hx : x.val ∈ V := mem_smoothLocusOfDim_iff.mpr ⟨x.property, hn⟩
  -- `V` is smooth of relative dimension `n` over `k`, hence pure of dimension `n`.
  have hV := ((pureRelativeDimension_iff_of_field (d := n) (V.toScheme ↘ Spec (.of k))).mp
    inferInstance).2
  have : LocallyOfFiniteType (V.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X ↘ Spec (.of k)))
  rw [hn]
  exact (topologicalKrullDimAt_eq_of_isPureDimensional k hV ⟨_, hx⟩).symm.trans
    (V.ι.isOpenEmbedding.topologicalKrullDimAt_eq _)

/-- Over a field, for `X` pure of dimension `d`, the sheaf of differentials of the smooth locus
has rank `d` at every point. -/
theorem rank_relativeDifferentials_smoothLocus_of_isPureDimensional {d : ℕ}
    (h : IsPureDimensional d X) (x : (X ↘ Spec (.of k)).smoothLocus.toScheme) :
    (FiniteLocallyFreeSheaf.relativeDifferentials k (X ↘ Spec (.of k)).smoothLocus).rank x = d := by
  have := rank_relativeDifferentials_smoothLocus_eq_topologicalKrullDimAt x
  rw [topologicalKrullDimAt_eq_of_isPureDimensional k h] at this
  exact_mod_cast this

/-- Over a field, for `X` pure of dimension `d`, the smooth locus of dimension `d` is the whole
smooth locus. -/
theorem smoothLocusOfDim_eq_smoothLocus {d : ℕ} (h : IsPureDimensional d X) :
    smoothLocusOfDim k X d = (X ↘ Spec (.of k)).smoothLocus :=
  le_antisymm (smoothLocusOfDim_le_smoothLocus k X d) fun x hx ↦
    mem_smoothLocusOfDim_iff.mpr
      ⟨hx, rank_relativeDifferentials_smoothLocus_of_isPureDimensional h ⟨x, hx⟩⟩

variable (k) in
/-- For `X` pure of dimension `d` over a field and a reduced scheme `Z` over `X` in which the
inverse image of the smooth locus is dense, that of the smooth locus of dimension `d` is
scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_preimage_smoothLocusOfDim_ι {d : ℕ}
    (hd : IsPureDimensional d X) {Z : Scheme.{u}} [IsReduced Z] (h : Z ⟶ X)
    (hZ : Dense (h ⁻¹ᵁ (X ↘ Spec (.of k)).smoothLocus : Set Z)) :
    IsSchemeTheoreticallyDominant (h ⁻¹ᵁ smoothLocusOfDim k X d).ι := by
  rw [smoothLocusOfDim_eq_smoothLocus hd]
  have := Opens.isDominant_ι hZ
  exact .of_isDominant _

variable (k) in
/-- A smooth scheme over a field that is pure of dimension `d` is smooth of relative dimension
`d`. -/
theorem smoothOfRelativeDimension_of_isPureDimensional [Smooth (X ↘ Spec (.of k))] {d : ℕ}
    (h : IsPureDimensional d X) : SmoothOfRelativeDimension d (X ↘ Spec (.of k)) :=
  smoothLocusOfDim_eq_top_iff.mp <| by
    rw [smoothLocusOfDim_eq_smoothLocus h, Scheme.Hom.smoothLocus_eq_top]

/-- **Minimal primes of a stalk come from smooth generic points.** On a scheme pure of
dimension `d` over a field with dense smooth locus, each minimal prime of `𝒪_{X,x}` is the
prime lying under the maximal ideal at a generic point `η ⤳ x` in `X_sm^{(d)}`. -/
theorem exists_genericPoint_specializes_of_mem_minimalPrimes_stalk {d : ℕ}
    (h : IsPureDimensional d X)
    (hsm : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X)) {x : X}
    (P : Ideal (X.presheaf.stalk x)) [P.IsPrime]
    (hP : P ∈ minimalPrimes (X.presheaf.stalk x)) :
    ∃ η : X, η ∈ genericPoints X ∧ η ∈ smoothLocusOfDim k X d ∧ ∃ hηx : η ⤳ x,
      (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).comap
        (X.presheaf.stalkSpecializes hηx).hom = P := by
  obtain ⟨η, hcoh, hηx, hcomap⟩ :=
    Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq P
  have hmax : IsMax η := Order.coheight_eq_zero.mp (hcoh.trans (Ideal.height_eq_zero_iff.mpr hP))
  have hη : η ∈ genericPoints X :=
    TauCeti.mem_genericPoints_iff.mpr fun y (hy : y ⤳ η) ↦ (hy.antisymm (hmax hy)).eq
  refine ⟨η, hη, ?_, hηx, hcomap⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [smoothLocusOfDim_eq_smoothLocus h]
  exact _root_.AlgebraicGeometry.Scheme.Opens.genericPoints_subset_of_dense _ hsm hη

/-- Over a field, a scheme whose smooth locus of dimension `d` is dense is pure of
dimension `d`. -/
theorem isPureDimensional_of_dense_smoothLocusOfDim {d : ℕ}
    (h : Dense (smoothLocusOfDim k X d : Set X)) : IsPureDimensional d X :=
  (isPureDimensional_opens_iff_of_dense (X ↘ Spec (.of k)) _ h).mp
    ((pureRelativeDimension_iff_of_field
      ((smoothLocusOfDim k X d).toScheme ↘ Spec (.of k))).mp inferInstance).2

/-- Over a field, the smooth locus of dimension `d` is dense in `X` exactly when `X` is pure of
dimension `d` with dense smooth locus. -/
theorem dense_smoothLocusOfDim_iff {d : ℕ} :
    Dense (smoothLocusOfDim k X d : Set X) ↔
      IsPureDimensional d X ∧ Dense ((X ↘ Spec (.of k)).smoothLocus : Set X) :=
  ⟨fun h ↦ ⟨isPureDimensional_of_dense_smoothLocusOfDim h,
    h.mono (smoothLocusOfDim_le_smoothLocus k X d)⟩,
    fun ⟨hd, hX⟩ ↦ by rwa [smoothLocusOfDim_eq_smoothLocus hd]⟩

end Field

/-! ### Smooth loci of reduced point closures

This dimension calculation adapts HodgeConjecture,
Lemmas/AlgebraicGeometry/Cycle/Component/SmoothClosedLift.lean, by the Formal Conjectures authors.
-/

open Scheme.IdealSheafData in
/-- The reduced closure of a codimension-`p` point is pure of dimension `d - p` in an
irreducible scheme of dimension `d` locally of finite type over a field. -/
theorem isPureDimensional_vanishingIdeal_closure_singleton
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IrreducibleSpace X] {d p : ℕ}
    (hd : topologicalKrullDim X = d) (ξ : X) (hp : Order.coheight ξ = p) :
    p ≤ d ∧ IsPureDimensional (d - p)
      (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme := by
  obtain ⟨c, n, hc, hn, hcn⟩ := exists_coheight_height k hd ξ
  rw [hp] at hc
  have hcp : c = p := by exact_mod_cast hc.symm
  subst c
  have hnd : n = d - p := by omega
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩
  refine ⟨by omega, ?_⟩
  rw [isPureDimensional_iff_topologicalKrullDim_eq,
    ← topologicalKrullDim_range_of_isPreimmersion I.subschemeι, range_subschemeι,
    coe_support_vanishingIdeal]
  change topologicalKrullDim (closure ({ξ} : Set X)) = _
  rw [← height_eq_topologicalKrullDim_closure_singleton, hn, hnd]
  norm_cast

/-- For a point of codimension `p` in an irreducible scheme of dimension `d` locally of
finite type over a field, the smooth locus of its reduced closure has relative dimension
`d - p`. In particular `p ≤ d`. -/
theorem smoothOfRelativeDimension_smoothLocus_vanishingIdeal_closure_singleton
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IrreducibleSpace X] {d p : ℕ}
    (hd : topologicalKrullDim X = d) (ξ : X) (hp : Order.coheight ξ = p) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩
    let f := I.subschemeι ≫ (X ↘ Spec (.of k))
    p ≤ d ∧ SmoothOfRelativeDimension (d - p) (f.smoothLocus.ι ≫ f) := by
  obtain ⟨hpd, hI⟩ := isPureDimensional_vanishingIdeal_closure_singleton k X hd ξ hp
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩
  let f := I.subschemeι ≫ (X ↘ Spec (.of k))
  let : I.subscheme.Over (Spec (.of k)) := ⟨f⟩
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType f)
  refine ⟨hpd, ?_⟩
  have hle : (I.subscheme ↘ Spec (.of k)).smoothLocus ≤ smoothLocusOfDim k I.subscheme (d - p) :=
    le_of_eq (smoothLocusOfDim_eq_smoothLocus (k := k) hI).symm
  exact smoothOfRelativeDimension_iff_le_smoothLocusOfDim.mpr hle

/-- On the smooth locus of the reduced closure, the rank of the relative differentials
falls by exactly the codimension of the point. -/
theorem rank_relativeDifferentials_smoothLocus_vanishingIdeal_closure_singleton
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IrreducibleSpace X] {d p : ℕ}
    (hd : topologicalKrullDim X = d) (ξ : X) (hp : Order.coheight ξ = p) :
    let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩
    let f := I.subschemeι ≫ (X ↘ Spec (.of k))
    let _ : I.subscheme.Over (Spec (.of k)) := ⟨f⟩
    let _ : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType f)
    ∀ x : (I.subscheme ↘ Spec (.of k)).smoothLocus.toScheme,
      (FiniteLocallyFreeSheaf.relativeDifferentials k
        (I.subscheme ↘ Spec (.of k)).smoothLocus).rank x + p = d := by
  obtain ⟨hpd, hI⟩ := isPureDimensional_vanishingIdeal_closure_singleton k X hd ξ hp
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩
  let f := I.subschemeι ≫ (X ↘ Spec (.of k))
  let : I.subscheme.Over (Spec (.of k)) := ⟨f⟩
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType f)
  dsimp only
  intro x
  exact (congrArg (· + p) (rank_relativeDifferentials_smoothLocus_of_isPureDimensional
    (k := k) hI x)).trans (Nat.sub_add_cancel hpd)

end

end TauCeti.AlgebraicGeometry

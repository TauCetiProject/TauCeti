/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.ResidueDegree
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.Flat.Rank.Basic
public import TauCeti.RingTheory.RingHom.FiniteLocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.RingTheory.Spectrum.Prime.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteScheme

/-!
# The rank of finite flat morphisms

The rank `Scheme.Hom.finrank` of a finite flat morphism is invariant under isomorphisms over its
base. This packages Mathlib's `Scheme.Hom.finrank_comp_left_of_isIso` for objects of `Over S`.
`TauCeti.finrank_eq_of_nonempty_iso_over` requires only the existence of an isomorphism over the
base, incorporating its commuting triangle. It compares an affine group scheme with the Hopf
spectrum of its coordinate algebra, and also transports rank through isomorphisms with Cartier
duals. Composing with an isomorphism of targets instead moves the point at which the rank is
evaluated (`AlgebraicGeometry.Scheme.Hom.finrank_comp_right_of_isIso`). Over an affine open `U` of
the target, the rank is that of the spectrum of the map of coordinate rings `Γ(Y, U) ⟶ Γ(X, f⁻¹ U)`
(`AlgebraicGeometry.Scheme.Hom.finrank_fromSpec_eq_finrank_SpecMap_appLE`).

For finite flat morphisms `f : X ⟶ Y` and `g : Y ⟶ S`, if `f` has constant rank `n`, then
`(f ≫ g).finrank s = n * g.finrank s` (`AlgebraicGeometry.Scheme.Hom.finrank_comp`): degrees of
finite locally free morphisms multiply in towers. The constancy hypothesis cannot be dropped,
since the points of `Y` over a given point of `S` can carry different ranks of `f`. Over an
affine base this is `TauCeti.Module.rankAtStalk_eq_mul_of_rankAtStalk_eq`, and the general case
reduces to it because the rank is computed after base change to affine opens of `S`. More
generally, it suffices that `f` have rank `n` on the fibre of `g` over `s`
(`AlgebraicGeometry.Scheme.Hom.finrank_comp_of_fiber`): after base change to the residue field
of `s`, the rank of `f` is constant.

The rank is at least `1` at the points of the image (Mathlib's `Scheme.Hom.one_le_finrank_map`)
and is `0` at every other point (`AlgebraicGeometry.Scheme.Hom.finrank_eq_zero_iff_notMem_range`).

Over the spectrum of a field `K`, a finite morphism `f : X ⟶ Spec K` has affine source, and its
rank is the `K`-dimension of `Γ(X, ⊤)` (`AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_of_field`).
This dimension is computed point by point: `X` has finitely many points, each local ring `𝒪_{X,x}`
is Artinian, and the rank is the sum over the points `x` of the length of `𝒪_{X,x}` weighted by the
residue degree `[κ(x) : K]`
(`AlgebraicGeometry.Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length`). For the intersection
`D ∩ C` of two curves meeting properly on a regular surface over `K`, this writes the degree
over `K` of the intersection as the sum of the local intersection multiplicities weighted by
`[κ(x) : K]`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finrank_fiberToSpecResidueField`: for a finite flat morphism,
  the rank of a fibre equals the rank at the base point.
* `AlgebraicGeometry.Scheme.Hom.finrank_eq_of_specializes`: the rank of a finite flat morphism
  is constant along specializations on any base.
* `AlgebraicGeometry.Scheme.Hom.finrank_eq_of_apply_eq`: the rank of a finite locally free
  morphism to `Y` is constant along the connected fibres of a morphism `Y ⟶ S`.
* `AlgebraicGeometry.Scheme.Hom.bijective_of_finrank_le_natCard`: over a bijectively
  labelled base, distinct labelled points in each fibre of a finite flat morphism
  enumerate the source when their number bounds the local rank from above.
* `TauCeti.finrank_eq_of_nonempty_iso_over`: isomorphic schemes over `S` have the same rank.
* `TauCeti.finiteLocallyFree_iff_of_iso`: being finite locally free of constant rank `k` over `S`
  is invariant under isomorphism over `S`.
* `AlgebraicGeometry.Scheme.Hom.finrank_comp_right_of_isIso`: the rank of `f ≫ e` at `e y` is the
  rank of `f` at `y`, for an isomorphism `e`.
* `AlgebraicGeometry.Scheme.Hom.finrank_fromSpec_eq_finrank_SpecMap_appLE`: over an affine open
  `U` of the target, the rank of a finite flat morphism is that of the spectrum of its map of
  coordinate rings over `U`.
* `AlgebraicGeometry.Scheme.Hom.finrank_le_of_isSchemeTheoreticallyDominant`: precomposing
  with a scheme-theoretically dominant map can only increase the rank of a finite flat map
  when the composite is finite flat.
* `AlgebraicGeometry.Scheme.Hom.finrank_comp`: the rank of a composite whose first factor has
  constant rank.
* `AlgebraicGeometry.Scheme.Hom.finrank_comp_of_fiber`: the rank of a composite whose first factor
  has constant rank on a fibre of the second.
* `AlgebraicGeometry.Scheme.Hom.finrank_eq_zero_iff_notMem_range`: the rank vanishes exactly at
  the points outside the image.
* `AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_of_free`: over an affine base, free global
  sections compute the rank at every point.
* `AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_of_field`: over a field, the rank is the
  dimension of the global sections.
* `AlgebraicGeometry.Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length`: over a field, the rank
  is the sum over the points of the lengths of the local rings times the residue degrees.
* `AlgebraicGeometry.Scheme.Hom.ncard_preimage_singleton_le_finrank`: the number of points in
  a fibre is bounded by the rank.

## Usage

For `e : X ≅ Y` in `Over S`, use `TauCeti.finrank_eq_of_nonempty_iso_over ⟨e⟩` to obtain
`X.hom.finrank = Y.hom.finrank` when `Y.hom` is finite and flat.

## References

* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA): the degree of a finite
  locally free morphism.
* [Stacks Project, Tag 00JA](https://stacks.math.columbia.edu/tag/00JA): an Artinian ring is the
  product of its localizations at its maximal ideals.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace TauCeti

universe u

/-- Isomorphic schemes over a fixed base have the same rank function when the target
structural morphism is finite and flat. -/
theorem finrank_eq_of_nonempty_iso_over {S : Scheme.{u}} {X Y : Over S}
    (h : Nonempty (X ≅ Y))
    [Flat Y.hom] [IsFinite Y.hom] : X.hom.finrank = Y.hom.finrank := by
  obtain ⟨e⟩ := h
  rw [← e.hom.w, Scheme.Hom.finrank_comp_left_of_isIso]

/-- Being finite locally free of constant rank `k` is invariant under isomorphism over the
base. -/
theorem finiteLocallyFree_iff_of_iso {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) {k : ℕ} :
    (IsFinite X.hom ∧ Flat X.hom ∧ LocallyOfFinitePresentation X.hom ∧
        ∀ s, X.hom.finrank s = k) ↔
      (IsFinite Y.hom ∧ Flat Y.hom ∧ LocallyOfFinitePresentation Y.hom ∧
        ∀ s, Y.hom.finrank s = k) := by
  rw [MorphismProperty.over_iso_iff @IsFinite e, MorphismProperty.over_iso_iff @Flat e,
    MorphismProperty.over_iso_iff @LocallyOfFinitePresentation e]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [finrank_eq_of_nonempty_iso_over ⟨e⟩]

end TauCeti

namespace AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- The rank of a finite flat morphism on a fibre equals its rank at the base point. -/
@[simp]
theorem Scheme.Hom.finrank_fiberToSpecResidueField (g : X ⟶ S) [IsFinite g] [Flat g]
    (y : S) (z : Spec (S.residueField y)) :
    (g.fiberToSpecResidueField y).finrank z = g.finrank y :=
  (g.finrank_pullback_snd (S.fromSpecResidueField y) z).trans
    (congrArg g.finrank (S.fromSpecResidueField_apply y z))

/-- Over a connected base, a finite flat locally finitely presented morphism is an isomorphism
exactly when its rank is one at a chosen point. -/
theorem Scheme.Hom.isIso_iff_finrank_eq_one (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [PreconnectedSpace Y] (y : Y) :
    IsIso f ↔ f.finrank y = 1 := by
  rw [f.isIso_iff_finrank_eq]
  exact ⟨fun h ↦ congrFun h y, fun h ↦ funext fun z ↦
    (f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z y).trans h⟩

/-- Finiteness, flatness and constant rank are invariant under precomposition with an
isomorphism of sources. -/
theorem Scheme.Hom.isFinite_flat_finrank_comp_left_iff_of_isIso
    {A B C : Scheme.{u}} (e : A ⟶ B) [IsIso e]
    (p : B ⟶ C) (d : ℕ) :
    (IsFinite (e ≫ p) ∧ Flat (e ≫ p) ∧ (e ≫ p).finrank = fun _ ↦ d) ↔
      IsFinite p ∧ Flat p ∧ p.finrank = fun _ ↦ d := by
  rw [MorphismProperty.cancel_left_of_respectsIso @IsFinite,
    MorphismProperty.cancel_left_of_respectsIso @Flat]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [Scheme.Hom.finrank_comp_left_of_isIso]

/-- Composing a finite flat morphism with an isomorphism of targets transports its rank: the
rank of `f ≫ e` at `e y` is the rank of `f` at `y`. -/
@[simp]
theorem Scheme.Hom.finrank_comp_right_of_isIso (f : X ⟶ Y) (e : Y ⟶ S) [IsIso e] [Flat f]
    [IsFinite f] (y : Y) : (f ≫ e).finrank (e y) = f.finrank y :=
  (finrank_of_isPullback (𝟙 X) f (f ≫ e) e (.of_horiz_isIso ⟨by simp⟩) y).symm

/-- The rank of a finite flat morphism of affine schemes `f : X ⟶ Y` at `y` is the rank of the
ring map `Γ(Y) ⟶ Γ(X)` at the prime corresponding to `y`. -/
lemma Scheme.Hom.finrank_eq_finrank_appTop {Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) [Flat f] [IsFinite f] (y : Y) :
    f.finrank y = f.appTop.hom.finrank (Y.isoSpec.hom y) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have : Flat (Spec.map f.appTop) := Flat.SpecMap_iff.mpr f.flat_appTop
  have : IsFinite (Spec.map f.appTop) := (IsFinite.SpecMap_iff _).mpr f.finite_appTop
  rw [← finrank_comp_right_of_isIso f Y.isoSpec.hom, ← Scheme.isoSpec_hom_naturality,
    finrank_comp_left_of_isIso, finrank_SpecMap_eq_finrank f.finite_appTop f.flat_appTop]

/-- The rank of a finite flat morphism is constant along specializations,
even without finite presentation. -/
theorem Scheme.Hom.finrank_eq_of_specializes (f : X ⟶ Y) [Flat f] [IsFinite f]
    {y s : Y} (h : y ⤳ s) : f.finrank y = f.finrank s := by
  wlog hY : IsAffine Y generalizing X Y
  · obtain ⟨R, i, _, s, rfl⟩ := Scheme.exists_Spec_apply_eq (X := Y) s
    obtain ⟨y, rfl⟩ : y ∈ Set.range i := h.mem_open i.isOpenEmbedding.isOpen_range ⟨s, rfl⟩
    rw [← f.finrank_pullback_snd i y, ← f.finrank_pullback_snd i s]
    refine this (pullback.snd f i) ?_ inferInstance
    exact i.isOpenEmbedding.isInducing.specializes_iff.mp h
  have : IsAffine X := isAffine_of_isAffineHom f
  let := f.appTop.hom.toAlgebra
  have : Module.Finite Γ(Y, ⊤) Γ(X, ⊤) := RingHom.finite_algebraMap.mp f.finite_appTop
  have : Module.Flat Γ(Y, ⊤) Γ(X, ⊤) := RingHom.flat_algebraMap_iff.mp f.flat_appTop
  rw [f.finrank_eq_finrank_appTop, f.finrank_eq_finrank_appTop,
    ← RingHom.algebraMap_toAlgebra f.appTop.hom, RingHom.finrank_algebraMap]
  exact Module.rankAtStalk_eq_of_le_of_finite_of_flat _
    ((PrimeSpectrum.le_iff_specializes _ _).mpr (h.map Y.isoSpec.hom.continuous))

/-- **The rank is constant along connected fibres.** Let `f : X ⟶ Y` be finite, flat and locally of
finite presentation, and let `p : Y ⟶ S` be any morphism. If two points of `Y` lie in the same fibre
of `p`, and this fibre is connected, then `f` has the same rank at both. -/
theorem Scheme.Hom.finrank_eq_of_apply_eq (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] (p : Y ⟶ S) {y y' : Y} [PreconnectedSpace (p.fiber (p y))]
    (h : p y' = p y) : f.finrank y' = f.finrank y := by
  have hs : _root_.IsPreconnected (p ⁻¹' {p y}) :=
    p.range_fiberι (p y) ▸ isPreconnected_range (p.fiberι (p y)).continuous
  exact f.isLocallyConstant_finrank.apply_eq_of_isPreconnected hs h rfl

/-- Over an affine base, if the global sections of the source of a finite morphism
are free over those of the base, their rank is the rank of the morphism at every point. -/
theorem Scheme.Hom.finrank_eq_finrank_of_free [IsAffine Y] (f : X ⟶ Y) [IsFinite f]
    [hf : letI := f.appTop.hom.toAlgebra; Module.Free Γ(Y, ⊤) Γ(X, ⊤)] (y : Y) :
    letI := f.appTop.hom.toAlgebra
    f.finrank y = Module.finrank Γ(Y, ⊤) Γ(X, ⊤) := by
  let := f.appTop.hom.toAlgebra
  have : IsAffine X := isAffine_of_isAffineHom f
  have : Flat f := HasRingHomProperty.iff_of_isAffine.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat Γ(Y, ⊤) Γ(X, ⊤)))
  rw [f.finrank_eq_finrank_appTop, ← RingHom.algebraMap_toAlgebra f.appTop.hom,
    RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  -- The rank of a free module is the constant function with value its `finrank`.
  rfl

/-- A finite flat morphism whose rank is locally constant is locally of finite presentation. -/
theorem Scheme.Hom.locallyOfFinitePresentation_of_isLocallyConstant_finrank (f : X ⟶ Y)
    [IsFinite f] [Flat f] (hrank : IsLocallyConstant f.finrank) :
    LocallyOfFinitePresentation f := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FinitePresentation)
  let V (y : Y) : Y.Opens := ⟨{z | f.finrank z = f.finrank y}, hrank.isOpen_fiber _⟩
  choose U hU hmem hle using fun y : Y ↦
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens
      (show y ∈ V y from rfl)
  have hcover : ⨆ y, U y = ⊤ := by
    apply top_le_iff.mp
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hmem y⟩
  let 𝒰 := Y.openCoverOfIsOpenCover U (.mk hcover)
  refine IsZariskiLocalAtTarget.of_openCover (P := @LocallyOfFinitePresentation.{u})
    𝒰 fun i ↦ ?_
  let g := 𝒰.pullbackHom f i
  have : IsAffine (𝒰.X i) := hU i
  have : IsFinite g := inferInstanceAs (IsFinite (Limits.pullback.snd f (𝒰.f i)))
  have : Flat g := inferInstanceAs (Flat (Limits.pullback.snd f (𝒰.f i)))
  have : IsAffine ((𝒰.pullback₁ f).X i) := isAffine_of_isAffineHom g
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation.{u})]
  apply RingHom.IsFiniteLocallyFreeOfRank.finitePresentation (d := f.finrank i)
  apply RingHom.isFiniteLocallyFreeOfRank_iff.mpr
  refine ⟨g.finite_appTop, g.flat_appTop, fun p ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (Scheme.homeoOfIso (𝒰.X i).isoSpec).surjective p
  simpa only [Scheme.homeoOfIso_apply] using
    (g.finrank_eq_finrank_appTop y).symm.trans
      ((Scheme.Hom.finrank_pullback_snd f (𝒰.f i) y).trans (hle i y.property))

/-- A finite flat morphism of constant rank is locally of finite presentation. -/
theorem Scheme.Hom.locallyOfFinitePresentation_of_finrank_eq (f : X ⟶ Y)
    [IsFinite f] [Flat f] {d : ℕ} (hrank : ∀ y, f.finrank y = d) :
    LocallyOfFinitePresentation f := by
  apply f.locallyOfFinitePresentation_of_isLocallyConstant_finrank
  rw [show f.finrank = fun _ ↦ d from funext hrank]
  exact IsLocallyConstant.const d

/-- Over an affine open `U` of `Y`, a finite flat morphism `f : X ⟶ Y` is the spectrum of the map
of coordinate rings `Γ(Y, U) ⟶ Γ(X, f⁻¹ U)`, so the rank of `f` at the point of `U` given by a
prime `p` of `Γ(Y, U)` is the rank of that spectrum at `p`. -/
theorem Scheme.Hom.finrank_fromSpec_eq_finrank_SpecMap_appLE (f : X ⟶ Y) [IsFinite f] [Flat f]
    {U : Y.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(Y, U)) :
    f.finrank (hU.fromSpec p) = (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)).finrank p := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have H : IsPullback (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) hV.fromSpec hU.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])
  exact (finrank_of_isPullback _ _ _ _ H.flip p).symm

/-- **The rank vanishes exactly off the image.** A finite flat morphism `f : X ⟶ Y` has rank `0`
at `y` if and only if `y` is not in the image of `f`. -/
theorem Scheme.Hom.finrank_eq_zero_iff_notMem_range (f : X ⟶ Y) [Flat f] [IsFinite f] (y : Y) :
    f.finrank y = 0 ↔ y ∉ Set.range f := by
  refine ⟨fun h ⟨x, hx⟩ ↦ by simpa [hx, h] using f.one_le_finrank_map x, fun hy ↦ ?_⟩
  -- Reduce to an affine target, then to an affine source, as for `one_le_finrank_map`.
  wlog hY : ∃ R, Y = Spec R generalizing X Y
  · obtain ⟨R, g, _, z, rfl⟩ := Y.exists_Spec_apply_eq y
    rw [← finrank_pullback_snd]
    refine this _ z (fun ⟨w, hw⟩ ↦ hy ⟨pullback.fst f g w, ?_⟩) ⟨R, rfl⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hw]
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ A, X = Spec A generalizing X with H
  · have : IsAffine X := isAffine_of_isAffineHom f
    rw [← finrank_comp_left_of_isIso X.isoSpec.inv]
    exact H _ (fun ⟨x, hx⟩ ↦ hy ⟨X.isoSpec.inv x, hx⟩) ⟨_, rfl⟩
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  simp only [IsFinite.SpecMap_iff, Flat.SpecMap_iff] at *
  rw [finrank_SpecMap_eq_finrank ‹_› ‹_›]
  algebraize [φ.hom]
  rw [← RingHom.algebraMap_toAlgebra φ.hom, RingHom.finrank_algebraMap, ← Nat.le_zero, ← not_lt]
  exact fun h ↦ hy ((PrimeSpectrum.rankAtStalk_pos_iff_mem_range_comap _).mp h)

/-- Precomposing a finite flat morphism with a scheme-theoretically dominant morphism
can only increase its rank, provided the composite is also finite flat. -/
theorem Scheme.Hom.finrank_le_of_isSchemeTheoreticallyDominant
    (π : X ⟶ Y) (f : Y ⟶ S) [IsSchemeTheoreticallyDominant π]
    [IsFinite f] [Flat f] [IsFinite (π ≫ f)] [Flat (π ≫ f)] (s : S) :
    f.finrank s ≤ (π ≫ f).finrank s := by
  obtain ⟨U, hU, hs, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  have h {V : Scheme.{u}} (g : V ⟶ S) [IsFinite g] [Flat g]
      (p : PrimeSpectrum Γ(S, U)) : g.finrank (hU.fromSpec p) = (g.app U).hom.finrank p := by
    refine (g.finrank_fromSpec_eq_finrank_SpecMap_appLE hU p).trans ?_
    rw [← g.app_eq_appLE]
    have hf := g.flat_appLE hU (hU.preimage g) le_rfl
    rw [← g.app_eq_appLE] at hf
    exact congrFun (Scheme.Hom.finrank_SpecMap_eq_finrank (g.finite_app U hU) hf) p
  have : QuasiCompact π := QuasiCompact.of_comp π f
  obtain ⟨p, rfl⟩ : s ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have : p.asIdeal.IsPrime := p.isPrime
  -- The two algebra structures are given by pullback along f and along π ≫ f.
  let a := (f.app U).hom
  let b := (π.app (f ⁻¹ᵁ U)).hom
  let := a.toAlgebra
  let := (b.comp a).toAlgebra
  have : Module.Finite Γ(S, U) Γ(X, π ⁻¹ᵁ (f ⁻¹ᵁ U)) := (π ≫ f).finite_app U hU
  let i : Γ(Y, f ⁻¹ᵁ U) →ₐ[Γ(S, U)] Γ(X, π ⁻¹ᵁ (f ⁻¹ᵁ U)) :=
    { b with commutes' := fun _ ↦ rfl }
  have hi := LocalizedModule.map_injective p.asIdeal.primeCompl i.toLinearMap (π.app_injective _)
  calc
    _ = a.finrank p := h f p
    _ ≤ (b.comp a).finrank p := by
      rw [← RingHom.algebraMap_toAlgebra (b.comp a), ← RingHom.algebraMap_toAlgebra a,
        RingHom.finrank_algebraMap, RingHom.finrank_algebraMap]
      exact LinearMap.finrank_le_finrank_of_injective hi
    _ = ((π ≫ f).app U).hom.finrank p := by
      rw [Scheme.Hom.comp_app]
      exact congrFun (congrArg RingHom.finrank (CommRingCat.hom_comp (f.app U) (π.app _)).symm) p
    _ = _ := (h (π ≫ f) p).symm

/-- **The rank is multiplicative in towers.** If `f : X ⟶ Y` and `g : Y ⟶ S` are finite and flat
and `f` has constant rank `n`, then the rank of `f ≫ g` is `n` times the rank of `g`. -/
theorem Scheme.Hom.finrank_comp (f : X ⟶ Y) (g : Y ⟶ S) [Flat f] [IsFinite f] [Flat g]
    [IsFinite g] {n : ℕ} (hf : ∀ y, f.finrank y = n) (s : S) :
    (f ≫ g).finrank s = n * g.finrank s := by
  -- Reduce to an affine base: base change along an affine open `Spec R ⟶ S` preserves the ranks
  -- of `g` and of `f ≫ g`, and the base change of `f` still has constant rank `n`.
  wlog hS : ∃ R, S = Spec R generalizing X Y S
  · obtain ⟨R, i, _, s, rfl⟩ := S.exists_Spec_apply_eq s
    rw [← finrank_pullback_snd, ← finrank_pullback_snd,
      ← finrank_comp_left_of_isIso (pullbackRightPullbackFstIso g i f).hom,
      pullbackRightPullbackFstIso_hom_snd]
    refine this _ _ (fun y ↦ ?_) s ⟨R, rfl⟩
    rw [finrank_pullback_snd, hf]
  obtain ⟨R, rfl⟩ := hS
  -- Over an affine base, `Y` and `X` are affine, so both may be replaced by spectra.
  wlog hY : ∃ A, Y = Spec A generalizing X Y with H
  · have : IsAffine Y := isAffine_of_isAffineHom g
    have := H (f ≫ Y.isoSpec.hom) (fun y ↦ ?_) (Y.isoSpec.inv ≫ g) ⟨_, rfl⟩
    · simpa using this
    · obtain ⟨y, rfl⟩ := Y.isoSpec.hom.surjective y
      rw [finrank_comp_right_of_isIso, hf]
  obtain ⟨A, rfl⟩ := hY
  wlog hX : ∃ B, X = Spec B generalizing X with H
  · have : IsAffine X := isAffine_of_isAffineHom f
    have := H (X.isoSpec.inv ≫ f) (fun y ↦ by rw [finrank_comp_left_of_isIso, hf]) ⟨_, rfl⟩
    rwa [Category.assoc, finrank_comp_left_of_isIso] at this
  obtain ⟨B, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  simp only [IsFinite.SpecMap_iff, Flat.SpecMap_iff] at *
  -- For spectra, the ranks are the ranks at stalks of the corresponding algebras.
  have hfin : (ψ ≫ φ).hom.Finite := ‹φ.hom.Finite›.comp ‹ψ.hom.Finite›
  have hflat : (ψ ≫ φ).hom.Flat := ‹ψ.hom.Flat›.comp ‹φ.hom.Flat›
  rw [← Spec.map_comp, finrank_SpecMap_eq_finrank hfin hflat, finrank_SpecMap_eq_finrank ‹_› ‹_›]
  let := ψ.hom.toAlgebra
  let := φ.hom.toAlgebra
  let := (ψ ≫ φ).hom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have : Module.Finite R A := ‹ψ.hom.Finite›
  have : Module.Flat R A := ‹ψ.hom.Flat›
  have : Module.Finite A B := ‹φ.hom.Finite›
  have : Module.Flat A B := ‹φ.hom.Flat›
  rw [← RingHom.algebraMap_toAlgebra ψ.hom, ← RingHom.algebraMap_toAlgebra (ψ ≫ φ).hom,
    RingHom.finrank_algebraMap, RingHom.finrank_algebraMap]
  refine TauCeti.Module.rankAtStalk_eq_mul_of_rankAtStalk_eq (A := A) (fun q ↦ ?_) s
  have := hf q
  rwa [finrank_SpecMap_eq_finrank ‹φ.hom.Finite› ‹φ.hom.Flat›,
    ← RingHom.algebraMap_toAlgebra φ.hom, RingHom.finrank_algebraMap] at this

/-- **The rank is multiplicative in towers, fibrewise.** If `f : X ⟶ Y` and `g : Y ⟶ S` are finite
and flat and `f` has rank `n` at every point of the fibre of `g` over `s`, then the rank of
`f ≫ g` at `s` is `n` times the rank of `g` at `s`. -/
theorem Scheme.Hom.finrank_comp_of_fiber (f : X ⟶ Y) (g : Y ⟶ S) [Flat f] [IsFinite f] [Flat g]
    [IsFinite g] {n : ℕ} {s : S} (hf : ∀ y, g y = s → f.finrank y = n) :
    (f ≫ g).finrank s = n * g.finrank s := by
  -- Over the residue field of `s`, the base change of `f` has constant rank `n`.
  let t := S.fromSpecResidueField s
  obtain ⟨a⟩ : Nonempty (Spec (.of (S.residueField s))) := inferInstance
  rw [← S.fromSpecResidueField_apply s a, ← finrank_pullback_snd, ← finrank_pullback_snd,
    ← finrank_comp_left_of_isIso (pullbackRightPullbackFstIso g t f).hom,
    pullbackRightPullbackFstIso_hom_snd]
  refine finrank_comp _ _ (fun y ↦ ?_) a
  rw [finrank_pullback_snd]
  refine hf _ ?_
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  simp only [t, S.fromSpecResidueField_apply]

/-- **Over a field, the rank is the dimension of the global sections.** The rank of a finite
morphism `f : X ⟶ Spec K` is the `K`-dimension of `Γ(X, ⊤)`, for the `K`-algebra structure given
by the map of global sections. -/
theorem Scheme.Hom.finrank_eq_finrank_of_field {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] [Algebra K Γ(X, ⊤)]
    (hf : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom)
    (s : Spec (.of K)) : f.finrank s = Module.finrank K Γ(X, ⊤) := by
  let e := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  let := (e.toMulEquiv.isField (Field.toIsField K)).toField
  let := f.appTop.hom.toAlgebra
  exact (f.finrank_eq_finrank_of_free s).trans (Algebra.finrank_eq_of_equiv_equiv e (.refl _)
    (RingHom.ext <| by simp [hf, e, Iso.commRingCatIsoToRingEquiv, RingHom.algebraMap_toAlgebra]))

/-- **Over a field, the rank is a sum of local lengths.** Let `f : X ⟶ Spec K` be finite.
Then the rank of `f` is the sum over the finitely many points `x` of `X` of the length
of the Artinian local ring `𝒪_{X,x}` times the residue degree `[κ(x) : K]`. -/
theorem Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsFinite f] (s : Spec (.of K)) :
    f.finrank s = ∑ᶠ x : X,
      f.residueDegree x * (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat := by
  -- With this `Over` instance, the structure morphism `X ↘ Spec K` is definitionally `f`.
  let : X.Over (Spec (.of K)) := ⟨f⟩
  have : IsFinite (X ↘ Spec (.of K)) := ‹IsFinite f›
  let : Algebra K Γ(X, ⊤) := ((X.baseRingToStructurePresheaf K).app (.op ⊤)).hom.toAlgebra
  have hf : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := by
    rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
      CommRingCat.hom_ofHom]
    exact RingHom.ext fun c ↦ Scheme.Modules.baseRingToGlobalSections_apply K X c
  let G := Scheme.Modules.unit X
  have : G.IsFinitePresentation := (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_unit
  let e : Γ(G, ⊤) ≃ₗ[K] Γ(X, ⊤) := Scheme.Modules.structureSheafSectionsBaseLinearEquiv K X
  rw [f.finrank_eq_finrank_of_field hf s, ← e.finrank_eq,
    Scheme.Modules.finrank_globalSections_eq_finsum_of_isFinite K G]
  refine finsum_congr fun x ↦ ?_
  let ε : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] G.presheaf.stalk x :=
    Scheme.Modules.unitStalkLinearEquiv x
  rw [← ε.length_eq]
  rfl

/-- A finite scheme over a field has at most as many points as its rank. -/
lemma Scheme.Hom.natCard_le_finrank_of_field {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] (s : Spec (.of K)) :
    Nat.card X ≤ f.finrank s := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  have : Module.Finite K Γ(X, ⊤) := f.moduleFinite_appTop rfl
  rw [Nat.card_congr (Scheme.homeoOfIso X.isoSpec).toEquiv, f.finrank_eq_finrank_of_field rfl s]
  exact PrimeSpectrum.natCard_le_finrank K Γ(X, ⊤)

/-- A fibre of a finite flat morphism has at most as many points as its rank at the base point. -/
theorem Scheme.Hom.ncard_preimage_singleton_le_finrank {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] (y : Y) : (f ⁻¹' {y}).ncard ≤ f.finrank y := by
  let s := IsLocalRing.closedPoint (Y.residueField y)
  have hBound : Nat.card (f.fiber y) ≤ (f.fiberToSpecResidueField y).finrank s := by
    let : IsFinite (f.fiberToSpecResidueField y) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite.{u})
        (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) ‹IsFinite f›
    exact Scheme.Hom.natCard_le_finrank_of_field (K := Y.residueField y)
      (f.fiberToSpecResidueField y) s
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (f.fiberHomeo y).toEquiv]
  calc
    Nat.card (f.fiber y) ≤ (f.fiberToSpecResidueField y).finrank s := hBound
    _ = f.finrank y := f.finrank_fiberToSpecResidueField y s

/-- If points over each labelled base point are distinct and their number
bounds the local rank from above, they enumerate the whole source. -/
theorem Scheme.Hom.bijective_of_finrank_le_natCard {ι κ : Type*}
    {X Y : Scheme.{u}} (p : X ⟶ Y)
    [IsFinite p] [Flat p] (s : ι → Y) (hs : Function.Bijective s)
    (b : ι × κ → X) (hb : ∀ i, p (b i) = s i.1)
    (hd : ∀ i, Function.Injective fun k ↦ b (i, k))
    (hr : ∀ i, p.finrank (s i) ≤ Nat.card κ) : Function.Bijective b := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ he
    have hij : i = j := hs.1 ((hb _).symm.trans ((congrArg p he).trans (hb _)))
    subst j
    rw [hd i he]
  · intro x
    obtain ⟨i, hi⟩ := hs.2 (p x)
    have h : Set.range (fun k ↦ b (i, k)) ⊆ p ⁻¹' {s i} := by
      rintro _ ⟨k, rfl⟩
      exact hb (i, k)
    have he := Set.eq_of_subset_of_ncard_le h (by
      rw [Set.ncard_range_of_injective (hd i)]
      exact (p.ncard_preimage_singleton_le_finrank _).trans (hr i)) (p.finite_preimage_singleton _)
    obtain ⟨k, hk⟩ : x ∈ Set.range (fun k ↦ b (i, k)) := by rw [he]; exact hi.symm
    exact ⟨(i, k), hk⟩

/-- **Rank at a point via the fibre over its residue field.** For a finite flat morphism
`g : X ⟶ S` and `p : S`, `g.finrank p` is the `S.residueField p`-dimension of the global sections
of the fibre `Spec (S.residueField p) ×_S X`. -/
theorem Scheme.Hom.finrank_eq_finrank_pullback_fromSpecResidueField
    (g : X ⟶ S) [Flat g] [IsFinite g] (p : S)
    [Algebra (S.residueField p) Γ(pullback (S.fromSpecResidueField p) g, ⊤)]
    (hg : algebraMap (S.residueField p) Γ(pullback (S.fromSpecResidueField p) g, ⊤) =
      ((Scheme.ΓSpecIso (S.residueField p)).inv ≫
        (pullback.fst (S.fromSpecResidueField p) g).appTop).hom) :
    g.finrank p =
      Module.finrank (S.residueField p) Γ(pullback (S.fromSpecResidueField p) g, ⊤) := by
  let r := S.fromSpecResidueField p
  let q : Spec (S.residueField p) := IsLocalRing.closedPoint (S.residueField p)
  calc g.finrank p = (pullback.snd g r).finrank q :=
      (g.finrank_fiberToSpecResidueField p q).symm
    _ = (pullback.fst r g).finrank q := by
      rw [← pullbackSymmetry_hom_comp_fst g r, Scheme.Hom.finrank_comp_left_of_isIso]
    _ = Module.finrank (S.residueField p) Γ(pullback r g, ⊤) :=
      Scheme.Hom.finrank_eq_finrank_of_field (K := S.residueField p) (pullback.fst r g) hg q

/-- Base change preserves the length of the residue-field fiber of a finite morphism. -/
theorem _root_.CategoryTheory.IsPullback.finrank_fiberToSpecResidueField
    {Z : Scheme.{u}} {a : Z ⟶ X} {f : X ⟶ S}
    {b : Z ⟶ Y} {g : Y ⟶ S} [IsFinite f] (h : IsPullback a b f g) (y : Y) :
    (b.fiberToSpecResidueField y).finrank (IsLocalRing.closedPoint (Y.residueField y)) =
      (f.fiberToSpecResidueField (g y)).finrank
        (IsLocalRing.closedPoint (S.residueField (g y))) := by
  have h' := isPullback_fiberToSpecResidueField_of_isPullback h y
  exact (Scheme.Hom.finrank_of_isPullback _ _ (f.fiberToSpecResidueField (g y)) _ h' _).trans
      (congrArg _ (Subsingleton.elim _ _))

/-- The fiber length of an affine algebra map is the dimension of its algebraic fiber. -/
theorem Scheme.Hom.finrank_fiberToSpecResidueField_SpecMap_algebraMap
    (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (p : PrimeSpectrum R)
    (y : Spec ((Spec (.of R)).residueField p)) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiberToSpecResidueField p).finrank y =
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber A) := by
  let e := Spec.fiberToSpecResidueFieldIso R A p
  let g := Spec.map (CommRingCat.ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber A)))
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite _ _))
  have : IsIso e.hom.left := inferInstance
  have : IsIso e.hom.right := inferInstance
  have h := Scheme.Hom.finrank_of_isPullback e.hom.left _ g e.hom.right
    (IsPullback.of_horiz_isIso ⟨e.hom.w⟩) y
  let x : PrimeSpectrum p.asIdeal.ResidueField := e.hom.right y
  exact h.trans ((Scheme.Hom.finrank_SpecMap_algebraMap _ _ x).trans
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (M := p.asIdeal.Fiber A)) x))

end AlgebraicGeometry

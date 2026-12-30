/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Standard smooth charts over an affine target

If `f : X ⟶ Y` is smooth of relative dimension `n` and `Y` is affine, then every point of `X`
has an affine open neighbourhood `W` on which the map `Γ(Y, ⊤) → Γ(X, W)` induced by `f` is
standard smooth of relative dimension `n`. The defining charts of `SmoothOfRelativeDimension n`
only provide this over some affine open of `Y`; shrinking them to basic opens and using that
standard smoothness is stable under localization away from an element brings the source of the
ring map up to all of `Y`. For `Y = Spec R`, `W` can moreover be chosen inside any given open of
`X`, and the sections over `W` then form a standard smooth `R`-algebra.

For a scheme smooth over `Spec R`, every point has an affine open neighbourhood whose sections
form a smooth `R`-algebra and whose localization at the corresponding prime is the stalk.
A smooth morphism has, around every point, standard smooth charts of some relative dimension,
so it is smooth of some relative dimension on an open neighbourhood of every point. Smoothness of
fixed relative dimension is local on the source and on the target.
It also records that smoothness on an open subscheme `U ⊆ X` yields standard smooth charts of
`f` itself around the points of `U`, as for the smooth locus of a family of curves, and that the
spectrum of a standard smooth `ℤ`-algebra of relative dimension `n` (or its `ULift`) is smooth of
relative dimension `n` over the terminal scheme.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.exists_isStandardSmoothOfRelativeDimension_of_smooth`: a smooth
  morphism has standard smooth charts of some relative dimension around every point.
* `AlgebraicGeometry.Scheme.Hom.exists_smoothOfRelativeDimension_ι_comp_of_smooth`: a smooth
  morphism is, near every point of its source, smooth of some relative dimension.
* `AlgebraicGeometry.Scheme.Hom.locally_isStandardSmoothOfRelativeDimension_sections`: for
  `f : X ⟶ Spec R` smooth of relative dimension `n`, the sections over every affine open of `X`
  form a locally standard smooth `R`-algebra of relative dimension `n`.
* `SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top`, in Mathlib's
  `AlgebraicGeometry` namespace: standard smooth charts whose ring map starts at the global
  sections of the affine target.
* `SmoothOfRelativeDimension.exists_isAffineOpen_isStandardSmoothOfRelativeDimension`: for
  `f : X ⟶ Spec R` smooth of relative dimension `n`, every point of an open `U` of `X` has an
  affine open neighbourhood inside `U` whose sections form a standard smooth `R`-algebra of
  relative dimension `n`.
* `Scheme.Hom.exists_isStandardSmoothOfRelativeDimension_of_section`: shrink an affine chart
  along a section while preserving its standard smooth relative dimension.
* `SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_of_comp_ι`: standard
  smooth charts of `f` inside an open `U ⊆ X` on which `f` is smooth.
* `AlgebraicGeometry.smoothOfRelativeDimension_SpecMap_algebraMap`: the spectrum of a standard
  smooth `R`-algebra of relative dimension `n` is smooth of relative dimension `n` over `Spec R`.
* `SmoothOfRelativeDimension.opensRange_ι_comp_of_isStandardSmoothOfRelativeDimension`: the
  image of an open immersion from the spectrum of a standard smooth `R`-algebra of relative
  dimension `n` is smooth of relative dimension `n` over `Spec R`.
* `SmoothOfRelativeDimension.terminal_from_Spec` and
  `SmoothOfRelativeDimension.terminal_from_Spec_ulift`: if `R` is standard smooth of relative
  dimension `n` over `ℤ`, then `Spec R` (and `Spec (ULift R)`) is smooth of relative dimension `n`
  over the terminal scheme.
* `TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app`: for a scheme smooth over
  `Spec R`, the ring of functions on an affine open is a smooth `R`-algebra.
* `AlgebraicGeometry.Scheme.exists_smooth_affine_localization`: each point of a scheme smooth
  over `Spec R` has a smooth affine neighbourhood whose localization at the point is the stalk.

## References

The proof is adapted from Mathlib's proof of
`AlgebraicGeometry.SmoothOfRelativeDimension.smoothOfRelativeDimension_comp` in
`Mathlib.AlgebraicGeometry.Morphisms.Smooth` (Apache-2.0): the same shrinking of the charts to
basic opens via `exists_basicOpen_le_appLE_of_appLE_of_isAffine`, followed by composing with the
localization away from `r`, here taken from the global sections of the affine target rather
than from a chart of a second smooth morphism.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The morphism has a standard smooth affine chart of relative dimension `d` at `x`. -/
abbrev HasStandardSmoothChart {X S : Scheme.{u}} (f : X ⟶ S) (d : ℕ) (x : X) : Prop :=
  ∃ (W : S.Opens) (_ : IsAffineOpen W) (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
    (e : V ≤ f ⁻¹ᵁ W), (f.appLE W V e).hom.IsStandardSmoothOfRelativeDimension d

/-- Around every point, a smooth morphism has an affine chart on which it is standard smooth of
some relative dimension `m`. -/
theorem exists_isStandardSmoothOfRelativeDimension_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] (x : X) :
    ∃ (m : ℕ) (U : Y.Opens) (_ : IsAffineOpen U) (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
      (e : V ≤ f ⁻¹ᵁ U), (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension m := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth f x
  let := (f.appLE U V e).hom.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h
  exact ⟨P.dimension, U, hU, V, hV, hx, e, _, _, _, ‹_›, P, rfl⟩

/-- **Smooth morphisms have a local relative dimension.** Every point of the source of a smooth
morphism `f` has an open neighbourhood `V` on which `f` is smooth of some relative dimension `k`:
the relative dimension of a standard smooth chart of `f` around the point. -/
theorem exists_smoothOfRelativeDimension_ι_comp_of_smooth {Y S : Scheme.{u}} (f : Y ⟶ S)
    [Smooth f] (y : Y) :
    ∃ (V : Y.Opens) (k : ℕ), y ∈ V ∧ SmoothOfRelativeDimension k (V.ι ≫ f) := by
  -- the standard smooth chart `Γ(S, U) → Γ(Y, V)` has some relative dimension `k`
  obtain ⟨k, U, hU, V, hV, hy, e, hk⟩ := f.exists_isStandardSmoothOfRelativeDimension_of_smooth y
  have : SmoothOfRelativeDimension k (Spec.map (f.appLE U V e)) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension k)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hk
  have : SmoothOfRelativeDimension k (hV.fromSpec ≫ f) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e]
    exact inferInstanceAs (SmoothOfRelativeDimension (k + 0) _)
  refine ⟨V, k, hy, ?_⟩
  have h := (inferInstance :
    SmoothOfRelativeDimension (0 + k) (hV.isoSpec.hom ≫ hV.fromSpec ≫ f))
  rwa [Nat.zero_add, ← Category.assoc, hV.isoSpec_hom_fromSpec] at h

/-- If `f : X ⟶ Spec R` is smooth of relative dimension `n`, then over every affine open `V` of `X`
the `R`-algebra of sections `Γ(X, V)` induced by `f` is locally standard smooth of relative
dimension `n`. -/
theorem locally_isStandardSmoothOfRelativeDimension_sections {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (n : ℕ) [SmoothOfRelativeDimension n f]
    {V : X.Opens} (hV : IsAffineOpen V) :
    letI := f.sectionsAlgebra V
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap R Γ(X, V)) :=
  f.algebraMap_sections V ▸
  (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso).right _
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm
    (HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ _)

/-- A standard smooth affine chart around a point `s y` of a section of `f` can be
shrunk to affine opens `y ∈ W` and `V` with `V ⊆ f⁻¹(W)` and `s⁻¹(V) = W`, preserving
the relative dimension of the chart. -/
theorem exists_isStandardSmoothOfRelativeDimension_of_section {X S : Scheme.{u}}
    (s : S ⟶ X) {f : X ⟶ S} {d : ℕ} (hs : s ≫ f = 𝟙 S) {y : S}
    (hchart : HasStandardSmoothChart f d (s y)) :
    ∃ (W : S.affineOpens) (V : X.affineOpens) (_ : y ∈ W.val) (e : V.val ≤ f ⁻¹ᵁ W.val)
      (_ : s ⁻¹ᵁ V.val = W.val), (f.appLE W V e).hom.IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨W₂, hW₂, V₂, hV₂, hxV₂, e₂, h₂⟩ := hchart
  obtain ⟨c, hcle, hyc⟩ := hW₂.exists_basicOpen_le (V := s ⁻¹ᵁ V₂) ⟨y, hxV₂⟩
    (by
      simpa only [Scheme.Hom.mem_preimage, TauCeti.AlgebraicGeometry.section_apply hs]
        using e₂ hxV₂)
  let W : S.affineOpens := ⟨S.basicOpen c, hW₂.basicOpen c⟩
  let V : X.affineOpens := ⟨X.basicOpen (f.appLE W₂ V₂ e₂ c), hV₂.basicOpen _⟩
  have hV_eq : V.val = V₂ ⊓ f ⁻¹ᵁ W.val := Scheme.basicOpen_appLE f V₂ W₂ e₂ c
  have := hV₂.isLocalization_basicOpen (f.appLE W₂ V₂ e₂ c)
  have := hW₂.isLocalization_basicOpen c
  refine ⟨W, V, hyc, hV_eq ▸ inf_le_right, ?_, ?_⟩
  · apply SetLike.ext
    intro z
    rw [Scheme.Hom.mem_preimage, hV_eq, Opens.mem_inf, Scheme.Hom.mem_preimage,
      TauCeti.AlgebraicGeometry.section_apply hs]
    exact ⟨And.right, fun hz ↦ ⟨hcle hz, hz⟩⟩
  · rw [hW₂.appLE_eq_away_map f hV₂]
    exact (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves d).away _ _ _ _ h₂

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.SmoothOfRelativeDimension

universe u v

/-- Smoothness of fixed relative dimension is local on the source. -/
instance {n : ℕ} : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension n)
    (Q := RingHom.Locally (@IsStandardSmoothOfRelativeDimension n))

/-- Smoothness of fixed relative dimension respects isomorphisms. -/
instance {n : ℕ} : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} n) :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- Smoothness of fixed relative dimension is local on the target. -/
instance {n : ℕ} : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{u} n) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget (@SmoothOfRelativeDimension n)
    (Q := RingHom.Locally (@IsStandardSmoothOfRelativeDimension n))

/-- If `f : X ⟶ Y` is smooth of relative dimension `n` and `Y` is affine, then around every point
of `X` there is an affine open `W` such that `Γ(Y, ⊤) → Γ(X, W)` is standard smooth of relative
dimension `n`. -/
theorem exists_isStandardSmoothOfRelativeDimension_appLE_top
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] (n : ℕ) [SmoothOfRelativeDimension n f]
    (x : X) :
    ∃ W : X.affineOpens, x ∈ W.val ∧
        (f.appLE ⊤ W.val le_top).hom.IsStandardSmoothOfRelativeDimension n
      := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  -- Shrink the charts to basic opens `D(r) ⊆ Y` and `D(s) ⊆ V`.
  obtain ⟨r, s, hxs, e₁, hf₁⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine
    (isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).right
    (isStandardSmoothOfRelativeDimension_localizationPreserves n).away
    x ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ ⟨V, hV⟩ ⟨V, hV⟩ hx hx e hf (Opens.mem_top _)
  refine ⟨⟨X.basicOpen s, hV.basicOpen s⟩, hxs, ?_⟩
  -- Since `Γ(Y, D(r))` is the localization of `Γ(Y, ⊤)` away from `r`, the map out of `Γ(Y, ⊤)`
  -- is still standard smooth of relative dimension `n`.
  have : IsLocalization.Away r Γ(Y, Y.basicOpen r) :=
    (isAffineOpen_top _).isLocalization_basicOpen r
  have heq : f.appLE ⊤ (X.basicOpen s) le_top =
      CommRingCat.ofHom (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r)) ≫ f.appLE _ _ e₁ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Scheme.Hom.map_appLE]
  rw [heq, CommRingCat.hom_comp]
  exact (isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).left
    _ r _ hf₁

/-- If `f : X ⟶ Spec R` is smooth of relative dimension `n`, then every point of an open `U` of `X`
has an affine open neighbourhood `W ≤ U` whose sections form a standard smooth `R`-algebra of
relative dimension `n`: shrink a standard smooth chart of `f` to a basic open inside `U`, a
localization away from an element. -/
theorem exists_isAffineOpen_isStandardSmoothOfRelativeDimension {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (n : ℕ) [SmoothOfRelativeDimension n f]
    {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U ∧
      let := f.sectionsAlgebra W
      Algebra.IsStandardSmoothOfRelativeDimension n R Γ(X, W) := by
  obtain ⟨⟨V, hV⟩, hxV, hstd⟩ := exists_isStandardSmoothOfRelativeDimension_appLE_top f n x
  obtain ⟨g, hgU, hxg⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ hxV
  refine ⟨X.basicOpen g, hV.basicOpen g, hxg, hgU, ?_⟩
  let := f.sectionsAlgebra (X.basicOpen g)
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hV.isLocalization_basicOpen g
  -- the structure map is `R ≅ Γ(Spec R, ⊤) → Γ(X, V) → Γ(X, D(g))`, standard smooth of relative
  -- dimensions `0`, `n` and `0`
  have h₁ := isStandardSmoothOfRelativeDimension_respectsIso.right _
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm hstd
  have h := (isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
    n).right Γ(X, X.basicOpen g) g _ h₁
  rw [← isStandardSmoothOfRelativeDimension_algebraMap, f.algebraMap_sections,
    ← f.appLE_map le_top (homOfLE (X.basicOpen_le g)).op]
  exact h

/-- If `f : X ⟶ Y` restricted to an open subscheme `U ⊆ X` is smooth of relative dimension `n`,
then every point of `U` has an affine open neighbourhood `V ⊆ U` lying over an affine open `W`
of `Y` such that `Γ(Y, W) → Γ(X, V)` is standard smooth of relative dimension `n`. -/
theorem exists_isStandardSmoothOfRelativeDimension_of_comp_ι {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : X.Opens) (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)] {x : X} (hx : x ∈ U) :
    ∃ (W : Y.affineOpens) (V : X.affineOpens) (_ : V.val ≤ U) (_ : x ∈ V.val)
      (e : V.val ≤ f ⁻¹ᵁ W.val), (f.appLE W V e).hom.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨W, hW, V, hV, hxV, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n)
      (f := U.ι ≫ f) ⟨x, hx⟩
  have e' : U.ι ''ᵁ V ≤ f ⁻¹ᵁ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact e hz
  refine ⟨⟨W, hW⟩, ⟨U.ι ''ᵁ V, hV.image_of_isOpenImmersion _⟩, (U.ι.image_le_opensRange V).trans
    U.opensRange_ι.le, ⟨⟨x, hx⟩, hxV, rfl⟩, e', ?_⟩
  -- The chart of `U.ι ≫ f` is the chart of `f` followed by the isomorphism `Γ(X, ι(V)) ≅ Γ(U, V)`.
  have heq : (U.ι ≫ f).appLE W V e =
      f.appLE W (U.ι ''ᵁ V) e' ≫ (U.ι.appIso V).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  rw [heq] at h
  exact (isStandardSmoothOfRelativeDimension_respectsIso (n := n)).cancel_right_isIso _ _ |>.mp h

/-- The structure morphism of the spectrum of a standard smooth algebra of relative dimension `n`
is smooth of relative dimension `n`. -/
instance _root_.AlgebraicGeometry.smoothOfRelativeDimension_SpecMap_algebraMap (n : ℕ)
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of isStandardSmoothOfRelativeDimension_respectsIso _
    ((isStandardSmoothOfRelativeDimension_algebraMap n).mpr ‹_›)

/-- An open immersion `c : Spec S ⟶ X` over `Spec R`, with `S` standard smooth of relative
dimension `n` over `R`, has an image on which `s : X ⟶ Spec R` is smooth of relative
dimension `n`. -/
theorem opensRange_ι_comp_of_isStandardSmoothOfRelativeDimension {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] {X : Scheme.{u}} {s : X ⟶ Spec (.of R)}
    (c : Spec (.of S) ⟶ X) [IsOpenImmersion c]
    (hc : c ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R S))) {n : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    SmoothOfRelativeDimension n (c.opensRange.ι ≫ s) := by
  have h_smooth_c : SmoothOfRelativeDimension n (c ≫ s) := by
    rw [hc]
    infer_instance
  -- `c.opensRange.ι` is `c` up to the isomorphism `Spec S ≅ c.opensRange`.
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
  exact HasRingHomProperty.comp_of_isOpenImmersion _ _ _ h_smooth_c

/-- If a commutative ring `R` is standard smooth of relative dimension `n` over `ℤ`, then `Spec R`
is smooth of relative dimension `n` over the terminal scheme. -/
theorem terminal_from_Spec (R : CommRingCat.{u}) (n : ℕ) [Algebra ℤ R]
    [Algebra.IsStandardSmoothOfRelativeDimension n ℤ R] :
    SmoothOfRelativeDimension n (terminal.from (Spec R)) := by
  let g : CommRingCat.of (ULift.{u} ℤ) ⟶ R :=
    CommRingCat.ofHom ((algebraMap ℤ R).comp ULift.ringEquiv.toRingHom)
  have hg : g.hom.IsStandardSmoothOfRelativeDimension n := by
    rw [CommRingCat.hom_ofHom]
    exact ((isStandardSmoothOfRelativeDimension_algebraMap n).mpr inferInstance).comp
      (.equiv (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ))
  have : SmoothOfRelativeDimension n (Spec.map g) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mpr
      (locally_of isStandardSmoothOfRelativeDimension_respectsIso _ hg)
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map g)]
  exact (MorphismProperty.cancel_right_of_respectsIso
    (P := @SmoothOfRelativeDimension.{u} n) (Spec.map g) _).mpr inferInstance

/-- If a commutative ring `R` is standard smooth of relative dimension `n` over `ℤ`, then
`Spec (ULift R)` is smooth of relative dimension `n` over the terminal scheme. -/
theorem terminal_from_Spec_ulift {R : Type v} [CommRing R] [Algebra ℤ R] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℤ R] :
    SmoothOfRelativeDimension n (terminal.from (Spec (.of (ULift.{u} R)))) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension n ℤ (ULift.{u} R) :=
    .of_algEquiv n (.ofCommutes ULift.ringEquiv.symm fun _ ↦ by simp only [eq_intCast, map_intCast])
  exact terminal_from_Spec (.of (ULift.{u} R)) n

end AlgebraicGeometry.SmoothOfRelativeDimension

namespace TauCeti.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- Around every point of a scheme smooth of relative dimension `n` over `Spec R`, there is an
affine open whose ring of functions is standard smooth of relative dimension `n` over `R`. -/
lemma exists_isStandardSmoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] (x : X) :
    ∃ W : X.affineOpens, x ∈ W.val ∧
      ((X.baseRingToStructurePresheaf R).app (op W.val)).hom.IsStandardSmoothOfRelativeDimension n
        := by
  obtain ⟨W, hxW, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top
      (X ↘ Spec (.of R)) n x
  refine ⟨W, hxW, ?_⟩
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
  exact (isStandardSmoothOfRelativeDimension_respectsIso (n := n)).right _
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv h

/-- For a scheme smooth over `Spec R`, the ring of functions on any affine open is a smooth
`R`-algebra: the base-ring map `R → Γ(X, U)` is smooth. -/
lemma smooth_baseRingToStructurePresheaf_app [Smooth (X ↘ Spec (.of R))] {U : X.Opens}
    (hU : IsAffineOpen U) : ((X.baseRingToStructurePresheaf R).app (op U)).hom.Smooth := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
  exact (RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp
      ((X ↘ Spec (.of R)).smooth_appLE (isAffineOpen_top _) hU le_top)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A point on a smooth scheme admits a smooth affine neighbourhood whose local ring
at the corresponding prime is the stalk. -/
theorem exists_smooth_affine_localization [Smooth (X ↘ Spec (.of k))] (x : X) :
    ∃ (U : X.affineOpens) (hx : x ∈ U.val),
      letI : Algebra k Γ(X, U) := X.algebraOfOver k U.val
      letI : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
      Algebra.Smooth k Γ(X, U) ∧ IsScalarTower k Γ(X, U) (X.presheaf.stalk x) ∧
        IsLocalization.AtPrime (X.presheaf.stalk x) (U.property.primeIdealOf ⟨x, hx⟩).asIdeal := by
  obtain ⟨U₀, hU₀, hxU₀, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.affineOpens := ⟨U₀, hU₀⟩; let L := X.presheaf.stalk x
  let : Algebra k Γ(X, U) := X.algebraOfOver k U.val
  let : Algebra Γ(X, U) L := X.presheaf.algebra_section_stalk ⟨x, hxU₀⟩
  have := isScalarTower_base_section_stalk k X ⟨x, hxU₀⟩
  let q := (U.property.primeIdealOf ⟨x, hxU₀⟩).asIdeal
  have : IsLocalization.AtPrime L q := U.property.isLocalization_stalk ⟨x, hxU₀⟩
  have : Algebra.Smooth k Γ(X, U) := RingHom.smooth_algebraMap.mp
    (TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app k U.property)
  exact ⟨U, hxU₀, inferInstance, inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
public import TauCeti.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.MorphismProperty.Descent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Descent

/-!
# Smooth morphisms of pure relative dimension

A morphism of schemes is smooth of relative dimension `n` exactly when it is smooth and has pure
relative dimension `n`, since near every point a smooth morphism is smooth of some relative
dimension, and a nonempty open has only one pure relative dimension. This lets one establish a
fixed smooth relative dimension from smoothness together with every fibre being pure of dimension
`n`, without exhibiting standard smooth charts of that dimension.

The same comparison shows that relative dimension descends along smooth surjections: if `g` is
surjective and smooth of relative dimension `m`, `f` is locally of finite presentation, and `g ≫ f`
is smooth of relative dimension `m + n`, then `f` is smooth of relative dimension `n`. This
computes the relative dimension of a smooth scheme from a smooth cover of known relative dimension,
as for the fine modular curve `Y₁(N)`.

Consequently, on the smooth locus of a morphism of pure relative dimension `n` the morphism is
smooth of relative dimension `n`. For `n = 1`, such as the smooth locus of a nodal relative curve,
this is the hypothesis under which a section through the smooth locus is a relative effective
Cartier divisor.

On the source, the relative dimension of a smooth morphism is locally constant: the points near
which it is smooth of relative dimension `n` form an open and closed subset, since two relative
dimensions near the same point agree. This is what lets a relative dimension over a cofiltered
limit pass to a finite stage.

For a smooth morphism whose fibres are irreducible, such as a smooth morphism with geometrically
connected fibres, the fibre dimension is a locally constant function on the target. Near a point
of the source the morphism is smooth of some relative dimension `n`, and an irreducible fibre
meeting that open has a nonempty open part of pure dimension `n`, hence dimension `n`; smooth
morphisms are open, so the fibres over a neighbourhood of every point of the target have the same
dimension. Such a morphism is smooth of relative dimension `n` exactly when every fibre has
dimension `n`.

## Main results

* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension`:
  smooth of relative dimension `n` means smooth and of pure relative dimension `n`.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_forall_fiberToSpecResidueField`: a
  smooth morphism is smooth of relative dimension `n` exactly when all its fibres are, whether or
  not they are irreducible.
* `AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_smoothLocus_ι_comp`: a morphism of
  pure relative dimension `n` is smooth of relative dimension `n` on its smooth locus.
* `AlgebraicGeometry.Scheme.Hom.isClopen_setOf_smoothOfRelativeDimension_ι_comp`: the points near
  which a smooth morphism is smooth of relative dimension `n` form an open and closed subset.
* `AlgebraicGeometry.Scheme.Hom.exists_smoothOfRelativeDimension_ι_comp_of_pullback_snd`: if a
  base change of a smooth morphism `f` is smooth of relative dimension `n`, then `f` is smooth of
  relative dimension `n` near the image of every point of the base change.
* `AlgebraicGeometry.SmoothOfRelativeDimension.of_comp_surjective`: if `g` is surjective and smooth
  of relative dimension `m`, `f` is locally of finite presentation, and `g ≫ f` is smooth of
  relative dimension `m + n`, then `f` is smooth of relative dimension `n`.
* `AlgebraicGeometry.SmoothOfRelativeDimension.descendsAlong_surjective_inf_flat_inf_quasiCompact`:
  being smooth of relative dimension `n` descends along flat, surjective, quasi-compact morphisms.
* `TauCeti.AlgebraicGeometry.isLocallyConstant_topologicalKrullDim_fiber`: for a smooth morphism
  with irreducible fibres, the fibre dimension is locally constant on the target, and finite
  (`TauCeti.AlgebraicGeometry.exists_topologicalKrullDim_fiber_eq_natCast`).
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq`:
  such a morphism is smooth of relative dimension `n` exactly when all fibres have dimension `n`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- A morphism is smooth of relative dimension `n` if and only if it is smooth and has pure
relative dimension `n`. -/
theorem smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension {n : ℕ}
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SmoothOfRelativeDimension n f ↔ Smooth f ∧ PureRelativeDimension n f := by
  refine ⟨fun _ ↦ ⟨SmoothOfRelativeDimension.smooth n f, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  -- Around every point `f` is smooth of some relative dimension `k`, and comparing pure relative
  -- dimensions on that nonempty open gives `k = n`.
  have key (x : X) : ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
    obtain ⟨V, k, hx, hk⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    obtain rfl := PureRelativeDimension.unique (d := k) (e := n) (V.ι ≫ f)
    exact ⟨V, hx, hk⟩
  exact IsZariskiLocalAtSource.of_forall_exists_ι_comp key

/-- A smooth morphism is smooth of relative dimension `n` exactly when all its fibres are smooth of
relative dimension `n` over the residue fields. -/
theorem smoothOfRelativeDimension_iff_forall_fiberToSpecResidueField {X S : Scheme.{u}}
    (f : X ⟶ S) [Smooth f] {n : ℕ} :
    SmoothOfRelativeDimension n f ↔
      ∀ s, SmoothOfRelativeDimension n (f.fiberToSpecResidueField s) := by
  refine ⟨fun _ s ↦ inferInstance, fun h ↦ ?_⟩
  refine (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mpr ⟨‹Smooth f›, ?_⟩
  have hP (s : S) := (pureRelativeDimension_iff_of_field (f.fiberToSpecResidueField s)).mp
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp (h s)).2
  rw [pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber]
  exact ⟨⟨fun s ↦ (relativeDimensionLE_iff_of_field _).mp (hP s).1⟩, fun s ↦ (hP s).2⟩

section IrreducibleFibers

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [∀ y, IrreducibleSpace (f.fiber y)]

/-- A smooth morphism with irreducible fibres is smooth of relative dimension `n` if and only if
every fibre has dimension `n`. -/
theorem smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq {n : ℕ} :
    SmoothOfRelativeDimension n f ↔ ∀ y, topologicalKrullDim (f.fiber y) = n := by
  simp only [smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension,
    pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber,
    isPureDimensional_iff_topologicalKrullDim_eq, and_iff_right ‹Smooth f›]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun y ↦ (h y).le⟩, h⟩⟩

/-- For a smooth morphism with irreducible fibres, every point `x` of the source has an open
neighbourhood `U` of `f x` over which all fibres have the same finite dimension. -/
theorem exists_isOpen_forall_topologicalKrullDim_fiber_eq (x : X) :
    ∃ (U : Set Y) (n : ℕ), IsOpen U ∧ f x ∈ U ∧
      ∀ y ∈ U, topologicalKrullDim (f.fiber y) = n := by
  -- Near `x`, `f` is smooth of some relative dimension `n` on an open `V`, and every fibre
  -- meeting `V` is irreducible with a nonempty open part of pure dimension `n`.
  obtain ⟨V, n, hx, hn⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  refine ⟨f '' V, n, f.isOpenMap _ V.isOpen, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact topologicalKrullDim_fiber_eq_of_pureRelativeDimension_comp V.ι f ⟨v, hv⟩ rfl

/-- Every fibre of a smooth morphism with irreducible fibres has finite Krull dimension. -/
theorem exists_topologicalKrullDim_fiber_eq_natCast (y : Y) :
    ∃ n : ℕ, topologicalKrullDim (f.fiber y) = n := by
  obtain ⟨p⟩ : Nonempty (f.fiber y) := inferInstance
  obtain ⟨U, n, -, hU, h⟩ := exists_isOpen_forall_topologicalKrullDim_fiber_eq f (f.fiberHomeo y p)
  exact ⟨n, (f.fiberHomeo y p).property ▸ h _ hU⟩

/-- **The fibre dimension of a smooth morphism with irreducible fibres is locally constant** on
the target. -/
theorem isLocallyConstant_topologicalKrullDim_fiber :
    IsLocallyConstant fun y ↦ topologicalKrullDim (f.fiber y) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun y ↦ ?_
  obtain ⟨p⟩ : Nonempty (f.fiber y) := inferInstance
  obtain ⟨U, n, hUo, hU, h⟩ := exists_isOpen_forall_topologicalKrullDim_fiber_eq f
    (f.fiberHomeo y p)
  rw [(f.fiberHomeo y p).property] at hU
  exact ⟨U, hUo, hU, fun y' hy' ↦ (h y' hy').trans (h y hU).symm⟩

end IrreducibleFibers

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A morphism locally of finite presentation and of pure relative dimension `n` is smooth of
relative dimension `n` on its smooth locus. -/
instance smoothOfRelativeDimension_smoothLocus_ι_comp {n : ℕ} {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [TauCeti.AlgebraicGeometry.PureRelativeDimension n f] :
    SmoothOfRelativeDimension n (f.smoothLocus.ι ≫ f) :=
  (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
    _).mpr ⟨inferInstance, inferInstance⟩

/-- Smooth relative dimensions on neighbourhoods of a point and its image along an étale
morphism agree. -/
theorem relativeDimension_eq_of_etale {Y X S : Scheme.{u}} {n₁ n₂ : ℕ}
    (u : Y ⟶ X) (g : X ⟶ S) [Etale u] {U₁ : X.Opens} {W₂ : Y.Opens}
    (hn₁ : SmoothOfRelativeDimension n₁ (U₁.ι ≫ g))
    (hn₂ : SmoothOfRelativeDimension n₂ (W₂.ι ≫ u ≫ g)) {z : Y} (hzW : z ∈ W₂)
    (hzU : u z ∈ U₁) : n₁ = n₂ := by
  have : SmoothOfRelativeDimension 0 (u ∣_ U₁) := IsZariskiLocalAtTarget.restrict
    (inferInstanceAs (SmoothOfRelativeDimension 0 u)) U₁
  have hn₁' : SmoothOfRelativeDimension n₁ ((u ⁻¹ᵁ U₁).ι ≫ u ≫ g) := by
    rw [← morphismRestrict_ι_assoc, ← zero_add n₁]
    infer_instance
  have : Smooth ((u ⁻¹ᵁ U₁).ι ≫ u ≫ g) := SmoothOfRelativeDimension.smooth n₁ _
  have : Smooth (W₂.ι ≫ u ≫ g) := SmoothOfRelativeDimension.smooth n₂ _
  exact (u ≫ g).relativeDimension_eq_of_mem (n₁ := n₁) (n₂ := n₂) (u.mem_preimage.mpr hzU) hzW

/-- **The relative dimension of a smooth morphism is locally constant.** For a smooth morphism `f`,
the points of the source with an open neighbourhood on which `f` is smooth of relative dimension
`n` form an open and closed subset. -/
theorem isClopen_setOf_smoothOfRelativeDimension_ι_comp {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (n : ℕ) : IsClopen {x : X | ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)} := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_),
    isOpen_iff_forall_mem_open.mpr fun x ⟨V, hxV, hV⟩ ↦ ⟨V, fun y hy ↦ ⟨V, hy, hV⟩, V.isOpen, hxV⟩⟩
  -- Near `x` the morphism `f` has some relative dimension `k`, which is not `n`, and it has
  -- relative dimension `k` near every point of that neighbourhood.
  obtain ⟨V, k, hxV, hk⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  refine ⟨V, fun y hyV ⟨W, hyW, hW⟩ ↦ hx ⟨V, hxV, ?_⟩, V.isOpen, hxV⟩
  have := SmoothOfRelativeDimension.smooth k (V.ι ≫ f)
  have := SmoothOfRelativeDimension.smooth n (W.ι ≫ f)
  rwa [f.relativeDimension_eq_of_mem (n₁ := k) (n₂ := n) hyV hyW] at hk

open Limits in
/-- **Relative dimension of a base change.** If the base change of a smooth morphism `f` along `b`
is smooth of relative dimension `n`, then `f` is smooth of relative dimension `n` near the image of
every point of the base change: near such a point, the base change also has the relative dimension
of `f` near its image. -/
theorem exists_smoothOfRelativeDimension_ι_comp_of_pullback_snd {X Y T : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] (b : T ⟶ Y) {n : ℕ} [SmoothOfRelativeDimension n (pullback.snd f b)]
    (z : (pullback f b : Scheme.{u})) :
    ∃ V : X.Opens, pullback.fst f b z ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  obtain ⟨W, k, hzW, hW⟩ :=
    f.exists_smoothOfRelativeDimension_ι_comp_of_smooth (pullback.fst f b z)
  have := MorphismProperty.of_isPullback (f.isPullback_pullback_fst_preimage W b) hW
  have : SmoothOfRelativeDimension n ((⊤ : Scheme.Opens _).ι ≫ pullback.snd f b) :=
    IsZariskiLocalAtSource.comp ‹_› _
  have := SmoothOfRelativeDimension.smooth k ((pullback.fst f b ⁻¹ᵁ W).ι ≫ pullback.snd f b)
  have := SmoothOfRelativeDimension.smooth n ((⊤ : Scheme.Opens _).ι ≫ pullback.snd f b)
  obtain rfl := (pullback.snd f b).relativeDimension_eq_of_mem (n₁ := k) (n₂ := n)
    (U := pullback.fst f b ⁻¹ᵁ W) hzW (TopologicalSpace.Opens.mem_top z)
  exact ⟨W, hzW, hW⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.SmoothOfRelativeDimension

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

/-- **Relative dimension descends along smooth surjections.** Let `g : X ⟶ Y` be surjective and
smooth of relative dimension `m`, and let `f : Y ⟶ S` be locally of finite presentation. If
`g ≫ f` is smooth of relative dimension `m + n`, then `f` is smooth of relative dimension `n`. -/
theorem of_comp_surjective {m n : ℕ} {X Y S : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ S)
    [SmoothOfRelativeDimension m g] [Surjective g] [LocallyOfFinitePresentation f]
    [SmoothOfRelativeDimension (m + n) (g ≫ f)] : SmoothOfRelativeDimension n f := by
  have : Smooth g := SmoothOfRelativeDimension.smooth m g
  have : Smooth (g ≫ f) := SmoothOfRelativeDimension.smooth (m + n) (g ≫ f)
  -- smoothness of `f` descends along the flat surjection `g`
  have : Smooth f := Smooth.of_comp_surjective g f
  -- near a point of `Y`, `f` has the relative dimension `k` of a standard smooth chart; on the
  -- nonempty preimage of the chart, `g ≫ f` has both relative dimensions `m + k` and `m + n`
  have key (y : Y) : ∃ V : Y.Opens, y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
    obtain ⟨V, k, hy, hk⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth y
    obtain ⟨x, rfl⟩ := g.surjective y
    -- on the preimage `W` of `V`, the morphism `g ≫ f` has relative dimensions `m + k`, `m + n`
    let W := g ⁻¹ᵁ V
    have : Nonempty W := ⟨⟨x, hy⟩⟩
    have : SmoothOfRelativeDimension m (g ∣_ V) := IsZariskiLocalAtTarget.restrict ‹_› V
    have : SmoothOfRelativeDimension (m + k) (W.ι ≫ g ≫ f) := by
      rw [← morphismRestrict_ι_assoc g V]
      infer_instance
    have : SmoothOfRelativeDimension (m + n) (W.ι ≫ g ≫ f) := IsZariskiLocalAtSource.comp ‹_› W.ι
    have hkn : m + k = m + n := PureRelativeDimension.unique (W.ι ≫ g ≫ f)
    exact ⟨V, hy, Nat.add_left_cancel hkn ▸ hk⟩
  exact IsZariskiLocalAtSource.of_forall_exists_ι_comp key

open MorphismProperty in
/-- **Being smooth of relative dimension `n` descends along flat, surjective, quasi-compact
morphisms.** Smoothness descends along such morphisms, and so does being syntomic of relative
dimension `n`, which gives pure relative dimension `n`. In particular a scheme over a field `k` is
smooth of relative dimension `n` if its base change to an extension field is. -/
instance descendsAlong_surjective_inf_flat_inf_quasiCompact (n : ℕ) :
    DescendsAlong (@SmoothOfRelativeDimension n) (@Surjective.{u} ⊓ @Flat ⊓ @QuasiCompact) := by
  refine ⟨fun {A X Y Z fst snd f g} h hf hfst ↦ ?_⟩
  have : SmoothOfRelativeDimension n fst := hfst
  have : Smooth g := of_isPullback_of_descendsAlong h hf (SmoothOfRelativeDimension.smooth n fst)
  have : SyntomicOfRelativeDimension n g := of_isPullback_of_descendsAlong h hf inferInstance
  exact (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension g).mpr
    ⟨inferInstance, inferInstance⟩

/-- A smooth relative dimension on an étale chart descends to its open image. -/
theorem exists_smoothOfRelativeDimension_etale_image {X Y S : Scheme.{u}}
    (u : Y ⟶ X) [Etale u] (W : Y.Opens) (f : X ⟶ S) {d : ℕ}
    (hdW : SmoothOfRelativeDimension d (W.ι ≫ u ≫ f)) :
    ∃ U : X.Opens, (U : Set X) = Set.range (W.ι ≫ u) ∧
      SmoothOfRelativeDimension d (U.ι ≫ f) := by
  let g := W.ι ≫ u
  have : Etale g := inferInstanceAs (Etale (W.ι ≫ u))
  let U : X.Opens := ⟨Set.range g, g.isOpenMap.isOpen_range⟩
  have h : W ≤ u ⁻¹ᵁ U := fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩
  let p := u.resLE U W h
  have : Etale p := inferInstanceAs (Etale (u.resLE U W h))
  have : Surjective p := ⟨fun z ↦ by
    obtain ⟨w, hw⟩ : z.val ∈ Set.range g := z.property
    exact ⟨w, Subtype.ext ((u.coe_resLE_apply h w).trans hw)⟩⟩
  have hd : SmoothOfRelativeDimension d (p ≫ U.ι ≫ f) := by
    rw [← Category.assoc, u.resLE_comp_ι h, Category.assoc]
    exact hdW
  have : Smooth (p ≫ U.ι ≫ f) := SmoothOfRelativeDimension.smooth d _
  have : LocallyOfFinitePresentation (U.ι ≫ f) :=
    LocallyOfFinitePresentation.of_comp_surjective p (U.ι ≫ f)
  have : SmoothOfRelativeDimension (0 + d) (p ≫ U.ι ≫ f) := by rwa [zero_add]
  exact ⟨U, rfl, SmoothOfRelativeDimension.of_comp_surjective (m := 0) p (U.ι ≫ f)⟩

end AlgebraicGeometry.SmoothOfRelativeDimension

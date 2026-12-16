/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Induced maps of orbit spaces

Equivariant maps `φ : X →ₑ[σ] Y` and invariant subsets `S : SubMulAction H X` (together with their
additive counterparts) induce maps between orbit spaces `MulAction.orbitRel.Quotient`.

## Main declarations

* `MulActionHom.orbitRelQuotientMap` and `AddActionHom.orbitRelQuotientMap`: an equivariant map
  induces a map of orbit spaces, functorially. An injection induces an injection when the
  acting-group map is surjective; its image consists of the orbits meeting the image upstairs.
  Descent is natural along it (`MulActionHom.orbitRelQuotientLift_comp_orbitRelQuotientMap`).
* `SubMulAction.orbitRelQuotientMap` and `SubAddAction.orbitRelQuotientMap`: for an `H`-invariant
  subset `S` of `X`, the map `S / H → X / G` sending an `H`-orbit to its `G`-orbit; it is injective
  when `S` is a slice for `H`, that is when every element of `G` carrying a point of `S` into `S`
  lies in `H` (`SubMulAction.orbitRelQuotientMap_injective`). Then two points of `S` lie in the
  same `H`-orbit exactly when they lie in the same `G`-orbit (`SubMulAction.orbitRel_iff`).
  In general two points of `S` have the same `H`-orbit class exactly when an element of `H`
  carries one to the other in `X`
  (`SubMulAction.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq`).
* `SubMulAction.inclusionOfSubset` and `SubAddAction.inclusionOfSubset`: the inclusion of an
  `H`-invariant subset `S` into a `G`-invariant subset `T` containing it, equivariant along
  `H → G`; the orbit map of `S` factors through it
  (`SubMulAction.orbitRelQuotientMap_subtype_comp_orbitRelQuotientMap_inclusionOfSubset`).
-/

public section

namespace MulActionHom

open TauCeti

variable {G X : Type*} [Group G] [MulAction G X] {H Y : Type*} [Group H] [MulAction H Y]
  {σ : G → H}

/-- **The map of orbit spaces induced by an equivariant map.** A map `φ : X → Y` carrying the
`G`-action to the `H`-action along `σ : G → H` sends `G`-orbits into `H`-orbits, so it descends to
a map of orbit spaces. -/
@[to_additive /-- **The map of orbit spaces induced by an equivariant map.** A map `φ : X → Y`
carrying the `G`-action to the `H`-action along `σ : G → H` sends `G`-orbits into `H`-orbits, so it
descends to a map of orbit spaces. -/]
def orbitRelQuotientMap (φ : X →ₑ[σ] Y) :
    MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient H Y :=
  MulAction.orbitRelQuotientLift (fun x ↦ Quotient.mk (MulAction.orbitRel H Y) (φ x))
    fun g x ↦ by
      rw [map_smulₛₗ]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq

/-- The map induced by `φ` sends the orbit of `x` to the orbit of `φ x`. -/
@[to_additive (attr := simp) /-- The map induced by `φ` sends the orbit of `x` to the orbit of
`φ x`. -/]
theorem orbitRelQuotientMap_mk (φ : X →ₑ[σ] Y) (x : X) :
    orbitRelQuotientMap φ (Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel H Y) (φ x) :=
  MulAction.orbitRelQuotientLift_mk x

/-- The map induced by `φ` composed with the orbit projection of `X` is the orbit projection of
`Y` composed with `φ`. -/
@[to_additive (attr := simp) /-- The map induced by `φ` composed with the orbit projection of `X`
is the orbit projection of `Y` composed with `φ`. -/]
theorem orbitRelQuotientMap_comp_mk (φ : X →ₑ[σ] Y) :
    orbitRelQuotientMap φ ∘ Quotient.mk (MulAction.orbitRel G X) =
      Quotient.mk (MulAction.orbitRel H Y) ∘ φ :=
  MulAction.orbitRelQuotientLift_comp_mk

/-- An injective equivariant map induces an injection of orbit spaces if the map of acting
groups is surjective. -/
@[to_additive /-- An injective equivariant map induces an injection of orbit spaces if the map of
acting groups is surjective. -/]
theorem orbitRelQuotientMap_injective (φ : X →ₑ[σ] Y) (hφ : Function.Injective φ)
    (hσ : Function.Surjective σ) : Function.Injective φ.orbitRelQuotientMap := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with | h x =>
  induction q₂ using Quotient.inductionOn with | h y =>
  rw [orbitRelQuotientMap_mk, orbitRelQuotientMap_mk] at h
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  obtain ⟨g, rfl⟩ := hσ g
  exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hφ (by rwa [map_smulₛₗ])⟩)

/-- The image of the induced map consists of the orbits meeting the image upstairs. -/
@[to_additive /-- The image of the induced map consists of the orbits meeting the image
upstairs. -/]
theorem range_orbitRelQuotientMap (φ : X →ₑ[σ] Y) :
    Set.range φ.orbitRelQuotientMap =
      Quotient.mk (MulAction.orbitRel H Y) '' Set.range φ := by
  rw [← Quotient.mk_surjective.range_comp, orbitRelQuotientMap_comp_mk, Set.range_comp]

/-- The identity map induces the identity of the orbit space. -/
@[to_additive (attr := simp) /-- The identity map induces the identity of the orbit space. -/]
theorem orbitRelQuotientMap_id :
    orbitRelQuotientMap (MulActionHom.id G (X := X)) = id := by
  ext q
  induction q using Quotient.inductionOn with
  | h x => exact orbitRelQuotientMap_mk _ x

/-- The map induced by a composite of equivariant maps is the composite of the induced maps. -/
@[to_additive /-- The map induced by a composite of equivariant maps is the composite of the
induced maps. -/]
theorem orbitRelQuotientMap_comp {K Z : Type*} [Group K] [MulAction K Z] {τ : H → K}
    {χ : G → K} [CompTriple σ τ χ] (ψ : Y →ₑ[τ] Z) (φ : X →ₑ[σ] Y) :
    orbitRelQuotientMap (ψ.comp φ) = orbitRelQuotientMap ψ ∘ orbitRelQuotientMap φ := by
  ext q
  induction q using Quotient.inductionOn with
  | h x => simp

/-- **Naturality of descent.** For a `σ`-equivariant map `φ : X → Y` and an `H`-invariant map
`f : Y → Z`, the descent of the `G`-invariant map `f ∘ φ` factors through the map of orbit spaces
induced by `φ`. -/
@[to_additive /-- **Naturality of descent.** For a `σ`-equivariant map `φ : X → Y` and an
`H`-invariant map `f : Y → Z`, the descent of the `G`-invariant map `f ∘ φ` factors through the map
of orbit spaces induced by `φ`. -/]
theorem orbitRelQuotientLift_comp_orbitRelQuotientMap {Z : Type*} (φ : X →ₑ[σ] Y)
    {f : Y → Z} (hf : ∀ (h : H) (y : Y), f (h • y) = f y) :
    MulAction.orbitRelQuotientLift f hf ∘ orbitRelQuotientMap φ =
      MulAction.orbitRelQuotientLift (f ∘ φ) fun g x ↦ by
        simp only [Function.comp_apply, map_smulₛₗ, hf] := by
  ext q
  induction q using Quotient.inductionOn with
  | h x => simp

end MulActionHom

namespace SubMulAction

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} (S : SubMulAction H X)

/-- **The orbit map of an invariant subset.** For a subgroup `H` of `G` and an `H`-invariant
subset `S` of `X`, the map sending the `H`-orbit of a point of `S` to its `G`-orbit in `X`. -/
@[to_additive /-- **The orbit map of an invariant subset.** For a subgroup `H` of `G` and an
`H`-invariant subset `S` of `X`, the map sending the `H`-orbit of a point of `S` to its `G`-orbit
in `X`. -/]
def orbitRelQuotientMap : orbitRel.Quotient H S → orbitRel.Quotient G X :=
  MulActionHom.orbitRelQuotientMap (σ := H.subtype) ⟨Subtype.val, fun _ _ ↦ rfl⟩

/-- The orbit map of an invariant subset sends the `H`-orbit of `s` to the `G`-orbit of `s`. -/
@[to_additive (attr := simp) /-- The orbit map of an invariant subset sends the `H`-orbit of `s`
to the `G`-orbit of `s`. -/]
theorem orbitRelQuotientMap_mk (s : S) :
    S.orbitRelQuotientMap (Quotient.mk (orbitRel H S) s) =
      Quotient.mk (orbitRel G X) (s : X) :=
  MulActionHom.orbitRelQuotientMap_mk _ s

/-- The orbit map of an invariant subset composed with the orbit projection of `S` is the orbit
projection of `X` restricted to `S`. -/
@[to_additive (attr := simp) /-- The orbit map of an invariant subset composed with the orbit
projection of `S` is the orbit projection of `X` restricted to `S`. -/]
theorem orbitRelQuotientMap_comp_mk :
    S.orbitRelQuotientMap ∘ Quotient.mk (orbitRel H S) =
      Quotient.mk (orbitRel G X) ∘ Subtype.val :=
  MulActionHom.orbitRelQuotientMap_comp_mk _

/-- The image of the orbit map of an invariant subset consists of the orbits meeting it. -/
@[to_additive /-- The image of the orbit map of an invariant subset consists of the orbits meeting
it. -/]
theorem range_orbitRelQuotientMap :
    Set.range S.orbitRelQuotientMap = Quotient.mk (orbitRel G X) '' (S : Set X) := by
  rw [← Quotient.mk_surjective.range_comp, orbitRelQuotientMap_comp_mk, Set.range_comp,
    Subtype.range_coe]

/-- **Orbit maps of slices are injective.** If every element of `G` carrying a point of `S` into
`S` lies in `H`, then two points of `S` in the same `G`-orbit lie in the same `H`-orbit. -/
@[to_additive /-- **Orbit maps of slices are injective.** If every element of `G` carrying a point
of `S` into `S` lies in `H`, then two points of `S` in the same `G`-orbit lie in the same
`H`-orbit. -/]
theorem orbitRelQuotientMap_injective
    (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) :
    Function.Injective S.orbitRelQuotientMap := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with | h s =>
  induction q₂ using Quotient.inductionOn with | h t =>
  rw [orbitRelQuotientMap_mk, orbitRelQuotientMap_mk] at h
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
  have hgS : g ∈ H := hS g t t.property (hg ▸ s.property)
  exact Quotient.sound (orbitRel_apply.mpr
    (mem_orbit_subMul_iff.mpr ⟨⟨g, hgS⟩, hg⟩))

/-- **Orbit relations on slices.** If every element of `G` carrying a point of `S` into `S` lies in
`H`, then two points of `S` lie in the same `H`-orbit exactly when they lie in the same
`G`-orbit. -/
theorem orbitRel_iff (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H) {s t : S} :
    orbitRel H S s t ↔ orbitRel G X s t := by
  rw [← Quotient.eq, ← Quotient.eq, ← orbitRelQuotientMap_mk, ← orbitRelQuotientMap_mk,
    (S.orbitRelQuotientMap_injective hS).eq_iff]

/-- **Orbit classes in an invariant subset.** Two points of an `H`-invariant subset `S` have the
same `H`-orbit class exactly when an element of `H` carries the first to the second in `X`. -/
@[to_additive /-- **Orbit classes in an invariant subset.** Two points of an `H`-invariant subset
`S` have the same `H`-orbit class exactly when an element of `H` carries the first to the second
in `X`. -/]
theorem quotientMk_eq_quotientMk_iff_exists_mem_smul_eq {s t : S} :
    Quotient.mk (orbitRel H S) s = Quotient.mk (orbitRel H S) t ↔
      ∃ h ∈ H, h • (s : X) = t := by
  rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  simp only [Subtype.exists, Subtype.ext_iff, val_smul, Subgroup.mk_smul, exists_prop]

variable {S} {T : SubMulAction G X}

variable (S) in
/-- **The inclusion into a larger invariant set.** For an `H`-invariant subset `S` of `X`
contained in a `G`-invariant subset `T`, the inclusion `S → T`, equivariant along the inclusion
`H → G`. -/
@[to_additive /-- **The inclusion into a larger invariant set.** For an `H`-invariant
subset `S` of `X` contained in a `G`-invariant subset `T`, the inclusion `S → T`, equivariant along
the inclusion `H → G`. -/]
def inclusionOfSubset (hST : (S : Set X) ⊆ T) : S →ₑ[H.subtype] T where
  toFun s := ⟨s, hST s.property⟩
  map_smul' _ _ := rfl

/-- The inclusion `S → T` sends `s` to the same point, regarded as a point of `T`. -/
@[to_additive (attr := simp) /-- The inclusion `S → T` sends `s` to the same point, regarded as a
point of `T`. -/]
theorem inclusionOfSubset_apply (hST : (S : Set X) ⊆ T) (s : S) :
    S.inclusionOfSubset hST s = ⟨s, hST s.property⟩ :=
  (rfl)

/-- The inclusion `S → T` does not change the underlying point. -/
@[to_additive /-- The inclusion `S → T` does not change the underlying point. -/]
theorem coe_inclusionOfSubset_apply (hST : (S : Set X) ⊆ T) (s : S) :
    (S.inclusionOfSubset hST s : X) = s :=
  (rfl)

/-- The map `S / H → T / G` induced by the inclusion, followed by the map `T / G → X / G`, is the
orbit map `S / H → X / G` of `S`. -/
@[to_additive /-- The map `S / H → T / G` induced by the inclusion, followed by the map
`T / G → X / G`, is the orbit map `S / H → X / G` of `S`. -/]
theorem orbitRelQuotientMap_subtype_comp_orbitRelQuotientMap_inclusionOfSubset
    (hST : (S : Set X) ⊆ T) :
    T.subtype.orbitRelQuotientMap ∘ (S.inclusionOfSubset hST).orbitRelQuotientMap =
      S.orbitRelQuotientMap := by
  ext q
  induction q using Quotient.inductionOn with
  | h s =>
    rw [Function.comp_apply, MulActionHom.orbitRelQuotientMap_mk,
      MulActionHom.orbitRelQuotientMap_mk, orbitRelQuotientMap_mk, inclusionOfSubset_apply]
    rfl

end SubMulAction

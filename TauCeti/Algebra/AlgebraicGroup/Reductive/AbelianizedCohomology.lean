/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.ZExtension
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Butterfly
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.TwoTermComplex
import TauCeti.Algebra.AlgebraicGroup.Derived.Image

/-!
# Abelianized Galois cohomology of a reductive group

Let `G` be a connected reductive group over a field `k`, and let `G_sc → G` be the simply connected
cover of its derived subgroup. Borovoi and Labesse define the **abelianized Galois cohomology**
`Hⁱ_ab(k, G)` for `i = 0, 1` as the cohomology of the crossed module `G_sc(kˢ) → G(kˢ)`. These are
abelian groups, and they receive maps `ab⁰ : G(k) → H⁰_ab(k, G)` and
`ab¹ : H¹(k, G) → H¹_ab(k, G)`.

This file constructs them from a z-extension `1 → Z → Gt → G → 1` (`TauCeti.IsZExtension`). The
derived subgroup `Gt_der` is simply connected, and it covers the derived subgroup of `G`, so
`Gt_der → G` is the crossed module in question. Over a separably closed field the two extensions
`1 → Z → Gt → G → 1` and `1 → Gt_der → Gt → Gt^ab → 1` form a flippable butterfly
(`TauCeti.CrossedModule.IsFlippableButterfly`). This gives

* the action of `G` on `Gt_der`, and the symmetric braiding `(π x, π y) ↦ x y x⁻¹ y⁻¹` of
  `Gt_der → G`, which makes `H¹_ab` an abelian group;
* isomorphisms from `Hⁱ_ab` to the cohomology of the complex `Z → Gt^ab` of commutative groups.

The group `Gt_der` is smooth in every characteristic, so points over a separable closure suffice and
the characteristic of `k` is arbitrary. The construction uses a chosen z-extension; that
the result does not depend on it is not proved here.

## Main definitions

* `TauCeti.IsZExtension.crossedModule`: the crossed module `Gt_der(L) → G(L)`, for a separably
  closed field `L` over `k`.
* `TauCeti.IsZExtension.abelianComplex`: the complex `Z(L) → Gt^ab(L)`.
* `TauCeti.IsZExtension.AbelianizedH0`, `TauCeti.IsZExtension.AbelianizedH1`: the abelian groups
  `H⁰_ab(k, G)` and `H¹_ab(k, G)`.
* `TauCeti.IsZExtension.crossedModuleH0Equiv`, `TauCeti.IsZExtension.crossedModuleH1Equiv`,
  `TauCeti.IsZExtension.crossedModuleH1MulEquiv`: the isomorphisms with the cohomology of the
  crossed module `Gt_der → G` by which they are defined. The lemmas on crossed modules, including
  those on products of classes, apply through them.
* `TauCeti.IsZExtension.ab0`, `TauCeti.IsZExtension.ab1`: the abelianization maps.
* `TauCeti.IsZExtension.toDerivedH1`: the connecting map `H⁰_ab(k, G) → H¹(k, Gt_der)`.
* `TauCeti.IsZExtension.abelianizedH0Equiv`, `TauCeti.IsZExtension.abelianizedH1Equiv`: the
  isomorphisms with the cohomology of `Z → Gt^ab`.

## Main results

* `TauCeti.IsZExtension.crossedModuleH1Equiv_one`,
  `TauCeti.IsZExtension.map_continuousBoundary_crossedModule`: the identity of `H¹_ab` is the base
  point of the cohomology of the crossed module, and the boundary induces the map
  `H¹(k, Gt_der) → H¹(k, G)`.
* `TauCeti.IsZExtension.ab0_eq_one_iff`, `TauCeti.IsZExtension.toDerivedH1_eq_one_iff`,
  `TauCeti.IsZExtension.mem_range_toDerivedH1_iff`, `TauCeti.IsZExtension.ab1_eq_one_iff`: the
  sequence `Gt_der(k) → G(k) → H⁰_ab → H¹(k, Gt_der) → H¹(k, G) → H¹_ab` is exact.
* `TauCeti.IsZExtension.ab0EquivOfIsCocomm`, `TauCeti.IsZExtension.ab1EquivOfIsCocomm`: for a
  commutative group, such as a torus, `ab⁰` and `ab¹` are isomorphisms.
* `TauCeti.IsZExtension.abelianizedH0EquivOfSurjective`,
  `TauCeti.IsZExtension.abelianizedH1EquivOfSurjective`: if `Gt_der → G` is a closed immersion, for
  example if the derived subgroup of `G` is simply connected and `G` is taken as its own
  z-extension, then `Hⁱ_ab` is the cohomology of `G / G_der`.
* `TauCeti.IsZExtension.subsingleton_abelianizedH0_of_bijective`,
  `TauCeti.IsZExtension.subsingleton_abelianizedH1_of_bijective`: if `Gt_der → G` is an isomorphism,
  then `H⁰_ab` and `H¹_ab` are trivial.
  `TauCeti.IsZExtension.subsingleton_abelianizedH0_of_derivedDefiningIdeal_eq_bot` and
  `TauCeti.IsZExtension.subsingleton_abelianizedH1_of_derivedDefiningIdeal_eq_bot` are the case of a
  closed immersion into a group that is its own derived subgroup.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §1.6.
* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982),
  785–806, §1, for z-extensions.
* B. Noohi, *Group cohomology with coefficients in a crossed module*, J. Inst. Math. Jussieu 10
  (2011), 359–404, for butterflies and the braiding.
-/

public section

open CategoryTheory

namespace TauCeti

universe u w

namespace IsZExtension

variable {k : Type u} [Field k] {G Gt : FiniteTypeCommHopfAlgCat.{u, u} k} {f : G ⟶ Gt}
  (h : IsZExtension f)

section Points

variable (L : Type w) [Field L] [Algebra k L] [IsSepClosed L]

/-- **The flippable butterfly of a z-extension.** Over a separably closed field, the sequences of
points `1 → Gt_der → Gt → Gt^ab → 1` and `1 → Z → Gt → G → 1` are exact, and the points of `Gt_der`
and of `Z` commute. In fact those of `Z` are central, by
`IsZExtension.range_map_kernelι_le_center`. -/
theorem isFlippableButterfly : CrossedModule.IsFlippableButterfly
    (GaloisPoints.map L Gt.derivedπ.hom).toMonoidHom
    (GaloisPoints.map L h.kernelι.hom).toMonoidHom
    (GaloisPoints.map L f.hom.hom).toMonoidHom
    (GaloisPoints.map L Gt.abelianizationι.hom).toMonoidHom := by
  have : Algebra.Smooth k h.kernelTorus.obj.obj :=
    (smoothCommHopfAlgProperty_iff _).1 (h.kernelTorus.property.smooth k _)
  have : Algebra.Smooth k Gt.derived.obj :=
    (derivedSimplyConnectedCommHopfAlgProperty_iff.1 h.derivedSimplyConnected).choose.smooth
  have hZ := h.isShortExact.isGroupExtension_galoisPoints L
  have hD := Gt.isShortExact_abelianizationι_derivedπ.isGroupExtension_galoisPoints L
  exact {
    injective_left := hD.isEmbedding.injective
    injective_right := hZ.isEmbedding.injective
    surjective_left := hZ.surjective
    surjective_right := hD.surjective
    mulExact_left := hD.mulExact
    mulExact_right := hZ.mulExact
    commute t z := Subgroup.mem_center_iff.1 (h.range_map_kernelι_le_center L ⟨z, rfl⟩) _ }

/-- The automorphisms of `L` over `k` act on the butterfly of a z-extension. -/
instance isEquivariant_isFlippableButterfly :
    (h.isFlippableButterfly L).IsEquivariant (L ≃ₐ[k] L) where
  map_smul_left := GaloisPoints.map_smul _
  map_smul_right := GaloisPoints.map_smul _
  proj_smul_left := GaloisPoints.map_smul _
  proj_smul_right := GaloisPoints.map_smul _

/-- **The crossed module `Gt_der(L) → G(L)`** of a z-extension, for a separably closed field `L`.
The image of `x ∈ Gt(L)` in `G(L)` acts on `Gt_der(L)` as conjugation by `x`. -/
noncomputable abbrev crossedModule :
    CrossedModule (GaloisPoints k Gt.derived.obj L) (GaloisPoints k G.obj L) :=
  (h.isFlippableButterfly L).crossedModule

/-- **The complex `Z(L) → Gt^ab(L)`** of a z-extension, as a crossed module, for a separably closed
field `L`. -/
noncomputable abbrev abelianComplex : CrossedModule (GaloisPoints k h.kernelTorus.obj.obj L)
    (GaloisPoints k Gt.abelianization.obj L) :=
  (h.isFlippableButterfly L).symm.crossedModule

end Points

/-- The boundary of the crossed module of a z-extension is given by the homomorphism of algebraic
groups `Gt_der → G`. -/
theorem crossedModule_boundary_apply (L : Type w) [Field L] [Algebra k L] [IsSepClosed L]
    (t : GaloisPoints k Gt.derived.obj L) :
    (h.crossedModule L).boundary t = GaloisPoints.map L h.derivedCover.hom t := by
  rw [_root_.CommHopfAlgCat.hom_comp, GaloisPoints.map_comp]
  exact CrossedModule.IsFlippableButterfly.crossedModule_boundary_apply _ t

/-- The boundary of the complex `Z → Gt^ab` is given by the homomorphism of algebraic groups
`Z → Gt → Gt^ab`. -/
theorem abelianComplex_boundary_apply (L : Type w) [Field L] [Algebra k L] [IsSepClosed L]
    (z : GaloisPoints k h.kernelTorus.obj.obj L) :
    (h.abelianComplex L).boundary z =
      GaloisPoints.map L (Gt.abelianizationι ≫ h.kernelι).hom z := by
  rw [_root_.CommHopfAlgCat.hom_comp, GaloisPoints.map_comp]
  exact CrossedModule.IsFlippableButterfly.crossedModule_boundary_apply _ z

/-- The group `Gt^ab` acts trivially on `Z` in the complex `Z → Gt^ab`. -/
@[simp]
theorem abelianComplex_act (L : Type w) [Field L] [Algebra k L] [IsSepClosed L] :
    (h.abelianComplex L).act = 1 :=
  (h.isFlippableButterfly L).symm_crossedModule_act_eq_one_of_range_le_center
    (h.range_map_kernelι_le_center L)

/-! ### The abelianized cohomology groups -/

/-- **The abelianized cohomology group `H⁰_ab(k, G)`**, computed with a z-extension of `G`: the
degree-zero Galois cohomology of the crossed module `Gt_der → G`. -/
def AbelianizedH0 : Type _ :=
  CrossedModule.H0 (AbsoluteGaloisGroup k) (h.crossedModule (SeparableClosure k))

/-- The group structure on `H⁰_ab` is that of the cohomology of a crossed module. It is commutative
because the crossed module is braided. -/
noncomputable instance : CommGroup h.AbelianizedH0 :=
  letI : CommGroup (CrossedModule.H0 (AbsoluteGaloisGroup k)
      (h.crossedModule (SeparableClosure k))) := CrossedModule.H0.commGroupOfBraiding
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  inferInstanceAs (CommGroup (CrossedModule.H0 (AbsoluteGaloisGroup k)
    (h.crossedModule (SeparableClosure k))))

/-- **The abelianized cohomology group `H¹_ab(k, G)`**, computed with a z-extension of `G`: the
degree-one Galois cohomology of the crossed module `Gt_der → G`. -/
def AbelianizedH1 : Type _ :=
  CrossedModule.H1 (AbsoluteGaloisGroup k) (h.crossedModule (SeparableClosure k))

/-- **The group `H⁰_ab` is the degree-zero cohomology of the crossed module `Gt_der → G`.** -/
noncomputable def crossedModuleH0Equiv : h.AbelianizedH0 ≃*
    CrossedModule.H0 (AbsoluteGaloisGroup k) (h.crossedModule (SeparableClosure k)) :=
  MulEquiv.refl _

/-- **The set underlying `H¹_ab` is the degree-one cohomology of the crossed module `Gt_der → G`.**
For the group structures see `crossedModuleH1MulEquiv`. -/
noncomputable def crossedModuleH1Equiv : h.AbelianizedH1 ≃
    CrossedModule.H1 (AbsoluteGaloisGroup k) (h.crossedModule (SeparableClosure k)) :=
  Equiv.refl _

/-- The group structure on `H¹_ab` is defined by the commutator braiding of the crossed module. -/
noncomputable instance : CommGroup h.AbelianizedH1 :=
  letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  h.crossedModuleH1Equiv.commGroup

/-- **The group `H¹_ab` is the degree-one cohomology of the crossed module `Gt_der → G`**, with the
group structure defined by the commutator braiding. -/
noncomputable def crossedModuleH1MulEquiv :
    letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
      ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
    h.AbelianizedH1 ≃*
      CrossedModule.H1 (AbsoluteGaloisGroup k) (h.crossedModule (SeparableClosure k)) :=
  letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  h.crossedModuleH1Equiv.mulEquiv

/-- The isomorphism `crossedModuleH1MulEquiv` is the bijection `crossedModuleH1Equiv`. -/
@[simp]
theorem crossedModuleH1MulEquiv_apply (x : h.AbelianizedH1) :
    letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
      ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
    h.crossedModuleH1MulEquiv x = h.crossedModuleH1Equiv x :=
  (rfl)

/-- The identity of `H¹_ab` corresponds to the base point of the cohomology of the crossed
module. -/
@[simp]
theorem crossedModuleH1Equiv_one : h.crossedModuleH1Equiv 1 = 1 :=
  let _ := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  (MulEquiv.map_one h.crossedModuleH1MulEquiv).trans <|
    (CrossedModule.H1.one_eq_mk_one _).trans CrossedModule.H1.mk_one

/-- On points over a separable closure, the boundary of the crossed module `Gt_der → G`, as a
continuous homomorphism, is the map of the homomorphism of algebraic groups `Gt_der → G`. -/
theorem continuousBoundary_crossedModule :
    (h.crossedModule (SeparableClosure k)).continuousBoundary =
      GaloisPoints.map (SeparableClosure k) h.derivedCover.hom :=
  ContinuousMonoidHom.ext fun t ↦ by
    rw [CrossedModule.continuousBoundary_apply, crossedModule_boundary_apply]

/-- On `H¹`, the boundary of the crossed module `Gt_der → G` is the map of the homomorphism of
algebraic groups `Gt_der → G`. -/
theorem map_continuousBoundary_crossedModule :
    NonabelianH1.map (ContinuousMonoidHom.id (AbsoluteGaloisGroup k))
        (h.crossedModule (SeparableClosure k)).continuousBoundary
        (h.crossedModule (SeparableClosure k)).continuousBoundary_smul =
      GaloisH1.map h.derivedCover.hom := by
  rw [GaloisH1.map_def]
  congr 1
  exact h.continuousBoundary_crossedModule

/-- **The abelianization map `ab⁰ : G(k) → H⁰_ab(k, G)`.** -/
noncomputable def ab0 : WithConv (G.obj →ₐ[k] k) →* h.AbelianizedH0 :=
  h.crossedModuleH0Equiv.symm.toMonoidHom.comp <|
    (CrossedModule.H0.ofFixedPoints (AbsoluteGaloisGroup k)
      (h.crossedModule (SeparableClosure k))).comp
        (GaloisPoints.fixedPointsEquiv k G.obj (SeparableClosure k)).toMonoidHom

/-- The map `ab⁰` sends a rational point to the class of the corresponding Galois-fixed point. -/
@[simp]
theorem crossedModuleH0Equiv_ab0 (x : WithConv (G.obj →ₐ[k] k)) :
    h.crossedModuleH0Equiv (h.ab0 x) = CrossedModule.H0.ofFixedPoints (AbsoluteGaloisGroup k)
      (h.crossedModule (SeparableClosure k)) (GaloisPoints.fixedPointsEquiv k _ _ x) :=
  h.crossedModuleH0Equiv.apply_symm_apply _

/-- **The abelianization map `ab¹ : H¹(k, G) → H¹_ab(k, G)`.** -/
noncomputable def ab1 (c : GaloisH1 k G.obj) : h.AbelianizedH1 :=
  h.crossedModuleH1Equiv.symm (CrossedModule.H1.ofH1 c)

/-- The map `ab¹` is the map from the cohomology of `G` to that of the crossed module. -/
@[simp]
theorem crossedModuleH1Equiv_ab1 (c : GaloisH1 k G.obj) :
    h.crossedModuleH1Equiv (h.ab1 c) = CrossedModule.H1.ofH1 c :=
  h.crossedModuleH1Equiv.apply_symm_apply _

/-- **The connecting map `H⁰_ab(k, G) → H¹(k, Gt_der)`.** -/
noncomputable def toDerivedH1 (x : h.AbelianizedH0) : GaloisH1 k Gt.derived.obj :=
  CrossedModule.H0.toH1 (h.crossedModuleH0Equiv x)

/-- The connecting map is that of the crossed module. -/
theorem toDerivedH1_apply (x : h.AbelianizedH0) :
    h.toDerivedH1 x = CrossedModule.H0.toH1 (h.crossedModuleH0Equiv x) :=
  (rfl)

/-- The connecting map preserves the base point. -/
@[simp]
theorem toDerivedH1_one : h.toDerivedH1 1 = 1 := by
  rw [toDerivedH1_apply, map_one, CrossedModule.H0.toH1_one]

/-- **Exactness at `G(k)`**: a rational point of `G` has trivial image in `H⁰_ab` exactly when it
lifts to a rational point of `Gt_der`. -/
theorem ab0_eq_one_iff {x : WithConv (G.obj →ₐ[k] k)} :
    h.ab0 x = 1 ↔ ∃ t, BialgHom.mapDomain h.derivedCover.hom t = x := by
  rw [← map_eq_one_iff _ h.crossedModuleH0Equiv.injective, crossedModuleH0Equiv_ab0,
    CrossedModule.H0.ofFixedPoints_eq_one_iff]
  have key (t : WithConv (Gt.derived.obj →ₐ[k] k)) :
      (h.crossedModule (SeparableClosure k)).boundary
          (GaloisPoints.fixedPointsEquiv k _ (SeparableClosure k) t) =
        GaloisPoints.fixedPointsEquiv k _ (SeparableClosure k) x ↔
      BialgHom.mapDomain h.derivedCover.hom t = x := by
    rw [crossedModule_boundary_apply, GaloisPoints.coe_fixedPointsEquiv,
      GaloisPoints.coe_fixedPointsEquiv, GaloisPoints.map_ofRational,
      (GaloisPoints.ofRational_injective k G.obj (SeparableClosure k)).eq_iff]
  refine ⟨fun ⟨t, ht, hx⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨_, Subtype.property _, (key t).2 ht⟩⟩
  obtain ⟨t, rfl⟩ : ∃ t', (GaloisPoints.fixedPointsEquiv k _ (SeparableClosure k) t' :
      GaloisPoints k Gt.derived.obj (SeparableClosure k)) = t :=
    ⟨(GaloisPoints.fixedPointsEquiv k _ _).symm ⟨t, ht⟩, by simp⟩
  exact ⟨t, (key t).1 hx⟩

/-- **Exactness at `H⁰_ab`**: a class of `H⁰_ab` has trivial image in `H¹(k, Gt_der)` exactly when
it is the image of a rational point of `G`. -/
theorem toDerivedH1_eq_one_iff {x : h.AbelianizedH0} :
    h.toDerivedH1 x = 1 ↔ x ∈ h.ab0.range := by
  rw [toDerivedH1_apply, CrossedModule.H0.toH1_eq_one_iff]
  refine (GaloisPoints.fixedPointsEquiv k G.obj (SeparableClosure k)).surjective.exists.trans
    (exists_congr fun y ↦ ?_)
  rw [← crossedModuleH0Equiv_ab0, EmbeddingLike.apply_eq_iff_eq]

/-- **Exactness at `H¹(k, Gt_der)`**: a class of `H¹(k, Gt_der)` comes from `H⁰_ab` exactly when its
image in `H¹(k, G)` is trivial. -/
theorem mem_range_toDerivedH1_iff {c : GaloisH1 k Gt.derived.obj} :
    c ∈ Set.range h.toDerivedH1 ↔ GaloisH1.map h.derivedCover.hom c = 1 := by
  have hcomp : h.toDerivedH1 = CrossedModule.H0.toH1 ∘ h.crossedModuleH0Equiv :=
    funext h.toDerivedH1_apply
  rw [hcomp, h.crossedModuleH0Equiv.surjective.range_comp, CrossedModule.H0.mem_range_toH1_iff,
    h.map_continuousBoundary_crossedModule]

/-- The map `ab¹` preserves the base point. -/
@[simp]
theorem ab1_one : h.ab1 1 = 1 :=
  h.crossedModuleH1Equiv.injective <| by
    rw [crossedModuleH1Equiv_ab1, crossedModuleH1Equiv_one, CrossedModule.H1.ofH1_one]

/-- **Exactness at `H¹(k, G)`**: a class of `H¹(k, G)` has trivial image in `H¹_ab` exactly when it
comes from `H¹(k, Gt_der)`. -/
theorem ab1_eq_one_iff {c : GaloisH1 k G.obj} :
    h.ab1 c = 1 ↔ c ∈ Set.range (GaloisH1.map h.derivedCover.hom) := by
  rw [← h.crossedModuleH1Equiv.injective.eq_iff, crossedModuleH1Equiv_ab1,
    crossedModuleH1Equiv_one, CrossedModule.H1.ofH1_eq_one_iff,
    h.map_continuousBoundary_crossedModule]

/-! ### Comparison with the complex `Z → Gt^ab` -/

/-- **The group `H⁰_ab(k, G)` is the cohomology of the complex `Z → Gt^ab`** of commutative
groups. -/
noncomputable def abelianizedH0Equiv : h.AbelianizedH0 ≃*
    CrossedModule.H0 (AbsoluteGaloisGroup k) (h.abelianComplex (SeparableClosure k)) :=
  h.crossedModuleH0Equiv.trans (h.isFlippableButterfly (SeparableClosure k)).h0Equiv

/-- The isomorphism `abelianizedH0Equiv` is that of the butterfly of the z-extension. -/
theorem abelianizedH0Equiv_apply (x : h.AbelianizedH0) :
    h.abelianizedH0Equiv x =
      (h.isFlippableButterfly (SeparableClosure k)).h0Equiv (h.crossedModuleH0Equiv x) :=
  (rfl)

/-- On the image of a rational point `x` of `Gt`, the isomorphism `abelianizedH0Equiv` is given by
the image of `x` in `Gt^ab`. The image of `x` in `G` is `BialgHom.mapDomain f.hom.hom x`, written
here in the form to which `simp` reduces it. Every rational point of `G` comes from `Gt`, by
`IsZExtension.mapDomain_surjective`. -/
@[simp]
theorem abelianizedH0Equiv_ab0 (x : WithConv (Gt.obj →ₐ[k] k)) :
    h.abelianizedH0Equiv
        (h.ab0 (WithConv.toConv (x.ofConv.comp (f.hom.hom : G.obj →ₐ[k] Gt.obj)))) =
      CrossedModule.H0.ofFixedPoints (AbsoluteGaloisGroup k) (h.abelianComplex (SeparableClosure k))
        (GaloisPoints.fixedPointsEquiv k _ _ (BialgHom.mapDomain Gt.abelianizationι.hom x)) := by
  rw [← BialgHom.mapDomain_apply, abelianizedH0Equiv_apply, crossedModuleH0Equiv_ab0]
  exact (h.isFlippableButterfly (SeparableClosure k)).h0Equiv_ofFixedPoints
    (GaloisPoints.fixedPointsEquiv k _ _ x) (by simp) (by simp)

/-- **The group `H¹_ab(k, G)` is the cohomology of the complex `Z → Gt^ab`** of commutative
groups. -/
noncomputable def abelianizedH1Equiv :
    letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
      (CrossedModule.Braiding.trivial (h.abelianComplex_act (SeparableClosure k)))
    h.AbelianizedH1 ≃*
      CrossedModule.H1 (AbsoluteGaloisGroup k) (h.abelianComplex (SeparableClosure k)) :=
  letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    (CrossedModule.Braiding.trivial (h.abelianComplex_act (SeparableClosure k)))
  letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  h.crossedModuleH1MulEquiv.trans
    ((h.isFlippableButterfly (SeparableClosure k)).h1MulEquiv (h.range_map_kernelι_le_center _))

/-- The isomorphism `abelianizedH1Equiv` is the bijection of the butterfly of the z-extension. -/
theorem abelianizedH1Equiv_apply (x : h.AbelianizedH1) :
    h.abelianizedH1Equiv x =
      (h.isFlippableButterfly (SeparableClosure k)).h1Equiv (h.crossedModuleH1Equiv x) :=
  CrossedModule.IsFlippableButterfly.h1MulEquiv_apply _ _ _

/-- On the image of a class `c` of `H¹(k, Gt)`, the isomorphism `abelianizedH1Equiv` is given by the
image of `c` in `H¹(k, Gt^ab)`. -/
@[simp]
theorem abelianizedH1Equiv_ab1 (c : GaloisH1 k Gt.obj) :
    h.abelianizedH1Equiv (h.ab1 (GaloisH1.map f.hom.hom c)) =
      CrossedModule.H1.ofH1 (GaloisH1.map Gt.abelianizationι.hom c) := by
  rw [abelianizedH1Equiv_apply, crossedModuleH1Equiv_ab1, GaloisH1.map_def, GaloisH1.map_def]
  -- On points, `GaloisPoints.map` is the underlying homomorphism with its continuity.
  exact (h.isFlippableButterfly (SeparableClosure k)).h1Equiv_ofH1 c

section SimplyConnected

/-! ### Groups with simply connected derived subgroup -/

/-- **If `Gt_der → G` is a closed immersion, then `1 → Gt_der → G → G^ab → 1` is exact on points**
over a separable closure, and its first map is the boundary of the crossed module `Gt_der → G`. -/
theorem isGroupExtension_continuousBoundary (hs : Function.Surjective h.derivedCover.hom) :
    NonabelianH1.IsGroupExtension (AbsoluteGaloisGroup k)
      (h.crossedModule (SeparableClosure k)).continuousBoundary
      (GaloisPoints.map (SeparableClosure k) G.abelianizationι.hom) := by
  have : Algebra.Smooth k Gt.derived.obj :=
    (derivedSimplyConnectedCommHopfAlgProperty_iff.1 h.derivedSimplyConnected).choose.smooth
  have hE := f.hom.isShortExact_abelianizationι_comp_mkQuotient h.faithfullyFlat.injective hs
  rw [h.continuousBoundary_crossedModule]
  exact hE.isGroupExtension_galoisPoints _

/-- **If `Gt_der → G` is a closed immersion, then `H⁰_ab` is the group of rational points of
`G / G_der`.** The hypothesis says that `Gt_der` is the derived subgroup of `G`. It holds when
`G` is its own z-extension, because the derived subgroup of `G` is closed in `G`. -/
noncomputable def abelianizedH0EquivOfSurjective (hs : Function.Surjective h.derivedCover.hom) :
    h.AbelianizedH0 ≃* WithConv (G.abelianization.obj →ₐ[k] k) :=
  h.crossedModuleH0Equiv.trans <|
    (CrossedModule.H0.mulEquivOfIsGroupExtension (h.isGroupExtension_continuousBoundary hs)).trans
      (GaloisPoints.fixedPointsEquiv k G.abelianization.obj (SeparableClosure k)).symm

/-- The Galois-fixed point of `G / G_der` that corresponds to a class of `H⁰_ab` is its image under
the isomorphism for the crossed module of a normal subgroup. -/
@[simp]
theorem fixedPointsEquiv_abelianizedH0EquivOfSurjective
    (hs : Function.Surjective h.derivedCover.hom) (x : h.AbelianizedH0) :
    GaloisPoints.fixedPointsEquiv k _ (SeparableClosure k) (h.abelianizedH0EquivOfSurjective hs x) =
      CrossedModule.H0.mulEquivOfIsGroupExtension (h.isGroupExtension_continuousBoundary hs)
        (h.crossedModuleH0Equiv x) :=
  MulEquiv.apply_symm_apply _ _

/-- The isomorphism `abelianizedH0EquivOfSurjective` carries the abelianization map to the
projection `G(k) → (G / G_der)(k)`. -/
@[simp]
theorem abelianizedH0EquivOfSurjective_ab0 (hs : Function.Surjective h.derivedCover.hom)
    (x : WithConv (G.obj →ₐ[k] k)) :
    h.abelianizedH0EquivOfSurjective hs (h.ab0 x) =
      BialgHom.mapDomain G.abelianizationι.hom x := by
  refine (GaloisPoints.fixedPointsEquiv k _ (SeparableClosure k)).injective (Subtype.ext ?_)
  rw [fixedPointsEquiv_abelianizedH0EquivOfSurjective, crossedModuleH0Equiv_ab0]
  simp [CrossedModule.H0.ofFixedPoints_apply]

/-- **If `Gt_der → G` is a closed immersion, then `H¹_ab` is the Galois cohomology of `G / G_der`.**
The hypothesis is that of `abelianizedH0EquivOfSurjective`. -/
noncomputable def abelianizedH1EquivOfSurjective (hs : Function.Surjective h.derivedCover.hom) :
    h.AbelianizedH1 ≃* GaloisH1 k G.abelianization.obj :=
  have hE := h.isGroupExtension_continuousBoundary hs
  letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  h.crossedModuleH1MulEquiv.trans <| CrossedModule.H1.mulEquivOfIsGroupExtension _ hE
    ⟨_, continuous_of_discreteTopology, Function.rightInverse_surjInv hE.surjective⟩

/-- The isomorphism `abelianizedH1EquivOfSurjective` is the map from the cohomology of the crossed
module `Gt_der → G` to that of `G / G_der`. -/
theorem abelianizedH1EquivOfSurjective_apply (hs : Function.Surjective h.derivedCover.hom)
    (x : h.AbelianizedH1) :
    h.abelianizedH1EquivOfSurjective hs x =
      CrossedModule.H1.toNonabelianH1 (GaloisPoints.map (SeparableClosure k) G.abelianizationι.hom)
        (h.isGroupExtension_continuousBoundary hs).map_smul_right
        (h.isGroupExtension_continuousBoundary hs).mulExact.apply_boundary_eq_one
        (h.crossedModuleH1Equiv x) :=
  CrossedModule.H1.mulEquivOfIsGroupExtension_apply _ _ _ _

/-- The isomorphism `abelianizedH1EquivOfSurjective` carries the abelianization map to the map
`H¹(k, G) → H¹(k, G / G_der)`. -/
@[simp]
theorem abelianizedH1EquivOfSurjective_ab1 (hs : Function.Surjective h.derivedCover.hom)
    (c : GaloisH1 k G.obj) :
    h.abelianizedH1EquivOfSurjective hs (h.ab1 c) = GaloisH1.map G.abelianizationι.hom c := by
  rw [abelianizedH1EquivOfSurjective_apply, crossedModuleH1Equiv_ab1, GaloisH1.map_def]
  exact CrossedModule.H1.toNonabelianH1_ofH1 c

/-! ### Simply connected groups -/

include h in
/-- If `Gt_der → G` is an isomorphism, then it is bijective on points. -/
private theorem crossedModule_boundary_bijective (hb : Function.Bijective h.derivedCover.hom)
    (L : Type w) [Field L] [Algebra k L] [IsSepClosed L] :
    Function.Bijective (h.crossedModule L).boundary := by
  rw [funext (h.crossedModule_boundary_apply L)]
  exact GaloisPoints.map_bijective_of_bijective hb

/-- **If `Gt_der → G` is an isomorphism, then `H⁰_ab` is trivial.** The hypothesis says that `G` is
its own derived subgroup and is simply connected. -/
theorem subsingleton_abelianizedH0_of_bijective (hb : Function.Bijective h.derivedCover.hom) :
    Subsingleton h.AbelianizedH0 :=
  have := CrossedModule.H0.subsingleton_of_bijective (G := AbsoluteGaloisGroup k)
    (h.crossedModule_boundary_bijective hb (SeparableClosure k))
  h.crossedModuleH0Equiv.injective.subsingleton

/-- **If `Gt_der → G` is an isomorphism, then `H¹_ab` is trivial.** The hypothesis says that `G` is
its own derived subgroup and is simply connected. -/
theorem subsingleton_abelianizedH1_of_bijective (hb : Function.Bijective h.derivedCover.hom) :
    Subsingleton h.AbelianizedH1 :=
  have := CrossedModule.H1.subsingleton_of_bijective (G := AbsoluteGaloisGroup k)
    (h.crossedModule_boundary_bijective hb (SeparableClosure k))
  h.crossedModuleH1Equiv.injective.subsingleton

/-- **If `Gt_der → G` is a closed immersion and `G` is its own derived subgroup, then `H⁰_ab` is
trivial.** In characteristic zero this covers all simply connected semisimple groups, taken as their
own z-extensions. -/
theorem subsingleton_abelianizedH0_of_derivedDefiningIdeal_eq_bot
    (hs : Function.Surjective h.derivedCover.hom)
    (hG : CommHopfAlgCat.derivedDefiningIdeal (R := k) G.obj = ⊥) : Subsingleton h.AbelianizedH0 :=
  h.subsingleton_abelianizedH0_of_bijective
    ⟨CommHopfAlgCat.comp_mkQuotient_derivedDefiningIdeal_injective hG _ h.faithfullyFlat.injective,
      hs⟩

/-- **If `Gt_der → G` is a closed immersion and `G` is its own derived subgroup, then `H¹_ab` is
trivial.** In characteristic zero this covers all simply connected semisimple groups, taken as their
own z-extensions. -/
theorem subsingleton_abelianizedH1_of_derivedDefiningIdeal_eq_bot
    (hs : Function.Surjective h.derivedCover.hom)
    (hG : CommHopfAlgCat.derivedDefiningIdeal (R := k) G.obj = ⊥) : Subsingleton h.AbelianizedH1 :=
  h.subsingleton_abelianizedH1_of_bijective
    ⟨CommHopfAlgCat.comp_mkQuotient_derivedDefiningIdeal_injective hG _ h.faithfullyFlat.injective,
      hs⟩

end SimplyConnected

section Commutative

/-! ### Commutative groups -/

/-- **For a commutative group, for example a torus, `ab⁰` is an isomorphism.** -/
noncomputable def ab0EquivOfIsCocomm [Coalgebra.IsCocomm k G.obj] :
    WithConv (G.obj →ₐ[k] k) ≃* h.AbelianizedH0 :=
  haveI := h.subsingleton_galoisPoints_derived_of_isCocomm (SeparableClosure k)
  (GaloisPoints.fixedPointsEquiv k G.obj (SeparableClosure k)).trans <|
    CrossedModule.H0.fixedPointsMulEquiv.trans h.crossedModuleH0Equiv.symm

/-- The isomorphism `ab0EquivOfIsCocomm` is the map `ab⁰`. -/
@[simp]
theorem ab0EquivOfIsCocomm_apply [Coalgebra.IsCocomm k G.obj] (x : WithConv (G.obj →ₐ[k] k)) :
    h.ab0EquivOfIsCocomm x = h.ab0 x := by
  have := h.subsingleton_galoisPoints_derived_of_isCocomm (SeparableClosure k)
  apply h.crossedModuleH0Equiv.injective
  rw [crossedModuleH0Equiv_ab0]
  simp [ab0EquivOfIsCocomm]

/-- **For a commutative group, for example a torus, `ab¹` is an isomorphism** for the usual group
structure on `H¹(k, G)`. -/
noncomputable def ab1EquivOfIsCocomm [Coalgebra.IsCocomm k G.obj] :
    GaloisH1 k G.obj ≃* h.AbelianizedH1 :=
  haveI := h.subsingleton_galoisPoints_derived_of_isCocomm (SeparableClosure k)
  letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  (CrossedModule.H1.ofH1MulEquiv _).trans h.crossedModuleH1MulEquiv.symm

/-- The isomorphism `ab1EquivOfIsCocomm` is the map `ab¹`. -/
@[simp]
theorem ab1EquivOfIsCocomm_apply [Coalgebra.IsCocomm k G.obj] (c : GaloisH1 k G.obj) :
    h.ab1EquivOfIsCocomm c = h.ab1 c := by
  have := h.subsingleton_galoisPoints_derived_of_isCocomm (SeparableClosure k)
  let _ := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_map_kernelι_le_center _))
  apply h.crossedModuleH1Equiv.injective
  rw [crossedModuleH1Equiv_ab1, ← crossedModuleH1MulEquiv_apply]
  simp [ab1EquivOfIsCocomm]

end Commutative

end IsZExtension

end TauCeti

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
* `TauCeti.IsZExtension.ab0`, `TauCeti.IsZExtension.ab1`: the abelianization maps.
* `TauCeti.IsZExtension.toDerivedH1`: the connecting map `H⁰_ab(k, G) → H¹(k, Gt_der)`.
* `TauCeti.IsZExtension.abelianizedH0Equiv`, `TauCeti.IsZExtension.abelianizedH1Equiv`: the
  isomorphisms with the cohomology of `Z → Gt^ab`.

## Main results

* `TauCeti.IsZExtension.abelianizedH1_one_eq`,
  `TauCeti.IsZExtension.map_continuousBoundary_crossedModule`: the identity of `H¹_ab` is the base
  point of the cohomology of the crossed module, and the boundary induces the map
  `H¹(k, Gt_der) → H¹(k, G)`. With them the lemmas on crossed modules apply to `H¹_ab`.
* `TauCeti.IsZExtension.ab0_eq_one_iff`, `TauCeti.IsZExtension.toDerivedH1_eq_one_iff`,
  `TauCeti.IsZExtension.mem_range_toDerivedH1_iff`, `TauCeti.IsZExtension.ab1_eq_one_iff`: the
  sequence `Gt_der(k) → G(k) → H⁰_ab → H¹(k, Gt_der) → H¹(k, G) → H¹_ab` is exact.
* `TauCeti.IsZExtension.ab0EquivOfIsCocomm`, `TauCeti.IsZExtension.ab1EquivOfIsCocomm`: for a
  commutative group, such as a torus, `ab⁰` and `ab¹` are isomorphisms.
* `TauCeti.IsZExtension.abelianizedH0EquivOfId`, `TauCeti.IsZExtension.abelianizedH1EquivOfId`: if
  the derived subgroup of `G` is simply connected and `G` is taken as its own z-extension, then
  `Hⁱ_ab` is the cohomology of `G / G_der`.
* `TauCeti.IsZExtension.subsingleton_abelianizedH0`,
  `TauCeti.IsZExtension.subsingleton_abelianizedH1`: if `Gt_der → G` is an isomorphism, then `H⁰_ab`
  and `H¹_ab` are trivial. `TauCeti.IsZExtension.subsingleton_abelianizedH0_of_id` and
  `TauCeti.IsZExtension.subsingleton_abelianizedH1_of_id` are the case where `G` is its own
  z-extension and its own derived subgroup.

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
and of `Z` commute. In fact those of `Z` are central, by `IsZExtension.range_kernel_le_center`. -/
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
    commute t z := Subgroup.mem_center_iff.1 (h.range_kernel_le_center L ⟨z, rfl⟩) _ }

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
  (h.isFlippableButterfly L).symm_crossedModule_act_eq_one (h.range_kernel_le_center L)

/-! ### The abelianized cohomology groups -/

-- Exposed so that importing modules can apply the lemmas on the cohomology of crossed modules.
/-- **The abelianized cohomology group `H⁰_ab(k, G)`**, computed with a z-extension of `G`: the
degree-zero Galois cohomology of the crossed module `Gt_der → G`. -/
@[expose] def AbelianizedH0 : Type _ :=
  CrossedModule.H0 (AbsoluteGaloisGroup k) (h.crossedModule (SeparableClosure k))

/-- The group structure on `H⁰_ab` is that of the cohomology of a crossed module. It is commutative
because the crossed module is braided. -/
noncomputable instance : CommGroup h.AbelianizedH0 :=
  CrossedModule.H0.commGroupOfBraiding
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_kernel_le_center _))

-- Exposed for the same reason as `AbelianizedH0`.
/-- **The abelianized cohomology group `H¹_ab(k, G)`**, computed with a z-extension of `G`: the
degree-one Galois cohomology of the crossed module `Gt_der → G`. -/
@[expose] def AbelianizedH1 : Type _ :=
  CrossedModule.H1 (AbsoluteGaloisGroup k) (h.crossedModule (SeparableClosure k))

/-- The group structure on `H¹_ab` is defined by the commutator braiding of the crossed module. -/
noncomputable instance : CommGroup h.AbelianizedH1 :=
  CrossedModule.H1.commGroupOfBraiding
    ((h.isFlippableButterfly (SeparableClosure k)).braiding (h.range_kernel_le_center _))

/-- The identity of `H¹_ab` is the base point of the cohomology of the crossed module. -/
theorem abelianizedH1_one_eq : (1 : h.AbelianizedH1) = (1 : CrossedModule.H1 (AbsoluteGaloisGroup k)
    (h.crossedModule (SeparableClosure k))) :=
  (CrossedModule.H1.one_eq_mk_one _).trans CrossedModule.H1.mk_one

/-- On `H¹`, the boundary of the crossed module `Gt_der → G` is the map of the homomorphism of
algebraic groups `Gt_der → G`. -/
theorem map_continuousBoundary_crossedModule :
    NonabelianH1.map (ContinuousMonoidHom.id (AbsoluteGaloisGroup k))
        (h.crossedModule (SeparableClosure k)).continuousBoundary
        (h.crossedModule (SeparableClosure k)).continuousBoundary_smul =
      GaloisH1.map h.derivedCover.hom := by
  have hb : (h.crossedModule (SeparableClosure k)).continuousBoundary =
      GaloisPoints.map _ h.derivedCover.hom :=
    ContinuousMonoidHom.ext fun t ↦ by
      rw [CrossedModule.continuousBoundary_apply, crossedModule_boundary_apply]
  rw [GaloisH1.map_def]
  congr 1

/-- **The abelianization map `ab⁰ : G(k) → H⁰_ab(k, G)`.** -/
noncomputable def ab0 : WithConv (G.obj →ₐ[k] k) →* h.AbelianizedH0 :=
  (CrossedModule.H0.ofFixedPoints (AbsoluteGaloisGroup k)
    (h.crossedModule (SeparableClosure k))).comp
      (GaloisPoints.fixedPointsEquiv k G.obj (SeparableClosure k)).toMonoidHom

/-- The map `ab⁰` sends a rational point to the class of the corresponding Galois-fixed point. -/
theorem ab0_apply (x : WithConv (G.obj →ₐ[k] k)) :
    h.ab0 x = CrossedModule.H0.ofFixedPoints (AbsoluteGaloisGroup k)
      (h.crossedModule (SeparableClosure k)) (GaloisPoints.fixedPointsEquiv k _ _ x) :=
  (rfl)

/-- **The abelianization map `ab¹ : H¹(k, G) → H¹_ab(k, G)`.** -/
noncomputable def ab1 : GaloisH1 k G.obj → h.AbelianizedH1 :=
  CrossedModule.H1.ofH1

/-- The map `ab¹` is the map from the cohomology of `G` to that of the crossed module. -/
theorem ab1_apply (c : GaloisH1 k G.obj) : h.ab1 c = CrossedModule.H1.ofH1 c :=
  (rfl)

/-- **The connecting map `H⁰_ab(k, G) → H¹(k, Gt_der)`.** -/
noncomputable def toDerivedH1 : h.AbelianizedH0 → GaloisH1 k Gt.derived.obj :=
  CrossedModule.H0.toH1

/-- The connecting map is that of the crossed module. -/
theorem toDerivedH1_apply (x : h.AbelianizedH0) : h.toDerivedH1 x = CrossedModule.H0.toH1 x :=
  (rfl)

/-- The connecting map preserves the base point. -/
@[simp]
theorem toDerivedH1_one : h.toDerivedH1 1 = 1 :=
  CrossedModule.H0.toH1_one

/-- **Exactness at `G(k)`**: a rational point of `G` has trivial image in `H⁰_ab` exactly when it
lifts to a rational point of `Gt_der`. -/
theorem ab0_eq_one_iff {x : WithConv (G.obj →ₐ[k] k)} :
    h.ab0 x = 1 ↔ ∃ t, BialgHom.mapDomain h.derivedCover.hom t = x := by
  refine CrossedModule.H0.ofFixedPoints_eq_one_iff.trans ?_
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
  refine CrossedModule.H0.toH1_eq_one_iff.trans ?_
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(GaloisPoints.fixedPointsEquiv k _ _).symm y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨_, hy⟩⟩
  rw [← hy, ab0_apply, MulEquiv.apply_symm_apply]

/-- **Exactness at `H¹(k, Gt_der)`**: a class of `H¹(k, Gt_der)` comes from `H⁰_ab` exactly when its
image in `H¹(k, G)` is trivial. -/
theorem mem_range_toDerivedH1_iff {c : GaloisH1 k Gt.derived.obj} :
    c ∈ Set.range h.toDerivedH1 ↔ GaloisH1.map h.derivedCover.hom c = 1 := by
  rw [← h.map_continuousBoundary_crossedModule]
  exact CrossedModule.H0.mem_range_toH1_iff

/-- The map `ab¹` preserves the base point. -/
@[simp]
theorem ab1_one : h.ab1 1 = 1 :=
  CrossedModule.H1.ofH1_one.trans h.abelianizedH1_one_eq.symm

/-- **Exactness at `H¹(k, G)`**: a class of `H¹(k, G)` has trivial image in `H¹_ab` exactly when it
comes from `H¹(k, Gt_der)`. -/
theorem ab1_eq_one_iff {c : GaloisH1 k G.obj} :
    h.ab1 c = 1 ↔ c ∈ Set.range (GaloisH1.map h.derivedCover.hom) := by
  rw [← h.map_continuousBoundary_crossedModule, h.abelianizedH1_one_eq]
  exact CrossedModule.H1.ofH1_eq_one_iff

/-! ### Comparison with the complex `Z → Gt^ab` -/

/-- **The group `H⁰_ab(k, G)` is the cohomology of the complex `Z → Gt^ab`** of commutative
groups. -/
noncomputable def abelianizedH0Equiv : h.AbelianizedH0 ≃*
    CrossedModule.H0 (AbsoluteGaloisGroup k) (h.abelianComplex (SeparableClosure k)) :=
  (h.isFlippableButterfly (SeparableClosure k)).h0Equiv

/-- The isomorphism `abelianizedH0Equiv` is that of the butterfly of the z-extension. -/
theorem abelianizedH0Equiv_apply (x : h.AbelianizedH0) :
    h.abelianizedH0Equiv x = (h.isFlippableButterfly (SeparableClosure k)).h0Equiv x :=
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
  rw [← BialgHom.mapDomain_apply]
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
  { (h.isFlippableButterfly (SeparableClosure k)).h1Equiv with
    map_mul' := (h.isFlippableButterfly (SeparableClosure k)).h1Equiv_mul
      (h.range_kernel_le_center _) }

/-- The isomorphism `abelianizedH1Equiv` is the bijection of the butterfly of the z-extension. -/
theorem abelianizedH1Equiv_apply (x : h.AbelianizedH1) :
    h.abelianizedH1Equiv x = (h.isFlippableButterfly (SeparableClosure k)).h1Equiv x :=
  (rfl)

/-- On the image of a class `c` of `H¹(k, Gt)`, the isomorphism `abelianizedH1Equiv` is given by the
image of `c` in `H¹(k, Gt^ab)`. -/
@[simp]
theorem abelianizedH1Equiv_ab1 (c : GaloisH1 k Gt.obj) :
    h.abelianizedH1Equiv (h.ab1 (GaloisH1.map f.hom.hom c)) =
      CrossedModule.H1.ofH1 (GaloisH1.map Gt.abelianizationι.hom c) := by
  rw [GaloisH1.map_def, GaloisH1.map_def]
  exact (h.isFlippableButterfly (SeparableClosure k)).h1Equiv_ofH1 c

section SimplyConnected

/-! ### Simply connected groups -/

include h in
/-- If `Gt_der → G` is an isomorphism, then it is bijective on points. -/
private theorem crossedModule_boundary_bijective (hb : Function.Bijective h.derivedCover.hom)
    (L : Type w) [Field L] [Algebra k L] [IsSepClosed L] :
    Function.Bijective (h.crossedModule L).boundary := by
  rw [funext (h.crossedModule_boundary_apply L)]
  exact GaloisPoints.map_bijective hb

/-- **If `Gt_der → G` is an isomorphism, then `H⁰_ab` is trivial.** The hypothesis says that `G` is
its own derived subgroup and is simply connected. -/
theorem subsingleton_abelianizedH0 (hb : Function.Bijective h.derivedCover.hom) :
    Subsingleton h.AbelianizedH0 :=
  CrossedModule.H0.subsingleton_of_bijective (h.crossedModule_boundary_bijective hb _)

/-- **If `Gt_der → G` is an isomorphism, then `H¹_ab` is trivial.** The hypothesis says that `G` is
its own derived subgroup and is simply connected. -/
theorem subsingleton_abelianizedH1 (hb : Function.Bijective h.derivedCover.hom) :
    Subsingleton h.AbelianizedH1 :=
  CrossedModule.H1.subsingleton_of_bijective (h.crossedModule_boundary_bijective hb _)

end SimplyConnected

section Id

/-! ### Groups with simply connected derived subgroup -/

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} (h : IsZExtension (𝟙 H))

/-- The coordinate map of the identity of an affine group is surjective. -/
private theorem surjective_hom_id : Function.Surjective (𝟙 H : H ⟶ H).hom.hom := by
  rw [ObjectProperty.FullSubcategory.id_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.coe_id]
  exact Function.surjective_id

/-- The kernel of the identity, as a z-extension, has only one point over any value algebra. -/
private theorem subsingleton_kernel_points_id (L : Type w) [CommRing L] [Algebra k L] :
    Subsingleton (GaloisPoints k h.kernelTorus.obj.obj L) :=
  h.subsingleton_kernel_points surjective_hom_id L

/-- If `G` is its own derived subgroup, then `G_der → G` is an isomorphism. -/
private theorem derivedCover_bijective_of_id
    (hH : CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj = ⊥) :
    Function.Bijective h.derivedCover.hom := by
  refine ⟨CommHopfAlgCat.comp_mkQuotient_derivedDefiningIdeal_injective hH _
    h.faithfullyFlat.injective, ?_⟩
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (CommHopfAlgCat.mkQuotient_surjective _ _).comp surjective_hom_id

/-- **If `G_der` is simply connected, then `H⁰_ab` is the group of rational points of `G / G_der`**,
where `H⁰_ab` is computed with the identity of `G` as z-extension. -/
noncomputable def abelianizedH0EquivOfId :
    h.AbelianizedH0 ≃* WithConv (H.abelianization.obj →ₐ[k] k) :=
  haveI := h.subsingleton_kernel_points_id (SeparableClosure k)
  h.abelianizedH0Equiv.trans <| CrossedModule.H0.fixedPointsMulEquiv.symm.trans
    (GaloisPoints.fixedPointsEquiv k H.abelianization.obj (SeparableClosure k)).symm

/-- The isomorphism `abelianizedH0EquivOfId` is characterised by `abelianizedH0Equiv`: a class of
`H⁰_ab` corresponds in the cohomology of `Z → G / G_der`, with `Z` trivial, to the class of its
image in `(G / G_der)(k)`. -/
@[simp]
theorem ofFixedPoints_abelianizedH0EquivOfId (x : h.AbelianizedH0) :
    CrossedModule.H0.ofFixedPoints (AbsoluteGaloisGroup k) (h.abelianComplex (SeparableClosure k))
        (GaloisPoints.fixedPointsEquiv k _ _ (h.abelianizedH0EquivOfId x)) =
      h.abelianizedH0Equiv x := by
  have := h.subsingleton_kernel_points_id (SeparableClosure k)
  rw [← CrossedModule.H0.fixedPointsMulEquiv_apply]
  simp [abelianizedH0EquivOfId, -CrossedModule.H0.fixedPointsMulEquiv_apply]

/-- The isomorphism `abelianizedH0EquivOfId` carries the abelianization map to the projection
`G(k) → (G / G_der)(k)`. -/
@[simp]
theorem abelianizedH0EquivOfId_ab0 (x : WithConv (H.obj →ₐ[k] k)) :
    h.abelianizedH0EquivOfId (h.ab0 x) = BialgHom.mapDomain H.abelianizationι.hom x := by
  have := h.subsingleton_kernel_points_id (SeparableClosure k)
  have hx := h.abelianizedH0Equiv_ab0 x
  have hid : BialgHom.mapDomain (𝟙 H : H ⟶ H).hom.hom x = x := by ext; simp
  rw [← BialgHom.mapDomain_apply, hid] at hx
  rw [abelianizedH0EquivOfId, MulEquiv.trans_apply, hx, MulEquiv.trans_apply,
    MulEquiv.symm_apply_eq, MulEquiv.symm_apply_eq]
  exact (CrossedModule.H0.fixedPointsMulEquiv_apply _).symm

/-- **If `G_der` is simply connected, then `H¹_ab` is the Galois cohomology of `G / G_der`**, where
`H¹_ab` is computed with the identity of `G` as z-extension. -/
noncomputable def abelianizedH1EquivOfId :
    h.AbelianizedH1 ≃* GaloisH1 k H.abelianization.obj :=
  letI := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    (CrossedModule.Braiding.trivial (h.abelianComplex_act (SeparableClosure k)))
  haveI := h.subsingleton_kernel_points_id (SeparableClosure k)
  h.abelianizedH1Equiv.trans (CrossedModule.H1.ofH1MulEquiv _).symm

/-- The isomorphism `abelianizedH1EquivOfId` is characterised by `abelianizedH1Equiv`: a class of
`H¹_ab` corresponds in the cohomology of `Z → G / G_der`, with `Z` trivial, to its image in
`H¹(k, G / G_der)`. -/
@[simp]
theorem ofH1_abelianizedH1EquivOfId (x : h.AbelianizedH1) :
    (CrossedModule.H1.ofH1 (h.abelianizedH1EquivOfId x) :
        CrossedModule.H1 (AbsoluteGaloisGroup k) (h.abelianComplex (SeparableClosure k))) =
      h.abelianizedH1Equiv x := by
  have := h.subsingleton_kernel_points_id (SeparableClosure k)
  let := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    (CrossedModule.Braiding.trivial (h.abelianComplex_act (SeparableClosure k)))
  rw [← CrossedModule.H1.ofH1MulEquiv_apply
    (CrossedModule.Braiding.trivial (h.abelianComplex_act (SeparableClosure k))),
    abelianizedH1EquivOfId, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- The isomorphism `abelianizedH1EquivOfId` carries the abelianization map to the map
`H¹(k, G) → H¹(k, G / G_der)`. -/
@[simp]
theorem abelianizedH1EquivOfId_ab1 (c : GaloisH1 k H.obj) :
    h.abelianizedH1EquivOfId (h.ab1 c) = GaloisH1.map H.abelianizationι.hom c := by
  have := h.subsingleton_kernel_points_id (SeparableClosure k)
  have hc := h.abelianizedH1Equiv_ab1 c
  have hid : GaloisH1.map (𝟙 H : H ⟶ H).hom.hom c = c := by
    rw [ObjectProperty.FullSubcategory.id_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id,
      GaloisH1.map_id, id_eq]
  rw [hid] at hc
  let := CrossedModule.H1.commGroupOfBraiding (G := AbsoluteGaloisGroup k)
    (CrossedModule.Braiding.trivial (h.abelianComplex_act (SeparableClosure k)))
  rw [abelianizedH1EquivOfId, MulEquiv.trans_apply, hc, MulEquiv.symm_apply_eq]
  exact (CrossedModule.H1.ofH1MulEquiv_apply _ _).symm

/-- **If `G` is its own derived subgroup and is simply connected, then `H⁰_ab` is trivial**, where
`H⁰_ab` is computed with the identity of `G` as z-extension. In characteristic zero this covers all
simply connected semisimple groups. -/
theorem subsingleton_abelianizedH0_of_id
    (hH : CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj = ⊥) : Subsingleton h.AbelianizedH0 :=
  h.subsingleton_abelianizedH0 (h.derivedCover_bijective_of_id hH)

/-- **If `G` is its own derived subgroup and is simply connected, then `H¹_ab` is trivial**, where
`H¹_ab` is computed with the identity of `G` as z-extension. In characteristic zero this covers all
simply connected semisimple groups. -/
theorem subsingleton_abelianizedH1_of_id
    (hH : CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj = ⊥) : Subsingleton h.AbelianizedH1 :=
  h.subsingleton_abelianizedH1 (h.derivedCover_bijective_of_id hH)

end Id

section Commutative

/-! ### Commutative groups -/

/-- **For a commutative group, for example a torus, `ab⁰` is an isomorphism.** -/
noncomputable def ab0EquivOfIsCocomm [Coalgebra.IsCocomm k G.obj] :
    WithConv (G.obj →ₐ[k] k) ≃* h.AbelianizedH0 :=
  haveI := h.subsingleton_derived_points (SeparableClosure k)
  (GaloisPoints.fixedPointsEquiv k G.obj (SeparableClosure k)).trans
    CrossedModule.H0.fixedPointsMulEquiv

/-- The isomorphism `ab0EquivOfIsCocomm` is the map `ab⁰`. -/
@[simp]
theorem ab0EquivOfIsCocomm_apply [Coalgebra.IsCocomm k G.obj] (x : WithConv (G.obj →ₐ[k] k)) :
    h.ab0EquivOfIsCocomm x = h.ab0 x :=
  have := h.subsingleton_derived_points (SeparableClosure k)
  CrossedModule.H0.fixedPointsMulEquiv_apply _

/-- **For a commutative group, for example a torus, `ab¹` is an isomorphism** for the usual group
structure on `H¹(k, G)`. -/
noncomputable def ab1EquivOfIsCocomm [Coalgebra.IsCocomm k G.obj] :
    GaloisH1 k G.obj ≃* h.AbelianizedH1 :=
  haveI := h.subsingleton_derived_points (SeparableClosure k)
  CrossedModule.H1.ofH1MulEquiv _

/-- The isomorphism `ab1EquivOfIsCocomm` is the map `ab¹`. -/
@[simp]
theorem ab1EquivOfIsCocomm_apply [Coalgebra.IsCocomm k G.obj] (c : GaloisH1 k G.obj) :
    h.ab1EquivOfIsCocomm c = h.ab1 c :=
  have := h.subsingleton_derived_points (SeparableClosure k)
  CrossedModule.H1.ofH1MulEquiv_apply _ c

end Commutative

end IsZExtension

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Aut

/-!
# The theta group of a sheaf of modules on a group scheme

Let `G` be a group scheme over `S` and `M` a sheaf of modules on `G`, for instance a line bundle.
Mumford's *theta group* `G(M)` consists of the pairs `(x, ψ)` of an `S`-point `x` of `G` and an
isomorphism `ψ : M ≅ t_x^* M`, where `t_x` is the translation by `x`. Composing such pairs uses the
comparison `(t_y ≫ t_x)^* ≅ t_y^* ⋙ t_x^*`-type isomorphisms of pullback functors, so this file
realizes the pairs as automorphisms of the object `(G, M)` of the Grothendieck construction of the
pseudofunctor `X ↦ X.Modules`, `f ↦ f^*` (`Descent.modulesPseudofunctor`), whose category
structure already contains their coherence. The theta group
(`TauCeti.AlgebraicGeometry.thetaGroup M`) is the subgroup of the automorphisms of `(G, M)` whose
underlying automorphism of `G` is a translation by an `S`-point.

The theta group sits in an exact sequence of groups

`1 → Aut M → G(M) → G(S)`,

where the second map sends `(x, ψ)` to `x` (`thetaGroupPoint`) and the first sends an
automorphism `φ` of `M` to `(1, φ)` (`thetaGroupScalar`). The image of `thetaGroupPoint` consists
of the points `x` with `M ≅ t_x^* M`. For a line bundle `L` it is the stabilizer of the class of `L`
under translation, which is the kernel `K(L)` of the pairing of `L` when the Picard group of `S`
is trivial (`range_thetaGroupPoint_eq_pairingKernel`), for instance over a field. The automorphisms
of a line bundle are the global units `Γ(G, 𝒪_G)ˣ`, and when every global function on `G` comes
from `S`, as for an abelian variety, they are central in the theta group
(`thetaGroupScalar_mem_center`). Over a field the theta group of a line bundle on a proper
integral group scheme is therefore a central extension of `K(L)` by `Aut L`; the identification of
`Aut L` with the units of the field is not formalized here.

This file defines the theta group on `S`-points only. Its value on a test scheme `T` would be the
theta group of the base change of `L` to `G ×_S T` over `T`; that functor is not constructed here.

## Conventions

The group law is Mumford's. A product `a * b` in `Aut (G, M)` is the composite `b ≫ a`, so
`(x, φ) * (y, ψ) = (xy, t_y^* φ ∘ ψ)` for `φ : M ≅ t_x^* M` and `ψ : M ≅ t_y^* M`, up to the
isomorphism `t_y^* t_x^* M ≅ t_{xy}^* M`. One can instead write elements as `(x, χ)` with
`χ : t_x^* M ≅ M` and multiply by `(x, χ)(y, χ') = (xy, χ ∘ t_x^* χ')`.
The map `α : (x, φ) ↦ (x, φ⁻¹)` reverses products between the two groups, so
`α [u, v] = [α v⁻¹, α u⁻¹] = [α u, α v]⁻¹` when commutators are central, as for a line bundle on
a commutative `G` with central scalars. Since `α` also sends the scalar `(1, c)` to `(1, c⁻¹)`,
the two inversions cancel, and both conventions give the same commutator pairing `e_L` on `K(L)`.

## Main definitions

* `TauCeti.AlgebraicGeometry.translationAut G`: the translations of `G` by its `S`-points, as
  automorphisms of the underlying scheme.
* `TauCeti.AlgebraicGeometry.thetaGroup M`: the theta group of `M`.
* `TauCeti.AlgebraicGeometry.thetaGroupMk x ψ`: the element `(x, ψ)`, with the group law
  `thetaGroupMk_mul` and the scalars `thetaGroupScalar_eq_thetaGroupMk`.
* `TauCeti.AlgebraicGeometry.thetaGroupIso a`: the isomorphism `ψ` of an element `a = (x, ψ)`, so
  that `thetaGroupMk_thetaGroupIso` and `thetaGroupIso_thetaGroupMk` say that elements are exactly
  the pairs `(x, ψ)`.
* `TauCeti.AlgebraicGeometry.thetaGroupPoint M`: the projection `(x, ψ) ↦ x`.
* `TauCeti.AlgebraicGeometry.thetaGroupScalar M`: the inclusion `φ ↦ (1, φ)` of the automorphisms
  of `M`.

## Main results

* `TauCeti.AlgebraicGeometry.ker_thetaGroupPoint`: exactness in the middle, and
  `thetaGroupScalar_injective`.
* `TauCeti.AlgebraicGeometry.mem_range_thetaGroupPoint_iff`: the image of the projection.
* `TauCeti.AlgebraicGeometry.range_thetaGroupPoint_eq_pairingKernel`: for a line bundle over a
  base with trivial Picard group, the image is `K(L)`.
* `TauCeti.AlgebraicGeometry.thetaGroupScalar_mem_center`: the automorphisms of a line bundle are
  central when the global functions on `G` come from `S`, and
  `thetaGroupScalar_mem_center_of_isIntegral` for a proper integral group scheme over a field.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), §1, for the
  theta group `𝒢(L)` and its exact sequence `1 → k^* → 𝒢(L) → H(L) → 0`.
* D. Mumford, *Abelian Varieties*, §23, *The theta group*.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, the introduction to Chapter I,
  §5, for the theta group over a base.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open Pseudofunctor
open scoped Pseudofunctor.CoGrothendieck

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

variable (G) in
/-- The translations of the underlying scheme of a group scheme `G` over `S` by its `S`-points, as a
homomorphism to the automorphisms of the scheme `G`. -/
noncomputable def translationAut : (𝟙_ (Over S) ⟶ G) →* Aut G.left :=
  ((Over.forget S).mapAut G).comp leftTranslationHom

@[simp]
theorem translationAut_apply_asIso_hom (x : 𝟙_ (Over S) ⟶ G) :
    (translationAut G x).asIso.hom = (leftTranslation x).hom.left := by
  unfold translationAut
  simp only [MonoidHom.coe_comp, Function.comp_apply, Functor.mapAut_apply_asIso,
    Functor.mapIso_hom, leftTranslationHom_apply_asIso, Over.forget_map]

/-- Distinct `S`-points translate the underlying scheme of `G` differently. -/
theorem translationAut_injective : Function.Injective (translationAut G) :=
  fun x y h ↦ leftTranslationHom_injective (Aut.ext (Iso.ext (Over.OverMorphism.ext (by
    rw [leftTranslationHom_apply_asIso, leftTranslationHom_apply_asIso]
    simpa only [translationAut_apply_asIso_hom] using congrArg (·.asIso.hom) h))))

/-- **The theta group** of a sheaf of modules `M` on a group scheme `G` over `S`: the automorphisms
of the pair `(G, M)` whose underlying automorphism of `G` is the translation `t_x` by an `S`-point
`x`. Such an automorphism is the translation `t_x` together with an isomorphism `M ≅ t_x^* M`. -/
noncomputable def thetaGroup (M : G.left.Modules) :
    Subgroup (Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})) :=
  CoGrothendieck.autOver (F := Descent.modulesPseudofunctor) M (translationAut G).range

variable {M : G.left.Modules}

/-- An automorphism of `(G, M)` is in the theta group of `M` exactly when its underlying
automorphism of `G` is the translation by an `S`-point. -/
theorem mem_thetaGroup_iff
    {a : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})} :
    a ∈ thetaGroup M ↔ ∃ x : 𝟙_ (Over S) ⟶ G, (leftTranslation x).hom.left = a.asIso.hom.base := by
  unfold thetaGroup
  -- The underlying morphism of the image of `a` in `Aut G.left` is the base of `a`.
  exact (CoGrothendieck.mem_autOver_iff (F := Descent.modulesPseudofunctor)).trans <|
    MonoidHom.mem_range.trans <| exists_congr fun x ↦
      ⟨fun h ↦ (translationAut_apply_asIso_hom x).symm.trans
          (congrArg (fun g : Aut G.left ↦ g.asIso.hom) h),
        fun h ↦ Aut.ext (Iso.ext ((translationAut_apply_asIso_hom x).trans h))⟩

variable (M) in
/-- The projection `(x, ψ) ↦ x` from the theta group of `M` to the `S`-points of `G`. -/
noncomputable def thetaGroupPoint : thetaGroup M →* (𝟙_ (Over S) ⟶ G) :=
  CoGrothendieck.autOverProj (F := Descent.modulesPseudofunctor) M translationAut_injective

/-- An element of the theta group lies over the translation by its point. -/
theorem leftTranslation_thetaGroupPoint_hom_left (a : thetaGroup M) :
    (leftTranslation (thetaGroupPoint M a)).hom.left = a.val.asIso.hom.base := by
  rw [← translationAut_apply_asIso_hom]
  unfold thetaGroupPoint
  exact congrArg (fun g : Aut G.left ↦ g.asIso.hom) (CoGrothendieck.apply_autOverProj
    (F := Descent.modulesPseudofunctor) (x := M) translationAut_injective a)

/-- The point of an element of the theta group is the unique point whose translation underlies
it. -/
theorem thetaGroupPoint_eq_iff {a : thetaGroup M} {x : 𝟙_ (Over S) ⟶ G} :
    thetaGroupPoint M a = x ↔ (leftTranslation x).hom.left = a.val.asIso.hom.base := by
  refine ⟨fun h ↦ h ▸ leftTranslation_thetaGroupPoint_hom_left a, fun h ↦ ?_⟩
  refine translationAut_injective (Aut.ext (Iso.ext ?_))
  rw [translationAut_apply_asIso_hom, translationAut_apply_asIso_hom, h,
    leftTranslation_thetaGroupPoint_hom_left]

variable (M) in
/-- The inclusion `φ ↦ (1, φ)` of the automorphisms of `M` into its theta group. -/
noncomputable def thetaGroupScalar : Aut M →* thetaGroup M :=
  CoGrothendieck.autOverFiber (F := Descent.modulesPseudofunctor) M _

/-- The automorphism `(1, φ)` of `(G, M)` is the image of `φ` under the inclusion of the fibre. -/
@[simp]
theorem coe_thetaGroupScalar (φ : Aut M) :
    (thetaGroupScalar M φ : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})) =
      (CoGrothendieck.ι Descent.modulesPseudofunctor G.left).mapAut M φ := by
  unfold thetaGroupScalar
  exact CoGrothendieck.coe_autOverFiber (F := Descent.modulesPseudofunctor) (x := M) φ

/-- The automorphisms of `M` embed into its theta group. -/
theorem thetaGroupScalar_injective : Function.Injective (thetaGroupScalar M) := by
  unfold thetaGroupScalar
  exact CoGrothendieck.autOverFiber_injective _ _

/-- **Exactness of `1 → Aut M → G(M) → G(S)` in the middle.** An element of the theta group lies
over the unit point exactly when it is an automorphism of `M`. -/
theorem ker_thetaGroupPoint : (thetaGroupPoint M).ker = (thetaGroupScalar M).range := by
  unfold thetaGroupPoint thetaGroupScalar
  exact CoGrothendieck.ker_autOverProj _ _

/-- The automorphisms of `M` lie over the unit point. -/
@[simp]
theorem thetaGroupPoint_thetaGroupScalar (φ : Aut M) :
    thetaGroupPoint M (thetaGroupScalar M φ) = 1 :=
  MonoidHom.mem_ker.1 (ker_thetaGroupPoint.ge ⟨φ, rfl⟩)

/-- Pulling `M` back along the automorphism `translationAut G x` is pulling it back along the
translation by `x`. -/
theorem modulesPseudofunctor_map_translationAut_obj (x : 𝟙_ (Over S) ⟶ G) (M : G.left.Modules) :
    (Descent.modulesPseudofunctor.map (translationAut G x).asIso.hom.op.toLoc).toFunctor.obj M =
      (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M := by
  simp only [translationAut_apply_asIso_hom, Descent.modulesPseudofunctor_map_toFunctor,
    Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]

/-- The element `(x, ψ)` of the theta group of `M`, for an `S`-point `x` of `G` and an isomorphism
`ψ : M ≅ t_x^* M`. -/
noncomputable def thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) : thetaGroup M :=
  ⟨CoGrothendieck.autMk (translationAut G x)
      (ψ ≪≫ eqToIso (modulesPseudofunctor_map_translationAut_obj x M).symm),
    mem_thetaGroup_iff.2 ⟨x, (translationAut_apply_asIso_hom x).symm.trans
      (CoGrothendieck.autMk_asIso_hom_base _ _).symm⟩⟩

/-- The automorphism of `(G, M)` underlying `thetaGroupMk x ψ`. -/
theorem coe_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) :
    (thetaGroupMk x ψ : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})) =
      CoGrothendieck.autMk (translationAut G x)
        (ψ ≪≫ eqToIso (modulesPseudofunctor_map_translationAut_obj x M).symm) := by
  unfold thetaGroupMk
  rfl

/-- The point of `(x, ψ)` is `x`. -/
@[simp]
theorem thetaGroupPoint_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) :
    thetaGroupPoint M (thetaGroupMk x ψ) = x :=
  thetaGroupPoint_eq_iff.2 ((translationAut_apply_asIso_hom x).symm.trans
    ((CoGrothendieck.autMk_asIso_hom_base _ _).symm.trans
      congr(($(coe_thetaGroupMk x ψ)).asIso.hom.base).symm))

/-- `(x, ψ)` determines `ψ`. -/
@[simp]
theorem thetaGroupMk_inj {x : 𝟙_ (Over S) ⟶ G}
    {ψ ψ' : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M} :
    thetaGroupMk x ψ = thetaGroupMk x ψ' ↔ ψ = ψ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  -- `rw` cannot rewrite with `coe_thetaGroupMk` here: the fibre `M` of `(G, M)` has type
  -- `G.left.Modules`, which is the fibre category of `Descent.modulesPseudofunctor` only up to
  -- unfolding, so the equalities are chained as terms instead.
  have h' := CoGrothendieck.autMk_inj.1 (((coe_thetaGroupMk x ψ).symm.trans
    (congrArg Subtype.val h)).trans (coe_thetaGroupMk x ψ'))
  exact Iso.ext ((Iso.cancel_iso_hom_right _ _ _).1 congr(($h').hom))

/-- Transport of `(x, ψ)` along an equality `x = y` of points. -/
theorem thetaGroupMk_congr {x y : 𝟙_ (Over S) ⟶ G} (h : x = y)
    (ψ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) :
    thetaGroupMk x ψ = thetaGroupMk y (ψ ≪≫ eqToIso (by rw [h])) := by
  subst h
  rw [eqToIso_refl, Iso.trans_refl]

/-- The isomorphism `ψ : M ≅ t_x^* M` of an element `(x, ψ)` of the theta group, where `x` is its
point: the fibre component of the element. -/
noncomputable def thetaGroupIso (a : thetaGroup M) :
    M ≅ (Scheme.Modules.pullback (leftTranslation (thetaGroupPoint M a)).hom.left).obj M :=
  @asIso _ _ _ _ a.val.asIso.hom.fiber (CoGrothendieck.isIso_fiber _) ≪≫
    eqToIso (by simp only [Descent.modulesPseudofunctor_map_toFunctor, Quiver.Hom.toLoc_as,
      Quiver.Hom.unop_op, leftTranslation_thetaGroupPoint_hom_left])

/-- Every element of the theta group is `(x, ψ)` for its point `x` and its isomorphism `ψ`. -/
@[simp]
theorem thetaGroupMk_thetaGroupIso (a : thetaGroup M) :
    thetaGroupMk (thetaGroupPoint M a) (thetaGroupIso a) = a := by
  refine Subtype.ext ((coe_thetaGroupMk _ _).trans ?_)
  refine ((CoGrothendieck.eq_autMk a.val ((translationAut_apply_asIso_hom _).trans
    (leftTranslation_thetaGroupPoint_hom_left a))).trans ?_).symm
  rw [CoGrothendieck.autMk_inj]
  unfold thetaGroupIso
  -- Both sides are the fibre component of `a` followed by transports; the two transports on the
  -- right compose to the one on the left.
  exact ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) (eqToIso_trans _ _))).symm

/-- The isomorphism of `(x, ψ)` is `ψ`, transported along the equality of its point with `x`. -/
@[simp]
theorem thetaGroupIso_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) :
    thetaGroupIso (thetaGroupMk x ψ) = ψ ≪≫ eqToIso (by rw [thetaGroupPoint_thetaGroupMk]) := by
  have h := thetaGroupMk_inj.1 ((thetaGroupMk_congr (thetaGroupPoint_thetaGroupMk x ψ) _).symm.trans
    (thetaGroupMk_thetaGroupIso (thetaGroupMk x ψ)))
  refine Eq.trans ?_ (congrArg (· ≪≫ eqToIso _) h)
  rw [Iso.trans_assoc, eqToIso_trans, eqToIso_refl, Iso.trans_refl]

/-- Every element of the theta group is `(x, ψ)` for its point `x` and some `ψ : M ≅ t_x^* M`. -/
theorem exists_eq_thetaGroupMk (a : thetaGroup M) :
    ∃ ψ : M ≅ (Scheme.Modules.pullback (leftTranslation (thetaGroupPoint M a)).hom.left).obj M,
      a = thetaGroupMk (thetaGroupPoint M a) ψ :=
  ⟨thetaGroupIso a, (thetaGroupMk_thetaGroupIso a).symm⟩

/-- The comparison of fibre components behind `thetaGroupMk_mul`, for arbitrary descriptions
`a'`, `b'`, `c'` of the translations `a`, `b`, `c = b ≫ a`. -/
private theorem thetaGroupMk_mul_aux {X : Scheme.{u}} (M : X.Modules) {a a' b b' c c' : X ⟶ X}
    (ha : a = a') (hb : b = b') (hc : c = c') (h : b ≫ a = c) (h' : b' ≫ a' = c')
    (φ : M ≅ (Scheme.Modules.pullback a).obj M) (ψ : M ≅ (Scheme.Modules.pullback b).obj M)
    (C : (Scheme.Modules.pullback b').obj ((Scheme.Modules.pullback a').obj M) ≅
      (Scheme.Modules.pullback (b' ≫ a')).obj M)
    (hC : C = (Scheme.Modules.pullbackComp b' a').app M) :
    ((ψ ≪≫ eqToIso (by rw [hb])) ≪≫
        (Scheme.Modules.pullback b').mapIso (φ ≪≫ eqToIso (by rw [ha])) ≪≫ C) ≪≫
      eqToIso (by rw [h']) =
    (ψ ≪≫ (Scheme.Modules.pullback b).mapIso φ ≪≫ (Scheme.Modules.pullbackComp b a).app M ≪≫
      (Scheme.Modules.pullbackCongr h).app M) ≪≫ eqToIso (by rw [hc]) := by
  subst ha hb hc h hC
  ext1
  simp [Scheme.Modules.pullbackCongr]

/-- **The group law.** `(x, φ) * (y, ψ) = (xy, t_y^* φ ∘ ψ)`, where `t_y^* t_x^* M` is identified
with `t_{xy}^* M` through `t_{xy} = t_x ∘ t_y`. -/
theorem thetaGroupMk_mul (x y : 𝟙_ (Over S) ⟶ G)
    (φ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M)
    (ψ : M ≅ (Scheme.Modules.pullback (leftTranslation y).hom.left).obj M) :
    thetaGroupMk x φ * thetaGroupMk y ψ = thetaGroupMk (x * y)
      (ψ ≪≫ (Scheme.Modules.pullback (leftTranslation y).hom.left).mapIso φ ≪≫
        (Scheme.Modules.pullbackComp _ _).app M ≪≫ (Scheme.Modules.pullbackCongr
          (by rw [← Over.comp_left, leftTranslation_hom_comp_leftTranslation_hom])).app M) := by
  refine Subtype.ext ?_
  -- As in `thetaGroupMk_inj`, the equalities are chained as terms because `rw` cannot rewrite
  -- automorphisms of `(G, M)`.
  refine ((Subgroup.coe_mul _ _ _).trans (congrArg₂ (· * ·) (coe_thetaGroupMk x φ)
    (coe_thetaGroupMk y ψ))).trans ?_
  refine ((CoGrothendieck.autMk_mul _ _ _ _).trans
    (CoGrothendieck.autMk_congr (map_mul (translationAut G) x y).symm _)).trans ?_
  refine Eq.trans (congrArg _ ?_) (coe_thetaGroupMk _ _).symm
  have hC : (Cat.Hom.toNatIso (Descent.modulesPseudofunctor.mapComp
      (translationAut G x).asIso.hom.op.toLoc (translationAut G y).asIso.hom.op.toLoc)).symm.app M =
      (Scheme.Modules.pullbackComp (translationAut G y).asIso.hom
        (translationAut G x).asIso.hom).app M :=
    Iso.ext (NatTrans.congr_app (Descent.modulesPseudofunctor_mapComp_inv_toNatTrans
      (translationAut G x).asIso.hom.op.toLoc (translationAut G y).asIso.hom.op.toLoc) M)
  exact thetaGroupMk_mul_aux M (translationAut_apply_asIso_hom x).symm
    (translationAut_apply_asIso_hom y).symm (translationAut_apply_asIso_hom (x * y)).symm _
    (by rw [map_mul, Aut.mul_asIso, Iso.trans_hom]) φ ψ _ hC

/-- The comparison of fibre components behind `thetaGroupScalar_eq_thetaGroupMk`, for arbitrary
descriptions `c`, `c'` of the identity of `X`. -/
private theorem thetaGroupScalar_eq_thetaGroupMk_aux {X : Scheme.{u}} (M : X.Modules)
    {c c' : X ⟶ X} (h : 𝟙 X = c) (h' : 𝟙 X = c') (φ : M ≅ M)
    (D : M ≅ (Scheme.Modules.pullback (𝟙 X)).obj M)
    (hD : D = (Scheme.Modules.pullbackId X).symm.app M) :
    (φ ≪≫ D) ≪≫ eqToIso (by rw [h']) =
      (φ ≪≫ (Scheme.Modules.pullbackId X).symm.app M ≪≫ (Scheme.Modules.pullbackCongr h).app M) ≪≫
        eqToIso (by rw [← h, h']) := by
  subst h h' hD
  ext1
  simp [Scheme.Modules.pullbackCongr]

/-- The scalar `(1, φ)` is `thetaGroupMk 1 φ`, through `M ≅ 1^* M` and `t_1 = 𝟙`. -/
theorem thetaGroupScalar_eq_thetaGroupMk (φ : Aut M) :
    thetaGroupScalar M φ = thetaGroupMk 1 (φ.asIso ≪≫ (Scheme.Modules.pullbackId _).symm.app M ≪≫
      (Scheme.Modules.pullbackCongr (by rw [leftTranslation_one_hom, Over.id_left])).app M) := by
  refine Subtype.ext ((coe_thetaGroupScalar φ).trans ?_)
  -- As in `thetaGroupMk_inj`, the equalities are chained as terms.
  refine ((CoGrothendieck.mapAut_ι_eq_autMk (F := Descent.modulesPseudofunctor) (x := M) φ).trans
    (CoGrothendieck.autMk_congr (map_one (translationAut G)).symm _)).trans ?_
  refine Eq.trans (congrArg _ ?_) (coe_thetaGroupMk _ _).symm
  have hD : (Cat.Hom.toNatIso (Descent.modulesPseudofunctor.mapId ⟨.op G.left⟩)).symm.app M =
      (Scheme.Modules.pullbackId G.left).symm.app M :=
    Iso.ext (NatTrans.congr_app (Descent.modulesPseudofunctor_mapId_inv_toNatTrans ⟨.op G.left⟩) M)
  exact thetaGroupScalar_eq_thetaGroupMk_aux M (c' := (translationAut G 1).asIso.hom)
    (by rw [leftTranslation_one_hom, Over.id_left]) (by rw [map_one, Aut.one_asIso, Iso.refl_hom])
    φ.asIso _ hD

/-- **The image of the projection.** An `S`-point `x` of `G` is the point of an element of the
theta group of `M` exactly when `M ≅ t_x^* M`. -/
theorem mem_range_thetaGroupPoint_iff {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ (thetaGroupPoint M).range ↔
      Nonempty (M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) := by
  unfold thetaGroupPoint
  exact CoGrothendieck.mem_range_autOverProj_iff _ _ (translationAut_apply_asIso_hom x)

/-- For a line bundle `L`, an `S`-point `x` of `G` is the point of an element of the theta group
exactly when translation by `x` fixes the class of `L`. -/
theorem mem_range_thetaGroupPoint_iff_pullback {L : InvertibleSheaf G.left}
    {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ (thetaGroupPoint L.obj).range ↔
      LineBundleClass.pullback (leftTranslation x).hom.left (.mk L) = .mk L := by
  rw [mem_range_thetaGroupPoint_iff, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- **The image of the projection is `K(L)`.** Over a base with trivial Picard group, for instance
the spectrum of a field or of a local ring, the points of the theta group of a line bundle `L` are
the kernel of the pairing of the class of `L`. -/
theorem range_thetaGroupPoint_eq_pairingKernel [Subsingleton (LineBundleClass S)]
    (L : InvertibleSheaf G.left) :
    (thetaGroupPoint L.obj).range = LineBundleClass.pairingKernel (.mk L) (𝟙_ (Over S)) := by
  -- The unit of `Over S` lies over `S` itself.
  have : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) := ‹Subsingleton (LineBundleClass S)›
  ext x
  rw [mem_range_thetaGroupPoint_iff_pullback,
    LineBundleClass.mem_pairingKernel_iff_pullback_leftTranslation (Subsingleton.elim _ _)]

/-- **The scalars are central.** If every global function on `G` is pulled back from `S`, the
automorphisms of a line bundle `L` on `G`, which are the multiplications by global units, are
central in the theta group of `L`. -/
theorem thetaGroupScalar_mem_center (hG : Function.Surjective G.hom.appTop)
    (L : InvertibleSheaf G.left) (φ : Aut L.obj) :
    thetaGroupScalar L.obj φ ∈ Subgroup.center (thetaGroup L.obj) := by
  obtain ⟨r, hr⟩ := (Scheme.Modules.existsUnique_globalSectionsSmul_eq L.obj φ.asIso.hom).exists
  obtain ⟨c, rfl⟩ := hG r
  rw [Subgroup.mem_center_iff]
  rintro ⟨a, ha⟩
  obtain ⟨x, hx⟩ := mem_thetaGroup_iff.1 ha
  -- A translation is a morphism over `S`, so it fixes the global functions pulled back from `S`,
  -- and pulling back multiplication by such a function along it gives multiplication by the same
  -- function.
  have hc : a.asIso.hom.base.appTop (G.hom.appTop c) = G.hom.appTop c := by
    rw [← hx, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w]
  have key (ψ : L.obj ⟶ (Scheme.Modules.pullback a.asIso.hom.base).obj L.obj) :
      L.obj.globalSectionsSmul (G.hom.appTop c) ≫ ψ =
        ψ ≫ (Scheme.Modules.pullback a.asIso.hom.base).map
          (L.obj.globalSectionsSmul (G.hom.appTop c)) := by
    rw [Scheme.Modules.pullback_map_globalSectionsSmul, hc,
      Scheme.Modules.globalSectionsSmul_naturality]
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, coe_thetaGroupScalar]
  exact (CoGrothendieck.commute_mapAut_ι a φ (by rw [← hr]; exact key _)).eq

/-- **The scalars are central over a field.** For a line bundle `L` on an integral group scheme
`G` that is universally closed over a field `K`, for instance an abelian variety, the automorphisms
of `L` are central in the theta group of `L`: the unit section makes the global functions on `G`
constant. -/
theorem thetaGroupScalar_mem_center_of_isIntegral {K : Type u} [Field K] {G : Over (Spec (.of K))}
    [GrpObj G] [IsIntegral G.left] [UniversallyClosed G.hom] (L : InvertibleSheaf G.left)
    (φ : Aut L.obj) : thetaGroupScalar L.obj φ ∈ Subgroup.center (thetaGroup L.obj) :=
  thetaGroupScalar_mem_center (appTop_bijective_of_section (s := η[G].left) (Over.w η[G])).2 L φ

end TauCeti.AlgebraicGeometry

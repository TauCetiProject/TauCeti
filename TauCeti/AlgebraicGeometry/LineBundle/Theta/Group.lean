/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Translation
public import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Aut

/-!
# The theta group of a sheaf of modules on a group scheme

Let `G` be a group scheme over `S` and `M` a sheaf of modules on `G`, for instance a line bundle.
The *theta group* `G(M)` consists of the pairs `(x, ψ)` of an `S`-point `x` of `G` and an
isomorphism `ψ : t_x^* M ≅ M`, where `t_x` is the translation by `x`, with the product
`(x, ψ)(y, χ) = (yx, ψ ∘ t_x^* χ)` (`thetaGroupMk_mul_thetaGroupMk`); for commutative `G` this is
`(x + y, ψ ∘ t_x^* χ)` in additive notation. Its identity is `(1, t_1^* M ≅ M)`
(`thetaGroupMk_one`) and the inverse of `(x, ψ)` is `(x⁻¹, χ)` with `χ` built from `t_{x⁻¹}^* ψ⁻¹`
(`inv_thetaGroupMk`). The automorphisms `φ` of `M` embed as the pairs `(1, φ)`, and they act by
`(1, φ)(x, ψ) = (x, φ ∘ ψ)` and `(x, ψ)(1, φ) = (x, ψ ∘ t_x^* φ)`; for a line bundle these
automorphisms are the multiplications by the global units `Γ(G, 𝒪_G)ˣ`, and a unit `c` acts by
`ψ ↦ c ψ`.

Composing such pairs uses the isomorphisms `t_x^* t_y^* ≅ (t_y ∘ t_x)^*` of pullback functors. To
inherit their coherence, the pair `(x, ψ)` is realized as the automorphism `(t_x, ψ⁻¹)` of the
object `(G, M)` of the Grothendieck construction of the pseudofunctor `X ↦ X.Modules`, `f ↦ f^*`
(`Descent.modulesPseudofunctor`). The automorphisms lying over translations by `S`-points form the
subgroup `thetaGroupAut M`, in which the product `a * b` is the composite `b ≫ a`, and
`(x, ψ) ↦ (t_x, ψ⁻¹)` reverses products. The theta group `thetaGroup M` is therefore the opposite
group of `thetaGroupAut M`.

Every element is a pair `(x, ψ)` for its point `x = thetaGroupPoint a` and its isomorphism
`ψ = thetaGroupIso a`. The point reverses products, so for a commutative `G` it is a homomorphism
`thetaGroupPointHom`, and the theta group sits in an exact sequence of groups

`1 → Aut M → G(M) → G(S)`,

where the first map is `autToThetaGroup`. The image of the point map consists of the points `x` with
`t_x^* M ≅ M`. For a line bundle `L` it is the stabilizer of the class of `L` under translation,
which is contained in the group `K(L)(S)` of `S`-points of the kernel of the pairing of `L`
(`mem_pairingKernel_of_mem_range_thetaGroupPoint`). A point `x` with `x^*[L] = 1^*[L]` lies in the
image exactly when it lies in `K(L)(S)` (`mem_range_thetaGroupPoint_iff_mem_pairingKernel`), so the
image is `K(L)(S)` when the Picard group of `S` is trivial
(`range_thetaGroupPointHom_eq_pairingKernel`), for instance over a field. The automorphisms of a
line bundle are the global units `Γ(G, 𝒪_G)ˣ`, and when every global function on `G` comes from `S`,
as for an abelian variety, they are central in the theta group
(`TauCeti.AlgebraicGeometry.autToThetaGroup_mem_center`). Over a field `K` the theta group of a line
bundle on a proper integral commutative group scheme is therefore a central extension of the group
`K(L)(K)` of rational points by `Aut L`. The automorphisms of `L` are then the units of the field
(`TauCeti.AlgebraicGeometry.range_unitsToThetaGroup`).

This file defines the theta group on `S`-points only. Its value on a test scheme `T` is the theta
group of the base change of `L` to `G ×_S T` over `T`; this presheaf of groups is constructed in
`TauCeti.AlgebraicGeometry.LineBundle.Theta.Presheaf`. For `G` proper and flat with geometrically
integral fibres over a locally Noetherian base, its central extension and commutator pairing are
constructed in `TauCeti.AlgebraicGeometry.LineBundle.Theta.Extension`.

## Conventions

This file uses the pairs `(x, ψ)` with `ψ : t_x^* M ≅ M` and the product above. Mumford's theta
group uses `φ : M ≅ t_x^* M` instead, with the product
`(x, φ)(y, φ') = (xy, t_y^* φ ∘ φ')`; this is the group `thetaGroupAut M`, which the map
`(x, ψ) ↦ (x, ψ⁻¹)` identifies with the opposite of the theta group. It sends the scalar `(1, c)`
to `(1, c⁻¹)`, so when the theta group is a central extension of the abelian group `K(L)(S)`, as
over a field above, both conventions give the same commutator pairing on `K(L)(S)`.

## Main definitions

* `TauCeti.AlgebraicGeometry.thetaGroupAut M`: the automorphisms of `(G, M)` over translations.
* `TauCeti.AlgebraicGeometry.thetaGroup M`: the theta group of `M`, the opposite group of
  `thetaGroupAut M`.
* `TauCeti.AlgebraicGeometry.thetaGroupMk x ψ`: the element `(x, ψ)`.
* `TauCeti.AlgebraicGeometry.autToThetaGroup M`: the inclusion `φ ↦ (1, φ)` of the
  automorphisms of `M`.
* `TauCeti.AlgebraicGeometry.thetaGroupPoint a` and `TauCeti.AlgebraicGeometry.thetaGroupIso a`:
  the point `x` and the isomorphism `ψ` of an element `a = (x, ψ)`, so that
  `thetaGroupMk_thetaGroupIso` and `thetaGroupIso_thetaGroupMk` say that elements are exactly the
  pairs `(x, ψ)`.
* `TauCeti.AlgebraicGeometry.thetaGroupHom a`: the automorphism of `(G, M)` underlying `a`, as a
  morphism of the Grothendieck construction.
* `TauCeti.AlgebraicGeometry.thetaGroupPointHom M`: the projection `(x, ψ) ↦ x` as a homomorphism,
  for commutative `G`.

## Main results

* `TauCeti.AlgebraicGeometry.thetaGroupMk_mul_thetaGroupMk`, `thetaGroupMk_one`,
  `inv_thetaGroupMk`: the group law, identity and inverses on pairs.
* `TauCeti.AlgebraicGeometry.autToThetaGroup_mul_thetaGroupMk` and
  `thetaGroupMk_mul_autToThetaGroup`: the action of the automorphisms of `M` on pairs.
* `TauCeti.AlgebraicGeometry.thetaGroupPoint_eq_one_iff`: exactness in the middle, with
  `autToThetaGroup_injective` and its homomorphism form `ker_thetaGroupPointHom`.
* `TauCeti.AlgebraicGeometry.mem_range_thetaGroupPoint_iff`: the image of the point map.
* `TauCeti.AlgebraicGeometry.mem_pairingKernel_of_mem_range_thetaGroupPoint`: for a line bundle,
  the image lies in `K(L)(S)`, with homomorphism form `range_thetaGroupPointHom_le_pairingKernel`
  for commutative `G`.
* `TauCeti.AlgebraicGeometry.mem_range_thetaGroupPoint_iff_mem_pairingKernel`: a point `x` with
  `x^*[L] = 1^*[L]` lies in the image exactly when it lies in `K(L)(S)`.
* `TauCeti.AlgebraicGeometry.range_thetaGroupPointHom_eq_pairingKernel`: for a line bundle over a
  base with trivial Picard group, the image is `K(L)(S)`.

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

/-- The automorphisms of the pair `(G, M)` in the Grothendieck construction whose underlying
automorphism of `G` is the translation `t_x` by an `S`-point `x`. Such an automorphism is `t_x`
together with an isomorphism `M ≅ t_x^* M`, and a product `a * b` is the composite `b ≫ a`. The
theta group `TauCeti.AlgebraicGeometry.thetaGroup M` is the opposite group. -/
noncomputable def thetaGroupAut (M : G.left.Modules) :
    Subgroup (Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})) :=
  CoGrothendieck.autOver (F := Descent.modulesPseudofunctor.{u}) M (leftTranslationAut G).range

variable {M : G.left.Modules}

/-- An automorphism of `(G, M)` is in `thetaGroupAut M` exactly when its underlying automorphism
of `G` is the translation by an `S`-point. -/
theorem mem_thetaGroupAut_iff
    {a : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})} :
    a ∈ thetaGroupAut M ↔
      ∃ x : 𝟙_ (Over S) ⟶ G, (leftTranslation x).hom.left = a.asIso.hom.base := by
  unfold thetaGroupAut
  -- The underlying morphism of the image of `a` in `Aut G.left` is the base of `a`.
  exact (CoGrothendieck.mem_autOver_iff (F := Descent.modulesPseudofunctor.{u})).trans <|
    MonoidHom.mem_range.trans <| exists_congr fun x ↦
      ⟨fun h ↦ (leftTranslationAut_apply_asIso_hom x).symm.trans
          (congrArg (fun g : Aut G.left ↦ g.asIso.hom) h),
        fun h ↦ Aut.ext (Iso.ext ((leftTranslationAut_apply_asIso_hom x).trans h))⟩

variable (M) in
/-- **The theta group** of a sheaf of modules `M` on a group scheme `G` over `S`: the pairs
`(x, ψ)` of an `S`-point `x` of `G` and an isomorphism `ψ : t_x^* M ≅ M`, with the product
`(x, ψ)(y, χ) = (yx, ψ ∘ t_x^* χ)` (`thetaGroupMk_mul_thetaGroupMk`). It is realized as the
opposite of the group `thetaGroupAut M` of automorphisms of `(G, M)` over translations, the pair
`(x, ψ)` corresponding to the automorphism `(t_x, ψ⁻¹)`. -/
abbrev thetaGroup : Type u := (thetaGroupAut M)ᵐᵒᵖ

/-- Pulling `M` back along the automorphism `leftTranslationAut G x` is pulling it back along the
translation by `x`. -/
theorem modulesPseudofunctor_map_leftTranslationAut_obj (x : 𝟙_ (Over S) ⟶ G) (M : G.left.Modules) :
    (Descent.modulesPseudofunctor.map (leftTranslationAut G x).asIso.hom.op.toLoc).toFunctor.obj M =
      (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M := by
  simp only [leftTranslationAut_apply_asIso_hom, Descent.modulesPseudofunctor_map_toFunctor,
    Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]

/-! ### Automorphisms over translations

The pairs `(x, φ)` with `φ : M ≅ t_x^* M` in `thetaGroupAut M`, in which the coherence of the
pullbacks is that of the Grothendieck construction. The theta group is described through them. -/

/-- The projection `(x, φ) ↦ x` on automorphisms over translations. -/
private noncomputable def thetaAutPoint : thetaGroupAut M →* (𝟙_ (Over S) ⟶ G) :=
  CoGrothendieck.autOverProj (F := Descent.modulesPseudofunctor.{u}) M leftTranslationAut_injective

private theorem leftTranslation_thetaAutPoint_hom_left (a : thetaGroupAut M) :
    (leftTranslation (thetaAutPoint a)).hom.left = a.val.asIso.hom.base := by
  rw [← leftTranslationAut_apply_asIso_hom]
  unfold thetaAutPoint
  exact congrArg (fun g : Aut G.left ↦ g.asIso.hom) (CoGrothendieck.apply_autOverProj
    (F := Descent.modulesPseudofunctor.{u}) (x := M) leftTranslationAut_injective a)

private theorem thetaAutPoint_eq_iff {a : thetaGroupAut M} {x : 𝟙_ (Over S) ⟶ G} :
    thetaAutPoint a = x ↔ (leftTranslation x).hom.left = a.val.asIso.hom.base := by
  refine ⟨fun h ↦ h ▸ leftTranslation_thetaAutPoint_hom_left a, fun h ↦ ?_⟩
  refine leftTranslationAut_injective (Aut.ext (Iso.ext ?_))
  rw [leftTranslationAut_apply_asIso_hom, leftTranslationAut_apply_asIso_hom, h,
    leftTranslation_thetaAutPoint_hom_left]

/-- The automorphism `(t_x, φ)` of `(G, M)`. -/
private noncomputable def thetaAutMk (x : 𝟙_ (Over S) ⟶ G)
    (φ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) : thetaGroupAut M :=
  ⟨CoGrothendieck.autMk (leftTranslationAut G x)
      (φ ≪≫ eqToIso (modulesPseudofunctor_map_leftTranslationAut_obj x M).symm),
    mem_thetaGroupAut_iff.2 ⟨x, (leftTranslationAut_apply_asIso_hom x).symm.trans
      (CoGrothendieck.autMk_asIso_hom_base _ _).symm⟩⟩

private theorem coe_thetaAutMk (x : 𝟙_ (Over S) ⟶ G)
    (φ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) :
    (thetaAutMk x φ : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})) =
      CoGrothendieck.autMk (leftTranslationAut G x)
        (φ ≪≫ eqToIso (modulesPseudofunctor_map_leftTranslationAut_obj x M).symm) := by
  unfold thetaAutMk
  rfl

private theorem thetaAutPoint_thetaAutMk (x : 𝟙_ (Over S) ⟶ G)
    (φ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M) :
    thetaAutPoint (thetaAutMk x φ) = x :=
  thetaAutPoint_eq_iff.2 ((leftTranslationAut_apply_asIso_hom x).symm.trans
    ((CoGrothendieck.autMk_asIso_hom_base _ _).symm.trans
      congr(($(coe_thetaAutMk x φ)).asIso.hom.base).symm))

private theorem thetaAutMk_inj {x : 𝟙_ (Over S) ⟶ G}
    {φ φ' : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M} :
    thetaAutMk x φ = thetaAutMk x φ' ↔ φ = φ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  -- `rw` cannot rewrite with `coe_thetaAutMk` here: the fibre `M` of `(G, M)` has type
  -- `G.left.Modules`, which is the fibre category of `Descent.modulesPseudofunctor` only up to
  -- unfolding, so the equalities are chained as terms instead.
  have h' := CoGrothendieck.autMk_inj.1 (((coe_thetaAutMk x φ).symm.trans
    (congrArg Subtype.val h)).trans (coe_thetaAutMk x φ'))
  exact Iso.ext ((Iso.cancel_iso_hom_right _ _ _).1 congr(($h').hom))

/-- The fibre component `φ : M ≅ t_x^* M` of an automorphism over the translation by `x`. -/
private noncomputable def thetaAutIso (a : thetaGroupAut M) :
    M ≅ (Scheme.Modules.pullback (leftTranslation (thetaAutPoint a)).hom.left).obj M :=
  @asIso _ _ _ _ a.val.asIso.hom.fiber (CoGrothendieck.isIso_fiber _) ≪≫
    eqToIso (by simp only [Descent.modulesPseudofunctor_map_toFunctor, Quiver.Hom.toLoc_as,
      Quiver.Hom.unop_op, leftTranslation_thetaAutPoint_hom_left])

private theorem thetaAutMk_thetaAutIso (a : thetaGroupAut M) :
    thetaAutMk (thetaAutPoint a) (thetaAutIso a) = a := by
  refine Subtype.ext ((coe_thetaAutMk _ _).trans ?_)
  refine ((CoGrothendieck.eq_autMk a.val ((leftTranslationAut_apply_asIso_hom _).trans
    (leftTranslation_thetaAutPoint_hom_left a))).trans ?_).symm
  rw [CoGrothendieck.autMk_inj]
  unfold thetaAutIso
  -- Both sides are the fibre component of `a` followed by transports; the two transports on the
  -- right compose to the one on the left.
  exact ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) (eqToIso_trans _ _))).symm

/-- The comparison of fibre components behind `thetaAutMk_mul`, for arbitrary descriptions
`a'`, `b'`, `c'` of the translations `a`, `b`, `c = b ≫ a`. -/
private theorem thetaAutMk_mul_aux {X : Scheme.{u}} (M : X.Modules) {a a' b b' c c' : X ⟶ X}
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

/-- Mumford's group law `(x, φ) * (y, ψ) = (xy, t_y^* φ ∘ ψ)` on automorphisms over
translations. -/
private theorem thetaAutMk_mul (x y : 𝟙_ (Over S) ⟶ G)
    (φ : M ≅ (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M)
    (ψ : M ≅ (Scheme.Modules.pullback (leftTranslation y).hom.left).obj M) :
    thetaAutMk x φ * thetaAutMk y ψ = thetaAutMk (x * y)
      (ψ ≪≫ (Scheme.Modules.pullback (leftTranslation y).hom.left).mapIso φ ≪≫
        (Scheme.Modules.pullbackComp _ _).app M ≪≫ (Scheme.Modules.pullbackCongr
          (by rw [← Over.comp_left, leftTranslation_hom_comp_leftTranslation_hom])).app M) := by
  refine Subtype.ext ?_
  -- As in `thetaAutMk_inj`, the equalities are chained as terms because `rw` cannot rewrite
  -- automorphisms of `(G, M)`.
  refine ((Subgroup.coe_mul _ _ _).trans (congrArg₂ (· * ·) (coe_thetaAutMk x φ)
    (coe_thetaAutMk y ψ))).trans ?_
  refine ((CoGrothendieck.autMk_mul_autMk _ _ _ _).trans
    (CoGrothendieck.autMk_congr (map_mul (leftTranslationAut G) x y).symm _)).trans ?_
  refine Eq.trans (congrArg _ ?_) (coe_thetaAutMk _ _).symm
  have hC : (Cat.Hom.toNatIso (Descent.modulesPseudofunctor.mapComp
      (leftTranslationAut G x).asIso.hom.op.toLoc
      (leftTranslationAut G y).asIso.hom.op.toLoc)).symm.app M =
      (Scheme.Modules.pullbackComp (leftTranslationAut G y).asIso.hom
        (leftTranslationAut G x).asIso.hom).app M :=
    Iso.ext (NatTrans.congr_app (Descent.modulesPseudofunctor_mapComp_inv_toNatTrans
      (leftTranslationAut G x).asIso.hom.op.toLoc (leftTranslationAut G y).asIso.hom.op.toLoc) M)
  exact thetaAutMk_mul_aux M (leftTranslationAut_apply_asIso_hom x).symm
    (leftTranslationAut_apply_asIso_hom y).symm (leftTranslationAut_apply_asIso_hom (x * y)).symm _
    (by rw [map_mul, Aut.mul_asIso, Iso.trans_hom]) φ ψ _ hC

/-- The comparison of fibre components behind `autOverFiber_eq_thetaAutMk`, for arbitrary
descriptions `c`, `c'` of the identity of `X`. -/
private theorem autOverFiber_eq_thetaAutMk_aux {X : Scheme.{u}} (M : X.Modules)
    {c c' : X ⟶ X} (h : 𝟙 X = c) (h' : 𝟙 X = c') (φ : M ≅ M)
    (D : M ≅ (Scheme.Modules.pullback (𝟙 X)).obj M)
    (hD : D = (Scheme.Modules.pullbackId X).symm.app M) :
    (φ ≪≫ D) ≪≫ eqToIso (by rw [h']) =
      (φ ≪≫ (Scheme.Modules.pullbackId X).symm.app M ≪≫ (Scheme.Modules.pullbackCongr h).app M) ≪≫
        eqToIso (by rw [← h, h']) := by
  subst h h' hD
  ext1
  simp [Scheme.Modules.pullbackCongr]

/-- The automorphism `(1, φ)` of `(G, M)` is `thetaAutMk 1 φ`, through `M ≅ 𝟙^* M` and
`t_1 = 𝟙`. -/
private theorem autOverFiber_eq_thetaAutMk (φ : Aut M) :
    CoGrothendieck.autOverFiber (F := Descent.modulesPseudofunctor.{u}) M _ φ =
      thetaAutMk (M := M) 1 (φ.asIso ≪≫ (Scheme.Modules.pullbackId _).symm.app M ≪≫
        (Scheme.Modules.pullbackCongr (by rw [leftTranslation_one_hom, Over.id_left])).app M) := by
  refine Subtype.ext ((CoGrothendieck.coe_autOverFiber (F := Descent.modulesPseudofunctor.{u})
    (x := M) φ).trans ?_)
  -- As in `thetaAutMk_inj`, the equalities are chained as terms.
  refine ((CoGrothendieck.mapAut_ι_eq_autMk (F := Descent.modulesPseudofunctor.{u}) (x := M)
    φ).trans
    (CoGrothendieck.autMk_congr (map_one (leftTranslationAut G)).symm _)).trans ?_
  refine Eq.trans (congrArg _ ?_) (coe_thetaAutMk _ _).symm
  have hD : (Cat.Hom.toNatIso (Descent.modulesPseudofunctor.mapId ⟨.op G.left⟩)).symm.app M =
      (Scheme.Modules.pullbackId G.left).symm.app M :=
    Iso.ext (NatTrans.congr_app (Descent.modulesPseudofunctor_mapId_inv_toNatTrans ⟨.op G.left⟩) M)
  exact autOverFiber_eq_thetaAutMk_aux M (c' := (leftTranslationAut G 1).asIso.hom)
    (by rw [leftTranslation_one_hom, Over.id_left]) (by rw [map_one, Aut.one_asIso, Iso.refl_hom])
    φ.asIso _ hD

/-! ### The theta group -/

/-- The element `(x, ψ)` of the theta group of `M`, for an `S`-point `x` of `G` and an isomorphism
`ψ : t_x^* M ≅ M`. -/
noncomputable def thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) : thetaGroup M :=
  .op (thetaAutMk x ψ.symm)

/-- The automorphism of `(G, M)` underlying `thetaGroupMk x ψ` is `t_x` with `ψ⁻¹`. -/
theorem coe_unop_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) :
    ((thetaGroupMk x ψ).unop : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})) =
      CoGrothendieck.autMk (leftTranslationAut G x)
        (ψ.symm ≪≫ eqToIso (modulesPseudofunctor_map_leftTranslationAut_obj x M).symm) :=
  coe_thetaAutMk x ψ.symm

/-- `(x, ψ)` determines `ψ`. -/
@[simp]
theorem thetaGroupMk_inj {x : 𝟙_ (Over S) ⟶ G}
    {ψ ψ' : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M} :
    thetaGroupMk x ψ = thetaGroupMk x ψ' ↔ ψ = ψ' :=
  MulOpposite.op_inj.trans (thetaAutMk_inj.trans Iso.symm_eq_iff)

/-- Transport of `(x, ψ)` along an equality `x = y` of points. -/
theorem thetaGroupMk_congr {x y : 𝟙_ (Over S) ⟶ G} (h : x = y)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) :
    thetaGroupMk x ψ = thetaGroupMk y (eqToIso (by rw [h]) ≪≫ ψ) := by
  subst h
  rw [eqToIso_refl, Iso.refl_trans]

/-- **The group law.** `(x, ψ)(y, χ) = (yx, ψ ∘ t_x^* χ)`, where `t_x^* t_y^* M` is identified
with `t_{yx}^* M` through `t_{yx} = t_y ∘ t_x`. For commutative `G` this is the product
`(x + y, ψ ∘ t_x^* χ)` in additive notation. -/
theorem thetaGroupMk_mul_thetaGroupMk (x y : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M)
    (χ : (Scheme.Modules.pullback (leftTranslation y).hom.left).obj M ≅ M) :
    thetaGroupMk x ψ * thetaGroupMk y χ = thetaGroupMk (y * x)
      (((Scheme.Modules.pullbackCongr
          (by rw [← Over.comp_left, leftTranslation_hom_comp_leftTranslation_hom])).app M).symm ≪≫
        ((Scheme.Modules.pullbackComp _ _).app M).symm ≪≫
        (Scheme.Modules.pullback (leftTranslation x).hom.left).mapIso χ ≪≫ ψ) := by
  refine (MulOpposite.op_mul _ _).symm.trans
    ((congrArg MulOpposite.op (thetaAutMk_mul y x χ.symm ψ.symm)).trans
      (congrArg (fun φ ↦ MulOpposite.op (thetaAutMk (y * x) φ)) ?_))
  ext1
  simp

variable (M) in
/-- The inclusion `φ ↦ (1, φ)` of the automorphisms of `M` into its theta group, where `φ` is read
as an isomorphism `t_1^* M ≅ M` (`autToThetaGroup_eq_thetaGroupMk`). For a line bundle
`L` the automorphisms are the multiplications by the global units `c` of `Γ(G, 𝒪_G)`, and `c` acts
on the theta group by `(x, ψ) ↦ (x, c ψ)` (`autToThetaGroup_mul_thetaGroupMk`). -/
noncomputable def autToThetaGroup : Aut M →* thetaGroup M :=
  -- The domain is named explicitly: the fibre category of `Descent.modulesPseudofunctor` is
  -- `G.left.Modules` only up to unfolding, and instance search does not see through it.
  (MonoidHom.op (M := Aut M) (CoGrothendieck.autOverFiber
    (F := Descent.modulesPseudofunctor.{u}) M (leftTranslationAut G).range)).comp
      (MulEquiv.inv' (Aut M)).toMonoidHom

private theorem unop_autToThetaGroup (φ : Aut M) :
    (autToThetaGroup M φ).unop =
      CoGrothendieck.autOverFiber (F := Descent.modulesPseudofunctor.{u}) M _ (φ⁻¹ : Aut M) :=
  rfl

/-- The automorphism of `(G, M)` underlying the element `(1, φ)` is the image of `φ⁻¹` under the
inclusion of the fibre. -/
@[simp]
theorem coe_unop_autToThetaGroup (φ : Aut M) :
    ((autToThetaGroup M φ).unop : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u})) =
      (CoGrothendieck.ι Descent.modulesPseudofunctor.{u} G.left).mapAut M (φ⁻¹ : Aut M) :=
  (congrArg Subtype.val (unop_autToThetaGroup φ)).trans
    (CoGrothendieck.coe_autOverFiber (F := Descent.modulesPseudofunctor.{u}) (x := M) (φ⁻¹ : Aut M))

/-- The automorphisms of `M` embed into its theta group. -/
theorem autToThetaGroup_injective : Function.Injective (autToThetaGroup M) :=
  fun φ φ' h ↦ inv_injective (CoGrothendieck.autOverFiber_injective _ _
    (((unop_autToThetaGroup φ).symm.trans (congrArg MulOpposite.unop h)).trans
      (unop_autToThetaGroup φ')))

/-- The element `(1, φ)` is `thetaGroupMk 1 ψ` for the composite `ψ : t_1^* M ≅ 𝟙^* M ≅ M ≅ M` of
`t_1 = 𝟙` and `φ`. -/
theorem autToThetaGroup_eq_thetaGroupMk (φ : Aut M) :
    autToThetaGroup M φ = thetaGroupMk 1
      (((Scheme.Modules.pullbackCongr
          (by rw [leftTranslation_one_hom, Over.id_left])).app M).symm ≪≫
        (Scheme.Modules.pullbackId _).app M ≪≫ φ.asIso) := by
  refine MulOpposite.unop_injective ((unop_autToThetaGroup φ).trans
    ((autOverFiber_eq_thetaAutMk (φ⁻¹ : Aut M)).trans (congrArg (thetaAutMk 1) ?_)))
  ext1
  simp

/-- **The identity element** of the theta group is the pair `(1, t_1^* M ≅ 𝟙^* M ≅ M)`. -/
theorem thetaGroupMk_one :
    thetaGroupMk 1
      (((Scheme.Modules.pullbackCongr
          (by rw [leftTranslation_one_hom, Over.id_left])).app M).symm ≪≫
        (Scheme.Modules.pullbackId _).app M) = (1 : thetaGroup M) := by
  refine Eq.trans ?_ ((autToThetaGroup_eq_thetaGroupMk (M := M) 1).symm.trans
    (map_one (autToThetaGroup M)))
  rw [thetaGroupMk_inj]
  ext1
  simp

/-- The comparison of isomorphisms behind `autToThetaGroup_mul_thetaGroupMk`, for arbitrary
descriptions `e` of the identity of `X` and `c` of the composite `e ≫ b`. -/
private theorem autToThetaGroup_mul_thetaGroupMk_aux {X : Scheme.{u}} {M : X.Modules}
    {e b c : X ⟶ X} (he : 𝟙 X = e) (hc : e ≫ b = c) (hbc : c = b)
    (ψ : (Scheme.Modules.pullback b).obj M ≅ M) (φ : M ≅ M) :
    eqToIso (by rw [hbc]) ≪≫ ((Scheme.Modules.pullbackCongr hc).app M).symm ≪≫
        ((Scheme.Modules.pullbackComp e b).app M).symm ≪≫
        (Scheme.Modules.pullback e).mapIso ψ ≪≫
        ((Scheme.Modules.pullbackCongr he).app M).symm ≪≫ (Scheme.Modules.pullbackId X).app M ≪≫
          φ =
      ψ ≪≫ φ := by
  subst he hc
  ext1
  simp [Scheme.Modules.pullbackCongr, Scheme.Modules.pseudofunctor_right_unitality_app_assoc]

/-- **Automorphisms of `M` act on the left** by `(1, φ)(x, ψ) = (x, φ ∘ ψ)`. -/
@[simp]
theorem autToThetaGroup_mul_thetaGroupMk (φ : Aut M) (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) :
    autToThetaGroup M φ * thetaGroupMk x ψ = thetaGroupMk x (ψ ≪≫ φ.asIso) := by
  rw [autToThetaGroup_eq_thetaGroupMk, thetaGroupMk_mul_thetaGroupMk,
    thetaGroupMk_congr (_root_.mul_one x), thetaGroupMk_inj]
  exact autToThetaGroup_mul_thetaGroupMk_aux _ _ (by rw [_root_.mul_one]) ψ φ.asIso

/-- The comparison of isomorphisms behind `thetaGroupMk_mul_autToThetaGroup`, for arbitrary
descriptions `e` of the identity of `X` and `c` of the composite `b ≫ e`. -/
private theorem thetaGroupMk_mul_autToThetaGroup_aux {X : Scheme.{u}} {M : X.Modules}
    {e b c : X ⟶ X} (he : 𝟙 X = e) (hc : b ≫ e = c) (hbc : c = b)
    (ψ : (Scheme.Modules.pullback b).obj M ≅ M) (φ : M ≅ M) :
    eqToIso (by rw [hbc]) ≪≫ ((Scheme.Modules.pullbackCongr hc).app M).symm ≪≫
        ((Scheme.Modules.pullbackComp b e).app M).symm ≪≫
        (Scheme.Modules.pullback b).mapIso (((Scheme.Modules.pullbackCongr he).app M).symm ≪≫
          (Scheme.Modules.pullbackId X).app M ≪≫ φ) ≪≫ ψ =
      (Scheme.Modules.pullback b).mapIso φ ≪≫ ψ := by
  subst he hc
  ext1
  simp [Scheme.Modules.pullbackCongr, Scheme.Modules.pseudofunctor_left_unitality_app_assoc]

/-- **Automorphisms of `M` act on the right** by `(x, ψ)(1, φ) = (x, ψ ∘ t_x^* φ)`. -/
@[simp]
theorem thetaGroupMk_mul_autToThetaGroup (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) (φ : Aut M) :
    thetaGroupMk x ψ * autToThetaGroup M φ =
      thetaGroupMk x
        ((Scheme.Modules.pullback (leftTranslation x).hom.left).mapIso φ.asIso ≪≫ ψ) := by
  rw [autToThetaGroup_eq_thetaGroupMk, thetaGroupMk_mul_thetaGroupMk,
    thetaGroupMk_congr (_root_.one_mul x), thetaGroupMk_inj]
  exact thetaGroupMk_mul_autToThetaGroup_aux _ _ (by rw [_root_.one_mul]) ψ φ.asIso

/-- The comparison of isomorphisms behind `inv_thetaGroupMk`: the cancellation of
`t_{x⁻¹}^* ψ` against its inverse, for arbitrary descriptions `c` of `a ≫ b` and `e` of the
identity of `X`. -/
private theorem inv_thetaGroupMk_aux {X : Scheme.{u}} {M : X.Modules}
    {a b c e : X ⟶ X} (hc : a ≫ b = c) (hd : a ≫ b = 𝟙 X) (he : 𝟙 X = e) (hce : e = c)
    (ψ : (Scheme.Modules.pullback b).obj M ≅ M) :
    eqToIso (by rw [hce]) ≪≫ ((Scheme.Modules.pullbackCongr hc).app M).symm ≪≫
        ((Scheme.Modules.pullbackComp a b).app M).symm ≪≫
        (Scheme.Modules.pullback a).mapIso ψ ≪≫ ((Scheme.Modules.pullback a).mapIso ψ).symm ≪≫
        (Scheme.Modules.pullbackCompIsoId hd).app M =
      ((Scheme.Modules.pullbackCongr he).app M).symm ≪≫ (Scheme.Modules.pullbackId X).app M := by
  subst hc he
  ext1
  simp [Scheme.Modules.pullbackCongr]

/-- **Inverses.** `(x, ψ)⁻¹ = (x⁻¹, χ)`, where `χ : t_{x⁻¹}^* M ≅ M` is the inverse of
`t_{x⁻¹}^* ψ : t_{x⁻¹}^* t_x^* M ≅ t_{x⁻¹}^* M` followed by the identification
`t_{x⁻¹}^* t_x^* M ≅ M` of `Scheme.Modules.pullbackCompIsoId` for `t_x ∘ t_{x⁻¹} = 𝟙`. -/
theorem inv_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) :
    (thetaGroupMk x ψ)⁻¹ = thetaGroupMk x⁻¹
      (((Scheme.Modules.pullback (leftTranslation x⁻¹).hom.left).mapIso ψ).symm ≪≫
        (Scheme.Modules.pullbackCompIsoId
          (by rw [← leftTranslation_inv]; exact Over.inv_left_hom_left _)).app M) := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [thetaGroupMk_mul_thetaGroupMk, ← thetaGroupMk_one,
    thetaGroupMk_congr (_root_.mul_inv_cancel x), thetaGroupMk_inj]
  exact inv_thetaGroupMk_aux _ _ _ (by rw [_root_.mul_inv_cancel]) ψ

/-! ### Elements as pairs -/

/-- The point `x` of an element `(x, ψ)` of the theta group. It reverses products
(`thetaGroupPoint_mul`); for commutative `G` it is the homomorphism `thetaGroupPointHom`. -/
noncomputable def thetaGroupPoint (a : thetaGroup M) : 𝟙_ (Over S) ⟶ G :=
  thetaAutPoint a.unop

/-- An element of the theta group lies over the translation by its point. -/
theorem leftTranslation_thetaGroupPoint_hom_left (a : thetaGroup M) :
    (leftTranslation (thetaGroupPoint a)).hom.left = a.unop.val.asIso.hom.base :=
  leftTranslation_thetaAutPoint_hom_left a.unop

/-- The point of an element of the theta group is the unique point whose translation underlies
it. -/
theorem thetaGroupPoint_eq_iff {a : thetaGroup M} {x : 𝟙_ (Over S) ⟶ G} :
    thetaGroupPoint a = x ↔ (leftTranslation x).hom.left = a.unop.val.asIso.hom.base :=
  thetaAutPoint_eq_iff

/-- The point of `(x, ψ)` is `x`. -/
@[simp]
theorem thetaGroupPoint_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) :
    thetaGroupPoint (thetaGroupMk x ψ) = x :=
  thetaAutPoint_thetaAutMk x ψ.symm

/-- The point of a product is the product of the points in the reverse order. -/
@[simp]
theorem thetaGroupPoint_mul (a b : thetaGroup M) :
    thetaGroupPoint (a * b) = thetaGroupPoint b * thetaGroupPoint a :=
  map_mul thetaAutPoint b.unop a.unop

/-- The point of the identity is the unit point. -/
@[simp]
theorem thetaGroupPoint_one : thetaGroupPoint (1 : thetaGroup M) = 1 :=
  map_one thetaAutPoint

/-- The point of an inverse is the inverse of the point. -/
@[simp]
theorem thetaGroupPoint_inv (a : thetaGroup M) :
    thetaGroupPoint a⁻¹ = (thetaGroupPoint a)⁻¹ :=
  map_inv thetaAutPoint a.unop

/-- **Exactness in the middle.** An element of the theta group lies over the unit point exactly
when it comes from an automorphism of `M`. -/
theorem thetaGroupPoint_eq_one_iff {a : thetaGroup M} :
    thetaGroupPoint a = 1 ↔ a ∈ (autToThetaGroup M).range := by
  have h : thetaAutPoint a.unop = 1 ↔
      ∃ φ : Aut M,
        CoGrothendieck.autOverFiber (F := Descent.modulesPseudofunctor.{u}) M _ φ = a.unop :=
    MonoidHom.mem_ker.symm.trans ((SetLike.ext_iff.1 (CoGrothendieck.ker_autOverProj
      (F := Descent.modulesPseudofunctor.{u}) M leftTranslationAut_injective) a.unop).trans
        (MonoidHom.mem_range (G := Aut M)))
  -- Reindex the witness by inversion: `(1, φ)` is the image of `φ⁻¹` under `autOverFiber`.
  refine (h.trans ((Equiv.inv (Aut M)).exists_congr' fun φ ↦ ?_)).trans MonoidHom.mem_range.symm
  rw [Equiv.inv_symm, Equiv.inv_apply]
  exact (MulOpposite.unop_inj.symm.trans
    (iff_of_eq (congrArg (· = a.unop) (unop_autToThetaGroup φ)))).symm

/-- The automorphisms of `M` lie over the unit point. -/
@[simp]
theorem thetaGroupPoint_autToThetaGroup (φ : Aut M) :
    thetaGroupPoint (autToThetaGroup M φ) = 1 :=
  thetaGroupPoint_eq_one_iff.2 ⟨φ, rfl⟩

/-- The isomorphism `ψ : t_x^* M ≅ M` of an element `(x, ψ)` of the theta group, where `x` is its
point. -/
noncomputable def thetaGroupIso (a : thetaGroup M) :
    (Scheme.Modules.pullback (leftTranslation (thetaGroupPoint a)).hom.left).obj M ≅ M :=
  (thetaAutIso a.unop).symm

/-- Every element of the theta group is `(x, ψ)` for its point `x` and its isomorphism `ψ`. -/
@[simp]
theorem thetaGroupMk_thetaGroupIso (a : thetaGroup M) :
    thetaGroupMk (thetaGroupPoint a) (thetaGroupIso a) = a := by
  refine MulOpposite.unop_injective ((congrArg (thetaAutMk _) (Iso.symm_symm_eq _)).trans ?_)
  exact thetaAutMk_thetaAutIso a.unop

/-- The isomorphism of `(x, ψ)` is `ψ`, transported along the equality of its point with `x`. -/
@[simp]
theorem thetaGroupIso_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) :
    thetaGroupIso (thetaGroupMk x ψ) = eqToIso (by rw [thetaGroupPoint_thetaGroupMk]) ≪≫ ψ :=
  thetaGroupMk_inj.1 ((thetaGroupMk_thetaGroupIso _).trans
    (thetaGroupMk_congr (thetaGroupPoint_thetaGroupMk x ψ).symm ψ))

/-- **The image of the projection.** An `S`-point `x` of `G` is the point of an element of the
theta group of `M` exactly when `t_x^* M ≅ M`. -/
theorem mem_range_thetaGroupPoint_iff {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ Set.range (thetaGroupPoint (M := M)) ↔
      Nonempty ((Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ⟨thetaGroupMk x ψ, thetaGroupPoint_thetaGroupMk x ψ⟩⟩
  have h := (CoGrothendieck.mem_range_autOverProj_iff (F := Descent.modulesPseudofunctor.{u}) M
    leftTranslationAut_injective (leftTranslationAut_apply_asIso_hom x)).1 ⟨a.unop, ha⟩
  exact h.map Iso.symm

/-- For a line bundle `L`, an `S`-point `x` of `G` is the point of an element of the theta group
exactly when translation by `x` fixes the class of `L`. -/
theorem mem_range_thetaGroupPoint_iff_pullback {L : InvertibleSheaf G.left}
    {x : 𝟙_ (Over S) ⟶ G} :
    x ∈ Set.range (thetaGroupPoint (M := L.obj)) ↔
      LineBundleClass.pullback (leftTranslation x).hom.left (.mk L) = .mk L := by
  rw [mem_range_thetaGroupPoint_iff, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj]

/-- For a line bundle `L`, the point of an element of the theta group is in the kernel `K(L)(S)` of
the pairing of the class of `L`. -/
theorem mem_pairingKernel_of_mem_range_thetaGroupPoint {L : InvertibleSheaf G.left}
    {x : 𝟙_ (Over S) ⟶ G} (hx : x ∈ Set.range (thetaGroupPoint (M := L.obj))) :
    x ∈ LineBundleClass.pairingKernel (.mk L) (𝟙_ (Over S)) :=
  LineBundleClass.mem_pairingKernel_of_pullback_leftTranslation_eq
    (mem_range_thetaGroupPoint_iff_pullback.1 hx)

/-- For a line bundle `L` and an `S`-point `x` of `G` with `x^*[L] = 1^*[L]`, for instance when the
Picard group of `S` is trivial, `x` is the point of an element of the theta group exactly when it is
in the kernel `K(L)(S)` of the pairing of the class of `L`. -/
theorem mem_range_thetaGroupPoint_iff_mem_pairingKernel {L : InvertibleSheaf G.left}
    {x : 𝟙_ (Over S) ⟶ G}
    (h : LineBundleClass.pullback x.left (.mk L) =
      LineBundleClass.pullback (1 : 𝟙_ (Over S) ⟶ G).left (.mk L)) :
    x ∈ Set.range (thetaGroupPoint (M := L.obj)) ↔
      x ∈ LineBundleClass.pairingKernel (.mk L) (𝟙_ (Over S)) := by
  rw [mem_range_thetaGroupPoint_iff_pullback,
    LineBundleClass.mem_pairingKernel_iff_pullback_leftTranslation h]

/-! ### The automorphism of `(G, M)` underlying an element -/

/-- The automorphism of `(G, M)` underlying an element of the theta group, as a morphism of the
Grothendieck construction. -/
noncomputable def thetaGroupHom (a : thetaGroup M) :
    (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}) ⟶ ⟨G.left, M⟩ :=
  a.unop.val.asIso.hom

/-- The definition of `thetaGroupHom` from the automorphism that realizes the element. -/
theorem thetaGroupHom_def (a : thetaGroup M) : thetaGroupHom a = a.unop.val.asIso.hom :=
  (rfl)

instance (a : thetaGroup M) : IsIso (thetaGroupHom a) := by
  unfold thetaGroupHom; infer_instance

/-- An element of the theta group is determined by its automorphism of `(G, M)`. -/
theorem thetaGroupHom_injective : Function.Injective (thetaGroupHom (M := M)) :=
  fun _ _ h ↦ MulOpposite.unop_injective (Subtype.ext (Aut.ext (Iso.ext h)))

/-- Two elements of the theta group are equal exactly when their automorphisms of `(G, M)` are. -/
@[simp]
theorem thetaGroupHom_inj {a b : thetaGroup M} : thetaGroupHom a = thetaGroupHom b ↔ a = b :=
  thetaGroupHom_injective.eq_iff

/-- The unit of the theta group is the identity of `(G, M)`. -/
@[simp]
theorem thetaGroupHom_one : thetaGroupHom (1 : thetaGroup M) = 𝟙 _ := by
  simp [thetaGroupHom_def]

/-- The product in the theta group is the composition of morphisms, in diagrammatic order. -/
@[simp, reassoc]
theorem thetaGroupHom_mul (a b : thetaGroup M) :
    thetaGroupHom (a * b) = thetaGroupHom a ≫ thetaGroupHom b := by
  simp [thetaGroupHom_def]

/-- The automorphism of an inverse is the inverse automorphism. -/
@[simp]
theorem thetaGroupHom_inv (a : thetaGroup M) : thetaGroupHom a⁻¹ = inv (thetaGroupHom a) :=
  IsIso.eq_inv_of_hom_inv_id (by rw [← thetaGroupHom_mul, mul_inv_cancel, thetaGroupHom_one])

/-- The automorphism underlying `(x, ψ)` is the translation by `x` with `ψ⁻¹` on the modules. -/
theorem thetaGroupHom_thetaGroupMk (x : 𝟙_ (Over S) ⟶ G)
    (ψ : (Scheme.Modules.pullback (leftTranslation x).hom.left).obj M ≅ M) :
    thetaGroupHom (thetaGroupMk x ψ) = (CoGrothendieck.autMk (leftTranslationAut G x)
      (ψ.symm ≪≫
        eqToIso (modulesPseudofunctor_map_leftTranslationAut_obj x M).symm)).asIso.hom := by
  rw [thetaGroupHom_def, coe_unop_thetaGroupMk]

/-- The automorphism of an element lies over the translation by its point. -/
@[simp]
theorem thetaGroupHom_base (a : thetaGroup M) :
    (thetaGroupHom a).base = (leftTranslation (thetaGroupPoint a)).hom.left := by
  rw [thetaGroupHom_def]
  exact (leftTranslation_thetaGroupPoint_hom_left a).symm

/-- An automorphism of `(G, M)` over the translation by `x` comes from an element of the theta group
with point `x`. -/
theorem exists_thetaGroupHom_eq {α : (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}) ⟶
    ⟨G.left, M⟩} [IsIso α] {x : 𝟙_ (Over S) ⟶ G} (h : α.base = (leftTranslation x).hom.left) :
    ∃ a : thetaGroup M, thetaGroupHom a = α ∧ thetaGroupPoint a = x := by
  refine ⟨.op ⟨.of (asIso α), mem_thetaGroupAut_iff.2 ⟨x, by simpa using h.symm⟩⟩,
    by simp [thetaGroupHom_def], thetaGroupPoint_eq_iff.2 ?_⟩
  simpa using h.symm

/-- The element `(1, φ)` of the theta group is the automorphism `(𝟙, φ⁻¹)` of `(G, M)`. -/
@[simp]
theorem thetaGroupHom_autToThetaGroup (φ : Aut M) :
    thetaGroupHom (autToThetaGroup M φ) =
      (CoGrothendieck.ι Descent.modulesPseudofunctor.{u} G.left).map φ.asIso.inv := by
  -- As in `thetaAutMk_inj`, `rw` cannot rewrite automorphisms of `(G, M)`, so the equalities are
  -- chained as terms.
  refine (thetaGroupHom_def _).trans ((congrArg
    (fun e : Aut (⟨G.left, M⟩ : ∫ᶜ Descent.modulesPseudofunctor.{u}) ↦ e.asIso.hom)
      (coe_unop_autToThetaGroup φ)).trans ?_)
  refine (congrArg Iso.hom (Functor.mapAut_apply_asIso _ _ _)).trans
    ((Functor.mapIso_hom _ _).trans (congrArg _ ?_))
  exact (congrArg Iso.hom (Aut.inv_asIso M φ)).trans (Iso.symm_hom _)

/-! ### The projection to the points of a commutative group scheme -/

section Point

variable [IsCommMonObj G]

variable (M) in
/-- The projection `(x, ψ) ↦ x` from the theta group of `M` to the `S`-points of a commutative
group scheme `G`, a homomorphism by commutativity of the points. -/
noncomputable def thetaGroupPointHom : thetaGroup M →* (𝟙_ (Over S) ⟶ G) :=
  thetaAutPoint.fromOpposite fun _ _ ↦ Commute.all _ _

/-- The homomorphism `thetaGroupPointHom M` is the point map. -/
@[simp]
theorem coe_thetaGroupPointHom : ⇑(thetaGroupPointHom M) = thetaGroupPoint :=
  (rfl)

/-- **Exactness of `1 → Aut M → G(M) → G(S)` in the middle.** -/
theorem ker_thetaGroupPointHom :
    (thetaGroupPointHom M).ker = (autToThetaGroup M).range := by
  ext a
  rw [MonoidHom.mem_ker, coe_thetaGroupPointHom, thetaGroupPoint_eq_one_iff]

/-- **The image of the projection lies in `K(L)`.** For a line bundle `L`, the image of the
projection from the theta group of `L` to `G(S)` is contained in the kernel `K(L)(S)` of the pairing
of the class of `L`. -/
theorem range_thetaGroupPointHom_le_pairingKernel (L : InvertibleSheaf G.left) :
    (thetaGroupPointHom L.obj).range ≤ LineBundleClass.pairingKernel (.mk L) (𝟙_ (Over S)) := by
  rintro x ⟨a, rfl⟩
  exact mem_pairingKernel_of_mem_range_thetaGroupPoint ⟨a, rfl⟩

/-- **The image of the projection is `K(L)`.** Over a base with trivial Picard group, for instance
the spectrum of a field or of a local ring, the image of the projection from the theta group of a
line bundle `L` to `G(S)` is the group `K(L)(S)`, the kernel of the pairing of the class of `L`. -/
theorem range_thetaGroupPointHom_eq_pairingKernel [Subsingleton (LineBundleClass S)]
    (L : InvertibleSheaf G.left) :
    (thetaGroupPointHom L.obj).range = LineBundleClass.pairingKernel (.mk L) (𝟙_ (Over S)) := by
  -- The unit of `Over S` lies over `S` itself.
  have : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) := ‹Subsingleton (LineBundleClass S)›
  ext x
  rw [MonoidHom.mem_range, ← Set.mem_range, coe_thetaGroupPointHom,
    mem_range_thetaGroupPoint_iff_mem_pairingKernel (Subsingleton.elim _ _)]

end Point

end TauCeti.AlgebraicGeometry

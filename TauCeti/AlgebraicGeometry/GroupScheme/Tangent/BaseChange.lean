/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Tangent.Line
import TauCeti.CategoryTheory.Monoidal.Cartesian.Hom
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Tangent lines under base change

Let `G` be a commutative group scheme over `S` with an action `ρ` of `O`, and `f : S' ⟶ S`. A
tangent line of `G` over a point `s ≫ f`, for `s : Spec B ⟶ S'`
(`TauCeti.GroupScheme.IsTangentLine`), gives a tangent line of the base change of `G` along `f`
over `s`, with the base-changed action and the same character `χ` and element `b`. The points of
the base change over `Spec B[ε]` are identified by the pullback adjunction with the points of `G`
over the same scheme viewed over `S`. This identification respects the tangent vectors, the
substitutions `ε ↦ c ε` and the actions, for any action on the base change whose endomorphisms are
the base changes of those of `ρ`, such as
`TauCeti.GroupScheme.endBaseChange` for abelian schemes.

For a theta family `X` over `S` and an object `y : T ⟶ S`, this moves the tangent line which the
signature condition of `X` gives at the point `t ≫ y` of `S` to the abelian scheme of `y` at `t`.

## Main results

* `TauCeti.GroupScheme.IsTangentLine.exists_isTangentLine_baseChange`: tangent lines pull back
  along base change.
-/

public section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open TauCeti.AlgebraicGeometry (dualNumberScale dualNumberScale_left)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} {B : CommRingCat.{u}} {S' : Scheme.{u}} (f : S' ⟶ S)
  (s : Spec B ⟶ S')

section MonObj

variable [MonObj G]

variable (G) in
/-- The points of the base change of `G` along `f` over `Spec B[ε]` (via `s`) are the points of
`G` over `Spec B[ε]` (via `s ≫ f`). -/
private noncomputable def tangentEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶
        (Over.pullback f).obj G) ≃*
      (Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s ≫ f) ⟶ G) :=
  let t := Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s
  let e := Over.mapMkIso (p := f)
    (Z := Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s ≫ f)) t (Category.assoc _ _ _)
  ((Over.mapPullbackAdj f).homMulEquivOfMonObj (Over.mk t) G).symm.trans
    (Hom.mulEquivCongrLeft e G)

private theorem tangentEquiv_apply_left (p) :
    (tangentEquiv G f s p).left = p.left ≫ Limits.pullback.fst G.hom f := by
  simp only [tangentEquiv, MulEquiv.trans_apply, Hom.mulEquivCongrLeft_apply, Over.comp_left,
    Over.mapMkIso_inv_left, Category.id_comp, Adjunction.homMulEquivOfMonObj_symm_apply,
    Over.mapPullbackAdj_homEquiv_symm_left]

/-- `tangentEquiv` is compatible with endomorphisms of `G` and their base changes. -/
private theorem tangentEquiv_comp_map (p) (φ : G ⟶ G) :
    tangentEquiv G f s (p ≫ (Over.pullback f).map φ) = tangentEquiv G f s p ≫ φ := by
  ext : 1
  simp only [tangentEquiv_apply_left, Over.comp_left, Category.assoc,
    (Over.isPullback_pullback_map_left f φ).w]

/-- `tangentEquiv` is compatible with the substitutions `ε ↦ c ε`. -/
private theorem tangentEquiv_dualNumberScale (c : B) (p) :
    tangentEquiv G f s (dualNumberScale s c ≫ p) =
      dualNumberScale (s ≫ f) c ≫ tangentEquiv G f s p := by
  ext : 1
  simp only [tangentEquiv_apply_left, Over.comp_left, dualNumberScale_left, Category.assoc]

end MonObj

variable [GrpObj G]

/-- `tangentEquiv` preserves and reflects tangent vectors. -/
private theorem mem_infinitesimalPoints_iff_tangentEquiv (p) :
    p ∈ infinitesimalPoints _ (Spec.map (CommRingCat.ofHom
        (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ↔
      tangentEquiv G f s p ∈ infinitesimalPoints G (Spec.map (CommRingCat.ofHom
        (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s ≫ f) := by
  -- The points of `G` in the criterion start at `Over.mk (r ≫ f)` for `r : Spec B[ε] ⟶ S'`, and the
  -- adjunction is about points that start at `(Over.map f).obj (Over.mk r)`. The two agree by
  -- definition (`Over.map_obj_left`, `Over.map_obj_hom`).
  rw [← homEquiv_symm_mem_infinitesimalPoints_iff f, mem_infinitesimalPoints_iff_left,
    mem_infinitesimalPoints_iff_left]
  rw [← map_one (tangentEquiv G f s), ← (Over.mapPullbackAdj f).homEquiv_symm_one
    (T := Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)) (P := G)]
  simp only [tangentEquiv_apply_left, Over.mapPullbackAdj_homEquiv_symm_left]

variable [IsCommMonObj G] {O : Type*} [Semiring O] {ρ : O →+* End (CommGrp.mk G)}

/-- **Tangent lines pull back.** A tangent line of `G` over `s ≫ f`, on which `O` acts through
`χ` and into which `ρ b` maps all tangent vectors, gives one of the base change of `G` along `f`
over `s`, for any action `ρ'` on the base change that is the base change of `ρ`. -/
theorem IsTangentLine.exists_isTangentLine_baseChange {χ : O → B} {b : O} {L}
    (hL : IsTangentLine ρ (s ≫ f) χ b L)
    (ρ' : O →+* End ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)))
    (hρ' : ∀ a, (ρ' a).asHom.hom.hom.hom = (Over.pullback f).map (ρ a).asHom.hom.hom.hom) :
    ∃ L', @IsTangentLine S' ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)).X _
      ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)).comm O _ ρ' B s χ b L' := by
  -- `tangentEquiv` is stated for `(Over.pullback f).obj G`, while `IsTangentLine` and `ρ'` use
  -- `G'`. These objects and their group structures agree by definition
  -- (`Functor.mapCommGrp_obj_X`, `Functor.mapCommGrp_obj_grp_one`,
  -- `Functor.mapCommGrp_obj_grp_mul`). Only `e` and its laws `he_map`, `he_scale` and `he_mem` use
  -- this.
  let G' := ((Over.pullback f).mapCommGrp.obj (CommGrp.mk G)).X
  let e : (Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ G') ≃*
      (Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s ≫ f) ⟶ G) := tangentEquiv G f s
  have he_map (a : O) (p) : e (p ≫ (ρ' a).asHom.hom.hom.hom) = e p ≫ (ρ a).asHom.hom.hom.hom := by
    rw [hρ']
    exact tangentEquiv_comp_map f s p _
  have he_scale (c : B) (p) : e (dualNumberScale s c ≫ p) = dualNumberScale (s ≫ f) c ≫ e p :=
    tangentEquiv_dualNumberScale f s c p
  have he_mem (p) : p ∈ infinitesimalPoints G' (Spec.map (CommRingCat.ofHom
        (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ↔
      e p ∈ infinitesimalPoints G (Spec.map (CommRingCat.ofHom
        (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s ≫ f) :=
    mem_infinitesimalPoints_iff_tangentEquiv f s p
  -- The tangent line over `s` is `e⁻¹ ∘ L`.
  let L' : Multiplicative B →* infinitesimalPoints G'
      (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
      (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) :=
    { toFun c := ⟨e.symm (L c).val, (he_mem _).2 (by simp)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a c := Subtype.ext (by simp) }
  -- `L' c` is `e.symm (L c)` by definition of `L'` (`MonoidHom.coe_mk`, `OneHom.coe_mk`).
  have he_L' (c) : e (L' c).val = (L c).val := e.apply_symm_apply _
  refine ⟨L', ⟨fun a c h ↦ ?_, fun a c ↦ ?_, fun c d ↦ ?_, fun v hv ↦ ?_⟩⟩
  · exact hL.injective (Subtype.ext (by rw [← he_L', ← he_L', h]))
  · apply e.injective
    rw [he_map, he_L', he_L', hL.comp_asHom]
  · apply e.injective
    rw [he_scale, he_L', he_L', hL.dualNumberScale_comp]
  · obtain ⟨c, hc⟩ := hL.exists_comp_asHom_eq _ ((he_mem v).1 hv)
    exact ⟨c, e.injective (by rw [he_map, he_L', hc])⟩

end TauCeti.GroupScheme

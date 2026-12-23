/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The action over the target of an invariant morphism

Let a monoid object `M` of `Over S` act on `Y`, and let `q : Y ⟶ X` be a morphism over `S` which is
invariant, `q (g • y) = q y`. Then the base change of `M` to `X` acts on `Y` over `X`
(`CategoryTheory.Over.modObjMkLeft`), by the given action on points
(`CategoryTheory.Over.modObjMkLeft_smul_left`). This action is simply transitive exactly when the
square with sides `(g, y) ↦ g • y`, `(g, y) ↦ y` and twice `q` is a pullback
(`CategoryTheory.Over.isIso_leftSMul_modObjMkLeft_iff`).

For a group object `M`, `CategoryTheory.GrothendieckTopology.isTorsor_modObjMkLeft_iff` says when
`Y` is a torsor over `X` under this action.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Obj

attribute [local instance] Over.cartesianMonoidalCategory

noncomputable section

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {S : C} {M X Y : Over S}

/-- The point of `Y` over `S` underlying a point of `Over.mk q.left` over `X`. -/
private abbrev basePoint (q : Y ⟶ X) {T : Over X.left} (y : T ⟶ Over.mk q.left) :
    (Over.map X.hom).obj T ⟶ Y :=
  (Over.map X.hom).map y ≫ (mapMkIso q.left (Over.w q)).hom

private theorem basePoint_injective (q : Y ⟶ X) {T : Over X.left} :
    Function.Injective (basePoint q (T := T)) := fun x y h ↦ by
  ext
  simpa using congrArg (·.left) h

private theorem basePoint_comp (q : Y ⟶ X) {T : Over X.left} (y : T ⟶ Over.mk q.left) :
    basePoint q y ≫ q = Over.homMk T.hom := by
  ext
  simpa using Over.w y

private theorem basePoint_homMk (q : Y ⟶ X) {T : Over S} (y : T ⟶ Y) (r : T ⟶ X)
    (h : y ≫ q = r) :
    basePoint q (T := Over.mk r.left) (Over.homMk y.left (by simp [← h])) =
      (mapMkIso r.left (Over.w r)).hom ≫ y := by
  ext
  simp only [Over.comp_left, Over.map_map_left, Over.homMk_left, mapMkIso_hom_left]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable [HasPullbacks C]

/-- The graph of `q`, as a morphism over `X`. -/
private abbrev graph (q : Y ⟶ X) : Over.mk q.left ⟶ (Over.pullback X.hom).obj Y :=
  (Over.mapPullbackAdj X.hom).homEquiv _ _ (mapMkIso q.left (Over.w q)).hom

private theorem homEquiv_symm_comp_graph (q : Y ⟶ X) {T : Over X.left}
    (y : T ⟶ Over.mk q.left) :
    ((Over.mapPullbackAdj X.hom).homEquiv _ _).symm (y ≫ graph q) = basePoint q y := by
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]

private instance (q : Y ⟶ X) : Mono (graph q) :=
  ⟨fun x y h ↦ basePoint_injective q <| by
    rw [← homEquiv_symm_comp_graph, h, homEquiv_symm_comp_graph]⟩

variable [MonObj M] [ModObj M Y]

/-- The morphism `(g, y) ↦ g • y` over `S`, for `g` a point of the base change of `M` to `X` and `y`
a point of `Y` over `X`. -/
private abbrev baseSMul (q : Y ⟶ X) :
    (Over.map X.hom).obj ((Over.pullback X.hom).obj M ⊗ Over.mk q.left) ⟶ Y :=
  ((Over.mapPullbackAdj X.hom).homEquiv _ _).symm
      (fst ((Over.pullback X.hom).obj M) (Over.mk q.left)) •
    basePoint q (snd ((Over.pullback X.hom).obj M) _)

private theorem baseSMul_left_comp (q : Y ⟶ X) (hq : γ[M,Y] ≫ q = snd M Y ≫ q) :
    (baseSMul (M := M) q).left ≫ q.left =
      ((Over.pullback X.hom).obj M ⊗ Over.mk q.left).hom := by
  rw [← Over.comp_left, baseSMul, Hom.smul_def, Category.assoc, hq, lift_snd_assoc, basePoint_comp]
  exact Over.homMk_left _ _

private theorem homMk_baseSMul_comp_graph (q : Y ⟶ X) (hq : γ[M,Y] ≫ q = snd M Y ≫ q) :
    letI := (Over.pullback X.hom).modObjObj M Y
    (Over.homMk (baseSMul q).left (baseSMul_left_comp q hq) :
      (Over.pullback X.hom).obj M ⊗ Over.mk q.left ⟶ Over.mk q.left) ≫ graph q =
        (Over.pullback X.hom).obj M ◁ graph q ≫
          γ[(Over.pullback X.hom).obj M,(Over.pullback X.hom).obj Y] := by
  let := (Over.pullback X.hom).modObjObj M Y
  have h : (Over.pullback X.hom).obj M ◁ graph q = lift (fst _ _) (snd _ _ ≫ graph q) := by
    ext <;> simp
  apply ((Over.mapPullbackAdj X.hom).homEquiv _ _).symm.injective
  rw [homEquiv_symm_comp_graph, h, ← Hom.smul_def, mapPullbackAdj_homEquiv_symm_smul,
    homEquiv_symm_comp_graph]
  ext
  simp [baseSMul]

/-- Let `M` act on `Y` over `S`, and let `q : Y ⟶ X` be invariant: `q (g • y) = q y`. Then the
base change of `M` to `X` acts on `Y`, viewed over `X` through `q`. On points it is the given
action (`CategoryTheory.Over.modObjMkLeft_smul_left`). -/
@[instance_reducible]
def modObjMkLeft (q : Y ⟶ X) (hq : γ[M,Y] ≫ q = snd M Y ≫ q) :
    ModObj ((Over.pullback X.hom).obj M) (Over.mk q.left) :=
  letI := (Over.pullback X.hom).modObjObj M Y
  TauCeti.CategoryTheory.ModObj.ofMono (graph q) _ (homMk_baseSMul_comp_graph q hq)

private theorem isModHom_graph (q : Y ⟶ X) (hq : γ[M,Y] ≫ q = snd M Y ≫ q) :
    letI := (Over.pullback X.hom).modObjObj M Y
    letI := modObjMkLeft q hq
    IsModHom ((Over.pullback X.hom).obj M) (graph q) :=
  letI := (Over.pullback X.hom).modObjObj M Y
  TauCeti.CategoryTheory.ModObj.isModHom_ofMono (graph q) _ (homMk_baseSMul_comp_graph q hq)

private theorem basePoint_smul (q : Y ⟶ X) (hq : γ[M,Y] ≫ q = snd M Y ≫ q) {T : Over X.left}
    (g : T ⟶ (Over.pullback X.hom).obj M) (y : T ⟶ Over.mk q.left) :
    letI := modObjMkLeft q hq
    basePoint q (g • y) =
      ((Over.mapPullbackAdj X.hom).homEquiv _ _).symm g • basePoint q y := by
  let := modObjMkLeft q hq
  let := (Over.pullback X.hom).modObjObj M Y
  have := isModHom_graph q hq
  rw [← homEquiv_symm_comp_graph, IsModHom.map_smul, mapPullbackAdj_homEquiv_symm_smul,
    homEquiv_symm_comp_graph]

/-- For the action `modObjMkLeft` over `X`, a point `g` of the base change of `M` sends a point `y`
of `Y` to the translate of `y` by the point of `M` over `S` corresponding to `g`. -/
@[simp]
theorem modObjMkLeft_smul_left (q : Y ⟶ X) (hq : γ[M,Y] ≫ q = snd M Y ≫ q) {T : Over X.left}
    (g : T ⟶ (Over.pullback X.hom).obj M) (y : T ⟶ Over.mk q.left) :
    letI := modObjMkLeft q hq
    (g • y).left = (((Over.mapPullbackAdj X.hom).homEquiv _ _).symm g •
      ((Over.map X.hom).map y ≫ (mapMkIso q.left (Over.w q)).hom)).left := by
  let := modObjMkLeft q hq
  rw [← basePoint_smul q hq g y]
  simp

/-- The action of the base change of `M` to `X` on `Y` over `X` is simply transitive on points, that
is, `(g, y) ↦ (g • y, y)` is an isomorphism over `X`, if and only if the kernel pair of
`q : Y ⟶ X` is `M ⊗ Y`, with projections `(g, y) ↦ g • y` and `(g, y) ↦ y`. -/
theorem isIso_leftSMul_modObjMkLeft_iff (q : Y ⟶ X) (hq : γ[M,Y] ≫ q = snd M Y ≫ q) :
    letI := modObjMkLeft q hq
    IsIso (ModObj.leftSMul ((Over.pullback X.hom).obj M) (Over.mk q.left)) ↔
      IsPullback γ[M,Y] (snd M Y) q q := by
  let := modObjMkLeft q hq
  let e (T : Over X.left) := (Over.mapPullbackAdj X.hom).homEquiv T M
  have he {T : Over X.left} (g : T ⟶ (Over.pullback X.hom).obj M) (x y : T ⟶ Over.mk q.left) :
      g • x = y ↔ (e T).symm g • basePoint q x = basePoint q y := by
    rw [← (basePoint_injective q).eq_iff, basePoint_smul q hq]
  rw [ModObj.isIso_leftSMul_iff]
  constructor
  · -- `s.fst` and `s.snd` are points of `Y` over `X`, so a unique `g` takes `s.snd` to `s.fst`.
    intro h
    have key (s : PullbackCone q q) : ∃! g : s.pt ⟶ M, g • s.snd = s.fst := by
      have h' := h (Over.mk (s.snd ≫ q).left) (Over.homMk s.snd.left)
        (Over.homMk s.fst.left (by simpa using congrArg (·.left) s.condition))
      let i := mapMkIso (s.snd ≫ q).left (Over.w (s.snd ≫ q))
      refine ((i.homFromEquiv.symm.trans (e _)).existsUnique_congr fun g ↦ ?_).2 h'
      rw [he, Equiv.trans_apply, Equiv.symm_apply_apply, basePoint_homMk q s.snd _ rfl,
        basePoint_homMk q s.fst _ s.condition, Iso.homFromEquiv_symm_apply, ← ModObj.comp_smul,
        cancel_epi]
    choose l hl hu using key
    exact ⟨⟨hq⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift (l s) s.snd)
      (fun s ↦ hl s) (fun s ↦ lift_snd _ _) fun s m h₁ h₂ ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · exact (hu s (m ≫ fst M Y) (by
            dsimp only
            rw [Hom.smul_def, ← h₂, lift_comp_fst_snd, h₁])).trans (lift_fst _ _).symm
        · exact h₂.trans (lift_snd _ _).symm⟩⟩
  · -- The point of `M` taking `x` to `y` is the first component of the lift of `(y, x)`.
    intro h T x y
    let p := h.lift (basePoint q y) (basePoint q x) (by simp only [basePoint_comp])
    have hx : p ≫ snd M Y = basePoint q x := h.lift_snd ..
    refine ⟨e T (p ≫ fst M Y), (he _ _ _).2 ?_, fun g hg ↦ (e T).symm.injective ?_⟩
    · rw [Equiv.symm_apply_apply, ← hx, Hom.smul_def, lift_comp_fst_snd]
      exact h.lift_fst ..
    · rw [Equiv.symm_apply_apply]
      have : lift ((e T).symm g) (basePoint q x) = p := h.hom_ext
        (((he _ _ _).1 hg).trans (h.lift_fst ..).symm) ((lift_snd _ _).trans hx.symm)
      rw [← this, lift_fst]

end CategoryTheory.Over

end

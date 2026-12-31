/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor

/-!
# Associativity and unit of tensoring with bimodules

For a `(D, C)`-bimodule `P` and an `(E, D)`-bimodule `Q`, tensoring a left `C`-module `F` with
the `(E, C)`-bimodule `Q ⊗_D P` is the same as tensoring first with `P` and then with `Q`:
`TauCeti.ModCat.Bimod.tensorLeftTensorIso` is the natural isomorphism
`(Q ⊗_D P) ⊗_C F ≅ Q ⊗_D (P ⊗_C F)` sending `(q ⊗ p) ⊗ y` to `q ⊗ (p ⊗ y)`. It is natural
in `Q` and `P` as well as in `F`. Tensoring with the regular bimodule `C(-, -)` is the identity:
`TauCeti.ModCat.Bimod.tensorLeftRegularIso` sends `h ⊗ y` to `F(h) y`.

Together these make the functors `tensorLeft P` compose like the bimodules: if `Q ⊗_D P` and
`P ⊗_C Q` are isomorphic to the regular bimodules, then tensoring with `P` and with `Q` are
mutually inverse equivalences of module categories, which is how invertible bimodules give
Morita equivalences.

## Implementation notes

The goals about these maps only typecheck after unfolding `tensorLeft` and the bimodule slices,
so `rw` and `simp` cannot rewrite in them: they do not even match `ConcreteCategory.comp_apply`.
The proofs therefore evaluate on pure tensors and chain the `_tmul` lemmas with `Eq.trans` and
`congrArg`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §6, p. 26 (the
  isomorphism `F ⊗_C C(-, p) ≅ F(p)`) and pp. 28–29 (associativity of the tensor product,
  isomorphism (5)).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite

namespace TauCeti.ModCat.Bimod

universe w u₁ u₂ u₃ v₁ v₂ v₃

section Assoc

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]
  [EssentiallySmall.{w} D] [EssentiallySmall.{w} C]
  (Q : Bimod.{w} E D) (P : Bimod.{w} D C) (F : ModCat.{w} C)

/-- Maps out of `(Q ⊗_D P)(e, -) ⊗_C F` agree if they agree on all `(q ⊗ p) ⊗ y`. -/
private theorem tensorObj_sliceRight_tensor_hom_ext (e : E) {A : AddCommGrpCat.{w}}
    {φ ψ : tensorObj (((tensor.obj Q).obj P).sliceRight e) F ⟶ A}
    (h : ∀ (d : D) (c : C) (q : Q.eval e d) (p : P.eval d c) (y : F.obj.obj (op c)),
      φ (ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e) c (tmul Q P e d c q p) y) =
        ψ (ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e) c (tmul Q P e d c q p) y)) :
    φ = ψ := by
  apply ModCat.tensorObj_hom_ext
  intro c t y
  -- Both sides are additive in `t`, so it suffices to compare them on pure tensors `q ⊗ p`.
  let ι : ((tensor.obj Q).obj P).eval e c ⟶ tensorObj (((tensor.obj Q).obj P).sliceRight e) F :=
    AddCommGrpCat.ofHom ((ModCat.tmulLinear (G := ((tensor.obj Q).obj P).sliceRight e)
      (F := F) c).flip y).toAddMonoidHom
  have hι : ι ≫ φ = ι ≫ ψ := tensorEval_hom_ext fun d q p ↦ h d c q p y
  exact congrArg (fun χ ↦ χ t) hι

/-- Maps out of `Q(e, -) ⊗_D (P ⊗_C F)` agree if they agree on all `q ⊗ (p ⊗ y)`. -/
private theorem tensorObj_sliceRight_tensorLeft_hom_ext (e : E) {A : AddCommGrpCat.{w}}
    {φ ψ : tensorObj (Q.sliceRight e) ((tensorLeft P).obj F) ⟶ A}
    (h : ∀ (d : D) (c : C) (q : Q.eval e d) (p : P.eval d c) (y : F.obj.obj (op c)),
      φ (ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q
          (ModCat.tmul (G := P.sliceRight d) c p y)) =
        ψ (ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q
          (ModCat.tmul (G := P.sliceRight d) c p y))) :
    φ = ψ := by
  apply ModCat.tensorObj_hom_ext
  intro d q s
  -- Both sides are additive in `s`, so it suffices to compare them on pure tensors `p ⊗ y`.
  let ι : tensorObj (P.sliceRight d) F ⟶ tensorObj (Q.sliceRight e) ((tensorLeft P).obj F) :=
    AddCommGrpCat.ofHom
      (ModCat.tmulLinear (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q).toAddMonoidHom
  have hι : ι ≫ φ = ι ≫ ψ := ModCat.tensorObj_hom_ext fun c p y ↦ h d c q p y
  exact congrArg (fun χ ↦ χ s) hι

variable {Q P F} in
/-- For `y ∈ F(c)`, the map `(Q ⊗_D P)(e, c) ⟶ Q(e, -) ⊗_D (P ⊗_C F)` sending
`q ⊗ p` to `q ⊗ (p ⊗ y)`. -/
private def assocHomAux (e : E) (c : C) (y : F.obj.obj (op c)) :
    ((tensor.obj Q).obj P).eval e c ⟶ tensorObj (Q.sliceRight e) ((tensorLeft P).obj F) :=
  tensorEvalDesc
    (fun d ↦ (ModCat.tmulLinear (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d).compl₂
      ((ModCat.tmulLinear (G := P.sliceRight d) (F := F) c).flip y))
    (fun d d' f q p ↦
      (ModCat.tmul_balance (G := Q.sliceRight e) (F := (tensorLeft P).obj F) f q
        (ModCat.tmul (G := P.sliceRight d') c p y)).trans
        (congrArg (ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q)
          (tensorLeft_obj_obj_map_tmul P F f.op c p y)))

private theorem assocHomAux_tmul (e : E) (d : D) (c : C) (q : Q.eval e d) (p : P.eval d c)
    (y : F.obj.obj (op c)) :
    assocHomAux e c y (tmul Q P e d c q p) =
      ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q
        (ModCat.tmul (G := P.sliceRight d) c p y) :=
  tensorEvalDesc_tmul _ _ d q p

private theorem assocHomAux_add (e : E) (c : C) (y y' : F.obj.obj (op c)) :
    assocHomAux (Q := Q) (P := P) e c (y + y') =
      assocHomAux e c y + assocHomAux e c y' :=
  tensorEval_hom_ext fun d q p ↦ by
    rw [AddCommGrpCat.hom_add_apply, assocHomAux_tmul, assocHomAux_tmul, assocHomAux_tmul]
    exact (congrArg (ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q)
      (ModCat.tmul_add (G := P.sliceRight d) c p y y')).trans
      (ModCat.tmul_add (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q _ _)

/-- The bilinear map `t, y ↦ assocHomAux e c y t`. -/
private def assocHomBilin (e : E) (c : C) :
    ((tensor.obj Q).obj P).eval e c →ₗ[ℤ] F.obj.obj (op c) →ₗ[ℤ]
      tensorObj (Q.sliceRight e) ((tensorLeft P).obj F) :=
  LinearMap.mk₂ ℤ (fun t y ↦ assocHomAux e c y t)
    (fun t t' _ ↦ map_add _ t t') (fun z t y ↦ map_zsmul (assocHomAux e c y).hom z t)
    (fun t y y' ↦ congrArg (fun φ ↦ φ t) (assocHomAux_add Q P F e c y y'))
    (fun z t y ↦ congrArg (fun φ ↦ φ t)
      (map_zsmul (AddMonoidHom.mk' (assocHomAux (Q := Q) (P := P) e c)
        (assocHomAux_add Q P F e c)) z y))

private theorem sliceRight_map_comp_assocHomAux (e : E) {c c' : C} (g : c ⟶ c')
    (y : F.obj.obj (op c')) :
    (((tensor.obj Q).obj P).sliceRight e).obj.map g.op.op ≫ assocHomAux e c' y =
      assocHomAux e c (F.obj.map g.op y) :=
  tensorEval_hom_ext fun d q p ↦
    (congrArg (assocHomAux e c' y) (tensor_sliceRight_map_tmul Q P e d g q p)).trans
      ((assocHomAux_tmul ..).trans (Eq.trans
        (congrArg _ (ModCat.tmul_balance (G := P.sliceRight d) (F := F) g p y))
        (assocHomAux_tmul ..).symm))

/-- The component at `e` of the associator, sending `(q ⊗ p) ⊗ y` to `q ⊗ (p ⊗ y)`. -/
private def assocHomApp (e : E) :
    tensorObj (((tensor.obj Q).obj P).sliceRight e) F ⟶
      tensorObj (Q.sliceRight e) ((tensorLeft P).obj F) :=
  ModCat.tensorDesc (fun c ↦ assocHomBilin Q P F e c)
    (fun _ _ g t y ↦ congrArg (fun φ ↦ φ t) (sliceRight_map_comp_assocHomAux Q P F e g y))

private theorem assocHomApp_tmul (e : E) (d : D) (c : C) (q : Q.eval e d) (p : P.eval d c)
    (y : F.obj.obj (op c)) :
    assocHomApp Q P F e (ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e) c
        (tmul Q P e d c q p) y) =
      ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q
        (ModCat.tmul (G := P.sliceRight d) c p y) :=
  (ModCat.tensorDesc_tmul _ _ c _ y).trans (assocHomAux_tmul ..)

variable {Q P F} in
/-- For `q ∈ Q(e, d)`, the map `P(d, -) ⊗_C F ⟶ (Q ⊗_D P)(e, -) ⊗_C F` sending `p ⊗ y` to
`(q ⊗ p) ⊗ y`. -/
private def assocInvAux (e : E) (d : D) (q : Q.eval e d) :
    tensorObj (P.sliceRight d) F ⟶ tensorObj (((tensor.obj Q).obj P).sliceRight e) F :=
  ModCat.tensorDesc
    (fun c ↦ (ModCat.tmulLinear (G := ((tensor.obj Q).obj P).sliceRight e) (F := F) c).comp
      (AddMonoidHom.mk' (tmul Q P e d c q) (tmul_add Q P e d c q)).toIntLinearMap)
    (fun _ c' g p y ↦
      (congrArg (fun x ↦ ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e) (F := F) c' x y)
        (tensor_sliceRight_map_tmul Q P e d g q p).symm).trans
        (ModCat.tmul_balance (G := ((tensor.obj Q).obj P).sliceRight e) (F := F) g _ y))

private theorem assocInvAux_tmul (e : E) (d : D) (c : C) (q : Q.eval e d) (p : P.eval d c)
    (y : F.obj.obj (op c)) :
    assocInvAux e d q (ModCat.tmul (G := P.sliceRight d) c p y) =
      ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e) c (tmul Q P e d c q p) y :=
  ModCat.tensorDesc_tmul (G := P.sliceRight d) (F := F) _ _ c p y

private theorem assocInvAux_add (e : E) (d : D) (q q' : Q.eval e d) :
    assocInvAux (P := P) (F := F) e d (q + q') = assocInvAux e d q + assocInvAux e d q' :=
  ModCat.tensorObj_hom_ext fun c p y ↦
    (assocInvAux_tmul ..).trans ((congrArg (fun x ↦ ModCat.tmul
      (G := ((tensor.obj Q).obj P).sliceRight e) (F := F) c x y) (add_tmul Q P e d c q q' p)).trans
      ((ModCat.add_tmul (G := ((tensor.obj Q).obj P).sliceRight e) (F := F) c _ _ y).trans
      (congrArg₂ (· + ·) (assocInvAux_tmul ..) (assocInvAux_tmul ..)).symm))

/-- The bilinear map `q, s ↦ assocInvAux e d q s`. -/
private def assocInvBilin (e : E) (d : D) :
    Q.eval e d →ₗ[ℤ] tensorObj (P.sliceRight d) F →ₗ[ℤ]
      tensorObj (((tensor.obj Q).obj P).sliceRight e) F :=
  LinearMap.mk₂ ℤ (fun q s ↦ assocInvAux e d q s)
    (fun q q' s ↦ congrArg (fun φ ↦ φ s) (assocInvAux_add Q P F e d q q'))
    (fun z q s ↦ congrArg (fun φ ↦ φ s)
      (map_zsmul (AddMonoidHom.mk' (assocInvAux (P := P) (F := F) e d)
        (assocInvAux_add Q P F e d)) z q))
    (fun _ s s' ↦ map_add _ s s') (fun z q s ↦ map_zsmul (assocInvAux e d q).hom z s)

private theorem assocInvAux_sliceRight_map {e : E} {d d' : D} (f : d ⟶ d') (q : Q.eval e d) :
    assocInvAux (P := P) (F := F) e d' ((Q.sliceRight e).obj.map f.op.op q) =
      ((tensorLeft P).obj F).obj.map f.op ≫ assocInvAux e d q :=
  ModCat.tensorObj_hom_ext fun c p y ↦
    (assocInvAux_tmul ..).trans (Eq.trans
      (congrArg (fun x ↦ ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e) (F := F) c x y)
        (tmul_balance Q P e f c q p))
      ((congrArg (assocInvAux e d q) (tensorLeft_obj_obj_map_tmul P F f.op c p y)).trans
        (assocInvAux_tmul ..)).symm)

/-- The inverse component at `e` of the associator, sending `q ⊗ (p ⊗ y)` to `(q ⊗ p) ⊗ y`. -/
private def assocInvApp (e : E) :
    tensorObj (Q.sliceRight e) ((tensorLeft P).obj F) ⟶
      tensorObj (((tensor.obj Q).obj P).sliceRight e) F :=
  ModCat.tensorDesc (fun d ↦ assocInvBilin Q P F e d)
    (fun _ _ f q s ↦ congrArg (fun φ ↦ φ s) (assocInvAux_sliceRight_map Q P F f q))

private theorem assocInvApp_tmul (e : E) (d : D) (c : C) (q : Q.eval e d) (p : P.eval d c)
    (y : F.obj.obj (op c)) :
    assocInvApp Q P F e (ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) d q
        (ModCat.tmul (G := P.sliceRight d) c p y)) =
      ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e) c (tmul Q P e d c q p) y :=
  (ModCat.tensorDesc_tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F) _ _ d q _).trans
    (assocInvAux_tmul ..)

private theorem assocHomApp_comp_assocInvApp (e : E) :
    assocHomApp Q P F e ≫ assocInvApp Q P F e = 𝟙 _ :=
  tensorObj_sliceRight_tensor_hom_ext Q P F e fun _ _ _ _ _ ↦
    (congrArg (assocInvApp Q P F e) (assocHomApp_tmul ..)).trans (assocInvApp_tmul ..)

private theorem assocInvApp_comp_assocHomApp (e : E) :
    assocInvApp Q P F e ≫ assocHomApp Q P F e = 𝟙 _ :=
  tensorObj_sliceRight_tensorLeft_hom_ext Q P F e fun _ _ _ _ _ ↦
    (congrArg (assocHomApp Q P F e) (assocInvApp_tmul ..)).trans (assocHomApp_tmul ..)

/-- The component at `e` of the associator, as an isomorphism. -/
private def assocIsoApp (e : E) :
    tensorObj (((tensor.obj Q).obj P).sliceRight e) F ≅
      tensorObj (Q.sliceRight e) ((tensorLeft P).obj F) where
  hom := assocHomApp Q P F e
  inv := assocInvApp Q P F e
  hom_inv_id := assocHomApp_comp_assocInvApp Q P F e
  inv_hom_id := assocInvApp_comp_assocHomApp Q P F e

private theorem assocHomApp_naturality {e e' : Eᵒᵖ} (f : e ⟶ e') :
    ((tensorLeft ((tensor.obj Q).obj P)).obj F).obj.map f ≫ assocHomApp Q P F e'.unop =
      assocHomApp Q P F e.unop ≫ ((tensorLeft Q).obj ((tensorLeft P).obj F)).obj.map f :=
  tensorObj_sliceRight_tensor_hom_ext Q P F e.unop fun d c q p y ↦
    ((congrArg (assocHomApp Q P F e'.unop)
      ((tensorLeft_obj_obj_map_tmul ((tensor.obj Q).obj P) F f c _ y).trans
        (congrArg (fun x ↦ ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e'.unop)
          (F := F) c x y) (tensor_sliceLeft_map_tmul Q P f d c q p)))).trans
      (assocHomApp_tmul ..)).trans
    ((tensorLeft_obj_obj_map_tmul Q ((tensorLeft P).obj F) f d q _).symm.trans
      (congrArg (((tensorLeft Q).obj ((tensorLeft P).obj F)).obj.map f)
        (assocHomApp_tmul ..).symm))

private theorem assocHomApp_naturality_right {F F' : ModCat.{w} C} (β : F ⟶ F') (e : E) :
    ((tensorLeft ((tensor.obj Q).obj P)).map β).hom.app (op e) ≫ assocHomApp Q P F' e =
      assocHomApp Q P F e ≫ ((tensorLeft Q).map ((tensorLeft P).map β)).hom.app (op e) :=
  tensorObj_sliceRight_tensor_hom_ext Q P F e fun d c q p y ↦
    ((congrArg (assocHomApp Q P F' e)
      (tensorLeft_map_hom_app_tmul ((tensor.obj Q).obj P) β (op e) c _ y)).trans
      (assocHomApp_tmul ..)).trans
    (((congrArg (ModCat.tmul (G := Q.sliceRight e) (F := (tensorLeft P).obj F') d q)
      (tensorLeft_map_hom_app_tmul P β (op d) c p y)).symm.trans
      (tensorLeft_map_hom_app_tmul Q ((tensorLeft P).map β) (op e) d q _).symm).trans
      (congrArg (((tensorLeft Q).map ((tensorLeft P).map β)).hom.app (op e))
        (assocHomApp_tmul ..).symm))

/-- **Associativity of tensoring with bimodules**: tensoring with `Q ⊗_D P` is tensoring with `P`
followed by tensoring with `Q`, by `(q ⊗ p) ⊗ y ↦ q ⊗ (p ⊗ y)`. -/
def tensorLeftTensorIso : tensorLeft ((tensor.obj Q).obj P) ≅ tensorLeft P ⋙ tensorLeft Q :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
      (F := ((tensorLeft ((tensor.obj Q).obj P)).obj F).obj)
      (G := ((tensorLeft Q).obj ((tensorLeft P).obj F)).obj)
      (fun e ↦ assocIsoApp Q P F e.unop) (fun f ↦ assocHomApp_naturality Q P F f)))
    (fun β ↦ by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext e
      exact assocHomApp_naturality_right Q P β e.unop)

/-- The associator sends `(q ⊗ p) ⊗ y` to `q ⊗ (p ⊗ y)`. -/
-- Reduce the composite functor in the implicit types so the simp rule applies.
@[simp]
theorem tensorLeftTensorIso_hom_app_hom_app_tmul (e : Eᵒᵖ) (d : D) (c : C) (q : Q.eval e.unop d)
    (p : P.eval d c) (y : F.obj.obj (op c)) :
    dsimp% only [Functor.comp_obj]
      (((tensorLeftTensorIso Q P).hom.app F).hom.app e
        (ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e.unop) c
          (tmul Q P e.unop d c q p) y) =
      ModCat.tmul (G := Q.sliceRight e.unop) (F := (tensorLeft P).obj F) d q
        (ModCat.tmul (G := P.sliceRight d) c p y)) :=
  assocHomApp_tmul ..

/-- The inverse associator sends `q ⊗ (p ⊗ y)` to `(q ⊗ p) ⊗ y`. -/
-- Reduce the composite functor in the implicit types so the simp rule applies.
@[simp]
theorem tensorLeftTensorIso_inv_app_hom_app_tmul (e : Eᵒᵖ) (d : D) (c : C) (q : Q.eval e.unop d)
    (p : P.eval d c) (y : F.obj.obj (op c)) :
    dsimp% only [Functor.comp_obj]
      (((tensorLeftTensorIso Q P).inv.app F).hom.app e
        (ModCat.tmul (G := Q.sliceRight e.unop) (F := (tensorLeft P).obj F) d q
          (ModCat.tmul (G := P.sliceRight d) c p y)) =
      ModCat.tmul (G := ((tensor.obj Q).obj P).sliceRight e.unop) c
        (tmul Q P e.unop d c q p) y) :=
  assocInvApp_tmul ..

variable {Q P} in
/-- The associator is natural in both bimodules: both composites send `(q ⊗ p) ⊗ y` to
`f(q) ⊗ (g(p) ⊗ y)`. -/
@[reassoc]
theorem tensorLeftTensorIso_hom_naturality {Q' : Bimod.{w} E D} {P' : Bimod.{w} D C}
    (f : Q ⟶ Q') (g : P ⟶ P') :
    tensorLeftMap ((tensor.map f).app P ≫ (tensor.obj Q').map g) ≫
        (tensorLeftTensorIso Q' P').hom =
      (tensorLeftTensorIso Q P).hom ≫ NatTrans.hcomp (tensorLeftMap g) (tensorLeftMap f) := by
  apply NatTrans.ext
  funext F
  simp only [NatTrans.comp_app, NatTrans.hcomp_app]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext e
  refine tensorObj_sliceRight_tensor_hom_ext Q P F e.unop fun d c q p y ↦ ?_
  let q' := f.hom.app (op ⟨e.unop, op d⟩) q
  let p' := g.hom.app (op ⟨d, op c⟩) p
  have hqp := (congrArg (((tensor.obj Q').map g).hom.app (op ⟨e.unop, op c⟩))
      (tensor_map_app_tmul f P e.unop d c q p)).trans
    (tensor_obj_map_tmul Q' g e.unop d c q' p)
  have h := (tensorLeftMap_app_hom_app_tmul ((tensor.map f).app P ≫ (tensor.obj Q').map g)
      F e c (tmul Q P e.unop d c q p) y).trans
    (congrArg (fun x ↦ ModCat.tmul (G := ((tensor.obj Q').obj P').sliceRight e.unop)
      (F := F) c x y) hqp)
  refine (congrArg (((tensorLeftTensorIso Q' P').hom.app F).hom.app e) h).trans ?_
  refine (tensorLeftTensorIso_hom_app_hom_app_tmul Q' P' F e d c q' p' y).trans ?_
  symm
  let α := ((tensorLeftMap f).app ((tensorLeft P).obj F)).hom.app e
  let β := ((tensorLeft Q').map ((tensorLeftMap g).app F)).hom.app e
  let py := ModCat.tmul (G := P.sliceRight d) (F := F) c p y
  refine (congrArg (α ≫ β)
    (tensorLeftTensorIso_hom_app_hom_app_tmul Q P F e d c q p y)).trans ?_
  refine (congrArg β
    (tensorLeftMap_app_hom_app_tmul f ((tensorLeft P).obj F) e d q py)).trans ?_
  refine (tensorLeft_map_hom_app_tmul Q' ((tensorLeftMap g).app F) e d q' py).trans ?_
  exact congrArg (ModCat.tmul (G := Q'.sliceRight e.unop) (F := (tensorLeft P').obj F) d q')
    (tensorLeftMap_app_hom_app_tmul g F (op d) c p y)

end Assoc

section Regular

variable (C : Type u₂) [Category.{v₂} C] [Preadditive C] [EssentiallySmall.{v₂} C]

/-- The unit isomorphism at `c`, natural in `F`: `C(c, -) ⊗_C F ≅ F(c)`. -/
private def regularIsoEval (c : C) :
    ModCat.tensor.obj ((regularBimod C).sliceRight c) ≅
      (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj (op c) :=
  ModCat.tensor.mapIso (linearRegularBimodSliceRightIso ℤ C c) ≪≫ ModCat.yonedaTensorIso c

/-- The component at `c` of the unit isomorphism: `C(c, -) ⊗_C F ≅ F(c)`. -/
private def regularIsoApp (F : ModCat.{v₂} C) (c : C) :
    tensorObj ((regularBimod C).sliceRight c) F ≅ F.obj.obj (op c) :=
  (regularIsoEval C c).app F

private theorem regularIsoApp_eq (F : ModCat.{v₂} C) (c : C) :
    regularIsoApp C F c =
      (ModCat.tensor.mapIso (linearRegularBimodSliceRightIso ℤ C c)).app F ≪≫
        yonedaTensorObjIso c F := by
  rw [regularIsoApp, regularIsoEval, NatIso.trans_app, ModCat.yonedaTensorIso_app]

private theorem regularIsoApp_hom_tmul (F : ModCat.{v₂} C) {c c' : C} (h : c ⟶ c')
    (y : F.obj.obj (op c')) :
    (regularIsoApp C F c).hom (ModCat.tmul (G := (regularBimod C).sliceRight c) c' h y) =
      F.obj.map h.op y := by
  rw [regularIsoApp_eq]
  exact (congrArg (yonedaTensorObjIso c F).hom
    ((ModCat.tensor_map_app_tmul (linearRegularBimodSliceRightIso ℤ C c).hom F c' h y).trans
      (congrArg (fun z ↦ ModCat.tmul (G := (yoneda Cᵒᵖ).obj (op c)) (F := F) c' z y)
        ((congrArg (fun φ ↦ φ h)
          (linearRegularBimodSliceRightIso_hom_hom_app ℤ C c (op (op c')))).trans
          (opHom_apply c c' h))))).trans
    (yonedaTensorObjIso_hom_tmul F h.op y)

/-- Tensoring with the regular bimodule is the identity, by `h ⊗ y ↦ F(h) y`. -/
def tensorLeftRegularIso : tensorLeft (regularBimod C) ≅ 𝟭 (ModCat.{v₂} C) :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
      (F := ((tensorLeft (regularBimod C)).obj F).obj) (G := F.obj)
      (fun c ↦ regularIsoApp C F c.unop) (fun {c c''} f ↦ by
        apply ModCat.tensorObj_hom_ext
        intro c' h y
        refine (congrArg (regularIsoApp C F c''.unop).hom
          (tensorLeft_obj_obj_map_tmul (regularBimod C) F f c' h y)).trans ?_
        refine (regularIsoApp_hom_tmul C F _ y).trans ?_
        refine Eq.trans ?_ (congrArg (F.obj.map f) (regularIsoApp_hom_tmul C F h y)).symm
        refine (congrArg (fun k : c''.unop ⟶ c' ↦ F.obj.map k.op y)
          (linearRegularBimod_sliceLeft_obj_map_apply ℤ C c' f h)).trans ?_
        -- `(f.unop ≫ h).op` is `h.op ≫ f` by `op_comp` and `Quiver.Hom.op_unop`.
        exact ConcreteCategory.congr_hom (F.obj.map_comp (Quiver.Hom.op h) f) y)))
    (fun {F F'} β ↦ by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext c
      exact (regularIsoEval C c.unop).hom.naturality β)

/-- The unit isomorphism sends `h ⊗ y` to `F(h) y`. -/
-- Reduce the identity functor in the implicit types so the simp rule applies.
@[simp]
theorem tensorLeftRegularIso_hom_app_hom_app_tmul (F : ModCat.{v₂} C) (c : Cᵒᵖ) {c' : C}
    (h : c.unop ⟶ c') (y : F.obj.obj (op c')) :
    dsimp% only [Functor.id_obj]
      (((tensorLeftRegularIso C).hom.app F).hom.app c
        (ModCat.tmul (G := (regularBimod C).sliceRight c.unop) c' h y) =
      F.obj.map h.op y) :=
  regularIsoApp_hom_tmul C F h y

/-- The inverse unit isomorphism sends `y ∈ F(c)` to `𝟙 c ⊗ y`. -/
-- Reduce the identity functor in the implicit types so the simp rule applies.
@[simp]
theorem tensorLeftRegularIso_inv_app_hom_app_apply (F : ModCat.{v₂} C) (c : Cᵒᵖ)
    (y : F.obj.obj c) :
    dsimp% only [Functor.id_obj]
      (((tensorLeftRegularIso C).inv.app F).hom.app c y =
      ModCat.tmul (G := (regularBimod C).sliceRight c.unop) c.unop (𝟙 c.unop) y) :=
  (congrArg (fun i ↦ i.inv y) (regularIsoApp_eq C F c.unop)).trans <|
  (congrArg ((ModCat.tensor.map (linearRegularBimodSliceRightIso ℤ C c.unop).inv).app F)
    (yonedaTensorObjIso_inv_apply c.unop F y)).trans
    ((ModCat.tensor_map_app_tmul (linearRegularBimodSliceRightIso ℤ C c.unop).inv F c.unop
      (𝟙 (op c.unop)) y).trans
      (congrArg (fun z ↦ ModCat.tmul (G := (regularBimod C).sliceRight c.unop) (F := F) c.unop z y)
        ((congrArg (fun φ ↦ φ (𝟙 (op c.unop)))
          (linearRegularBimodSliceRightIso_inv_hom_app ℤ C c.unop (op (op c.unop)))).trans
          ((unopHom_apply _ _ _).trans (unop_id (X := c))))))

end Regular

end TauCeti.ModCat.Bimod

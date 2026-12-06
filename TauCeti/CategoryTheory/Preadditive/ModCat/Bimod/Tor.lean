/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Tensor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance

/-!
# `Tor` of bimodules over preadditive categories

For a `(D, C)`-bimodule `M` and a `(C, E)`-bimodule `N`, with `C` essentially small, the
`(D, E)`-bimodule `Tor^C_n(M, N)` (`TauCeti.ModCat.Bimod.tor n`) has values

  `Tor^C_n(M, N)(d, e) = Tor^C_n(M(d, -), N(-, e))`,

the scalar `Tor` of the right slice of `M` at `d` and the left slice of `N` at `e`. Its two outer
actions come from the bifunctoriality of scalar `Tor`, so it is the slice-wise lift
`TauCeti.ModCat.Bimod.lift` of `TauCeti.ModCat.tor n`, just as the bimodule tensor product is that
of the coend tensor product. No smallness is needed on `D` or `E`.

In degree zero, bimodule `Tor` is the bimodule tensor product (`TauCeti.ModCat.Bimod.torZeroIso`).
In positive degrees it vanishes when every left slice of `N`, or every right slice of `M`, is
projective.

For one-sided modules, `Tor` against a bimodule is a derived functor. Tensoring with `M` is a
functor `ModCat C ⥤ ModCat D` (`TauCeti.ModCat.Bimod.tensorLeft`), and so is
`F ↦ (d ↦ Tor^C_n(M(d, -), F))` (`TauCeti.ModCat.Bimod.torLeft n M`). Since evaluation at an
object of `D` is exact, the `n`-th left derived functor of tensoring with `M` is naturally
isomorphic to `torLeft n M` (`TauCeti.ModCat.Bimod.leftDerivedTensorLeftIso`).

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161: §2, pp. 14–15 (the
  values of a functor of several variables pick up operators from its arguments) and §6, p. 32
  (`Tor_n^C(F, G) = H_n(F ⊗_C Y)` for a functor `F` on `Cᵒᵖ` with values in an abelian category
  and a projective resolution `Y` of `G`; for `F = M` with values in left `D`-modules this is
  the left derived functor of `TauCeti.ModCat.Bimod.tensorLeft M`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite

namespace TauCeti.ModCat.Bimod

universe w u₁ u₂ u₃ v₁ v₂ v₃

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]
  [EssentiallySmall.{w} C]

section Tor

/-- `Tor^C_n` of a `(D, C)`-bimodule and a `(C, E)`-bimodule. At `(d, e)` it is the scalar
`Tor^C_n` of the right `C`-module at `d` and the left `C`-module at `e`. -/
def tor (n : ℕ) : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E :=
  lift (ModCat.tor n)

/-- Evaluation of bimodule `Tor` is the scalar `Tor` of the two slices. -/
@[simp]
theorem tor_eval (n : ℕ) (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D) (e : E) :
    (((tor n).obj M).obj N : Bimod.{w} D E).eval d e =
      ((ModCat.tor n).obj (M.sliceRight d)).obj (N.sliceLeft e) :=
  lift_eval (ModCat.tor n) M N d e

/-- A morphism in the second bimodule variable acts on `Tor` through the map of left slices. -/
@[reassoc]
theorem tor_obj_map_hom_app (n : ℕ) (M : Bimod.{w} D C) {N N' : Bimod.{w} C E} (f : N ⟶ N')
    (d : D) (e : E) :
    (((tor n).obj M).map f).hom.app (op ⟨d, op e⟩) =
      eqToHom (tor_eval n M N d e) ≫
        ((ModCat.tor n).obj (M.sliceRight d)).map ((LinearBimod.sliceLeftFunctor e).map f) ≫
        eqToHom (tor_eval n M N' d e).symm :=
  lift_obj_map_hom_app (ModCat.tor n) M f d e

/-- A morphism in the first bimodule variable acts on `Tor` through the map of right slices. -/
@[reassoc]
theorem tor_map_app_hom_app (n : ℕ) {M M' : Bimod.{w} D C} (f : M ⟶ M') (N : Bimod.{w} C E)
    (d : D) (e : E) :
    ((((tor n).map f).app N).hom.app (op ⟨d, op e⟩)) =
      eqToHom (tor_eval n M N d e) ≫
        ((ModCat.tor n).map ((LinearBimod.sliceRightFunctor d).map f)).app (N.sliceLeft e) ≫
        eqToHom (tor_eval n M' N d e).symm :=
  lift_map_app_hom_app (ModCat.tor n) f N d e

/-- An elementary tensor `f ⊗ g` acts on bimodule `Tor` through the map of left slices induced
by `g`, followed by the map of right slices induced by `f`. -/
theorem tor_obj_obj_map_tmul (n : ℕ) (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    {d d' : D} (f : d ⟶ d') {e e' : E} (g : e ⟶ e') :
    (((tor n).obj M).obj N).obj.map (LinearTensor.tmul f g.op).op =
      eqToHom (tor_eval n M N d' e) ≫
        ((ModCat.tor n).obj (M.sliceRight d')).map ((leftSlices N).map g.op.op) ≫
        ((ModCat.tor n).map ((rightSlices M).map f.op)).app (N.sliceLeft e') ≫
          eqToHom (tor_eval n M N d e').symm :=
  lift_obj_obj_map_tmul (ModCat.tor n) M N f g

instance (n : ℕ) (M : Bimod.{w} D C) :
    ((tor n).obj M : Bimod.{w} C E ⥤ Bimod.{w} D E).Additive :=
  inferInstanceAs ((lift (ModCat.tor n)).obj M).Additive

instance (n : ℕ) (N : Bimod.{w} C E) : ((tor n (D := D)).flip.obj N).Additive :=
  inferInstanceAs ((lift (ModCat.tor n) (D := D)).flip.obj N).Additive

instance (n : ℕ) : (tor n (D := D) (C := C) (E := E)).Additive :=
  inferInstanceAs (lift (ModCat.tor n) (D := D) (C := C) (E := E)).Additive

/-- In degree zero, bimodule `Tor` is the bimodule tensor product. -/
def torZeroIso : (tor 0 : Bimod.{w} D C ⥤ Bimod.{w} C E ⥤ Bimod.{w} D E) ≅ tensor :=
  liftIso (asIso ModCat.fromTorZero)

/-- At `(d, e)`, the comparison `torZeroIso` is the scalar comparison `ModCat.fromTorZero` of
the two slices. -/
@[simp]
theorem torZeroIso_hom_app_app_hom_app (M : Bimod.{w} D C) (N : Bimod.{w} C E) (d : D)
    (e : E) :
    ((torZeroIso.hom.app M).app N).hom.app (op ⟨d, op e⟩) =
      eqToHom (tor_eval 0 M N d e) ≫
        (ModCat.fromTorZero.app (M.sliceRight d)).app (N.sliceLeft e) ≫
        eqToHom (tensor_eval M N d e).symm := by
  simp only [torZeroIso, liftIso_hom]
  exact liftMap_app_app_hom_app _ M N d e

/-- A bimodule over `D` and `E` is zero if all of its values are zero. -/
private theorem isZero_of_forall_isZero_eval (P : Bimod.{w} D E)
    (h : ∀ d e, IsZero (P.eval d e)) : IsZero P :=
  IsZero.of_full_of_faithful_of_isZero (additiveFunctor _ _).ι P
    (Functor.isZero _ fun ⟨⟨d, ⟨e⟩⟩⟩ ↦ h d e)

/-- Bimodule `Tor` vanishes in positive degrees when every left slice of the second bimodule is
projective. -/
theorem isZero_tor_succ_of_projective (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    (hN : ∀ e, Projective (N.sliceLeft e)) (n : ℕ) : IsZero (((tor (n + 1)).obj M).obj N) :=
  isZero_of_forall_isZero_eval _ fun d e ↦ by
    have := hN e
    rw [tor_eval]
    exact ModCat.isZero_tor_succ_of_projective _ _ n

/-- Bimodule `Tor` vanishes in positive degrees when every right slice of the first bimodule is
projective. -/
theorem isZero_tor_succ_of_projective_right (M : Bimod.{w} D C) (N : Bimod.{w} C E)
    (hM : ∀ d, Projective (M.sliceRight d)) (n : ℕ) : IsZero (((tor (n + 1)).obj M).obj N) :=
  isZero_of_forall_isZero_eval _ fun d e ↦ by
    have := hM d
    rw [tor_eval]
    exact ModCat.isZero_tor_succ_of_projective_right _ _ n

end Tor

section TorLeft

/-- `Tor^C_n` of a `(D, C)`-bimodule `M` and a left `C`-module `F`, as the left `D`-module
`d ↦ Tor^C_n(M(d, -), F)`. -/
-- Expose the construction so that each value is the scalar `Tor` of a right slice.
@[expose]
def torLeft (n : ℕ) (M : Bimod.{w} D C) : ModCat.{w} C ⥤ ModCat.{w} D :=
  ObjectProperty.lift _ ((ModCat.tor n).flip ⋙ (whiskeringLeft _ _ _).obj (rightSlices M))
    (fun F ↦ (additiveFunctor_iff _).2
      (inferInstanceAs (rightSlices M ⋙ (ModCat.tor n).flip.obj F).Additive))

@[simp]
theorem torLeft_obj_obj_obj (n : ℕ) (M : Bimod.{w} D C) (F : ModCat.{w} C) (d : Dᵒᵖ) :
    ((torLeft n M).obj F).obj.obj d = ((ModCat.tor n).obj (M.sliceRight d.unop)).obj F :=
  (rfl)

@[simp]
theorem torLeft_obj_obj_map (n : ℕ) (M : Bimod.{w} D C) (F : ModCat.{w} C) {d d' : Dᵒᵖ}
    (a : d ⟶ d') :
    ((torLeft n M).obj F).obj.map a = ((ModCat.tor n).map ((rightSlices M).map a)).app F :=
  (rfl)

@[simp]
theorem torLeft_map_hom_app (n : ℕ) (M : Bimod.{w} D C) {F F' : ModCat.{w} C} (f : F ⟶ F')
    (d : Dᵒᵖ) :
    ((torLeft n M).map f).hom.app d = ((ModCat.tor n).obj (M.sliceRight d.unop)).map f :=
  (rfl)

instance (n : ℕ) (M : Bimod.{w} D C) : (torLeft n M).Additive where
  map_add {_ _ f g} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext d
    exact ((ModCat.tor n).obj (M.sliceRight d.unop)).map_add

/-- Evaluation at an object of `D`, as a functor from left `D`-modules to abelian groups. -/
private abbrev evalAt (d : Dᵒᵖ) : ModCat.{w} D ⥤ AddCommGrpCat.{w} :=
  (additiveFunctor _ _).ι ⋙ (evaluation _ _).obj d

/-- The `n`-th left derived functor of tensoring with `M`, evaluated at `d`, is
`Tor^C_n(M(d, -), -)`, because evaluation at `d` is exact. -/
private def leftDerivedTensorLeftCompEvalAtIso (n : ℕ) (M : Bimod.{w} D C) (d : Dᵒᵖ) :
    (tensorLeft M).leftDerived n ⋙ evalAt d ≅ torLeft n M ⋙ evalAt d :=
  (tensorLeft M).leftDerivedCompIso (evalAt d) (ModCat.tensor.obj (M.sliceRight d.unop))
    (tensorLeftCompEvaluationIso M d.unop) n

/-- The comparisons `leftDerivedTensorLeftCompEvalAtIso` are natural in the object of `D`: a
morphism of `D` acts on both sides through the corresponding right slice map of `M`. -/
private theorem leftDerivedTensorLeftCompEvalAtIso_naturality (n : ℕ) (M : Bimod.{w} D C)
    {d d' : Dᵒᵖ} (a : d ⟶ d') :
    whiskerLeft ((tensorLeft M).leftDerived n)
        (whiskerLeft (additiveFunctor _ _).ι ((evaluation _ _).map a)) ≫
        (leftDerivedTensorLeftCompEvalAtIso n M d').hom =
      (leftDerivedTensorLeftCompEvalAtIso n M d).hom ≫
        whiskerLeft (torLeft n M)
          (whiskerLeft (additiveFunctor _ _).ι ((evaluation _ _).map a)) := by
  -- The underived square: `a` acts on `M ⊗_C F` through `ModCat.tensor`.
  have h : whiskerLeft (tensorLeft M) (whiskerLeft (additiveFunctor _ _).ι
        ((evaluation _ _).map a)) ≫ (tensorLeftCompEvaluationIso M d'.unop).hom =
      (tensorLeftCompEvaluationIso M d.unop).hom ≫ ModCat.tensor.map ((rightSlices M).map a) := by
    apply NatTrans.ext
    funext F
    simp only [NatTrans.comp_app, tensorLeftCompEvaluationIso_hom_app]
    -- The casts are between definitionally equal objects, and both sides are the action of `a`
    -- on the coend tensor by definition of `tensorLeft`.
    rfl
  have h' := (tensorLeft M).leftDerivedCompIso_naturality_right _ _ _ _ h n
  apply NatTrans.ext
  funext F
  have := NatTrans.congr_app h' F
  simp only [NatTrans.comp_app, whiskerLeft_app, evaluation_map_app, ObjectProperty.ι_obj] at this ⊢
  rw [torLeft_obj_obj_map]
  exact this

/-- **One-sided `Tor` against a bimodule is a derived functor.** The `n`-th left derived functor
of tensoring with a `(D, C)`-bimodule `M` sends a left `C`-module `F` to the left `D`-module
`d ↦ Tor^C_n(M(d, -), F)`. -/
def leftDerivedTensorLeftIso (n : ℕ) (M : Bimod.{w} D C) :
    (tensorLeft M).leftDerived n ≅ torLeft n M :=
  ModCat.isoOfEvaluation (leftDerivedTensorLeftCompEvalAtIso n M)
    (leftDerivedTensorLeftCompEvalAtIso_naturality n M)

/-- At `d`, the comparison `leftDerivedTensorLeftIso` is the comparison of derived functors
`Functor.leftDerivedCompIso` for evaluation at `d`. -/
theorem leftDerivedTensorLeftIso_hom_app_hom_app (n : ℕ) (M : Bimod.{w} D C) (F : ModCat.{w} C)
    (d : Dᵒᵖ) :
    ((leftDerivedTensorLeftIso n M).hom.app F).hom.app d =
      ((tensorLeft M).leftDerivedCompIso ((additiveFunctor _ _).ι ⋙ (evaluation _ _).obj d)
        (ModCat.tensor.obj (M.sliceRight d.unop)) (tensorLeftCompEvaluationIso M d.unop)
          n).hom.app F :=
  ModCat.isoOfEvaluation_hom_app_hom_app _ _ F d

/-- At `d`, the inverse of `leftDerivedTensorLeftIso` is the inverse comparison of derived
functors `Functor.leftDerivedCompIso` for evaluation at `d`. -/
theorem leftDerivedTensorLeftIso_inv_app_hom_app (n : ℕ) (M : Bimod.{w} D C) (F : ModCat.{w} C)
    (d : Dᵒᵖ) :
    ((leftDerivedTensorLeftIso n M).inv.app F).hom.app d =
      ((tensorLeft M).leftDerivedCompIso ((additiveFunctor _ _).ι ⋙ (evaluation _ _).obj d)
        (ModCat.tensor.obj (M.sliceRight d.unop)) (tensorLeftCompEvaluationIso M d.unop)
          n).inv.app F :=
  ModCat.isoOfEvaluation_inv_app_hom_app _ _ F d

end TorLeft

end TauCeti.ModCat.Bimod

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Composition
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Vertex evaluation for maps over a base

Evaluation at a vertex of the source lands in the corresponding fibre of the target.
It commutes with postcomposition, including when both maps vary in a family over the
same parameter simplicial set (`SSet.ihomOver.compHom_evalAt`).
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial

universe u

namespace SSet

variable {E S K : SSet.{u}} {p : E ⟶ S} {f : K ⟶ S} {s : S _⦋0⦌}

namespace ihomOver

/-- Evaluation of a relative functor at a vertex of its source, valued in the
corresponding fibre of the target. -/
noncomputable def evalAt (p : E ⟶ S) (f : K ⟶ S) (x : K _⦋0⦌) (hx : f.app _ x = s) :
    (ihomOver p f : SSet) ⟶ fiber p s :=
  fiber.lift (lift (const x) (𝟙 _) ≫ (homEquiv (𝟙 (ihomOver p f : SSet))).val) p s (by
    rw [Category.assoc, (homEquiv (𝟙 (ihomOver p f : SSet))).property,
      lift_fst_assoc, const_comp, hx])

/-- Evaluation restricts the universal family along the chosen vertex. -/
lemma evalAt_ι_eq_lift_const (x : K _⦋0⦌) (hx : f.app _ x = s) :
    evalAt p f x hx ≫ (fiber p s).ι =
      lift (const x) (𝟙 _) ≫ (homEquiv (𝟙 (ihomOver p f : SSet))).val :=
  fiber.lift_ι _ _ _ _

/-- After forgetting the fibre condition, evaluation is ordinary evaluation. -/
@[reassoc (attr := simp)]
lemma evalAt_ι (x : K _⦋0⦌) (hx : f.app _ x = s) :
    evalAt p f x hx ≫ (fiber p s).ι = (ihomOver p f).ι ≫ SSet.evalAt x E := by
  rw [evalAt_ι_eq_lift_const, homEquiv_apply_coe, Category.id_comp,
    ← curry_uncurry (ihomOver p f).ι, curry_evalAt, uncurry_curry]

/-- Evaluation of a family amounts to restriction to the chosen vertex in the first
coordinate while keeping all parameters. -/
lemma comp_evalAt_ι {A : SSet.{u}} (a : A ⟶ ihomOver p f) (x : K _⦋0⦌)
    (hx : f.app _ x = s) :
    a ≫ evalAt p f x hx ≫ (fiber p s).ι = lift (const x) (𝟙 A) ≫ (homEquiv a).val := by
  rw [evalAt_ι, ← Category.assoc, ← curry_uncurry (a ≫ (ihomOver p f).ι),
    curry_evalAt, homEquiv_apply_coe]

/-- Restriction along a map carrying `x` to `y`, followed by evaluation at `x`, is
evaluation at `y`. -/
@[reassoc]
lemma pre_evalAt {L : SSet.{u}} (i : L ⟶ K) (x : L _⦋0⦌) {y : K _⦋0⦌}
    (hi : i.app _ x = y) (hy : f.app _ y = s) :
    pre i ≫ evalAt p (i ≫ f) x (by rw [NatTrans.comp_app_apply, hi, hy]) =
      evalAt p f y hy := by
  rw [← cancel_mono (fiber p s).ι, Category.assoc, comp_evalAt_ι, evalAt_ι_eq_lift_const]
  simp [homEquiv_apply_coe, pre_ι, uncurry_pre_app, hi]

/-- Evaluation identifies relative maps out of a terminal simplicial set with a fibre. -/
lemma isIso_evalAt_of_isTerminal (p : E ⟶ S) (f : K ⟶ S) (x : K _⦋0⦌)
    (hx : f.app _ x = s) (hK : IsTerminal K) : IsIso (evalAt p f x hx) := by
  have hf : f = const s := by
    rw [← hx, ← const_comp, hK.hom_ext (const x) (𝟙 K), Category.id_comp]
  -- The inverse sends a family in the fibre to the family constant in the first factor.
  let g : (fiber p s : SSet) ⟶ ihomOver p f :=
    homEquiv.symm ⟨snd _ _ ≫ (fiber p s).ι, by simp [hf]⟩
  refine ⟨g, homEquiv.injective (Subtype.ext ?_), (cancel_mono (fiber p s).ι).1 ?_⟩
  · simp only [homEquiv_comp_coe, g, Equiv.apply_symm_apply, whiskerLeft_snd_assoc,
      evalAt_ι_eq_lift_const,
      comp_lift_assoc, comp_const, Category.comp_id,
      hK.hom_ext (const x) (fst K (ihomOver p f : SSet)), lift_fst_snd, Category.id_comp]
  · rw [Category.assoc, comp_evalAt_ι]
    simp [g]

/-- Evaluation is natural in families of maps of the target over the base. -/
lemma compHom_evalAt {A F : SSet.{u}} {q : F ⟶ S} (a : A ⟶ ihomOver p f)
    (b : A ⟶ ihomOver q p) (x : K _⦋0⦌) (hx : f.app _ x = s) :
    compHom a b ≫ evalAt q f x hx =
      lift (a ≫ evalAt p f x hx) (𝟙 A) ≫ uncurry (b ≫ evalFiber p q s) := by
  -- Forget the target fibre and evaluate the composite on the left.
  rw [← cancel_mono (fiber q s).ι, Category.assoc, comp_evalAt_ι]
  -- Restrict the second family to the fibre on the right.
  rw [Category.assoc, uncurry_comp_evalFiber_ι, lift_whiskerRight_assoc,
    Category.assoc, comp_evalAt_ι]
  -- Both composites now use the same parameter.
  rw [homEquiv_compHom_coe, comp_lift_assoc, lift_snd]

/-- On vertices, evaluation over the base sends a lift to its value at the chosen vertex. -/
@[simp]
lemma evalAt_app_obj₀Equiv_symm (x : K _⦋0⦌) (hx : f.app _ x = s)
    (a : {a : K ⟶ E // a ≫ p = f}) :
    dsimp% ((evalAt p f x hx).app _ (obj₀Equiv.symm a)).val = a.val.app _ x := by
  have he := congrArg (fun g ↦ g.app _ (obj₀Equiv.symm a)) (evalAt_ι x hx (p := p))
  refine he.trans ?_
  rw [NatTrans.comp_app_apply]
  -- The inclusion of the subcomplex acts by Subtype.val on each simplex.
  change (SSet.evalAt x E).app _ (obj₀Equiv.symm a).val = _
  rw [obj₀Equiv_symm_apply_coe, SSet.evalAt_app_ihomObj₀Equiv_symm]

end ihomOver

end SSet

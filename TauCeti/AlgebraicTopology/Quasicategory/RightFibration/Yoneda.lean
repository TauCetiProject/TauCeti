/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Composition
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder

/-!
# The Yoneda lemma for right fibrations

For a right fibration `p : E ⟶ S`, evaluation on the identity of `s` is a trivial Kan
fibration from the simplicial set of maps over `S` out of the slice `S_{/s}` to the
fibre of `p` over `s`. The statement holds for every simplicial set `S`.

We work with `sliceModel S s`, whose distinguished vertex is the identity edge.
Its contraction onto that vertex supplies the lifting property of the vertex
inclusion. Taking pushout-products with arbitrary monomorphisms gives the
parametrized lifting property. Evaluation is natural for families of maps over `S`.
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
  fiber.lift ((ihomOver p f).ι ≫ SSet.evalAt x E) p s (by
    have h := (homEquiv (𝟙 (ihomOver p f : SSet))).property
    rw [homEquiv_apply_coe, Category.id_comp] at h
    rw [← curry_uncurry (ihomOver p f).ι, curry_evalAt, Category.assoc, h,
      lift_fst_assoc, const_comp, hx])

/-- After forgetting the fibre condition, evaluation is ordinary evaluation. -/
@[reassoc (attr := simp)]
lemma evalAt_ι (x : K _⦋0⦌) (hx : f.app _ x = s) :
    evalAt p f x hx ≫ (fiber p s).ι = (ihomOver p f).ι ≫ SSet.evalAt x E :=
  fiber.lift_ι _ _ _ _

/-- Evaluation of a family amounts to restriction to the chosen vertex in the first
coordinate while keeping all parameters. -/
lemma comp_evalAt_ι {A : SSet.{u}} (a : A ⟶ ihomOver p f) (x : K _⦋0⦌)
    (hx : f.app _ x = s) :
    a ≫ evalAt p f x hx ≫ (fiber p s).ι = lift (const x) (𝟙 A) ≫ (homEquiv a).val := by
  rw [evalAt_ι, ← Category.assoc, ← curry_uncurry (a ≫ (ihomOver p f).ι),
    curry_evalAt, homEquiv_apply_coe]

/-- Evaluation is natural in families of maps of the target over the base. -/
lemma compHom_evalAt {A F : SSet.{u}} {q : F ⟶ S} (a : A ⟶ ihomOver p f)
    (b : A ⟶ ihomOver q p) (x : K _⦋0⦌) (hx : f.app _ x = s) :
    compHom a b ≫ evalAt q f x hx =
      lift (a ≫ evalAt p f x hx) (𝟙 A) ≫ uncurry (b ≫ evalFiber p q s) := by
  rw [← cancel_mono (fiber q s).ι, Category.assoc, comp_evalAt_ι, Category.assoc,
    uncurry_comp_evalFiber_ι, lift_whiskerRight_assoc, Category.assoc, comp_evalAt_ι,
    homEquiv_compHom_coe, comp_lift_assoc, lift_snd]

/-- On vertices, evaluation over the base sends a lift to its value at the chosen vertex. -/
@[simp]
lemma evalAt_app_obj₀Equiv_symm (x : K _⦋0⦌) (hx : f.app _ x = s)
    (a : {a : K ⟶ E // a ≫ p = f}) :
    dsimp% ((evalAt p f x hx).app _ (obj₀Equiv.symm a)).val = a.val.app _ x := by
  have he := congrArg (fun g ↦ g.app _ (obj₀Equiv.symm a)) (evalAt_ι x hx (p := p))
  refine he.trans ?_
  rw [NatTrans.comp_app_apply]
  change (SSet.evalAt x E).app _ (obj₀Equiv.symm a).val = _
  rw [obj₀Equiv_symm_apply_coe, SSet.evalAt_app_ihomObj₀Equiv_symm]

/-- For a right fibration, evaluation at a right anodyne vertex is a trivial Kan
fibration. A lifting problem along `j : A ⟶ B` prescribes a map on the union of
`K ⊗ A` and `{x} ⊗ B`, whose inclusion into `K ⊗ B` is right anodyne. -/
theorem rlp_evalAt_of_rightAnodyneExtensions (p : E ⟶ S) [RightFibration p] (f : K ⟶ S)
    (x : K _⦋0⦌) (hx : f.app _ x = s) (h : rightAnodyneExtensions (yonedaEquiv.symm x)) :
    (monomorphisms SSet.{u}).rlp (evalAt p f x hx) := by
  intro A B j (_ : Mono j)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (yonedaEquiv.symm x) j
  have := (rightAnodyneExtensions_pushoutObjObjι' t h).hasLiftingProperty p
  let g : t.pt ⟶ E := t.isPushout.desc (homEquiv a).val (snd _ _ ≫ b ≫ (fiber p s).ι) (by
    simp only [curriedTensor_map_app, curriedTensor_obj_map, homEquiv_apply_coe,
      yonedaEquiv_symm_whiskerRight_uncurry, Category.assoc, whiskerLeft_snd_assoc,
      ← evalAt_ι x hx, sq.w_assoc])
  have sq' : CommSq g t.ι p (fst K B ≫ f) := by
    refine ⟨t.hom_ext ?_ ?_⟩
    · simp [g, (homEquiv a).property]
    · simp [g, yonedaEquiv_symm_zero, hx]
  refine ⟨⟨{ l := homEquiv.symm ⟨sq'.lift, sq'.fac_right⟩,
              fac_left := homEquiv.injective (Subtype.ext ?_),
              fac_right := ?_ }⟩⟩
  · have e : K ◁ j = t.inl ≫ t.ι := t.inl_ι.symm
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, e, Category.assoc, sq'.fac_left]
    exact t.isPushout.inl_desc _ _ _
  · have e : yonedaEquiv.symm x ▷ B = t.inr ≫ t.ι := t.inr_ι.symm
    rw [← cancel_mono (fiber p s).ι, Category.assoc, comp_evalAt_ι, Equiv.apply_symm_apply]
    have h' : lift (const x) (𝟙 B) =
        lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ yonedaEquiv.symm x ▷ B := by
      rw [lift_whiskerRight, yonedaEquiv_symm_zero, comp_const]
    rw [h', e, Category.assoc, Category.assoc, sq'.fac_left]
    simp [g]

end ihomOver

/-- The vertex in the cone model of the slice corresponding to the identity of `s`
lies over `s`. -/
@[simp]
lemma sliceModelπ_app_sliceModelVertex (s : S _⦋0⦌) :
    dsimp% (sliceModelπ S s).app _ (sliceModelVertex s) = s := by
  rw [← yonedaEquiv_const (sliceModelVertex s), ← yonedaEquiv_comp,
    const_sliceModelVertex_sliceModelπ, yonedaEquiv_const]

namespace ihomOver

/-- **The right-fibration Yoneda lemma.** Evaluation on the identity of `s` is a
trivial Kan fibration from the maps over `S` out of the slice to the fibre over `s`. -/
theorem rlp_evalAt_sliceModelVertex (p : E ⟶ S) [RightFibration p] (s : S _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (evalAt p (sliceModelπ S s) (sliceModelVertex s) (sliceModelπ_app_sliceModelVertex s)) := by
  apply rlp_evalAt_of_rightAnodyneExtensions
  rw [yonedaEquiv_symm_zero, rightAnodyneExtensions_eq_llp]
  intro X Y q hq
  have : RightFibration q := ⟨hq⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let i : Δ[0] ⟶ (sliceModel S s : SSet) := const (sliceModelVertex s)
  have : Mono i := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let r := stdSimplex.isTerminalObj₀.from (sliceModel S s : SSet)
  have hi : i ▷ Δ[1] ≫ sliceModelContraction s = fst _ _ ≫ i := by
    have e : i ▷ Δ[1] = lift (const (sliceModelVertex s)) (snd Δ[0] Δ[1]) := by
      ext : 1 <;> simp [i]
    rw [e, lift_const_sliceModelVertex_sliceModelContraction, comp_const]
  obtain ⟨H, _, hiH, hH⟩ :=
    exists_lift_cylinder_ι₁_of_mono i q (sliceModelContraction s ≫ b) (r ≫ a) (fst _ _ ≫ a)
      (by rw [Category.assoc, sq.w, ι₁_sliceModelContraction_assoc, ← Category.assoc, comp_const])
      (by rw [Category.assoc, sq.w, reassoc_of% hi])
      (by rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (i ≫ r) (𝟙 _),
        Category.id_comp, ι₁_fst_assoc])
  exact ⟨⟨{ l := ι₀ ≫ H
            fac_left := by
              change i ≫ ι₀ ≫ H = _
              rw [← ι₀_comp_assoc, hiH, ι₀_fst_assoc]
            fac_right := by rw [Category.assoc, hH, ι₀_sliceModelContraction_assoc] }⟩⟩

end ihomOver

end SSet

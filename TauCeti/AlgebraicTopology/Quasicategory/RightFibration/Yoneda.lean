/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Eval
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model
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

## References

* J. Lurie, *Kerodon*, Proposition 4.2.5.4 (Tag 0154), exponentiation for right fibrations.
* J. Lurie, *Kerodon*, Proposition 4.7.3.20 and Corollary 4.7.3.22, the final object of a
  slice and its right anodyne inclusion for quasicategories. Here the explicit contraction
  of the cone model works over an arbitrary simplicial set.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial

universe u

namespace SSet

variable {E S K : SSet.{u}} {p : E ⟶ S} {s : S _⦋0⦌}

namespace ihomOver

/-- If the vertex inclusion of `x` in `K` is right anodyne and `p` is a right fibration,
evaluation at `x` is a trivial Kan fibration (Kerodon Proposition 4.2.5.4, vertex case). -/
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

/-- **The right-fibration Yoneda lemma.** Evaluation on the identity of `s` is a
trivial Kan fibration from the maps over `S` out of the slice to the fibre over `s`
(cf. Kerodon Proposition 4.2.5.4 and Corollary 4.7.3.22). -/
theorem rlp_evalAt_sliceModelVertex (p : E ⟶ S) [RightFibration p] (s : S _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (evalAt p (sliceModelπ S s) (sliceModelVertex s) (sliceModelπ_app_sliceModelVertex s)) := by
  apply rlp_evalAt_of_rightAnodyneExtensions
  rw [yonedaEquiv_symm_zero, rightAnodyneExtensions_eq_llp]
  intro X Y q hq
  have : RightFibration q := ⟨hq⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let i : Δ[0] ⟶ (sliceModel S s : SSet) := const (sliceModelVertex s)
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
              -- The left map of the lifting square is the vertex inclusion named i above.
              change i ≫ ι₀ ≫ H = _
              rw [← ι₀_comp_assoc, hiH, ι₀_fst_assoc]
            fac_right := by rw [Category.assoc, hH, ι₀_sliceModelContraction_assoc] }⟩⟩

end ihomOver

end SSet

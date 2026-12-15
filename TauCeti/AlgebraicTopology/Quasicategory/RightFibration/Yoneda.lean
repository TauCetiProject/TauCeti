/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Eval
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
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

/-- Restriction along any right anodyne extension is a trivial Kan fibration on
relative maps into a right fibration (Kerodon Proposition 4.2.5.4). -/
theorem rlp_pre_of_rightAnodyneExtensions {L : SSet.{u}} (p : E ⟶ S) [RightFibration p]
    (f : K ⟶ S) (i : L ⟶ K) (hi : rightAnodyneExtensions i) :
    (monomorphisms SSet.{u}).rlp (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  refine (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_pre sq) ?_
  intro A B j (_ : Mono j)
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  exact (internalHomAdjunction₂.hasLiftingProperty_iff t sq).mp
    ((rightAnodyneExtensions_pushoutObjObjι' t hi).hasLiftingProperty p)

/-- If the vertex inclusion of `x` in `K` is right anodyne and `p` is a right fibration,
evaluation at `x` is a trivial Kan fibration (Kerodon Proposition 4.2.5.4, vertex case). -/
theorem rlp_evalAt_of_rightAnodyneExtensions (p : E ⟶ S) [RightFibration p] (f : K ⟶ S)
    (x : K _⦋0⦌) (hx : f.app _ x = s) (h : rightAnodyneExtensions (yonedaEquiv.symm x)) :
    (monomorphisms SSet.{u}).rlp (evalAt p f x hx) := by
  let i := yonedaEquiv.symm x
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 Δ[0])
  have hv : i.app _ v = x := by
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hi := isIso_evalAt_of_isTerminal (s := s) p (i ≫ f) v
    (by rw [NatTrans.comp_app_apply, hv, hx]) stdSimplex.isTerminalObj₀
  rw [← pre_evalAt i v hv hx]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (rlp_pre_of_rightAnodyneExtensions p f i h) (rlp_of_isIso _ _)

/-- The contraction of the slice fixes its distinguished vertex, making its inclusion
right anodyne. -/
theorem rightAnodyneExtensions_const_sliceModelVertex (s : S _⦋0⦌) :
    rightAnodyneExtensions (const (sliceModelVertex s) : Δ[0] ⟶ (sliceModel S s : SSet)) := by
  rw [rightAnodyneExtensions_eq_llp]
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


/-- **The right-fibration Yoneda lemma.** Evaluation on the identity of `s` is a
trivial Kan fibration from the maps over `S` out of the slice to the fibre over `s`
(cf. Kerodon Proposition 4.2.5.4 and Corollary 4.7.3.22). -/
theorem rlp_evalAt_sliceModelVertex (p : E ⟶ S) [RightFibration p] (s : S _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (evalAt p (sliceModelπ S s) (sliceModelVertex s) (sliceModelπ_app_sliceModelVertex s)) := by
  apply rlp_evalAt_of_rightAnodyneExtensions
  rw [yonedaEquiv_symm_zero]
  exact rightAnodyneExtensions_const_sliceModelVertex s
end ihomOver

end SSet

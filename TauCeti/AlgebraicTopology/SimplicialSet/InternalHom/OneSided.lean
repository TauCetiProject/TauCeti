/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Eval

/-!
# Mapping spaces into left and right fibrations

For a left fibration `p : E ⟶ S`, the simplicial set of lifts of any diagram `f : K ⟶ S`
is Kan. Restriction along a monomorphism is a Kan fibration. For a left anodyne
extension it is a trivial fibration, so a prescribed partial lift extends with a
contractible space of choices. Conversely, testing this last property detects left
fibrations. The dual results hold for right fibrations.

These are relative mapping spaces over a fixed diagram, so the base itself need not
be a quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, §2.1.2.
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty Simplicial HomotopicalAlgebra

universe u

namespace SSet

open modelCategoryQuillen

variable {E S K L : SSet.{u}} {p : E ⟶ S} {f : K ⟶ S}

namespace ihomOver

/-- Relative maps into a left fibration form a Kan complex. -/
instance kanComplex_of_leftFibration [LeftFibration p] : KanComplex (ihomOver p f : SSet) := by
  rw [ihomOver_eq_fiber]
  infer_instance

/-- Relative maps into a right fibration form a Kan complex. -/
instance kanComplex_of_rightFibration [RightFibration p] : KanComplex (ihomOver p f : SSet) := by
  rw [ihomOver_eq_fiber]
  infer_instance

/-- Relative maps into a left fibration restrict along a monomorphism by a Kan fibration. -/
instance fibration_pre_of_leftFibration (i : L ⟶ K) [Mono i] [LeftFibration p] :
    Fibration (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have : LeftFibration (pre (p := p) (f := f) i) :=
    ⟨leftFibrations.of_isPullback (isPullback_pre sq) (leftFibration_pullbackObjObjπ sq).mem⟩
  exact LeftFibration.fibration_of_kanComplex _

/-- Relative maps into a right fibration restrict along a monomorphism by a Kan fibration. -/
instance fibration_pre_of_rightFibration (i : L ⟶ K) [Mono i] [RightFibration p] :
    Fibration (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have : RightFibration (pre (p := p) (f := f) i) :=
    ⟨rightFibrations.of_isPullback (isPullback_pre sq) (rightFibration_pullbackObjObjπ sq).mem⟩
  exact RightFibration.fibration_of_kanComplex _

end ihomOver

/-- The left fibration condition is equivalent to triviality of the restriction fibrations
on spaces of lifts along all left anodyne extensions. -/
theorem leftFibration_iff_rlp_ihomOver_pre (p : E ⟶ S) :
    LeftFibration p ↔ ∀ ⦃L K : SSet.{u}⦄ (i : L ⟶ K), leftAnodyneExtensions i →
      ∀ f : K ⟶ S, (monomorphisms SSet.{u}).rlp (ihomOver.pre (p := p) (f := f) i) := by
  constructor
  · intro hp L K i hi f
    exact ihomOver.rlp_pre_of_pushoutObjObjι fun {_ _ _} _ t ↦
      (leftAnodyneExtensions_pushoutObjObjι' t hi).hasLiftingProperty p
  · intro h
    rw [leftFibration_iff_hasLiftingProperty]
    intro n i hi
    exact ihomOver.hasLiftingProperty_of_surjective_pre fun f ↦
      exists_app_eq_of_rlp (h _ (leftAnodyneExtensions.horn_ι hi) f)

/-- A right fibration is characterized by trivial restriction fibrations on spaces of
lifts along right anodyne extensions. -/
theorem rightFibration_iff_rlp_ihomOver_pre (p : E ⟶ S) :
    RightFibration p ↔ ∀ ⦃L K : SSet.{u}⦄ (i : L ⟶ K), rightAnodyneExtensions i →
      ∀ f : K ⟶ S, (monomorphisms SSet.{u}).rlp (ihomOver.pre (p := p) (f := f) i) := by
  constructor
  · intro hp L K i hi f
    exact ihomOver.rlp_pre_of_pushoutObjObjι fun {_ _ _} _ t ↦
      (rightAnodyneExtensions_pushoutObjObjι' t hi).hasLiftingProperty p
  · intro h
    rw [rightFibration_iff_hasLiftingProperty]
    intro n i hi
    exact ihomOver.hasLiftingProperty_of_surjective_pre fun f ↦
      exists_app_eq_of_rlp (h _ (rightAnodyneExtensions.horn_ι hi) f)

namespace ihomOver

variable {s : S _⦋0⦌}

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
    ((rightFibration_iff_rlp_ihomOver_pre p).1 inferInstance i h f) (rlp_of_isIso _ _)

end ihomOver

end SSet

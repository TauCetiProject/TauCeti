/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# The Cartan condition for a Deligne torus homomorphism

`TauCeti.DeligneTorus.IsCartanInvolutionAtI.innerConjugationIso_iff` shows that the condition
that conjugation by `h(i)` be a Cartan involution depends only on the real conjugacy
class of the algebraic homomorphism `h`. It follows from
`TauCeti.DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff`, which transports the condition across
isomorphic target groups using naturality of inner conjugation and
`TauCeti.isCartanInvolution_conj_iff`. Applied to the adjoint-group homomorphism,
this is the conjugacy invariance of the Shimura axiom SV2.

For a homomorphism to a product of two groups the condition holds exactly when it holds for both
components (`TauCeti.DeligneTorus.isCartanInvolutionAtI_tensorProduct_iff`), and likewise for the
real extension of a product of rational groups.

The centralizer in `H(ℝ)` of a homomorphism `h` satisfying the condition is compact
(`TauCeti.DeligneTorus.IsCartanInvolutionAtI.isCompact_stabilizer`), because its elements commute
with `h(i)`.

See J. S. Milne, *Introduction to Shimura varieties*, Definition 5.5.
-/

public section

open CategoryTheory
open scoped TauCeti.PointTopology TensorProduct

namespace TauCeti.DeligneTorus

variable {H K : CommHopfAlgCat ℝ}

/-- The Cartan condition at `i` for a homomorphism from the Deligne torus, contravariantly
represented by `h`. For the homomorphism to the adjoint group this is SV2
(Milne, *Introduction to Shimura varieties*, Definition 5.5). The defining formula is
`IsCartanInvolutionAtI.iff_innerConjugationIso`. -/
def IsCartanInvolutionAtI (h : H ⟶ CommHopfAlgCat.of ℝ S) : Prop :=
  IsCartanInvolution (H.innerConjugationIso
    (h.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint))

/-- The Cartan condition at `i` tests the inner automorphism by the image of the imaginary
unit under the Deligne torus homomorphism. This is not a simp lemma: simplification keeps the
condition folded and removes conjugation directly. -/
theorem IsCartanInvolutionAtI.iff_innerConjugationIso {h : H ⟶ CommHopfAlgCat.of ℝ S} :
    IsCartanInvolutionAtI h ↔
      IsCartanInvolution (H.innerConjugationIso
        (h.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint)) :=
  (Iff.rfl)

/-- The Cartan condition at `i` is invariant under isomorphisms of the target group. -/
@[simp]
theorem IsCartanInvolutionAtI.iso_hom_comp_iff
    {e : K ≅ H} {h : H ⟶ CommHopfAlgCat.of ℝ S} :
    IsCartanInvolutionAtI (e.hom ≫ h) ↔ IsCartanInvolutionAtI h := by
  rw [IsCartanInvolutionAtI.iff_innerConjugationIso, IsCartanInvolutionAtI.iff_innerConjugationIso,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
  let x : HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ) :=
    h.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint
  have hconj : K.innerConjugationIso (e.hom.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) x) =
      e ≪≫ H.innerConjugationIso x ≪≫ e.symm := by
    apply Iso.ext
    apply (cancel_mono e.hom).mp
    exact (e.hom.innerConjugationIso_hom_comp x).trans (by simp)
  rw [hconj]
  exact isCartanInvolution_conj_iff e.symm

/-- The Cartan condition at `i` is invariant under conjugating the Deligne torus homomorphism
by a real point of the target group. This specialization states SV2 invariance in the
real-conjugacy formulation of a Shimura datum. Simplification uses
`IsCartanInvolutionAtI.iso_hom_comp_iff`. -/
theorem IsCartanInvolutionAtI.innerConjugationIso_iff
    {g : WithConv (H →ₐ[ℝ] ℝ)} {h : H ⟶ CommHopfAlgCat.of ℝ S} :
    IsCartanInvolutionAtI ((H.innerConjugationIso g).hom ≫ h) ↔ IsCartanInvolutionAtI h :=
  IsCartanInvolutionAtI.iso_hom_comp_iff

/-- **The centralizer of `h` is compact** when conjugation by `h(i)` is a Cartan involution: a real
point commuting with the image of `h` commutes with `h(i)`, so the Cartan involution fixes it. -/
theorem IsCartanInvolutionAtI.isCompact_stabilizer {h : H ⟶ CommHopfAlgCat.of ℝ S}
    (hh : IsCartanInvolutionAtI h) :
    IsCompact (MulAction.stabilizer (WithConv (H →ₐ[ℝ] ℝ)) h : Set (WithConv (H →ₐ[ℝ] ℝ))) := by
  rw [IsCartanInvolutionAtI.iff_innerConjugationIso] at hh
  refine (PointTopology.isHomeomorph_ofConv.isClosedEmbedding.isCompact_preimage
    hh.isCompact_setOf_comp_eq).of_isClosed_subset h.isClosed_stabilizer fun g hg ↦ ?_
  have hc : Commute g (BialgHom.mapDomain h.hom imaginaryUnitPoint) := by
    have := (h.mem_stabilizer_iff g).1 hg (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint
    rwa [HopfAlgebra.extendPoint_apply, ← AlgHom.mapValue_apply, Algebra.ofId_self,
      AlgHom.mapValue_id, MonoidHom.id_apply] at this
  have hp : h.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint =
      BialgHom.mapDomain h.hom imaginaryUnitPoint :=
    (h.mapPointsFunctor_app_apply _ _).trans (BialgHom.mapDomain_apply _ _).symm
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hp]
  exact (congrArg g.ofConv.comp (H.innerConjugationIso_hom_toAlgHom _)).trans <|
    WithConv.toConv_injective <| (HopfAlgebra.comp_pointConjugationAlgHom_self _ g).trans <| by
      rw [← hc.eq, mul_inv_cancel_right, WithConv.toConv_ofConv]

/-- Every Deligne torus homomorphism to a trivial real group satisfies the Cartan condition. -/
theorem IsCartanInvolutionAtI.of_augmentation_eq_bot
    {h : H ⟶ CommHopfAlgCat.of ℝ S} (hH : HopfIdeal.augmentation ℝ H = ⊥) :
    IsCartanInvolutionAtI h := by
  have hp (p : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) : p = 1 :=
    (AlgHom.subsingleton_withConv_of_augmentation_eq_bot hH).elim p 1
  rw [IsCartanInvolutionAtI.iff_innerConjugationIso,
    hp (h.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint),
    CommHopfAlgCat.innerConjugationIso_one, isCartanInvolution_iff_isCompact]
  exact ⟨by simp, Set.Subsingleton.isCompact
    (fun _ _ _ _ ↦ AlgHom.ext_of_augmentation_eq_bot _ _ hH)⟩

/-- A homomorphism from the Deligne torus to a product of two real groups satisfies the Cartan
condition at `i` exactly when both of its components do. -/
theorem isCartanInvolutionAtI_tensorProduct_iff
    {h : CommHopfAlgCat.of ℝ (H ⊗[ℝ] K) ⟶ CommHopfAlgCat.of ℝ S} :
    IsCartanInvolutionAtI h ↔
      IsCartanInvolutionAtI (CommHopfAlgCat.includeLeft H K ≫ h) ∧
        IsCartanInvolutionAtI (CommHopfAlgCat.includeRight H K ≫ h) := by
  rw [IsCartanInvolutionAtI.iff_innerConjugationIso, IsCartanInvolutionAtI.iff_innerConjugationIso,
    IsCartanInvolutionAtI.iff_innerConjugationIso,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
  let x : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.of ℝ (H ⊗[ℝ] K)) (CommAlgCat.of ℝ ℝ) :=
    h.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint
  exact (congrArg IsCartanInvolution
    (CommHopfAlgCat.innerConjugationIso_tensorProduct H K x)).to_iff.trans
      isCartanInvolution_tensorProductCongr_iff

/-- The Cartan condition at `i` for a homomorphism to the real extension of a product of rational
groups can be checked on the two components. Applied to the center quotients this gives SV2 for a
product. -/
theorem isCartanInvolutionAtI_baseChange_tensorProduct_iff
    {A B : CommHopfAlgCat.{0} ℚ}
    {h : CommHopfAlgCat.baseChange (K := ℝ) (CommHopfAlgCat.of ℚ (A ⊗[ℚ] B)) ⟶
      CommHopfAlgCat.of ℝ S} :
    IsCartanInvolutionAtI h ↔
      IsCartanInvolutionAtI
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeLeft A B) ≫ h) ∧
        IsCartanInvolutionAtI
          (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.includeRight A B) ≫ h) := by
  rw [← IsCartanInvolutionAtI.iso_hom_comp_iff
      (e := (CommHopfAlgCat.baseChangeTensorProductIso ℝ A B).symm),
    isCartanInvolutionAtI_tensorProduct_iff, Iso.symm_hom,
    CommHopfAlgCat.includeLeft_comp_baseChangeTensorProductIso_inv_assoc,
    CommHopfAlgCat.includeRight_comp_baseChangeTensorProductIso_inv_assoc]

end TauCeti.DeligneTorus

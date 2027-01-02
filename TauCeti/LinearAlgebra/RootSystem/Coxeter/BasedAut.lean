/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Aut
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length

/-!
# Based automorphisms as diagram automorphisms of the Weyl group

Let `b` be a base of a finite reduced crystallographic root pairing `P` with Weyl group `W`. A based
automorphism preserves the Cartan matrix, so its permutation
`RootPairing.Base.basedAutSupportPerm` of the simple roots is a diagram automorphism of the Coxeter
matrix of `b`. Conjugation by the automorphism is the automorphism of `W` that this diagram
automorphism induces. The lemmas on `CoxeterSystem.diagramAut`, such as its effect on lengths and on
standard parabolic subgroups, therefore apply to `RootPairing.Base.conjWeylGroup`.

## Main results

* `TauCeti.coxeterMatrixOfBase_basedAutSupportPerm`: a based automorphism preserves the Coxeter
  matrix.
* `TauCeti.conjWeylGroup_eq_diagramAut`: conjugation by a based automorphism is the diagram
  automorphism of the Weyl group given by the permutation of the simple roots.
* `TauCeti.conjWeylGroup_mem_parabolic_image_iff`: conjugation by a based automorphism `δ` carries
  the standard parabolic subgroup `W_J` to `W_{δ J}`.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]

/-- A based automorphism preserves the Coxeter matrix of the base. -/
theorem coxeterMatrixOfBase_basedAutSupportPerm (b : P.Base) (δ : b.basedAut) (i j : b.support) :
    coxeterMatrixOfBase P b (b.basedAutSupportPerm δ i) (b.basedAutSupportPerm δ j) =
      coxeterMatrixOfBase P b i j := by
  simp only [coxeterMatrixOfBase_apply, Base.cartanMatrix, Base.cartanMatrixIn_def,
    Base.coe_basedAutSupportPerm_apply, Hom.pairingIn_indexEquiv]

variable {P} [P.IsReduced] {b : P.Base}

/-- **Conjugation by a based automorphism `δ` is a diagram automorphism of the Weyl group**: it is
the automorphism of the Coxeter system induced by the permutation of the simple roots by `δ`. -/
theorem conjWeylGroup_eq_diagramAut (δ : b.basedAut) :
    b.conjWeylGroup δ = (weylCoxeterSystem P b).diagramAut (b.basedAutSupportPerm δ)
      (coxeterMatrixOfBase_basedAutSupportPerm P b δ) :=
  MulEquiv.toMonoidHom_injective <|
    (weylCoxeterSystem P b).eq_diagramAut_of_forall_apply_simple_eq _ _ _ fun i ↦ by simp

/-- **Conjugation by a based automorphism `δ` carries the standard parabolic subgroup `W_J` to
`W_{δ J}`.** -/
@[simp]
theorem conjWeylGroup_mem_parabolic_image_iff {δ : b.basedAut} {J : Set b.support}
    {w : P.weylGroup} :
    b.conjWeylGroup δ w ∈ (weylCoxeterSystem P b).parabolic (b.basedAutSupportPerm δ '' J) ↔
      w ∈ (weylCoxeterSystem P b).parabolic J := by
  rw [conjWeylGroup_eq_diagramAut, CoxeterSystem.diagramAut_mem_parabolic_image_iff]

end TauCeti

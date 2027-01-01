/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.BaseChange
public import TauCeti.Algebra.TensorProduct.BaseChange

/-! # Scalar and inner conjugation on class functions -/

public section

open CategoryTheory TensorProduct
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

/-- The base-change comparison of class functions respects the action on the scalar
tensor factor. -/
theorem coe_classFunctionsBaseChangeEquiv_smul {k L H : Type*}
    [CommRing k] [CommRing L] [CommRing H] [Algebra k L] [_root_.HopfAlgebra k H] [Module.Flat k L]
    (σ : L ≃ₐ[k] L)
    (z : L ⊗[k] classFunctions k H) :
    (classFunctionsBaseChangeEquiv k L H (σ • z) : L ⊗[k] H) =
      σ • (classFunctionsBaseChangeEquiv k L H z : L ⊗[k] H) := by
  induction z using TensorProduct.inductionOn with
  | tmul s f => simp only [ScalarAut.smul_tmul, coe_classFunctionsBaseChangeEquiv_tmul]
  | add z w hz hw => simp only [ScalarAut.smul_add_tensor, map_add, Subalgebra.coe_add, hz, hw]

end TauCeti.HopfAlgebra

namespace TauCeti.GaloisPoints

universe u

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
variable {H : _root_.CommHopfAlgCat.{u} k}

/-- Inner conjugation fixes every geometric class function. -/
theorem conjIso_apply_of_mem_classFunctions (g : GaloisPoints k H L)
    {f : L ⊗[k] H} (hf : f ∈ classFunctions L (L ⊗[k] H)) :
    (conjIso g).hom.hom f = f := by
  rw [conjIso_def, ← BialgHom.coe_toAlgHom,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  exact pointConjugationAlgHom_apply_of_mem_classFunctions hf _

end TauCeti.GaloisPoints

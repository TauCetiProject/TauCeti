/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic

/-!
# Inner conjugation on class functions

Inner conjugation fixes regular class functions. Together with the scalar equivariance of
the base-change comparison, this lets the geometric pullback of an inner twist descend.
-/

public section

open CategoryTheory TensorProduct
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
variable {H : _root_.CommHopfAlgCat.{u} k}

/-- For a commutative `k`-algebra `L`, conjugation by an `L`-point of `H` fixes every
function belonging to the class-function subalgebra over `L`. -/
theorem conjIso_apply_of_mem_classFunctions (g : GaloisPoints k H L)
    {f : L ⊗[k] H} (hf : f ∈ classFunctions L (L ⊗[k] H)) :
    (conjIso g).hom.hom f = f := by
  rw [conjIso_def, ← BialgHom.coe_toAlgHom,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  exact pointConjugationAlgHom_apply_of_mem_classFunctions hf _

end TauCeti.GaloisPoints

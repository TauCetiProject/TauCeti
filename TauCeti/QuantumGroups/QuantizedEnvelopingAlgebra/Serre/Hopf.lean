/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation

/-!
# The Hopf algebra of the Drinfeld–Jimbo presentation

When each simple-root parameter is nonzero and of infinite multiplicative order, the
Drinfeld–Jimbo comparison transports the Hopf structure to the Serre presentation.

See G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
1993, §3.1 and Theorem 33.1.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} [h : Fact (∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))]

local notation "S" => SerrePresentation D q
local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "φ" => serrePresentationEquiv h.out

/-- The coproduct transported to the Serre presentation by the Drinfeld–Jimbo comparison. -/
noncomputable def SerrePresentation.comulAlgHom : S →ₐ[K] S ⊗[K] S :=
  (Algebra.TensorProduct.map (φ).symm.toAlgHom (φ).symm.toAlgHom).comp
    ((QuantizedEnvelopingAlgebra.comulAlgHom D q).comp (φ).toAlgHom)

/-- The transported coproduct is coassociative. -/
theorem SerrePresentation.comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc K K K S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map SerrePresentation.comulAlgHom (.id K S)).comp
        SerrePresentation.comulAlgHom) =
      (Algebra.TensorProduct.map (.id K S) SerrePresentation.comulAlgHom).comp
        SerrePresentation.comulAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;>
    simp [SerrePresentation.comulAlgHom, simpleK_def, simpleKInv_def,
      TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc, Algebra.TensorProduct.one_def]

/-- The transported counit satisfies the left counit identity. -/
theorem SerrePresentation.counit_comulAlgHom_left :
    (Algebra.TensorProduct.map ((counitAlgHom D q).comp (φ).toAlgHom) (.id K S)).comp
      SerrePresentation.comulAlgHom = (Algebra.TensorProduct.lid K S).symm.toAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;>
    simp [SerrePresentation.comulAlgHom, simpleK_def, simpleKInv_def]

/-- The transported counit satisfies the right counit identity. -/
theorem SerrePresentation.counit_comulAlgHom_right :
    (Algebra.TensorProduct.map (.id K S) ((counitAlgHom D q).comp (φ).toAlgHom)).comp
      SerrePresentation.comulAlgHom = (Algebra.TensorProduct.rid K K S).symm.toAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;>
    simp [SerrePresentation.comulAlgHom, simpleK_def, simpleKInv_def]

/-- The Serre presentation inherits the bialgebra structure of the quantized enveloping
algebra at generic simple-root parameters. -/
noncomputable instance SerrePresentation.instBialgebra : Bialgebra K S :=
  Bialgebra.ofAlgHom SerrePresentation.comulAlgHom ((counitAlgHom D q).comp (φ).toAlgHom)
    SerrePresentation.comulAlgHom_coassoc SerrePresentation.counit_comulAlgHom_left
    SerrePresentation.counit_comulAlgHom_right

/-- At generic simple-root parameters, the Drinfeld–Jimbo comparison is an isomorphism of
bialgebras. -/
noncomputable def serrePresentationBialgEquiv : S ≃ₐc[K] U := by
  refine BialgEquiv.ofAlgEquiv φ rfl ?_
  have hcomp : (φ).toAlgHom.comp (φ).symm.toAlgHom = AlgHom.id K U :=
    AlgHom.ext (φ).apply_symm_apply
  calc
    _ = (Algebra.TensorProduct.map (φ).toAlgHom (φ).toAlgHom).comp
        SerrePresentation.comulAlgHom := (rfl)
    _ = _ := by
      rw [SerrePresentation.comulAlgHom, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
        hcomp, Algebra.TensorProduct.map_id, AlgHom.id_comp, bialgebra_comulAlgHom]

/-- The Serre presentation inherits the Hopf structure of the quantized enveloping algebra
at generic simple-root parameters. -/
noncomputable instance SerrePresentation.instHopfAlgebra : HopfAlgebra K S :=
  serrePresentationBialgEquiv.hopfAlgebra

@[simp] theorem serrePresentationBialgEquiv_apply (x : S) :
    serrePresentationBialgEquiv x = φ x := (rfl)

end TauCeti.QuantizedEnvelopingAlgebra

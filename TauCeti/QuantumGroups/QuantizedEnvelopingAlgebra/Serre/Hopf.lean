/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation

import all Mathlib.RingTheory.HopfAlgebra.Basic
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Sum

/-!
# The Hopf algebra of the Drinfeld–Jimbo presentation

The Serre presentation has a counit for every parameter. When each simple-root parameter is
nonzero and of infinite multiplicative order, the Drinfeld–Jimbo comparison transports the
Hopf structure to the Serre presentation.

See G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
1993, §3.1 and Theorem 33.1.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  {D : CartanDatum ι X Y} {q : K}

local notation "S" => SerrePresentation D q

/-- The counit of the Serre presentation sends `Eᵢ` and `Fᵢ` to `0` and `K_y` to `1`. -/
noncomputable def SerrePresentation.counitAlgHom : S →ₐ[K] K :=
  SerrePresentation.lift WithoutSerre.counitTuple (fun _ _ _ => by simp [serreSum_def])
    (fun _ _ _ => by simp [serreSum_def])

/-- The Serre presentation is nontrivial for every parameter, as witnessed by its counit. -/
instance SerrePresentation.instNontrivial : Nontrivial S :=
  SerrePresentation.counitAlgHom.toRingHom.domain_nontrivial

@[simp] theorem SerrePresentation.counitAlgHom_e (i : ι) :
    SerrePresentation.counitAlgHom (SerrePresentation.e D q i) = 0 := by
  simp [SerrePresentation.counitAlgHom]

@[simp] theorem SerrePresentation.counitAlgHom_f (i : ι) :
    SerrePresentation.counitAlgHom (SerrePresentation.f D q i) = 0 := by
  simp [SerrePresentation.counitAlgHom]

@[simp] theorem SerrePresentation.counitAlgHom_k (y : Y) :
    SerrePresentation.counitAlgHom (SerrePresentation.k D q y) = 1 := by
  simp [SerrePresentation.counitAlgHom]

variable [h : Fact (∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))]

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "φ" => serrePresentationEquiv h.out

/-- The coproduct transported to the Serre presentation by the Drinfeld–Jimbo comparison. -/
noncomputable def SerrePresentation.comulAlgHom : S →ₐ[K] S ⊗[K] S :=
  let : DecidableEq ι := Classical.decEq ι
  (Algebra.TensorProduct.map (φ).symm.toAlgHom (φ).symm.toAlgHom).comp
    ((QuantizedEnvelopingAlgebra.comulAlgHom D q).comp (φ).toAlgHom)

@[simp] theorem SerrePresentation.comulAlgHom_e (i : ι) :
    SerrePresentation.comulAlgHom (SerrePresentation.e D q i) =
      SerrePresentation.e D q i ⊗ₜ[K] 1 +
        SerrePresentation.k D q (D.simpleTorus i) ⊗ₜ[K] SerrePresentation.e D q i := by
  let : DecidableEq ι := Classical.decEq ι
  simp [SerrePresentation.comulAlgHom, simpleK_def]

@[simp] theorem SerrePresentation.comulAlgHom_f (i : ι) :
    SerrePresentation.comulAlgHom (SerrePresentation.f D q i) =
      SerrePresentation.f D q i ⊗ₜ[K] SerrePresentation.k D q (-D.simpleTorus i) +
        1 ⊗ₜ[K] SerrePresentation.f D q i := by
  let : DecidableEq ι := Classical.decEq ι
  simp [SerrePresentation.comulAlgHom, simpleKInv_def]

@[simp] theorem SerrePresentation.comulAlgHom_k (y : Y) :
    SerrePresentation.comulAlgHom (SerrePresentation.k D q y) =
      SerrePresentation.k D q y ⊗ₜ[K] SerrePresentation.k D q y := by
  let : DecidableEq ι := Classical.decEq ι
  simp [SerrePresentation.comulAlgHom]

/-- The transported coproduct is coassociative. -/
theorem SerrePresentation.comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc K K K S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map SerrePresentation.comulAlgHom (.id K S)).comp
        SerrePresentation.comulAlgHom) =
      (Algebra.TensorProduct.map (.id K S) SerrePresentation.comulAlgHom).comp
        SerrePresentation.comulAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc, Algebra.TensorProduct.one_def]

/-- The counit satisfies the left counit identity. -/
theorem SerrePresentation.counit_comulAlgHom_left :
    (Algebra.TensorProduct.map SerrePresentation.counitAlgHom (.id K S)).comp
      SerrePresentation.comulAlgHom = (Algebra.TensorProduct.lid K S).symm.toAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;> simp

/-- The counit satisfies the right counit identity. -/
theorem SerrePresentation.counit_comulAlgHom_right :
    (Algebra.TensorProduct.map (.id K S) SerrePresentation.counitAlgHom).comp
      SerrePresentation.comulAlgHom = (Algebra.TensorProduct.rid K K S).symm.toAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;> simp

/-- The Serre presentation inherits the bialgebra structure of the quantized enveloping
algebra at generic simple-root parameters. -/
noncomputable instance SerrePresentation.instBialgebra : Bialgebra K S :=
  Bialgebra.ofAlgHom SerrePresentation.comulAlgHom SerrePresentation.counitAlgHom
    SerrePresentation.comulAlgHom_coassoc SerrePresentation.counit_comulAlgHom_left
    SerrePresentation.counit_comulAlgHom_right

@[simp] theorem SerrePresentation.bialgebra_comulAlgHom :
    Bialgebra.comulAlgHom K S = SerrePresentation.comulAlgHom :=
  AlgHom.ext fun _ => rfl

@[simp] theorem SerrePresentation.bialgebra_comul :
    Coalgebra.comul (R := K) (A := S) = SerrePresentation.comulAlgHom.toLinearMap := (rfl)

@[simp] theorem SerrePresentation.bialgebra_counitAlgHom :
    Bialgebra.counitAlgHom K S = SerrePresentation.counitAlgHom :=
  AlgHom.ext fun _ => rfl

@[simp] theorem SerrePresentation.bialgebra_counit :
    Coalgebra.counit (R := K) (A := S) = SerrePresentation.counitAlgHom.toLinearMap := (rfl)

section Comparison

variable [inst : DecidableEq ι]

/-- At generic simple-root parameters, the Drinfeld–Jimbo comparison is an isomorphism of
bialgebras. -/
noncomputable def serrePresentationBialgEquiv : S ≃ₐc[K] U := by
  refine BialgEquiv.ofAlgEquiv φ ?_ ?_
  · rw [bialgebra_counitAlgHom, SerrePresentation.bialgebra_counitAlgHom]
    apply SerrePresentation.hom_ext <;> intro x <;> simp
  · have hinst : inst = Classical.decEq ι := Subsingleton.elim _ _
    subst inst
    let : DecidableEq ι := Classical.decEq ι
    rw [SerrePresentation.bialgebra_comulAlgHom, bialgebra_comulAlgHom,
      SerrePresentation.comulAlgHom, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
      AlgEquiv.comp_symm, Algebra.TensorProduct.map_id, AlgHom.id_comp]

@[simp] theorem serrePresentationBialgEquiv_apply (x : S) :
    serrePresentationBialgEquiv x = φ x := (rfl)

@[simp] theorem serrePresentationBialgEquiv_symm_apply (x : U) :
    serrePresentationBialgEquiv.symm x = (φ).symm x := (rfl)

end Comparison

/-- The Serre presentation inherits the Hopf structure of the quantized enveloping algebra
at generic simple-root parameters. -/
noncomputable instance SerrePresentation.instHopfAlgebra : HopfAlgebra K S :=
  let : DecidableEq ι := Classical.decEq ι
  let equiv : S ≃ₐc[K] U := serrePresentationBialgEquiv
  -- Reduce Mathlib's transport privately while exposing the canonical bialgebra projection.
  { toBialgebra := SerrePresentation.instBialgebra
    antipode := private_decl% (
      let antipode : S →ₗ[K] S := equiv.hopfAlgebra.toHopfAlgebraStruct.antipode
      antipode)
    mul_antipode_rTensor_comul := by exact equiv.hopfAlgebra.mul_antipode_rTensor_comul
    mul_antipode_lTensor_comul := by exact equiv.hopfAlgebra.mul_antipode_lTensor_comul }

/-- The antipode on the Serre presentation is transported from the quantized enveloping algebra by
`serrePresentationEquiv`. -/
theorem SerrePresentation.hopfAlgebra_antipode [DecidableEq ι] :
    HopfAlgebra.antipode K (A := S) =
      (φ).symm.toLinearMap ∘ₗ HopfAlgebra.antipode K (A := U) ∘ₗ (φ).toLinearMap := by
  ext x
  let equiv : S ≃ₐc[K] U := serrePresentationBialgEquiv
  have hx := congrArg equiv.symm (BialgHomClass.map_antipode equiv x)
  rw [BialgEquiv.symm_apply_apply] at hx
  simpa only [equiv, serrePresentationBialgEquiv_apply, serrePresentationBialgEquiv_symm_apply,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] using hx

@[simp] theorem SerrePresentation.antipode_e (i : ι) :
    HopfAlgebra.antipode K (SerrePresentation.e D q i) =
      -(SerrePresentation.k D q (-D.simpleTorus i) * SerrePresentation.e D q i) := by
  let : DecidableEq ι := Classical.decEq ι
  simp [SerrePresentation.hopfAlgebra_antipode, simpleKInv_def]

@[simp] theorem SerrePresentation.antipode_f (i : ι) :
    HopfAlgebra.antipode K (SerrePresentation.f D q i) =
      -(SerrePresentation.f D q i * SerrePresentation.k D q (D.simpleTorus i)) := by
  let : DecidableEq ι := Classical.decEq ι
  simp [SerrePresentation.hopfAlgebra_antipode, simpleK_def]

@[simp] theorem SerrePresentation.antipode_k (y : Y) :
    HopfAlgebra.antipode K (SerrePresentation.k D q y) = SerrePresentation.k D q (-y) := by
  let : DecidableEq ι := Classical.decEq ι
  simp [SerrePresentation.hopfAlgebra_antipode]

end TauCeti.QuantizedEnvelopingAlgebra

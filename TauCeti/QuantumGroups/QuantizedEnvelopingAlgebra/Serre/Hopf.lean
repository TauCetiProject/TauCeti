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

/-- The counit transported to the Serre presentation by the Drinfeld–Jimbo comparison. -/
noncomputable def SerrePresentation.counitAlgHom : S →ₐ[K] K :=
  (QuantizedEnvelopingAlgebra.counitAlgHom D q).comp (φ).toAlgHom

@[simp] theorem SerrePresentation.comulAlgHom_e (i : ι) :
    SerrePresentation.comulAlgHom (SerrePresentation.e D q i) =
      SerrePresentation.e D q i ⊗ₜ[K] 1 +
        SerrePresentation.k D q (D.simpleTorus i) ⊗ₜ[K] SerrePresentation.e D q i := by
  simp [SerrePresentation.comulAlgHom, simpleK_def]

@[simp] theorem SerrePresentation.comulAlgHom_f (i : ι) :
    SerrePresentation.comulAlgHom (SerrePresentation.f D q i) =
      SerrePresentation.f D q i ⊗ₜ[K] SerrePresentation.k D q (-D.simpleTorus i) +
        1 ⊗ₜ[K] SerrePresentation.f D q i := by
  simp [SerrePresentation.comulAlgHom, simpleKInv_def]

@[simp] theorem SerrePresentation.comulAlgHom_k (y : Y) :
    SerrePresentation.comulAlgHom (SerrePresentation.k D q y) =
      SerrePresentation.k D q y ⊗ₜ[K] SerrePresentation.k D q y := by
  simp [SerrePresentation.comulAlgHom]

@[simp] theorem SerrePresentation.counitAlgHom_e (i : ι) :
    SerrePresentation.counitAlgHom (SerrePresentation.e D q i) = 0 := by
  simp [SerrePresentation.counitAlgHom]

@[simp] theorem SerrePresentation.counitAlgHom_f (i : ι) :
    SerrePresentation.counitAlgHom (SerrePresentation.f D q i) = 0 := by
  simp [SerrePresentation.counitAlgHom]

@[simp] theorem SerrePresentation.counitAlgHom_k (y : Y) :
    SerrePresentation.counitAlgHom (SerrePresentation.k D q y) = 1 := by
  simp [SerrePresentation.counitAlgHom]

/-- The transported coproduct is coassociative. -/
theorem SerrePresentation.comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc K K K S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map SerrePresentation.comulAlgHom (.id K S)).comp
        SerrePresentation.comulAlgHom) =
      (Algebra.TensorProduct.map (.id K S) SerrePresentation.comulAlgHom).comp
        SerrePresentation.comulAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc, Algebra.TensorProduct.one_def]

/-- The transported counit satisfies the left counit identity. -/
theorem SerrePresentation.counit_comulAlgHom_left :
    (Algebra.TensorProduct.map SerrePresentation.counitAlgHom (.id K S)).comp
      SerrePresentation.comulAlgHom = (Algebra.TensorProduct.lid K S).symm.toAlgHom := by
  apply SerrePresentation.hom_ext <;> intro x <;> simp

/-- The transported counit satisfies the right counit identity. -/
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

@[simp] theorem serrePresentationBialgEquiv_apply (x : S) :
    serrePresentationBialgEquiv x = φ x := (rfl)

@[simp] theorem serrePresentationBialgEquiv_symm_apply (x : U) :
    serrePresentationBialgEquiv.symm x = (φ).symm x := (rfl)

/-- The Serre presentation inherits the Hopf structure of the quantized enveloping algebra
at generic simple-root parameters. -/
noncomputable instance SerrePresentation.instHopfAlgebra : HopfAlgebra K S where
  toBialgebra := SerrePresentation.instBialgebra
  antipode := (φ).symm.toLinearMap ∘ₗ HopfAlgebra.antipode K (A := U) ∘ₗ (φ).toLinearMap
  mul_antipode_rTensor_comul := by
    ext a
    refine (φ).injective ?_
    simpa [-SerrePresentation.bialgebra_comul, ← (Coalgebra.Repr.arbitrary K a).eq,
        AlgHomClass.commutes, SerrePresentation.counitAlgHom] using
      HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit <|
        (Coalgebra.Repr.arbitrary K a).induced serrePresentationBialgEquiv.toCoalgHom
  mul_antipode_lTensor_comul := by
    ext a
    refine (φ).injective ?_
    simpa [-SerrePresentation.bialgebra_comul, ← (Coalgebra.Repr.arbitrary K a).eq,
        AlgHomClass.commutes, SerrePresentation.counitAlgHom] using
      HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit <|
        (Coalgebra.Repr.arbitrary K a).induced serrePresentationBialgEquiv.toCoalgHom

/-- The antipode on the Serre presentation is transported from the quantized enveloping algebra by
`serrePresentationEquiv`. -/
theorem SerrePresentation.hopfAlgebra_antipode :
    HopfAlgebra.antipode K (A := S) =
      (φ).symm.toLinearMap ∘ₗ HopfAlgebra.antipode K (A := U) ∘ₗ (φ).toLinearMap := by
  ext x; rfl

@[simp] theorem SerrePresentation.antipode_e (i : ι) :
    HopfAlgebra.antipode K (SerrePresentation.e D q i) =
      -(SerrePresentation.k D q (-D.simpleTorus i) * SerrePresentation.e D q i) := by
  simp [SerrePresentation.hopfAlgebra_antipode, simpleKInv_def]

@[simp] theorem SerrePresentation.antipode_f (i : ι) :
    HopfAlgebra.antipode K (SerrePresentation.f D q i) =
      -(SerrePresentation.f D q i * SerrePresentation.k D q (D.simpleTorus i)) := by
  simp [SerrePresentation.hopfAlgebra_antipode, simpleK_def]

@[simp] theorem SerrePresentation.antipode_k (y : Y) :
    HopfAlgebra.antipode K (SerrePresentation.k D q y) = SerrePresentation.k D q (-y) := by
  simp [SerrePresentation.hopfAlgebra_antipode]

end TauCeti.QuantizedEnvelopingAlgebra

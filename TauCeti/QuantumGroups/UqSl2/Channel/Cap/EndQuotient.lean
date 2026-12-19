/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Channel.Cap.End
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The native tensor End quotient acting faithfully on the cap kernel

The actual restriction morphism identifies its ring-kernel quotient with the
full equivariant End algebra of the cap kernel. Away from q²=1 this is the
scalar field, including the nonsimple q²=-1 boundary. The quotient therefore
removes precisely the raw-channel direction without normalizing that channel.
-/

public noncomputable section

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)]

/-- The scalar field is the full equivariant End algebra of the native cap kernel. -/
@[expose] def nativeCapKernelEndScalarEquiv (hq : q ^ 2 ≠ 1) :
    Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)) ≃ₐ[ℂ] ℂ := by
  let f : ℂ →ₐ[ℂ] Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)) :=
    Algebra.ofId ℂ _
  have hmap (c : ℂ) : f c = c • 1 := by
    simp only [f, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  have hinj : Function.Injective f := by
    intro c d h
    obtain ⟨a, _, hu⟩ := nativeCapKernelEnd_eq_scalar q hq (f c)
    exact (hu c (hmap c)).trans (hu d (h.trans (hmap d))).symm
  have hsurj : Function.Surjective f := by
    intro φ
    obtain ⟨c, hc, _⟩ := nativeCapKernelEnd_eq_scalar q hq φ
    exact ⟨c, (hmap c).trans hc.symm⟩
  exact (AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- The inverse scalar-coordinate map is the actual scalar identity. -/
@[simp] theorem nativeCapKernelEndScalarEquiv_symm_apply (hq : q ^ 2 ≠ 1) (c : ℂ) :
    (nativeCapKernelEndScalarEquiv hq).symm c = c • 1 := rfl

/-- The actual restriction kernel quotient is the full native cap-kernel End algebra. -/
@[expose] def nativeCapKernelEndQuotientEquiv (hq : q ^ 2 ≠ 1) :
    (Module.End (UqSl2 q) (NativeChannelTensor q) ⧸
      RingHom.ker (nativeCapKernelEndRestriction hq :
        Module.End (UqSl2 q) (NativeChannelTensor q) →+*
          Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)))) ≃ₐ[ℂ]
        Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)) :=
  Ideal.quotientKerAlgEquivOfSurjective (f := nativeCapKernelEndRestriction hq)
    (nativeCapKernelEndRestriction_surjective hq)

/-- On actual tensor End representatives, the quotient equivalence is restriction. -/
@[simp] theorem nativeCapKernelEndQuotientEquiv_mk (hq : q ^ 2 ≠ 1)
    (φ : Module.End (UqSl2 q) (NativeChannelTensor q)) :
    nativeCapKernelEndQuotientEquiv hq (Ideal.Quotient.mk _ φ) =
      nativeCapKernelEndRestriction hq φ := rfl

/-- Scalar coordinates on the faithful native End quotient. -/
@[expose] def nativeCapKernelEndScalarQuotientEquiv (hq : q ^ 2 ≠ 1) :
    (Module.End (UqSl2 q) (NativeChannelTensor q) ⧸
      RingHom.ker (nativeCapKernelEndRestriction hq :
        Module.End (UqSl2 q) (NativeChannelTensor q) →+*
          Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)))) ≃ₐ[ℂ] ℂ :=
  (nativeCapKernelEndQuotientEquiv hq).trans (nativeCapKernelEndScalarEquiv hq)

/-- A scalar tensor identity has its own scalar as the quotient coordinate. -/
@[simp] theorem nativeCapKernelEndScalarQuotientEquiv_mk_scalar (hq : q ^ 2 ≠ 1)
    (c : ℂ) :
    nativeCapKernelEndScalarQuotientEquiv hq (Ideal.Quotient.mk _ (c • 1)) = c := by
  change nativeCapKernelEndScalarEquiv hq
    (nativeCapKernelEndRestriction hq (c • 1)) = c
  rw [map_smul, map_one, ← nativeCapKernelEndScalarEquiv_symm_apply hq]
  exact (nativeCapKernelEndScalarEquiv hq).apply_symm_apply c

/-- Every faithful quotient class has a unique scalar-identity representative. -/
theorem nativeCapKernelEndQuotient_unique_scalar (hq : q ^ 2 ≠ 1)
    (z : Module.End (UqSl2 q) (NativeChannelTensor q) ⧸
      RingHom.ker (nativeCapKernelEndRestriction hq :
        Module.End (UqSl2 q) (NativeChannelTensor q) →+*
          Module.End (UqSl2 q) (LinearMap.ker (nativeChannelCapMap q)))) :
    ∃! c : ℂ, z = Ideal.Quotient.mk _ (c • 1) := by
  refine ⟨nativeCapKernelEndScalarQuotientEquiv hq z, ?_, ?_⟩
  · apply (nativeCapKernelEndScalarQuotientEquiv hq).injective
    simp only [nativeCapKernelEndScalarQuotientEquiv_mk_scalar]
  · intro c hc
    have h := congrArg (nativeCapKernelEndScalarQuotientEquiv hq) hc
    simpa only [nativeCapKernelEndScalarQuotientEquiv_mk_scalar] using h.symm

end TauCeti.UqSl2

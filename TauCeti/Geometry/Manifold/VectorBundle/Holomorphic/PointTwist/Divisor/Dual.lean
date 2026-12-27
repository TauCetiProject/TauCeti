/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Divisor
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.TensorSections
import TauCeti.Topology.VectorBundle.Dual

/-!
# Duality of divisor lines

Reversing every sign in a list of signed points identifies the resulting divisor line
with the dual of the original line. This is the line factor in the Serre duality
comparison between positive twists of a bundle and negative twists of its dual.
The identification is holomorphic even at a point occurring with multiplicity.
In the fibre models the pairing is multiplication, since the signed transition
factors of the two lines cancel in every common chart.

Tensoring this identification with a finite-rank bundle `E` transfers
`eventually_subsingleton_negDivisorTwist` to `E ⊗ 𝒪(mD)*` for large `m`.
In the Serre duality application `E` is the canonical bundle tensored with the
dual of the bundle whose first cohomology is under study.

## References

* O. Forster, *Lectures on Riemann Surfaces*, §§16–17.
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

local notation "Opp" => List.map (fun p : X × Bool ↦ (Prod.fst p, !Prod.snd p))
local notation "DualLine" => fun D : List (X × Bool) ↦
  fun z ↦ StrongDual ℂ (VectorBundleCore.Fiber (divisorCore D) z)

/-- Opposite divisor lines have the same preferred chart domains. -/
@[simp] theorem divisorCore_trivializationAt_baseSet_opp (D : List (X × Bool)) (a : X) :
    (trivializationAt ℂ (divisorCore (Opp D)).Fiber a).baseSet =
      (trivializationAt ℂ (divisorCore D).Fiber a).baseSet := by
  classical
  induction D with
  | nil => rfl
  | cons p D ih =>
    obtain ⟨x, s⟩ := p
    rw [List.map_cons, divisorCore_cons, divisorCore_cons]
    ext z
    simp only [mem_signedPointTwistCore_trivializationAt_baseSet, signedPointTwistCore_indexAt,
      mem_signedPointTwistCore_baseSet, ih]

/-- Multiplication of opposite divisor coordinates is invariant under a change to
any common preferred chart. -/
theorem divisorCore_trivializationAt_mul_trivializationAt_opp (D : List (X × Bool)) {a z : X}
    (hz : z ∈ (trivializationAt ℂ (divisorCore D).Fiber a).baseSet)
    (v w : ℂ) :
    (trivializationAt ℂ (divisorCore D).Fiber a ⟨z, v⟩).2 *
      (trivializationAt ℂ (divisorCore (Opp D)).Fiber a ⟨z, w⟩).2 = v * w := by
  classical
  induction D with
  | nil =>
    exact congrArg₂ (· * ·) (divisorCore_nil_trivializationAt_snd a ⟨z, v⟩)
      (divisorCore_nil_trivializationAt_snd a ⟨z, w⟩)
  | cons p D ih =>
    obtain ⟨x, s⟩ := p
    rw [divisorCore_cons, mem_signedPointTwistCore_trivializationAt_baseSet,
      signedPointTwistCore_indexAt, mem_signedPointTwistCore_baseSet] at hz
    have hz' : z ∈ (trivializationAt ℂ (divisorCore (Opp D)).Fiber a).baseSet := by
      rw [divisorCore_trivializationAt_baseSet_opp]
      exact hz.1
    rw [List.map_cons, divisorCore_cons, divisorCore_cons,
      (divisorCore D).signedPointTwistCore_chart hz.1 x v,
      (divisorCore (Opp D)).signedPointTwistCore_chart hz' x w]
    rw [smul_eq_mul, smul_eq_mul, mul_mul_mul_comm, signedPointTwistFactor_not,
      signedPointTwistFactor_mul_swap hz.2 (mem_pointTwistBaseSet_decide x z), one_mul]
    exact ih hz.1

/-- The perfect pairing of opposite divisor lines, as a fibrewise equivalence
from the line of the opposite divisor to the continuous dual. -/
def divisorCoreDualEquiv (D : List (X × Bool)) (z : X) :
    (divisorCore (Opp D)).Fiber z ≃L[ℂ] DualLine D z :=
  (ContinuousLinearMap.toSpanSingletonCLE : ℂ ≃L[ℂ] StrongDual ℂ ℂ)

@[simp] theorem divisorCoreDualEquiv_apply (D : List (X × Bool)) (z : X) (w v : ℂ) :
    divisorCoreDualEquiv D z w v = v * w := (rfl)

@[simp] theorem divisorCoreDualEquiv_symm_apply (D : List (X × Bool)) (z : X)
    (φ : DualLine D z) : (divisorCoreDualEquiv D z).symm φ = φ (1 : ℂ) := (rfl)

variable {n : ℕ∞ω}

/-- The perfect pairing identifies the opposite line holomorphically with the dual. -/
theorem contMDiff_divisorCoreDualEquiv (D : List (X × Bool)) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, StrongDual ℂ ℂ)) n
      (fun p : TotalSpace ℂ (divisorCore (Opp D)).Fiber ↦
        TotalSpace.mk' (StrongDual ℂ ℂ) (E := DualLine D) p.proj
          (divisorCoreDualEquiv D p.proj p.snd)) := by
  refine contMDiff_bundleMap_of_constant_coordinates (fun z ↦ divisorCoreDualEquiv D z)
    (ContinuousLinearMap.toSpanSingletonCLE : ℂ ≃L[ℂ] StrongDual ℂ ℂ).toContinuousLinearMap ?_
  intro a z hz w
  have h := (mem_dual_trivializationAt_baseSet (divisorCore D).Fiber a).mp hz.2
  rw [dual_trivializationAt_apply_snd]
  apply ContinuousLinearMap.ext
  intro v
  let e := trivializationAt ℂ (divisorCore D).Fiber a
  have hv := divisorCore_trivializationAt_mul_trivializationAt_opp D h (e.symmL ℂ z v) w
  rw [← e.continuousLinearMapAt_apply_of_mem ℂ h, e.continuousLinearMapAt_symmL h] at hv
  rw [ContinuousLinearMap.comp_apply, divisorCoreDualEquiv_apply D z w (e.symmL ℂ z v),
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.toSpanSingletonCLE_apply_apply,
    smul_eq_mul]
  exact hv.symm

open scoped TensorProduct
open Filter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)] [∀ z, TopologicalSpace (E z)]
  [FiberBundle F E] [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [VectorBundle ℂ F E]

local notation "OppTw" => fun D : List (X × Bool) ↦
  fun z ↦ E z ⊗[ℂ] VectorBundleCore.Fiber (divisorCore (Opp D)) z
local notation "DualTw" => fun D : List (X × Bool) ↦ fun z ↦ E z ⊗[ℂ] DualLine D z

variable (F E) in
/-- If the holomorphic sections of E form a finite-dimensional space and the effective
divisor meets every component, E tensored with the dual of the line of a sufficiently
high multiple has only the zero holomorphic section. -/
theorem eventually_subsingleton_dualDivisorTwist [FiniteDimensional ℂ Cₛ^ω⟮𝓘(ℂ); F, E⟯]
    {A : Multiset X} (hA : ∀ x, ∃ z ∈ connectedComponent x, z ∈ A) :
    ∀ᶠ m : ℕ in atTop, ∀ (d : List X), (↑d : Multiset X) = m • A →
      ∀ [∀ z, TopologicalSpace (DualTw (d.map fun y ↦ (y, true)) z)]
        [∀ z, IsModuleTopology ℂ (DualTw (d.map fun y ↦ (y, true)) z)],
        Subsingleton Cₛ^ω⟮𝓘(ℂ); ProjectiveTensor ℂ F (StrongDual ℂ ℂ),
          DualTw (d.map fun y ↦ (y, true))⟯ := by
  filter_upwards [eventually_subsingleton_negDivisorTwist F E hA] with m hm d hd _ _
  have hneg : ∀ [∀ z, TopologicalSpace (OppTw (d.map fun y ↦ (y, true)) z)]
      [∀ z, IsModuleTopology ℂ (OppTw (d.map fun y ↦ (y, true)) z)],
      Subsingleton Cₛ^ω⟮𝓘(ℂ); ProjectiveTensor ℂ F ℂ, OppTw (d.map fun y ↦ (y, true))⟯ := by
    dsimp only
    have hopp : Opp (d.map fun y ↦ (y, true)) = d.map fun y ↦ (y, false) := by
      simp [Function.comp_def]
    rw [hopp]
    exact @hm d hd
  let t : ∀ z, TopologicalSpace (OppTw (d.map fun y ↦ (y, true)) z) := fun _ ↦ moduleTopology ℂ _
  let ht : ∀ z, IsModuleTopology ℂ (OppTw (d.map fun y ↦ (y, true)) z) := fun _ ↦ ⟨rfl⟩
  have := @hneg t ht
  let := VectorBundle.isTopologicalAddGroup ℂ F E
  let := VectorBundle.continuousSMul ℂ F E
  let e := ContMDiffSection.tensorCongrEquiv (IB := 𝓘(ℂ)) (n := ω) (F₁ := F) (F₁' := F)
    (F₂ := ℂ) (F₂' := StrongDual ℂ ℂ) (fun z ↦ ContinuousLinearEquiv.refl ℂ (E z))
    (divisorCoreDualEquiv (d.map fun y ↦ (y, true)))
    (contMDiff_id.congr fun _ ↦ rfl) (contMDiff_divisorCoreDualEquiv _)
  exact e.symm.injective.subsingleton

end TauCeti

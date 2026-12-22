/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.RingTheory.Invariant.Galois

/-!
# The Galois action on rings of integers

Fixed integral elements descend along an invariant field extension. The action of the Galois
group on the ring of integers is continuous for the discrete topology, since integral elements
have open stabilizers in the Krull topology.
-/

public section

open scoped NumberField

namespace TauCeti.NumberField.RingOfIntegers

/-- If every fixed field element comes from `M`, every fixed integral element comes from `𝓞 M`. -/
theorem isInvariant {M L G : Type*} [Field M] [Field L] [Algebra M L] [Group G]
    [MulSemiringAction G L] [Algebra.IsInvariant M L G] :
    Algebra.IsInvariant (𝓞 M) (𝓞 L) G where
  isInvariant x hx := by
    obtain ⟨y, hy⟩ := Algebra.IsInvariant.isInvariant (A := M) (G := G) (x : L) fun g ↦ by
      simpa only [_root_.NumberField.RingOfIntegers.coe_smul'] using
        congrArg (fun z : 𝓞 L ↦ (z : L)) (hx g)
    have hyint : IsIntegral ℤ y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ M L)
        (FaithfulSMul.algebraMap_injective M L)).mp (hy ▸ x.isIntegral_coe)
    exact ⟨⟨y, hyint⟩, _root_.NumberField.RingOfIntegers.ext hy⟩

/-- The Galois action on the ring of integers of a field extension is continuous for the
Krull topology on the Galois group and the discrete topology on the ring of integers. -/
theorem continuousSMul (K L : Type*) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace (𝓞 L)] [DiscreteTopology (𝓞 L)] :
    ContinuousSMul (L ≃ₐ[K] L) (𝓞 L) := by
  -- Register the given topology on the integral-closure type underlying the ring of integers.
  let _ : TopologicalSpace (integralClosure ℤ L) := ‹TopologicalSpace (𝓞 L)›
  have : DiscreteTopology (integralClosure ℤ L) := ‹DiscreteTopology (𝓞 L)›
  exact TauCeti.InfiniteGalois.continuousSMul_integralClosure ℤ K L

end TauCeti.NumberField.RingOfIntegers

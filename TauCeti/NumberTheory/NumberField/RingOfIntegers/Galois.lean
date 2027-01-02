/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.RingTheory.Invariant.Galois
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# The Galois action on rings of integers

Fixed integral elements descend along an invariant field extension. A Galois group of an algebraic
extension `L / K` is a Galois group of `𝓞 L` over every integrally closed domain `R` with fraction
field `K` that maps to `𝓞 L` (`TauCeti.NumberField.RingOfIntegers.isGaloisGroup`). The action of the
Galois group on the ring of integers is continuous for the discrete topology, since integral
elements have open stabilizers in the Krull topology.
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
    exact (_root_.NumberField.RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range
      (K := M) x).2 ⟨y, hy⟩

/-- **A Galois group of fields is a Galois group over the ring of integers.** Let `R` be an
integrally closed domain with fraction field `K`, for instance `ℤ` or `𝓞 K`, and let `L / K` be an
algebraic extension with a compatible map `R → 𝓞 L`. A Galois group of `L / K` is then a Galois
group of `𝓞 L` over `R`. Mathlib has the cases `R = ℤ` and `R = 𝓞 K`, for number fields. -/
theorem isGaloisGroup (G R K L : Type*) [Group G] [CommRing R] [IsIntegrallyClosed R] [Field K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Algebra R K] [IsFractionRing R K]
    [Algebra R L] [IsScalarTower R K L] [Algebra R (𝓞 L)] [IsScalarTower R (𝓞 L) L]
    [MulSemiringAction G L] [IsGaloisGroup G K L] : IsGaloisGroup G R (𝓞 L) :=
  have : FaithfulSMul R L := .trans R K L
  have : FaithfulSMul R (𝓞 L) := .tower_bot R (𝓞 L) L
  have : Algebra.IsIntegral ℤ R := .of_injective (algebraMap R (𝓞 L)).toIntAlgHom
    (FaithfulSMul.algebraMap_injective R (𝓞 L))
  have : IsIntegralClosure (𝓞 L) R L := .tower_top (R := ℤ)
  .of_isIntegralClosure G R (𝓞 L) K L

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

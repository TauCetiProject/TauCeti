/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.Group.Units.Basic

/-!
# Scalar finite adeles

For an extension of number fields `L/K`, the finite adeles of `K` form a closed subring
of the finite adeles of `L`, meeting the diagonal copy of `L` in precisely `K`. This lets
one impose a closed scalar determinant condition on adelic matrices and recover its
rational points.

Via `finiteAdeleBaseChangeEquiv`, any linear form on `L` taking `1` to `1` gives a continuous
retraction onto the scalar adeles which preserves diagonal elements.
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing TensorProduct FiniteAdeleExtension

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Scalar extension on finite adeles has a continuous linear retraction sending diagonal
elements to diagonal elements. -/
theorem exists_leftInverse_finiteAdeleExtension :
    ∃ p : 𝔸ᶠ[L] →L[𝔸ᶠ[K]] 𝔸ᶠ[K],
      Function.LeftInverse p (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) ∧
      ∀ x : L, p (algebraMap L 𝔸ᶠ[L] x) ∈ Set.range (algebraMap K 𝔸ᶠ[K]) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  let : TopologicalSpace (𝔸ᶠ[K] ⊗[K] L) := moduleTopology 𝔸ᶠ[K] _
  let : IsModuleTopology 𝔸ᶠ[K] (𝔸ᶠ[K] ⊗[K] L) := ⟨rfl⟩
  let q := ((Algebra.linearMap K 𝔸ᶠ[K]).comp f).liftBaseChange 𝔸ᶠ[K]
  let e := finiteAdeleBaseChangeEquiv K L
  let p : 𝔸ᶠ[L] →L[𝔸ᶠ[K]] 𝔸ᶠ[K] :=
    ⟨q.comp e.symm.toAlgEquiv.toLinearMap,
      (IsModuleTopology.continuous_of_linearMap q).comp e.symm.continuous⟩
  have hp (a : 𝔸ᶠ[K]) (x : L) : p (e (a ⊗ₜ[K] x)) = a * algebraMap K 𝔸ᶠ[K] (f x) := by
    exact (congrArg q (e.symm_apply_apply _)).trans (LinearMap.liftBaseChange_tmul ..)
  refine ⟨p, fun a ↦ ?_, fun x ↦ ⟨f x, ?_⟩⟩
  · simpa [e, hf] using hp a 1
  · simpa [e] using (hp 1 x).symm

/-- The inclusion of scalar finite adeles is a closed embedding. -/
theorem isClosedEmbedding_finiteAdeleExtension :
    Topology.IsClosedEmbedding (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) := by
  obtain ⟨p, hp, -⟩ := exists_leftInverse_finiteAdeleExtension K L
  exact hp.isClosedEmbedding p.continuous (continuous_finiteAdeleExtension ..)

/-- A diagonal element of `L` is a scalar finite adele exactly when it comes from `K`. -/
-- Simplify diagonal membership before the generic range rules introduce existential witnesses.
@[simp↓]
theorem algebraMap_mem_range_finiteAdeleExtension_iff (x : L) :
    algebraMap L 𝔸ᶠ[L] x ∈ Set.range (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) ↔
      x ∈ Set.range (algebraMap K L) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, hdiag⟩ := exists_leftInverse_finiteAdeleExtension K L
    obtain ⟨b, hb⟩ := hdiag x
    rw [← ha, hp a] at hb
    refine ⟨b, FiniteAdeleRing.algebraMap_injective L (RingOfIntegers.not_isField L) ?_⟩
    rw [← finiteAdeleExtension_algebraMap (𝓞 K), hb, ha]
  · rintro ⟨b, rfl⟩
    exact ⟨_, finiteAdeleExtension_algebraMap (𝓞 K) K (𝓞 L) L b⟩

/-- A principal finite idele of `L` extends a finite idele of `K` exactly when its generator
comes from `Kˣ`. -/
@[simp↓]
theorem units_map_algebraMap_mem_range_finiteAdeleExtension_iff (x : Lˣ) :
    Units.map (algebraMap L 𝔸ᶠ[L]) x ∈
        (Units.map (finiteAdeleExtension (𝓞 K) K (𝓞 L) L).toMonoidHom).range ↔
      x ∈ (Units.map (algebraMap K L).toMonoidHom).range := by
  constructor
  · rintro ⟨a, ha⟩
    exact (mem_range_iff_exists_units_map_eq (algebraMap K L) x).mp
      ((algebraMap_mem_range_finiteAdeleExtension_iff K L x).mp ⟨a.val, congrArg Units.val ha⟩)
  · rintro ⟨b, rfl⟩
    exact ⟨Units.map (algebraMap K 𝔸ᶠ[K]).toMonoidHom b,
      Units.ext (finiteAdeleExtension_algebraMap (𝓞 K) K (𝓞 L) L b)⟩

end TauCeti.GlobalNumberFields

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.CompactConvergence
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Topology
public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported

/-!
# The strict topology on the multiplier algebra of `C₀(X)`

Let `X` be a locally compact regular space. Through
`ZeroAtInftyContinuousMap.multiplierStarAlgEquiv X : 𝓜(ℂ, C₀(X, ℂ)) ≃⋆ₐ[ℂ] (X →ᵇ ℂ)`, every
multiplier `m` of `C₀(X, ℂ)` is a bounded continuous function on `X`. On norm-bounded sets the
strict topology of `𝓜ₛ(ℂ, C₀(X, ℂ))` is the topology of uniform convergence on compact sets:

* strict convergence implies uniform convergence of the functions on every compact set
  (`Filter.Tendsto.tendstoUniformlyOn_multiplierStarAlgEquiv`), in particular pointwise
  convergence (`Filter.Tendsto.tendsto_multiplierStarAlgEquiv_apply`);
* for an eventually norm-bounded net the converse holds
  (`ZeroAtInftyContinuousMap.tendsto_strict_iff_forall_isCompact_tendstoUniformlyOn`), so on
  such nets strict convergence is convergence of the functions in the compact-open topology of
  `C(X, ℂ)` (`ZeroAtInftyContinuousMap.tendsto_strict_iff_tendsto_toContinuousMap`).

## References

* R. Creighton Buck, *Bounded continuous functions on a locally compact space*, Michigan Math. J.
  5 (1958), 95–104.
* Bruce Blackadar, *Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras*,
  II.7.3.12.
-/

public section

open Filter Topology
open scoped BoundedContinuousFunction MultiplierAlgebra ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X] {ι : Type*}
  {l : Filter ι}
  {m : ι → 𝓜ₛ(ℂ, C₀(X, ℂ))} {m₀ : 𝓜ₛ(ℂ, C₀(X, ℂ))}

/-- **Strict convergence implies uniform convergence on compact sets.** If multipliers of
`C₀(X, ℂ)` converge strictly, their bounded continuous functions converge uniformly on every
compact set. -/
theorem _root_.Filter.Tendsto.tendstoUniformlyOn_multiplierStarAlgEquiv (h : Tendsto m l (𝓝 m₀))
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => ⇑(multiplierStarAlgEquiv X (m i).toDoubleCentralizer))
      (multiplierStarAlgEquiv X m₀.toDoubleCentralizer) l K := by
  obtain ⟨u, hu, -⟩ := hK.exists_zeroAtInfty_eqOn_one_norm_le_one (R := ℂ)
  have hu' {x : X} (hx : x ∈ K) : u x = 1 := hu hx
  refine ((tendsto_iff_tendstoUniformly.1
    ((TauCeti.DoubleCentralizerStrict.tendsto_iff_forall_tendsto.1 h).1 u)).tendstoUniformlyOn.congr
      (Eventually.of_forall fun i x hx => ?_)).congr_right fun x hx => ?_
  · exact (DoubleCentralizer.multiplierStarAlgEquiv_apply_eq_fst_apply _ (hu' hx)).symm
  · exact (DoubleCentralizer.multiplierStarAlgEquiv_apply_eq_fst_apply _ (hu' hx)).symm

/-- **Strict convergence implies pointwise convergence.** If multipliers of `C₀(X, ℂ)` converge
strictly, their bounded continuous functions converge at every point. -/
theorem _root_.Filter.Tendsto.tendsto_multiplierStarAlgEquiv_apply (h : Tendsto m l (𝓝 m₀))
    (x : X) :
    Tendsto (fun i => multiplierStarAlgEquiv X (m i).toDoubleCentralizer x) l
      (𝓝 (multiplierStarAlgEquiv X m₀.toDoubleCentralizer x)) :=
  (h.tendstoUniformlyOn_multiplierStarAlgEquiv isCompact_singleton).tendsto_at
    (Set.mem_singleton x)

/-- **The strict topology on bounded sets of `C_b(X)`.** An eventually norm-bounded net of
multipliers of `C₀(X, ℂ)` converges strictly exactly when its bounded continuous functions
converge uniformly on every compact set. -/
theorem tendsto_strict_iff_forall_isCompact_tendstoUniformlyOn
    (hb : ∃ C, ∀ᶠ i in l, ‖(m i).toDoubleCentralizer‖ ≤ C) :
    Tendsto m l (𝓝 m₀) ↔ ∀ K, IsCompact K →
      TendstoUniformlyOn (fun i => ⇑(multiplierStarAlgEquiv X (m i).toDoubleCentralizer))
        (multiplierStarAlgEquiv X m₀.toDoubleCentralizer) l K := by
  refine ⟨fun h K hK => h.tendstoUniformlyOn_multiplierStarAlgEquiv hK, fun h => ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hC' : ∀ᶠ i in l, ‖multiplierStarAlgEquiv X (m i).toDoubleCentralizer‖ ≤ C :=
    hC.mono fun i hi => (StarAlgEquiv.norm_map _ _).trans_le hi
  have hfst (n : 𝓜ₛ(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) : ⇑(n.toDoubleCentralizer.fst f) =
      fun x => multiplierStarAlgEquiv X n.toDoubleCentralizer x * f x :=
    funext fun x => (DoubleCentralizer.multiplierStarAlgEquiv_apply_mul_apply _ f x).symm
  have hsnd (n : 𝓜ₛ(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) : ⇑(n.toDoubleCentralizer.snd f) =
      fun x => multiplierStarAlgEquiv X n.toDoubleCentralizer x * f x :=
    funext fun x => by rw [← DoubleCentralizer.mul_multiplierStarAlgEquiv_apply, mul_comm]
  refine TauCeti.DoubleCentralizerStrict.tendsto_iff_forall_tendsto.2 ⟨fun f => ?_, fun f => ?_⟩
  · rw [tendsto_iff_tendstoUniformly]
    simp only [hfst]
    exact f.tendstoUniformly_mul_of_forall_isCompact hC' h
  · rw [tendsto_iff_tendstoUniformly]
    simp only [hsnd]
    exact f.tendstoUniformly_mul_of_forall_isCompact hC' h

/-- **The strict topology on bounded sets is the compact-open topology.** An eventually
norm-bounded net of multipliers of `C₀(X, ℂ)` converges strictly exactly when its bounded
continuous functions converge in the compact-open topology of `C(X, ℂ)`. -/
theorem tendsto_strict_iff_tendsto_toContinuousMap
    (hb : ∃ C, ∀ᶠ i in l, ‖(m i).toDoubleCentralizer‖ ≤ C) :
    Tendsto m l (𝓝 m₀) ↔
      Tendsto (fun i => (multiplierStarAlgEquiv X (m i).toDoubleCentralizer).toContinuousMap) l
        (𝓝 (multiplierStarAlgEquiv X m₀.toDoubleCentralizer).toContinuousMap) := by
  rw [tendsto_strict_iff_forall_isCompact_tendstoUniformlyOn hb,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  simp only [BoundedContinuousFunction.coe_toContinuousMap]

end ZeroAtInftyContinuousMap

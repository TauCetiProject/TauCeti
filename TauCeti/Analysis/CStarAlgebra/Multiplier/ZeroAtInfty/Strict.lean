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
  (`ZeroAtInftyContinuousMap.tendstoUniformlyOn_multiplierStarAlgEquiv_of_tendsto`), in
  particular pointwise convergence
  (`ZeroAtInftyContinuousMap.tendsto_multiplierStarAlgEquiv_apply_of_tendsto`);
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

variable {X : Type*} [TopologicalSpace X]

/-- An eventually norm-bounded net of bounded functions that converges uniformly on compact sets
converges uniformly on `X` after multiplication by a function vanishing at infinity. -/
private theorem tendstoUniformly_mul_of_forall_isCompact {ι : Type*} {l : Filter ι}
    {g : ι → X →ᵇ ℂ} {g₀ : X →ᵇ ℂ} {C : ℝ} (hC : ∀ᶠ i in l, ‖g i‖ ≤ C)
    (h : ∀ K, IsCompact K → TendstoUniformlyOn (fun i => ⇑(g i)) g₀ l K) (f : C₀(X, ℂ)) :
    TendstoUniformly (fun i x => g i x * f x) (fun x => g₀ x * f x) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hD : 0 < |C| + ‖g₀‖ + 1 := by positivity
  obtain ⟨K, hK, hKf⟩ := mem_cocompact.1 <|
    f.zero_at_infty'.eventually (Metric.ball_mem_nhds 0 (div_pos hε hD))
  filter_upwards [hC, Metric.tendstoUniformlyOn_iff.1 (h K hK) (ε / (‖f‖ + 1)) (by positivity)]
    with i hi hiK x
  rw [dist_eq_norm, ← sub_mul, norm_mul]
  by_cases hx : x ∈ K
  · have h₁ : ‖g₀ x - g i x‖ < ε / (‖f‖ + 1) := by simpa [dist_eq_norm] using hiK x hx
    calc ‖g₀ x - g i x‖ * ‖f x‖ ≤ ε / (‖f‖ + 1) * ‖f‖ :=
          mul_le_mul h₁.le (norm_coe_le_norm f x) (norm_nonneg _) (by positivity)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg f]
  · have h₁ : ‖f x‖ < ε / (|C| + ‖g₀‖ + 1) := by simpa using hKf hx
    have h₂ : ‖g₀ x - g i x‖ ≤ |C| + ‖g₀‖ + 1 := (norm_sub_le _ _).trans <| by
      linarith [g₀.norm_coe_le_norm x, (g i).norm_coe_le_norm x, le_abs_self C]
    calc ‖g₀ x - g i x‖ * ‖f x‖ ≤ (|C| + ‖g₀‖ + 1) * ‖f x‖ :=
          mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
      _ < (|C| + ‖g₀‖ + 1) * (ε / (|C| + ‖g₀‖ + 1)) := mul_lt_mul_of_pos_left h₁ hD
      _ = ε := mul_div_cancel₀ ε hD.ne'

variable [LocallyCompactSpace X] [RegularSpace X] {ι : Type*} {l : Filter ι}
  {m : ι → 𝓜ₛ(ℂ, C₀(X, ℂ))} {m₀ : 𝓜ₛ(ℂ, C₀(X, ℂ))}

/-- **Strict convergence implies uniform convergence on compact sets.** If multipliers of
`C₀(X, ℂ)` converge strictly, their bounded continuous functions converge uniformly on every
compact set. -/
theorem tendstoUniformlyOn_multiplierStarAlgEquiv_of_tendsto (h : Tendsto m l (𝓝 m₀)) {K : Set X}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => ⇑(multiplierStarAlgEquiv X (m i).toDoubleCentralizer))
      (multiplierStarAlgEquiv X m₀.toDoubleCentralizer) l K := by
  obtain ⟨u, hu, -⟩ := exists_eqOn_one_norm_le_one (R := ℂ) hK
  have hu' {x : X} (hx : x ∈ K) : u x = 1 := hu hx
  refine ((tendsto_iff_tendstoUniformly.1
    ((TauCeti.DoubleCentralizerStrict.tendsto_iff_forall_tendsto.1 h).1 u)).tendstoUniformlyOn.congr
      (Eventually.of_forall fun i x hx => ?_)).congr_right fun x hx => ?_
  · exact (multiplierStarAlgEquiv_apply_eq_fst_apply _ (hu' hx)).symm
  · exact (multiplierStarAlgEquiv_apply_eq_fst_apply _ (hu' hx)).symm

/-- **Strict convergence implies pointwise convergence.** If multipliers of `C₀(X, ℂ)` converge
strictly, their bounded continuous functions converge at every point. -/
theorem tendsto_multiplierStarAlgEquiv_apply_of_tendsto (h : Tendsto m l (𝓝 m₀)) (x : X) :
    Tendsto (fun i => multiplierStarAlgEquiv X (m i).toDoubleCentralizer x) l
      (𝓝 (multiplierStarAlgEquiv X m₀.toDoubleCentralizer x)) :=
  (tendstoUniformlyOn_multiplierStarAlgEquiv_of_tendsto h isCompact_singleton).tendsto_at
    (Set.mem_singleton x)

/-- **The strict topology on bounded sets of `C_b(X)`.** An eventually norm-bounded net of
multipliers of `C₀(X, ℂ)` converges strictly exactly when its bounded continuous functions
converge uniformly on every compact set. -/
theorem tendsto_strict_iff_forall_isCompact_tendstoUniformlyOn
    (hb : ∃ C, ∀ᶠ i in l, ‖(m i).toDoubleCentralizer‖ ≤ C) :
    Tendsto m l (𝓝 m₀) ↔ ∀ K, IsCompact K →
      TendstoUniformlyOn (fun i => ⇑(multiplierStarAlgEquiv X (m i).toDoubleCentralizer))
        (multiplierStarAlgEquiv X m₀.toDoubleCentralizer) l K := by
  refine ⟨fun h K hK => tendstoUniformlyOn_multiplierStarAlgEquiv_of_tendsto h hK, fun h => ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hC' : ∀ᶠ i in l, ‖multiplierStarAlgEquiv X (m i).toDoubleCentralizer‖ ≤ C :=
    hC.mono fun i hi => (StarAlgEquiv.norm_map _ _).trans_le hi
  have hfst (n : 𝓜ₛ(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) : ⇑(n.toDoubleCentralizer.fst f) =
      fun x => multiplierStarAlgEquiv X n.toDoubleCentralizer x * f x :=
    funext fun x => (multiplierStarAlgEquiv_apply_mul_apply _ f x).symm
  have hsnd (n : 𝓜ₛ(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) : ⇑(n.toDoubleCentralizer.snd f) =
      fun x => multiplierStarAlgEquiv X n.toDoubleCentralizer x * f x :=
    funext fun x => by rw [← mul_multiplierStarAlgEquiv_apply, mul_comm]
  refine TauCeti.DoubleCentralizerStrict.tendsto_iff_forall_tendsto.2 ⟨fun f => ?_, fun f => ?_⟩
  · rw [tendsto_iff_tendstoUniformly]
    simp only [hfst]
    exact tendstoUniformly_mul_of_forall_isCompact hC' h f
  · rw [tendsto_iff_tendstoUniformly]
    simp only [hsnd]
    exact tendstoUniformly_mul_of_forall_isCompact hC' h f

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

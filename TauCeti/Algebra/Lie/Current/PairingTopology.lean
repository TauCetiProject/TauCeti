/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.Algebra.Lie.Current.Topology
-- Non-public: used only inside proofs.
import TauCeti.RingTheory.LaurentSeries.CoefficientDuality
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Continuity of the residue pairings of formal currents

Let `V` be a module over a commutative ring `R` with a bilinear form `Φ`. For the order topology on
the formal currents `R⸨X⸩ ⊗[R] V`, the residue pairings of
`TauCeti.Algebra.Lie.Current.ResidueCocycle` are continuous for every topology on `R`, because they
vanish on currents of high order. No Lie bracket is involved.

## Main results

* `TauCeti.CurrentAlgebra.isLocallyConstant_relativeResidueProductPairing`: the residue product
  pairing with a fixed current over an extension of the coefficient ring is locally constant.
* `TauCeti.CurrentAlgebra.isLocallyConstant_residueProductPairing`,
  `TauCeti.CurrentAlgebra.isLocallyConstant_residueProductPairing_left`: the residue product pairing
  is locally constant in each variable.
* `TauCeti.CurrentAlgebra.continuous_residuePairing`: the residue pairing is jointly continuous.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3, for the topology of the formal loop
  algebra and the continuity of its residue cocycle.
-/

public section

noncomputable section

open Filter Topology
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The relative residue product pairing `Res Φ(A, u) dt` with a fixed current `A` over a
commutative `R`-algebra `S` is a locally constant function of the current `u` over `R`. -/
theorem isLocallyConstant_relativeResidueProductPairing {R S V : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup V] [Module R V] (Φ : LinearMap.BilinForm R V) (A : S⸨X⸩ ⊗[R] V) :
    IsLocallyConstant (relativeResidueProductPairing Φ S A) := by
  induction A using TensorProduct.inductionOn with
  | add A B hA hB => simpa [Pi.add_def] using hA.add hB
  | tmul f x =>
    let F := relativeResidueProductPairing Φ S (f ⊗ₜ x)
    refine F.toAddMonoidHom.isLocallyConstant_of_isOpen_ker <|
      (AddMonoidHom.isOpen_ker_iff_eventually_eq_zero _).2 ?_
    filter_upwards [orderSubmodule_mem_nhds_zero R V (-f.order)] with u hu
    rw [SetLike.mem_coe, orderSubmodule_def] at hu
    refine LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hu : u ∈ LinearMap.ker F)
    rintro _ ⟨g, y, hg, rfl⟩
    have h := TauCeti.LaurentSeries.residueForm_eq_zero_of_mem_lattice
      (TauCeti.LaurentSeries.mem_lattice_iff.2 fun _ ↦ HahnSeries.coeff_eq_zero_of_lt_order)
      (TauCeti.LaurentSeries.mapRingHom_mem_lattice (algebraMap R S)
        (TauCeti.LaurentSeries.mem_lattice_iff_le_orderTop.2 hg))
      (add_neg_cancel f.order).ge
    rw [TauCeti.LaurentSeries.residueForm_apply] at h
    simp [F, LaurentSeries.residueProductPairing_apply, h]

/-- The residue product pairing `Res(f g dt) Φ(x, y)` with a fixed current is locally constant: it
vanishes on the currents of high order. -/
theorem isLocallyConstant_residueProductPairing (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] (Φ : LinearMap.BilinForm R V) (u : currentAlgebra R V) :
    IsLocallyConstant (residueProductPairing R V Φ u) := by
  simpa [funext (relativeResidueProductPairing_self Φ u)] using
    isLocallyConstant_relativeResidueProductPairing Φ u

/-- The residue product pairing `Res(f g dt) Φ(x, y)` is locally constant in its first variable: it
vanishes on the currents of high order. -/
theorem isLocallyConstant_residueProductPairing_left (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] (Φ : LinearMap.BilinForm R V) (v : currentAlgebra R V) :
    IsLocallyConstant fun u ↦ residueProductPairing R V Φ u v := by
  obtain ⟨M, hM⟩ := exists_mem_orderSubmodule R V v
  refine ((residueProductPairing R V Φ).flip v).toAddMonoidHom.isLocallyConstant_of_isOpen_ker <|
    (AddMonoidHom.isOpen_ker_iff_eventually_eq_zero _).2 ?_
  filter_upwards [orderSubmodule_mem_nhds_zero R V (-M)] with u hu
  exact residueProductPairing_eq_zero_of_mem_orderSubmodule R V Φ hu hM (by omega)

/-- The residue pairing of formal currents is jointly continuous, for any topology on the
coefficient ring. -/
theorem continuous_residuePairing (R V : Type*) [CommRing R] [tR : TopologicalSpace R]
    [AddCommGroup V] [Module R V] (Φ : LinearMap.BilinForm R V) :
    Continuous fun p : currentAlgebra R V × currentAlgebra R V ↦ residuePairing R V Φ p.1 p.2 := by
  -- The pairing is continuous into the discrete topology, hence into any topology.
  refine continuous_le_rng (bot_le : ⊥ ≤ tR) ?_
  clear tR
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : ContinuousAdd R := ⟨continuous_of_discreteTopology⟩
  have h0 := hasBasis_nhds_zero R V
  let B : currentAlgebra R V →+ currentAlgebra R V →+ R :=
    AddMonoidHom.mk' (fun u ↦ (residuePairing R V Φ u).toAddMonoidHom) fun _ _ ↦ by ext; simp
  refine continuous_of_continuousAt_zero₂ B ?_ (fun u ↦ ?_) (fun v ↦ ?_)
  · rw [ContinuousAt, nhds_prod_eq, map_zero, nhds_discrete R, tendsto_pure,
      h0.prod_self.eventually_iff]
    exact ⟨0, trivial, fun p hp ↦
      residuePairing_eq_zero_of_mem_orderSubmodule_zero R V Φ hp.1 hp.2⟩
  · obtain ⟨N, hN⟩ := exists_orderSubmodule_le_ker_residuePairing R V Φ u
    rw [ContinuousAt, map_zero, nhds_discrete R, tendsto_pure, h0.eventually_iff]
    exact ⟨N, trivial, fun v hv ↦ LinearMap.mem_ker.1 (hN hv)⟩
  · obtain ⟨M, hM⟩ := exists_mem_orderSubmodule R V v
    rw [ContinuousAt, map_zero, zero_apply, nhds_discrete R, tendsto_pure, h0.eventually_iff]
    exact ⟨1 - M, trivial, fun u hu ↦
      residuePairing_eq_zero_of_mem_orderSubmodule R V Φ hu hM (by omega)⟩

end TauCeti.CurrentAlgebra

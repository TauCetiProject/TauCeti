/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# Weak approximation with a ray congruence

In a number field the generators congruent to one modulo a purely finite modulus
are dense in the product of the archimedean multiplicative groups. Thus the values on
ray-principal ideals determine a Hecke character's archimedean components. We use
Artin–Whaples weak approximation with open local unit groups at the finite places.
-/

open NumberField
open IsDedekindDomain HeightOneSpectrum Set

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The diagonal map on elements congruent to one has dense image in the product of
the archimedean unit groups when the modulus imposes no sign conditions. -/
public theorem Modulus.denseRange_embedding_isCongrOne (𝔪 : Modulus K)
    (h𝔪 : 𝔪.infinitePart = ∅) :
    DenseRange fun x : congruenceSubgroup 𝔪 ↦
      fun w : InfinitePlace K ↦ Units.map (algebraMap K w.Completion).toMonoidHom x.val := by
  classical
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  let T : Finset (InfinitePlace K) := Finset.univ
  let F (v : 𝔪.support) := v.val.adicCompletion K
  let I (w : T) := w.val.Completion
  have hd := DenseRange.units_map
    (f := (algebraMap K ((∀ v, F v) × (∀ w, I w))).toMonoidWithZeroHom)
    (weakApproximation_denseRange 𝔪.support T)
  let e := (ContinuousMulEquiv.prodUnits (∀ v, F v) (∀ w, I w)).toHomeomorph.trans
    (ContinuousMulEquiv.piUnits.toHomeomorph.prodCongr ContinuousMulEquiv.piUnits.toHomeomorph)
  -- The product algebra map and both unit equivalences act coordinatewise by definition.
  have hd' : DenseRange (fun x : Kˣ ↦
      (fun v : 𝔪.support ↦ Units.map (algebraMap K (F v)).toMonoidHom x,
       fun w : T ↦ Units.map (algebraMap K (I w)).toMonoidHom x)) :=
    e.surjective.denseRange.comp hd e.continuous
  let A (v : 𝔪.support) := (unitFiltration (F v) (𝔪.exponent v.val) : Set (F v)ˣ)
  have hA : IsOpen (univ.pi A) := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_unitFiltration _
  let r (y : ∀ w : T, (I w)ˣ) (w : InfinitePlace K) := y ⟨w, Finset.mem_univ _⟩
  have hr : Continuous r := continuous_pi fun _ ↦ continuous_apply _
  obtain ⟨x, hx, hx'⟩ := hd'.exists_mem_open (hA.prod (hU.preimage hr))
    ⟨(1, fun w ↦ z w.val), fun _ _ ↦ Subgroup.one_mem _, hz⟩
  refine ⟨_, hx', ⟨⟨x, mem_congruenceSubgroup.mpr ?_⟩, rfl⟩⟩
  refine isCongrOne_iff.mpr ⟨fun v hdv ↦ ?_, by simp [h𝔪]⟩
  have hu := hx ⟨v, (𝔪.mem_support_iff v).mpr hdv⟩ (mem_univ _)
  have h := ((mem_unitFiltration_adicCompletion_iff v).mp hu).2
  rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
    v.valuedAdicCompletion_algebraMap] at h
  exact h

end TauCeti.GlobalNumberFields

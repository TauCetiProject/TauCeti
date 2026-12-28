/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Weak approximation with a finite ray condition

The elements congruent to one modulo a purely finite modulus are dense in the product
of the archimedean multiplicative groups. In particular, the values on these elements
determine a continuous archimedean character, even though the congruence subgroup can
have infinite index in the multiplicative group of the field.

We use mixed weak approximation (`weakApproximation_denseRange`) with the open valuation
balls at the finite divisors as in `exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup`.
-/

public section

open IsDedekindDomain HeightOneSpectrum NumberField Topology

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The diagonal image at infinity of the elements of `Kˣ` congruent to one modulo a
purely finite modulus is dense. -/
theorem denseRange_congruenceSubgroup {𝔪 : Modulus K} (h𝔪 : 𝔪.infinitePart = ∅) :
    DenseRange fun (x : congruenceSubgroup 𝔪) (w : InfinitePlace K) ↦
      Units.map (algebraMap K w.Completion).toMonoidHom (x : Kˣ) := by
  classical
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hne
  let V : Set (∀ v : 𝔪.support, v.val.adicCompletion K) :=
    {a | ∀ v, Valued.v (a v - 1) ≤ WithZero.exp (-(𝔪.exponent v.val : ℤ))}
  have hV : IsOpen V := by
    simp only [V, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun v ↦ ?_
    exact (v.val.isOpen_setOf_valued_le (K := K) WithZero.exp_ne_zero).preimage
      (f := fun a : ∀ u : 𝔪.support, u.val.adicCompletion K ↦ a v - 1) (by fun_prop)
  let f := Pi.map (fun w : InfinitePlace K ↦ (Units.val : w.Completionˣ → w.Completion))
  have hf : IsOpenEmbedding f := .piMap fun _ ↦ IsOpenUnits.isOpenEmbedding_unitsVal
  let r (a : ∀ w : (Finset.univ : Finset (InfinitePlace K)), w.val.Completion)
      (w : InfinitePlace K) := a ⟨w, Finset.mem_univ w⟩
  have hr : Continuous r := continuous_pi fun _ ↦ continuous_apply _
  have hrs : Function.Surjective r := fun b ↦ ⟨fun w ↦ b w.val, rfl⟩
  obtain ⟨x, hx, u, hu, he⟩ := (weakApproximation_denseRange 𝔪.support Finset.univ).exists_mem_open
    (hV.prod ((hf.isOpenMap U hU).preimage hr))
    (Set.Nonempty.prod ⟨1, fun v ↦ by simp⟩ ((hne.image f).preimage hrs))
  have he' (w : InfinitePlace K) : (u w : w.Completion) = algebraMap K w.Completion x :=
    congrFun he w
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact fun h ↦ (u w).ne_zero ((he' w).trans (h ▸ map_zero _))
  have hc : IsCongrOne 𝔪 (Units.mk0 x hx0) := by
    refine isCongrOne_iff.mpr ⟨fun v hv ↦ ?_, by simp [h𝔪]⟩
    have hv' := hx ⟨v, (𝔪.mem_support_iff v).mpr hv⟩
    rw [← map_one (algebraMap K (v.adicCompletion K)), ← map_sub] at hv'
    simpa only [Units.val_mk0, Function.comp_apply, Algebra.algebraMap_self_apply,
      HeightOneSpectrum.algebraMap_adicCompletion, valuedAdicCompletion_eq_valuation'] using hv'
  exact ⟨u, hu, ⟨Units.mk0 x hx0, mem_congruenceSubgroup.mpr hc⟩,
    funext fun w ↦ Units.ext (he' w).symm⟩

end TauCeti.GlobalNumberFields

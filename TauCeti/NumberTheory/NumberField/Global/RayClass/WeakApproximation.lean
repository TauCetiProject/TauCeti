/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Weak approximation with a ray congruence

In a totally complex number field the generators congruent to one modulo a modulus
are dense in the product of the archimedean multiplicative groups. Thus the values on
ray-principal ideals determine a Hecke character's archimedean components. We use
Artin–Whaples weak approximation with open local unit groups at the finite places.
-/

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open IsDedekindDomain HeightOneSpectrum Set

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-- The diagonal map on elements congruent to one has dense image in the product of
copies of `ℂˣ` indexed by the infinite places, using the chosen embedding at each place. -/
public theorem Modulus.denseRange_embedding_isCongrOne (𝔪 : Modulus K) :
    DenseRange fun x : congruenceSubgroup 𝔪 ↦
      fun w : InfinitePlace K ↦ Units.map w.embedding.toMonoidHom x.val := by
  classical
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  obtain ⟨V, hV, hVU⟩ := isOpen_pi_iff'.mp hU z hz
  let T : Finset (InfinitePlace K) := Finset.univ
  let A (v : 𝔪.support) := Units.val ''
    (unitFiltration (v.val.adicCompletion K) (𝔪.exponent v.val) : Set (v.val.adicCompletion K)ˣ)
  let B (w : T) := extensionEmbedding w.val ⁻¹' (Units.val '' V w.val)
  have hA : IsOpen (univ.pi A) := isOpen_set_pi finite_univ fun v _ ↦
    (isClopen_image_val_unitFiltration _).isOpen
  have hB : IsOpen (univ.pi B) := isOpen_set_pi finite_univ fun w _ ↦
    (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (hV w.val).1).preimage
      (isometry_extensionEmbedding w.val).continuous
  choose y hy using fun w : InfinitePlace K ↦
    surjective_extensionEmbedding_of_isComplex (IsTotallyComplex.isComplex w) (z w)
  obtain ⟨x, hx, hx'⟩ := (weakApproximation_denseRange 𝔪.support T).exists_mem_open
    (hA.prod hB) ⟨(1, fun w ↦ y w.val), fun v _ ↦ ⟨1, Subgroup.one_mem _, Units.val_one⟩,
      fun w _ ↦ ⟨z w.val, (hV w.val).2, (hy w.val).symm⟩⟩
  have hv (w : InfinitePlace K) : w.embedding x ∈ Units.val '' V w := by
    simpa [B, algebraMap_apply_eq_coe] using
      hx' ⟨w, Finset.mem_univ _⟩ (mem_univ _)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    obtain ⟨u, -, hu⟩ := hv w
    exact fun he ↦ u.ne_zero (hu.trans (by rw [he, map_zero]))
  have hc : IsCongrOne 𝔪 (Units.mk0 x hx0) := by
    refine isCongrOne_iff.mpr ⟨fun v hd ↦ ?_, fun w _ ↦
      (not_isReal_of_isTotallyComplex w.val w.property).elim⟩
    obtain ⟨u, hu, he⟩ := hx ⟨v, (𝔪.mem_support_iff v).mpr hd⟩ (mem_univ _)
    have h := ((mem_unitFiltration_adicCompletion_iff v).mp hu).2
    rw [he, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub,
      HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation'] at h
    exact h
  refine ⟨_, hVU ?_, ⟨⟨Units.mk0 x hx0, mem_congruenceSubgroup.mpr hc⟩, rfl⟩⟩
  intro w _
  obtain ⟨u, hu, he⟩ := hv w
  have heq : u = Units.map w.embedding.toMonoidHom (Units.mk0 x hx0) := Units.ext he
  rwa [heq] at hu

end TauCeti.GlobalNumberFields

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Label.Orbit
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Certifying a sorted enumeration of newform orbits

For a fixed character orbit, the dimension and a list of representatives in strictly
increasing trace-vector order suffice to verify the orbit part of each label. The input
length need not be known to equal the orbit count.
-/

public section

namespace TauCeti.NewformLabelPrefix

open HeckeRing.GL2 Module

variable {N : ℕ} [NeZero N] {k : ℤ} {p : NewformLabelPrefix}

/-- Representatives of distinct orbits exhaust the newspace precisely when their
coefficient-field degrees add up to its dimension. -/
theorem bijective_mk_iff_sum_finrank_eq {ι : Type*} [Fintype ι] (f : ι → p.newforms N k)
    (hf : Function.Injective (fun i ↦ (⟦f i⟧ :
      MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k)))) :
    Function.Bijective (fun i ↦ (⟦f i⟧ :
      MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k))) ↔
      ∑ i, finrank ℚ (CoefficientField (f i : Newform N k)) = finrank ℂ (p.newspace N k) := by
  classical
  let : Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k)) :=
    Fintype.ofFinite _
  let q : ι → MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k) :=
    fun i ↦ ⟦f i⟧
  have hsum : ∑ ω ∈ Finset.univ.image q, Nat.card ω.orbit =
      ∑ i, finrank ℚ (CoefficientField (f i : Newform N k)) := by
    rw [Finset.sum_image hf.injOn]
    exact Finset.sum_congr rfl fun i _ ↦ natCard_orbit_newforms (f i)
  rw [← hsum]
  constructor
  · intro h
    rw [Finset.image_univ_of_surjective (show Function.Surjective q from h.2)]
    exact p.sum_natCard_orbit_eq_finrank_newspace
  · intro h
    refine ⟨hf, fun ω ↦ ?_⟩
    have hω : ω ∈ Finset.univ.image q := by
      rw [eq_univ_of_sum_natCard_orbit_eq_finrank_newspace h]
      exact Finset.mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hω
    exact ⟨i, hi⟩

/-- If trace vectors increase strictly and the degrees sum to the dimension, the list
has exactly one entry per orbit and its zero-based positions are the orbit indices. -/
theorem orbitIndex_eq_of_strictMono_traceVector {m : ℕ} (f : Fin m → p.newforms N k)
    (hs : StrictMono fun i ↦ (f i : Newform N k).traceVector)
    (hd : ∑ i, finrank ℚ (CoefficientField (f i : Newform N k)) = finrank ℂ (p.newspace N k)) :
    m = (p.traceVectors N k).card ∧ ∀ i, (f i : Newform N k).orbitIndex = i.val := by
  let q : Fin m → MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (p.newforms N k) :=
    fun i ↦ ⟦f i⟧
  let v := p.orbitIndexEquiv N k ∘ q
  have hv (i) : (v i).val = (f i : Newform N k).orbitIndex := orbitIndexEquiv_mk (f i)
  have hmono : StrictMono v := by
    intro i j hij
    change (v i).val < (v j).val
    rw [hv, hv]
    exact (Newform.orbitIndex_lt_orbitIndex_iff
      ((mem_newforms.mp (f i).property).trans (mem_newforms.mp (f j).property).symm)).mpr (hs hij)
  have hq : Function.Injective q := fun _ _ h ↦
    hmono.injective (congrArg (p.orbitIndexEquiv N k) h)
  have hb : Function.Bijective v :=
    (p.orbitIndexEquiv N k).bijective.comp ((bijective_mk_iff_sum_finrank_eq f hq).mpr hd)
  have hm : m = (p.traceVectors N k).card := by
    simpa using Fintype.card_congr (Equiv.ofBijective v hb)
  refine ⟨hm, fun i ↦ ?_⟩
  rw [← hv]
  have hfix : Fin.cast hm.symm (v i) = i := ((Fin.cast_strictMono hm.symm).comp hmono).apply_eq
  exact congrArg Fin.val hfix

end TauCeti.NewformLabelPrefix

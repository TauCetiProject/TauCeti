/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Purity
public import Mathlib.RepresentationTheory.Character
import TauCeti.NumberTheory.MahlerMeasure
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Finiteness of pure integral Frobenius polynomials

At finitely many places, bounded dimension and integrality together with purity for
one complex embedding leave finitely many tuples of characteristic polynomials.
The bound comes from `Polynomial.finite_monic_norm_aroots_le`.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §2.3, Lemma 2.3.
-/

public section

open Polynomial Module

namespace Representation

section

variable {E G V κ : Type*} [Field E] [Group G]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {I : κ → Subgroup G} {F : κ → G} {T : Set κ} {q : κ → ℕ}
    {ρ : Representation E G V} {ι : E →+* ℂ} {r : ℝ}

/-- The characteristic polynomial lifts to a monic integer polynomial whose complex
roots have norms bounded by the purity weight at the given place. -/
theorem IsIotaPureOutside.charpoly_mem_image
    (hp : ρ.IsIotaPureOutside ι I F q T r)
    (hi : ρ.HasIntegralCharpolyOutside I F T) {v : κ} (hv : v ∉ T) :
    (ρ (F v)).charpoly ∈ Polynomial.map (algebraMap ℤ E) ''
      {P : ℤ[X] | P.Monic ∧ P.natDegree ≤ finrank E V ∧
        ∀ z ∈ P.aroots ℂ, ‖z‖ ≤ (q v : ℝ) ^ (r / 2)} := by
  obtain ⟨p, he⟩ := (mem_lifts _).mp (hi.charpoly_mem_lifts v hv)
  have hinj : Function.Injective (algebraMap ℤ E) := fun _ _ h ↦ by
    simpa using congrArg ι h
  refine ⟨p, ⟨?_, ?_, ?_⟩, he⟩
  · rw [hinj.monic_map_iff, he]
    exact LinearMap.charpoly_monic _
  · rw [← natDegree_map_eq_of_injective hinj, he, LinearMap.charpoly_natDegree]
  · intro z hz
    refine ((isIotaPureOutside_iff.mp hp).2 v hv z ?_).le
    rw [← he, Polynomial.map_map, Subsingleton.elim (ι.comp (algebraMap ℤ E)) (algebraMap ℤ ℂ)]
    exact hz

end

variable {E G U κ : Type*} [Field E] [Group G]
    {V : U → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module E (V t)]
    [∀ t, FiniteDimensional E (V t)]
    {I : κ → Subgroup G} {F : κ → G} {T : Set κ} {q : κ → ℕ}
    (ρ : ∀ t, Representation E G (V t)) {ι : E →+* ℂ} {r : ℝ}
    {S : Set U} (test : Finset κ)

/-- A family of bounded dimension with integral characteristic polynomials that is
pure of fixed weight for a single embedding has only finitely many tuples of
characteristic polynomials at any fixed finite set of good places. -/
theorem finite_image_charpoly_of_isIotaPureOutside (ht : ∀ v ∈ test, v ∉ T) (d : ℕ)
    (hd : ∀ t ∈ S, finrank E (V t) ≤ d)
    (hp : ∀ t ∈ S, (ρ t).IsIotaPureOutside ι I F q T r)
    (hi : ∀ t ∈ S, (ρ t).HasIntegralCharpolyOutside I F T) :
    ((fun t (v : test) ↦ (ρ t (F v)).charpoly) '' S).Finite := by
  refine (Set.Finite.pi' (fun v : test ↦
    (finite_monic_norm_aroots_le d ((q v : ℝ) ^ (r / 2))).image
      (Polynomial.map (algebraMap ℤ E)))).subset ?_
  rintro _ ⟨t, h, rfl⟩ v
  obtain ⟨p, ⟨hm, hn, hb⟩, he⟩ :=
    (hp t h).charpoly_mem_image (hi t h) (ht v v.property)
  exact ⟨p, ⟨hm, hn.trans (hd t h), hb⟩, he⟩

/-- For a fixed finite set of good places there is a finite subfamily realizing all
tuples of traces at the inverses of the chosen Frobenius elements. -/
theorem exists_finite_character_inv_eq_of_isIotaPureOutside (ht : ∀ v ∈ test, v ∉ T) (d : ℕ)
    (hd : ∀ t ∈ S, finrank E (V t) ≤ d)
    (hp : ∀ t ∈ S, (ρ t).IsIotaPureOutside ι I F q T r)
    (hi : ∀ t ∈ S, (ρ t).HasIntegralCharpolyOutside I F T) :
    ∃ B ⊆ S, B.Finite ∧ ∀ t ∈ S, ∃ a ∈ B, ∀ v ∈ test,
      (ρ a).character (F v)⁻¹ = (ρ t).character (F v)⁻¹ := by
  let label := fun t (v : test) ↦ (ρ t (F v)).charpoly
  have hfin : (label '' S).Finite :=
    finite_image_charpoly_of_isIotaPureOutside ρ test ht d hd hp hi
  obtain ⟨B, hB, hBf, he⟩ :=
    hfin.exists_subset_finite_image_eq (f := label) (s := S) Set.Subset.rfl
  refine ⟨B, hB, hBf, fun t ht ↦ ?_⟩
  have hm : label t ∈ label '' B := he.symm ▸ Set.mem_image_of_mem label ht
  obtain ⟨a, ha, heq⟩ := hm
  refine ⟨a, ha, fun v hv ↦ ?_⟩
  have inv (b : U) : ρ b (F v)⁻¹ * ρ b (F v) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  exact LinearMap.trace_eq_of_charpoly_eq
    (LinearMap.charpoly_eq_of_charpoly_eq_of_mul_eq_one (congrFun heq ⟨v, hv⟩) (inv a) (inv t))

end Representation

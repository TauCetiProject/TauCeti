/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
import TauCeti.RingTheory.Ideal.Contraction
import TauCeti.RingTheory.Ideal.PrimesOver.Transport

/-!
# Primes in an increasing union of intermediate fields

Let `D 0 ≤ D 1 ≤ ⋯` be intermediate fields of `L / ℚ`. The rings of integers `𝓞 (D n)` embed
as an increasing chain of subrings whose union is the ring of integers of `⨆ n, D n`, so the
primes of the union above an ideal `p` of `ℤ` are controlled by the primes of the layers. If the
layer counts are finite and eventually constant, the union has that many primes above `p`; if they
are finite and uniformly bounded, the union has finitely many primes above `p`, within the same
bound.

## Main results

* `IntermediateField.ncard_primesOver_iSup_eq_of_stable`: stable layer counts give the count in
  the union.
* `IntermediateField.finite_ncard_primesOver_iSup_le`: uniformly bounded layer counts bound the
  count in the union.
-/

public section

open Ideal NumberField
open scoped NumberField

namespace IntermediateField

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- The images of the rings of integers of an increasing family `D` of intermediate fields form an
increasing chain of subalgebras covering the ring of integers of `⨆ n, D n`, with the same primes
above `p` as the layers. -/
private theorem exists_subalgebra_ringOfIntegers_iSup (p : Ideal ℤ)
    (D : ℕ → IntermediateField ℚ L) (hD : Monotone D) :
    ∃ S : ℕ → Subalgebra ℤ (𝓞 ↥(⨆ n, D n)), Monotone S ∧ (∀ x, ∃ n, x ∈ S n) ∧
      ∀ n, ((p.primesOver (𝓞 (D n))).Finite → (p.primesOver (S n)).Finite) ∧
        (p.primesOver (S n)).ncard = (p.primesOver (𝓞 (D n))).ncard := by
  let E := ⨆ n, D n
  -- Use the inclusion `ℚ`-algebra structures, so that `inclusion` applies.
  let _ (n : ℕ) : Algebra ℚ (D n) := (D n).algebra'
  let _ : Algebra ℚ E := E.algebra'
  let g (n : ℕ) : 𝓞 (D n) →ₐ[ℤ] 𝓞 E :=
    (RingOfIntegers.mapRingHom (inclusion (le_iSup D n)).toRingHom).toIntAlgHom
  have hg (n : ℕ) (y : 𝓞 (D n)) : (((g n y : 𝓞 E) : E) : L) = ((y : D n) : L) := by
    simp [g, RingOfIntegers.mapRingHom_apply, coe_inclusion]
  have hmem (n : ℕ) (y : 𝓞 E) : y ∈ (g n).range ↔ ((y : E) : L) ∈ D n := by
    constructor
    · rintro ⟨z, rfl⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hg]
      exact (z : D n).property
    · intro hy
      let z : D n := ⟨((y : E) : L), hy⟩
      have hz : IsIntegral ℤ z :=
        (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ (D n) L) Subtype.val_injective).mp
          (y.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ E L))
      exact ⟨⟨z, hz⟩, RingOfIntegers.ext (Subtype.ext (hg n ⟨z, hz⟩))⟩
  refine ⟨fun n ↦ (g n).range, fun i j hij y hy ↦ (hmem j y).2 (hD hij ((hmem i y).1 hy)),
    fun y ↦ ?_, fun n ↦ ?_⟩
  · have hy : ((y : E) : L) ∈ ⨆ n, D n := (y : E).property
    rw [← SetLike.mem_coe, coe_iSup_of_directed hD.directed_le, Set.mem_iUnion] at hy
    exact hy.imp fun n hn ↦ (hmem n y).2 hn
  have hgn : Function.Injective (g n) := fun x y h ↦ RingOfIntegers.ext <| Subtype.ext <| by
    rw [← hg, ← hg, h]
  let e := AlgEquiv.ofInjective (g n) hgn
  refine ⟨fun hfin ↦ ?_, (p.ncard_primesOver_congr e.symm).symm⟩
  rw [← p.image_comap_primesOver e.symm.toAlgHom e.symm.injective
    (RingHom.isIntegral_of_surjective _ e.symm.surjective)]
  exact hfin.image _

/-- Along an increasing family `D` of intermediate fields, if the sets of primes above `p` are
finite and of the same size from the layer `n₀` on, then `⨆ n, D n` has as many primes above `p`
as `D n₀`. -/
theorem ncard_primesOver_iSup_eq_of_stable (p : Ideal ℤ) (D : ℕ → IntermediateField ℚ L)
    (hD : Monotone D) (n₀ : ℕ)
    (hstable : ∀ n ≥ n₀, (p.primesOver (𝓞 (D n))).Finite ∧
      (p.primesOver (𝓞 (D n))).ncard = (p.primesOver (𝓞 (D n₀))).ncard) :
    (p.primesOver (𝓞 ↥(⨆ n, D n))).ncard = (p.primesOver (𝓞 (D n₀))).ncard := by
  obtain ⟨S, hS, hcover, hSD⟩ := exists_subalgebra_ringOfIntegers_iSup p D hD
  refine (p.bijOn_under_primesOver_of_stable_ncard S hS hcover n₀ fun n hn ↦
    ⟨(hSD n).1 (hstable n hn).1, ?_⟩).ncard_eq.trans (hSD n₀).2
  rw [(hSD n).2, (hSD n₀).2]
  exact (hstable n hn).2

/-- Along an increasing family `D` of intermediate fields, if the sets of primes above `p` are
finite of size at most `d` in every layer, then the primes of `⨆ n, D n` above `p` form a finite
set of size at most `d`. -/
theorem finite_ncard_primesOver_iSup_le (p : Ideal ℤ) (D : ℕ → IntermediateField ℚ L)
    (hD : Monotone D) {d : ℕ}
    (hbound : ∀ n, (p.primesOver (𝓞 (D n))).Finite ∧ (p.primesOver (𝓞 (D n))).ncard ≤ d) :
    (p.primesOver (𝓞 ↥(⨆ n, D n))).Finite ∧ (p.primesOver (𝓞 ↥(⨆ n, D n))).ncard ≤ d := by
  obtain ⟨S, hS, hcover, hSD⟩ := exists_subalgebra_ringOfIntegers_iSup p D hD
  have hb (n : ℕ) : (p.primesOver (S n)).Finite ∧ (p.primesOver (S n)).ncard ≤ d :=
    ⟨(hSD n).1 (hbound n).1, (hSD n).2.trans_le (hbound n).2⟩
  obtain ⟨n, hn⟩ := p.exists_bijOn_under_primesOver_of_bounded_ncard S hS hcover hb
  exact ⟨Set.Finite.of_injOn hn.mapsTo hn.injOn (hb n).1, hn.ncard_eq.trans_le (hb n).2⟩

end IntermediateField

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Galois.Group
public import TauCeti.NumberTheory.Multiquadratic.SquareClass.Rank
import Mathlib.Algebra.Field.ZMod

/-!
# Automorphisms of a multiquadratic field with prescribed signs

Let `K` be a field with `2 ≠ 0`, `d₁, …, dᵣ` units of `K` and `M = K(√d₁, …, √dᵣ)`. Every
automorphism of `M/K` sends each `√dᵢ` to `εᵢ √dᵢ` for a sign `εᵢ = ±1`
(`TauCeti.Multiquadratic.aut_gen_eq_self_or_eq_neg`). This file characterises the sign patterns
that occur: an automorphism with `σ(√dᵢ) = εᵢ √dᵢ` for all `i` exists exactly when the **sign
condition** holds, `∏_{i ∈ J} εᵢ = 1` for every `J` with `∏_{i ∈ J} dᵢ` a square in `K`.

Necessity: if `∏_{i ∈ J} dᵢ = c²`, then `∏_{i ∈ J} √dᵢ = ±c` lies in `K`, so `σ` fixes it, while
it multiplies it by `∏_{i ∈ J} εᵢ`. Sufficiency: on a maximal square-class independent subfamily
`B` any signs are realised (`TauCeti.Multiquadratic.galoisGroupEquiv`), and the roots indexed by
`B` already generate `M` (`TauCeti.Multiquadratic.mem_adjoin_of_squareClass_mem_span`). Every
other `dᵢ` times a subproduct over `B` is a square, so by necessity the sign of the automorphism at
`i` is forced by its signs on `B`, and the sign condition forces `εᵢ` in the same way.

## Main results

* `TauCeti.Multiquadratic.prod_eq_one_of_aut_gen_eq`: the signs of an automorphism satisfy the
  sign condition.
* `TauCeti.Multiquadratic.exists_aut_gen_eq_iff`: an automorphism with prescribed signs exists
  exactly when the sign condition holds.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*} {d : ι → Kˣ}
  {root : ι → L}

/-- **The signs of an automorphism satisfy the sign condition.** If an automorphism `σ` of
`M = K(rootᵢ : i)` sends each generator `rootᵢ` to `εᵢ • rootᵢ`, then the product of the `εᵢ` over
every finite set of indices on which the product of the radicands is a square is `1`. -/
theorem prod_eq_one_of_aut_gen_eq [NeZero (2 : K)] (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    {σ : adjoin K (Set.range root) ≃ₐ[K] adjoin K (Set.range root)} {ε : ι → ℤˣ}
    (hσ : ∀ i, σ (gen root i) = (ε i : ℤ) • gen root i) {S : Finset ι}
    (hS : IsSquare (∏ i ∈ S, (d i : K))) : ∏ i ∈ S, ε i = 1 := by
  obtain ⟨c, hc⟩ := hS
  set P := ∏ i ∈ S, gen (K := K) root i
  -- `P² = c²`, so `P = ± c` lies in `K` and is fixed by `σ`.
  have hP2 : P ^ 2 = algebraMap K _ c ^ 2 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ ↦ gen_sq hroot i, ← map_prod, hc,
      ← map_pow, sq]
  have hfix : σ P = P := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hP2 with h | h <;> simp [h]
  have hσP : σ P = ((∏ i ∈ S, ε i : ℤˣ) : ℤ) • P := by
    simp only [P, map_prod, hσ, zsmul_eq_mul, Finset.prod_mul_distrib, Units.coe_prod,
      Int.cast_prod]
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ gen_ne_zero hroot i (d i).ne_zero
  rcases Int.units_eq_one_or (∏ i ∈ S, ε i) with h | h
  · exact h
  -- A sign `-1` would give `P = -P`, impossible as `2 ≠ 0` and `P ≠ 0`.
  have h2 : (2 : adjoin K (Set.range root)) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (adjoin K (Set.range root))) 2]
    exact (map_ne_zero_iff _ (algebraMap K _).injective).2 two_ne_zero
  have hneg : P = -P := by simpa [hfix, h] using hσP
  exact absurd (by linear_combination hneg) (mul_ne_zero h2 hP0)

/-- On a square-class independent subfamily indexed by `s` whose roots generate `M`, any signs are
realised by an automorphism of `M`. -/
private theorem exists_aut_gen_eq_on [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i)) {s : Set ι}
    (hs : LinearIndepOn (ZMod 2) (fun i ↦ squareClass (d i)) s)
    (hfield : adjoin K (Set.range root) = adjoin K (Set.range fun j : s ↦ root j)) (ε : ι → ℤˣ) :
    ∃ σ : adjoin K (Set.range root) ≃ₐ[K] adjoin K (Set.range root),
      ∀ j ∈ s, σ (gen root j) = (ε j : ℤ) • gen root j := by
  classical
  have hindep : ∀ S : Finset s, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : K)) := fun S hS h ↦
    (linearIndependent_squareClass_iff fun i : s ↦ d i).1 hs S hS
      (by simpa [← Units.isSquare_coe_iff] using h)
  have hroot' : ∀ j : s, root j ^ 2 = algebraMap K L (d j : K) := fun j ↦ hroot j
  let τ := (galoisGroupEquiv hroot' hindep).symm
    (Multiplicative.ofAdd fun j ↦ if ε j = 1 then 0 else 1)
  let e := equivOfEq hfield
  refine ⟨(e.trans τ).trans e.symm, fun j hj ↦ Subtype.ext ?_⟩
  have he : e (gen root j) = gen (fun j : s ↦ root j) ⟨j, hj⟩ := Subtype.ext (by simp [e])
  have hτ := galoisGroupEquiv_symm_apply_gen hroot' hindep
    (fun j ↦ if ε j = 1 then 0 else 1) ⟨j, hj⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, he, hτ]
  rcases Int.units_eq_one_or (ε j) with h | h <;> simp [e, h, ZMod.val_one]

/-- **Automorphisms with prescribed signs.** Let `2 ≠ 0` in `K` and `ε₁, …, εᵣ` be signs. An
automorphism `σ` of `M = K(rootᵢ : i)` with `σ(rootᵢ) = εᵢ • rootᵢ` for all `i` exists exactly when
the product of the `εᵢ` over every set of indices on which the product of the radicands is a square
in `K` is `1`. -/
theorem exists_aut_gen_eq_iff [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i)) (ε : ι → ℤˣ) :
    (∃ σ : adjoin K (Set.range root) ≃ₐ[K] adjoin K (Set.range root),
      ∀ i, σ (gen root i) = (ε i : ℤ) • gen root i) ↔
      ∀ S : Finset ι, IsSquare (∏ i ∈ S, (d i : K)) → ∏ i ∈ S, ε i = 1 := by
  classical
  refine ⟨fun ⟨σ, hσ⟩ S hS ↦ prod_eq_one_of_aut_gen_eq hroot hσ hS, fun hε ↦ ?_⟩
  -- A maximal independent subfamily `s` of the square classes spans all of them, and the roots it
  -- indexes generate `M`; realise the signs `ε` on `s`.
  obtain ⟨s, hs, hspan, hfield⟩ := exists_linearIndepOn_squareClass_adjoin_eq hroot
  obtain ⟨σ, hσ⟩ := exists_aut_gen_eq_on hroot hs hfield ε
  -- The signs `η` by which `σ` acts on the generators agree with `ε` on `s`.
  let η i : ℤˣ := (-1) ^ (signPattern root σ i).val
  have hη (i : ι) : σ (gen root i) = (η i : ℤ) • gen root i := by
    simp [η, aut_gen_eq_signPattern hroot σ i]
  have hs_eq : ∀ j ∈ s, η j = ε j := by
    intro j hj
    have hsign := signPattern_eq_ite_of_zsmul_gen hroot σ
      (Int.isUnit_iff.1 (ε j).isUnit) (d j).ne_zero (hσ j hj)
    rcases Int.units_eq_one_or (ε j) with h | h <;> simp [η, hsign, h, ZMod.val_one]
  refine ⟨σ, fun i ↦ ?_⟩
  -- Off `s`, `dᵢ` times a subproduct over `s` is a square, and both sign patterns satisfy the sign
  -- condition there.
  obtain ⟨T, hTs, hsq⟩ :=
    squareClass_mem_span_image_iff.1 (hspan.ge (Submodule.subset_span ⟨i, rfl⟩))
  by_cases hiT : i ∈ T
  · rw [hη, hs_eq i (hTs hiT)]
  have hsq' : IsSquare (∏ j ∈ insert i T, (d j : K)) := by
    rw [Finset.prod_insert hiT]
    simpa [← Units.isSquare_coe_iff] using hsq
  have h1 := prod_eq_one_of_aut_gen_eq hroot hη hsq'
  have h2 := hε _ hsq'
  rw [Finset.prod_insert hiT] at h1 h2
  rw [Finset.prod_congr rfl fun j hj ↦ hs_eq j (hTs hj)] at h1
  rw [hη, mul_right_cancel (h1.trans h2.symm)]

end TauCeti.Multiquadratic

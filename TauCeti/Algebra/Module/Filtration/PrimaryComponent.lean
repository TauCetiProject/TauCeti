/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.Algebra.Module.Filtration.Factors

/-!
# Primary components of modules with finite filtrations

Let `A` be a ring and `Z` a commutative ring acting on `A`-modules compatibly with `A`, for instance
a central subring of `A`. For an ideal `q` of `Z`, the `q`-primary component of an `A`-module `M` is
the set of its elements killed by a power of `q` (`Ideal.primaryComponent`). Let `N` be a submodule
of `M` with a finite filtration whose factors are the modules `V i`, for `i` in a multiset `s`. If
each factor is killed by a power of `q` or by an ideal coprime to `q`, then the part of `N` in the
`q`-primary component has a filtration whose factors are the `V i` of the first kind.

The filtration is the intersection of the given one with the primary component. A factor killed by
an ideal coprime to `q` has no nonzero element killed by a power of `q`, so it disappears. The
others are unchanged: by induction `N` is killed by `q ^ k * r` for an ideal `r` coprime to `q`, and
writing `1 = u + v` with `u` in a power of `q` and `v` in `r` splits an element of `N` into a part
in the previous step of the filtration and a part in the primary component.

This is how the generalized eigenspaces of the centre of a universal enveloping algebra inherit
Verma flags (`TauCeti.HasVermaFlag.hasFiltrationFactors_generalizedCharacter`).

A simpler fact holds for every filtration: `N` is killed by the product, over the factors counted
with multiplicity, of ideals killing them. For a module with a Verma flag, this makes it the sum of
the generalized eigenspaces of the centre (`TauCeti.HasVermaFlag.iSup_generalizedCharacter_eq_top`).

## Main results

* `Submodule.HasFiltrationFactors.smul_eq_zero_of_mem_prod`: the product of annihilators of the
  factors kills the filtered submodule.
* `Submodule.HasFiltrationFactors.inf_primaryComponent`: the factors of the induced filtration of
  the part of `N` in the `q`-primary component.
-/

public section

namespace Submodule

variable {Z A ι M : Type*} [CommRing Z] [Ring A] [SMul Z A]
  [AddCommGroup M] [Module Z M] [Module A M] [IsScalarTower Z A M]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module Z (V i)] [∀ i, Module A (V i)]
  [∀ i, IsScalarTower Z A (V i)]

/-- **A module with a finite filtration is killed by the product of annihilators of its
factors.** Let `N` have a filtration with factors `V i`, `i ∈ s`, and let `I i` be an ideal of `Z`
killing `V i`. Then the product of the `I i`, over `i ∈ s` counted with multiplicity, kills `N`. -/
theorem HasFiltrationFactors.smul_eq_zero_of_mem_prod {N : Submodule A M} {s : Multiset ι}
    (hN : N.HasFiltrationFactors V s) {I : ι → Ideal Z}
    (hI : ∀ i ∈ s, I i ≤ Module.annihilator Z (V i)) {z : Z} (hz : z ∈ (s.map I).prod) {x : M}
    (hx : x ∈ N) : z • x = 0 := by
  induction hN generalizing z x with
  | bot => rw [(mem_bot A).mp hx, smul_zero]
  | @step P Q s i _ _ e ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hz
    -- An element of `I i` kills `V i ≃ Q / P`, so it maps `Q` into `P`.
    have hi {a : Z} (ha : a ∈ I i) : a • x ∈ P := by
      have ha' := hI i (Multiset.mem_cons_self i s) ha
      rw [← (e.restrictScalars Z).annihilator_eq, annihilator_subquotient, mem_colon] at ha'
      exact ha' x hx
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [mul_comm, mul_smul, ih (fun j hj ↦ hI j (Multiset.mem_cons_of_mem hj)) hb (hi ha)]
    | add a _ b _ ha hb => rw [add_smul, ha, hb, add_zero]

/-- **The primary component of a module with a finite filtration.** Let `N` have a filtration with
factors `V i`, `i ∈ s`, and let `T` be the `q`-primary component of `M`, for an ideal `q` of `Z`.
If every factor `V i` with `p i` is killed by a power of `q`, and every other factor by an ideal
coprime to `q`, then `N ⊓ T` has a filtration with factors the `V i` with `p i`. -/
theorem HasFiltrationFactors.inf_primaryComponent {N T : Submodule A M} {s : Multiset ι}
    (hN : N.HasFiltrationFactors V s) {q : Ideal Z}
    (hT : T.restrictScalars Z = q.primaryComponent M) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i ∈ s, p i → ∃ n : ℕ, q ^ n ≤ Module.annihilator Z (V i))
    (hp' : ∀ i ∈ s, ¬ p i → IsCoprime q (Module.annihilator Z (V i))) :
    (N ⊓ T).HasFiltrationFactors V (s.filter p) := by
  have hmemT {x : M} : x ∈ T ↔ ∃ n : ℕ, ∀ z ∈ q ^ n, z • x = 0 := by
    simpa [Ideal.primaryComponent_mem, mem_torsionBySet_iff] using SetLike.ext_iff.mp hT x
  -- Along the filtration, `N` is also killed by an ideal `q ^ k * r` with `r` coprime to `q`.
  suffices h : (N ⊓ T).HasFiltrationFactors V (s.filter p) ∧ ∃ (k : ℕ) (r : Ideal Z),
      IsCoprime q r ∧ ∀ z ∈ q ^ k * r, ∀ x ∈ N, z • x = 0 from h.1
  induction hN with
  | bot => exact ⟨by simp, 0, 1, isCoprime_one_right, by simp⟩
  | @step P Q s i _ hPQ e ih =>
    obtain ⟨hP, k, r, hr, hk⟩ := ih (fun j hj ↦ hp j (Multiset.mem_cons_of_mem hj))
      fun j hj ↦ hp' j (Multiset.mem_cons_of_mem hj)
    -- An element of `Z` killing `V i ≃ Q / P` maps `Q` into `P`.
    have hi {z : Z} (hz : z ∈ Module.annihilator Z (V i)) {x : M} (hx : x ∈ Q) : z • x ∈ P := by
      rw [← (e.restrictScalars Z).annihilator_eq, annihilator_subquotient, mem_colon] at hz
      exact hz x hx
    have hQ {I : Ideal Z} (hI : I ≤ Module.annihilator Z (V i)) :
        ∀ z ∈ q ^ k * r * I, ∀ x ∈ Q, z • x = 0 := fun z hz x hx ↦ by
      induction hz using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb => rw [mul_smul, hk a ha _ (hi (hI hb) hx)]
      | add a _ b _ ha hb => rw [add_smul, ha, hb, add_zero]
    by_cases hpi : p i
    · obtain ⟨n, hn⟩ := hp i (Multiset.mem_cons_self i s) hpi
      have hQ' : ∀ z ∈ q ^ (k + n) * r, ∀ x ∈ Q, z • x = 0 := by
        rw [pow_add, mul_right_comm]
        exact hQ hn
      rw [Multiset.filter_cons_of_pos _ hpi]
      refine ⟨hP.step (inf_le_inf_right _ hPQ)
        ((infSubquotientEquivOfLeSup hPQ fun x hx ↦ ?_).trans e), k + n, r, hr, hQ'⟩
      -- Write `1 = u + v` with `u ∈ q ^ n` and `v ∈ r`: then `u • x ∈ P` and `v • x ∈ T`.
      obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp (hr.pow_left (m := n))
      rw [← one_smul Z x, ← huv, add_smul]
      refine add_mem_sup (hi (hn hu) hx) (hmemT.mpr ⟨k + n, fun z hz ↦ ?_⟩)
      rw [← mul_smul, hQ' _ (Ideal.mul_mem_mul hz hv) x hx]
    · have hpi' := hp' i (Multiset.mem_cons_self i s) hpi
      rw [Multiset.filter_cons_of_neg _ hpi]
      refine ⟨?_, k, _, hr.mul_right hpi', by rw [← mul_assoc]; exact hQ le_rfl⟩
      -- `Q ⊓ T = P ⊓ T`: an element of `Q ⊓ T` is killed by `q ^ n`, and its class in `V i` also
      -- by an ideal coprime to `q ^ n`.
      suffices h : Q ⊓ T ≤ P by
        rwa [le_antisymm (le_inf h inf_le_right) (inf_le_inf_right T hPQ)]
      rintro x ⟨hxQ, hxT⟩
      obtain ⟨n, hn⟩ := hmemT.mp hxT
      obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp (hpi'.pow_left (m := n))
      rw [← one_smul Z x, ← huv, add_smul, hn u hu, zero_add]
      exact hi hv hxQ

end Submodule

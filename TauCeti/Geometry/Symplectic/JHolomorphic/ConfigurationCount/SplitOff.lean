/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Finsupp.Basic

/-!
# Splitting off a candidate of negative square

Let `S` be a candidate image, and let `f` be an additive functional on the group of classes which is
negative on the class of `S` and nonnegative on the class of every other candidate. For an embedded
pseudoholomorphic curve `S` of negative square in a four-manifold, positivity of intersections makes
the intersection number with `S` such a functional. Suppose that a candidate other than `S` is
compatible with `S` exactly when `f` vanishes on its class: two distinct pseudoholomorphic curves
are disjoint exactly when their intersection number is zero.

Let `A` be a class with `f A = 0`. Then the configurations in the class `A + k • [S]` are those in
the class `A` with `S` added in multiplicity `k`
(`TauCeti.bijOn_add_single_compatibleConfigurations`), so the weighted count in the class
`A + k • [S]` is `w S k` times that in the class `A`
(`TauCeti.configurationCount_add_nsmul_eq_mul`).

Indeed, `f` takes the value `k f [S]` on the class `A + k • [S]`. If `S` is a component, the other
components are compatible with it, so `f` vanishes on them and the multiplicity of `S` is `k`. If it
is not, then `k f [S]` is nonnegative, so `k = 0`.

No positivity of area is assumed, and the classes may contain infinitely many configurations.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

namespace TauCeti

variable {ι H R : Type*} {r : ι → ι → Prop} {cls : ι → H} {s : Set ι} {S : ι} {A : H}
  {l : ι →₀ ℕ}

section AddCommMonoid

variable [AddCommMonoid H] {f : H →+ ℤ}

/-- The value of an additive functional on the class of a configuration, expanded over the
components. -/
private theorem map_eq_sum_of_mem_compatibleConfigurations
    (hl : l ∈ compatibleConfigurations r cls s A) :
    f A = ∑ c ∈ l.support, l c * f (cls c) := by
  simp [← (mem_compatibleConfigurations.1 hl).2.2, Finsupp.linearCombination_apply, Finsupp.sum]

/-- **Configurations in a class orthogonal to `S`.** Let the additive functional `f` be nonnegative
on the class of every candidate other than `S`. If `f A = 0` and `S` does not occur in a
configuration in the class `A`, then `f` vanishes on the class of every component. -/
theorem map_eq_zero_of_mem_compatibleConfigurations (hf : ∀ c ∈ s, c ≠ S → 0 ≤ f (cls c))
    (hA : f A = 0) (hl : l ∈ compatibleConfigurations r cls s A) (hlS : l S = 0) {c : ι}
    (hc : c ∈ l.support) : f (cls c) = 0 := by
  have hl' := mem_compatibleConfigurations.1 hl
  have hne : ∀ b ∈ l.support, b ≠ S := fun b hb h ↦ Finsupp.mem_support_iff.1 hb (h ▸ hlS)
  rw [map_eq_sum_of_mem_compatibleConfigurations hl, Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
    mul_nonneg (Int.natCast_nonneg _) (hf b (hl'.1 hb) (hne b hb))] at hA
  exact (mul_eq_zero.1 (hA c hc)).resolve_left (mod_cast Finsupp.mem_support_iff.1 hc)

/-- **The multiplicity of a candidate of negative square.** Let the additive functional `f` be
negative on the class of `S`, nonnegative on the class of every other candidate, and zero on the
class of those compatible with `S`. If `f A = 0`, then `S` has multiplicity exactly `k` in every
configuration in the class `A + k • cls S`. -/
theorem apply_eq_of_mem_compatibleConfigurations_add_nsmul (hfS : f (cls S) < 0)
    (hf : ∀ c ∈ s, c ≠ S → 0 ≤ f (cls c)) (hr : ∀ c ∈ s, c ≠ S → r c S → f (cls c) = 0)
    (hA : f A = 0) {k : ℕ} (hl : l ∈ compatibleConfigurations r cls s (A + k • cls S)) :
    l S = k := by
  have h := map_eq_sum_of_mem_compatibleConfigurations (f := f) hl
  rw [map_add, hA, zero_add, map_nsmul, nsmul_eq_mul] at h
  rw [mem_compatibleConfigurations] at hl
  by_cases hS : S ∈ l.support
  · rw [Finset.sum_eq_single_of_mem S hS fun c hc hcS ↦ by
      rw [hr c (hl.1 hc) hcS (hl.2.1 hc hS hcS), mul_zero]] at h
    exact_mod_cast (mul_right_cancel₀ hfS.ne h).symm
  · have h0 : 0 ≤ (k : ℤ) * f (cls S) := h ▸ Finset.sum_nonneg fun c hc ↦
      mul_nonneg (Int.natCast_nonneg _) (hf c (hl.1 hc) fun hcS ↦ hS (hcS ▸ hc))
    have hk : (k : ℤ) ≤ 0 := nonpos_of_mul_nonneg_left h0 hfS
    rw [Finsupp.notMem_support_iff.1 hS]
    omega

end AddCommMonoid

variable [AddCancelCommMonoid H] {f : H →+ ℤ}

/-- **Splitting off a candidate of negative square.** Let the additive functional `f` be negative on
the class of the candidate `S` and nonnegative on the class of every other candidate, and let a
candidate other than `S` be compatible with `S` exactly when `f` vanishes on its class. If
`f A = 0`, then adding `S` with multiplicity `k` is a bijection from the configurations in the class
`A` to those in the class `A + k • cls S`. -/
theorem bijOn_add_single_compatibleConfigurations [Std.Symm r] (hS : S ∈ s) (hfS : f (cls S) < 0)
    (hf : ∀ c ∈ s, c ≠ S → 0 ≤ f (cls c)) (hr : ∀ c ∈ s, c ≠ S → (r c S ↔ f (cls c) = 0))
    (hA : f A = 0) (k : ℕ) :
    Set.BijOn (· + Finsupp.single S k) (compatibleConfigurations r cls s A)
      (compatibleConfigurations r cls s (A + k • cls S)) := by
  classical
  refine ⟨fun l hl ↦ ?_, (add_left_injective _).injOn, fun l hl ↦ ⟨l.erase S, ?_, ?_⟩⟩
  · have hl' := mem_compatibleConfigurations.1 hl
    have hlS : l S = 0 := apply_eq_of_mem_compatibleConfigurations_add_nsmul (k := 0) hfS hf
      (fun c hc hcS ↦ (hr c hc hcS).1) hA (by simpa using hl)
    have hrS : ∀ c ∈ l.support, c ≠ S → r c S := fun c hc hcS ↦
      (hr c (hl'.1 hc) hcS).2 (map_eq_zero_of_mem_compatibleConfigurations hf hA hl hlS hc)
    have hsub : ((l + Finsupp.single S k).support : Set ι) ⊆ insert S (l.support : Set ι) := by
      intro c hc
      by_cases hcS : c = S <;> simp_all
    refine mem_compatibleConfigurations.2
      ⟨hsub.trans (Set.insert_subset hS hl'.1), Set.Pairwise.mono hsub ?_, ?_⟩
    · exact hl'.2.1.insert fun c hc hcS ↦ ⟨symm (hrS c hc hcS.symm), hrS c hc hcS.symm⟩
    · rw [map_add, hl'.2.2, Finsupp.linearCombination_single]
  · have hsub : (l.erase S).support ⊆ l.support :=
      Finsupp.support_erase.trans_subset (Finset.erase_subset _ _)
    have hlS := apply_eq_of_mem_compatibleConfigurations_add_nsmul hfS hf
      (fun c hc hcS ↦ (hr c hc hcS).1) hA hl
    rw [mem_compatibleConfigurations] at hl ⊢
    refine ⟨fun c hc ↦ hl.1 (hsub hc), hl.2.1.mono (mod_cast hsub), ?_⟩
    have h := hl.2.2
    rwa [← Finsupp.erase_add_single S l, map_add, Finsupp.linearCombination_single, hlS,
      add_left_inj] at h
  · simp only
    rw [← apply_eq_of_mem_compatibleConfigurations_add_nsmul hfS hf
      (fun c hc hcS ↦ (hr c hc hcS).1) hA hl, Finsupp.erase_add_single]

/-- **The count splits off a candidate of negative square.** Under the hypotheses of
`TauCeti.bijOn_add_single_compatibleConfigurations`, the weighted count in the class `A + k • cls S`
with `k ≠ 0` is the weight `w S k` times the weighted count in the class `A`. -/
theorem configurationCount_add_nsmul_eq_mul [Std.Symm r] [CommSemiring R] [NoZeroDivisors R]
    {w : ι → ℕ → R} (hS : S ∈ s) (hfS : f (cls S) < 0) (hf : ∀ c ∈ s, c ≠ S → 0 ≤ f (cls c))
    (hr : ∀ c ∈ s, c ≠ S → (r c S ↔ f (cls c) = 0)) (hA : f A = 0) {k : ℕ} (hk : k ≠ 0) :
    configurationCount r cls w s (A + k • cls S) = w S k * configurationCount r cls w s A := by
  rw [configurationCount_def, configurationCount_def, mul_finsum_mem]
  refine (finsum_mem_eq_of_bijOn _
    (bijOn_add_single_compatibleConfigurations hS hfS hf hr hA k) fun l hl ↦ ?_).symm
  exact (Finsupp.prod_add_single_of_notMem_support (Finsupp.notMem_support_iff.2
    (apply_eq_of_mem_compatibleConfigurations_add_nsmul (k := 0) hfS hf
      (fun c hc hcS ↦ (hr c hc hcS).1) hA (by simpa using hl))) hk w).symm

end TauCeti

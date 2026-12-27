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

Let `B` be an intersection form on the group of classes, and let `S` be a candidate image of
negative square which every other candidate meets nonnegatively. For an embedded pseudoholomorphic
curve `S` of negative square in a four-manifold, positivity of intersections gives this. Suppose
that a candidate other than `S` is compatible with `S` exactly when its intersection number with
`S` is zero: two distinct pseudoholomorphic curves are disjoint exactly when their intersection
number is zero.

Let `A` be a class with `A · [S] = 0`. Then the configurations in the class `A + k • [S]` are those
in the class `A` with `S` added in multiplicity `k`
(`TauCeti.bijOn_add_single_compatibleConfigurations`), so for `k ≠ 0` the weighted count in the
class `A + k • [S]` is `w S k` times that in the class `A`
(`TauCeti.configurationCount_add_nsmul_eq_mul`).

Indeed, `(A + k • [S]) · [S] = k ([S] · [S])`. If `S` is a component, the other components are
compatible with it, so they have intersection number zero with it, and the multiplicity of `S` is
`k` (`TauCeti.apply_eq_of_mem_compatibleConfigurations_add_nsmul`). If it is not, then
`k ([S] · [S])` is nonnegative, so `k = 0`. In particular, `S` does not occur in a configuration in
the class `A` (`TauCeti.notMem_support_of_mem_compatibleConfigurations`).

No positivity of area is assumed, and the classes may contain infinitely many configurations.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

namespace TauCeti

open LinearMap (BilinForm)

variable {ι H R : Type*} [AddCommGroup H] {B : BilinForm ℤ H} {r : ι → ι → Prop} {cls : ι → H}
  {s : Set ι} {S : ι} {A : H} {l : ι →₀ ℕ}

/-- **Configurations in a class orthogonal to `S`.** Let every candidate other than `S` meet `S`
nonnegatively. If `A · [S] = 0` and `S` does not occur in a configuration in the class `A`, then
every component of the configuration has intersection number zero with `S`. -/
theorem apply_eq_zero_of_mem_compatibleConfigurations
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S)) (hA : B A (cls S) = 0)
    (hl : l ∈ compatibleConfigurations r cls s A) (hlS : S ∉ l.support) {c : ι}
    (hc : c ∈ l.support) : B (cls c) (cls S) = 0 := by
  have hne : ∀ b ∈ l.support, b ≠ S := fun b hb h ↦ hlS (h ▸ hb)
  rw [apply_eq_sum_of_mem_compatibleConfigurations hl, Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
    mul_nonneg (Int.natCast_nonneg _) (hpos b ((mem_compatibleConfigurations.1 hl).1 hb)
      (hne b hb))] at hA
  exact (mul_eq_zero.1 (hA c hc)).resolve_left (mod_cast Finsupp.mem_support_iff.1 hc)

/-- **The multiplicity of a candidate of negative square.** Let `S` have negative square, let every
other candidate meet `S` nonnegatively, and let those compatible with `S` have intersection number
zero with it. If `A · [S] = 0`, then `S` has multiplicity exactly `k` in every configuration in the
class `A + k • cls S`. -/
theorem apply_eq_of_mem_compatibleConfigurations_add_nsmul (hS : B (cls S) (cls S) < 0)
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hr : ∀ c ∈ s, c ≠ S → r c S → B (cls c) (cls S) = 0) (hA : B A (cls S) = 0) {k : ℕ}
    (hl : l ∈ compatibleConfigurations r cls s (A + k • cls S)) : l S = k := by
  have hAk : B (A + k • cls S) (cls S) = k * B (cls S) (cls S) := by
    simp [hA]
  by_cases hlS : S ∈ l.support
  · have h := apply_eq_mul_apply_self_of_mem_compatibleConfigurations hr hl hlS
    rw [hAk] at h
    exact_mod_cast (mul_right_cancel₀ hS.ne h).symm
  · have h := apply_nonneg_of_mem_compatibleConfigurations hpos hl
      (Finsupp.notMem_support_iff.1 hlS)
    rw [hAk] at h
    have hk : (k : ℤ) ≤ 0 := nonpos_of_mul_nonneg_left h hS
    rw [Finsupp.notMem_support_iff.1 hlS]
    omega

/-- **A candidate of negative square does not occur in a class orthogonal to it.** Under the
hypotheses of `TauCeti.apply_eq_of_mem_compatibleConfigurations_add_nsmul`, `S` does not occur in a
configuration in the class `A`. -/
theorem notMem_support_of_mem_compatibleConfigurations (hS : B (cls S) (cls S) < 0)
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hr : ∀ c ∈ s, c ≠ S → r c S → B (cls c) (cls S) = 0) (hA : B A (cls S) = 0)
    (hl : l ∈ compatibleConfigurations r cls s A) : S ∉ l.support :=
  Finsupp.notMem_support_iff.2 <|
    apply_eq_of_mem_compatibleConfigurations_add_nsmul (k := 0) hS hpos hr hA (by simpa using hl)

/-- **Splitting off a candidate of negative square.** Let `S` be a candidate of negative square
which every other candidate meets nonnegatively, and let a candidate other than `S` be compatible
with `S` exactly when its intersection number with `S` is zero. If `A · [S] = 0`, then adding `S`
with multiplicity `k` is a bijection from the configurations in the class `A` to those in the class
`A + k • cls S`. -/
theorem bijOn_add_single_compatibleConfigurations [Std.Symm r] (hSs : S ∈ s)
    (hS : B (cls S) (cls S) < 0) (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hr : ∀ c ∈ s, c ≠ S → (r c S ↔ B (cls c) (cls S) = 0)) (hA : B A (cls S) = 0) (k : ℕ) :
    Set.BijOn (· + Finsupp.single S k) (compatibleConfigurations r cls s A)
      (compatibleConfigurations r cls s (A + k • cls S)) := by
  classical
  have hr' : ∀ c ∈ s, c ≠ S → r c S → B (cls c) (cls S) = 0 := fun c hc hcS ↦ (hr c hc hcS).1
  refine ⟨fun l hl ↦ ?_, (add_left_injective _).injOn, fun l hl ↦ ⟨l.erase S, ?_, ?_⟩⟩
  · have hl' := mem_compatibleConfigurations.1 hl
    have hlS := notMem_support_of_mem_compatibleConfigurations hS hpos hr' hA hl
    have hrS : ∀ c ∈ l.support, c ≠ S → r c S := fun c hc hcS ↦
      (hr c (hl'.1 hc) hcS).2 (apply_eq_zero_of_mem_compatibleConfigurations hpos hA hl hlS hc)
    have hsub : ((l + Finsupp.single S k).support : Set ι) ⊆ insert S (l.support : Set ι) := by
      intro c hc
      by_cases hcS : c = S <;> simp_all
    refine mem_compatibleConfigurations.2
      ⟨hsub.trans (Set.insert_subset hSs hl'.1), Set.Pairwise.mono hsub ?_, ?_⟩
    · exact hl'.2.1.insert fun c hc hcS ↦ ⟨symm (hrS c hc hcS.symm), hrS c hc hcS.symm⟩
    · rw [map_add, hl'.2.2, Finsupp.linearCombination_single]
  · have hsub : (l.erase S).support ⊆ l.support :=
      Finsupp.support_erase.trans_subset (Finset.erase_subset _ _)
    have hlS := apply_eq_of_mem_compatibleConfigurations_add_nsmul hS hpos hr' hA hl
    rw [mem_compatibleConfigurations] at hl ⊢
    refine ⟨fun c hc ↦ hl.1 (hsub hc), hl.2.1.mono (mod_cast hsub), ?_⟩
    have h := hl.2.2
    rwa [← Finsupp.erase_add_single S l, map_add, Finsupp.linearCombination_single, hlS,
      add_left_inj] at h
  · simp only
    rw [← apply_eq_of_mem_compatibleConfigurations_add_nsmul hS hpos hr' hA hl,
      Finsupp.erase_add_single]

/-- **The count splits off a candidate of negative square.** Under the hypotheses of
`TauCeti.bijOn_add_single_compatibleConfigurations`, the weighted count in the class `A + k • cls S`
with `k ≠ 0` is the weight `w S k` times the weighted count in the class `A`. -/
theorem configurationCount_add_nsmul_eq_mul [Std.Symm r] [CommSemiring R] [NoZeroDivisors R]
    {w : ι → ℕ → R} (hSs : S ∈ s) (hS : B (cls S) (cls S) < 0)
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hr : ∀ c ∈ s, c ≠ S → (r c S ↔ B (cls c) (cls S) = 0)) (hA : B A (cls S) = 0) {k : ℕ}
    (hk : k ≠ 0) :
    configurationCount r cls w s (A + k • cls S) = w S k * configurationCount r cls w s A := by
  rw [configurationCount_def, configurationCount_def]
  exact Finsupp.finsum_mem_prod_eq_mul_of_bijOn_add_single hk w
    (bijOn_add_single_compatibleConfigurations hSs hS hpos hr hA k) fun _ ↦
      notMem_support_of_mem_compatibleConfigurations hS hpos (fun c hc hcS ↦ (hr c hc hcS).1) hA

end TauCeti

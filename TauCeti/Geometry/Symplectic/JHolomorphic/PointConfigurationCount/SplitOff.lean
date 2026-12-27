/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount
import TauCeti.Algebra.BigOperators.Finsupp.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount.SplitOff

/-!
# Splitting off a candidate of negative square through no points

This file extends the splitting of
`TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount.SplitOff` to configurations through
points. Let `B` be an intersection form on the group of classes, let `S` be a candidate image of
negative square which every other candidate meets nonnegatively, and suppose that a candidate other
than `S` is compatible with `S` exactly when its intersection number with `S` is zero. Let `A` be a
class with `A · [S] = 0`.

* If none of the points lies on `S`, the point configurations in the class `A + k • [S]` are those
  in the class `A` with `S` added in multiplicity `k`
  (`TauCeti.bijOn_add_single_pointConfigurations`), and for `k ≠ 0` the weighted count in the class
  `A + k • [S]` is `w S k` times that in the class `A`
  (`TauCeti.pointConfigurationCount_add_nsmul_eq_mul`).
* If one of the points lies on `S`, and images compatible with `S` have no point in common with it,
  there is no point configuration in the class `A`
  (`TauCeti.pointConfigurations_eq_empty_of_mem`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

namespace TauCeti

open LinearMap (BilinForm)

variable {ι H P R : Type*} [AddCommGroup H] {B : BilinForm ℤ H} {r : ι → ι → Prop} {cls : ι → H}
  {pts : ι → Finset P} {s : Set ι} {S : ι} {A : H}

/-- **No point configurations through a point of an orthogonal candidate.** Let `S` be a candidate
of negative square which every other candidate meets nonnegatively. Let a candidate other than `S`
be compatible with `S` exactly when its intersection number with `S` is zero, and let it then have
no point in common with `S`. If `A · [S] = 0` and one of the points lies on `S`, there is no point
configuration in the class `A`. -/
theorem pointConfigurations_eq_empty_of_mem (hS : B (cls S) (cls S) < 0)
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hr : ∀ c ∈ s, c ≠ S → (r c S ↔ B (cls c) (cls S) = 0))
    (hpts : ∀ c ∈ s, c ≠ S → r c S → Disjoint (pts c) (pts S)) (hA : B A (cls S) = 0) {p : P}
    (hp : p ∈ pts S) : pointConfigurations r cls pts s A = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun l hl ↦ ?_
  obtain ⟨hl, hcov⟩ := mem_pointConfigurations.1 hl
  obtain ⟨c, hc, hpc⟩ := hcov p
  have hlS := notMem_support_of_mem_compatibleConfigurations hS hpos
    (fun c hc hcS ↦ (hr c hc hcS).1) hA hl
  have hcS : c ≠ S := fun h ↦ hlS (h ▸ hc)
  have hcs : c ∈ s := (mem_compatibleConfigurations.1 hl).1 hc
  exact Finset.disjoint_left.1 (hpts c hcs hcS ((hr c hcs hcS).2
    (apply_eq_zero_of_mem_compatibleConfigurations hpos hA hl hlS hc))) hpc hp

/-- **Splitting off a candidate of negative square through no points.** Let `S` be a candidate of
negative square which every other candidate meets nonnegatively, and let a candidate other than `S`
be compatible with `S` exactly when its intersection number with `S` is zero. If `A · [S] = 0` and
none of the points lies on `S`, then adding `S` with multiplicity `k` is a bijection from the point
configurations in the class `A` to those in the class `A + k • cls S`. -/
theorem bijOn_add_single_pointConfigurations [Std.Symm r] (hSs : S ∈ s)
    (hS : B (cls S) (cls S) < 0) (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hr : ∀ c ∈ s, c ≠ S → (r c S ↔ B (cls c) (cls S) = 0)) (hpts : pts S = ∅)
    (hA : B A (cls S) = 0) (k : ℕ) :
    Set.BijOn (· + Finsupp.single S k) (pointConfigurations r cls pts s A)
      (pointConfigurations r cls pts s (A + k • cls S)) := by
  have hbij := bijOn_add_single_compatibleConfigurations hSs hS hpos hr hA k
  -- Adding `S`, which contains no point, does not change which points are covered.
  have hcov (l : ι →₀ ℕ) (p : P) : (∃ c ∈ (l + Finsupp.single S k).support, p ∈ pts c) ↔
      ∃ c ∈ l.support, p ∈ pts c := by
    refine exists_congr fun c ↦ and_congr_left fun hp ↦ ?_
    have hcS : c ≠ S := fun h ↦ by simp [h, hpts] at hp
    simp [hcS]
  refine ⟨fun l hl ↦ ?_, hbij.injOn.mono pointConfigurations_subset, fun l hl ↦ ?_⟩
  · rw [mem_pointConfigurations] at hl ⊢
    exact ⟨hbij.mapsTo hl.1, fun p ↦ (hcov l p).2 (hl.2 p)⟩
  · rw [mem_pointConfigurations] at hl
    obtain ⟨m, hm, rfl⟩ := hbij.surjOn hl.1
    exact ⟨m, mem_pointConfigurations.2 ⟨hm, fun p ↦ (hcov m p).1 (hl.2 p)⟩, rfl⟩

/-- **The count through points splits off a candidate of negative square.** Under the hypotheses of
`TauCeti.bijOn_add_single_pointConfigurations`, the weighted count through the points in the class
`A + k • cls S` with `k ≠ 0` is the weight `w S k` times the count in the class `A`. -/
theorem pointConfigurationCount_add_nsmul_eq_mul [Std.Symm r] [CommSemiring R] [NoZeroDivisors R]
    {w : ι → ℕ → R} (hSs : S ∈ s) (hS : B (cls S) (cls S) < 0)
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hr : ∀ c ∈ s, c ≠ S → (r c S ↔ B (cls c) (cls S) = 0)) (hpts : pts S = ∅)
    (hA : B A (cls S) = 0) {k : ℕ} (hk : k ≠ 0) :
    pointConfigurationCount r cls pts w s (A + k • cls S) =
      w S k * pointConfigurationCount r cls pts w s A := by
  rw [pointConfigurationCount_def, pointConfigurationCount_def]
  exact Finsupp.finsum_mem_prod_eq_mul_of_bijOn_add_single hk w
    (bijOn_add_single_pointConfigurations hSs hS hpos hr hpts hA k) fun _ hl ↦
      notMem_support_of_mem_compatibleConfigurations hS hpos (fun c hc hcS ↦ (hr c hc hcS).1) hA
        (pointConfigurations_subset hl)

end TauCeti

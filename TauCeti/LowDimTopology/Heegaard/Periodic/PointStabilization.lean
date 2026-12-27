/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.PointStabilization
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.Algebra.Group.AddSubgroup.ToIntSubmodule

/-!
# When the point-stabilization domains span the periodic domains

Let `(Σ, α, β, z₁, …, z_b)` be a balanced multipointed Heegaard diagram of a closed `3`-manifold
`Y` on a connected surface: each component of `Σ - α` and each component of `Σ - β` contains
exactly one basepoint. Its periodic domains represent `H₂(Y_b; ℤ) ≅ H₂(Y; ℤ) ⊕ ℤ^(b - 1)`, where
`Y_b = Y # (S¹ × S²) # ⋯ # (S¹ × S²)` has `b - 1` copies of `S¹ × S²`, and the `ℤ^(b - 1)` summand
is spanned by the point-stabilization domains `S(z) = A(z) - B(z)`
(`TauCeti.HeegaardRegionSystem.pointStabilizationDomain`), the differences of the domains of the
components of `Σ - α` and of `Σ - β` containing the basepoint `z`. So the periodic domains are
exactly the combinations of the point-stabilization domains when `H₂(Y; ℤ) = 0`, that is, since
`H₂(Y; ℤ)` is free of rank `b₁(Y)`, when `Y` is a rational homology sphere. This file proves the
combinatorial form of this equivalence on the incidence data `TauCeti.HeegaardRegionSystem`.

* The value of a combination `∑ c_z S(z)` on a region lying in the component of `Σ - α` of `z` and
  in the component of `Σ - β` of `z'` is `c_z - c_{z'}`
  (`TauCeti.HeegaardRegionSystem.sum_smul_pointStabilizationDomain_apply`).
* The subgroup spanned by the point-stabilization domains is **saturated**: when distinct
  basepoints lie in distinct components of `Σ - α` and of `Σ - β`, if a nonzero multiple `c • P` of
  a domain is a combination of point-stabilization domains, so is `P`
  (`TauCeti.HeegaardRegionSystem.mem_closure_range_pointStabilizationDomain_of_smul_mem`).
* The point-stabilization domains span a lattice of rank `b - 1` on a connected surface, in a
  balanced diagram
  (`TauCeti.HeegaardRegionSystem.finrank_closure_range_pointStabilizationDomain`).
* On a connected surface, when distinct basepoints lie in distinct components of `Σ - α` and of
  `Σ - β` and the periodic domains have rank at most `b - 1`, the point-stabilization domains span
  them
  (`closure_range_pointStabilizationDomain_eq_periodicDomains_of_finrank_le`, in the namespace
  `TauCeti.HeegaardRegionSystem`). These hypotheses force every component to contain a
  basepoint, so the diagram is balanced.
  In a balanced diagram this rank condition is also necessary
  (`TauCeti.HeegaardRegionSystem.closure_range_pointStabilizationDomain_eq_periodicDomains_iff`).

For a subfamily of the basepoints, such as the basepoints `w` of a link diagram, the
point-stabilization domains of the diagram keeping only these basepoints
(`TauCeti.HeegaardRegionSystem.mapRegion` along the identity) are those of the original one
(`TauCeti.HeegaardRegionSystem.pointStabilizationDomain_mapRegion_id`), since moving the
basepoints does not change the components of `Σ - α` and of `Σ - β`.

## Main results

* `TauCeti.HeegaardRegionSystem.sum_smul_pointStabilizationDomain_apply`: the values of a
  combination of point-stabilization domains, when distinct basepoints lie in distinct components of
  `Σ - α` and of `Σ - β`.
* `TauCeti.HeegaardRegionSystem.mem_closure_range_pointStabilizationDomain_of_smul_mem`: the span of
  the point-stabilization domains is saturated, under the same hypothesis on the basepoints.
* `TauCeti.HeegaardRegionSystem.finrank_closure_range_pointStabilizationDomain`: it has rank
  `b - 1` in a balanced diagram on a connected surface.
* In the namespace `TauCeti.HeegaardRegionSystem`,
  `closure_range_pointStabilizationDomain_eq_periodicDomains_of_finrank_le`: on a connected
  surface, when distinct basepoints lie in distinct components of `Σ - α` and of `Σ - β`, it is
  the whole group of periodic domains if that group has rank at most `b - 1`.
* `TauCeti.HeegaardRegionSystem.closure_range_pointStabilizationDomain_eq_periodicDomains_iff`: in
  a balanced diagram on a connected surface the converse also holds.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (multi-pointed diagrams, whose
  periodic domains represent `H₂(Y # (b - 1)(S¹ × S²))`).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830), §2
  (balanced multipointed diagrams).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

open Finset Function

/-- In a diagram whose basepoints lie in distinct components of `Σ - α` and of `Σ - β`, the
point-stabilization domains are periodic, so they span a subgroup of the periodic domains. -/
theorem closure_range_pointStabilizationDomain_le_periodicDomains
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z') :
    AddSubgroup.closure (Set.range H.pointStabilizationDomain) ≤ H.periodicDomains :=
  (AddSubgroup.closure_le _).mpr <| Set.range_subset_iff.mpr <|
    pointStabilizationDomain_mem_periodicDomains hα hβ

variable [Fintype Basepoint]

/-- **The values of a combination of point-stabilization domains.** When distinct basepoints lie
in distinct components of `Σ - α` and of `Σ - β`, the combination `∑ c_z S(z)` takes the value
`c_z - c_{z'}` on a region lying in the component of `Σ - α` of `z` and in the component of
`Σ - β` of `z'`. -/
theorem sum_smul_pointStabilizationDomain_apply
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (c : Basepoint → ℤ) {r : Region} {z z' : Basepoint}
    (hr : H.SameAlphaComponent r (H.basepoint z)) (hr' : H.SameBetaComponent r (H.basepoint z')) :
    (∑ y, c y • H.pointStabilizationDomain y) r = c z - c z' := by
  have hαr := sum_smul_alphaComponentDomain_basepoint_apply (ι := id) hα c hr
  -- The components of `Σ - β` are the components of `Σ - α` of the exchanged diagram.
  have hβr := sum_smul_alphaComponentDomain_basepoint_apply (H := H.swap) (ι := id)
    (by simpa using hβ) c (r := r) (by simpa using hr')
  simp only [alphaComponentDomain_swap, swap_basepoint, id_eq] at hαr hβr
  simp only [pointStabilizationDomain_def, smul_sub, sum_sub_distrib, Pi.sub_apply, hαr, hβr]

omit [Fintype Basepoint] in
/-- **The span of the point-stabilization domains is saturated.** When distinct basepoints lie in
distinct components of `Σ - α` and of `Σ - β`, if a nonzero multiple `c • P` of a domain is a
combination of the point-stabilization domains, then so is `P`. -/
theorem mem_closure_range_pointStabilizationDomain_of_smul_mem
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    {c : ℤ} (hc : c ≠ 0) {P : Region → ℤ}
    (hP : c • P ∈ AddSubgroup.closure (Set.range H.pointStabilizationDomain)) :
    P ∈ AddSubgroup.closure (Set.range H.pointStabilizationDomain) := by
  have := H.finite_basepoint (basepoint_injective_of_sameAlphaComponent hα)
  have := Fintype.ofFinite Basepoint
  simp only [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun] at hP ⊢
  obtain ⟨a, ha⟩ := hP
  -- Divide the coefficients by `c`, with remainders `0 ≤ a z % c < |c|`.
  refine ⟨fun z => a z / c, ?_⟩
  set R := ∑ z, (a z % c) • H.pointStabilizationDomain z with hR
  have hcR : c • (P - ∑ z, (a z / c) • H.pointStabilizationDomain z) = R := by
    rw [smul_sub, ← ha, hR, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    have := Int.mul_ediv_add_emod (a z) c
    omega
  -- The values of `R` are differences of two integers in `[0, |c|)` and multiples of `c`, so they
  -- vanish.
  have ha' (z : Basepoint) : a z % c ∈ Set.Ico 0 |c| :=
    ⟨Int.emod_nonneg _ hc, Int.emod_lt_abs _ hc⟩
  have hR0 : R = 0 := by
    funext r
    refine Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr ⟨_, (congrFun hcR r).symm⟩) ?_
    have h0 : (0 : ℤ) ∈ Set.Ico 0 |c| := ⟨le_rfl, abs_pos.2 hc⟩
    have hA := sum_smul_alphaComponentDomain_basepoint_apply_mem (ι := id) hα h0 ha' r
    -- The components of `Σ - β` are the components of `Σ - α` of the exchanged diagram.
    have hB := sum_smul_alphaComponentDomain_basepoint_apply_mem (H := H.swap) (ι := id)
      (by simpa using hβ) h0 ha' r
    simp only [alphaComponentDomain_swap, swap_basepoint, id_eq] at hA hB
    simp only [hR, pointStabilizationDomain_def, smul_sub, sum_sub_distrib, Pi.sub_apply]
    exact abs_sub_lt_of_nonneg_of_lt hA.1 hA.2 hB.1 hB.2
  rw [hR0, smul_eq_zero, sub_eq_zero] at hcR
  exact (hcR.resolve_left hc).symm

/-- **The point-stabilization domains span a lattice of rank `b - 1`.** In a balanced diagram on
a connected surface with `b` basepoints, those of all basepoints but one are linearly independent,
and the last one is minus their sum. -/
theorem finrank_closure_range_pointStabilizationDomain
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hαcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z))
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r') :
    Module.finrank ℤ (AddSubgroup.closure (Set.range H.pointStabilizationDomain)) =
      Fintype.card Basepoint - 1 := by
  classical
  rcases isEmpty_or_nonempty Basepoint with hB | ⟨⟨z₀⟩⟩
  · rw [Set.range_eq_empty, AddSubgroup.closure_empty, Fintype.card_eq_zero]
    exact Module.finrank_zero_of_subsingleton
  -- The span of all the point-stabilization domains is that of those other than `S(z₀)`.
  have hspan : Submodule.span ℤ (Set.range H.pointStabilizationDomain) =
      Submodule.span ℤ (Set.range fun z : {z // z ≠ z₀} => H.pointStabilizationDomain z) := by
    refine le_antisymm (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun z => ?_)
      (Submodule.span_mono <| Set.range_subset_iff.mpr fun z => ⟨z, rfl⟩)
    by_cases hz : z = z₀
    · subst hz
      have hsum := sum_pointStabilizationDomain hα hαcover hβ hβcover
      rw [← add_sum_erase _ _ (mem_univ z), add_eq_zero_iff_eq_neg] at hsum
      rw [SetLike.mem_coe, hsum, neg_mem_iff]
      exact Submodule.sum_mem _ fun y hy => Submodule.subset_span ⟨⟨y, ne_of_mem_erase hy⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩
  have hfin := finrank_span_eq_card (linearIndependent_pointStabilizationDomain hα hconn z₀)
  rw [← hspan, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hfin
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact hfin

/-- **The point-stabilization domains span the periodic domains when these have rank at most
`b - 1`.** Suppose that every component of `Σ - α` and every component of `Σ - β` contains at most
one basepoint, that the surface is connected, and that the periodic domains form a lattice of rank
at most `b - 1`, where `b` is the number of basepoints. Then they are exactly the combinations of
the point-stabilization domains. No covering condition is assumed, but this is not a more general
setting than a balanced diagram: with connectedness, the rank bound forces every component of
`Σ - α` and of `Σ - β` to contain a basepoint. -/
theorem closure_range_pointStabilizationDomain_eq_periodicDomains_of_finrank_le
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r')
    (h : Module.finrank ℤ H.periodicDomains ≤ Fintype.card Basepoint - 1) :
    AddSubgroup.closure (Set.range H.pointStabilizationDomain) = H.periodicDomains := by
  classical
  refine le_antisymm
    (closure_range_pointStabilizationDomain_le_periodicDomains hα hβ) fun P hP => ?_
  have := H.finite_region
  -- The span `Q` of the point-stabilization domains, as a submodule of the periodic domains `N`.
  set N := H.periodicDomains.toIntSubmodule
  set Q := Submodule.span ℤ (Set.range H.pointStabilizationDomain) with hQdef
  have hQN : Q ≤ N := fun x hx =>
    closure_range_pointStabilizationDomain_le_periodicDomains hα hβ <| by
      rw [← Submodule.span_int_eq_addSubgroupClosure]
      exact hx
  -- Those of all basepoints but one are linearly independent, so `Q` has rank at least `b - 1`.
  have hcard : Fintype.card Basepoint - 1 ≤ Module.finrank ℤ Q := by
    rcases isEmpty_or_nonempty Basepoint with hB | ⟨⟨z₀⟩⟩
    · simp
    have hfin := finrank_span_eq_card (linearIndependent_pointStabilizationDomain hα hconn z₀)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hfin
    rw [← hfin, hQdef]
    exact Submodule.finrank_mono <| Submodule.span_mono <|
      Set.range_subset_iff.mpr fun z => ⟨z, rfl⟩
  -- By rank-nullity over `ℤ`, the quotient `N ⧸ Q` has rank zero, so it is torsion.
  have htors : Module.IsTorsion ℤ (N ⧸ Q.comap N.subtype) := by
    refine Module.finrank_eq_zero_iff_isTorsion.mp ?_
    have := (Q.comap N.subtype).finrank_quotient_add_finrank
    rw [(Submodule.comapSubtypeEquivOfLe hQN).finrank_eq,
      show Module.finrank ℤ N = Module.finrank ℤ H.periodicDomains from
        H.periodicDomains.toIntSubmoduleEquiv.finrank_eq] at this
    omega
  obtain ⟨⟨c, hc⟩, hcP⟩ := @htors (Submodule.Quotient.mk ⟨P, hP⟩)
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap] at hcP
  refine mem_closure_range_pointStabilizationDomain_of_smul_mem hα hβ
    (nonZeroDivisors.ne_zero hc) ?_
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
  exact hcP

/-- **The point-stabilization domains span the periodic domains exactly when these have rank
`b - 1`.** In a balanced diagram on a connected surface with `b` basepoints, the periodic domains
are exactly the combinations of the point-stabilization domains when they form a lattice of rank
at most `b - 1`. This is the combinatorial form of the statement that the periodic domains, which
represent `H₂(Y; ℤ) ⊕ ℤ^(b - 1)`, reduce to the classes of the `S¹ × S²` summands of `Y_b` exactly
when the free group `H₂(Y; ℤ)` vanishes. -/
theorem closure_range_pointStabilizationDomain_eq_periodicDomains_iff
    (hα : ∀ z z', H.SameAlphaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hαcover : ∀ r, ∃ z, H.SameAlphaComponent r (H.basepoint z))
    (hβ : ∀ z z', H.SameBetaComponent (H.basepoint z) (H.basepoint z') → z = z')
    (hβcover : ∀ r, ∃ z, H.SameBetaComponent r (H.basepoint z))
    (hconn : ∀ D : Region → ℤ, H.alphaBoundary D = 0 → H.betaBoundary D = 0 → ∀ r r', D r = D r') :
    AddSubgroup.closure (Set.range H.pointStabilizationDomain) = H.periodicDomains ↔
      Module.finrank ℤ H.periodicDomains ≤ Fintype.card Basepoint - 1 :=
  ⟨fun h => h ▸ (finrank_closure_range_pointStabilizationDomain hα hαcover hβ hβcover hconn).le,
    closure_range_pointStabilizationDomain_eq_periodicDomains_of_finrank_le hα hβ hconn⟩

end HeegaardRegionSystem

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DeRham.DisjointUnion

/-!
# The Poincaré pairing on a disjoint union of open sets

Let `s i` be pairwise disjoint open subsets of an oriented boundaryless manifold `M` of
dimension `k + l`, and let `W = ⨆ i, s i`. This file shows that Poincaré duality passes from the
`s i` to `W`: if the Poincaré pairing `H^k_dR(s i) → (H^l_c(s i))^*` (`TauCeti.poincarePairing`) is
injective, surjective or bijective for every `i`, then so is the pairing of `W`
(`TauCeti.injective_poincarePairing_iSup_of_pairwise_disjoint`,
`TauCeti.surjective_poincarePairing_iSup_of_pairwise_disjoint`,
`TauCeti.bijective_poincarePairing_iSup_of_pairwise_disjoint`). The index set is arbitrary.

The two cohomologies decompose dually over the `s i`.

* **De Rham cohomology is a product.** Restriction identifies `H^k_dR(W)` with
  `∏ i, H^k_dR(s i)` (`TauCeti.deRhamCohomology.bijective_pi_map_inclusion_iSup`).
* **Compactly supported cohomology is spanned by the pieces.** Every class of `H^l_c(W)` is a
  finite sum of classes extended by zero from the `s i`
  (`TauCeti.compactlySupportedDeRhamCohomology.exists_sum_extendByZero_of_pairwise_disjoint`).

The pairing intertwines restriction with extension by zero,
`⟨x, ext y⟩_W = ⟨x|_{s i}, y⟩_{s i}` (`TauCeti.poincarePairing_extendByZero`). So a class `x` on
`W` pairing to zero with everything restricts to classes pairing to zero with everything. For a
linear form `f` on `H^l_c(W)`, classes `x i` on the `s i` with `⟨x i, ·⟩ = f ∘ ext` glue to a class
`x` on `W`, and `⟨x, ·⟩ = f` because the extended classes span `H^l_c(W)`.

Together with the Mayer–Vietoris step `TauCeti.bijective_poincarePairing_sup`, this is the
disjoint-union hypothesis of Mayer–Vietoris induction over open sets
(`TauCeti.mayerVietoris_induction_extChartAt`), which reduces Poincaré duality on a manifold to
its case of convex chart domains. Closure under countable disjoint unions cannot be replaced by
closure under finite unions there, because cohomology does not commute with increasing unions.

## Main results

* `TauCeti.injective_poincarePairing_iSup_of_pairwise_disjoint`,
  `TauCeti.surjective_poincarePairing_iSup_of_pairwise_disjoint`: injectivity and surjectivity of
  the Poincaré pairing pass to unions of pairwise disjoint open sets.
* `TauCeti.bijective_poincarePairing_iSup_of_pairwise_disjoint`: Poincaré duality passes to unions
  of pairwise disjoint open sets.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Problems 18-6 to 18-8 (Poincaré duality by Mayer–Vietoris induction).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5 (the direct sum
  and direct product of the two cohomologies of a disjoint union, and Poincaré duality).
-/

public section

noncomputable section

open Function TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {ι : Type*} {s : ι → Opens M}

section Pairing

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] {k l : ℕ}
  [∀ i, SigmaCompactSpace (s i)] [SigmaCompactSpace (⨆ i, s i : Opens M)]

/-- **Injectivity of the Poincaré pairing passes to disjoint unions.** For pairwise disjoint open
subsets `s i` of an oriented boundaryless manifold of dimension `k + l`, if the Poincaré pairing
`H^k_dR(s i) → (H^l_c(s i))^*` is injective for every `i`, so is the pairing of `⨆ i, s i`, for the
orientations restricted from `M`. -/
theorem injective_poincarePairing_iSup_of_pairwise_disjoint
    (o : Manifold.Orientation I M (Fin (k + l))) (hs : Pairwise (Disjoint on s))
    (h : ∀ i, Injective (poincarePairing I (s i) (o.restrict (s i)))) :
    Injective (poincarePairing I (⨆ i, s i : Opens M) (o.restrict (⨆ i, s i))) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦
    (deRhamCohomology.bijective_pi_map_inclusion_iSup hs k).injective ?_
  rw [map_zero]
  refine funext fun i ↦ h i (LinearMap.ext fun y ↦ ?_)
  -- The restriction of `x` to `s i` pairs with `y` as `x` pairs with the extension of `y`.
  rw [LinearMap.pi_apply, ← poincarePairing_extendByZero o (le_iSup s i), hx, Pi.zero_apply,
    map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **Surjectivity of the Poincaré pairing passes to disjoint unions.** For pairwise disjoint open
subsets `s i` of an oriented boundaryless manifold of dimension `k + l`, if the Poincaré pairing
`H^k_dR(s i) → (H^l_c(s i))^*` is surjective for every `i`, so is the pairing of `⨆ i, s i`, for
the orientations restricted from `M`. -/
theorem surjective_poincarePairing_iSup_of_pairwise_disjoint
    (o : Manifold.Orientation I M (Fin (k + l))) (hs : Pairwise (Disjoint on s))
    (h : ∀ i, Surjective (poincarePairing I (s i) (o.restrict (s i)))) :
    Surjective (poincarePairing I (⨆ i, s i : Opens M) (o.restrict (⨆ i, s i))) := by
  intro f
  -- On each `s i`, the linear form `f ∘ ext` is the pairing with some class `x i`; glue them.
  choose x hx using fun i ↦ h i (f ∘ₗ compactlySupportedDeRhamCohomology.extendByZero
    (le_iSup s i) l)
  obtain ⟨z, hz⟩ := (deRhamCohomology.bijective_pi_map_inclusion_iSup hs k).surjective x
  refine ⟨z, LinearMap.ext fun c ↦ ?_⟩
  obtain ⟨t, d, rfl⟩ :=
    compactlySupportedDeRhamCohomology.exists_sum_extendByZero_of_pairwise_disjoint hs c
  simp only [map_sum, poincarePairing_extendByZero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.pi_apply (fun i ↦ deRhamCohomology.map (I := I) (I' := I)
    (Opens.inclusion (le_iSup s i)) (contMDiff_inclusion _) k) z i, hz, hx, LinearMap.comp_apply]

/-- **Poincaré duality passes to disjoint unions.** For pairwise disjoint open subsets `s i` of an
oriented boundaryless manifold of dimension `k + l`, if the Poincaré pairing
`H^k_dR(s i) → (H^l_c(s i))^*` is bijective for every `i`, so is the pairing of `⨆ i, s i`, for the
orientations restricted from `M`. -/
theorem bijective_poincarePairing_iSup_of_pairwise_disjoint
    (o : Manifold.Orientation I M (Fin (k + l))) (hs : Pairwise (Disjoint on s))
    (h : ∀ i, Bijective (poincarePairing I (s i) (o.restrict (s i)))) :
    Bijective (poincarePairing I (⨆ i, s i : Opens M) (o.restrict (⨆ i, s i))) :=
  ⟨injective_poincarePairing_iSup_of_pairwise_disjoint o hs fun i ↦ (h i).1,
    surjective_poincarePairing_iSup_of_pairwise_disjoint o hs fun i ↦ (h i).2⟩

end Pairing

end TauCeti

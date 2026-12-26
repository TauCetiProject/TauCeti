/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Prism
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic

/-!
# Chains over a deformation of the base of a Hurewicz fibration

Let `p : E → B` be a Hurewicz fibration, and let a deformation `Φ` of `B`, starting at the identity,
carry subsets `S` and `A` into themselves at every time, and `S` into `A` at time `1`. Then the
chains of `E` over `S` have no homology relative to the chains over `A`: a chain `x` over `S` whose
boundary lies over `A` is the boundary of a chain over `S`, up to a chain over `A`
(`TauCeti.IsHurewiczFibration.exists_sub_differential_mem_cubicalChainModuleSupportedIn`).

The deformation lifts to a homotopy `G` of `E` starting at the identity. Its prism `P`
(`TauCeti.cubicalChainModulePrism`) satisfies `∂ P x + P ∂ x = G₁ x - x`, where `G₁ x` and `P ∂ x`
lie over `A`, and `P x` lies over `S`, since the prism of a cube over a subset lies over every
subset swept out by the homotopy
(`TauCeti.cubicalChainModulePrism_mem_cubicalChainModuleSupportedIn`).

The homology form of this statement, for a Serre fibration and a deformation of `S` relative to
`A`, is `TauCeti.TopCat.isZero_singularHomology_preimage_of_homotopyRel`. The form on elements
proved here is the one used to compare filtered complexes with
`TauCeti.exists_differential_sub_mem_and_add_sub_mem_of_le`.

## Main results

* `TauCeti.cubicalChainModulePrism_mem_cubicalChainModuleSupportedIn`: the support of a prism.
* `TauCeti.IsHurewiczFibration.exists_sub_differential_mem_cubicalChainModuleSupportedIn`: the
  chains over `S` are acyclic relative to the chains over `A`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
-/

public section

open Set unitInterval

namespace TauCeti

universe u v

/-- **The support of a prism.** If a homotopy `H` sends `S` into `T` at every time, its prism
sends the chains supported in `S` to chains supported in `T`. -/
theorem cubicalChainModulePrism_mem_cubicalChainModuleSupportedIn {Y Y' : Type u}
    [TopologicalSpace Y] [TopologicalSpace Y'] {G R : Type*} [CommRing R] {f g : C(Y, Y')}
    (H : f.Homotopy g) {S : Set Y} {T : Set Y'} (hH : ∀ t, ∀ y ∈ S, H (t, y) ∈ T)
    {x : cubicalChainModule Y G R} (hx : x ∈ cubicalChainModuleSupportedIn G R S) :
    cubicalChainModulePrism R H x ∈ cubicalChainModuleSupportedIn G R T := by
  rw [cubicalChainModuleSupportedIn_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, c, hc, rfl⟩ := hx
    rw [cubicalChainModulePrism_lof, NormalizedCubicalChain.prism_ofCube, map_neg]
    refine neg_mem (cubicalChainModuleLof_ofCube_mem_cubicalChainModuleSupportedIn ?_)
    rintro _ ⟨t, rfl⟩
    rw [SingularCube.prism_apply]
    exact hH _ _ (hc (mem_range_self _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- **The chains of a Hurewicz fibration over a deformation are relatively acyclic.** Let
`p : E → B` be a Hurewicz fibration and `Φ` a deformation of `B` starting at the identity, which
carries `S` and `A` into themselves at every time and `S` into `A` at time `1`. Then every
chain `x` of `E` over `S` whose boundary lies over `A` differs from the boundary of a chain over
`S` by a chain over `A`. -/
theorem IsHurewiczFibration.exists_sub_differential_mem_cubicalChainModuleSupportedIn
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsHurewiczFibration.{u} p) {S A : Set B} (Φ : C(I × B, B)) (hΦ₀ : ∀ b, Φ (0, b) = b)
    (hΦS : ∀ t, ∀ b ∈ S, Φ (t, b) ∈ S) (hΦA : ∀ t, ∀ b ∈ A, Φ (t, b) ∈ A)
    (hΦ₁ : ∀ b ∈ S, Φ (1, b) ∈ A) {G R : Type*} [CommRing R] {x : cubicalChainModule E G R}
    (hx : x ∈ cubicalChainModuleSupportedIn G R (p ⁻¹' S))
    (hdx : cubicalChainModuleDifferential E G R x ∈ cubicalChainModuleSupportedIn G R (p ⁻¹' A)) :
    ∃ y ∈ cubicalChainModuleSupportedIn G R (p ⁻¹' S),
      x - cubicalChainModuleDifferential E G R y ∈
        cubicalChainModuleSupportedIn G R (p ⁻¹' A) := by
  -- Lift the deformation to a homotopy of `E` starting at the identity.
  obtain ⟨L, hL, hL₀⟩ := hp.hasHomotopyLiftingProperty E (.id E)
    (Φ.comp (.prodMap (.id I) ⟨p, hp.continuous⟩)) fun e ↦ hΦ₀ (p e)
  have hpL (t : I) (e : E) : p (L (t, e)) = Φ (t, p e) := congrFun hL (t, e)
  let H : (ContinuousMap.id E).Homotopy (L.comp ((ContinuousMap.const E 1).prodMk (.id E))) :=
    { toContinuousMap := L, map_zero_left := hL₀, map_one_left := fun _ ↦ rfl }
  have hH (t : I) (e : E) : p (H (t, e)) = Φ (t, p e) := hpL t e
  -- The prism of `x` bounds `L₁ x - x` up to the prism of `∂ x`.
  have h := cubicalChainModuleDifferential_prism_add_prism_differential H x
  rw [cubicalChainModuleLinearMap_id, LinearMap.id_apply] at h
  refine ⟨-cubicalChainModulePrism R H x, neg_mem
    (cubicalChainModulePrism_mem_cubicalChainModuleSupportedIn H (fun t e he ↦ ?_) hx), ?_⟩
  · rw [mem_preimage, hH]
    exact hΦS t _ he
  · rw [map_neg, sub_neg_eq_add, show x + cubicalChainModuleDifferential E G R
        (cubicalChainModulePrism R H x) = cubicalChainModuleLinearMap R
          (L.comp ((ContinuousMap.const E 1).prodMk (.id E))) x -
            cubicalChainModulePrism R H (cubicalChainModuleDifferential E G R x) by
      rw [eq_sub_iff_add_eq, add_assoc, h, add_sub_cancel]]
    refine sub_mem (cubicalChainModuleLinearMap_mem_cubicalChainModuleSupportedIn
      (fun e he ↦ ?_) hx) (cubicalChainModulePrism_mem_cubicalChainModuleSupportedIn H
        (fun t e he ↦ ?_) hdx)
    · exact mem_preimage.2 ((hpL 1 e).symm ▸ hΦ₁ _ he)
    · rw [mem_preimage, hH]
      exact hΦA t _ he

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove

/-!
# Points of the closed alcove are minimal in their affine Weyl orbits

Let `P` be a finite crystallographic root pairing over a linearly ordered commutative ring, with
affine Weyl group `W_aff` acting on the coweight space `N`, and let `x ∈ N` be a point at which
every root takes a value between `-1` and `1`. For the points of the closed fundamental alcove this
holds. This file proves that `x` is minimal in its orbit in two senses. For the canonical form
`( , )` of `P`, `(x, x) ≤ (f x, f x)` for every `f ∈ W_aff`. If `f x` is dominant for a base `b` and
`x - f x` is a nonnegative combination of the simple coroots, then `f x = x`. The root pairing need
not be irreducible, reduced or semisimple.

The first statement follows from the inequality `|2 (t, x)| ≤ (t, t)` for `t` in the coroot lattice
(`RootPairing.abs_two_mul_corootForm_le`), as `f` is an element of the Weyl group followed by the
translation by such a `t`.

## Main results

* `RootPairing.corootForm_le_corootForm_apply_of_mem_affineWeylGroup`: `(x, x) ≤ (f x, f x)`.
* `RootPairing.Base.eq_of_mem_affineWeylGroup_of_sub_mem_hull`: no other dominant point of
  the orbit of `x` is below `x` in the order by the cone of the simple coroots.
* `RootPairing.eq_of_mem_affineWeylGroup_of_mem_closedFundamentalAlcove`: the case of a point `x` of
  the closed fundamental alcove of an irreducible reduced crystallographic root pairing.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.6.
-/

public section

open Set Submodule

namespace RootPairing

variable {ι K M N : Type*} [Fintype ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)

variable [P.IsCrystallographic]

omit [LinearOrder K] [IsStrictOrderedRing K] [P.IsCrystallographic] in
/-- The coroot form is invariant under the Weyl group, acting through the coreflections. -/
private theorem corootForm_apply_apply_of_mem_closure_range_coreflection {g : N ≃ₗ[K] N}
    (hg : g ∈ Subgroup.closure (range P.coreflection)) (x y : N) :
    P.CorootForm (g x) (g y) = P.CorootForm x y := by
  induction hg using Subgroup.closure_induction'' generalizing x y with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact P.flip.rootForm_reflection_reflection_apply i x y
  | inv_mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    rw [coreflection_inv]
    exact P.flip.rootForm_reflection_reflection_apply i x y
  | one => rfl
  | mul g h _ _ hg hh => rw [mul_apply_eq_comp, mul_apply_eq_comp, hg, hh]

/-- **A point at which every root is at most `1` in absolute value has minimal norm in its orbit
under the affine Weyl group**, for the canonical form. -/
theorem corootForm_le_corootForm_apply_of_mem_affineWeylGroup {f : N ≃ᵃ[K] N}
    (hf : f ∈ P.affineWeylGroup) {x : N} (hx : ∀ i, |P.root' i x| ≤ 1) :
    P.CorootForm x x ≤ P.CorootForm (f x) (f x) := by
  obtain ⟨hl, h0⟩ := P.mem_affineWeylGroup_iff.mp hf
  have hroot (i : ι) : |P.root' i (f.linear x)| ≤ 1 := by
    obtain ⟨j, hj⟩ := P.exists_root'_apply_eq_of_mem_closure_range_coreflection hl i
    rw [hj]
    exact hx j
  have key := (abs_le.mp (P.abs_two_mul_corootForm_le hroot h0)).1
  rw [AffineEquiv.apply_eq_linear_add f x]
  simp only [map_add, LinearMap.add_apply]
  rw [P.corootForm_apply_apply_of_mem_closure_range_coreflection hl,
    P.corootForm_comm (f.linear x) (f 0)]
  linarith

omit [Fintype ι] in
/-- **If every root is at most `1` in absolute value at `x`, no other dominant point of the orbit of
`x` under the affine Weyl group is below `x`**: if `f x` is dominant and `x - f x` is a nonnegative
combination of the simple coroots, then `f x = x`. The bound on the roots
cannot be dropped: in rank one the reflection of the point with `⟨α, x⟩ = 3` in the wall
`⟨α, x⟩ = 2` has `⟨α, f x⟩ = 1`. -/
theorem Base.eq_of_mem_affineWeylGroup_of_sub_mem_hull [Finite ι] (b : P.Base)
    {f : N ≃ᵃ[K] N} (hf : f ∈ P.affineWeylGroup) {x : N} (hx : ∀ i, |P.root' i x| ≤ 1)
    (hdom : ∀ i ∈ b.support, 0 ≤ P.root' i (f x))
    (hle : x - f x ∈ PointedCone.hull K (P.coroot '' (b.support : Set ι))) : f x = x := by
  have := Fintype.ofFinite ι
  -- `(u, f x) ≥ 0` for `u = x - f x`, so `(x, x) = (f x, f x) + 2 (u, f x) + (u, u)` and
  -- `(x, x) ≤ (f x, f x)` give `(u, u) = 0`.
  have hpos : ∀ u ∈ PointedCone.hull K (P.coroot '' (b.support : Set ι)),
      0 ≤ P.CorootForm u (f x) := fun u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨i, hi, rfl⟩ := hc
      linarith [P.two_mul_corootForm_coroot_apply i (f x),
        mul_nonneg (P.zero_le_corootForm (P.coroot i)) (hdom i hi)]
    | zero => simp
    | add u v _ _ hu hv => simpa using add_nonneg hu hv
    | smul a u _ hu =>
      rw [← Nonneg.coe_smul, map_smul, LinearMap.smul_apply]
      exact mul_nonneg a.val_nonneg hu
  have h1 := P.corootForm_le_corootForm_apply_of_mem_affineWeylGroup hf hx
  have h2 := hpos _ hle
  have h3 := P.corootForm_comm x (f x)
  have h4 : P.CorootForm (x - f x) (x - f x) = 0 := by
    refine le_antisymm ?_ (P.zero_le_corootForm _)
    simp only [map_sub, LinearMap.sub_apply] at h2 ⊢
    linarith
  exact (sub_eq_zero.mp (P.flip.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
    (P.flip.sub_mem_rootSpan_of_rootConeLE b.flip
      ((P.flip.rootConeLE_iff_sub_mem_hull b.flip).mpr hle)) h4)).symm

omit [Fintype ι] in
/-- **A point `x` of the closed fundamental alcove is minimal among the dominant points of its orbit
under the affine Weyl group**, for an irreducible reduced crystallographic root pairing: if `f x` is
dominant and `x - f x` is a nonnegative combination of the simple coroots, then `f x = x`. -/
theorem eq_of_mem_affineWeylGroup_of_mem_closedFundamentalAlcove [Finite ι] [Nonempty ι]
    [P.IsReduced] [P.IsIrreducible] {b : P.Base} {f : N ≃ᵃ[K] N} (hf : f ∈ P.affineWeylGroup)
    {x : N} (hx : x ∈ closedFundamentalAlcove P b) (hdom : ∀ i ∈ b.support, 0 ≤ P.root' i (f x))
    (hle : x - f x ∈ PointedCone.hull K (P.coroot '' (b.support : Set ι))) : f x = x :=
  Base.eq_of_mem_affineWeylGroup_of_sub_mem_hull P b hf
    (abs_root'_le_one_of_mem_closedFundamentalAlcove hx) hdom hle

end RootPairing

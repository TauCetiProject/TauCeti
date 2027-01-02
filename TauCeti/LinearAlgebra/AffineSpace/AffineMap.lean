/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Basis.Submodule

/-!
# Affine maps and line maps

Affine-map uniqueness, computations, left inverses, affine coordinates on a translate of a
subspace of `σ → K`, and affine-subspace avoidance for `AffineMap.lineMap`.

## Main results

* `AffineMap.ext_of_ne`: affine maps from a division ring that agree at two distinct points are
  equal.
* `AffineMap.apply_eq_linear_add_apply_zero`: an affine map is its linear part plus its value at
  `0`.
* `AffineMap.map_add_eq_add_linear`: `f (x + v) = f x + f₀ v`, for `f₀` the linear part of `f`.
* `AffineMap.map_add_smul`: `f (x + t • v) = f x + t • f₀ v`, for `f₀` the linear part of `f`.
* `AffineMap.mem_affineSpan_pair_lineMap`: for `t ≠ 0`, `w` lies on the line through `v` and
  `lineMap v w t`.
* `AffineMap.notMem_affineSpan_of_apply_ne`: a point at which an affine map differs from its
  constant value on a set lies outside the affine span of the set.
* `AffineMap.map_sum_smul_of_sum_eq_one`: an affine map preserves weighted sums of total weight `1`.
* `AffineMap.exists_apply_eq_add_inv_smul_iterate_sub`: an affine map `f` translates some point by
  the average displacement `n⁻¹ • (f^[n] x - x)` of an orbit, if `n` is invertible in the base
  field. In particular (`AffineMap.exists_isFixedPt_of_isPeriodicPt`), an affine map with a periodic
  point whose period is invertible in the base field has a fixed point.
* `AffineMap.eq_iff_linear_eq_and_exists_apply_eq_add`: if the `n`-th iterate of an affine map is
  the translation by `n • v`, with `n` invertible in the base field, then `v` is the only vector
  fixed by the linear part by which the map translates some point.
* `AffineMap.apply_eq_add_mul_sub`: an affine function on the line is
  `s ↦ f 0 + s * (f 1 - f 0)`.
* `AffineMap.apply_apply_eq_self_of_apply_eq_sub_smul`: an affine map `x ↦ x - ℓ x • v` with
  `ℓ.linear v = 2`, such as an affine reflection, is an involution.
* `AffineMap.ne_const_zero_of_linear_eq_two`: when `2 ≠ 0`, an affine functional `ℓ` with
  `ℓ.linear v = 2` is not the zero functional.
* `AffineMap.lineMap_vsub_lineMap_eq_vsub_add_smul_sub_smul`: the difference of points on two
  segments, at independent parameters, in terms of the endpoints.
* `AffineMap.exists_leftInvOn_of_injOn`: over a division ring, an affine map injective on an
  affine subspace has an affine left inverse there.
* `Submodule.exists_affineMap_coordinates`: affine coordinates `A : Kᵉ → (σ → K)` on `u + U`,
  with an affine left inverse `B`, in which the functionals vanishing on `U` are constant along
  `A` and describe the coordinates of `z - A (B z)`.

The affine-subspace avoidance lemmas are adapted from `Mei/Geometry/Affine/Generic.lean`
at commit `7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).
Source: https://github.com/yuma-mizuno-lean/Mei/blob/7f1e4c7714fb020473694755ad8748c8f15d0e7f/Mei/Geometry/Affine/Generic.lean
-/

public section

namespace AffineMap

/-- Affine maps from a division ring that agree at two distinct points are equal. -/
theorem ext_of_ne {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] {f g : k →ᵃ[k] P} {a b : k} (hab : a ≠ b) (ha : f a = g a)
    (hb : f b = g b) : f = g := by
  ext c
  have hc : c = lineMap a b ((c - a) / (b - a)) := by
    rw [lineMap_apply_ring', div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
    exact (sub_add_cancel c a).symm
  rw [hc, f.apply_lineMap, g.apply_lineMap, ha, hb]

/-- An affine map on a module is its linear part plus its value at `0`. -/
theorem apply_eq_linear_add_apply_zero {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ᵃ[k] W) (x : V) : f x = f.linear x + f 0 := by
  simpa using congrFun f.decomp x

/-- An affine map between modules sends `x + v` to `f x + f₀ v`, for `f₀` its linear part. This is
`AffineMap.map_vadd` for modules. -/
theorem map_add_eq_add_linear {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ᵃ[k] W) (x v : V) : f (x + v) = f x + f.linear v := by
  rw [add_comm, ← vadd_eq_add, f.map_vadd, vadd_eq_add, add_comm]

/-- An affine map between modules sends `x + t • v` to `f x + t • f₀ v`, for `f₀` its linear
part. -/
theorem map_add_smul {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ᵃ[k] W) (x : V) (t : k) (v : V) :
    f (x + t • v) = f x + t • f.linear v := by
  rw [map_add_eq_add_linear, map_smul]

/-- An affine map between modules preserves the weighted sums `∑ i ∈ s, w i • p i` of total
weight `1`. -/
theorem map_sum_smul_of_sum_eq_one {k V W ι : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ᵃ[k] W) (s : Finset ι) {w : ι → k} (p : ι → V)
    (hw : ∑ i ∈ s, w i = 1) : f (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i • f (p i) := by
  have hf := s.map_affineCombination p w hw f
  rwa [s.affineCombination_eq_linear_combination _ _ hw,
    s.affineCombination_eq_linear_combination _ _ hw] at hf

/-- An affine map translates some point `y` by the average displacement of an orbit:
`f y = y + n⁻¹ • (f^[n] x - x)`, if `n` is invertible in the base field. -/
theorem exists_apply_eq_add_inv_smul_iterate_sub {k V : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] (f : V →ᵃ[k] V) {n : ℕ} (hn : (n : k) ≠ 0) (x : V) :
    ∃ y, f y = y + (n : k)⁻¹ • (f^[n] x - x) := by
  have h : f (birkhoffAverage k f _root_.id n x) = birkhoffAverage k f _root_.id n (f x) := by
    simp only [birkhoffAverage, birkhoffSum, Finset.smul_sum, id_eq]
    rw [f.map_sum_smul_of_sum_eq_one _ _ (by simp [hn])]
    simp_rw [← Function.iterate_succ_apply' f, Function.iterate_succ_apply]
  refine ⟨birkhoffAverage k f _root_.id n x, ?_⟩
  rw [h, ← sub_eq_iff_eq_add', birkhoffAverage_apply_sub_birkhoffAverage, id_eq, id_eq]

/-- **An affine map with a periodic point has a fixed point**, if the period is invertible in the
base field. -/
theorem exists_isFixedPt_of_isPeriodicPt {k V : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] {f : V →ᵃ[k] V} {n : ℕ} {x : V} (hx : Function.IsPeriodicPt f n x)
    (hn : (n : k) ≠ 0) : ∃ y, Function.IsFixedPt f y := by
  obtain ⟨y, hy⟩ := f.exists_apply_eq_add_inv_smul_iterate_sub hn x
  exact ⟨y, by rwa [hx.eq, sub_self, smul_zero, add_zero] at hy⟩

/-- **The translation along the axis.** Let the `n`-th iterate of the affine map `f` be the
translation by `n • v`, with `n` invertible in the base field. Then `v` is the only vector `w` fixed
by the linear part of `f` such that `f` translates some point by `w`. -/
theorem eq_iff_linear_eq_and_exists_apply_eq_add {k V : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] {f : V →ᵃ[k] V} {n : ℕ} (hn : (n : k) ≠ 0) {v w : V}
    (hf : ∀ x, f^[n] x = x + (n : k) • v) :
    v = w ↔ f.linear w = w ∧ ∃ x, f x = x + w := by
  constructor
  · rintro rfl
    constructor
    · -- Compute `f (f^[n] 0) = f^[n] (f 0)` in two ways.
      have h : f (f^[n] 0) = f^[n] (f 0) := Function.Commute.self_iterate f n 0
      rw [hf, hf, f.map_add_smul] at h
      exact smul_right_injective _ hn (add_left_cancel h)
    · obtain ⟨y, hy⟩ := f.exists_apply_eq_add_inv_smul_iterate_sub hn 0
      exact ⟨y, by rwa [hf, add_sub_cancel_left, inv_smul_smul₀ hn] at hy⟩
  · rintro ⟨hw, x, hx⟩
    have h (m : ℕ) : f^[m] x = x + (m : k) • w := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, f.map_add_smul, hx, hw, Nat.cast_succ, add_smul,
          one_smul, add_right_comm, add_assoc]
    exact smul_right_injective _ hn (add_left_cancel ((hf x).symm.trans (h n)))

/-- An affine map `x ↦ x - ℓ x • v` with `ℓ.linear v = 2`, such as an affine reflection with
equation `ℓ`, is an involution. -/
theorem apply_apply_eq_self_of_apply_eq_sub_smul {k V : Type*} [Ring k] [AddCommGroup V]
    [Module k V] {ℓ : V →ᵃ[k] k} {v : V} (hv : ℓ.linear v = 2) {g : V →ᵃ[k] V}
    (hg : ∀ x, g x = x - ℓ x • v) (x : V) : g (g x) = x := by
  have h : ℓ (g x) = -ℓ x := by
    rw [hg, ℓ.apply_eq_linear_add_apply_zero, map_sub, map_smul, hv,
      ℓ.apply_eq_linear_add_apply_zero x, smul_eq_mul]
    noncomm_ring
  rw [hg (g x), h, hg x, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- When `2 ≠ 0`, an affine functional `ℓ` with `ℓ.linear v = 2`, such as the equation of an
affine reflection, is not the zero functional. -/
theorem ne_const_zero_of_linear_eq_two {k V : Type*} [Ring k] [NeZero (2 : k)] [AddCommGroup V]
    [Module k V] {ℓ : V →ᵃ[k] k} {v : V} (hv : ℓ.linear v = 2) : ℓ ≠ const k V 0 := by
  rintro rfl
  rw [const_linear, LinearMap.zero_apply] at hv
  exact two_ne_zero hv.symm

/-- An affine function on the line is determined by its values at `0` and `1`. -/
theorem apply_eq_add_mul_sub {k : Type*} [CommRing k] (f : k →ᵃ[k] k) (s : k) :
    f s = f 0 + s * (f 1 - f 0) := by
  have h := f.apply_lineMap (0 : k) 1 s
  rw [lineMap_apply_ring', lineMap_apply_ring'] at h
  simp only [sub_zero, mul_one, add_zero] at h
  rw [h]
  ring

/-- The difference of a point at parameter `s` on the segment `p₀ p₁` and a point at parameter
`t` on the segment `q₀ q₁`. Unlike `AffineMap.lineMap_vsub_lineMap`, the two parameters may
differ. -/
theorem lineMap_vsub_lineMap_eq_vsub_add_smul_sub_smul {k V P : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] (p₀ p₁ q₀ q₁ : P) (s t : k) :
    lineMap p₀ p₁ s -ᵥ lineMap q₀ q₁ t = (p₀ -ᵥ q₀) + s • (p₁ -ᵥ p₀) - t • (q₁ -ᵥ q₀) := by
  rw [lineMap_apply, lineMap_apply, vadd_vsub_vadd_comm]
  abel

/-- Over a division ring, an affine map which is injective on an affine subspace `S` has an affine
left inverse on `S`. For a continuous affine left inverse on the affine span of a set where the
original map is injective and has affinely independent image, with the original map's target a
finite-dimensional normed space, see `AffineMap.exists_leftInvOn_affineSpan`. -/
theorem exists_leftInvOn_of_injOn {k V₁ P₁ V₂ P₂ : Type*} [DivisionRing k] [AddCommGroup V₁]
    [Module k V₁] [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    (f : P₁ →ᵃ[k] P₂) {S : AffineSubspace k P₁} (hf : Set.InjOn f S) :
    ∃ g : P₂ →ᵃ[k] P₁, Set.LeftInvOn g f S := by
  obtain hS | ⟨p₀, hp₀⟩ := (S : Set P₁).eq_empty_or_nonempty
  · obtain ⟨p⟩ := ‹AddTorsor V₁ P₁›.nonempty
    exact ⟨const k P₂ p, fun x hx => absurd (hS ▸ hx) (Set.notMem_empty x)⟩
  have : Nonempty S := ⟨⟨p₀, hp₀⟩⟩
  -- Use `LinearMap.exists_leftInverse_of_injective` on the direction, then translate back.
  obtain ⟨g, hg⟩ := (f.linear.domRestrict S.direction).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ((f.comp S.subtype).linear_injective_iff.2 hf.injective))
  refine ⟨(AffineEquiv.vaddConst k p₀).toAffineMap.comp ((S.direction.subtype ∘ₗ g).toAffineMap.comp
    (AffineEquiv.vaddConst k (f p₀)).symm.toAffineMap), fun x hx => ?_⟩
  have key := LinearMap.congr_fun hg ⟨x -ᵥ p₀, S.vsub_mem_direction hx hp₀⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.domRestrict_apply,
    LinearMap.id_coe, id_eq] at key
  simp [← linear_apply_vsub, key]

/-- For `t ≠ 0`, the point `w` lies on the line through `v` and `lineMap v w t`. -/
theorem mem_affineSpan_pair_lineMap {k V P : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] {v w : P} {t : k} (ht : t ≠ 0) :
    w ∈ affineSpan k ({v, AffineMap.lineMap v w t} : Set P) := by
  simpa [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht, AffineMap.lineMap_apply_one] using
    AffineMap.lineMap_mem_affineSpan_pair (k := k) t⁻¹ v (AffineMap.lineMap v w t)

/-- A point at which an affine map takes a value other than its constant value `c` on a set `s`
does not lie in the affine span of `s`. -/
theorem notMem_affineSpan_of_apply_ne {k V₁ P₁ V₂ P₂ : Type*} [Ring k] [AddCommGroup V₁]
    [Module k V₁] [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂]
    {f : P₁ →ᵃ[k] P₂} {s : Set P₁} {c : P₂} {v : P₁} (hs : ∀ x ∈ s, f x = c) (hv : f v ≠ c) :
    v ∉ affineSpan k s := fun h =>
  hv (eqOn_affineSpan (g := AffineMap.const k P₁ c) (fun x hx => hs x hx) h)

end AffineMap

namespace Submodule

/-- **Affine coordinates on `u + U`.** For a finite-dimensional subspace `U` of `σ → K` of
dimension `e` and a point `u`, there are affine maps `A : Kᵉ → (σ → K)`, parametrizing `u + U`,
and `B : (σ → K) → Kᵉ` with `B ∘ A = id`, such that every `L ∈ U^⊥` is constant equal to `L(u)`
along `A`, and each coordinate of `z - A (B z)` is `L(z) - L(u)` for some `L ∈ U^⊥`. -/
theorem exists_affineMap_coordinates {K σ : Type*} [Field K] (U : Submodule K (σ → K))
    [Module.Finite K U] (u : σ → K) :
    ∃ (A : (Fin (Module.finrank K U) → K) →ᵃ[K] σ → K)
      (B : (σ → K) →ᵃ[K] Fin (Module.finrank K U) → K), B.comp A = AffineMap.id K _ ∧
      (∀ L ∈ U.dualAnnihilator, L.toAffineMap.comp A = AffineMap.const K _ (L u)) ∧
      ∀ j, ∃ L ∈ U.dualAnnihilator, (AffineMap.proj j : (σ → K) →ᵃ[K] K) -
        (AffineMap.proj j).comp (A.comp B) = L.toAffineMap - AffineMap.const K _ (L u) := by
  -- Coordinates `g : Kᵉ ≃ U`, a left inverse `π` of `g`, `A x = g x + u` and `B z = π (z - u)`.
  obtain ⟨g, π, hgU, hπ⟩ := U.exists_range_eq_and_comp_eq_id
  have hπg (x : Fin (Module.finrank K U) → K) : π (g x) = x := by
    rw [← LinearMap.comp_apply, hπ, LinearMap.id_apply]
  refine ⟨g.toAffineMap + AffineMap.const K _ u, π.toAffineMap - AffineMap.const K _ (π u),
    by ext x; simp [hπg], fun L hL ↦ ?_, fun j ↦ ?_⟩
  · ext x
    simp [(Submodule.mem_dualAnnihilator L).1 hL (g x) (hgU.le (LinearMap.mem_range_self g x))]
  · -- `Lⱼ = prⱼ ∘ (1 - g ∘ π)` vanishes on `U`.
    refine ⟨LinearMap.proj j ∘ₗ (LinearMap.id - g ∘ₗ π),
      (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 (hgU.ge hv)
      simp [hπg]
    · ext z
      simp
      ring

end Submodule

namespace AffineSubspace

open Set
open scoped Affine

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- Outside the span of an affine obstacle and an endpoint, every nonzero
parameter on the line from that endpoint avoids the obstacle. The endpoint
itself need not avoid the obstacle. -/
theorem lineMap_not_mem_of_not_mem_affineSpan_insert_of_ne_zero (S : AffineSubspace k P)
    {x z : P} (hz : z ∉ affineSpan k (insert x (S : Set P)))
    {t : k} (ht : t ≠ 0) : AffineMap.lineMap x z t ∉ S := by
  intro htS
  apply hz
  have hxspan : x ∈ affineSpan k (insert x (S : Set P)) :=
    subset_affineSpan k _ (mem_insert x _)
  have htspan : AffineMap.lineMap x z t ∈ affineSpan k (insert x (S : Set P)) :=
    subset_affineSpan k _ (mem_insert_of_mem x htS)
  simpa only [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht,
    AffineMap.lineMap_apply_one] using AffineMap.lineMap_mem t⁻¹ hxspan htspan

end AffineSubspace

namespace TauCeti

open Set
open scoped Affine

variable {k V P : Type*} [DivisionRing k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- A line avoids a set covered by affine subspaces if its starting point avoids the set
and its second point avoids the span of the starting point with each covering subspace. -/
theorem lineMap_notMem_of_subset_iUnion {ι : Type*} (S : ι → AffineSubspace k P)
    {E : Set P} (hE : E ⊆ ⋃ i, (S i : Set P)) {x z : P} (hx : x ∉ E)
    (hz : ∀ i, z ∉ affineSpan k (insert x (S i : Set P))) (t : k) :
    AffineMap.lineMap x z t ∉ E := by
  by_cases ht : t = 0
  · simpa only [ht, AffineMap.lineMap_apply_zero] using hx
  · intro htE
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hE htE)
    exact (S i).lineMap_not_mem_of_not_mem_affineSpan_insert_of_ne_zero (hz i) ht hi

end TauCeti

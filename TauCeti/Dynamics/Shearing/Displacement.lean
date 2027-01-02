/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.WordInterpolation
import TauCeti.GroupTheory.Coset.Constant
import TauCeti.Topology.Algebra.Group.Word.Length

/-!
# Displacements of nearby orbits on word balls

Let the coordinates `q` admit word interpolation on `B` and be constant on
left cosets `x * U`. Suppose `1 ∈ B` and the image of `W` under `q` is bounded.
Assume each `u * g` with `u ∈ B ^ (4 * R)` has a representative in `W` modulo `U`.
Then `exists_inner_oscillation` bounds the variation of `q` on a smaller word ball
about each displacement. This estimate allows every correction on the right by `U`.

For continuous `q`, connected `U` and an identity neighborhood `B` in `U`,
`forall_apply_mul_eq_of_tendsto_displacements` applies this estimate as the radii
tend to infinity. The coordinates are constant on the left `U`-orbit of each limit.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Basic Lemma 7.5.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace TauCeti.Shearing

variable {G J : Type*} [Group G] {U : Subgroup G} {B : Set U} {W : Set G}
  {q : G → J → ℝ} {c d : ℕ}

/-- Displacements between two orbits when the left parameter lies in `A`. -/
def displacements (A : Set U) (g : G) : Set G :=
  {b | ∃ u ∈ A, ∃ v : U, b = u.val * g * v.val⁻¹}

@[simp] theorem mem_displacements {A : Set U} {g b : G} :
    b ∈ displacements A g ↔ ∃ u ∈ A, ∃ v : U, b = u.val * g * v.val⁻¹ := Iff.rfl

/-- Assume `1 ∈ B`, `q` admits word interpolation on `B`, `q` is constant on left cosets
`x * U`, and `q '' W` is bounded. For each `ε > 0` one positive integer `L` works for
all `R`, `g` and `n`. Suppose `u * g ∈ W * U` for all `u ∈ B ^ (4 * R)`.
If `0 < n` and `L * n ≤ R`, then `dist (q (w * a)) (q a) < ε` for every `w ∈ B ^ n`
and every displacement `a` from `B ^ (2 * R)` at `g`. -/
theorem exists_inner_oscillation [Fintype J] (h : WordInterpolation B q c d)
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y) (h1 : 1 ∈ B) (hW : Bornology.IsBounded (q '' W))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ (R : ℕ) (g : G), (∀ u ∈ B ^ (4 * R), u.val * g ∈ W * (U : Set G)) →
      ∀ n : ℕ, 0 < n → L * n ≤ R → ∀ a ∈ displacements (B ^ (2 * R)) g,
      ∀ u ∈ B ^ n, dist (q (u.val * a)) (q a) < ε := by
  obtain ⟨L, hl, hL⟩ := h.exists_oscillation_bound h1 hW hε
  refine ⟨L, hl, ?_⟩
  intro R g hg n hn hle a ha u hu
  obtain ⟨z, hz, v, rfl⟩ := mem_displacements.mp ha
  rw [← mul_assoc, apply_mul_inv_eq_of_coset_invariant hs,
    apply_mul_inv_eq_of_coset_invariant hs]
  apply hL n hn _ _ u hu
  intro w hw
  rw [← mul_assoc, ← Subgroup.coe_mul]
  refine mem_image_of_mem_mul_of_coset_invariant hs (hg _ ?_)
  exact pow_subset_pow_right h1 (show L * n + 2 * R ≤ 4 * R by omega)
    (by rw [pow_add]; exact mul_mem_mul hw hz)

variable [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace U]

/-- Let `B` be an identity neighborhood in the connected subgroup `U`.
Assume `q` is continuous, admits word interpolation on `B` and is constant on left
cosets `x * U`. Suppose `q '' W` is bounded and `R i` tends to infinity.
Assume that eventually `u * g i ∈ W * U` for all `u ∈ B ^ (4 * R i)`.
If displacements from `B ^ (2 * R i)` at `g i` converge to `b`, then
`q (u * b) = q b` for every `u ∈ U`. -/
theorem forall_apply_mul_eq_of_tendsto_displacements [Finite J]
    (h : WordInterpolation B q c d) (hq : Continuous q)
    (hs : ∀ x y : G, x⁻¹ * y ∈ U → q x = q y)
    (hb : B ∈ 𝓝 1) (hw : Bornology.IsBounded (q '' W))
    {α : Type*} {l : Filter α} [l.NeBot] {R : α → ℕ} {g f : α → G} {b : G}
    (hr : Tendsto R l atTop)
    (hsmall : ∀ᶠ i in l, ∀ u ∈ B ^ (4 * R i), u.val * g i ∈ W * (U : Set G))
    (hf : ∀ᶠ i in l, f i ∈ displacements (B ^ (2 * R i)) (g i))
    (ht : Tendsto f l (𝓝 b)) : ∀ u : U, q (u.val * b) = q b := by
  let := Fintype.ofFinite J
  intro u
  obtain ⟨n, hn, hu⟩ :=
    (isCompact_singleton (x := u)).exists_subset_interior_pow_of_mem_nhds_one hb
  by_contra hne
  have hdist := dist_pos.mpr hne
  obtain ⟨L, _, hl⟩ := exists_inner_oscillation h hs (mem_of_mem_nhds hb)
    hw (half_pos hdist)
  have ht' := (hq.continuousAt.tendsto.comp (tendsto_const_nhds (x := u.val) |>.mul ht)).dist
    (hq.continuousAt.tendsto.comp ht)
  apply (half_lt_self hdist).not_ge
  apply le_of_tendsto ht'
  filter_upwards [hr.eventually (eventually_ge_atTop (L * n)), hsmall, hf] with i hi hi' hi''
  exact (hl (R i) (g i) hi' n hn hi _ hi'' u (interior_subset (hu rfl))).le

end TauCeti.Shearing

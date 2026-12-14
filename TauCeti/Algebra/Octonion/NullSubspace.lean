/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Null subspaces of the split octonions

`TauCeti.Octonion.IsNullSubspace` describes submodules of the trace-zero octonions whose
ordered pairwise products vanish. The quadratic identity `TauCeti.Octonion.mul_self` implies
that every element of such a submodule has norm zero
(`TauCeti.Octonion.IsNullSubspace.norm_eq_zero`), and a line is null exactly when it is spanned by
a trace-zero octonion of norm zero (`TauCeti.Octonion.isNullSubspace_span_singleton_iff`).
Automorphisms of the split octonions carry null subspaces to null subspaces
(`TauCeti.Octonion.isNullSubspace_map_iff_of_mem_automorphismGroup`), so that the null lines and the
null planes are unions of orbits of the group `G₂` of automorphisms.

Over every field `K`, a null subspace has dimension at most two
(`TauCeti.Octonion.IsNullSubspace.finrank_le_two`), and the bound is attained, by the span of the
upper vector matrix of `e₀` and the lower vector matrix of `e₁`. Write an imaginary octonion as
`⟨a, -a, v, w⟩`. For two elements `x`, `y` of a null subspace `W` with `x.a = y.a = 0`, the
lower and upper vector entries of `x * y = 0` read `x.v ⨯₃ y.v = 0` and `x.w ⨯₃ y.w = 0`. So on
the hyperplane `W₀ = {x ∈ W | x.a = 0}` both vector entries take values in subspaces of `K³` on
which the cross product vanishes, which are at most lines; this bounds the dimension of `W₀` by
two. If `x.a` vanishes on all of `W` this is the claim. Otherwise some `x ∈ W` has `x.a ≠ 0`, and
for `y ∈ W₀` with `y.v = 0` the lower vector entry of `x * y = 0` reads `-x.a • y.w = 0`, so
`y = 0`; then `y ↦ y.v` is injective on `W₀`, which has dimension at most one, and `W` at most two.

## Main results

* `TauCeti.Octonion.isNullSubspace_span_iff`: the span of a set is null exactly when the set
  consists of imaginary octonions whose ordered pairwise products vanish.
* `TauCeti.Octonion.isNullSubspace_span_singleton_iff`: null lines are the lines spanned by
  trace-zero octonions of norm zero.
* `TauCeti.Octonion.isNullSubspace_map_iff_of_mem_automorphismGroup`: automorphisms preserve
  nullity.
* `TauCeti.Octonion.IsNullSubspace.finrank_le_two`: over a field, a null subspace has dimension at
  most two.
* `TauCeti.Octonion.isNullSubspace_span_upper_lower` and
  `TauCeti.Octonion.finrank_span_upper_lower`: the span of the upper vector matrix of `e₀` and
  the lower vector matrix of `e₁` is null, with `Module.finrank` two over a semiring satisfying
  the strong rank condition.
* `TauCeti.Octonion.exists_isNullSubspace_finrank_eq_two`: over a nontrivial commutative ring,
  the Zorn model contains a null subspace of `Module.finrank` two.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372, §2.4, for null subspaces and the two maximal parabolic subgroups of `G₂` they
  determine.
-/

public section

namespace TauCeti.Octonion

open Matrix

variable {R : Type*} [CommRing R]

/-- A submodule `W` is null if it lies in the imaginary octonions and `x * y = 0` for every
ordered pair of elements of `W`. See [Gan–Savin, §2.4](https://arxiv.org/abs/2102.00372)
for the field case. -/
structure IsNullSubspace (W : Submodule R (Octonion R)) : Prop where
  /-- A null subspace lies in `imaginary R`. -/
  le_imaginary : W ≤ imaginary R
  /-- The product `x * y` vanishes for any two elements of a null subspace. -/
  mul_eq_zero : ∀ ⦃x y : Octonion R⦄, x ∈ W → y ∈ W → x * y = 0

-- Not a simp lemma: simplification should preserve IsNullSubspace as a predicate.
/-- A submodule is null exactly when it is imaginary and all ordered pairwise products vanish. -/
theorem isNullSubspace_iff {W : Submodule R (Octonion R)} :
    IsNullSubspace W ↔ W ≤ imaginary R ∧ ∀ ⦃x y : Octonion R⦄, x ∈ W → y ∈ W → x * y = 0 := by
  constructor
  · intro hW
    exact ⟨hW.le_imaginary, hW.mul_eq_zero⟩
  · rintro ⟨hle, hmul⟩
    exact ⟨hle, hmul⟩

/-- The zero submodule is a null subspace of the split octonions. -/
@[simp]
theorem isNullSubspace_bot : IsNullSubspace (⊥ : Submodule R (Octonion R)) where
  le_imaginary := bot_le
  mul_eq_zero := by
    intro x y hx _
    rw [(Submodule.mem_bot R).mp hx, zero_mul]

/-- A submodule of a null subspace is null. -/
theorem IsNullSubspace.mono {W W' : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    (hle : W' ≤ W) : IsNullSubspace W' where
  le_imaginary := hle.trans hW.le_imaginary
  mul_eq_zero := by
    intro x y hx hy
    exact hW.mul_eq_zero (hle hx) (hle hy)

/-- Every element `x` of a null subspace has `norm x = 0`. -/
theorem IsNullSubspace.norm_eq_zero {W : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    {x : Octonion R} (hx : x ∈ W) : norm x = 0 := by
  have htrace : trace x = 0 := mem_imaginary.mp (hW.le_imaginary hx)
  exact (mul_self_eq_zero_iff_norm_eq_zero_of_trace_eq_zero htrace).mp (hW.mul_eq_zero hx hx)

/-! ### Spans -/

/-- The span of a set `s` of octonions is null exactly when `s` consists of imaginary octonions
whose ordered pairwise products vanish. -/
theorem isNullSubspace_span_iff {s : Set (Octonion R)} :
    IsNullSubspace (Submodule.span R s) ↔
      s ⊆ imaginary R ∧ ∀ ⦃x y : Octonion R⦄, x ∈ s → y ∈ s → x * y = 0 := by
  refine ⟨fun h => ⟨Submodule.subset_span.trans h.le_imaginary, fun x y hx hy =>
    h.mul_eq_zero (Submodule.subset_span hx) (Submodule.subset_span hy)⟩,
    fun ⟨hs, hmul⟩ => ⟨Submodule.span_le.2 hs, ?_⟩⟩
  -- The product is bilinear, so it vanishes on the span once it vanishes on `s`, one argument at
  -- a time.
  have hleft {x : Octonion R} (hx : x ∈ s) : Submodule.span R s ≤ LinearMap.ker (.mulLeft R x) :=
    Submodule.span_le.2 fun y hy => hmul hx hy
  have hright {y : Octonion R} (hy : y ∈ Submodule.span R s) :
      Submodule.span R s ≤ LinearMap.ker (.mulRight R y) :=
    Submodule.span_le.2 fun x hx => hleft hx hy
  exact fun x y hx hy => hright hy hx

/-- **Null lines.** The line spanned by an octonion `x` is null exactly when `x` has trace zero and
norm zero. -/
theorem isNullSubspace_span_singleton_iff {x : Octonion R} :
    IsNullSubspace (R ∙ x) ↔ trace x = 0 ∧ norm x = 0 := by
  rw [isNullSubspace_span_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_imaginary]
  refine and_congr_right fun htrace => ?_
  rw [← mul_self_eq_zero_iff_norm_eq_zero_of_trace_eq_zero htrace]
  exact ⟨fun h => h rfl rfl, by rintro h _ _ rfl rfl; exact h⟩

/-! ### Automorphisms -/

/-- **The image of a null subspace under an automorphism of `𝕆` is null.** -/
theorem IsNullSubspace.map_of_mem_automorphismGroup {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {g : Octonion R ≃ₗ[R] Octonion R}
    (hg : g ∈ automorphismGroup R (Octonion R)) :
    IsNullSubspace (W.map (g : Octonion R →ₗ[R] Octonion R)) where
  le_imaginary := map_imaginary_of_mem_automorphismGroup hg ▸ Submodule.map_mono hW.le_imaginary
  mul_eq_zero := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [← map_mul_of_mem_automorphismGroup hg, hW.mul_eq_zero hx hy, map_zero]

/-- **Automorphisms of `𝕆` preserve nullity**: the image of a submodule under an automorphism is
null exactly when the submodule is. -/
theorem isNullSubspace_map_iff_of_mem_automorphismGroup {W : Submodule R (Octonion R)}
    {g : Octonion R ≃ₗ[R] Octonion R} (hg : g ∈ automorphismGroup R (Octonion R)) :
    IsNullSubspace (W.map (g : Octonion R →ₗ[R] Octonion R)) ↔ IsNullSubspace W := by
  refine ⟨fun h => ?_, fun h => h.map_of_mem_automorphismGroup hg⟩
  -- The inverse of `g` in the group of linear automorphisms is `g.symm`.
  convert h.map_of_mem_automorphismGroup (inv_mem hg)
  exact ((Submodule.map_symm_eq_iff g).2 rfl).symm

/-! ### The dimension bound -/

/-- On a null subspace the remaining diagonal entry is `x.b = -x.a`. -/
private theorem IsNullSubspace.b_eq_neg_a {W : Submodule R (Octonion R)} (hW : IsNullSubspace W)
    {x : Octonion R} (hx : x ∈ W) : x.b = -x.a := by
  have := mem_imaginary.1 (hW.le_imaginary hx)
  rw [trace_apply] at this
  exact eq_neg_of_add_eq_zero_right this

/-- For two elements `x`, `y` of a null subspace with vanishing diagonal, the lower vector entry of
`x * y` is the cross product `x.v ⨯₃ y.v`. -/
private theorem IsNullSubspace.cross_v_eq_zero {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {x y : Octonion R} (hx : x ∈ W) (hy : y ∈ W) (hxa : x.a = 0)
    (hya : y.a = 0) : x.v ⨯₃ y.v = 0 := by
  have := congrArg Octonion.w (hW.mul_eq_zero hx hy)
  simpa [hya, hW.b_eq_neg_a hx, hxa] using this

/-- For two elements `x`, `y` of a null subspace with vanishing diagonal, the upper vector entry of
`y * x` is the cross product `x.w ⨯₃ y.w`. -/
private theorem IsNullSubspace.cross_w_eq_zero {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {x y : Octonion R} (hx : x ∈ W) (hy : y ∈ W) (hxa : x.a = 0)
    (hya : y.a = 0) : x.w ⨯₃ y.w = 0 := by
  have := congrArg Octonion.v (hW.mul_eq_zero hy hx)
  simpa [hya, hW.b_eq_neg_a hx, hxa] using this

/-- An element `y` of a null subspace with `y.a = 0`, `y.v = 0` and `y.w = 0` vanishes: its
remaining entry is `y.b = -y.a`. -/
private theorem IsNullSubspace.eq_zero_of_a_v_w_eq_zero {W : Submodule R (Octonion R)}
    (hW : IsNullSubspace W) {y : Octonion R} (hy : y ∈ W) (hya : y.a = 0) (hyv : y.v = 0)
    (hyw : y.w = 0) : y = 0 :=
  Octonion.ext hya (by rw [hW.b_eq_neg_a hy, hya, neg_zero, zero_b]) hyv hyw

section Field

variable {K : Type*} [Field K]

/-- If a null subspace contains an element `x` with `x.a ≠ 0`, then its elements `y` with
`y.a = 0` and `y.v = 0` vanish: the lower vector entry of `x * y` is `-x.a • y.w`. -/
private theorem IsNullSubspace.eq_zero_of_v_eq_zero {W : Submodule K (Octonion K)}
    (hW : IsNullSubspace W) {x y : Octonion K} (hx : x ∈ W) (hxa : x.a ≠ 0) (hy : y ∈ W)
    (hya : y.a = 0) (hyv : y.v = 0) : y = 0 := by
  have hyw : y.w = 0 := by
    have := congrArg Octonion.w (hW.mul_eq_zero hx hy)
    simpa [hya, hyv, hW.b_eq_neg_a hx, hxa] using this
  exact hW.eq_zero_of_a_v_w_eq_zero hy hya hyv hyw

/-- **A null subspace of the split octonions has dimension at most two**, over every field. -/
theorem IsNullSubspace.finrank_le_two {W : Submodule K (Octonion K)} (hW : IsNullSubspace W) :
    Module.finrank K W ≤ 2 := by
  -- On `W` the coordinates `x.a`, `x.v`, `x.w` determine `x`, because `x.b = -x.a`.
  -- `W₀` is the hyperplane `x.a = 0` of `W`, and `W₀₀` its subspace where also `x.v = 0`.
  set W₀ := W ⊓ LinearMap.ker (aₗ K)
  set W₀₀ := W₀ ⊓ LinearMap.ker (vₗ K)
  have hW₀ {x : Octonion K} : x ∈ W₀ ↔ x ∈ W ∧ x.a = 0 := by
    rw [Submodule.mem_inf, LinearMap.mem_ker, aₗ_apply]
  have hW₀₀ {x : Octonion K} : x ∈ W₀₀ ↔ (x ∈ W ∧ x.a = 0) ∧ x.v = 0 := by
    rw [Submodule.mem_inf, hW₀, LinearMap.mem_ker, vₗ_apply]
  -- Both vector entries take values in subspaces of `K³` on which the cross product vanishes.
  have hv : Module.finrank K (W₀.map (vₗ K)) ≤ 1 := by
    refine finrank_le_one_of_crossProduct_eq_zero ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [vₗ_apply, vₗ_apply]
    exact hW.cross_v_eq_zero (hW₀.1 hx).1 (hW₀.1 hy).1 (hW₀.1 hx).2 (hW₀.1 hy).2
  have hw : Module.finrank K (W₀₀.map (wₗ K)) ≤ 1 := by
    refine finrank_le_one_of_crossProduct_eq_zero ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [wₗ_apply, wₗ_apply]
    exact hW.cross_w_eq_zero (hW₀₀.1 hx).1.1 (hW₀₀.1 hy).1.1 (hW₀₀.1 hx).1.2 (hW₀₀.1 hy).1.2
  -- An element of `W₀₀` with `x.w = 0` vanishes.
  have hker : W₀₀ ⊓ LinearMap.ker (wₗ K) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    rw [Submodule.mem_inf, hW₀₀, LinearMap.mem_ker, wₗ_apply] at hx
    obtain ⟨⟨⟨hxW, hxa⟩, hxv⟩, hxw⟩ := hx
    exact hW.eq_zero_of_a_v_w_eq_zero hxW hxa hxv hxw
  -- Rank-nullity for the three coordinate maps; `(e :)` elaborates each instance of the lemma
  -- before comparing it with the stated type; unifying them directly exceeds the heartbeat limit.
  have h₁ : Module.finrank K (W.map (aₗ K)) + Module.finrank K W₀ = Module.finrank K W :=
    ((aₗ K).finrank_map_add_finrank_inf_ker W :)
  have h₂ : Module.finrank K (W₀.map (vₗ K)) + Module.finrank K W₀₀ = Module.finrank K W₀ :=
    ((vₗ K).finrank_map_add_finrank_inf_ker W₀ :)
  have h₃ := (wₗ K).finrank_map_add_finrank_inf_ker W₀₀
  rw [hker, finrank_bot] at h₃
  have ha : Module.finrank K (W.map (aₗ K)) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self K).le
  by_cases hA : ∀ x ∈ W, x.a = 0
  · -- If `x.a` vanishes on `W`, then `W = W₀`.
    have : W.map (aₗ K) = ⊥ :=
      (Submodule.eq_bot_iff _).2 (by rintro _ ⟨x, hx, rfl⟩; exact (aₗ_apply x).trans (hA x hx))
    rw [this, finrank_bot] at h₁
    omega
  · -- Otherwise `W₀₀ = 0`.
    push Not at hA
    obtain ⟨x, hxW, hxa⟩ := hA
    have : W₀₀ = ⊥ := (Submodule.eq_bot_iff _).2 fun y hy =>
      hW.eq_zero_of_v_eq_zero hxW hxa (hW₀₀.1 hy).1.1 (hW₀₀.1 hy).1.2 (hW₀₀.1 hy).2
    rw [this, finrank_bot] at h₂
    omega

end Field

/-! ### Examples -/

/-- The line through the upper vector matrix of `e₀` is null. -/
example : IsNullSubspace (R ∙ (⟨0, 0, Pi.single 0 1, 0⟩ : Octonion R)) := by
  rw [isNullSubspace_span_singleton_iff]
  simp [norm_def]

/-- The upper vector matrix of `e₀` and the lower vector matrix of `e₁` span a null subspace. -/
theorem isNullSubspace_span_upper_lower :
    IsNullSubspace (Submodule.span R
      {⟨0, 0, Pi.single 0 1, 0⟩, (⟨0, 0, 0, Pi.single 1 1⟩ : Octonion R)}) := by
  refine isNullSubspace_span_iff.2 ⟨?_, ?_⟩
  · simp [Set.insert_subset_iff]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [Octonion.ext_iff, cross_self]

/-- The upper vector matrix of `e₀` and the lower vector matrix of `e₁` span a submodule
of `Module.finrank` two over a semiring satisfying the strong rank condition. -/
theorem finrank_span_upper_lower {S : Type*} [Semiring S] [StrongRankCondition S] :
    Module.finrank S (Submodule.span S
      {⟨0, 0, Pi.single 0 1, 0⟩, (⟨0, 0, 0, Pi.single 1 1⟩ : Octonion S)}) = 2 := by
  let x : Octonion S := ⟨0, 0, Pi.single 0 1, 0⟩
  let y : Octonion S := ⟨0, 0, 0, Pi.single 1 1⟩
  have hind : LinearIndependent S ![x, y] := by
    refine LinearIndependent.pair_iffₛ.2 fun s t s' t' hst => ?_
    have hv := congrArg (fun z : Octonion S => z.v 0) hst
    have hw := congrArg (fun z : Octonion S => z.w 1) hst
    exact ⟨by simpa [x, y] using hv, by simpa [x, y] using hw⟩
  exact (range_cons_cons_empty x y ![]).symm ▸
    (finrank_span_eq_card hind).trans (Fintype.card_fin 2)

/-- The split octonions over any nontrivial commutative ring have a null subspace of
`Module.finrank` two. In particular, over a field the bound `IsNullSubspace.finrank_le_two`
is attained. -/
theorem exists_isNullSubspace_finrank_eq_two [Nontrivial R] :
    ∃ W : Submodule R (Octonion R), IsNullSubspace W ∧ Module.finrank R W = 2 :=
  ⟨_, isNullSubspace_span_upper_lower, finrank_span_upper_lower⟩

/-- The line through `1` is not null, over every nontrivial ring: `1` has norm `1`. In
characteristic `2` it does lie in the imaginary octonions. -/
example [Nontrivial R] : ¬IsNullSubspace (R ∙ (1 : Octonion R)) := by
  rw [isNullSubspace_span_singleton_iff, norm_one]
  exact fun h => one_ne_zero h.2

/-- The diagonal idempotent `⟨1, 0, 0, 0⟩` has norm zero, but its line is not null, because its
trace is `1`. -/
example [Nontrivial R] :
    norm (⟨1, 0, 0, 0⟩ : Octonion R) = 0 ∧ ¬IsNullSubspace (R ∙ (⟨1, 0, 0, 0⟩ : Octonion R)) := by
  refine ⟨by simp [norm_def], ?_⟩
  rw [isNullSubspace_span_singleton_iff]
  simp

end TauCeti.Octonion

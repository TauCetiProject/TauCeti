/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Geometry.Convex.Cone.Alternative
public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Jensen

/-!
# Algebraic separation and bipolarity for finitely generated cones

Tucker's theorem supplies a separating functional for a point outside a finitely
generated pointed cone. Applying it to the generators and the negative of the
point avoids any assumption that the cone is already known to be closed.

Consequently every finitely generated cone equals its algebraic bipolar for the
evaluation pairing. The statements hold over an arbitrary linearly ordered field
and in arbitrary dimension; no topology or salience is required.

In the same generality, Farkas' lemma for finitely many linear functionals
(`TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq`) says that a
functional `c` is nonpositive on `{d | ∀ i, a i d ≤ 0, ∀ j, b j d = 0}` exactly when
`c = ∑ i, μ i • a i + ∑ j, ν j • b j` with `μ ≥ 0`. It follows by separation in the
finite-dimensional span of the functionals, where every functional is evaluation at a
vector.

Applied to the cone over `s` placed at height one, separation shows that the convex hull of a
finite set `s` is cut out by linear functionals
(`Set.Finite.mem_convexHull_iff_forall_exists_apply_le`): a point lies in it exactly when no
functional is strictly larger at that point than on all of `s`. Over an archimedean field it
follows that `x` lies in the convex hull of `s` as soon as all its multiples `n • x` do so up to an
error from a fixed finite set, that is `n • x ∈ n • convexHull K s + t`
(`Set.Finite.mem_convexHull_of_forall_nsmul_eq`).

## Provenance

Adapted from `Mei/Geometry/Convex/Cone/FiniteDuality.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`68536122a97fed8e87bc6870b9427151971b9ab2`, licensed under Apache 2.0. The Farkas lemma for
finitely many linear functionals and the statements on the convex hull of a finite set were added
in Tau Ceti.
-/

public section

namespace PointedCone

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {C : PointedCone K V} {x : V}

/-- A point outside a finitely generated cone is strictly separated from it by
an algebraic linear functional that is nonnegative on the cone. -/
theorem _root_.Submodule.FG.exists_cone_dual_nonneg_and_lt_zero (hC : C.FG) (hx : x ∉ C) :
    ∃ f : Module.Dual K V, (∀ y ∈ C, 0 ≤ f y) ∧ f x < 0 := by
  classical
  obtain ⟨s, hs⟩ := hC
  let a : Option s → V := fun j => j.elim (-x) Subtype.val
  obtain ⟨c, f, hc, hsum, hf, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := K) a none
  have hsC : (s : Set V) ⊆ C := by
    rw [← hs]
    exact Submodule.subset_span
  have hc0 : c none = 0 := by
    by_contra hne
    have hp : 0 < c none := lt_of_le_of_ne (hc none) (Ne.symm hne)
    have hbase : (∑ j : s, c (some j) • (j : V)) ∈ C :=
      C.sum_mem fun j _ => PointedCone.smul_mem C (hc (some j)) (hsC j.property)
    have heq : (∑ j : s, c (some j) • (j : V)) = c none • x := by
      have h := hsum
      simp only [Fintype.sum_option, a, Option.elim_none, Option.elim_some, smul_neg] at h
      exact (neg_add_eq_zero.mp h).symm
    apply hx
    apply (PointedCone.smul_mem_iff C hp).mp
    rw [← heq]
    exact hbase
  have hfC : ∀ y ∈ C, 0 ≤ f y := by
    have hfmem : f ∈ dual (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V).flip
        (s : Set V) := fun y hy => hf (some ⟨y, hy⟩)
    rw [← dual_hull, hull, hs] at hfmem
    exact fun _ hy => hfmem hy
  refine ⟨f, hfC, ?_⟩
  have h : 0 < -f x := by simpa only [hc0, zero_add, a, Option.elim_none, map_neg] using hpos
  exact neg_pos.mp h

/-- A finitely generated cone equals its algebraic bipolar under evaluation.
This statement does not require finite dimensionality or topological closedness. -/
@[simp]
theorem _root_.Submodule.FG.cone_dual_dual_flip_id (hC : C.FG) :
    dual (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V)
      (dual (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V).flip C) = C := by
  apply le_antisymm
  · intro x hx
    by_contra hxC
    obtain ⟨f, hf, hfx⟩ := hC.exists_cone_dual_nonneg_and_lt_zero hxC
    have hfmem : f ∈ dual (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V).flip C :=
      fun _ hy => hf _ hy
    exact (not_le_of_gt hfx) (hx hfmem)
  · exact subset_dual_dual

end PointedCone

namespace TauCeti

open Set

variable {K V ι κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [Fintype ι] [Fintype κ]

/-- **Farkas' lemma for finitely many linear functionals.** A linear functional `c` is
nonpositive on the cone `{d | ∀ i, a i d ≤ 0, ∀ j, b j d = 0}` if and only if
`c = ∑ i, μ i • a i + ∑ j, ν j • b j` with `μ ≥ 0`. No finite dimensionality is assumed. -/
theorem forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq (a : ι → Module.Dual K V)
    (b : κ → Module.Dual K V) (c : Module.Dual K V) :
    (∀ d, (∀ i, a i d ≤ 0) → (∀ j, b j d = 0) → c d ≤ 0) ↔
      ∃ μ : ι → K, 0 ≤ μ ∧ ∃ ν : κ → K, ∑ i, μ i • a i + ∑ j, ν j • b j = c := by
  refine ⟨fun H ↦ ?_, fun ⟨μ, hμ, ν, hc⟩ d ha hb ↦ ?_⟩
  swap
  · simp only [← hc, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hb, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (ha i)
  classical
  -- Work in the finite-dimensional span `W` of `c`, the `a i`, the `b j` and the `-b j`, where
  -- every linear functional is evaluation at some vector.
  let e : ι ⊕ κ ⊕ κ → Module.Dual K V := Sum.elim a (Sum.elim b (-b))
  let W := Submodule.span K (insert c (range e))
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K ((finite_range e).insert c)
  let e' : ι ⊕ κ ⊕ κ → W := fun k ↦
    ⟨e k, Submodule.subset_span (mem_insert_of_mem _ (mem_range_self k))⟩
  let c' : W := ⟨c, Submodule.subset_span (mem_insert _ _)⟩
  -- By separation, `c` lies in the cone generated by the `a i`, the `b j` and the `-b j`.
  have hc : c' ∈ PointedCone.hull K (range e') := by
    by_contra hcC
    have hfg : (PointedCone.hull K (range e')).FG := Submodule.fg_span (finite_range e')
    obtain ⟨y, hy, hyc⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero (V := W) hfg hcC
    obtain ⟨q, hq⟩ := (Subspace.quotDualCoannihilatorToDual_bijective W).2 y
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hyd (w : W) : y w = (w : Module.Dual K V) d := by
      rw [← hq, Submodule.quotDualCoannihilatorToDual_apply]
    have he (k : ι ⊕ κ ⊕ κ) : 0 ≤ e k d := hyd (e' k) ▸ hy _ (Submodule.subset_span ⟨k, rfl⟩)
    refine (H (-d) (fun i ↦ ?_) (fun j ↦ ?_)).not_gt ?_
    · simpa [e] using he (.inl i)
    · have h₁ := he (.inr (.inl j))
      have h₂ := he (.inr (.inr j))
      simp only [e, Sum.elim_inr, Sum.elim_inl, Pi.neg_apply, LinearMap.neg_apply] at h₁ h₂
      simp only [map_neg, neg_eq_zero]
      linarith
    · simpa [c'] using hyd c' ▸ hyc
  -- Read off the coefficients of `c`.
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hc
  refine ⟨fun i ↦ t (.inl i), fun i ↦ (t (.inl i)).val_nonneg,
    fun j ↦ t (.inr (.inl j)) - t (.inr (.inr j)), ?_⟩
  have ht' := congrArg Subtype.val ht
  simp only [Fintype.sum_sum_type, Submodule.coe_add, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, e', e, c', Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    smul_neg] at ht'
  rw [← ht']
  simp only [sub_eq_add_neg, add_smul, neg_smul, Nonneg.coe_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

/-- **The convex hull of a finite set is cut out by linear functionals.** Over a linearly ordered
field, a point `x` lies in the convex hull of a finite set `s` exactly when every linear functional
takes at some point of `s` a value at least its value at `x`. No topology or finite dimensionality
is assumed. -/
theorem _root_.Set.Finite.mem_convexHull_iff_forall_exists_apply_le {s : Set V} (hs : s.Finite)
    {x : V} : x ∈ convexHull K s ↔ ∀ f : Module.Dual K V, ∃ y ∈ s, f x ≤ f y := by
  refine ⟨fun hx f ↦ (f.convexOn convex_univ).exists_ge_of_mem_convexHull (subset_univ _) hx,
    fun H ↦ ?_⟩
  -- Place `s` at height one in `K × V`: then `x` lies in its convex hull exactly when `(1, x)` lies
  -- in the cone generated by the points `(1, y)` with `y ∈ s`.
  have hmem : ((1, x) : K × V) ∈ PointedCone.hull K (Prod.mk (1 : K) '' s) := by
    by_contra hx
    obtain ⟨f, hf, hfx⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero
      (Submodule.fg_span (hs.image _)) hx
    have hsplit (y : V) : f (1, y) = f (1, 0) + f (0, y) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    obtain ⟨y, hy, hxy⟩ := H (-(f ∘ₗ LinearMap.inr K K V))
    have hfy := hf _ (Submodule.subset_span (mem_image_of_mem _ hy))
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.inr_apply] at hxy
    rw [hsplit] at hfx hfy
    linarith
  let := hs.fintype
  obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun (Nonneg K)).mp hmem
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, ← Nonneg.coe_smul,
    smul_eq_mul, mul_one] at hc
  exact mem_convexHull_of_exists_fintype (fun i ↦ (c i : K)) Subtype.val
    (fun i ↦ (c i).val_nonneg) hc.1 Subtype.property hc.2

/-- **A bounded error disappears in the limit**: let `s` and `t` be finite sets in a vector space
over an archimedean ordered field. If for every natural number `n ≠ 0` the vector `n • x` is the sum
of `n • y` for a point `y` of the convex hull of `s` and an element of `t`, then `x` lies in the
convex hull of `s`. -/
theorem _root_.Set.Finite.mem_convexHull_of_forall_nsmul_eq [Archimedean K] {s t : Set V}
    (hs : s.Finite) (ht : t.Finite) {x : V}
    (h : ∀ n : ℕ, n ≠ 0 → ∃ y ∈ convexHull K s, ∃ z ∈ t, n • x = n • y + z) :
    x ∈ convexHull K s := by
  rw [hs.mem_convexHull_iff_forall_exists_apply_le]
  intro f
  obtain ⟨y₀, hy₀, -⟩ := h 1 one_ne_zero
  obtain ⟨y₁, hy₁, hmax⟩ := hs.exists_maximalFor f s (convexHull_nonempty_iff.mp ⟨y₀, hy₀⟩)
  refine ⟨y₁, hy₁, ?_⟩
  by_contra! hlt
  -- The multiples of `f x - f y₁ > 0` are bounded by the values of `f` on `t`.
  obtain ⟨B, hB⟩ := (ht.image f).bddAbove
  obtain ⟨n, hn⟩ := Archimedean.arch (B + 1) (sub_pos.mpr hlt)
  obtain ⟨y, hy, z, hz, hyz⟩ := h (n + 1) n.succ_ne_zero
  obtain ⟨y₂, hy₂, hle⟩ := hs.mem_convexHull_iff_forall_exists_apply_le.mp hy f
  have hf := congrArg f hyz
  rw [map_add, map_nsmul, map_nsmul] at hf
  have hfy : (n + 1) • f y ≤ (n + 1) • f y₁ :=
    nsmul_le_nsmul_right (hle.trans ((le_total _ _).elim id (hmax hy₂))) _
  have hfz : f z ≤ B := hB (mem_image_of_mem f hz)
  rw [nsmul_sub] at hn
  rw [succ_nsmul, succ_nsmul] at hf hfy
  linarith

end TauCeti

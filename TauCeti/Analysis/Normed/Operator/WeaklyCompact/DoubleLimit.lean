/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
import TauCeti.Analysis.Normed.Module.Dual.ClusterPt
import TauCeti.Analysis.Normed.Module.Dual.Helly

/-!
# Grothendieck's double-limit criterion for weak compactness

Let `u : E →L[𝕜] StrongDual 𝕜 F` be a bounded operator into a dual space, that is, a bounded
bilinear form `u x y` on `E × F`. Extending the form to the biduals of `E` and `F` requires a
choice of order: for `x''` in the bidual of `E` and `y''` in the bidual of `F` one can apply `y''`
to `y ↦ u x y` and then `x''` to the result, or `x''` to `x ↦ u x y` and then `y''`. This file shows
that the following are equivalent:

* `u` is weakly compact;
* the two extensions agree for all `x''` and `y''`
  (`ContinuousLinearMap.isWeaklyCompact_iff_forall_apply_comp_eq`);
* for all bounded sequences `a` in `E` and `b` in `F`, the iterated limits of `u (a m) (b n)` are
  equal whenever both exist (`ContinuousLinearMap.isWeaklyCompact_iff_forall_tendsto`).

The second condition is symmetric in `E` and `F`, so `u` is weakly compact exactly when `u.flip` is
(`ContinuousLinearMap.isWeaklyCompact_flip_iff`). For an operator `T : E →L[𝕜] F` into a Banach
space the criterion applies to the form `(x, g) ↦ g (T x)`
(`ContinuousLinearMap.isWeaklyCompact_iff_forall_tendsto_dual`).

## References

* A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*,
  Amer. J. Math. 74 (1952), 168–186.
* H. G. Dales, *Banach Algebras and Automatic Continuity*, Theorem 2.6.17.
-/

public section

open Bornology Filter NormedSpace Set
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The two extensions to the biduals of a bounded bilinear form `u x y` agree iff for all bounded
sequences `a` and `b` the iterated limits of `u (a m) (b n)` are equal whenever they exist. -/
theorem forall_apply_comp_eq_iff_forall_tendsto {u : E →L[𝕜] StrongDual 𝕜 F} :
    (∀ (x : StrongDual 𝕜 (StrongDual 𝕜 E)) (y : StrongDual 𝕜 (StrongDual 𝕜 F)),
        x (y.comp u) = y (x.comp u.flip)) ↔
      ∀ (a : ℕ → E) (b : ℕ → F), IsBounded (range a) → IsBounded (range b) →
        ∀ (p q : ℕ → 𝕜) (α β : 𝕜),
          (∀ m, Tendsto (fun n ↦ u (a m) (b n)) atTop (𝓝 (p m))) → Tendsto p atTop (𝓝 α) →
          (∀ n, Tendsto (fun m ↦ u (a m) (b n)) atTop (𝓝 (q n))) → Tendsto q atTop (𝓝 β) →
          α = β := by
  constructor
  · -- Weak-star cluster points `x` of `a` and `y` of `b` compute the two iterated limits.
    intro h a b ha hb p q α β hp hα hq hβ
    obtain ⟨A, hA⟩ := ha.exists_norm_le
    obtain ⟨B, hB⟩ := hb.exists_norm_le
    obtain ⟨x, -, hx⟩ := Filter.Eventually.exists_mapClusterPt_inclusionInDoubleDual (𝕜 := 𝕜)
      (l := map a atTop) (eventually_map.2 (.of_forall fun n ↦ hA _ (mem_range_self n)))
    obtain ⟨y, -, hy⟩ := Filter.Eventually.exists_mapClusterPt_inclusionInDoubleDual (𝕜 := 𝕜)
      (l := map b atTop) (eventually_map.2 (.of_forall fun n ↦ hB _ (mem_range_self n)))
    have hyp (m) : y (u (a m)) = p m :=
      hy.apply_eq_of_tendsto_inclusionInDoubleDual _ (tendsto_map'_iff.2 (hp m))
    have hxq (n) : x (u.flip (b n)) = q n :=
      hx.apply_eq_of_tendsto_inclusionInDoubleDual _
        (tendsto_map'_iff.2 (by simpa only [Function.comp_def, flip_apply] using hq n))
    have h₁ : x (y.comp u) = α := hx.apply_eq_of_tendsto_inclusionInDoubleDual _
      (tendsto_map'_iff.2 (hα.congr fun m ↦ by simp [hyp]))
    have h₂ : y (x.comp u.flip) = β := hy.apply_eq_of_tendsto_inclusionInDoubleDual _
      (tendsto_map'_iff.2 (hβ.congr fun n ↦ by simp [hxq]))
    rw [← h₁, ← h₂, h]
  · -- By Helly's lemma, choose `(a n, b n)` inductively so that the required values of `x` and `y`
    -- on the finitely many functionals given by the earlier terms are attained exactly.
    intro h x y
    obtain ⟨c, hc, hr⟩ := exists_seq_of_forall_finset_exists
      (fun c : E × F ↦ (‖c.1‖ < ‖x‖ + 1 ∧ y (u c.1) = x (y.comp u)) ∧
        (‖c.2‖ < ‖y‖ + 1 ∧ x (u.flip c.2) = y (x.comp u.flip)))
      (fun c d ↦ u d.1 c.2 = x (u.flip c.2) ∧ u c.1 d.2 = y (u c.1)) fun s _ ↦ by
        obtain ⟨a, ha, ha'⟩ := StrongDual.exists_norm_lt_and_forall_apply_eq x
          (fun i : Option s ↦ i.elim (y.comp u) fun ⟨c, _⟩ ↦ u.flip c.2) one_pos
        obtain ⟨b, hb, hb'⟩ := StrongDual.exists_norm_lt_and_forall_apply_eq y
          (fun i : Option s ↦ i.elim (x.comp u.flip) fun ⟨c, _⟩ ↦ u c.1) one_pos
        exact ⟨(a, b), ⟨⟨ha, ha' none⟩, hb, hb' none⟩, fun c hc ↦
          ⟨(flip_apply u a c.2).symm.trans (ha' (some ⟨c, hc⟩)), hb' (some ⟨c, hc⟩)⟩⟩
    refine h (fun n ↦ (c n).1) (fun n ↦ (c n).2)
      (isBounded_iff_forall_norm_le.2 ⟨‖x‖ + 1, forall_mem_range.2 fun n ↦ (hc n).1.1.le⟩)
      (isBounded_iff_forall_norm_le.2 ⟨‖y‖ + 1, forall_mem_range.2 fun n ↦ (hc n).2.1.le⟩)
      (fun _ ↦ x (y.comp u)) (fun _ ↦ y (x.comp u.flip)) _ _ (fun m ↦ ?_) tendsto_const_nhds
      (fun n ↦ ?_) tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ((eventually_gt_atTop m).mono fun n hn ↦ ?_)
      exact ((hr m n hn).2.trans (hc m).1.2).symm
    · refine tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun m hm ↦ ?_)
      exact ((hr n m hm).1.trans (hc n).2.2).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A bounded operator `u` into a dual space is weakly compact iff the two extensions to the biduals
of the bilinear form `u x y` agree. -/
theorem isWeaklyCompact_iff_forall_apply_comp_eq {u : E →L[𝕜] StrongDual 𝕜 F} :
    u.IsWeaklyCompact ↔
      ∀ (x : StrongDual 𝕜 (StrongDual 𝕜 E)) (y : StrongDual 𝕜 (StrongDual 𝕜 F)),
        x (y.comp u) = y (x.comp u.flip) := by
  rw [isWeaklyCompact_iff_range_subset]
  constructor
  · intro h x y
    -- `u** x` is evaluation at some `f`, and evaluating at the points of `F` gives `f`.
    obtain ⟨f, hf⟩ := h ⟨x, rfl⟩
    have key (z : StrongDual 𝕜 (StrongDual 𝕜 F)) : z f = x (z.comp u) := by
      simpa using congr($hf z)
    have hfx : f = x.comp u.flip := by
      ext b
      have hb : (inclusionInDoubleDual 𝕜 F b).comp u = u.flip b := by ext a; simp
      simpa [hb] using key (inclusionInDoubleDual 𝕜 F b)
    rw [← key, hfx]
  · rintro h _ ⟨x, rfl⟩
    exact ⟨x.comp u.flip, by ext y; simp [h x y]⟩

/-- A bounded bilinear form defines a weakly compact operator in its first variable iff it does in
its second variable. -/
@[simp]
theorem isWeaklyCompact_flip_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {u : E →L[𝕜] StrongDual 𝕜 F} :
    (u.flip : F →L[𝕜] StrongDual 𝕜 E).IsWeaklyCompact ↔ u.IsWeaklyCompact := by
  simp only [isWeaklyCompact_iff_forall_apply_comp_eq, flip_flip]
  exact ⟨fun h x y ↦ (h y x).symm, fun h y x ↦ (h x y).symm⟩

/-- **Grothendieck's double-limit criterion.** A bounded operator `u` into a dual space is weakly
compact iff for all bounded sequences `a` and `b` the iterated limits of `u (a m) (b n)` are equal
whenever they exist. -/
theorem isWeaklyCompact_iff_forall_tendsto {u : E →L[𝕜] StrongDual 𝕜 F} :
    u.IsWeaklyCompact ↔
      ∀ (a : ℕ → E) (b : ℕ → F), IsBounded (range a) → IsBounded (range b) →
        ∀ (p q : ℕ → 𝕜) (α β : 𝕜),
          (∀ m, Tendsto (fun n ↦ u (a m) (b n)) atTop (𝓝 (p m))) → Tendsto p atTop (𝓝 α) →
          (∀ n, Tendsto (fun m ↦ u (a m) (b n)) atTop (𝓝 (q n))) → Tendsto q atTop (𝓝 β) →
          α = β :=
  isWeaklyCompact_iff_forall_apply_comp_eq.trans forall_apply_comp_eq_iff_forall_tendsto

/-- **Grothendieck's double-limit criterion** for an operator `T` into a Banach space: `T` is weakly
compact iff for all bounded sequences `a` of vectors and `g` of functionals the iterated limits of
`g n (T (a m))` are equal whenever they exist. -/
theorem isWeaklyCompact_iff_forall_tendsto_dual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace F] {T : E →L[𝕜] F} :
    T.IsWeaklyCompact ↔
      ∀ (a : ℕ → E) (g : ℕ → StrongDual 𝕜 F), IsBounded (range a) → IsBounded (range g) →
        ∀ (p q : ℕ → 𝕜) (α β : 𝕜),
          (∀ m, Tendsto (fun n ↦ g n (T (a m))) atTop (𝓝 (p m))) → Tendsto p atTop (𝓝 α) →
          (∀ n, Tendsto (fun m ↦ g n (T (a m))) atTop (𝓝 (q n))) → Tendsto q atTop (𝓝 β) →
          α = β := by
  -- By Gantmacher's theorem it suffices to treat the adjoint, which is the form `(g, x) ↦ g (T x)`.
  rw [← isWeaklyCompact_precomp_iff, isWeaklyCompact_iff_forall_tendsto]
  simp only [precomp_apply, comp_apply]
  exact ⟨fun h a g ha hg p q α β hp hα hq hβ ↦ (h g a hg ha q p β α hq hβ hp hα).symm,
    fun h g a hg ha q p β α hq hβ hp hα ↦ (h a g ha hg p q α β hp hα hq hβ).symm⟩

end ContinuousLinearMap

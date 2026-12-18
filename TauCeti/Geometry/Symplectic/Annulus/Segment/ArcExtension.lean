/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Manifold.SmoothEmbedding.EqLine
import TauCeti.Geometry.Manifold.SmoothIsotopy.Velocity.Basic

/-!
# Extending an isotopy of arcs across the strip to a deck-equivariant isotopy of the plane

Let `S = ℝ × [0, 1]` be the closed strip, the universal cover of the closed annulus
`(ℝ / ℤ) × [0, 1]` under the deck translation `T (x, y) = (x + 1, y)`. An arc of the annulus
joining its two boundary circles lifts to an arc `γ` of `S` from the lower boundary line to the
upper one which meets none of its translates `γ + (k, 0)`, `k ≠ 0`. This file shows that an
isotopy of such arcs, starting at the segment `{0} × [0, 1]` and fixed near its endpoints, is
realized by an isotopy of the plane through diffeomorphisms commuting with `T` and equal to the
identity on collars of both boundary lines
(`TauCeti.exists_diffeomorph_apply_eq_of_arc_isotopy`). This is the isotopy extension theorem
(Hirsch, Chapter 8, Theorem 1.3) for arcs of the annulus, read on the strip.

The arcs are parametrized by the whole line: `γ (s, r) = (0, r)` for `r ≤ δ` and `r ≥ 1 - δ`,
so each arc continues the vertical line, and is a smooth embedding of `ℝ` into the plane
(`TauCeti.isSmoothEmbedding_of_eq_line`). The isotopy is run at the time
`σ t = Real.smoothTransition t`, which is stationary for `t ≤ 0` and `t ≥ 1`.

* **Velocity.** The velocity of the moving arcs extends to a `C^n` time-dependent field `X` on
  the plane (`TauCeti.SmoothIsotopy.exists_ambientVelocityField`).
* **Cutoff.** The moving part of the arcs is a compact subset of space-time, at a positive
  distance from both boundary lines, and disjoint from each of its integer translates in `x`.
  A smooth function `χ`, equal to `1` on it and vanishing on the boundedly many translates which
  meet a box around it, cuts `X` off.
* **Periodization.** The sum `Y t (x, y) = Σₖ (χ • X) (t, (x + k, y))`
  (`TauCeti.periodizeSnd`) is a `C^n` field, periodic in `x` and vanishing near both boundary
  lines; on the arcs only the term `k = 0` is nonzero, so the arcs still move along `Y`. One
  period of its support is compact, so it is globally Lipschitz.
* **Flow.** The time-dependent flow of `Y` from time `0` (`TauCeti.timeDependentFlow`) commutes
  with `T`, fixes the collars, where `Y` vanishes, and by uniqueness of solutions moves the point
  `(0, r)` of the segment along the arcs, `k t (0, r) = γ (σ t, r)`.

In the proof that an orientation-preserving diffeomorphism of the closed annulus preserving each
boundary circle is isotopic to the identity, a lift `G` equal to the identity near both boundary
lines carries the segment onto an arc `γ₁` from `(0, 0)` to `(0, 1)`. Given an isotopy of arcs
from the segment to `γ₁`, the final map `k 1` of this file satisfies `(k 1)⁻¹ ∘ G = id` on the
segment, and `(k 1)⁻¹ ∘ G` is again equal to the identity near both boundary lines, the input of
`TauCeti.exists_isotopy_eq_self_near_strip_segments_of_eq_self_on_collars`. The isotopy of arcs
itself is not constructed here.

## Main results

* `TauCeti.exists_diffeomorph_apply_eq_of_arc_isotopy`: an isotopy of arcs across the strip,
  disjoint from their integer translates and fixed near the boundary lines, is the motion of the
  segment `{0} × ℝ` under an isotopy of the plane commuting with the deck translation and fixing
  collars of both boundary lines.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer (1976),
  Chapter 8, §1 (isotopy extension).
* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107
  (isotopies of arcs on surfaces).
-/

public section

open Function Set
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {n : ℕ∞} {γ : ℝ × ℝ → ℝ × ℝ} {δ : ℝ}

/-! ### The velocity of the arcs -/

/-- **The velocity of the reparametrized arcs.** Run at the time `σ t` of
`Real.smoothTransition`, the arcs `r ↦ γ (σ t, r)` move with a velocity which is the restriction
of a `C^n` time-dependent field on the plane, at the points with `r ∈ [0, 1]`. The arcs are
proper, since they are the vertical line outside a compact set, so they are smooth embeddings and
`TauCeti.SmoothIsotopy.exists_ambientVelocityField` applies. -/
private theorem exists_velocity_arc (hγ : ContDiff ℝ (n + 1) γ)
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, r ≤ δ ∨ 1 - δ ≤ r → γ (s, r) = (0, r))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', γ (s, r) = γ (s, r') → r = r')
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, deriv (fun r ↦ γ (s, r)) r ≠ 0) :
    ∃ X : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ X q.1 q.2) ∧
      ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ γ (Real.smoothTransition s, r))
        (X t (γ (Real.smoothTransition t, r))) t := by
  have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set G : ℝ × ℝ → ℝ × ℝ := fun q ↦ γ (Real.smoothTransition q.1, q.2) with hGdef
  have hGc : ContDiff ℝ (n + 1) G :=
    hγ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ((n + 1 : ℕ∞) : WithTop ℕ∞) G := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact_mod_cast hGc.contMDiff
  have hslice (t : ℝ) : Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ)
      ((n + 1 : ℕ∞) : WithTop ℕ∞) fun r ↦ G (t, r) := by
    have hc : ContDiff ℝ (n + 1) fun r ↦ G (t, r) := hGc.comp (contDiff_const.prodMk contDiff_id)
    refine isSmoothEmbedding_of_eq_line (by exact_mod_cast le_add_self) (by exact_mod_cast hc)
      (fun r r' h ↦ hinj _ (hσ t) r r' h)
      (fun r ↦ ((hc.differentiable (by simp)) r).hasDerivAt)
      (himm _ (hσ t)) (p := 0) (e := ((0 : ℝ), (1 : ℝ))) (by simp)
      (R := |δ| + 1) fun r hr ↦ ?_
    have : r ≤ δ ∨ 1 - δ ≤ r := by
      rcases le_abs'.1 hr with h | h
      · left; linarith [neg_abs_le δ]
      · right; linarith [neg_abs_le δ]
    simp [hGdef, hends _ (hσ t) _ this]
  obtain ⟨X, K, -, -, hX, hXv⟩ := exists_ambientVelocityField (n := n + 1) (m := n) hG hslice
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (a := 0) (b := 1)
    (fun t ht x _ ↦ by simp [hGdef, Real.smoothTransition.zero_of_nonpos ht])
    (fun t ht x _ ↦ by simp [hGdef, Real.smoothTransition.one_of_one_le ht]) le_rfl
  refine ⟨X, ?_, fun t r hr ↦ hasDerivAt_iff_hasFDerivAt.2 (hXv t r hr).hasFDerivAt⟩
  have h := (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)).comp hX
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  exact h

/-- Where the arcs do not move, near a time `t ∉ [0, 1]` or at a parameter `r ∉ [δ, 1 - δ]`,
their velocity vanishes. -/
private theorem hasDerivAt_arc_zero
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, r ≤ δ ∨ 1 - δ ≤ r → γ (s, r) = (0, r))
    {t r : ℝ} (h : ¬(t ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc δ (1 - δ))) :
    HasDerivAt (fun s ↦ γ (Real.smoothTransition s, r)) 0 t := by
  by_cases hr : r ∈ Icc δ (1 - δ)
  · have ht : t < 0 ∨ 1 < t := by
      by_contra! h'
      exact h ⟨⟨h'.1, h'.2⟩, hr⟩
    rcases ht with ht | ht
    · refine (hasDerivAt_const t (γ (0, r))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hs)]
    · refine (hasDerivAt_const t (γ (1, r))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [Real.smoothTransition.one_of_one_le (le_of_lt hs)]
  · have hr' : r ≤ δ ∨ 1 - δ ≤ r := by
      simp only [mem_Icc, not_and_or, not_le] at hr
      rcases hr with hr | hr
      · exact Or.inl hr.le
      · exact Or.inr hr.le
    have hconst : (fun s ↦ γ (Real.smoothTransition s, r)) = fun _ ↦ ((0 : ℝ), r) :=
      funext fun s ↦
        hends _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ _ hr'
    rw [hconst]
    exact hasDerivAt_const t ((0 : ℝ), r)

/-! ### A cutoff separating the arcs from their translates -/

/-- The arcs over the unit square of times and parameters are uniformly bounded in `x`. -/
private theorem exists_bound_arc (hγ : Continuous γ) :
    ∃ B, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, |(γ (s, r)).1| ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image hγ).isBounded.exists_norm_le
  exact ⟨B, fun s hs r hr ↦ by
    simpa [Real.norm_eq_abs] using (norm_fst_le (γ (s, r))).trans (hB _ ⟨(s, r), ⟨hs, hr⟩, rfl⟩)⟩

/-- The moving part of the arcs, over the parameters `r ∈ [δ, 1 - δ]`, stays a positive distance
away from both boundary lines of the strip. -/
private theorem exists_pos_arc_mem_Icc (hγ : Continuous γ) (hδ : 0 < δ)
    (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, (γ (s, r)).2 ∈ Ioo 0 1) :
    ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc δ (1 - δ),
      (γ (s, r)).2 ∈ Icc (2 * ε) (1 - 2 * ε) := by
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc δ (1 - δ)
  have hmem : ∀ q ∈ K, (γ q).2 ∈ Ioo 0 1 := fun q hq ↦
    hstrip q.1 hq.1 q.2 ⟨hδ.trans_le hq.2.1, hq.2.2.trans_lt (by linarith)⟩
  rcases K.eq_empty_or_nonempty with hK | hK
  · exact ⟨1, one_pos, fun s hs r hr ↦ by simpa [K, hK] using (show (s, r) ∈ K from ⟨hs, hr⟩)⟩
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK
    (Continuous.continuousOn (f := fun q ↦ min (γ q).2 (1 - (γ q).2)) (by fun_prop))
  have hpos : 0 < min (γ q₀).2 (1 - (γ q₀).2) := by
    have := hmem q₀ hq₀
    exact lt_min this.1 (by linarith [this.2])
  refine ⟨min (γ q₀).2 (1 - (γ q₀).2) / 2, by positivity, fun s hs r hr ↦ ?_⟩
  have h := hmin (show (s, r) ∈ K from ⟨hs, hr⟩)
  simp only [mem_ofPred_eq] at h
  constructor <;> linarith [min_le_left (γ (s, r)).2 (1 - (γ (s, r)).2),
    min_le_right (γ (s, r)).2 (1 - (γ (s, r)).2)]

/-- Two points of the arcs at equal times are never nonzero integer translates of each other. -/
private theorem arc_ne_translate
    (htrans : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r' (k : ℤ), γ (s, r) = γ (s, r') + ((k : ℝ), 0) → r = r')
    (t r r' : ℝ) {k : ℤ} (hk : k ≠ 0) :
    γ (Real.smoothTransition t, r) ≠ γ (Real.smoothTransition t, r') + ((k : ℝ), 0) := by
  intro he
  have hrr := htrans _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ r r' k he
  subst hrr
  have hk0 : (k : ℝ) = 0 := by simpa using congrArg Prod.fst he
  exact hk (by exact_mod_cast hk0)

/-- **A cutoff separating the arcs from their translates.** A smooth function `χ`, supported in
a box of times in `(-1, 2)`, of bounded `x` and of heights in `(ε, 1 - ε)`, which is `1` on the
moving part of the arcs over the times `t ∈ [0, 1]` and vanishes on their nonzero integer
translates in `x` at every time. -/
private theorem exists_cutoff_arc (hγ : Continuous γ) (hδ : 0 < δ)
    (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, (γ (s, r)).2 ∈ Ioo 0 1)
    (htrans : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r' (k : ℤ), γ (s, r) = γ (s, r') + ((k : ℝ), 0) → r = r') :
    ∃ (χ : ℝ × (ℝ × ℝ) → ℝ) (ε B : ℝ), 0 < ε ∧ ContDiff ℝ n χ ∧
      (∀ q, χ q ≠ 0 → q.1 ∈ Ioo (-1) 2 ∧ q.2.1 ∈ Ioo (-B) B ∧ q.2.2 ∈ Ioo ε (1 - ε)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc δ (1 - δ), χ (t, γ (Real.smoothTransition t, r)) = 1) ∧
      ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, k ≠ 0 →
        χ (t, γ (Real.smoothTransition t, r) + ((k : ℝ), 0)) = 0 := by
  obtain ⟨B, hB⟩ := exists_bound_arc hγ
  obtain ⟨ε, hε, hεγ⟩ := exists_pos_arc_mem_Icc hγ hδ hstrip
  have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσc : Continuous fun q : ℝ × ℝ ↦ γ (Real.smoothTransition q.1, q.2) :=
    hγ.comp ((Real.smoothTransition.continuous.comp continuous_fst).prodMk continuous_snd)
  -- The arcs at the times `t ∈ [0, 1]` and parameters `r ∈ [δ, 1 - δ]`, in space-time.
  set Γ := (fun q : ℝ × ℝ ↦ (q.1, γ (Real.smoothTransition q.1, q.2))) ''
    (Icc 0 1 ×ˢ Icc δ (1 - δ))
  -- Their translates by `0 < |k| ≤ ⌈2 B⌉ + 1` at the times `t ∈ [-1, 2]`; the others miss the box.
  set D := ⋃ k ∈ (Finset.Icc (-(⌈2 * B⌉ + 1)) (⌈2 * B⌉ + 1)).erase 0,
    (fun q : ℝ × ℝ ↦ (q.1, γ (Real.smoothTransition q.1, q.2) + ((k : ℝ), 0))) ''
      (Icc (-1) 2 ×ˢ Icc 0 1)
  have hD : IsClosed D := (Finset.isCompact_biUnion _ fun k _ ↦
    (isCompact_Icc.prod isCompact_Icc).image
      (continuous_fst.prodMk (hσc.add continuous_const))).isClosed
  set U := (Ioo (-1 : ℝ) 2 ×ˢ (Ioo (-(B + 1)) (B + 1) ×ˢ Ioo ε (1 - ε))) \ D
  have hΓU : Γ ⊆ U := by
    rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
    have hy := hεγ _ (hσ t) r hr
    have hx := abs_le.1 (hB _ (hσ t) r ⟨hδ.le.trans hr.1, hr.2.trans (by linarith)⟩)
    refine ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    simp only [D, mem_iUnion, mem_image]
    rintro ⟨k, hk, ⟨t', r'⟩, -, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    exact arc_ne_translate htrans t' r r' (Finset.mem_erase.1 hk).1 he.symm
  have hU : IsOpen U := (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).sdiff hD
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := n) hU
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_fst.prodMk hσc)).isClosed hΓU
  refine ⟨χ, ε, B + 1, hε, hχ, fun q hq ↦ ?_, fun t ht r hr ↦ (hone _).1 ⟨(t, r), ⟨ht, hr⟩, rfl⟩,
    fun t r hr k hk ↦ ?_⟩
  · have hq' : q ∈ U := hsupp ▸ hq
    exact ⟨hq'.1.1, hq'.1.2.1, hq'.1.2.2⟩
  · by_contra hne
    obtain ⟨⟨ht, hx, -⟩, hD'⟩ : _ ∈ U := hsupp ▸ (show _ ∈ support χ from hne)
    refine hD' (mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hk, ?_⟩))
      ⟨(t, r), ⟨⟨ht.1.le, ht.2.le⟩, hr⟩, rfl⟩)
    -- Only boundedly many translates of the arcs meet the box.
    simp only [Prod.fst_add, mem_Ioo] at hx
    have hb := abs_le.1 (hB _ (hσ t) r hr)
    have hc := Int.le_ceil (2 * B)
    have h₁ : k < ⌈2 * B⌉ + 1 := by exact_mod_cast (show (k : ℝ) < ⌈2 * B⌉ + 1 by linarith)
    have h₂ : -(⌈2 * B⌉ + 1) < k := by
      exact_mod_cast (show -(⌈2 * B⌉ + 1 : ℝ) < k by linarith)
    rw [Finset.mem_Icc]
    constructor <;> omega

/-! ### The periodic velocity field -/

/-- **The periodized cut-off field.** For a `C^n` field `X` and a cutoff `χ` as in
`exists_cutoff_arc`, the periodization `Y` in `x` of `χ • X` is `C^n` and periodic in `x`, it is
nonzero only at times in `(-1, 2)` and heights in `(ε, 1 - ε)`, and on the arcs it is `χ • X`. -/
private theorem exists_periodize_arc {X : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hX : ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ X q.1 q.2) {χ : ℝ × (ℝ × ℝ) → ℝ} {ε B : ℝ}
    (hχ : ContDiff ℝ n χ)
    (hχs : ∀ q, χ q ≠ 0 → q.1 ∈ Ioo (-1) 2 ∧ q.2.1 ∈ Ioo (-B) B ∧ q.2.2 ∈ Ioo ε (1 - ε))
    (hχ0 : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, k ≠ 0 →
      χ (t, γ (Real.smoothTransition t, r) + ((k : ℝ), 0)) = 0) :
    ∃ Y : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ Y q.1 q.2) ∧
      (∀ t p, Y t (p + (1, 0)) = Y t p) ∧
      (∀ t p, Y t p ≠ 0 → t ∈ Ioo (-1) 2 ∧ p.2 ∈ Ioo ε (1 - ε)) ∧
      ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, Y t (γ (Real.smoothTransition t, r)) =
        χ (t, γ (Real.smoothTransition t, r)) • X t (γ (Real.smoothTransition t, r)) := by
  -- The cut-off field, with `x` moved to the last coordinate.
  set h : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun z ↦ χ (z.1.1, (z.2, z.1.2)) • X z.1.1 (z.2, z.1.2) with hdef
  have hL : ContDiff ℝ n fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1, (z.2, z.1.2)) := by fun_prop
  have hh : ∀ z, h z ≠ 0 → z.2 ∈ Ioo (-B) B := fun z hz ↦ (hχs _ (left_ne_zero_of_smul hz)).2.1
  refine ⟨fun t p ↦ periodizeSnd h ((t, p.2), p.1),
    (contDiff_periodizeSnd ((hχ.comp hL).smul (hX.comp hL)) hh).comp (by fun_prop),
    fun t p ↦ by simp [periodizeSnd_add_one], fun t p hp ↦ ?_, fun t r hr ↦ ?_⟩
  · -- A nonzero value comes from a nonzero term of the periodization.
    by_contra hcon
    refine hp ((periodizeSnd_apply _ _).trans ((tsum_congr fun k ↦ ?_).trans tsum_zero))
    by_contra hk
    have := hχs _ (left_ne_zero_of_smul hk)
    exact hcon ⟨this.1, this.2.2⟩
  · -- On the arc only the untranslated term is nonzero.
    dsimp only
    rw [periodizeSnd_apply, tsum_eq_single 0 fun k hk ↦ ?_]
    · simp [hdef]
    · have hpt : (t, ((γ (Real.smoothTransition t, r)).1 + k,
          (γ (Real.smoothTransition t, r)).2)) =
          (t, γ (Real.smoothTransition t, r) + ((k : ℝ), 0)) := by
        simp [Prod.ext_iff]
      simp only [hdef, hpt, hχ0 t r hr k hk, zero_smul]

/-- A field nonzero only at times in `(-1, 2)` and heights in `(ε, 1 - ε)` has, after an integer
translation in `x`, its support in a compact box. -/
private theorem exists_int_add_mem_of_mem_tsupport {Y : ℝ → ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
    (hYne : ∀ t p, Y t p ≠ 0 → t ∈ Ioo (-1) 2 ∧ p.2 ∈ Ioo ε (1 - ε)) :
    ∀ q ∈ tsupport (fun q : ℝ × (ℝ × ℝ) ↦ Y q.1 q.2), ∃ m : ℤ,
      q + m • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) ∈
        Icc (-1 : ℝ) 2 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc ε (1 - ε)) := by
  intro q hq
  have hsub : tsupport (fun q : ℝ × (ℝ × ℝ) ↦ Y q.1 q.2) ⊆
      Icc (-1 : ℝ) 2 ×ˢ (univ ×ˢ Icc ε (1 - ε)) :=
    closure_minimal (fun q hq ↦ by
      obtain ⟨h₁, h₂⟩ := hYne _ _ hq
      exact ⟨Ioo_subset_Icc_self h₁, mem_univ _, Ioo_subset_Icc_self h₂⟩)
      (isClosed_Icc.prod (isClosed_univ.prod isClosed_Icc))
  obtain ⟨h₁, -, h₂⟩ := hsub hq
  obtain ⟨t, x, y⟩ := q
  refine ⟨-⌊x⌋, ?_⟩
  have hfl := Int.floor_le x
  have hfl' := Int.lt_floor_add_one x
  simp only [mem_prod, mem_Icc] at h₁ h₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [smul_zero, add_zero, zsmul_eq_mul, mul_one, Int.cast_neg]
  exact ⟨h₁, ⟨by linarith, by linarith⟩, h₂⟩

/-- **The periodic velocity field.** A globally Lipschitz `C^n` field `Y` on the plane, depending
on the time, periodic in `x`, vanishing near both boundary lines of the strip, along which every
point `γ (σ t, r)` of the reparametrized arcs moves. It is the periodization in `x` of the cut-off
velocity field `χ • X`. -/
private theorem exists_periodic_velocity_arc (hn : 1 ≤ n) (hγ : ContDiff ℝ (n + 1) γ)
    (hδ : 0 < δ)
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, r ≤ δ ∨ 1 - δ ≤ r → γ (s, r) = (0, r))
    (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, (γ (s, r)).2 ∈ Ioo 0 1)
    (htrans : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r' (k : ℤ), γ (s, r) = γ (s, r') + ((k : ℝ), 0) → r = r')
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, deriv (fun r ↦ γ (s, r)) r ≠ 0) :
    ∃ (Y : ℝ → ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0) (ε : ℝ), 0 < ε ∧
      LipschitzWith K (fun q : ℝ × (ℝ × ℝ) ↦ Y q.1 q.2) ∧
      (ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ Y q.1 q.2) ∧ (∀ t p, Y t (p + (1, 0)) = Y t p) ∧
      (∀ t p, p.2 ≤ ε ∨ 1 - ε ≤ p.2 → Y t p = 0) ∧
      ∀ t r, HasDerivAt (fun s ↦ γ (Real.smoothTransition s, r))
        (Y t (γ (Real.smoothTransition t, r))) t := by
  obtain ⟨X, hX, hXv⟩ := exists_velocity_arc hγ hends
    (fun s hs r r' h ↦ htrans s hs r r' 0 (by
      rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]
      exact h)) himm
  obtain ⟨χ, ε, B, hε, hχ, hχs, hχ1, hχ0⟩ :=
    exists_cutoff_arc (n := n) hγ.continuous hδ hstrip htrans
  obtain ⟨Y, hYc, hYper, hYne, hYarc⟩ := exists_periodize_arc hX hχ hχs hχ0
  have hYzero (t : ℝ) (p : ℝ × ℝ) (hp : p.2 ≤ ε ∨ 1 - ε ≤ p.2) : Y t p = 0 := by
    by_contra hne
    have := (hYne t p hne).2
    rcases hp with hp | hp <;> linarith [this.1, this.2]
  obtain ⟨K, hK⟩ := Function.Periodic.exists_lipschitzWith_of_isCompact
    (c := ((0 : ℝ), ((1 : ℝ), (0 : ℝ))))
    (fun q ↦ by simp only [Prod.fst_add, Prod.snd_add, add_zero]; exact hYper q.1 q.2)
    (hYc.of_le (by exact_mod_cast hn))
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := ε) (b := 1 - ε))))
    (exists_int_add_mem_of_mem_tsupport hYne)
  refine ⟨Y, K, ε, hε, hK, hYc, hYper, hYzero, fun t r ↦ ?_⟩
  by_cases hr : r ∈ Icc (0 : ℝ) 1
  · rw [hYarc t r hr]
    by_cases hm : t ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc δ (1 - δ)
    · rw [hχ1 t hm.1 r hm.2, one_smul]
      exact hXv t r hr
    · have h0 := hasDerivAt_arc_zero hends hm
      rw [(hXv t r hr).unique h0, smul_zero]
      exact h0
  · -- Off `[0, 1]` the arcs are the fixed vertical line, outside the strip.
    have hr0 : r < 0 ∨ 1 < r := by
      simp only [mem_Icc, not_and_or, not_le] at hr
      exact hr
    have hr' : r ≤ δ ∨ 1 - δ ≤ r := hr0.imp (fun h ↦ by linarith) fun h ↦ by linarith
    have hσ (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    have hconst : (fun s ↦ γ (Real.smoothTransition s, r)) = fun _ ↦ ((0 : ℝ), r) :=
      funext fun s ↦ hends _ (hσ s) _ hr'
    rw [hconst, hends _ (hσ t) _ hr', hYzero t _ (hr0.imp (fun h ↦ by dsimp only; linarith)
      fun h ↦ by dsimp only; linarith)]
    exact hasDerivAt_const _ _

/-! ### The ambient isotopy -/

/-- **An isotopy of arcs across the strip extends to the plane, commuting with the deck
translation and fixing collars of both boundary lines.** Let `γ (s, ·)`, `s ∈ [0, 1]`, be arcs in
the plane, jointly `C^(n+1)` in `(s, r)` with `n ≥ 1`, starting at the vertical line
`γ (0, r) = (0, r)` and equal to it for the parameters `r ≤ δ` and `r ≥ 1 - δ`, where `0 < δ`.
Suppose every arc `γ (s, ·)` is an immersion, crosses the open strip `ℝ × (0, 1)` for
`r ∈ (0, 1)`, and meets none of its integer translates `γ (s, ·) + (k, 0)`, `k ≠ 0`, nor itself
twice. Read in the closed annulus `(ℝ / ℤ) × [0, 1]`, this is an isotopy of embedded arcs joining
the two boundary circles, fixed near its endpoints. Then there are `C^n` diffeomorphisms `k t` of
the plane, jointly `C^n` in `(t, p)` together with their inverses, with `k 0 = id`, each commuting
with the deck translation `(x, y) ↦ (x + 1, y)` and equal to the identity on the collars
`y ≤ ε` and `y ≥ 1 - ε` for some `ε > 0`, which carry the segment onto the arcs:

`k t (0, r) = γ (σ t, r)`,

where `σ` is the smooth change of time `Real.smoothTransition`, which is `0` for `t ≤ 0` and `1`
for `t ≥ 1`. In particular `k 1` carries the segment `{0} × [0, 1]` onto the final arc
`γ (1, ·)`, and `(k 1)⁻¹` carries that arc back onto the segment. -/
theorem exists_diffeomorph_apply_eq_of_arc_isotopy (hn : 1 ≤ n) (hγ : ContDiff ℝ (n + 1) γ)
    (hδ : 0 < δ)
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, r ≤ δ ∨ 1 - δ ≤ r → γ (s, r) = (0, r))
    (hzero : ∀ r, γ (0, r) = (0, r))
    (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, (γ (s, r)).2 ∈ Ioo 0 1)
    (htrans : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r' (k : ℤ), γ (s, r) = γ (s, r') + ((k : ℝ), 0) → r = r')
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, deriv (fun r ↦ γ (s, r)) r ≠ 0) :
    ∃ ε > 0, ∃ k : ℝ → (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      (ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ k q.1 q.2) ∧
      (ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ (k q.1).symm q.2) ∧
      (∀ p, k 0 p = p) ∧ (∀ t p, k t (p + (1, 0)) = k t p + (1, 0)) ∧
      (∀ t p, p.2 ≤ ε ∨ 1 - ε ≤ p.2 → k t p = p) ∧
      ∀ t r, k t (0, r) = γ (Real.smoothTransition t, r) := by
  obtain ⟨Y, K, ε, hε, hYK, hY, hYper, hYzero, hYv⟩ :=
    exists_periodic_velocity_arc hn hγ hδ hends hstrip htrans himm
  have hS := lipschitzWith_timeDependentSuspension hYK
  -- The time-dependent flow of the periodic velocity field, from time `0`.
  let k (t : ℝ) : (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    ⟨⟨timeDependentFlow Y hS 0 t, timeDependentFlow Y hS t 0,
      leftInverse_timeDependentFlow Y hS 0 t, rightInverse_timeDependentFlow Y hS 0 t⟩,
      (contDiff_timeDependentFlow_apply hS hY 0 t).contMDiff,
      (contDiff_timeDependentFlow_apply hS hY t 0).contMDiff⟩
  have hk (t : ℝ) : ⇑(k t) = timeDependentFlow Y hS 0 t := rfl
  have hks (t : ℝ) : ⇑(k t).symm = timeDependentFlow Y hS t 0 := rfl
  have hjoint := contDiff_timeDependentFlow hS hY
  refine ⟨ε, hε, k, ?_, ?_, fun p ↦ timeDependentFlow_self Y hS 0 p,
    fun t p ↦ timeDependentFlow_add_const Y hS hYper 0 t p, fun t p hp ↦ ?_, fun t r ↦ ?_⟩
  · simpa only [hk, Function.comp_def] using hjoint.comp
      (by fun_prop : ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ (((0 : ℝ), q.1), q.2))
  · simpa only [hks, Function.comp_def] using hjoint.comp
      (by fun_prop : ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) ↦ ((q.1, (0 : ℝ)), q.2))
  · -- The field vanishes on the collars, so their points are stationary.
    rw [hk]
    exact (eq_timeDependentFlow Y hS (y := fun _ ↦ p)
      (fun s ↦ by simpa only [hYzero s p hp] using hasDerivAt_const s p) 0 t).symm
  · -- The arcs move along the field, starting from the segment.
    have h := eq_timeDependentFlow Y hS (y := fun s ↦ γ (Real.smoothTransition s, r))
      (fun s ↦ hYv s r) 0 t
    rw [Real.smoothTransition.zero, hzero] at h
    rw [hk, ← h]

end TauCeti

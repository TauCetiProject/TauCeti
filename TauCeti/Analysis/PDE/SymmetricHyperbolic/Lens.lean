/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lens functions and periodised moving cones

Local uniqueness for a quasilinear symmetric hyperbolic system is proved by an energy estimate on
a *lens*, the region `{φ > 0}` of a slab `[t₁, t₂] × E` cut out by a function `φ` whose inward
conormal `-dφ` is a causal covector for the solution. Solutions periodic under a group `Λ` of
spatial translations are handled through `Λ`-periodic `φ`, and the energy is integrated over a
fundamental domain, which needs `{φ > 0}` to be relatively compact modulo `Λ`. Such a `φ` is a
*lens function* (`TauCeti.IsLensFunction`).

The basic lens functions are the *periodised moving cones*

    φ(t, x) = R - ‖x - x₀ - (t - t₀) w‖_{E/Λ} - M (t - t₀),

where `‖y‖_{E/Λ} = inf_{ℓ ∈ Λ} ‖y - ℓ‖` is the quotient norm, so that `φ` is the supremum over
`ℓ ∈ Λ` of the cones `R - ‖x - ℓ - x₀ - (t - t₀) w‖ - M (t - t₀)` with apex moving at velocity
`w` and shrinking at speed `M`. For `Λ = 0` this is the single moving cone.

The main results are:

* `TauCeti.isLensFunction_periodizedMovingCone`: a periodised moving cone is a lens function on
  every slab of a proper space;
* `TauCeti.periodizedMovingCone_pos_iff`: its positive set at time `t` is the union of the
  `Λ`-translates of the ball of radius `R - M (t - t₀)` about `x₀ + (t - t₀) w`;
* `TauCeti.mul_norm_fderiv_comp_inr_le_of_eventually_le`: if `0 ≤ M` and `φ` lies above the
  backward cone `φ(q) - ‖ξ - τ w‖ - M τ` near `q`, then `-dφ(q)` satisfies
  `M ‖dφ(q)|_E‖ ≤ -dφ(q)(1, w)`, the defining inequality of the covectors tested by a round cone
  of speed `M` about `w`; this holds at every point, with `dφ(q) = 0` where `φ` is not
  differentiable;
* `TauCeti.QuasilinearSystem.Dominates.posSemidef_neg_symbol_fderiv_periodizedMovingCone`: if
  the round cone `(M, w)` dominates a quasilinear symmetric hyperbolic system at a state `U`,
  then the symbol `σ(U; dφ)` of the periodised moving cone is negative semidefinite at every
  point, so that the cone is spacelike for every solution whose states are dominated by `(M, w)`.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1, the energy method for symmetric hyperbolic
  systems, whose localisation to cones these functions serve.
-/

public section

open Set Filter Topology ContinuousLinearMap
open scoped NNReal

namespace TauCeti

variable {E : Type*}

/-! ### Lens functions -/

section Lens

variable [NormedAddCommGroup E]

/-- A *lens function* on the slab `[t₁, t₂] × E` for a group `Λ` of spatial periods: a function
`φ` that is Lipschitz on the slab, `Λ`-periodic in space there, and whose positive set
`{φ > 0}` in the slab is covered by the `Λ`-translates of one compact set, that is, is relatively
compact modulo `Λ`. Its *lens* is the positive set `{(t, x) ∈ [t₁, t₂] × E : φ(t, x) > 0}`. -/
structure IsLensFunction (Λ : AddSubgroup E) (t₁ t₂ : ℝ) (φ : ℝ × E → ℝ) : Prop where
  /-- The function is Lipschitz on the slab. -/
  exists_lipschitzOnWith : ∃ C, LipschitzOnWith C φ (Icc t₁ t₂ ×ˢ univ)
  /-- The function is invariant under the spatial translations by `Λ` on the slab. -/
  periodic : ∀ ℓ ∈ Λ, ∀ t ∈ Icc t₁ t₂, ∀ x, φ (t, x + ℓ) = φ (t, x)
  /-- The positive set in the slab is covered by the `Λ`-translates of a compact set. -/
  exists_isCompact : ∃ K : Set (ℝ × E), IsCompact K ∧
    ∀ t ∈ Icc t₁ t₂, ∀ x, 0 < φ (t, x) → ∃ ℓ ∈ Λ, (t, x - ℓ) ∈ K

namespace IsLensFunction

variable {Λ : AddSubgroup E} {t₁ t₂ : ℝ} {φ ψ : ℝ × E → ℝ}

/-- The maximum of two lens functions, whose lens is the union of their lenses, is a lens
function. -/
protected theorem max (hφ : IsLensFunction Λ t₁ t₂ φ) (hψ : IsLensFunction Λ t₁ t₂ ψ) :
    IsLensFunction Λ t₁ t₂ fun q ↦ max (φ q) (ψ q) where
  exists_lipschitzOnWith := by
    obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith
    obtain ⟨C', hC'⟩ := hψ.exists_lipschitzOnWith
    refine ⟨max C C', ?_⟩
    rw [lipschitzOnWith_iff_restrict] at hC hC' ⊢
    exact hC.max hC'
  periodic ℓ hℓ t ht x := by rw [hφ.periodic ℓ hℓ t ht x, hψ.periodic ℓ hℓ t ht x]
  exists_isCompact := by
    obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact
    obtain ⟨K', hK', hψK'⟩ := hψ.exists_isCompact
    refine ⟨K ∪ K', hK.union hK', fun t ht x hx ↦ ?_⟩
    rcases lt_max_iff.1 hx with hx | hx
    · obtain ⟨ℓ, hℓ, hK⟩ := hφK t ht x hx
      exact ⟨ℓ, hℓ, Or.inl hK⟩
    · obtain ⟨ℓ, hℓ, hK'⟩ := hψK' t ht x hx
      exact ⟨ℓ, hℓ, Or.inr hK'⟩

/-- The minimum of a lens function and a function that is Lipschitz and `Λ`-periodic on the slab
is a lens function; its lens is the part of the lens of `φ` where `ψ > 0`. In particular the
minimum of two lens functions, whose lens is the intersection of their lenses, is a lens
function: apply this to `hψ.exists_lipschitzOnWith` and `hψ.periodic`. -/
protected theorem min (hφ : IsLensFunction Λ t₁ t₂ φ)
    (hψL : ∃ C, LipschitzOnWith C ψ (Icc t₁ t₂ ×ˢ univ))
    (hψp : ∀ ℓ ∈ Λ, ∀ t ∈ Icc t₁ t₂, ∀ x, ψ (t, x + ℓ) = ψ (t, x)) :
    IsLensFunction Λ t₁ t₂ fun q ↦ min (φ q) (ψ q) where
  exists_lipschitzOnWith := by
    obtain ⟨C, hC⟩ := hφ.exists_lipschitzOnWith
    obtain ⟨C', hC'⟩ := hψL
    refine ⟨max C C', ?_⟩
    rw [lipschitzOnWith_iff_restrict] at hC hC' ⊢
    exact hC.min hC'
  periodic ℓ hℓ t ht x := by rw [hφ.periodic ℓ hℓ t ht x, hψp ℓ hℓ t ht x]
  exists_isCompact := by
    obtain ⟨K, hK, hφK⟩ := hφ.exists_isCompact
    exact ⟨K, hK, fun t ht x hx ↦ hφK t ht x (lt_min_iff.1 hx).1⟩

end IsLensFunction

end Lens

/-! ### Periodised moving cones -/

section MovingCone

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *periodised moving cone* `φ(t, x) = R - ‖x - x₀ - (t - t₀) w‖_{E/Λ} - M (t - t₀)` with
apex `(t₀, x₀)`, radius `R` at time `t₀`, velocity `w` and speed `M`, for a group `Λ` of spatial
periods. Here `‖·‖_{E/Λ}` is the quotient norm, the distance to `Λ`; so `φ` is the supremum over
`ℓ ∈ Λ` of the moving cones `R - ‖x - ℓ - x₀ - (t - t₀) w‖ - M (t - t₀)`
(`periodizedMovingCone_eq_ciSup`), and for `Λ = 0` it is the single moving cone
(`periodizedMovingCone_bot`). -/
noncomputable def periodizedMovingCone (Λ : AddSubgroup E) (t₀ : ℝ) (x₀ w : E) (R M : ℝ)
    (q : ℝ × E) : ℝ :=
  R - ‖((q.2 - x₀ - (q.1 - t₀) • w : E) : E ⧸ Λ)‖ - M * (q.1 - t₀)

variable {Λ : AddSubgroup E} {t₀ : ℝ} {x₀ w : E} {R M : ℝ}

/-- The defining formula of the periodised moving cone. -/
theorem periodizedMovingCone_apply (q : ℝ × E) :
    periodizedMovingCone Λ t₀ x₀ w R M q =
      R - ‖((q.2 - x₀ - (q.1 - t₀) • w : E) : E ⧸ Λ)‖ - M * (q.1 - t₀) := (rfl)

/-- Without periods, the periodised moving cone is the moving cone
`R - ‖x - x₀ - (t - t₀) w‖ - M (t - t₀)`. -/
@[simp]
theorem periodizedMovingCone_bot (t : ℝ) (x : E) :
    periodizedMovingCone ⊥ t₀ x₀ w R M (t, x) = R - ‖x - x₀ - (t - t₀) • w‖ - M * (t - t₀) := by
  rw [periodizedMovingCone_apply, QuotientAddGroup.norm_mk, AddSubgroup.coe_bot,
    Metric.infDist_singleton, dist_zero_right]

/-- The periodised moving cone is the supremum over `ℓ ∈ Λ` of the moving cones with apexes
`(t₀, x₀ + ℓ)`. -/
theorem periodizedMovingCone_eq_ciSup (t : ℝ) (x : E) :
    periodizedMovingCone Λ t₀ x₀ w R M (t, x) =
      ⨆ ℓ : Λ, (R - ‖x - ℓ - x₀ - (t - t₀) • w‖ - M * (t - t₀)) := by
  set y := x - x₀ - (t - t₀) • w
  have hterm (ℓ : Λ) : x - ℓ - x₀ - (t - t₀) • w = y - ℓ := by simp only [y]; abel
  have hle (ℓ : Λ) : R - ‖x - ℓ - x₀ - (t - t₀) • w‖ - M * (t - t₀) ≤
      periodizedMovingCone Λ t₀ x₀ w R M (t, x) := by
    have hmk : ((y - ℓ : E) : E ⧸ Λ) = (y : E ⧸ Λ) :=
      (QuotientAddGroup.eq).2 (by simp)
    have := QuotientAddGroup.norm_mk_le_norm (S := Λ) (m := y - ℓ)
    rw [hmk] at this
    rw [periodizedMovingCone_apply, hterm]
    linarith
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (ciSup_le hle)
  obtain ⟨m, hm, hmε⟩ := QuotientAddGroup.exists_norm_mk_lt (S := Λ) (y : E ⧸ Λ) hε
  have hℓ : y - m ∈ Λ := by
    have := (QuotientAddGroup.eq (s := Λ)).1 hm
    rwa [neg_add_eq_sub] at this
  have hlt := le_ciSup (⟨_, forall_mem_range.2 hle⟩ : BddAbove (range fun ℓ : Λ ↦
    R - ‖x - ℓ - x₀ - (t - t₀) • w‖ - M * (t - t₀))) ⟨y - m, hℓ⟩
  rw [hterm, sub_sub_cancel] at hlt
  rw [periodizedMovingCone_apply]
  linarith

/-- The periodised moving cone is invariant under spatial translations by its periods. -/
theorem periodizedMovingCone_add_of_mem {ℓ : E} (hℓ : ℓ ∈ Λ) (t : ℝ) (x : E) :
    periodizedMovingCone Λ t₀ x₀ w R M (t, x + ℓ) = periodizedMovingCone Λ t₀ x₀ w R M (t, x) := by
  have : ((x + ℓ - x₀ - (t - t₀) • w : E) : E ⧸ Λ) = ((x - x₀ - (t - t₀) • w : E) : E ⧸ Λ) :=
    (QuotientAddGroup.eq).2 (by convert Λ.neg_mem hℓ using 1; abel)
  rw [periodizedMovingCone_apply, periodizedMovingCone_apply, this]

/-- At time `t`, the periodised moving cone is positive exactly on the `Λ`-translates of the open
ball of radius `R - M (t - t₀)` about `x₀ + (t - t₀) w`. -/
theorem periodizedMovingCone_pos_iff {t : ℝ} {x : E} :
    0 < periodizedMovingCone Λ t₀ x₀ w R M (t, x) ↔
      ∃ ℓ ∈ Λ, ‖x - ℓ - x₀ - (t - t₀) • w‖ < R - M * (t - t₀) := by
  set y := x - x₀ - (t - t₀) • w
  have hterm (ℓ : E) : x - ℓ - x₀ - (t - t₀) • w = y - ℓ := by simp only [y]; abel
  have hpos : 0 < periodizedMovingCone Λ t₀ x₀ w R M (t, x) ↔
      ‖(y : E ⧸ Λ)‖ < R - M * (t - t₀) := by
    rw [periodizedMovingCone_apply]
    constructor <;> intro h <;> linarith
  rw [hpos, QuotientAddGroup.norm_lt_iff]
  simp_rw [hterm]
  constructor
  · rintro ⟨m, hm, hmr⟩
    refine ⟨y - m, ?_, by rwa [sub_sub_cancel]⟩
    have := (QuotientAddGroup.eq (s := Λ)).1 hm
    rwa [neg_add_eq_sub] at this
  · rintro ⟨ℓ, hℓ, hr⟩
    exact ⟨y - ℓ, (QuotientAddGroup.eq).2 (by simpa using hℓ), hr⟩

/-- The periodised moving cone lies above the backward cone of speed `M` about `w` through each
of its points: `φ(q + h) ≥ φ(q) - ‖ξ - τ w‖ - M τ` for every `h = (τ, ξ)`. -/
theorem sub_le_periodizedMovingCone_add (q h : ℝ × E) :
    periodizedMovingCone Λ t₀ x₀ w R M q - ‖h.2 - h.1 • w‖ - M * h.1 ≤
      periodizedMovingCone Λ t₀ x₀ w R M (q + h) := by
  set y := q.2 - x₀ - (q.1 - t₀) • w
  have hy : (q + h).2 - x₀ - ((q + h).1 - t₀) • w = y + (h.2 - h.1 • w) := by
    simp only [Prod.fst_add, Prod.snd_add, y]
    rw [show q.1 + h.1 - t₀ = (q.1 - t₀) + h.1 by ring, add_smul]
    abel
  have hnorm : ‖((y + (h.2 - h.1 • w) : E) : E ⧸ Λ)‖ ≤ ‖(y : E ⧸ Λ)‖ + ‖h.2 - h.1 • w‖ := by
    rw [QuotientAddGroup.mk_add]
    exact (norm_add_le _ _).trans
      (by linarith [QuotientAddGroup.norm_mk_le_norm (S := Λ) (m := h.2 - h.1 • w)])
  rw [periodizedMovingCone_apply, periodizedMovingCone_apply (q + h), hy, Prod.fst_add]
  linarith

/-- The periodised moving cone is Lipschitz with constant `1 + ‖w‖ + |M|`. -/
theorem lipschitzWith_periodizedMovingCone :
    LipschitzWith (1 + ‖w‖₊ + ‖M‖₊) (periodizedMovingCone Λ t₀ x₀ w R M) := by
  refine LipschitzWith.of_le_add_mul _ fun p q ↦ ?_
  have h := sub_le_periodizedMovingCone_add (Λ := Λ) (t₀ := t₀) (x₀ := x₀) (w := w) (R := R)
    (M := M) p (q - p)
  rw [add_sub_cancel] at h
  have hdist : dist p q = ‖q - p‖ := by rw [dist_comm, dist_eq_norm]
  have h1 : |(q - p).1| ≤ ‖q - p‖ := by simpa using norm_fst_le (q - p)
  have h2 : ‖(q - p).2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  have h3 : ‖(q - p).2 - (q - p).1 • w‖ ≤ ‖(q - p).2‖ + |(q - p).1| * ‖w‖ := by
    simpa [norm_smul] using norm_sub_le (q - p).2 ((q - p).1 • w)
  have h4 : M * (q - p).1 ≤ |M| * |(q - p).1| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h5 : |(q - p).1| * ‖w‖ ≤ ‖q - p‖ * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
  have h6 : |M| * |(q - p).1| ≤ |M| * ‖q - p‖ := mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
  push_cast
  rw [hdist, Real.norm_eq_abs]
  nlinarith

/-- A periodised moving cone in a proper space is a lens function on every slab: its positive set
at time `t ∈ [t₁, t₂]` lies in the `Λ`-translates of the ball of radius
`R + (|t₁ - t₀| + |t₂ - t₀|) (‖w‖ + |M|)` about `x₀`. -/
theorem isLensFunction_periodizedMovingCone [ProperSpace E] (Λ : AddSubgroup E) (t₀ : ℝ)
    (x₀ w : E) (R M t₁ t₂ : ℝ) :
    IsLensFunction Λ t₁ t₂ (periodizedMovingCone Λ t₀ x₀ w R M) where
  exists_lipschitzOnWith := ⟨_, lipschitzWith_periodizedMovingCone.lipschitzOnWith⟩
  periodic _ hℓ t _ x := periodizedMovingCone_add_of_mem hℓ t x
  exists_isCompact := by
    refine ⟨Icc t₁ t₂ ×ˢ Metric.closedBall x₀ (R + (|t₁ - t₀| + |t₂ - t₀|) * (‖w‖ + |M|)),
      isCompact_Icc.prod (isCompact_closedBall _ _), fun t ht x hx ↦ ?_⟩
    obtain ⟨ℓ, hℓ, hlt⟩ := periodizedMovingCone_pos_iff.1 hx
    refine ⟨ℓ, hℓ, ht, ?_⟩
    have htt : |t - t₀| ≤ |t₁ - t₀| + |t₂ - t₀| := by
      rw [abs_le]
      constructor
      · linarith [ht.1, neg_abs_le (t₁ - t₀), abs_nonneg (t₂ - t₀)]
      · linarith [ht.2, le_abs_self (t₂ - t₀), abs_nonneg (t₁ - t₀)]
    have hsplit : ‖x - ℓ - x₀‖ ≤ ‖x - ℓ - x₀ - (t - t₀) • w‖ + |t - t₀| * ‖w‖ := by
      simpa [norm_smul] using norm_le_norm_sub_add (x - ℓ - x₀) ((t - t₀) • w)
    have hM : -(M * (t - t₀)) ≤ |t - t₀| * |M| := by
      rw [← abs_mul, mul_comm]
      exact neg_le_abs _
    have hmul : |t - t₀| * (‖w‖ + |M|) ≤ (|t₁ - t₀| + |t₂ - t₀|) * (‖w‖ + |M|) :=
      mul_le_mul_of_nonneg_right htt (by positivity)
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith

end MovingCone

/-! ### Conormals of functions above backward cones -/

section Conormal

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `φ` lies above the backward cone `φ(q) - ‖ξ - τ w‖ - M τ` on a neighbourhood of `q`, with
`M ≥ 0`, then the inward conormal `-dφ(q)` lies in the dual cone of the round cone of speed `M`
about `w`: `M ‖dφ(q)|_E‖ ≤ -dφ(q)(1, w)`. Where `φ` is not differentiable, `fderiv` is `0` and
the inequality is trivial. -/
theorem mul_norm_fderiv_comp_inr_le_of_eventually_le {φ : ℝ × E → ℝ} {q : ℝ × E} {w : E}
    {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ᶠ h in 𝓝 (0 : ℝ × E), φ q - ‖h.2 - h.1 • w‖ - M * h.1 ≤ φ (q + h)) :
    M * ‖(fderiv ℝ φ q).comp (inr ℝ ℝ E)‖ ≤ -fderiv ℝ φ q (1, w) := by
  by_cases hd : DifferentiableAt ℝ φ q
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  -- The restriction of `φ` to a line through `q`, corrected by a linear term.
  have hline (v : ℝ × E) (a : ℝ) :
      HasDerivAt (fun r : ℝ ↦ φ (q + r • v) + a * r) (fderiv ℝ φ q v + a) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ q + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h2 : HasDerivAt (fun r : ℝ ↦ φ (q + r • v)) (fderiv ℝ φ q v) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 := h2.add ((hasDerivAt_id' (0 : ℝ)).const_mul a)
    rw [mul_one] at h3
    exact h3
  have hev (v : ℝ × E) :
      ∀ᶠ r : ℝ in 𝓝 0, φ q - ‖(r • v).2 - (r • v).1 • w‖ - M * (r • v).1 ≤ φ (q + r • v) := by
    have : Tendsto (fun r : ℝ ↦ r • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) := tendsto_id.smul_const v
    rw [zero_smul] at this
    exact this.eventually hφ
  -- Along `(1, w)` the backward cone is the line `φ(q) - M r`, so `dφ(q)(1, w) = -M`.
  have htime : fderiv ℝ φ q (1, w) + M = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hline (1, w) M)
    filter_upwards [hev (1, w)] with r hr
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, sub_self, norm_zero, sub_zero] at hr
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, zero_smul, add_zero, mul_zero]
    linarith
  -- Along `(0, e)` for `r ≥ 0` the backward cone is `φ(q) - ‖e‖ r`, so `-dφ(q)(0, e) ≤ ‖e‖`.
  have hspace (e : E) : -fderiv ℝ φ q (0, e) ≤ ‖e‖ := by
    have hmin : IsLocalMinOn (fun r : ℝ ↦ φ (q + r • ((0 : ℝ), e)) + ‖e‖ * r) (Ici 0) 0 := by
      filter_upwards [nhdsWithin_le_nhds (hev (0, e)), self_mem_nhdsWithin] with r hr hr0
      simp only [Prod.smul_mk, smul_zero, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mem_Ici.1 hr0), mul_zero] at hr
      simp only [Prod.smul_mk, smul_zero, zero_smul, add_zero, mul_zero]
      linarith
    have hseg : segment ℝ (0 : ℝ) (0 + 1) ⊆ Ici 0 := by
      rw [zero_add, segment_eq_Icc zero_le_one]
      exact Icc_subset_Ici_self
    have := hmin.hasFDerivWithinAt_nonneg (hline (0, e) ‖e‖).hasDerivWithinAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset hseg)
    simp only [toSpanSingleton_apply, one_smul] at this
    linarith
  have hnorm : ‖(fderiv ℝ φ q).comp (inr ℝ ℝ E)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun e ↦ ?_
    have hneg := hspace (-e)
    rw [norm_neg, show ((0 : ℝ), -e) = -((0 : ℝ), e) by simp, map_neg, neg_neg] at hneg
    rw [one_mul, comp_apply, inr_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hspace e], hneg⟩
  nlinarith [mul_le_mul_of_nonneg_left hnorm hM]

end Conormal

/-! ### Spacelike moving cones -/

namespace QuasilinearSystem

variable {n N : ℕ} {Q : QuasilinearSystem n N} {U : EuclideanSpace ℝ (Fin N)} {M : ℝ}
  {w : EuclideanSpace ℝ (Fin n)}

/-- If the round cone `(M, w)` dominates the system at `U` and `φ` lies above the backward cone
`φ(q) - ‖ξ - τ w‖ - M τ` near `q`, then the symbol `σ(U; dφ(q))` is negative semidefinite. -/
theorem Dominates.posSemidef_neg_symbol_fderiv (hU : Q.Dominates U M w)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ᶠ h in 𝓝 (0 : ℝ × EuclideanSpace ℝ (Fin n)),
      φ q - ‖h.2 - h.1 • w‖ - M * h.1 ≤ φ (q + h)) :
    (-Q.symbol U (fderiv ℝ φ q)).PosSemidef := by
  obtain ⟨hM, hdom⟩ := (Q.dominates_iff U M w).1 hU
  rw [← Q.symbol_neg]
  refine hdom _ ?_
  simpa [neg_comp] using mul_norm_fderiv_comp_inr_le_of_eventually_le hM.le hφ

/-- A periodised moving cone of speed `M` and velocity `w` is spacelike for the system at every
state `U` at which the round cone `(M, w)` dominates: at every point `q` the symbol
`σ(U; dφ(q))` is negative semidefinite. -/
theorem Dominates.posSemidef_neg_symbol_fderiv_periodizedMovingCone (hU : Q.Dominates U M w)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (R : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    (-Q.symbol U (fderiv ℝ (periodizedMovingCone Λ t₀ x₀ w R M) q)).PosSemidef :=
  hU.posSemidef_neg_symbol_fderiv (Eventually.of_forall (sub_le_periodizedMovingCone_add q))

end QuasilinearSystem

end TauCeti

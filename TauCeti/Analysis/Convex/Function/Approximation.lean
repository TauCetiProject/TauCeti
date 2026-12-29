/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.Convex.Subgradient.Lipschitz

/-!
# Approximating a convex function on a convex set by finite convex functions

Let `f` be a real convex function on a convex subset `D` of a finite-dimensional normed space `V`,
regarded as `+∞` off `D`. It is the limit of an increasing sequence of real, Lipschitz, convex
functions on all of `V`: the sequence is eventually equal to `f` at every relative interior point of
`D` and tends to `+∞` at every point outside the closure of `D`. Only points of the relative
boundary are left out, and these form a null set.

This passes inequalities known for finite convex or concave functions on the whole space to
functions with a convex domain, such as the height functions of a convex body over its projection.

The approximants are the Lipschitz regularizations `infConv f (fun z ↦ k * ‖z‖)`, also called
Pasch–Hausdorff envelopes, for slopes `k` tending to infinity.

## Main statements

* `ConvexOn.exists_monotone_seq_convexOn_univ`: approximation of a convex function on a convex set
  from below;
* `ConcaveOn.exists_antitone_seq_concaveOn_univ`: approximation of a concave function on a convex
  set from above.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, §12.3.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

/-- The approximation theorem on a finite-dimensional inner product space, where subgradients are
vectors. -/
private theorem exists_monotone_seq_convexOn_univ_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f)
    (hD : D.Nonempty) :
    ∃ F : ℕ → E → ℝ, Monotone F ∧ (∀ n, ConvexOn ℝ univ (F n)) ∧
      (∀ n, ∃ K, LipschitzWith K (F n)) ∧ (∀ n, ∀ x ∈ D, F n x ≤ f x) ∧
      (∀ x ∈ intrinsicInterior ℝ D, ∀ᶠ n in atTop, F n x = f x) ∧
      ∀ x ∉ closure D, Tendsto (F · x) atTop atTop := by
  classical
  -- Extend `f` by `⊤`; subgradients exist at the relative interior points of `D`.
  set g : E → EReal := fun x ↦ if x ∈ D then (f x : EReal) else ⊤
  have hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hf
  have hdom : {x | g x ≠ ⊤} = D := setOf_ite_ne_top
  have hsub {x : E} (hx : x ∈ intrinsicInterior ℝ D) : (subdifferential (innerₗ E) g x).Nonempty :=
    nonempty_subdifferential_of_mem_intrinsicInterior hg (ite_ne_bot x) (hdom.symm ▸ hx)
  obtain ⟨x₀, hx₀⟩ := hf.1.intrinsicInterior_nonempty.2 hD
  obtain ⟨p₀, hp₀⟩ := hsub hx₀
  have hk (n : ℕ) : ‖p₀‖ ≤ ‖p₀‖ + n := le_add_of_nonneg_right n.cast_nonneg
  let G : ℕ → E → EReal := fun n ↦ infConv g fun z ↦ (((‖p₀‖ + n) * ‖z‖ : ℝ) : EReal)
  have hbot (n : ℕ) (x : E) : G n x ≠ ⊥ := infConv_mul_norm_ne_bot hp₀ (hk n) x
  have htop (n : ℕ) (x : E) : G n x ≠ ⊤ :=
    infConv_mul_norm_ne_top ((mem_subdifferential_iff _).1 hp₀).2.1 x
  refine ⟨fun n x ↦ (G n x).toReal, fun m n hmn x ↦ ?_,
    fun n ↦ convexOn_toReal_infConv_mul_norm hg hp₀ (hk n),
    fun n ↦ ⟨‖p₀‖₊ + n, by simpa [G] using lipschitzWith_toReal_infConv_mul_norm g (‖p₀‖₊ + n)⟩,
    fun n x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine EReal.toReal_le_toReal (infConv_mono le_rfl (fun z ↦ ?_) x) (hbot m x) (htop n x)
    exact EReal.coe_le_coe (by gcongr)
  · have h : G n x ≤ (f x : EReal) := by
      simpa [G, g, hx] using infConv_le_add_sub g (fun z ↦ (((‖p₀‖ + n) * ‖z‖ : ℝ) : EReal)) x x
    simpa using EReal.toReal_le_toReal h (hbot n x) (EReal.coe_ne_top _)
  · obtain ⟨p, hp⟩ := hsub hx
    filter_upwards [eventually_ge_atTop ⌈‖p‖⌉₊] with n hn
    have hpn : ‖p‖ ≤ ‖p₀‖ + n :=
      ((Nat.le_ceil _).trans (Nat.cast_le.2 hn)).trans (le_add_of_nonneg_left (norm_nonneg _))
    simp only [G, infConv_mul_norm_eq_of_mem_subdifferential hp hpn]
    simp [g, intrinsicInterior_subset hx]
  · have hd : 0 < infDist x D := (infDist_pos_iff_notMem_closure hD).1 hx
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_atTop_add_const_left _ (G 0 x).toReal
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
    have h := infConv_mul_norm_add_mul_infDist_le g ‖p₀‖ n.cast_nonneg x
    rw [hdom] at h
    have h0 : G 0 x = infConv g (fun z ↦ ((‖p₀‖ * ‖z‖ : ℝ) : EReal)) x := by simp [G]
    rw [← h0, ← EReal.coe_toReal (htop 0 x) (hbot 0 x), ← EReal.coe_add] at h
    exact EReal.toReal_le_toReal h (EReal.coe_ne_bot _) (htop n x)

end TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {D : Set V}
  {f : V → ℝ}

/-- **Approximation of a convex function on a convex set by finite convex functions.** A convex
function `f` on a subset `D` of a finite-dimensional normed space has an increasing sequence of
convex Lipschitz functions on the whole space that lie below `f` on `D`, are eventually equal to `f`
at each relative interior point of `D`, and tend to `+∞` at each point outside the closure of `D`.
-/
theorem ConvexOn.exists_monotone_seq_convexOn_univ (hf : ConvexOn ℝ D f) :
    ∃ F : ℕ → V → ℝ, Monotone F ∧ (∀ n, ConvexOn ℝ univ (F n)) ∧
      (∀ n, ∃ K, LipschitzWith K (F n)) ∧ (∀ n, ∀ x ∈ D, F n x ≤ f x) ∧
      (∀ x ∈ intrinsicInterior ℝ D, ∀ᶠ n in atTop, F n x = f x) ∧
      ∀ x ∉ closure D, Tendsto (F · x) atTop atTop := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact ⟨fun n _ ↦ n, fun m n hmn _ ↦ Nat.cast_le.2 hmn, fun n ↦ convexOn_const _ convex_univ,
      fun n ↦ ⟨0, LipschitzWith.const _⟩, by simp, by simp,
      fun _ _ ↦ tendsto_natCast_atTop_atTop⟩
  -- Transport the inner product space case along a linear equivalence with a Euclidean space.
  let e := toEuclidean (E := V)
  have hD' : e.symm ⁻¹' D = e '' D := (e.image_eq_preimage_symm D).symm
  have hf' : ConvexOn ℝ (e '' D) (f ∘ e.symm) :=
    hD' ▸ hf.comp_linearMap e.symm.toLinearEquiv.toLinearMap
  obtain ⟨F, hmono, hconv, hlip, hle, heq, htop⟩ :=
    TauCeti.exists_monotone_seq_convexOn_univ_of_nonempty hf' (hD.image e)
  refine ⟨fun n ↦ F n ∘ e, fun m n hmn x ↦ hmono hmn (e x),
    fun n ↦ (hconv n).comp_linearMap e.toLinearEquiv.toLinearMap, fun n ↦ ?_, fun n x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hlip n
    exact ⟨_, hK.comp e.lipschitzWith⟩
  · simpa using hle n (e x) (mem_image_of_mem e hx)
  · have hex : e x ∈ intrinsicInterior ℝ (e '' D) :=
      e.toContinuousAffineEquiv.intrinsicInterior_image D ▸ mem_image_of_mem e hx
    simpa using heq (e x) hex
  · refine htop (e x) ?_
    rwa [← e.image_closure, e.injective.mem_set_image]

/-- **Approximation of a concave function on a convex set by finite concave functions.** A concave
function `f` on a subset `D` of a finite-dimensional normed space has a decreasing sequence of
concave Lipschitz functions on the whole space that lie above `f` on `D`, are eventually equal to
`f` at each relative interior point of `D`, and tend to `-∞` at each point outside the closure of
`D`. -/
theorem ConcaveOn.exists_antitone_seq_concaveOn_univ (hf : ConcaveOn ℝ D f) :
    ∃ F : ℕ → V → ℝ, Antitone F ∧ (∀ n, ConcaveOn ℝ univ (F n)) ∧
      (∀ n, ∃ K, LipschitzWith K (F n)) ∧ (∀ n, ∀ x ∈ D, f x ≤ F n x) ∧
      (∀ x ∈ intrinsicInterior ℝ D, ∀ᶠ n in atTop, F n x = f x) ∧
      ∀ x ∉ closure D, Tendsto (F · x) atTop atBot := by
  obtain ⟨F, hmono, hconv, hlip, hle, heq, htop⟩ := hf.neg.exists_monotone_seq_convexOn_univ
  refine ⟨fun n ↦ -F n, fun m n hmn ↦ neg_le_neg (hmono hmn), fun n ↦ (hconv n).neg,
    fun n ↦ (hlip n).imp fun K hK ↦ hK.neg, fun n x hx ↦ le_neg_of_le_neg (hle n x hx),
    fun x hx ↦ ?_, fun x hx ↦ tendsto_neg_atTop_atBot.comp (htop x hx)⟩
  filter_upwards [heq x hx] with n hn
  simp [hn]

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.QValued.Differentiability
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Sym.Splitting

/-!
# Rademacher's theorem for multiple-valued maps

A `Q`-valued map `u : E → Sym H Q` between finite-dimensional real normed spaces which is Lipschitz
on a set `B` for Almgren's matching distance, the distance of `Sym H Q`, is strongly differentiable
within `B` at almost every point of `B`
(`LipschitzOnWith.ae_isQStronglyDifferentiableWithinAt_of_mem`), and strongly differentiable at
almost every point of `B` when `B` is open (`IsOpen.ae_isQStronglyDifferentiableAt`). Here and below
almost every refers to any additive Haar measure on `E`. As in Mathlib's `LipschitzOnWith` version
of Rademacher's theorem, the set `B` need not be measurable. Lipschitz bounds near each point of
`B`, with constants depending on the point, suffice
(`LocallyLipschitzOn.ae_isQStronglyDifferentiableWithinAt_of_mem` and
`TauCeti.ae_isQStronglyDifferentiableAt_of_forall_exists_lipschitzOnWith`).

The proof is by induction on `Q`, following De Lellis and Spadaro. Near a point of `B` at which `u`
has two distinct values, `u` splits on `B` into maps with fewer values and no common value, to
which the induction hypothesis applies. On the set `S` of the remaining points `u` is `Q` copies
of a single Lipschitz map, which extends to a Lipschitz map `p` on `E`. For `y ∈ B` the matching
distance of `u y` and `Q` copies of `p y` is at most a constant times the distance from `y` to `S`,
and this distance is `o(‖y - x‖)` as `y → x` for almost every `x ∈ S`. So `Q` copies of the
affine map `y ↦ p x + fderiv ℝ p x (y - x)` approximate `u` to first order at `x` within `B`.

## References

* C. De Lellis, E. N. Spadaro, *Q-valued functions revisited*, Mem. Amer. Math. Soc. 211 (2011),
  no. 991, Theorem 1.13.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Sym
open scoped NNReal Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ H] in
/-- Strong differentiability within `B` at almost every point of a subset `A` may be checked
locally: it suffices that every point of `A` has an open neighbourhood `V` such that the map is
strongly differentiable within `B ∩ V` at almost every point of `B ∩ V`. -/
private theorem ae_isQStronglyDifferentiableWithinAt_of_locally {Q : ℕ} {A B : Set E} (hAB : A ⊆ B)
    {u : E → Sym H Q} (h : ∀ x ∈ A, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ᵐ y ∂μ, y ∈ B ∩ V → IsQStronglyDifferentiableWithinAt ℝ u (B ∩ V) y) :
    ∀ᵐ x ∂μ, x ∈ A → IsQStronglyDifferentiableWithinAt ℝ u B x := by
  suffices hμ : μ {x ∈ A | ¬IsQStronglyDifferentiableWithinAt ℝ u B x} = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx hxA
    exact by_contra fun hxu ↦ hx ⟨hxA, hxu⟩
  refine measure_null_of_locally_null _ fun x ⟨hxA, _⟩ ↦ ?_
  obtain ⟨V, hV, hxV, hVu⟩ := h x hxA
  refine ⟨_ ∩ V, inter_mem_nhdsWithin _ (hV.mem_nhds hxV), measure_eq_zero_iff_ae_notMem.2 ?_⟩
  filter_upwards [hVu] with y hy ⟨⟨hyA, hyu⟩, hyV⟩
  exact hyu ((hy ⟨hAB hyA, hyV⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin B (hV.mem_nhds hyV)))

/-- A `Q`-valued map, Lipschitz on `B`, is strongly differentiable within `B` at almost every point
of `B` at which its `Q` values coincide, for every additive Haar measure. -/
private theorem ae_isQStronglyDifferentiableWithinAt_of_eq_replicate {Q : ℕ} {B : Set E}
    {u : E → Sym H Q} {C : ℝ≥0} (hu : LipschitzOnWith C u B) :
    ∀ᵐ x ∂μ, x ∈ B → (∃ P, u x = replicate Q P) → IsQStronglyDifferentiableWithinAt ℝ u B x := by
  obtain rfl | hQ := Q.eq_zero_or_pos
  · exact .of_forall fun x _ _ ↦ isQStronglyDifferentiableWithinAt_of_card_zero u B x
  set S := {x ∈ B | ∃ P, u x = replicate Q P}
  choose! p₀ hp₀ using fun x (hx : x ∈ S) ↦ hx.2
  obtain ⟨p, hp, hpS⟩ := ((lipschitzOnWith_replicate_iff hQ).1
    ((hu.mono (sep_subset _ _)).congr fun x hx ↦ (hp₀ x hx).symm)).extend_finite_dimension
  set C' := lipschitzExtensionConstant H * (C / NNReal.sqrt Q)
  filter_upwards [hp.ae_differentiableAt (μ := μ), ae_hasFDerivAt_infDist_zero (μ := μ) S]
    with x hpx hSx hxB hx
  have hxS : x ∈ S := ⟨hxB, hx⟩
  have hdist := (hSx (subset_closure hxS)).isLittleO
  simp only [infDist_zero_of_mem hxS, sub_zero, zero_apply] at hdist
  have hjet :
      HasQJetWithinAt (fun y ↦ replicate Q (p y)) (replicate Q (p x, fderiv ℝ p x)) B x := by
    simpa only [ofFn_const] using
      hasQJetWithinAt_ofFn (f := fun _ : Fin Q ↦ p) fun _ ↦ hpx.hasFDerivAt.hasFDerivWithinAt
  refine (hjet.congr_of_isLittleO ?_ (by rw [hp₀ x hxS, hpS hxS])).isQStronglyDifferentiableWithinAt
    fun q hq q' hq' _ ↦ by rw [(mem_replicate.1 hq).2, (mem_replicate.1 hq').2]
  refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO
    ((hdist.const_mul_left (C + √Q * C')).mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_of_nonneg (qDist_nonneg _ _), ← dist_eq_qDist]
  -- compare `u y` and `Q` copies of `p y` through the points `z ∈ S`, at which they agree
  refine le_mul_infDist ⟨x, hxS⟩ fun z hz ↦ ?_
  calc dist (u y) (replicate Q (p y))
      ≤ dist (u y) (u z) + dist (replicate Q (p z)) (replicate Q (p y)) := by
        rw [← hpS hz, ← hp₀ z hz]
        exact dist_triangle _ _ _
    _ ≤ C * dist y z + √Q * (C' * dist z y) := by
        rw [dist_eq_qDist (replicate Q _), qDist_replicate, abs_dist]
        gcongr
        exacts [hu.dist_le_mul y hy z hz.1, hp.dist_le_mul z y]
    _ = (C + √Q * C') * dist y z := by rw [dist_comm z y]; ring

/-- **Rademacher's theorem for `Q`-valued maps**: a `Q`-valued map between finite-dimensional real
normed spaces which is Lipschitz on a set for the matching distance is strongly differentiable
within this set at almost every point of it, for every additive Haar measure on the domain. -/
theorem _root_.LipschitzOnWith.ae_isQStronglyDifferentiableWithinAt_of_mem {Q : ℕ} {B : Set E}
    {u : E → Sym H Q} {C : ℝ≥0} (hu : LipschitzOnWith C u B) :
    ∀ᵐ x ∂μ, x ∈ B → IsQStronglyDifferentiableWithinAt ℝ u B x := by
  induction Q using Nat.strong_induction_on generalizing B with
  | _ Q ih =>
  -- it suffices to treat the points with two distinct values, and to do so locally
  suffices h : ∀ᵐ x ∂μ, x ∈ {x ∈ B | ¬∃ P, u x = replicate Q P} →
      IsQStronglyDifferentiableWithinAt ℝ u B x by
    filter_upwards [ae_isQStronglyDifferentiableWithinAt_of_eq_replicate hu, h] with x h₁ h₂ hxB
    exact (em _).elim (h₁ hxB) fun hP ↦ h₂ ⟨hxB, hP⟩
  refine ae_isQStronglyDifferentiableWithinAt_of_locally (sep_subset _ _) fun x ⟨hxB, hxP⟩ ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ u x, ∃ b ∈ u x, 0 < dist a b := by
    by_contra! hcon
    obtain rfl | hQ := Q.eq_zero_or_pos
    · exact hxP ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.1 ((Sym.card_coe (s := u x)).symm ▸ hQ)
    exact hxP ⟨P, Sym.eq_replicate.2 fun c hc ↦ dist_le_zero.1 (hcon c hc P hP)⟩
  -- on a small ball about `x` the map splits
  obtain ⟨r, hr, hrab⟩ : ∃ r > 0, 3 * ((Q : ℝ) - 1) * (C * (2 * r)) < dist a b := by
    simpa only [mul_assoc] using exists_pos_mul_lt hab (3 * ((Q : ℝ) - 1) * C * 2)
  set B' := B ∩ ball x r
  have hxB' : x ∈ B' := ⟨hxB, mem_ball_self hr⟩
  have hdiam : diam B' ≤ 2 * r := (diam_mono inter_subset_right isBounded_ball).trans
    (diam_ball hr.le)
  have hQ1 : (1 : ℝ) ≤ Q := by
    exact_mod_cast (Sym.card_coe (s := u x)) ▸ Multiset.card_pos_iff_exists_mem.2 ⟨a, ha⟩
  obtain ⟨K, L, rfl, g, h, hK, hL, hgh, hne, hg, hh⟩ :=
    (isBounded_ball.subset inter_subset_right).exists_pos_eq_append_of_lipschitzOnWith
      (hu.mono inter_subset_left) hxB' ha hb (hrab.trans_le' (by gcongr))
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, ?_⟩
  filter_upwards [ih K (by omega) hg, ih L (by omega) hh] with y hyg hyh hyB'
  exact ((hyg hyB').append (hyh hyB') (hne y hyB')).congr
    (fun z hz ↦ by rw [hgh z hz, Sym.cast_rfl]) (by rw [hgh y hyB', Sym.cast_rfl])

/-- **Rademacher's theorem for locally Lipschitz `Q`-valued maps**: a `Q`-valued map between
finite-dimensional real normed spaces which is locally Lipschitz on a set `B` for the matching
distance is strongly differentiable within `B` at almost every point of `B`, for every additive Haar
measure on the domain. -/
theorem _root_.LocallyLipschitzOn.ae_isQStronglyDifferentiableWithinAt_of_mem {Q : ℕ} {B : Set E}
    {u : E → Sym H Q} (hu : LocallyLipschitzOn B u) :
    ∀ᵐ x ∂μ, x ∈ B → IsQStronglyDifferentiableWithinAt ℝ u B x := by
  refine ae_isQStronglyDifferentiableWithinAt_of_locally Subset.rfl fun x hx ↦ ?_
  obtain ⟨C, t, ht, hCt⟩ := hu hx
  obtain ⟨V, hV, hxV, hVt⟩ := mem_nhdsWithin.1 ht
  exact ⟨V, hV, hxV, (hCt.mono
    (inter_comm B V ▸ hVt)).ae_isQStronglyDifferentiableWithinAt_of_mem⟩

/-- **Rademacher's theorem for `Q`-valued maps that are Lipschitz near each point of a set**: let
`u` be a `Q`-valued map between finite-dimensional real normed spaces. If every point of `B` has a
neighbourhood in the domain on which `u` is Lipschitz for the matching distance, with a constant
that may depend on the point, then `u` is strongly differentiable at almost every point of `B`, for
every additive Haar measure on the domain. -/
theorem ae_isQStronglyDifferentiableAt_of_forall_exists_lipschitzOnWith {Q : ℕ} {B : Set E}
    {u : E → Sym H Q} (hu : ∀ x ∈ B, ∃ C : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith C u t) :
    ∀ᵐ x ∂μ, x ∈ B → IsQStronglyDifferentiableAt ℝ u x := by
  simp only [← isQStronglyDifferentiableWithinAt_univ]
  refine ae_isQStronglyDifferentiableWithinAt_of_locally (subset_univ B) fun x hx ↦ ?_
  obtain ⟨C, t, ht, hCt⟩ := hu x hx
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, (hCt.mono
    (inter_subset_right.trans hrt)).ae_isQStronglyDifferentiableWithinAt_of_mem⟩

/-- **Rademacher's theorem for `Q`-valued maps on an open set** (De Lellis–Spadaro, Theorem 1.13):
a `Q`-valued map between finite-dimensional real normed spaces which is Lipschitz on an open set for
the matching distance is strongly differentiable at almost every point of it, for every additive
Haar measure on the domain. -/
theorem _root_.IsOpen.ae_isQStronglyDifferentiableAt {Q : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → Sym H Q} {C : ℝ≥0} (hu : LipschitzOnWith C u Ω) :
    ∀ᵐ x ∂μ, x ∈ Ω → IsQStronglyDifferentiableAt ℝ u x :=
  ae_isQStronglyDifferentiableAt_of_forall_exists_lipschitzOnWith fun _ hx ↦
    ⟨C, Ω, hΩ.mem_nhds hx, hu⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Surjectivity
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.UniformLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Continuity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Injectivity
import TauCeti.Topology.Compactness.Cocompact
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A broken pair of pants is one end of the space of Floer pairs of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges to a one-periodic orbit `x`, and let `v` be a Floer cylinder from `x` to `x₊`
breaking off that end. Suppose that `u` is regular and rigid and that `v` is regular of index one.
The gluing theorem attaches to the broken pair of pants `(u, v)` a one-parameter family
`g_R = w_R + ξ_R` of Floer pairs of pants, with `w_R = TauCeti.Floer.preglueEnd q x u v R`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Basic`). This file shows that
this family is exactly one end of the space of Floer pairs of pants near `(u, v)`. Together with the
analogous statement for the other broken configurations, this is what identifies the boundary of the
compactified one-dimensional spaces, whose count gives the Leibniz rule for the pair-of-pants
product.

A solution `w` on `S` is near `(u, v)`, with gluing parameter `R`, if it is uniformly close to `u`
on a compact subset `C` of `S`, and if its translate `ζ ↦ w(φ'_q(ζ + (2R, 0)))`, where `φ'_q` is the
positive end chart, is uniformly close to `v` on a compact subset `D` of the cylinder. Nothing is
asked of the derivatives: they converge when the maps do
(`TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit`).

* **Every solution near `(u, v)` is glued.** For every `δ > 0` there are such `C`, `D`, a distance
  `ε > 0` and a threshold `ρ` such that every solution `w`, with ends in the given compact set and
  with the actions of the ends of `(u, v)`, that is `ε`-near `(u, v)` with a parameter `R ≥ ρ` is
  `g_{R'}` for some `R'` with `|R' - R| < δ`.
* **The family is an end.** Let `M` be a set of such solutions in the space `C(S, V)` of continuous
  maps, with the topology of locally uniform convergence, that contains `g_R` for large `R`. Then
  `R ↦ g_R` is an open embedding of a ray `(R₀, ∞)` into `M`, which leaves every compact set of `M`
  as `R → ∞`, where it converges to `(u, v)`. Its image contains all elements of `M` near `(u, v)`.

The first statement is the surjectivity of gluing for sequences
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Surjectivity`), read as a
statement about neighbourhoods. For the second, `R ↦ g_R` is continuous, and injective for large `R`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Injectivity`). By the first
statement every element of `M` near `g_R` is some `g_{R'}` with `|R' - R| < 1`. So the image of the
compact interval `[R - 1, R + 1]` is a neighbourhood of `g_R`, and the family is an open map. The
family leaves every compact set of `M` since its limit `u` on `S` does not lie in `M`: its action at
the end `q` is that of `x`, not that of `x₊`. This is the counterpart, at an end of the pair of
pants, of `TauCeti.SymplecticForm.exists_isOpenEmbedding_connectingModuliSpace` for a trajectory
broken once.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_isCompact_forall_exists_eq_preglueEnd_add_continuousValue`: solutions near a broken pair
  of pants are glued ones.
* `exists_isOpenEmbedding_preglueEnd_add_continuousValue_of_regular`: a regular broken pair of pants
  is one end of the space of Floer pairs of pants.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem and its surjectivity.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the boundary of the one-dimensional moduli spaces of pairs of pants.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  corresponding statement for trajectories.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev ContinuousLinearMap
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Real

/-! ### The topology of the end -/

/-- The points `ζ + (2R, 0)`, for `ζ` in a compact subset of the plane and `R` large, are mapped
into `S` by the positive end chart. -/
private theorem eventually_forall_positiveEndChart_add_mem (q : Puncture) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) : ∀ᶠ R : ℝ in atTop, ∀ ζ ∈ D,
      positiveEndChart q (ζ + (2 * R, 0)) ∈ thricePuncturedSphereReal := by
  obtain ⟨a, ha⟩ := hD.isBounded.exists_norm_le
  filter_upwards [(tendsto_id.const_mul_atTop two_pos).eventually_gt_atTop a] with R hR ζ hζ
  refine positiveEndChart_mem_thricePuncturedSphereReal ?_
  have h := (abs_le.1 ((norm_fst_le ζ).trans (ha ζ hζ))).1
  simp only [Prod.fst_add]
  linarith [show a < 2 * R from hR]

section Family

variable {V : Type*} [NormedAddCommGroup V] {q : Puncture}

/-- Continuous maps on `S` near one that is within `ε / 2` of `u` on the compact set `C` and, read
in the translated end chart, within `ε / 2` of `v` on the compact set `D` are within `ε` of them. -/
private theorem eventually_nhds_forall_dist_lt {f₀ : C(thricePuncturedSphereReal, V)}
    {w₀ u v : ℝ × ℝ → V} (hw₀ : ∀ z : thricePuncturedSphereReal, f₀ z = w₀ z)
    {C D : Set (ℝ × ℝ)} (hC : IsCompact C) (hCS : C ⊆ thricePuncturedSphereReal)
    (hD : IsCompact D) {c : ℝ × ℝ}
    (hDS : ∀ ζ ∈ D, positiveEndChart q (ζ + c) ∈ thricePuncturedSphereReal) {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ z ∈ C, dist (w₀ z) (u z) < ε / 2)
    (hv : ∀ ζ ∈ D, dist (w₀ (positiveEndChart q (ζ + c))) (v ζ) < ε / 2) :
    ∀ᶠ f in 𝓝 f₀, ∀ w : ℝ × ℝ → V, (∀ z : thricePuncturedSphereReal, f z = w z) →
      (∀ z ∈ C, dist (w z) (u z) < ε) ∧
        ∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + c))) (v ζ) < ε := by
  set T : Set (ℝ × ℝ) := C ∪ (fun ζ ↦ positiveEndChart q (ζ + c)) '' D
  have hTS : T ⊆ thricePuncturedSphereReal := union_subset hCS (image_subset_iff.2 hDS)
  have hT : IsCompact T := hC.union (hD.image
    ((contDiff_positiveEndChart q 0).continuous.comp (continuous_id.add continuous_const)))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 f₀))
      (Subtype.val ⁻¹' T) ((IsInducing.subtypeVal.isCompact_preimage_iff
        (by rwa [Subtype.range_coe])).2 hT)) (ε / 2) (half_pos hε)] with f hf w hw
  have hfw {z : ℝ × ℝ} (hz : z ∈ T) : dist (w z) (w₀ z) < ε / 2 := by
    rw [← hw ⟨z, hTS hz⟩, ← hw₀ ⟨z, hTS hz⟩, dist_comm]
    exact hf ⟨z, hTS hz⟩ hz
  refine ⟨fun z hz ↦ ?_, fun ζ hζ ↦ ?_⟩
  · linarith [dist_triangle (w z) (w₀ z) (u z), hfw (.inl hz), hu z hz]
  · linarith [dist_triangle (w (positiveEndChart q (ζ + c))) (w₀ (positiveEndChart q (ζ + c)))
      (v ζ), hfw (.inr (mem_image_of_mem _ hζ)), hv ζ hζ]

/-- If every solution, that is, every map with the property `P`, near `u` with a translate near `v`
is some `g_{R'}`, then so is every element of a set `M` of restrictions of solutions to `S`,
whichever extension to the plane is used to compare it with `u` and `v`. -/
private theorem forall_mem_exists_of_forall_exists
    {M : Set C(thricePuncturedSphereReal, V)} {g : ℝ → ℝ × ℝ → V} {u v : ℝ × ℝ → V}
    {P : (ℝ × ℝ → V) → Prop} (hM : ∀ f ∈ M, ∃ w : ℝ × ℝ → V, (∀ z, f z = w z) ∧ P w) {δ : ℝ}
    (h : ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ), IsCompact D ∧
      ∃ ε > 0, ∃ ρ, ∀ w, P w → ∀ R ≥ ρ, (∀ z ∈ C, dist (w z) (u z) < ε) →
        (∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + (2 * R, 0)))) (v ζ) < ε) →
        ∃ R', |R' - R| < δ ∧ ∀ z ∈ thricePuncturedSphereReal, w z = g R' z) :
    ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ), IsCompact D ∧
      ∃ ε > 0, ∃ ρ, ∀ f ∈ M, ∀ w : ℝ × ℝ → V, (∀ z, f z = w z) → ∀ R ≥ ρ,
        (∀ z ∈ C, dist (w z) (u z) < ε) →
        (∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + (2 * R, 0)))) (v ζ) < ε) →
        ∃ R', |R' - R| < δ ∧ ∀ z ∈ thricePuncturedSphereReal, w z = g R' z := by
  obtain ⟨C, hCS, hC, D, hD, ε, hε, ρ, hρ⟩ := h
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_forall_positiveEndChart_add_mem q hD)
  refine ⟨C, hCS, hC, D, hD, ε, hε, max ρ b, fun f hf w hw R hR hwC hwD ↦ ?_⟩
  obtain ⟨w', hw', hP⟩ := hM f hf
  have hww' {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) : w z = w' z :=
    (hw ⟨z, hz⟩).symm.trans (hw' ⟨z, hz⟩)
  obtain ⟨R', hR', h⟩ := hρ w' hP R ((le_max_left _ _).trans hR)
    (fun z hz ↦ hww' (hCS hz) ▸ hwC z hz)
    fun ζ hζ ↦ hww' (hb R ((le_max_right _ _).trans hR) ζ hζ) ▸ hwD ζ hζ
  exact ⟨R', hR', fun z hz ↦ (hww' hz).trans (h z hz)⟩

/-- Maps `g_R` whose restrictions to `S` depend continuously on `R`, for locally uniform
convergence, define a continuous map into any space of maps `S → V` that contains them. -/
private theorem continuous_of_forall_tendstoLocallyUniformlyOn
    {M : Set C(thricePuncturedSphereReal, V)} {g : ℝ → ℝ × ℝ → V} {a : ℝ} {G : Ioi a → M}
    (hG : ∀ R z, (G R).val z = g R z)
    (hg : ∀ R : Ioi a, TendstoLocallyUniformlyOn g (g R) (𝓝 R) thricePuncturedSphereReal) :
    Continuous G := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun R ↦
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ?_)
  have h := (tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.1 (hg R)).comp_tendsto
    (continuous_subtypeVal.tendsto R)
  exact (h.congr fun R' z ↦ (hG R' z).symm).congr_right fun z ↦ (hG R z).symm

/-- **The end of a space of maps from a family.** Let `g_R` be maps that restrict to elements of a
set `M` of continuous maps `S → V`, depend continuously on `R`, are different for different `R`, and
converge to `u` on `S` and, translated by `2R` along the end `q`, to `v`, as `R → ∞`, with `u ∉ M`.
Suppose that every element of `M` near `u` with a translate near `v` is some `g_{R'}`. Then the
`g_R` give an open embedding of a ray into `M` that leaves every compact set, and its image is a
neighbourhood of `(u, v)`. -/
private theorem exists_isOpenEmbedding_of_forall_exists
    {M : Set C(thricePuncturedSphereReal, V)} {g : ℝ → ℝ × ℝ → V}
    {u v : ℝ × ℝ → V} (hu : ContinuousOn u thricePuncturedSphereReal)
    (huM : ∀ f ∈ M, ∃ z : thricePuncturedSphereReal, f z ≠ u z)
    (hg : ∀ᶠ R in atTop, ContinuousOn (g R) thricePuncturedSphereReal)
    (hgM : ∀ᶠ R in atTop, ∀ f : C(thricePuncturedSphereReal, V), (∀ z, f z = g R z) → f ∈ M)
    (hgc : ∀ᶠ R in atTop, TendstoLocallyUniformlyOn g (g R) (𝓝 R) thricePuncturedSphereReal)
    (hinj : ∃ a, ∀ R > a, ∀ R' > a, EqOn (g R) (g R') thricePuncturedSphereReal → R = R')
    (hgu : TendstoLocallyUniformlyOn g u atTop thricePuncturedSphereReal)
    (hgv : TendstoLocallyUniformly
      (fun R ζ ↦ g R (positiveEndChart q (ζ + (2 * R, 0)))) v atTop)
    (hnear : ∀ δ > 0, ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ),
      IsCompact D ∧ ∃ ε > 0, ∃ ρ, ∀ f ∈ M, ∀ w : ℝ × ℝ → V, (∀ z, f z = w z) → ∀ R ≥ ρ,
        (∀ z ∈ C, dist (w z) (u z) < ε) →
        (∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + (2 * R, 0)))) (v ζ) < ε) →
        ∃ R', |R' - R| < δ ∧ ∀ z ∈ thricePuncturedSphereReal, w z = g R' z) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → M), (∀ R z, (G R).val z = g R z) ∧ IsOpenEmbedding G ∧
      Tendsto G atTop (cocompact M) ∧
      ∀ r : ℝ, ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ),
        IsCompact D ∧ ∃ ε > 0, ∃ ρ, ∀ f ∈ M, ∀ w : ℝ × ℝ → V, (∀ z, f z = w z) → ∀ R ≥ ρ,
          (∀ z ∈ C, dist (w z) (u z) < ε) →
          (∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + (2 * R, 0)))) (v ζ) < ε) →
          ∃ R' : Ioi R₀, r < R' ∧ (G R').val = f := by
  have : LocallyCompactSpace thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.locallyCompactSpace
  obtain ⟨a₁, ha₁⟩ := hinj
  obtain ⟨a₂, ha₂⟩ := eventually_atTop.1 (hg.and (hgM.and hgc))
  let a := max a₁ a₂
  have h₂ (R : Ioi a) := ha₂ R ((le_max_right _ _).trans R.property.le)
  let G : Ioi a → M := fun R ↦
    ⟨⟨fun z ↦ g R z, (h₂ R).1.domRestrict⟩, (h₂ R).2.1 _ fun _ ↦ rfl⟩
  have hGc : Continuous G := continuous_of_forall_tendstoLocallyUniformlyOn (fun _ _ ↦ rfl)
    fun R ↦ (h₂ R).2.2
  have hGinj : Injective G := fun R R' h ↦ Subtype.ext <|
    ha₁ R ((le_max_left _ _).trans_lt R.property) R' ((le_max_left _ _).trans_lt R'.property)
      fun z hz ↦ DFunLike.congr_fun (congrArg Subtype.val h) ⟨z, hz⟩
  obtain ⟨C, hCS, hC, D, hD, ε, hε, ρ, hρ⟩ := hnear 1 one_pos
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((eventually_forall_positiveEndChart_add_mem q hD).and
    ((hgu.eventually_forall_dist_lt hC hCS (half_pos hε)).and
      ((tendstoLocallyUniformlyOn_univ.2 hgv).eventually_forall_dist_lt hD (subset_univ _)
        (half_pos hε))))
  let c := max (a + 1) (max ρ b)
  obtain ⟨hac, hρc, hbc⟩ : a + 1 ≤ c ∧ ρ ≤ c ∧ b ≤ c := by simp [c]
  let i : Ioi c → Ioi a := inclusion (Ioi_subset_Ioi (by linarith))
  have hi : IsOpenEmbedding i := .inclusion _ (isOpen_Ioi.preimage continuous_subtypeVal)
  have hic : Tendsto (fun R : Ioi c ↦ (R : ℝ)) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  refine ⟨c, G ∘ i, fun _ _ ↦ rfl, hGc.isOpenEmbedding_comp_of_isCompact_image_mem_nhds hGinj hi
    fun R ↦ ⟨_, isCompact_range (continuous_inclusion fun s (hs : s ∈ Icc (R - 1 : ℝ) (R + 1)) ↦
      show a < s by linarith [hs.1, mem_Ioi.1 R.property]), ?_⟩, ?_, fun r ↦ ?_⟩
  · -- Elements of `M` near `g_R` are near `(u, v)`, so they are some `g_{R'}` with `|R' - R| < 1`.
    obtain ⟨hDS, hRu, hRv⟩ := hb R (hbc.trans R.property.le)
    filter_upwards [continuous_subtypeVal.continuousAt.eventually (eventually_nhds_forall_dist_lt
      (f₀ := (G (i R)).val) (fun _ ↦ rfl) hC hCS hD hDS hε hRu hRv)] with f hf
    have hw (z : thricePuncturedSphereReal) : f.val z = Function.extend Subtype.val f.val 0 z :=
      (Subtype.val_injective.extend_apply f.val 0 z).symm
    obtain ⟨R', hR', h⟩ := hρ f f.property _ hw R (hρc.trans R.property.le) (hf _ hw).1 (hf _ hw).2
    exact ⟨_, ⟨⟨R', mem_Icc_iff_abs_le.1 (abs_sub_comm R' R ▸ hR'.le)⟩, rfl⟩,
      Subtype.ext (ContinuousMap.ext fun z ↦ ((hw z).trans (h z z.property)).symm)⟩
  · -- As `R → ∞` the `g_R` converge to `u`, which is not in `M`.
    refine continuous_subtypeVal.tendsto_cocompact_of_tendsto_comp
      (y := ⟨thricePuncturedSphereReal.domRestrict u, hu.domRestrict⟩)
      (fun ⟨f, hf⟩ ↦ (huM f f.property).elim fun z hz ↦ hz (DFunLike.congr_fun hf z))
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
        ((tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.1 hgu).comp_tendsto hic))
  · refine ⟨C, hCS, hC, D, hD, ε, hε, max ρ (max c r + 1), fun f hf w hw R hR hwC hwD ↦ ?_⟩
    obtain ⟨R', hR', h⟩ := hρ f hf w hw R ((le_max_left _ _).trans hR) hwC hwD
    have h₃ := (le_max_right _ _).trans hR
    have h₄ := (abs_lt.1 hR').1
    exact ⟨⟨R', show c < R' by linarith [le_max_left c r]⟩,
      show r < R' by linarith [le_max_right c r],
      ContinuousMap.ext fun z ↦ ((hw z).trans (h z z.property)).symm⟩

/-- A cylinder of period one in `t` that converges exponentially to a loop of period one, as
`s → ∞`, uniformly over one period, converges to it at every `t`. -/
private theorem tendsto_apply_of_eventually_norm_sub_add_le {v : ℝ × ℝ → V}
    {y : ℝ → V} {E : Type*} [NormedAddCommGroup E] {N : ℝ → ℝ → E}
    {C κ : ℝ} (hκ : 0 < κ) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hy : Periodic y 1) (h : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖v (s, t) - y t‖ + ‖N s t‖ ≤ C * exp (-(κ * s))) (t : ℝ) :
    Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (y t)) := by
  have hfr (w : ℝ → V) (hw : Periodic w 1) : w (Int.fract t) = w t := by
    rw [← Int.self_sub_floor]
    simpa only [mul_one] using hw.sub_int_mul_eq ⌊t⌋ (x := t)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (h.mono fun s hs ↦ ?_) (tendsto_const_mul_exp_neg_mul_atTop C hκ))
  have := hs (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [hfr _ (hv s), hfr y hy] at this
  linarith [norm_nonneg (N s (Int.fract t))]

end Family

/-! ### The glued family of Floer pairs of pants -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : Set V} {q : Puncture}

/-- **Solutions near a broken pair of pants are glued ones.** Let the data, the compact set `K`, the
orbits `x`, `x₊` of the end `q` and `y_r` of the other ends, the maps `u`, `v` and the sections
`ξ_R` with their uniqueness property be as in
`exists_tendsto_eventually_eq_preglueEnd_add_continuousValue`, with `J`, `K_s` and `K_t` of class
`C²` on `S × V`. Then for every `δ > 0` there are a compact subset `C` of `S`, a compact subset `D`
of the plane, `ε > 0` and `ρ` with the following property. Let `w` be a smooth Floer pair of pants
whose far ends take values in `K` and whose loops have actions tending to those of `x₊` along `q`
and of `y_r` along every other end `r`. If `w` is within `ε` of `u` on `C` and, for some `R ≥ ρ`,
the translate `ζ ↦ w(φ'_q(ζ + (2R, 0)))` is within `ε` of `v` on `D`, then `w = w_{R'} + ξ_{R'}` on
`S` for some `R'` with `|R' - R| < δ`, where `w_{R'} = preglueEnd q x u v R'`. -/
theorem exists_isCompact_forall_exists_eq_preglueEnd_add_continuousValue
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hK : IsCompact K)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    (hKst : ∀ r, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord r z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ q, Periodic (y r) 1) (hyK : ∀ r ≠ q, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) (hv : ContDiff ℝ 2 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ}
    (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r)
    {ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hξ : ∀ᶠ R in atTop, ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p,
      endConstraint q p z₀ m R η = 0 → ‖η‖ ≤ r →
      (∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((η : Lp (V × V × V) p
              (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((η : Lp (V × V × V) p
                (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
      η = ξ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ), IsCompact D ∧
      ∃ ε > 0, ∃ ρ, ∀ w : ℝ × ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) w thricePuncturedSphereReal →
        (∀ z ∈ thricePuncturedSphereReal,
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) →
        (∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w ∘ positiveEndChart r) ζ ∈ K) →
        Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
          (fun t ↦ (w ∘ positiveEndChart q) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)) →
        (∀ r ≠ q, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
          (fun t ↦ (w ∘ positiveEndChart r) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)))) →
        ∀ R ≥ ρ, (∀ z ∈ C, dist (w z) (u z) < ε) →
          (∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + (2 * R, 0)))) (v ζ) < ε) →
          ∃ R', |R' - R| < δ ∧ ∀ z ∈ thricePuncturedSphereReal,
            w z = preglueEnd q x u v R' z +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R') z := by
  have hS := isOpen_thricePuncturedSphereReal
  have : LocallyCompactSpace thricePuncturedSphereReal := hS.locallyCompactSpace
  let E : CompactExhaustion thricePuncturedSphereReal := default
  -- Otherwise there are solutions `w_n` outside the family that converge to the broken one.
  by_contra! hcon
  choose w hw hwF hwK hAxp hAy R hRn hC hD hne using fun n : ℕ ↦
    hcon (Subtype.val '' E n) (Subtype.coe_image_subset _ _)
      ((E.isCompact n).image continuous_subtypeVal) (Metric.closedBall 0 n)
      (isCompact_closedBall _ _) (1 / (n + 1)) Nat.one_div_pos_of_nat n
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono hRn tendsto_natCast_atTop_atTop
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε
  have hwu : TendstoLocallyUniformlyOn w u atTop thricePuncturedSphereReal := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).2 fun T hTS hT ↦
      Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨n₀, hn₀⟩ := E.exists_superset_of_isCompact
      (IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hT)
    filter_upwards [hsmall hε, eventually_ge_atTop n₀] with n hn hnn z hz
    rw [dist_comm]
    exact (hC n z ⟨⟨z, hTS hz⟩, E.subset hnn (hn₀ hz), rfl⟩).trans hn
  have hwv : TendstoLocallyUniformly
      (fun n ζ ↦ (w n ∘ positiveEndChart q) (ζ + (2 * R n, 0))) v atTop := by
    rw [← tendstoLocallyUniformlyOn_univ]
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun T _ hT ↦
      Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨a, ha⟩ := hT.isBounded.subset_closedBall 0
    filter_upwards [hsmall hε, eventually_ge_atTop ⌈a⌉₊] with n hn hna ζ hζ
    rw [dist_comm]
    exact (hD n ζ (Metric.closedBall_subset_closedBall (Nat.ceil_le.1 hna) (ha hζ))).trans hn
  -- The convergence is in `C¹`, so the surjectivity of gluing applies.
  have hJe (r : Puncture) :=
    contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq r)
  have hJeper (r : Puncture) : Periodic (Je r) 1 := fun t ↦ by
    rw [← hJeq r (R₁, t + 1) le_rfl, ← hJeq r (R₁, t) le_rfl, positiveEndChart_add_one]
  have hdwu := (ω.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn hS hKs hKt
    (hJ.of_le one_le_two) (.of_forall hw)
    (.of_forall fun n z hz ↦ (ω.floerOperator_eq_zero_iff J Ks Kt _ z).1 (hwF n z hz)) hwu).2.1
  have hdwv := (ω.tendstoLocallyUniformly_fderiv_comp_positiveEndChart_add (hHper q)
    ((hH q).of_le (by norm_num)) ((hJe q).of_le one_le_two) (hJeq q) (hKst q)
    (hR.const_mul_atTop two_pos) (.of_forall hw) (.of_forall hwF) hwv).2
  obtain ⟨R', hR', heq⟩ := exists_tendsto_eventually_eq_preglueEnd_add_continuousValue q hH hHper
    isOpen_univ (fun r ↦ (hJe r).contDiffOn) hJeper hK (subset_univ _) hJet hL hnd hJeq hKst hx
    hxper hxK hxp hxpper hxpK hy hyper hyK hu hv hvp hκ₀ hux huy hvx hvxp hp hpt hm hr hξ hR
    (fun n ↦ (hw n).of_le (WithTop.coe_le_coe.2 le_top)) hwF (fun r n ↦ hwK n r) (.of_forall hAxp)
    (fun r hr ↦ .of_forall fun n ↦ hAy n r hr) hwu hdwu hwv hdwv
  obtain ⟨n, hn, hnδ⟩ := (heq.and (Metric.tendsto_nhds.1 hR' δ hδ)).exists
  obtain ⟨z, hz, hzn⟩ := hne n (R' n) (by simpa [Real.dist_eq] using hnδ)
  exact hzn (hn z hz)

/-- A map `f` on `S` whose loops along the end `q` have actions tending to that of `x₊` differs from
a map `u` converging exponentially in `C¹` to an orbit `x` of another action. -/
private theorem exists_apply_ne_of_hamiltonianAction_ne {H : Puncture → ℝ → V → ℝ}
    (hH : ContDiff ℝ 3 (uncurry (H q))) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hA : ω.hamiltonianAction (positiveEndHamiltonian H q) x ≠
      ω.hamiltonianAction (positiveEndHamiltonian H q) xp)
    {u w : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (hw : Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
      (fun t ↦ (w ∘ positiveEndChart q) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)))
    {f : C(thricePuncturedSphereReal, V)} (hf : ∀ z : thricePuncturedSphereReal, f z = w z) :
    ∃ z : thricePuncturedSphereReal, f z ≠ u z := by
  by_contra! hfu
  refine hA (tendsto_nhds_unique
    (ω.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
      (contDiff_uncurry_positiveEndHamiltonian hH).continuous (contDiff_positiveEndChart q 1)
      (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1) hu hx hκ₀ hux).2
    (hw.congr' ?_))
  filter_upwards [eventually_gt_atTop 0] with s hs
  refine congrArg _ (funext fun t ↦ ?_)
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (z := (s, t)) hs
  exact (hf ⟨_, hz⟩).symm.trans (hfu ⟨_, hz⟩)

/-- **A regular broken pair of pants is one end of the space of Floer pairs of pants.** Let
`2 < p < ∞`, and let the data on `S` be smooth and bounded in the metric with two derivatives, and
agree far out on every end `r` with structures `J_r(t)` and with the Hamiltonians `H_r`, which are
`C³` of period one. Let `K` be a compact set containing the orbits `x`, `x₊` of the end `q` and
`y_r` of every other end `r`, on which every `J_r` is tamed by `ω`, and in which every one-periodic
orbit of the end Hamiltonians is nondegenerate, and let `x` and `x₊` have different actions. Let `u`
be a Floer pair of pants converging to `x` along the end `q` and to `y_r` along every other end `r`,
and `v` a Floer cylinder from `x` to `x₊`, as in
`exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular`. Suppose that
`u` is regular and rigid, `D_u` having a bounded right inverse and zero kernel, and that `v` is
regular of index one, `D_v` having a bounded right inverse and a one-dimensional kernel. Let `z₀` be
a point and `m` a functional with `m (∂s v z₀) ≠ 0`.

Then there are a constant `C'` and sections `ξ_R ∈ W^{1,p}_0(S)` such that for every large `R` the
section `ξ_R` satisfies the end constraint of `m` at `z₀`, `‖ξ_R‖ ≤ C' e^{-κ₀ R}`, and the map
`g_R = w_R + ξ_R`, with `w_R = preglueEnd q x u v R`, is smooth and solves the Floer equation on
`S`.

Moreover, let `M ⊆ C(S, V)` be a set of restrictions to `S` of smooth Floer pairs of pants whose far
ends take values in `K` and whose loops have actions tending to those of `x₊` along `q` and of `y_r`
along every other end `r`, and let `M` contain `g_R` for every large `R`. Then for some `R₀`

* `R ↦ g_R` is an open embedding of the ray `(R₀, ∞)` into `M`;
* as `R → ∞`, the `g_R` leave every compact subset of `M`, and converge to `u`, locally uniformly on
  `S`, while the translates `ζ ↦ g_R(φ'_q(ζ + (2R, 0)))` converge to `v`, locally uniformly;
* for every `r` there are compact sets `C ⊆ S` and `D`, `ε > 0` and `ρ` such that every element of
  `M` that is within `ε` of `u` on `C` and has, for some `R ≥ ρ`, its translate by `2R` within `ε`
  of `v` on `D` is `g_{R'}` for some `R' > r`. The translate is read in any extension of the element
  to the plane.

The family does not depend on `M`. -/
theorem exists_isOpenEmbedding_preglueEnd_add_continuousValue_of_regular
    {H : Puncture → ℝ → V → ℝ}
    (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r, Periodic (H r) 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hK : IsCompact K)
    (hJet : ∀ r t, ∀ y ∈ K, ω.Tames (Je r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKst : ∀ r, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord r z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x xp : ℝ → V} (hA : ω.hamiltonianAction (positiveEndHamiltonian H q) x ≠
      ω.hamiltonianAction (positiveEndHamiltonian H q) xp)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hyper : ∀ r ≠ q, Periodic (y r) 1) (hyK : ∀ r ≠ q, ∀ t, y r t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKss : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKts : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {KJ LG M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ LG) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Qu : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = ⊥)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun p y ↦ (Je q p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker = 1)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) p StripSobolev.stripMeasure)
    {z₀ : ℝ × ℝ} {m : V →L[ℝ] ℝ} (hm : m (fderiv ℝ v z₀ (1, 0)) ≠ 0) :
    ∃ (C' : ℝ) (ξ : ℝ → W1p V thricePuncturedSphereReal cylindricalWeight p),
      (∀ᶠ R in atTop, endConstraint q p z₀ m R (ξ R) = 0 ∧ ‖ξ R‖ ≤ C' * exp (-(κ₀ * R)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ preglueEnd q x u v R z +
          continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
            thricePuncturedSphereReal ∧
        ∀ z ∈ thricePuncturedSphereReal,
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (fun z ↦ preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) z = 0) ∧
      ∀ M : Set C(thricePuncturedSphereReal, V),
        (∀ f ∈ M, ∃ w : ℝ × ℝ → V, (∀ z, f z = w z) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) w thricePuncturedSphereReal ∧
          (∀ z ∈ thricePuncturedSphereReal,
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
          (∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w ∘ positiveEndChart r) ζ ∈ K) ∧
          Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
            (fun t ↦ (w ∘ positiveEndChart q) (s, t))) atTop
            (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)) ∧
          ∀ r ≠ q, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
            (fun t ↦ (w ∘ positiveEndChart r) (s, t))) atTop
            (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)))) →
        (∀ᶠ R in atTop, ∀ f : C(thricePuncturedSphereReal, V),
          (∀ z, f z = preglueEnd q x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) → f ∈ M) →
        ∃ (R₀ : ℝ) (G : Ioi R₀ → M),
          (∀ R z, (G R).val z = preglueEnd q x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) ∧
          IsOpenEmbedding G ∧ Tendsto G atTop (cocompact M) ∧
          TendstoLocallyUniformlyOn (fun R z ↦ preglueEnd q x u v R z +
            continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z) u atTop
              thricePuncturedSphereReal ∧
          TendstoLocallyUniformly (fun R ζ ↦
            preglueEnd q x u v R (positiveEndChart q (ζ + (2 * R, 0))) +
              continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R)
                (positiveEndChart q (ζ + (2 * R, 0)))) v atTop ∧
          ∀ r : ℝ, ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ),
            IsCompact D ∧ ∃ ε > 0, ∃ ρ, ∀ f ∈ M, ∀ w : ℝ × ℝ → V, (∀ z, f z = w z) → ∀ R ≥ ρ,
              (∀ z ∈ C, dist (w z) (u z) < ε) →
              (∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + (2 * R, 0)))) (v ζ) < ε) →
              ∃ R' : Ioi R₀, r < R' ∧ (G R').val = f := by
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  have hval {a b c : ℝ} (h : a + b ≤ c) (hb : 0 ≤ b) : a ≤ c := by linarith
  have hder {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) : b ≤ c := by linarith
  have h2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap :=
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJs (hJeq q)).of_le (by simp)
  have hJqper : Periodic (Je q) 1 := fun t ↦ by
    rw [← hJeq q (R₁, t + 1) le_rfl, ← hJeq q (R₁, t) le_rfl, positiveEndChart_add_one]
  obtain ⟨C', r, ξ, hr, ⟨a, hξc⟩, hξ⟩ :=
    exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add ω
      (ℓ := ⊤) le_top hHper ((hH q).of_le (by norm_num)) hJq hJqper (le_max_right R₁ 2)
      (fun ζ hζ ↦ hJeq q ζ ((le_max_left R₁ 2).trans hζ))
      (fun z hz hzR ↦ hKst q z hz ((le_max_left _ _).trans hzR)) hx hxper hu huF hv hvp hvF hκ₀
      (hux.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
      (hux.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ hval (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ hder (hs t ht) (norm_nonneg _)) huB hvB hvBv hp hpt hJs
      (by simpa using hKss) (by simpa using hKts)
      hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQu hDu hQv hdim hj hm
  refine ⟨C', ξ, hξ.mono fun R ⟨h0, hn, _, _, hc, hF⟩ ↦ ⟨h0, hn, hc, hF⟩, fun M hM hgM ↦ ?_⟩
  have hξ0 : Tendsto ξ atTop (𝓝 0) := squeeze_zero_norm' (hξ.mono fun R hR ↦ hR.2.1)
    (tendsto_const_mul_exp_neg_mul_atTop C' hκ₀)
  have hgu := tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue (q := q) (x := x) (u := u)
    (v := v) hξ0
  have hgv := tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart (q := q)
    (u := u) hxper hvp hξ0
  have hxc : ContDiff ℝ 1 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 0)
    ((contDiff_uncurry_positiveEndHamiltonian (hH q)).of_le (by norm_num)) hx
  have hinj := ω.exists_forall_eq_of_eqOn_preglueEnd_add_continuousValue (hHper q)
    ((hH q).of_le (by norm_num)) hJq (hJeq q) (hKst q) (u := u) hxper hvp
    (tendsto_apply_of_eventually_norm_sub_add_le hκ₀ hvp hxpper hvxp) hm hξ0
    (hξ.mono fun R hR ↦ hR.1) (hξ.mono fun R hR ↦ hR.2.2.2.2)
  have huM (f) (hf : f ∈ M) : ∃ z : thricePuncturedSphereReal, f z ≠ u z := by
    obtain ⟨w, hfw, -, -, -, hAw, -⟩ := hM f hf
    exact exists_apply_ne_of_hamiltonianAction_ne (hH q) hx hA (hu.of_le one_le_two) hκ₀ hux hAw hfw
  have hnear (δ : ℝ) (hδ : 0 < δ) := forall_mem_exists_of_forall_exists hM <| by
    simpa only [and_imp] using
      exists_isCompact_forall_exists_eq_preglueEnd_add_continuousValue hH hHper (hJs.of_le h2) hK
        hJet hL hnd hJeq (hKss.of_le h2) (hKts.of_le h2) hKst hx hxper hxK hxp hxpper hxpK hy hyper
        hyK hu (hv.of_le (by norm_num)) hvp hκ₀ hux huy hvx hvxp hp hpt hm hr
        (hξ.mono fun R ⟨_, _, _, huniq, _, _⟩ η h0 hn hF ↦ (huniq η h0 hn).1 hF) hδ
  obtain ⟨R₀, G, h₁, h₂, h₃, h₄⟩ := exists_isOpenEmbedding_of_forall_exists hu.continuousOn huM
    (hξ.mono fun R hR ↦ hR.2.2.2.2.1.continuousOn) hgM
    ((eventually_gt_atTop (max a 1)).mono fun R hR ↦
      (tendstoUniformlyOn_preglueEnd_add_continuousValue hp hpt hxc hxper (hu.of_le one_le_two)
        (hv.of_le (by norm_num)) hvp hj ((le_max_right _ _).trans_lt hR) le_rfl
        (hξc.continuousAt (Ioi_mem_nhds
          ((le_max_left _ _).trans_lt hR)))).tendstoLocallyUniformlyOn)
    hinj hgu hgv hnear
  exact ⟨R₀, G, h₁, h₂, h₃, hgu, hgv, h₄⟩

end TauCeti.SymplecticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Surjectivity
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.UniformLimit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Continuity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.OneParameter.Injectivity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.Trajectory
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Topology.Compactness.Cocompact
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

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
the end `q` is that of `x`, which is less than that of `x₊`, since the action increases along the
nonstationary Floer cylinder `v`. This is the counterpart, at an end of the pair of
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
      mem_Ioi.2 (by linarith [hs.1, mem_Ioi.1 R.property])), ?_⟩, ?_, fun r ↦ ?_⟩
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
    exact ⟨⟨R', mem_Ioi.2 (by linarith [le_max_left c r])⟩,
      by linarith [le_max_right c r],
      ContinuousMap.ext fun z ↦ ((hw z).trans (h z z.property)).symm⟩

/-- If elements of `M` have their far ends along `q` in a closed set `K`, and `M` contains the
restrictions of maps `g_R` whose translates by `2R` along `q` converge to `v`, then `v` takes values
in `K`. -/
private theorem forall_mem_of_tendstoLocallyUniformly {M : Set C(thricePuncturedSphereReal, V)}
    {g : ℝ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {K : Set V} (hK : IsClosed K) {R₁ : ℝ}
    (hMK : ∀ f ∈ M, ∃ w : ℝ × ℝ → V, (∀ z, f z = w z) ∧
      ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w ∘ positiveEndChart q) ζ ∈ K)
    (hg : ∀ᶠ R in atTop, ContinuousOn (g R) thricePuncturedSphereReal)
    (hgM : ∀ᶠ R in atTop, ∀ f : C(thricePuncturedSphereReal, V), (∀ z, f z = g R z) → f ∈ M)
    (hgv : TendstoLocallyUniformly
      (fun R ζ ↦ g R (positiveEndChart q (ζ + (2 * R, 0)))) v atTop) (ζ : ℝ × ℝ) : v ζ ∈ K := by
  refine hK.mem_of_tendsto (hgv.tendsto_at ζ) ?_
  filter_upwards [hg, hgM, (tendsto_id.const_mul_atTop two_pos).eventually_gt_atTop
    (max R₁ 0 - ζ.1)] with R hR hRM hRζ
  have h : max R₁ 0 < (ζ + (2 * R, 0)).1 := by
    simp only [id_eq] at hRζ
    simp only [Prod.fst_add]
    linarith
  obtain ⟨w, hw, hwK⟩ := hMK _ (hRM ⟨_, hR.domRestrict⟩ fun _ ↦ rfl)
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := q)
    ((le_max_right R₁ 0).trans_lt h)
  exact mem_of_eq_of_mem (hw ⟨_, hz⟩) (hwK _ ((le_max_left R₁ 0).trans h.le))

end Family

/-! ### The glued family of Floer pairs of pants -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : Set V} {q : Puncture}

/-- **From sequences to neighbourhoods.** Let the data on `S` agree far out on the end `q` with
those of a cylinder, and let `P` be a property of maps that implies being a smooth solution of the
Floer equation on `S`. Suppose that sequences of maps `w_n` with the property `P` converging in `C¹`
to `u` on `S` and, translated by `2R_n` with `R_n → ∞` along the end `q`, to `v`, are eventually of
the form `g_{R'_n}` on `S` with `R'_n - R_n → 0`. Then for every `δ > 0`, every map with the
property `P` that is near `u` on a compact set and has its translate by `2R` near `v` on a compact
set, for some large `R`, is `g_{R'}` on `S` with `|R' - R| < δ`. -/
private theorem exists_isCompact_forall_exists_eq_of_forall_tendsto {H : Puncture → ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (uncurry (H q))) (hHper : Periodic (H q) 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {R₁ : ℝ} (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) (thricePuncturedSphereReal ×ˢ univ))
    (hKst : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {P : (ℝ × ℝ → V) → Prop} (hP : ∀ w, P w → ContDiffOn ℝ (⊤ : ℕ∞) w thricePuncturedSphereReal ∧
      ∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0)
    {g : ℝ → ℝ × ℝ → V} {u v : ℝ × ℝ → V}
    (hseq : ∀ (w : ℕ → ℝ × ℝ → V) (R : ℕ → ℝ), Tendsto R atTop atTop → (∀ n, P (w n)) →
      TendstoLocallyUniformlyOn w u atTop thricePuncturedSphereReal →
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ u) atTop
        thricePuncturedSphereReal →
      TendstoLocallyUniformly (fun n ζ ↦ (w n ∘ positiveEndChart q) (ζ + (2 * R n, 0))) v atTop →
      TendstoLocallyUniformly
        (fun n ζ ↦ fderiv ℝ (w n ∘ positiveEndChart q) (ζ + (2 * R n, 0))) (fderiv ℝ v) atTop →
      ∃ R' : ℕ → ℝ, Tendsto (fun n ↦ R' n - R n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ z ∈ thricePuncturedSphereReal, w n z = g (R' n) z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ⊆ thricePuncturedSphereReal, IsCompact C ∧ ∃ D : Set (ℝ × ℝ), IsCompact D ∧
      ∃ ε > 0, ∃ ρ, ∀ w, P w → ∀ R ≥ ρ, (∀ z ∈ C, dist (w z) (u z) < ε) →
        (∀ ζ ∈ D, dist (w (positiveEndChart q (ζ + (2 * R, 0)))) (v ζ) < ε) →
        ∃ R', |R' - R| < δ ∧ ∀ z ∈ thricePuncturedSphereReal, w z = g R' z := by
  have hS := isOpen_thricePuncturedSphereReal
  have : LocallyCompactSpace thricePuncturedSphereReal := hS.locallyCompactSpace
  let E : CompactExhaustion thricePuncturedSphereReal := default
  -- Otherwise there are solutions `w_n` outside the family that converge to the broken one.
  by_contra! hcon
  choose w hwP R hRn hC hD hne using fun n : ℕ ↦
    hcon (Subtype.val '' E n) (Subtype.coe_image_subset _ _)
      ((E.isCompact n).image continuous_subtypeVal) (Metric.closedBall 0 n)
      (isCompact_closedBall _ _) (1 / (n + 1)) Nat.one_div_pos_of_nat n
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono hRn tendsto_natCast_atTop_atTop
  have hwu : TendstoLocallyUniformlyOn w u atTop thricePuncturedSphereReal := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).2 fun T hTS hT ↦
      tendstoUniformlyOn_of_dist_le tendsto_one_div_add_atTop_nhds_zero_nat ?_
    obtain ⟨n₀, hn₀⟩ := E.exists_superset_of_isCompact
      (IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hT)
    filter_upwards [eventually_ge_atTop n₀] with n hn z hz
    exact (hC n z ⟨⟨z, hTS hz⟩, E.subset hn (hn₀ hz), rfl⟩).le
  have hwv : TendstoLocallyUniformly
      (fun n ζ ↦ (w n ∘ positiveEndChart q) (ζ + (2 * R n, 0))) v atTop := by
    rw [← tendstoLocallyUniformlyOn_univ]
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun T _ hT ↦
      tendstoUniformlyOn_of_dist_le tendsto_one_div_add_atTop_nhds_zero_nat ?_
    obtain ⟨a, ha⟩ := hT.isBounded.subset_closedBall 0
    filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn ζ hζ
    exact (hD n ζ (Metric.closedBall_subset_closedBall (Nat.ceil_le.1 hn) (ha hζ))).le
  -- The convergence is in `C¹`, so the hypothesis on sequences applies.
  have hdwu := (ω.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn hS hKs hKt hJ
    (.of_forall fun n ↦ (hP _ (hwP n)).1) (.of_forall fun n z hz ↦
      (ω.floerOperator_eq_zero_iff J Ks Kt _ z).1 ((hP _ (hwP n)).2 z hz)) hwu).2.1
  have hdwv := (ω.tendstoLocallyUniformly_fderiv_comp_positiveEndChart_add hHper hH
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ hJeq) hJeq hKst
    (hR.const_mul_atTop two_pos) (.of_forall fun n ↦ (hP _ (hwP n)).1)
    (.of_forall fun n ↦ (hP _ (hwP n)).2) hwv).2
  obtain ⟨R', hR', heq⟩ := hseq w R hR hwP hwu hdwu hwv hdwv
  obtain ⟨n, hn, hnδ⟩ := (heq.and (Metric.tendsto_nhds.1 hR' δ hδ)).exists
  obtain ⟨z, hz, hzn⟩ := hne n (R' n) (by simpa [Real.dist_eq] using hnδ)
  exact hzn (hn z hz)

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
  have h := exists_isCompact_forall_exists_eq_of_forall_tendsto (u := u) (v := v)
    (g := fun R z ↦ preglueEnd q x u v R z +
      continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
    ((hH q).of_le (by norm_num)) (hHper q) (hJ.of_le one_le_two) (hJeq q) hKs hKt (hKst q)
    (P := fun w ↦ ContDiffOn ℝ (⊤ : ℕ∞) w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w z = 0) ∧
      (∀ r, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w ∘ positiveEndChart r) ζ ∈ K) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
        (fun t ↦ (w ∘ positiveEndChart q) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)) ∧
      ∀ r ≠ q, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        (fun t ↦ (w ∘ positiveEndChart r) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) (y r))))
    (fun w hw ↦ ⟨hw.1, hw.2.1⟩) (fun w R hR hw hwu hdwu hwv hdwv ↦
      exists_tendsto_eventually_eq_preglueEnd_add_continuousValue q hH hHper isOpen_univ
        (fun r ↦ (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ
          (hJeq r)).contDiffOn)
        (fun r ↦ periodic_of_forall_positiveEndChart_eq r (hJeq r)) hK (subset_univ _) hJet hL hnd
        hJeq hKst hx hxper hxK hxp hxpper hxpK hy hyper hyK hu hv hvp hκ₀ hux huy hvx hvxp hp hpt hm
        hr hξ hR (fun n ↦ (hw n).1.of_le (WithTop.coe_le_coe.2 le_top)) (fun n ↦ (hw n).2.1)
        (fun r n ↦ (hw n).2.2.1 r) (.of_forall fun n ↦ (hw n).2.2.2.1)
        (fun r hr ↦ .of_forall fun n ↦ (hw n).2.2.2.2 r hr) hwu hdwu hwv hdwv) hδ
  simpa only [and_imp] using h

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

/-- If the loops of a map `w` of period one in `t` converge in `C¹` on one period to an orbit `x` of
`X_{G_t}`, then the derivative of `w` is eventually bounded. -/
private theorem exists_eventually_forall_norm_fderiv_le_of_orbit {G : ℝ → V → ℝ}
    (hG : ContDiff ℝ 1 (uncurry G)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t) {w : ℝ × ℝ → V}
    (hw : ∀ s t, w (s, t + 1) = w (s, t)) {l : Filter ℝ} {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
    (h : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖w (s, t) - x t‖ +
      ‖fderiv ℝ w (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤ c s) :
    ∃ C, ∀ᶠ s in l, ∀ t, ‖fderiv ℝ w (s, t)‖ ≤ C := by
  have hX : Continuous fun t ↦ ω.hamiltonianVectorField (G t) (x t) := by
    simpa only [funext fun t ↦ (hx t).deriv] using
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField hG hx).continuous_deriv le_rfl
  exact exists_eventually_forall_norm_fderiv_le one_pos hw
    ((smulRightL ℝ ℝ ℝ (ℝ × ℝ) V (snd ℝ ℝ ℝ)).continuous.comp hX).continuousOn hc
    (h.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht))

/-- If a map `u` on `S` converges in `C¹` along the end `q` to an orbit `x` and along every other
end `r` to an orbit `y_r`, then its readings in the end charts have bounded derivatives far out. -/
private theorem exists_forall_norm_fderiv_comp_positiveEndChart_le {H : Puncture → ℝ → V → ℝ}
    (hH : ∀ r, ContDiff ℝ 3 (uncurry (positiveEndHamiltonian H r))) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    {y : Puncture → ℝ → V} (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    {u : ℝ × ℝ → V} {c : ℝ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ c s)
    (huy : ∀ r ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t) - (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤ c s)
    (r : Puncture) :
    ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ C := by
  have hper (s t : ℝ) : (u ∘ positiveEndChart r) (s, t + 1) = (u ∘ positiveEndChart r) (s, t) := by
    simp only [comp_apply, positiveEndChart_add_one]
  have h1 := (hH r).of_le (m := 1) (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ s in atTop, ∀ t, ‖fderiv ℝ (u ∘ positiveEndChart r) (s, t)‖ ≤ C := by
    rcases eq_or_ne r q with rfl | hr
    · exact exists_eventually_forall_norm_fderiv_le_of_orbit h1 hx hper hc hux
    · exact exists_eventually_forall_norm_fderiv_le_of_orbit h1 (hy r hr) hper hc (huy r hr)
  obtain ⟨b, hb⟩ := eventually_atTop.1 hC
  exact ⟨b, C, fun ζ hζ ↦ hb ζ.1 hζ ζ.2⟩

/-- **A cylinder between two orbits has bounded derivative and coefficients.** If a `C¹` cylinder
`v` of period one in `t` converges in `C¹` on one period to orbits `x` and `x₊` of `X_{G_t}` at
`∓∞`, then its derivative and the coefficient field on jets of the linearized Floer operator of the
datum `G_t dt` along `v` are bounded. -/
private theorem exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le {G : ℝ → V → ℝ}
    (hG : ContDiff ℝ 2 (uncurry G)) (hGper : Periodic G 1)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t) (hxper : Periodic x 1)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (G t) (xp t)) t) (hxpper : Periodic xp 1)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {c c' : ℝ → ℝ} (hc : Tendsto c atBot (𝓝 0)) (hc' : Tendsto c' atTop (𝓝 0))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (x t))‖ ≤ c s)
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (xp t))‖ ≤
        c' s) :
    ∃ B, ∀ z, ‖fderiv ℝ v z‖ ≤ B ∧
      ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ G p.2) v z‖ ≤ B := by
  set F := ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
    (fun p ↦ G p.2) v
  have hdper (s : ℝ) := fderiv_add_snd_of_periodic_snd (𝕜 := ℝ) (f := v) (fun s t ↦ hvp s t) s
  have hend {l : Filter ℝ} {y : ℝ → V} {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
      (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (G t) (y t)) t) (hyper : Periodic y 1)
      (h : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - y t‖ + ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (G t) (y t))‖ ≤ c s) :
      ∃ C, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖(fderiv ℝ v (s, t), F (s, t))‖ ≤ C := by
    obtain ⟨C₁, h₁⟩ := exists_eventually_forall_norm_fderiv_le_of_orbit (hG.of_le one_le_two) hy
      (fun s t ↦ hvp s t) hc h
    obtain ⟨C₂, h₂⟩ := exists_eventually_forall_norm_floerJetCoeff_le ω hGper hG hJq hJqper
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hG.of_le one_le_two) hy).continuous
      hyper
      (Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hyper hc
        (h.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)))
      (Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hdper
        (fun t ↦ by simp only [hGper t, hyper t]) hc
        (h.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht)))
    exact ⟨max C₁ C₂, (h₁.and h₂).mono fun s hs t ht ↦ max_le_max (hs.1 t) (hs.2 t ht)⟩
  obtain ⟨C₁, h₁⟩ := hend hc hx hxper hvx
  obtain ⟨C₂, h₂⟩ := hend hc' hxp hxpper hvxp
  obtain ⟨a, ha⟩ := eventually_atBot.1 h₁
  obtain ⟨b, hb⟩ := eventually_atTop.1 h₂
  have hT : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn (hv.continuous_fderiv one_ne_zero).continuousOn
  have hFc : Continuous F := ω.continuous_floerJetCoeff_snd
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) hJq hG hv
  obtain ⟨C', hC'⟩ := hT.exists_bound_of_continuousOn (f := F) hFc.continuousOn
  refine ⟨max (max C C') (max C₁ C₂), fun ⟨s, t⟩ ↦ ?_⟩
  -- Both fields have period one in `t`, so it suffices to bound them over `t ∈ [0, 1]`.
  have hper : Periodic (fun t ↦ (fderiv ℝ v (s, t), F (s, t))) 1 := fun t ↦ by
    have hT := ω.floerJetCoeff_comp_add_right
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ G p.2) v
      ((0 : ℝ), (1 : ℝ)) (s, t)
    have hv1 : (fun z ↦ v (z + ((0 : ℝ), (1 : ℝ)))) = v := funext fun ⟨a, b⟩ ↦ by
      simpa using hvp a b
    simp only [Prod.snd_add, hJqper _, hGper _, hv1, Prod.mk_add_mk, add_zero] at hT
    exact Prod.ext (hdper s t) hT.symm
  obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ one_pos t
  have ht := Ico_subset_Icc_self ht'
  refine norm_prod_le_iff.1 (he ▸ ?_ : ‖(fderiv ℝ v (s, t), F (s, t))‖ ≤ _)
  rcases le_total s a with hsa | hsa
  · exact (ha s hsa t' ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_total b s with hsb | hsb
  · exact (hb s hsb t' ht).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hst : (s, t') ∈ Icc a b ×ˢ Icc (0 : ℝ) 1 := ⟨⟨hsa, hsb⟩, ht⟩
    exact (max_le_max (hC _ hst) (hC' _ hst)).trans (le_max_left _ _)

/-- **The action increases along a nonstationary cylinder.** Let `v` be a `C²` Floer cylinder of
period one with bounded derivative, for structures tamed by `ω` along `v`, whose loops converge
uniformly to orbits `x` and `x₊` at `∓∞`. If `∂s v` does not vanish at some point, then the action
of `x` is less than that of `x₊`. For smooth trajectories in a compact set this is
`IsConnectingTrajectory.hamiltonianAction_lt`; here `v` need only be `C²`. -/
private theorem hamiltonianAction_lt_of_fderiv_apply_ne_zero {G : ℝ → V → ℝ}
    (hG : ContDiff ℝ 1 (uncurry G)) {Jq : ℝ → V → AlmostComplexStructure V} {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (G t) (x t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (G t) (xp t)) t) {v : ℝ × ℝ → V}
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvJ : ∀ z, ω.Tames (Jq z.2 (v z)))
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ G p.2) v z = 0) {B : ℝ} (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hbot : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (htop : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) {z₀ : ℝ × ℝ}
    (hz₀ : fderiv ℝ v z₀ (1, 0) ≠ 0) : ω.hamiltonianAction G x < ω.hamiltonianAction G xp := by
  have hF (z : ℝ × ℝ) := (ω.floerOperator_eq_zero_iff (fun p y ↦ Jq p.2 y) _ _ v z).1 (hvF z)
  have hns : ∃ s t, v (s, t) ≠ v (0, t) := by
    by_contra! h
    exact hz₀ ((hasDerivAt_slice_left (hv.differentiable two_ne_zero z₀)).unique
      ((hasDerivAt_const z₀.1 (v (0, z₀.2))).congr_of_eventuallyEq
        (.of_forall fun s ↦ h s z₀.2)))
  by_contra! hle
  -- Otherwise the energy vanishes, which a nonstationary cylinder does not allow.
  exact ω.lintegral_floerEnergyDensity_ne_zero (J := fun z ↦ Jq z.2 (v z)) hG isOpen_univ
    (hv.of_le one_le_two).contDiffOn (subset_univ _) (fun z _ ↦ hvJ z) (fun z _ ↦ hF z) hvp hns
    ((ω.lintegral_floerEnergyDensity_eq_of_tendstoUniformly (J := fun z ↦ Jq z.2 (v z)) hG hv
      (fun s ↦ by simpa using hvp s 0) hvB hvJ hF hx hxp hbot htop).trans
        (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hle)))

/-- **Broken pairs of pants have bounded derivatives.** Let `u` be a map on `S` and `v` a cylinder
of period one in `t`, converging exponentially in `C¹` to orbits at all of their ends. Then the
derivative of `u` in the cylindrical metric, the derivative of `v`, and the coefficient field on
jets of the linearized Floer operator along `v` are bounded. -/
private theorem exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le_of_exp
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ r, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : Periodic (H q) 1) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    (hxpper : Periodic xp 1) {y : Puncture → ℝ → V} (hy : ∀ r ≠ q, ∀ t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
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
          C₀ * exp (-(κ₀ * s))) :
    ∃ B, (∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B) ∧
      (∀ z, ‖fderiv ℝ v z‖ ≤ B) ∧
      ∀ z, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z‖ ≤ B := by
  have hHe (r : Puncture) := contDiff_uncurry_positiveEndHamiltonian (hH r)
  have htop := tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀
  obtain ⟨Bu, huB⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le hu
    (exists_forall_norm_fderiv_comp_positiveEndChart_le hHe hx hy htop hux huy)
  obtain ⟨Bv, hvB⟩ := exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le
    ((hHe q).of_le (by norm_num)) (periodic_positiveEndHamiltonian hHper) hJq hJqper hx hxper hxp
    hxpper hv hvp (tendsto_const_mul_exp_mul_atBot C₀ hκ₀) htop hvx hvxp
  exact ⟨max Bu Bv, fun z hz ↦ (huB z hz).trans (le_max_left _ _),
    fun z ↦ (hvB z).1.trans (le_max_right _ _), fun z ↦ (hvB z).2.trans (le_max_right _ _)⟩

/-- **The broken pair of pants is not in the space it ends.** Let `M` be a set of restrictions to
`S` of maps whose far ends along `q` lie in the closed set `K`, on which the structures of the end
are tamed by `ω`, and whose loops along `q` have actions tending to that of `x₊`. Let `u` converge
to `x` along `q` and let `v` be a Floer cylinder from `x` to `x₊` with `∂s v z₀ ≠ 0`. If `M`
contains the restrictions of maps `g_R`, for large `R`, whose translates by `2R` along `q` converge
to `v`, then the restriction of `u` is not in `M`. -/
private theorem exists_apply_ne_of_mem {H : Puncture → ℝ → V → ℝ}
    (hH : ContDiff ℝ 3 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V} (hK : IsClosed K)
    (hJq : ∀ t, ∀ y ∈ K, ω.Tames (Jq t y)) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xp t)) t)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 2 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {B : ℝ} (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C₀ * exp (κ₀ * s))
    (hvtop : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) {z₀ : ℝ × ℝ}
    (hz₀ : fderiv ℝ v z₀ (1, 0) ≠ 0) {M : Set C(thricePuncturedSphereReal, V)} {R₁ : ℝ}
    (hM : ∀ f ∈ M, ∃ w : ℝ × ℝ → V, (∀ z, f z = w z) ∧
      (∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w ∘ positiveEndChart q) ζ ∈ K) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H q)
        (fun t ↦ (w ∘ positiveEndChart q) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H q) xp)))
    {g : ℝ → ℝ × ℝ → V} (hg : ∀ᶠ R in atTop, ContinuousOn (g R) thricePuncturedSphereReal)
    (hgM : ∀ᶠ R in atTop, ∀ f : C(thricePuncturedSphereReal, V), (∀ z, f z = g R z) → f ∈ M)
    (hgv : TendstoLocallyUniformly
      (fun R ζ ↦ g R (positiveEndChart q (ζ + (2 * R, 0)))) v atTop) :
    ∀ f ∈ M, ∃ z : thricePuncturedSphereReal, f z ≠ u z := fun f hf ↦ by
  have hvK := forall_mem_of_tendstoLocallyUniformly hK
    (fun f hf ↦ (hM f hf).imp fun w hw ↦ ⟨hw.1, hw.2.1⟩) hg hgM hgv
  have hA := hamiltonianAction_lt_of_fderiv_apply_ne_zero
    ((contDiff_uncurry_positiveEndHamiltonian hH).of_le (by norm_num)) hx hxp hv hvp
    (fun z ↦ hJq _ _ (hvK z)) hvF hvB
    (Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hxper
      (tendsto_const_mul_exp_mul_atBot C₀ hκ₀)
      (hvx.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)))
    hvtop hz₀
  obtain ⟨w, hfw, -, hAw⟩ := hM f hf
  exact exists_apply_ne_of_hamiltonianAction_ne hH hx hA.ne hu hκ₀ hux hAw hfw

/-- **A regular broken pair of pants is one end of the space of Floer pairs of pants.** Let
`2 < p < ∞`, and let the data on `S` be smooth and bounded in the metric with two derivatives, and
agree far out on every end `r` with structures `J_r(t)` and with the Hamiltonians `H_r`, which are
`C³` of period one. Let `K` be a compact set containing the orbits `x`, `x₊` of the end `q` and
`y_r` of every other end `r`, on which every `J_r` is tamed by `ω`, and in which every one-periodic
orbit of the end Hamiltonians is nondegenerate. Let `u` be a Floer pair of pants converging to `x`
along the end `q` and to `y_r` along every other end `r`, and `v` a Floer cylinder from `x` to `x₊`,
as in `exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular`; the
bounds on the derivatives of `u` and `v` and on the linearization coefficient along `v` assumed
there follow from the exponential convergence at the ends. Suppose that `u` is regular and rigid,
`D_u` having a bounded right inverse and zero kernel, and that `v` is regular of index one, `D_v`
having a bounded right inverse and a one-dimensional kernel. Let `z₀` be a point and `m` a
functional with `m (∂s v z₀) ≠ 0`.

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

The family does not depend on `M`. The actions of `x` and `x₊` are different, so `u` is not in `M`:
the cylinder `v` takes values in `K`, as a limit of far ends of elements of `M`, and `∂s v z₀ ≠ 0`,
so the action increases along `v`. -/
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
    {x xp : ℝ → V}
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
  have h2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hJe (r : Puncture) :=
    contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJs (hJeq r)
  have hJper (r : Puncture) := periodic_of_forall_positiveEndChart_eq r (hJeq r)
  obtain ⟨B, huB, hvB, hvBv⟩ := exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le_of_exp hH
    (hHper q) ((hJe q).of_le (by simp)) (hJper q) hx hxper hxp hxpper hy (hu.of_le one_le_two)
    (hv.of_le (by norm_num)) hvp hκ₀ hux huy hvx hvxp
  obtain ⟨C', ξ, ⟨a, hξc⟩, hξ, hseq⟩ :=
    exists_forall_exists_tendsto_eventually_eq_preglueEnd_add_continuousValue_of_regular
      (ω := ω) (ℓ := ⊤) le_top q hH hHper isOpen_univ (fun r ↦ ((hJe r).of_le h2).contDiffOn)
      ((hJe q).of_le (by simp)) hJper hK (subset_univ _) hJet hL hnd hJeq hKst hx hxper hxK hxp
      hxpper hxpK hy hyper hyK hu huF hv hvp hvF hκ₀ hux huy hvx hvxp huB hvB hvBv hp hpt hJs
      (by simpa using hKss) (by simpa using hKts) hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQu hDu hQv
      hdim hj hm
  refine ⟨C', ξ, hξ, fun M hM hgM ↦ ?_⟩
  have hξ0 : Tendsto ξ atTop (𝓝 0) := squeeze_zero_norm' (hξ.mono fun R hR ↦ hR.2.1)
    (tendsto_const_mul_exp_neg_mul_atTop C' hκ₀)
  have hgu := tendstoLocallyUniformlyOn_preglueEnd_add_continuousValue (q := q) (x := x) (u := u)
    (v := v) hξ0
  have hgv := tendstoLocallyUniformly_preglueEnd_add_continuousValue_positiveEndChart (q := q)
    (u := u) hxper hvp hξ0
  have hgc := hξ.mono fun R hR ↦ hR.2.2.1.continuousOn
  have hvtop := Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hxpper
    (tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀)
    (hvxp.mono fun s hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht))
  have hinj := ω.exists_forall_eq_of_eqOn_preglueEnd_add_continuousValue (hHper q)
    ((hH q).of_le (by norm_num)) ((hJe q).of_le (by simp)) (hJeq q) (hKst q) (u := u) hxper hvp
    hvtop.tendsto_at hm hξ0 (hξ.mono fun R hR ↦ hR.1) (hξ.mono fun R hR ↦ hR.2.2)
  have huM := exists_apply_ne_of_mem (hH q) hK.isClosed (hJet q) hx hxper hxp (hu.of_le one_le_two)
    (hv.of_le (by norm_num)) hvp hvF hvB hκ₀ hux hvx hvtop (z₀ := z₀) (fun h ↦ hm (by simp [h]))
    (fun f hf ↦ (hM f hf).imp fun w hw ↦ ⟨hw.1, hw.2.2.2.1 q, hw.2.2.2.2.1⟩) hgc hgM hgv
  have hnear (δ : ℝ) (hδ : 0 < δ) := forall_mem_exists_of_forall_exists hM
    (exists_isCompact_forall_exists_eq_of_forall_tendsto
      (g := fun R z ↦ preglueEnd q x u v R z +
        continuousValue p hasBoundedGeometry_cylindricalWeight (ξ R) z)
      ((hH q).of_le (by norm_num)) (hHper q) (hJs.of_le (by simp)) (hJeq q) (hKss.of_le h2)
      (hKts.of_le h2) (hKst q) (fun w hw ↦ ⟨hw.1, hw.2.1⟩) (fun w R hR hw hwu hdwu hwv hdwv ↦
        hseq hR (fun n ↦ (hw n).1.of_le (WithTop.coe_le_coe.2 le_top)) (fun n ↦ (hw n).2.1)
          (fun r n ↦ (hw n).2.2.1 r) (.of_forall fun n ↦ (hw n).2.2.2.1)
          (fun r hr ↦ .of_forall fun n ↦ (hw n).2.2.2.2 r hr) hwu hdwu hwv hdwv) hδ)
  obtain ⟨R₀, G, h₁, h₂, h₃, h₄⟩ := exists_isOpenEmbedding_of_forall_exists hu.continuousOn huM hgc
    hgM ((eventually_gt_atTop (max a 1)).mono fun R hR ↦
      (tendstoUniformlyOn_preglueEnd_add_continuousValue hp hpt
        (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
          ((contDiff_uncurry_positiveEndHamiltonian (hH q)).of_le (by norm_num)) hx) hxper
        (hu.of_le one_le_two) (hv.of_le (by norm_num)) hvp hj ((le_max_right _ _).trans_lt hR)
        le_rfl (hξc.continuousAt (Ioi_mem_nhds
          ((le_max_left _ _).trans_lt hR)))).tendstoLocallyUniformlyOn)
    hinj hgu hgv hnear
  exact ⟨R₀, G, h₁, h₂, h₃, hgu, hgv, h₄⟩

end TauCeti.SymplecticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Closed
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Manifold.ContMDiff.AddSmul
import TauCeti.Geometry.Symplectic.Floer.Compactness.MovingDomain
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The energy identity of a level of a bubble tree

Let `uₙ` be Floer solutions in a closed manifold `M`, for fixed data `K = K_s ds + K_t dt` and
`J(z, x)`, and let the rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at a point `w₀` of the
rescaled plane. A level of the bubble tree at `w₀` (`TauCeti.SmoothTwoForm.IsBubbleLevel`) has
composed centres `cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ`, a sphere `v`, bubbling points
`Z` with masses `m'`, and keeps an energy `a` in its composed unit discs `B_{κₙ}(cₙ)`. The level
records the masses of its bubbling points, but not that the mass `m` is all accounted for: energy
could stay in the neck between the level and its parent. This file proves that it does not, when
that neck carries little energy: the mass is the area of the sphere plus the masses of the bubbling
points,

`m = ∫ ω(∂ₛv, ∂ₜv) + ∑_{z ∈ Z} m' z`

(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`).
The energy in the necks inside the level, between the sphere and its bubbles, is not shown to
vanish here: the masses `m' z` are concentrations on shrinking discs, so that energy is counted in
them. The bubbling points of the level carry their masses in the form the theorem asks of a parent
(the field `TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball`, with the area of `v` over
small discs tending to `0` by `MeasureTheory.IntegrableOn.tendsto_setIntegral_ball_nhds_zero`
applied to `TauCeti.SmoothTwoForm.IsBubbleLevel.integrable`). So the identity applies again to a
level at one of those points, and shows that the neck between the two levels loses no energy when
it carries little energy, `m' z < a' + δ` for the normalisation `a'` of that level.

* **Convergence off the bubbling points** (in the namespace `TauCeti.SmoothTwoForm`,
  `IsBubbleLevel.tendstoUniformlyOn_sq_mul_floerEnergyDensity`). On compact sets off `Z`, the energy
  densities `κₙ² ρₙ(cₙ + κₙ w)` of the composed rescalings converge uniformly to the area density of
  `v`. The composed rescalings are Floer solutions for the rescaled data `κₙ K_{pₙ}(cₙ + κₙ w)`, a
  family over the parameters `((pₙ, cₙ), κₙ) → ((p₀, z₀), 0)`, so this is the convergence of energy
  densities on varying domains,
  `tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset` in the namespace
  `TauCeti.SmoothTwoForm`.
* **The energy of the composed discs** (`IsBubbleLevel.tendsto_setIntegral_ball_add_sum`). For
  `Z ⊆ B_R(0)`, the energies of `uₙ` over the composed discs `B_{κₙ R}(cₙ)` converge to the area of
  `v` over `B_R(0)` plus the masses of the bubbling points.
* **No energy is created** (`IsBubbleLevel.integral_add_sum_le`). The composed discs eventually lie
  in the discs of radius `εₙ r` about `sₙ + εₙ w₀` which carry the mass `m`, so the area of `v` plus
  the masses is at most `m`. This needs no hypothesis on the necks.

These three results hold for data `K_{s,p}`, `K_{t,p}` depending on parameters `pₙ → p₀`, as for
the levels built by `TauCeti.SmoothTwoForm.exists_pos_forall_exists_isBubbleLevel`; the last one
uses the neck estimate, which is stated for fixed data.
* **No energy is lost in the neck to the parent**
  (`IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`). The disc of radius
  `εₙ r` about `sₙ + εₙ w₀` is the composed disc `B_{κₙ R}(cₙ)` together with the neck
  `κₙ R ≤ |w - cₙ| ≤ 3 εₙ r`, read in the complex coordinate `w` (`Complex.equivRealProdCLM`). The
  annulus of this neck carries less than the threshold `δ` of the neck estimate in a closed manifold
  (`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`) when `m < a + δ`, and
  its energy is then at most a constant times the energies of its two collars and `(3 εₙ r)²`. The
  inner collar carries in the limit at most the area of `v` over `B_{2R}(0) \ B_{R/4}(0)`, small
  for large `R`, and the outer collar at most the difference of the concentrations of the parent at
  the radii `5 r` and `r / 2`, small for small `r`.

As elsewhere for maps of `ℝ × ℝ`, balls are taken for its sup norm, so the discs of the level are
squares; the neck estimate reads Euclidean annuli, which lie between such squares.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.tendstoUniformlyOn_sq_mul_floerEnergyDensity`: the energy densities of a level
  converge uniformly on compact sets off its bubbling points.
* `IsBubbleLevel.tendsto_setIntegral_ball_add_sum`: the energies of the composed discs converge to
  the area of the sphere over the disc plus the masses.
* `IsBubbleLevel.integral_add_sum_le`: the area of the sphere plus the masses is at most the mass of
  the parent.
* `IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`: the energy identity of a
  level, when the neck to its parent carries little energy.
* `IsBubbleLevel.exists_pos_eventually_setIntegral_neck_lt`,
  `IsBubbleLevel.eventually_eventually_setIntegral_inner_collar_lt` and
  `IsBubbleLevel.eventually_eventually_setIntegral_outer_collar_lt`: the neck between a level and
  its parent, and its two collars, eventually carry little energy.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy, and the energy
  identity of the bubbling in the proof that bubbles connect) and the proof of Theorem 5.3.1 (the
  bubble tree of a sequence of pseudoholomorphic spheres).
* T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*, J. Geom. Anal. **3**
  (1993), 63–98.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

omit [I.Boundaryless] [CompactSpace M] in
/-- Eventually, the closed square of radius `κₙ T` about the composed centre `cₙ = sₙ + εₙ s'ₙ` of a
level at `w₀` lies in the square of radius `εₙ r` about `sₙ + εₙ w₀`, for `r > 0`. -/
theorem IsBubbleLevel.eventually_closedBall_subset_ball {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hε : ∀ᶠ n in atTop, 0 < ε n) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, closedBall (s n + ε n • s' n) (ε n * ε' n * T) ⊆
      ball (s n + ε n • w₀) (ε n * r) := by
  have hlim : Tendsto (fun n ↦ ‖s' n - w₀‖ + ε' n * T) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ ‖s' n - w₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 h.tendsto_center
    simpa using h₁.add ((tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale).mul_const T)
  filter_upwards [hε, hlim.eventually (gt_mem_nhds hr)] with n hεn hn y hy
  rw [mem_closedBall_iff_norm] at hy
  rw [mem_ball_iff_norm]
  have hcσ : ‖s n + ε n • s' n - (s n + ε n • w₀)‖ = ε n * ‖s' n - w₀‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hεn.le]
  calc ‖y - (s n + ε n • w₀)‖
      ≤ ‖y - (s n + ε n • s' n)‖ + ‖s n + ε n • s' n - (s n + ε n • w₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε n * (‖s' n - w₀‖ + ε' n * T) := by rw [hcσ]; nlinarith
    _ < ε n * r := by gcongr

omit [I.Boundaryless] [CompactSpace M] in
/-- Eventually, the composed rescaling `w ↦ cₙ + κₙ w` of a level at `w₀` maps the closed square of
radius `T` into the square of radius `εₙ ρ` about `sₙ + εₙ w₀`, for `ρ > 0`. -/
private theorem IsBubbleLevel.eventually_forall_add_smul_mem_ball {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hε : ∀ᶠ n in atTop, 0 < ε n) (T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℝ × ℝ) T,
      s n + ε n • s' n + (ε n * ε' n) • w ∈ ball (s n + ε n • w₀) (ε n * ρ) := by
  filter_upwards [h.eventually_closedBall_subset_ball hε T hρ, hε,
    h.tendsto_scale self_mem_nhdsWithin] with n hn hεn hε'n w hw
  have hκn := (mul_pos hεn hε'n).le
  refine hn ?_
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκn]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hκn

omit [I.Boundaryless] [CompactSpace M] in
/-- The rescaled Hamiltonians `κ K_p(c + κ w)`, as one family over the parameters `((p, c), κ)` and
the points `w`, have Hamiltonian vector fields read in the charts continuous wherever
`(p, c + κ w)` lies in a set `W` on which those of the family `K` are. -/
private theorem continuousOn_rescale {W : Set (P × (ℝ × ℝ))} {K : P → ℝ × ℝ → M → ℝ}
    (hK : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry K))
      (W ×ˢ (extChartAt I α).target)) (α : M) :
    ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry fun (p : (P × (ℝ × ℝ)) × ℝ)
      (w : ℝ × ℝ) (x : M) ↦ p.2 * K p.1.1 (p.1.2 + p.2 • w) x))
      (((fun p ↦ (p.1.1.1, p.1.1.2 + p.1.2 • p.2)) ⁻¹' W) ×ˢ (extChartAt I α).target) :=
  (ω.contDiffOn_hamiltonianVectorFieldInChartAt_rescale (n := 0)
    (S := ((fun q : ((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) ↦ (q.1.1.1, q.1.1.2 + q.1.2 • q.2)) ⁻¹' W) ×ˢ
      (extChartAt I α).target)
    (T := W ×ˢ (extChartAt I α).target) (contDiffOn_zero.2 (hK α))
    fun _ hq ↦ ⟨hq.1, hq.2⟩).continuousOn

/-- **The energy densities of a level converge off its bubbling points.** Let `K_{s,p}`, `K_{t,p}`
be a family of data over parameters `p`, whose Hamiltonian vector fields read in the charts are
continuous on `W × M`, and let a level at `w₀` of the rescalings `w ↦ uₙ(sₙ + εₙ w)`
(`TauCeti.SmoothTwoForm.IsBubbleLevel`), for the data at parameters `pₙ → p₀`, have composed
centres `cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ`, bubbling points `Z` and sphere `v`.
Suppose that the scales `εₙ > 0` converge, that `sₙ + εₙ w₀ → z₀` with `(p₀, z₀) ∈ W`, and that
the maps `uₙ` are eventually `C¹` on the discs `B_{εₙ ρ}(sₙ + εₙ w₀)`. Then on every compact set
`K` off `Z` the energy densities `κₙ² ρₙ(cₙ + κₙ w)` of the composed rescalings converge uniformly
to the area density `ω(∂ₛv, ∂ₜv)` of `v`: the rescaled perturbation disappears in the limit. Fixed
data are the case of a one-point space of parameters. -/
theorem IsBubbleLevel.tendstoUniformlyOn_sq_mul_floerEnergyDensity {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {p : ℕ → P}
    (h : IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (he : Continuous e) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    {p₀ : P} {ε₀ ρ : ℝ} {z₀ : ℝ × ℝ} (hp : Tendsto p atTop (𝓝 p₀)) (hz₀ : (p₀, z₀) ∈ W)
    (hε : ∀ᶠ n in atTop, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 ε₀))
    (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀)) (hρ : 0 < ρ)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKZ : K ⊆ (↑Z : Set (ℝ × ℝ))ᶜ) :
    TendstoUniformlyOn (fun n w ↦ (ε n * ε' n) ^ 2 *
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (s n + ε n • s' n + (ε n * ε' n) • w))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop K := by
  classical
  set c : ℕ → ℝ × ℝ := fun n ↦ s n + ε n • s' n
  set κ : ℕ → ℝ := fun n ↦ ε n * ε' n
  set B : ℕ → Set (ℝ × ℝ) := fun n ↦ ball (s n + ε n • w₀) (ε n * ρ)
  replace hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (B n) := hu
  have hκt : Tendsto κ atTop (𝓝 0) :=
    tendsto_nhds_of_tendsto_nhdsWithin (h.tendsto_mul_scale hε hε₀)
  have hct : Tendsto c atTop (𝓝 z₀) := by
    simpa using h.tendsto_add_smul hε₀ hsw 0
  -- The rescaled maps `u'ₙ(w) = uₙ(cₙ + κₙ w)` on the domains `Ω' n`, the preimages of `B n` once
  -- `uₙ` is `C¹` there, solve the equation of the rescaled data, a family over `(cₙ, κₙ)`.
  set Ω' : ℕ → Set (ℝ × ℝ) := fun n ↦
    if ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (B n) then (fun w ↦ c n + κ n • w) ⁻¹' B n else ∅
  set W' : Set (((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) :=
    (fun p ↦ (p.1.1.1, p.1.1.2 + p.1.2 • p.2)) ⁻¹' W
  have hdom : ∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ, ∃ N ∈ 𝓝 y, ∀ᶠ n in atTop, N ⊆ Ω' n := by
    intro y _
    refine ⟨ball y 1, ball_mem_nhds y one_pos, ?_⟩
    filter_upwards [hu, h.eventually_forall_add_smul_mem_ball hε (‖y‖ + 1) hρ] with n hun hn w hw
    simp only [Ω', hun, ↓reduceIte, mem_preimage]
    refine hn w (mem_closedBall_zero_iff.2 ?_)
    have := norm_sub_norm_le w y
    linarith [mem_ball_iff_norm.1 hw]
  have hloc := tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset
    (ω := ω) (K := univ) (W := W') isCompact_univ (fun α _ ↦ continuousOn_rescale hXs α)
    (fun α _ ↦ continuousOn_rescale hXt α)
    he.continuousOn he_inj.injOn Z.finite_toSet.isClosed.isOpen_compl
    (p := fun n ↦ ((p n, c n), κ n)) (p₀ := ((p₀, z₀), 0))
    ((hp.prodMk_nhds hct).prodMk_nhds hκt)
    (fun w _ ↦ (hW.preimage (by fun_prop)).mem_nhds (by simpa [W'] using hz₀)) hdom
    (u := fun n w ↦ u n (c n + κ n • w))
    (fun n ↦ by
      by_cases hun : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (B n)
      · simp only [Ω', hun, ↓reduceIte]
        exact (hun.comp_add_smul (c n) (κ n)).mdifferentiableOn one_ne_zero
      · simp only [Ω', hun, ↓reduceIte]
        exact mdifferentiableOn_empty)
    (fun _ ↦ mapsTo_univ _ _) (h.contMDiff.contMDiffOn) (mapsTo_univ _ _)
    h.tendstoLocallyUniformlyOn fun α _ ↦ h.tendstoLocallyUniformlyOn_fderiv α
  simp only [zero_mul] at hloc
  -- On `K`, eventually inside the domains `Ω' n`, the extensions by zero are the rescaled
  -- densities `κₙ² ρₙ(cₙ + κₙ w)`.
  obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall 0
  refine ((hloc.mono hKZ).tendstoUniformlyOn hK).congr ?_
  filter_upwards [hu, h.eventually_forall_add_smul_mem_ball hε T hρ] with n hun hn w hw
  rw [indicator_of_mem (by simp only [Ω', hun, ↓reduceIte, mem_preimage]; exact hn w (hT hw))]
  exact ω.floerEnergyDensity_rescale

omit [I.Boundaryless] [CompactSpace M] in
/-- For `Z ⊆ B_R(0)` there is a radius `r > 0` at which every bubbling point `z` of a level carries
its mass on the composed discs `B_{κₙ r}(cₙ + κₙ z)`, and whose discs `B_r(z)` are pairwise disjoint
and lie in `B_R(0)`. -/
private theorem IsBubbleLevel.exists_pos_forall_tendsto_setIntegral_ball
    {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    {R : ℝ} (hZR : ↑Z ⊆ ball (0 : ℝ × ℝ) R) :
    ∃ r > 0, (∀ z ∈ Z, Tendsto
      (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop
      (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
      (∀ z ∈ Z, ball z r ⊆ ball 0 R) ∧
      Set.Pairwise (Z : Set (ℝ × ℝ)) (Disjoint on fun z ↦ ball z r) := by
  have hev : ∀ᶠ r in 𝓝[>] 0, (∀ z ∈ Z, Tendsto
      (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop
      (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
      (∀ z ∈ Z, ball z r ⊆ ball 0 R) ∧ ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → r + r ≤ dist z z' := by
    refine ((eventually_all_finset Z).2 fun z hz ↦ h.tendsto_setIntegral_ball z hz).and
      (((eventually_all_finset Z).2 fun z hz ↦ ?_).and ((eventually_all_finset Z).2 fun z _ ↦
        (eventually_all_finset Z).2 fun z' _ ↦ ?_))
    · obtain ⟨t, ht, hts⟩ := Metric.isOpen_iff.1 isOpen_ball z (hZR hz)
      filter_upwards [Ioo_mem_nhdsGT ht] with r hr using (ball_subset_ball hr.2.le).trans hts
    · by_cases hzz : z = z'
      · exact Eventually.of_forall fun _ h ↦ absurd hzz h
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hzz))] with r hr _
        linarith [hr.2]
  obtain ⟨r, ⟨hrlim, hrR, hrdisj⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, hrlim, hrR, fun z hz z' hz' hzz' ↦ ball_disjoint_ball (hrdisj z hz z' hz' hzz')⟩

/-- **The energies of the composed discs of a level converge.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendstoUniformlyOn_sq_mul_floerEnergyDensity`, and if
eventually `(pₙ, y) ∈ W` for all `y` in the discs `B_{εₙ ρ}(sₙ + εₙ w₀)`, then for every `R` with
`Z ⊆ B_R(0)` the energies of `uₙ` over the composed discs `B_{κₙ R}(cₙ)` converge to the area of
`v` over `B_R(0)` plus the masses `m'` of the bubbling points: off the bubbling points the energy
densities converge uniformly, and each bubbling point carries its mass. -/
theorem IsBubbleLevel.tendsto_setIntegral_ball_add_sum {Ks Kt : P → ℝ × ℝ → M → ℝ} {p : ℕ → P}
    (h : IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (he : Continuous e) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    {p₀ : P} {ε₀ ρ R : ℝ} {z₀ : ℝ × ℝ} (hp : Tendsto p atTop (𝓝 p₀)) (hz₀ : (p₀, z₀) ∈ W)
    (hε : ∀ᶠ n in atTop, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 ε₀))
    (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀)) (hρ : 0 < ρ)
    (hBW : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ), (p n, y) ∈ W)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
    (hZR : ↑Z ⊆ ball (0 : ℝ × ℝ) R) :
    Tendsto (fun n ↦ ∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 ((∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
        ∑ z ∈ Z, m' z)) := by
  classical
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set f : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v
  set F : ℕ → ℝ × ℝ → ℝ := fun n w ↦ (ε n * ε' n) ^ 2 *
    ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (s n + ε n • s' n + (ε n * ε' n) • w)
  -- The energy of `uₙ` over a disc `B_{κₙ r}(cₙ + κₙ z)` is the integral of `Fₙ` over `B_r(z)`.
  have hresc : ∀ᶠ n in atTop, ∀ z r, ∫ w in ball z r, F n w =
      ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y := by
    filter_upwards [hε, h.tendsto_scale self_mem_nhdsWithin] with n hεn hε'n z r
    rw [← ω.setIntegral_floerEnergyDensity_rescale_ball (mul_pos hεn hε'n) z r]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ ω.floerEnergyDensity_rescale.symm
  -- The densities `Fₙ` are eventually continuous on `closedBall 0 R`.
  have hFc : ∀ᶠ n in atTop, ContinuousOn (F n) (closedBall 0 R) := by
    filter_upwards [hBW, hu, h.eventually_forall_add_smul_mem_ball hε R hρ] with n hBWn hun hsub
    have hρc := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball hun
      (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α)
        fun y hy ↦ ⟨hBWn y.1 hy.1, hy.2⟩)
      (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α)
        fun y hy ↦ ⟨hBWn y.1 hy.1, hy.2⟩)
    exact continuousOn_const.mul (hρc.comp (by fun_prop) hsub)
  -- A radius `r` at which every bubbling point carries its mass, with disjoint discs in `B_R(0)`.
  obtain ⟨r, hr0, hrlim, hrR, hrdisj⟩ := h.exists_pos_forall_tendsto_setIntegral_ball hZR
  -- Split `closedBall 0 R` into the discs `B_r(z)`, `z ∈ Z`, and the rest `K`, compact off `Z`.
  set K : Set (ℝ × ℝ) := closedBall 0 R \ ⋃ z : Z, ball (z : ℝ × ℝ) r
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ ↦ isOpen_ball)
  have hKZ : K ⊆ (↑Z : Set (ℝ × ℝ))ᶜ := fun w hw hwZ ↦
    hw.2 (mem_iUnion.2 ⟨⟨w, hwZ⟩, mem_ball_self hr0⟩)
  have hsplit {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (closedBall 0 R)) :
      ∫ y in ball 0 R, g y = (∫ y in K, g y) + ∑ z ∈ Z, ∫ y in ball z r, g y := by
    rw [setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 R).symm,
      setIntegral_eq_setIntegral_sdiff_iUnion_add_sum (A := fun z : Z ↦ ball (z : ℝ × ℝ) r)
        (fun _ ↦ measurableSet_ball)
        (fun z z' hzz' ↦ hrdisj z.property z'.property (Subtype.coe_injective.ne hzz'))
        (fun z ↦ (hrR z z.property).trans ball_subset_closedBall) hg]
    exact congrArg _ (Finset.sum_coe_sort Z fun z ↦ ∫ y in ball z r, g y)
  -- Off the discs the densities converge uniformly; each disc carries its mass.
  have hKlim := (h.tendstoUniformlyOn_sq_mul_floerEnergyDensity he he_inj hW hXs hXt hp hz₀ hε
    hε₀ hsw hρ hu hKc hKZ).tendsto_setIntegral_of_continuousOn (μ := volume) hKc
      (isClosed_closedBall.sdiff (isOpen_iUnion fun _ ↦ isOpen_ball)).measurableSet
      (hFc.mono fun n hn ↦ hn.mono sdiff_subset)
  have hZlim : Tendsto (fun n ↦ ∑ z ∈ Z, ∫ y in ball z r, F n y) atTop
      (𝓝 (∑ z ∈ Z, (m' z + ∫ y in ball z r, f y))) :=
    tendsto_finsetSum _ fun z hz ↦ (hrlim z hz).congr' (hresc.mono fun n hn ↦ (hn z r).symm)
  have hRf : (∫ y in ball 0 R, f y) + ∑ z ∈ Z, m' z =
      (∫ y in K, f y) + ∑ z ∈ Z, (m' z + ∫ y in ball z r, f y) := by
    rw [hsplit h.integrable.integrableOn, Finset.sum_add_distrib]
    ring
  rw [hRf]
  refine (hKlim.add hZlim).congr' ?_
  filter_upwards [hresc, hFc] with n hn hFn
  rw [← hsplit (hFn.integrableOn_compact (isCompact_closedBall _ _)), hn 0 R, smul_zero, add_zero]

/-! ### Comparing discs of `ℂ` with squares of `ℝ × ℝ` -/

section Neck

variable {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- A point `w` of `ℂ` within `6 ε r` of `c` has real coordinates in the square of radius `7 ε r`
about `σ`. -/
private theorem equivRealProdCLM_mem_closedBall {σ c : ℝ × ℝ} {ε r : ℝ} {w : ℂ}
    (hcσ : ‖c - σ‖ < ε * r / 8) (hw : ‖w - equivRealProdCLM.symm c‖ ≤ 2 * (3 * (ε * r))) :
    equivRealProdCLM w ∈ closedBall σ (7 * (ε * r)) := by
  rw [mem_closedBall_iff_norm]
  calc ‖equivRealProdCLM w - σ‖ ≤ ‖equivRealProdCLM w - c‖ + ‖c - σ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 7 * (ε * r) := by linarith [norm_equivRealProdCLM_sub_le w c, norm_nonneg (c - σ)]

section Map

/-! The four comparisons below concern one map `u` near the centre `σ` of a disc of the parent and
the composed centre `c` of a level, at most `ε r / 8` apart, with `κ R ≤ 3 ε r`: the annuli about
`c` of the neck estimate, read in `ℂ`, against squares about `σ` and `c`. They all lie in the square
`closedBall σ (7 ε r)`, on which `u` is a Floer solution for tamed structures with integrable
energy density. -/

variable {u : ℝ × ℝ → M} {σ c : ℝ × ℝ} {ε r κ R : ℝ} (hω : ω.IsNondegenerate)
  (hJ : ∀ z ∈ closedBall σ (7 * (ε * r)), (hω.symplecticFormAt (u z)).Tames (J z (u z)))
  (hfl : ∀ z ∈ closedBall σ (7 * (ε * r)), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J z (u z)) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
  (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (closedBall σ (7 * (ε * r))))
  (hκ : 0 < κ) (hR : 8 ≤ R) (hab : κ * R ≤ 3 * (ε * r)) (hcσ : ‖c - σ‖ < ε * r / 8)
include hJ hfl hint hκ hR hab hcσ

omit [I.Boundaryless] [CompactSpace M] in
/-- The annulus `κ R / 4 ≤ |w - c| ≤ 6 ε r` carries at most the energy of the square of radius
`7 ε r` about `σ` minus that of the square of radius `κ` about `c`. -/
private theorem setIntegral_annulus_le_sub_ball :
    ∫ w in {w : ℂ | κ * R / 4 ≤ ‖w - equivRealProdCLM.symm c‖ ∧
        ‖w - equivRealProdCLM.symm c‖ ≤ 2 * (3 * (ε * r))},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
      (∫ y in ball σ (7 * (ε * r)), ω.floerEnergyDensity Ks Kt u y) -
        ∫ y in ball c κ, ω.floerEnergyDensity Ks Kt u y := by
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  have hκR : κ ≤ κ * R / 8 := by nlinarith
  refine hω.setIntegral_floerEnergyDensity_le_sub (fun z hz ↦ hJ z (ball_subset_closedBall hz))
    (fun z hz ↦ hfl z (ball_subset_closedBall hz)) (hint.mono_set ball_subset_closedBall)
    (fun y hy ↦ ?_) measurableSet_ball fun y hy ↦ ⟨?_, ?_⟩
  · rw [mem_ball_iff_norm] at hy ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub y c σ]
  · rw [mem_ball_iff_norm]
    linarith [hy.2, norm_sub_le_norm_equivRealProdCLM_symm_sub y c,
      norm_sub_le_norm_sub_add_norm_sub y c σ]
  · rw [mem_ball_iff_norm, not_lt]
    linarith [hy.1, norm_equivRealProdCLM_symm_sub_le_two_mul y c]

omit [I.Boundaryless] [CompactSpace M] hκ hR in
/-- The square of radius `ε r` about `σ` carries at most the energy of the square of radius `κ R`
about `c` plus that of the neck `κ R ≤ |w - c| ≤ 3 ε r`. -/
private theorem setIntegral_ball_le_add_annulus :
    ∫ y in ball σ (ε * r), ω.floerEnergyDensity Ks Kt u y ≤
      (∫ y in ball c (κ * R), ω.floerEnergyDensity Ks Kt u y) +
        ∫ w in {w : ℂ | κ * R ≤ ‖w - equivRealProdCLM.symm c‖ ∧
          ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (ε * r)},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) := by
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  set d : ℝ × ℝ → ℝ := fun y ↦ ‖equivRealProdCLM.symm y - equivRealProdCLM.symm c‖
  have hd : Continuous d := by fun_prop
  set D₁ : Set (ℝ × ℝ) := {y | d y < κ * R}
  set D₂ : Set (ℝ × ℝ) := {y | κ * R ≤ d y ∧ d y ≤ 3 * (ε * r)}
  have hεr : 0 < ε * r := by linarith [norm_nonneg (c - σ)]
  -- The disc `|w - c| ≤ 3 ε r` is the union of `D₁` and the neck `D₂`, and lies in the square.
  have hDG : D₁ ∪ D₂ ⊆ closedBall σ (7 * (ε * r)) := by
    intro y hy
    have h₁ : d y ≤ 3 * (ε * r) := hy.elim (fun h ↦ (h.trans_le hab).le) fun h ↦ h.2
    rw [mem_closedBall_iff_norm]
    linarith [norm_sub_le_norm_equivRealProdCLM_symm_sub y c,
      norm_sub_le_norm_sub_add_norm_sub y c σ]
  have hD₂ : MeasurableSet D₂ :=
    ((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)).measurableSet
  have hdisj : Disjoint D₁ D₂ := disjoint_left.2 fun y h₁ h₂ ↦ (h₁.trans_le h₂.1).false
  have hint' := hint.mono_set hDG
  have hBG : ball c (κ * R) ⊆ closedBall σ (7 * (ε * r)) := fun y hy ↦ by
    rw [mem_closedBall_iff_norm]
    linarith [mem_ball_iff_norm.1 hy, norm_sub_le_norm_sub_add_norm_sub y c σ]
  have hmono {S T : Set (ℝ × ℝ)} (hST : S ⊆ T) (hT : T ⊆ closedBall σ (7 * (ε * r))) :
      ∫ y in S, ω.floerEnergyDensity Ks Kt u y ≤ ∫ y in T, ω.floerEnergyDensity Ks Kt u y :=
    hω.setIntegral_floerEnergyDensity_mono_set hST (hint.mono_set hT) (J := fun z ↦ J z (u z))
      (fun z hz ↦ hJ z (hT hz)) (fun z hz ↦ hfl z (hT hz))
  calc ∫ y in ball σ (ε * r), ω.floerEnergyDensity Ks Kt u y
      ≤ ∫ y in D₁ ∪ D₂, ω.floerEnergyDensity Ks Kt u y := by
        refine hmono (fun y hy ↦ ?_) hDG
        by_cases hy₁ : d y < κ * R
        · exact Or.inl hy₁
        · refine Or.inr ⟨not_lt.1 hy₁, ?_⟩
          linarith [mem_ball_iff_norm.1 hy, norm_equivRealProdCLM_symm_sub_le_two_mul y c,
            norm_sub_le_norm_sub_add_norm_sub y σ c, norm_sub_rev σ c]
    _ = (∫ y in D₁, ω.floerEnergyDensity Ks Kt u y) + ∫ y in D₂, ω.floerEnergyDensity Ks Kt u y :=
        setIntegral_union hdisj hD₂ (hint'.mono_set subset_union_left)
          (hint'.mono_set subset_union_right)
    _ ≤ (∫ y in ball c (κ * R), ω.floerEnergyDensity Ks Kt u y) +
          ∫ y in D₂, ω.floerEnergyDensity Ks Kt u y := by
        refine add_le_add_left (hmono (fun y hy ↦ ?_) hBG) _
        rw [mem_ball_iff_norm]
        exact (norm_sub_le_norm_equivRealProdCLM_symm_sub y c).trans_lt hy

omit [I.Boundaryless] [CompactSpace M] in
/-- The inner collar `κ R / 2 ≤ |w - c| ≤ 3 κ R / 2` carries at most the energy of the square of
radius `2 κ R` about `c` minus that of the square of radius `κ R / 4`. -/
private theorem setIntegral_inner_collar_le_sub :
    ∫ w in {w : ℂ | κ * R / 2 ≤ ‖w - equivRealProdCLM.symm c‖ ∧
        ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (κ * R) / 2},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
      (∫ y in ball c (2 * (κ * R)), ω.floerEnergyDensity Ks Kt u y) -
        ∫ y in ball c (κ * R / 4), ω.floerEnergyDensity Ks Kt u y := by
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  have hκR : 0 < κ * R := mul_pos hκ (by linarith)
  have hT : ball c (2 * (κ * R)) ⊆ closedBall σ (7 * (ε * r)) := fun y hy ↦ by
    rw [mem_closedBall_iff_norm]
    linarith [mem_ball_iff_norm.1 hy, norm_sub_le_norm_sub_add_norm_sub y c σ]
  refine hω.setIntegral_floerEnergyDensity_le_sub (fun z hz ↦ hJ z (hT hz))
    (fun z hz ↦ hfl z (hT hz)) (hint.mono_set hT) (ball_subset_ball (by linarith))
    measurableSet_ball fun y hy ↦ ⟨?_, ?_⟩
  · rw [mem_ball_iff_norm]
    linarith [hy.2, norm_sub_le_norm_equivRealProdCLM_symm_sub y c]
  · rw [mem_ball_iff_norm, not_lt]
    linarith [hy.1, norm_equivRealProdCLM_symm_sub_le_two_mul y c]

omit [I.Boundaryless] [CompactSpace M] hκ hR hab in
/-- The outer collar `3 ε r / 2 ≤ |w - c| ≤ 9 ε r / 2` carries at most the energy of the square of
radius `5 ε r` about `σ` minus that of the square of radius `ε r / 2`. -/
private theorem setIntegral_outer_collar_le_sub :
    ∫ w in {w : ℂ | 3 * (ε * r) / 2 ≤ ‖w - equivRealProdCLM.symm c‖ ∧
        ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (3 * (ε * r)) / 2},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
      (∫ y in ball σ (5 * (ε * r)), ω.floerEnergyDensity Ks Kt u y) -
        ∫ y in ball σ (ε * r / 2), ω.floerEnergyDensity Ks Kt u y := by
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  have hεr : 0 < ε * r := by linarith [norm_nonneg (c - σ)]
  have hT : ball σ (5 * (ε * r)) ⊆ closedBall σ (7 * (ε * r)) :=
    ball_subset_ball (by linarith) |>.trans ball_subset_closedBall
  refine hω.setIntegral_floerEnergyDensity_le_sub (fun z hz ↦ hJ z (hT hz))
    (fun z hz ↦ hfl z (hT hz)) (hint.mono_set hT) (ball_subset_ball (by linarith))
    measurableSet_ball fun y hy ↦ ⟨?_, ?_⟩
  · rw [mem_ball_iff_norm]
    linarith [hy.2, norm_sub_le_norm_equivRealProdCLM_symm_sub y c,
      norm_sub_le_norm_sub_add_norm_sub y c σ]
  · rw [mem_ball_iff_norm, not_lt]
    linarith [hy.1, norm_equivRealProdCLM_symm_sub_le_two_mul y c,
      norm_sub_le_norm_sub_add_norm_sub y σ c, norm_sub_rev σ c]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The square about `σ` through the neck.** If the neck `κ R ≤ |w - c| ≤ 3 ε r` carries at most
`C (E_a + E_b + (3 ε r)²)`, for the energies `E_a`, `E_b` of its collars, then the square of radius
`ε r` about `σ` carries at most the energy of the square of radius `κ R` about `c` plus
`max C 0` times the energy of the shell between the squares of radii `κ R / 4` and `2 κ R` about
`c`, that of the shell between the squares of radii `ε r / 2` and `5 ε r` about `σ`, and
`(3 ε r)²`. -/
private theorem setIntegral_ball_le_add_mul_of_neck {C : ℝ}
    (hneck : ∫ w in {w : ℂ | κ * R ≤ ‖w - equivRealProdCLM.symm c‖ ∧
        ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (ε * r)},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
      C * ((∫ w in {w : ℂ | κ * R / 2 ≤ ‖w - equivRealProdCLM.symm c‖ ∧
          ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (κ * R) / 2},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
        (∫ w in {w : ℂ | 3 * (ε * r) / 2 ≤ ‖w - equivRealProdCLM.symm c‖ ∧
          ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (3 * (ε * r)) / 2},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + (3 * (ε * r)) ^ 2)) :
    ∫ y in ball σ (ε * r), ω.floerEnergyDensity Ks Kt u y ≤
      (∫ y in ball c (κ * R), ω.floerEnergyDensity Ks Kt u y) + max C 0 *
        (((∫ y in ball c (2 * (κ * R)), ω.floerEnergyDensity Ks Kt u y) -
          ∫ y in ball c (κ * R / 4), ω.floerEnergyDensity Ks Kt u y) +
        ((∫ y in ball σ (5 * (ε * r)), ω.floerEnergyDensity Ks Kt u y) -
          ∫ y in ball σ (ε * r / 2), ω.floerEnergyDensity Ks Kt u y) + (3 * (ε * r)) ^ 2) := by
  have hεr : 0 < ε * r := by linarith [norm_nonneg (c - σ)]
  -- The collars lie in the square of radius `7 ε r` about `σ`, so they carry nonnegative energy.
  have hcol {r₁ r₂ : ℝ} (h₂ : r₂ ≤ 2 * (3 * (ε * r))) :
      0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - equivRealProdCLM.symm c‖ ∧
        ‖w - equivRealProdCLM.symm c‖ ≤ r₂}, ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) :=
    setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus
      (J := fun z ↦ J z (u z)) hfl hJ fun w hw ↦
        equivRealProdCLM_mem_closedBall hcσ (hw.2.trans h₂))
  have ha := hcol (r₁ := κ * R / 2) (r₂ := 3 * (κ * R) / 2) (by linarith)
  have hb := hcol (r₁ := 3 * (ε * r) / 2) (r₂ := 3 * (3 * (ε * r)) / 2) (by linarith)
  have hia := setIntegral_inner_collar_le_sub hω hJ hfl hint hκ hR hab hcσ
  have hib := setIntegral_outer_collar_le_sub hω hJ hfl hint hcσ
  have hC : C * ((∫ w in {w : ℂ | κ * R / 2 ≤ ‖w - equivRealProdCLM.symm c‖ ∧
          ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (κ * R) / 2},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
        (∫ w in {w : ℂ | 3 * (ε * r) / 2 ≤ ‖w - equivRealProdCLM.symm c‖ ∧
          ‖w - equivRealProdCLM.symm c‖ ≤ 3 * (3 * (ε * r)) / 2},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + (3 * (ε * r)) ^ 2) ≤
      max C 0 * (((∫ y in ball c (2 * (κ * R)), ω.floerEnergyDensity Ks Kt u y) -
          ∫ y in ball c (κ * R / 4), ω.floerEnergyDensity Ks Kt u y) +
        ((∫ y in ball σ (5 * (ε * r)), ω.floerEnergyDensity Ks Kt u y) -
          ∫ y in ball σ (ε * r / 2), ω.floerEnergyDensity Ks Kt u y) + (3 * (ε * r)) ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C 0))
  linarith [setIntegral_ball_le_add_annulus hω hJ hfl hint hab hcσ]

end Map

end Neck

/-! ### The energy identity -/

section Identity

/-- **No energy is created in a level of a bubble tree.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball_add_sum`, let the maps `uₙ` solve the
Floer equation for the data at `pₙ` on the discs `B_{εₙ ρ}(sₙ + εₙ w₀)`, for structures `Jₙ(z, x)`
tamed by `ω` there, and let the rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at `w₀`: for
small `r > 0` the energies of `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + g r`,
with `g r → 0` as `r → 0⁺`. Then the area of the sphere `v` of the level plus the masses of its
bubbling points is at most `m`. -/
theorem IsBubbleLevel.integral_add_sum_le (hω : ω.IsNondegenerate) {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {p : ℕ → P} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (h : IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (he : Continuous e) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    {p₀ : P} {m ε₀ ρ : ℝ} {z₀ : ℝ × ℝ} {g : ℝ → ℝ} (hp : Tendsto p atTop (𝓝 p₀))
    (hz₀ : (p₀, z₀) ∈ W) (hε : ∀ᶠ n in atTop, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 ε₀))
    (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀)) (hρ : 0 < ρ)
    (hBW : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ), (p n, y) ∈ W)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
    (hJt : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ), ∀ x,
      (hω.symplecticFormAt x).Tames (J n y x))
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop (𝓝 (m + g r)))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z ≤ m := by
  obtain ⟨R₀, hR₀⟩ := Z.finite_toSet.isBounded.subset_ball 0
  refine le_of_tendsto (((aecover_ball (x := 0) tendsto_id).integral_tendsto_of_countably_generated
    h.integrable).add_const _)
    ((eventually_ge_atTop R₀).mono fun R hR ↦ ge_of_tendsto (by simpa using hg.const_add m) ?_)
  -- For small `r`, the composed discs `B_{κₙ R}(cₙ)` eventually lie in the discs of the parent.
  filter_upwards [hm, Ioo_mem_nhdsGT hρ] with r hr hr'
  refine le_of_tendsto_of_tendsto (h.tendsto_setIntegral_ball_add_sum he he_inj hW hXs hXt hp hz₀
    hε hε₀ hsw hρ hBW hu (hR₀.trans (ball_subset_ball hR))) hr ?_
  filter_upwards [h.eventually_closedBall_subset_ball hε R hr'.1, hε, hBW, hu, hJt, hfl]
    with n hsubn hεn hBWn hun hJtn hfln
  have hcb : closedBall (s n + ε n • w₀) (ε n * r) ⊆ ball (s n + ε n • w₀) (ε n * ρ) :=
    closedBall_subset_ball (mul_lt_mul_of_pos_left hr'.2 hεn)
  have hcn := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball hun
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α)
      fun y hy ↦ ⟨hBWn y.1 hy.1, hy.2⟩)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α)
      fun y hy ↦ ⟨hBWn y.1 hy.1, hy.2⟩)
  exact hω.setIntegral_floerEnergyDensity_mono_set (ball_subset_closedBall.trans hsubn)
    (((hcn.mono hcb).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) (J := fun z ↦ J n z (u n z))
    (fun z hz ↦ hJtn _ (hcb (ball_subset_closedBall hz)) _)
    (fun z hz ↦ hfln z (hcb (ball_subset_closedBall hz)))

variable {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [I.Boundaryless] [CompactSpace M] in
/-- Eventually, the energy densities of `C¹` maps `uₙ` on discs inside `V` are continuous there, for
data continuous over `V`. -/
private theorem eventually_continuousOn_floerEnergyDensity_ball {V : Set (ℝ × ℝ)} {ρ : ℝ}
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hBV : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ V)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ))) :
    ∀ᶠ n in atTop, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n))
      (ball (s n + ε n • w₀) (ε n * ρ)) := by
  filter_upwards [hBV, hu] with n hBVn hun
  exact ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball hun
    (fun α ↦ (hXs α).mono (prod_mono hBVn subset_rfl))
    (fun α ↦ (hXt α).mono (prod_mono hBVn subset_rfl))

omit [I.Boundaryless] [CompactSpace M] in
/-- The comparisons between the annuli about the composed centres `cₙ` of a level at `w₀` and the
squares about `cₙ` and `sₙ + εₙ w₀` eventually apply to `uₙ`, on the square of radius `7 εₙ r` about
`sₙ + εₙ w₀`, for `r > 0` with `7 r < ρ` and every `R`. -/
private theorem IsBubbleLevel.eventually_comparison (hω : ω.IsNondegenerate) {V : Set (ℝ × ℝ)}
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hε : ∀ᶠ n in atTop, 0 < ε n) {ρ r : ℝ} (hr : 0 < r) (hrρ : 7 * r < ρ) (R : ℝ)
    (hBV : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ V)
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hcont : ∀ᶠ n in atTop, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n))
      (ball (s n + ε n • w₀) (ε n * ρ))) :
    ∀ᶠ n in atTop, 0 < ε n * ε' n ∧ ε n * ε' n * R ≤ 3 * (ε n * r) ∧
      ‖s n + ε n • s' n - (s n + ε n • w₀)‖ < ε n * r / 8 ∧
      closedBall (s n + ε n • w₀) (7 * (ε n * r)) ⊆ ball (s n + ε n • w₀) (ε n * ρ) ∧
      (∀ z ∈ closedBall (s n + ε n • w₀) (7 * (ε n * r)),
        (hω.symplecticFormAt (u n z)).Tames (J z (u n z))) ∧
      (∀ z ∈ closedBall (s n + ε n • w₀) (7 * (ε n * r)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
          (ω.perturbedMFDeriv Ks Kt (u n) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt (u n))
        (closedBall (s n + ε n • w₀) (7 * (ε n * r))) := by
  have habR : ∀ᶠ n in atTop, ε' n * R < 3 * r :=
    ((tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale).mul_const R).eventually
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [hε, h.tendsto_scale self_mem_nhdsWithin, hBV, hfl, hcont, habR,
    h.eventually_closedBall_subset_ball hε 0 (by positivity : (0 : ℝ) < r / 8)]
    with n hεn hε'n hBVn hfln hcn habn hcl
  -- Everything happens in the square of radius `7 εₙ r`, inside the domain of `uₙ`.
  have hG7 : closedBall (s n + ε n • w₀) (7 * (ε n * r)) ⊆ ball (s n + ε n • w₀) (ε n * ρ) :=
    closedBall_subset_ball (by nlinarith)
  refine ⟨mul_pos hεn hε'n, by nlinarith, ?_, hG7, fun z hz ↦ hJt _ (hBVn (hG7 hz)) _,
    fun z hz ↦ hfln z (hG7 hz),
    (hcn.mono hG7).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)⟩
  have := hcl (mem_closedBall_self (by simp))
  rwa [mem_ball_iff_norm, ← mul_div_assoc] at this

omit [I.Boundaryless] [CompactSpace M] in
/-- **The discs of the parent through the neck.** Let `C` and `δ` be the constants of the neck
estimate `IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`, in the
namespace `TauCeti.SmoothTwoForm`, for solutions on open subsets of `D`. Let a level at `w₀` of
the rescalings `w ↦ uₙ(sₙ + εₙ w)` have composed centres `cₙ` and composed scales `κₙ`, let the
`uₙ` be eventually `C³` solutions of the Floer equation on the discs `B_{εₙ ρ}(sₙ + εₙ w₀) ⊆ D`, and
let `r > 0` with `7 r < ρ` and `R ≥ 8` be such that eventually the disc of radius `7 εₙ r` about
`sₙ + εₙ w₀` carries less than `a + δ`, and `(3 εₙ r)² < δ`. Then eventually the disc of radius
`εₙ r` about `sₙ + εₙ w₀` carries at most the energy of the composed disc `B_{κₙ R}(cₙ)` plus
`max C 0` times the energies of the shells `B_{2 κₙ R}(cₙ) \ B_{κₙ R / 4}(cₙ)`
and `B_{5 εₙ r}(sₙ + εₙ w₀) \ B_{εₙ r / 2}(sₙ + εₙ w₀)` and `(3 εₙ r)²`. -/
private theorem IsBubbleLevel.eventually_setIntegral_ball_le_add_mul (hω : ω.IsNondegenerate)
    {V D : Set (ℝ × ℝ)} (hDV : D ⊆ V) (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {δ C : ℝ}
    (hC : ∀ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w₀ : ℂ⦄ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      IsOpen Ω → Ω ⊆ D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) →
      (∀ w ∈ {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b}, equivRealProdCLM w ∈ Ω) →
      ∫ w in {w : ℂ | a / 4 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 2 * b},
        ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) < δ → b ^ 2 < δ →
      ∫ w in {w : ℂ | a ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ b},
          ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤
        C * ((∫ w in {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * a / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) +
          (∫ w in {w : ℂ | b / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
            ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w)) + b ^ 2))
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hε : ∀ᶠ n in atTop, 0 < ε n) {ρ r R : ℝ} (hr : 0 < r) (hrρ : 7 * r < ρ) (hR : 8 ≤ R)
    (hBD : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ D)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hcont : ∀ᶠ n in atTop, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n))
      (ball (s n + ε n • w₀) (ε n * ρ)))
    (h7 : ∀ᶠ n in atTop, ∫ y in ball (s n + ε n • w₀) (7 * (ε n * r)),
      ω.floerEnergyDensity Ks Kt (u n) y < a + δ)
    (hb : ∀ᶠ n in atTop, (3 * (ε n * r)) ^ 2 < δ) :
    ∀ᶠ n in atTop, ∫ y in ball (s n + ε n • w₀) (ε n * r), ω.floerEnergyDensity Ks Kt (u n) y ≤
      (∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R), ω.floerEnergyDensity Ks Kt (u n) y) +
        max C 0 * (((∫ y in ball (s n + ε n • s' n) (2 * (ε n * ε' n * R)),
            ω.floerEnergyDensity Ks Kt (u n) y) -
          ∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R / 4),
            ω.floerEnergyDensity Ks Kt (u n) y) +
        ((∫ y in ball (s n + ε n • w₀) (5 * (ε n * r)), ω.floerEnergyDensity Ks Kt (u n) y) -
          ∫ y in ball (s n + ε n • w₀) (ε n * r / 2), ω.floerEnergyDensity Ks Kt (u n) y) +
        (3 * (ε n * r)) ^ 2) := by
  filter_upwards [hBD, hu, hfl, h.eventually_setIntegral_ball_eq, h7, hb,
    h.eventually_comparison hω hJt hε hr hrρ R (hBD.mono fun _ hn ↦ hn.trans hDV) hfl hcont]
    with n hBDn hun hfln haeq h7n hbn ⟨hκn, hab', hcσ, hG7, hJ', hfl', hint'⟩
  -- The neck estimate applies to the neck `κₙ R ≤ |w - cₙ| ≤ 3 εₙ r`, of small energy.
  refine setIntegral_ball_le_add_mul_of_neck hω hJ' hfl' hint' hκn hR hab' hcσ ?_
  refine hC (by positivity) hab' isOpen_ball hBDn hun hfln
    (fun w hw ↦ hG7 (equivRealProdCLM_mem_closedBall hcσ hw.2)) ?_ hbn
  refine (setIntegral_annulus_le_sub_ball hω hJ' hfl' hint' hκn hR hab' hcσ).trans_lt ?_
  rw [haeq]
  linarith

omit [I.Boundaryless] [CompactSpace M] in
/-- **The upper bound of the energy identity, up to `η`.** Let `E n S` be the energy of `uₙ` over
a set `S`, and suppose that the energies of the composed discs `B_{κₙ R}(cₙ)` converge to
`F R + S₀` for `R ≥ R₀`, with `F R → A`, that the parent concentrates the mass `m` at `w₀` up to
`g r → 0`, and that for `r > 0` with `7 r < ρ` and `R ≥ 8` the disc `B_{εₙ r}(sₙ + εₙ w₀)` is
eventually controlled through the neck as in
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_ball_le_add_mul`. Then
`m ≤ A + S₀ + (2 + 5 max C 0) η` for every `η > 0` with `2 η < a + δ - m`. -/
private theorem le_add_add_mul_of_forall_eventually_le {E : ℕ → Set (ℝ × ℝ) → ℝ}
    {F g : ℝ → ℝ} {A S₀ m δ C ρ ε₀ R₀ η : ℝ}
    (hL : ∀ R, R₀ ≤ R → Tendsto (fun n ↦ E n (ball (s n + ε n • s' n) (ε n * ε' n * R))) atTop
      (𝓝 (F R + S₀)))
    (hAR : Tendsto F atTop (𝓝 A))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ E n (ball (s n + ε n • w₀) (ε n * r))) atTop
      (𝓝 (m + g r)))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) (hε₀ : Tendsto ε atTop (𝓝 ε₀))
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hchain : ∀ r R, 0 < r → 7 * r < ρ → 8 ≤ R →
      (∀ᶠ n in atTop, E n (ball (s n + ε n • w₀) (7 * (ε n * r))) < a + δ) →
      (∀ᶠ n in atTop, (3 * (ε n * r)) ^ 2 < δ) →
      ∀ᶠ n in atTop, E n (ball (s n + ε n • w₀) (ε n * r)) ≤
        E n (ball (s n + ε n • s' n) (ε n * ε' n * R)) + max C 0 *
          ((E n (ball (s n + ε n • s' n) (2 * (ε n * ε' n * R))) -
            E n (ball (s n + ε n • s' n) (ε n * ε' n * R / 4))) +
          (E n (ball (s n + ε n • w₀) (5 * (ε n * r))) -
            E n (ball (s n + ε n • w₀) (ε n * r / 2))) + (3 * (ε n * r)) ^ 2))
    (hη : 0 < η) (hηδ : 2 * η < a + δ - m) :
    m ≤ A + S₀ + (2 + 5 * max C 0) * η := by
  -- A radius `R ≥ 8`, `4 R₀` at which `F R`, `F (2 R)` and `F (R / 4)` are within `η` of `A`.
  have hd := Metric.tendsto_nhds.1 hAR η hη
  obtain ⟨R, ⟨⟨⟨hR1, hR2⟩, hR4⟩, hR8⟩, hRZ⟩ := ((((hd.and
    ((tendsto_id.const_mul_atTop two_pos).eventually hd)).and
    ((tendsto_id.atTop_div_const four_pos).eventually hd)).and
    (eventually_ge_atTop 8)).and (eventually_ge_atTop (4 * R₀))).exists
  -- A radius `r` with `7 r < ρ` at which the parent concentrates the mass at the radii
  -- `r / 2`, `r`, `5 r` and `7 r`, up to `η`, and `(3 ε₀ r)² < min δ η`.
  have hG := hm.and (hg.eventually (Metric.ball_mem_nhds 0 hη))
  have hsq : ∀ᶠ r in 𝓝[>] (0 : ℝ), (3 * (ε₀ * r)) ^ 2 < min δ η :=
    nhdsWithin_le_nhds (((by fun_prop : Continuous fun r : ℝ ↦ (3 * (ε₀ * r)) ^ 2).tendsto
      0).eventually (gt_mem_nhds (by simpa using lt_min hδ hη)))
  obtain ⟨r, ⟨⟨⟨⟨⟨hr1, hr2⟩, hr5⟩, hr7⟩, hrρ⟩, hr3⟩, hr0⟩ := ((((((hG.and
    (eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 2⁻¹) hG)).and
    (eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 5) hG)).and
    (eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 7) hG)).and
    (Ioo_mem_nhdsGT (by positivity : 0 < ρ / 7))).and hsq).and self_mem_nhdsWithin).exists
  -- Normalise the bounds `dist _ A < η` and `g _ ∈ ball 0 η` to `|_| < η`.
  simp only [id, Real.dist_eq, sub_zero] at hR1 hR2 hR4 hr1 hr2 hr5 hr7
  have hr0' : (0 : ℝ) < r := hr0
  -- The limits of the terms of the chain, with the radii in the form used there.
  have h2 : Tendsto (fun n ↦ E n (ball (s n + ε n • w₀) (ε n * r / 2))) atTop
      (𝓝 (m + g (2⁻¹ * r))) :=
    hr2.1.congr fun n ↦ by rw [show ε n * (2⁻¹ * r) = ε n * r / 2 by ring]
  have h5 : Tendsto (fun n ↦ E n (ball (s n + ε n • w₀) (5 * (ε n * r)))) atTop
      (𝓝 (m + g (5 * r))) := hr5.1.congr fun n ↦ by rw [mul_left_comm]
  have h7 : Tendsto (fun n ↦ E n (ball (s n + ε n • w₀) (7 * (ε n * r)))) atTop
      (𝓝 (m + g (7 * r))) := hr7.1.congr fun n ↦ by rw [mul_left_comm]
  have hL2 : Tendsto (fun n ↦ E n (ball (s n + ε n • s' n) (2 * (ε n * ε' n * R)))) atTop
      (𝓝 (F (2 * R) + S₀)) :=
    (hL (2 * R) (by linarith)).congr fun n ↦ by
      rw [show ε n * ε' n * (2 * R) = 2 * (ε n * ε' n * R) by ring]
  have hL4 : Tendsto (fun n ↦ E n (ball (s n + ε n • s' n) (ε n * ε' n * R / 4))) atTop
      (𝓝 (F (R / 4) + S₀)) :=
    (hL (R / 4) (by linarith)).congr fun n ↦ by
      rw [show ε n * ε' n * (R / 4) = ε n * ε' n * R / 4 by ring]
  have hb : Tendsto (fun n ↦ (3 * (ε n * r)) ^ 2) atTop (𝓝 ((3 * (ε₀ * r)) ^ 2)) :=
    ((hε₀.mul_const r).const_mul 3).pow 2
  have hrhs := (hL R (by linarith)).add ((((hL2.sub hL4).add (h5.sub h2)).add hb).const_mul
    (max C 0))
  have hmin := min_le_left δ η
  have key := le_of_tendsto_of_tendsto hr1.1 hrhs (hchain r R hr0' (by linarith [hrρ.2]) hR8
    (h7.eventually (gt_mem_nhds (show m + g (7 * r) < a + δ by linarith [abs_lt.1 hr7.2])))
    (hb.eventually (gt_mem_nhds (show (3 * (ε₀ * r)) ^ 2 < δ by linarith))))
  -- Collect the bounds of the choices of `R` and `r`.
  have hX : F (2 * R) + S₀ - (F (R / 4) + S₀) + (m + g (5 * r) - (m + g (2⁻¹ * r))) +
      (3 * (ε₀ * r)) ^ 2 ≤ 5 * η := by
    linarith [abs_lt.1 hR2, abs_lt.1 hR4, abs_lt.1 hr5.2, abs_lt.1 hr2.2, min_le_right δ η]
  have := mul_le_mul_of_nonneg_left hX (le_max_right C 0)
  linarith [abs_lt.1 hR1, abs_lt.1 hr1.2]

/-! ### The soft rescaling hypotheses

The three estimates below are the hypotheses on the neck between a level and its parent under which
a bubble is attached at its bubbling point
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`).
They are read off the level and the mass its parent concentrates. -/

section Soft

variable {V : Set (ℝ × ℝ)} {ρ : ℝ} (hω : ω.IsNondegenerate)
  (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
  (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks) (V ×ˢ (extChartAt I α).target))
  (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt) (V ×ˢ (extChartAt I α).target))
  (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
  (hε : ∀ᶠ n in atTop, 0 < ε n) (hρ : 0 < ρ)
  (hBV : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ V)
  (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
  (hfl : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
include hJt hXs hXt h hε hρ hBV hu hfl

omit [I.Boundaryless] [CompactSpace M] in
/-- **The neck between a level and its parent carries little energy.** Let `uₙ` be `C¹` solutions of
the Floer equation on the discs `B_{εₙ ρ}(sₙ + εₙ w₀)`, over which the structures are tamed by `ω`,
whose rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at `w₀`, and let a level at `w₀` have
composed centres `cₙ`, composed scales `κₙ` and normalisation `a`, with `m < a + δ`. Then for some
`r > 0` the annulus `2 κₙ ≤ |w - cₙ| ≤ 2 r εₙ` eventually lies in those discs and carries energy
less than `δ`. -/
theorem IsBubbleLevel.exists_pos_eventually_setIntegral_neck_lt {g : ℝ → ℝ} {m δ : ℝ}
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m + g r)))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) (hma : m < a + δ) :
    ∃ r > 0, ∀ᶠ n in atTop,
      (∀ w ∈ {w : ℂ | 2 * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 2 * (r * ε n)},
        equivRealProdCLM w ∈ ball (s n + ε n • w₀) (ε n * ρ)) ∧
      ∫ w in {w : ℂ | 2 * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 2 * (r * ε n)},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < δ := by
  -- A radius `r` with `7 r < ρ` at which the parent carries less than `a + δ` at the radius `7 r`.
  obtain ⟨r, ⟨⟨hr7, hgr⟩, hrρ⟩, hr⟩ := (((eventually_nhdsGT_zero_mul_left
    (by norm_num : (0 : ℝ) < 7) (hm.and (hg.eventually (gt_mem_nhds (sub_pos.2 hma))))).and
    (Ioo_mem_nhdsGT (by positivity : 0 < ρ / 7))).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  refine ⟨3 * r, by positivity, ?_⟩
  filter_upwards [h.eventually_comparison hω hJt hε hr0 (by linarith [hrρ.2]) 8 hBV hfl
      (eventually_continuousOn_floerEnergyDensity_ball hXs hXt hBV hu),
    h.eventually_setIntegral_ball_eq,
    hr7.eventually (gt_mem_nhds (show m + g (7 * r) < a + δ by linarith))]
    with n ⟨hκ, hab, hcσ, hG7, hJ', hfl', hint'⟩ ha h7
  have h₂ : 2 * (3 * r * ε n) = 2 * (3 * (ε n * r)) := by ring
  have h₁ : 2 * (ε n * ε' n) = ε n * ε' n * 8 / 4 := by ring
  rw [h₂, h₁]
  refine ⟨fun w hw ↦ hG7 (equivRealProdCLM_mem_closedBall hcσ hw.2), ?_⟩
  refine (setIntegral_annulus_le_sub_ball hω hJ' hfl' hint' hκ le_rfl hab hcσ).trans_lt ?_
  rw [mul_left_comm] at h7
  rw [ha]
  linarith

/-- **The inner collars of a level carry little energy.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_pos_eventually_setIntegral_neck_lt` on the solutions,
let the scales `εₙ` converge and `sₙ + εₙ w₀ → z₀ ∈ V`. Then for every `η > 0` and all large `R`
the inner collars `R κₙ / 2 ≤ |w - cₙ| ≤ 3 R κₙ / 2` eventually carry energy less than `η`: they
carry in the limit at most the area of the sphere of the level outside a large disc. -/
theorem IsBubbleLevel.eventually_eventually_setIntegral_inner_collar_lt (he : Continuous e)
    (he_inj : Injective e) (hV : IsOpen V) {ε₀ : ℝ} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ V)
    (hε₀ : Tendsto ε atTop (𝓝 ε₀)) (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * (ε n * ε' n) / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (R * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η := by
  -- The energies of the composed discs, for the constant family over the parameter space `Unit`.
  have hX₁ {K : ℝ × ℝ → M → ℝ} (hK : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
      (V ×ˢ (extChartAt I α).target)) (α : M) :=
    continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit) (hK α)
      (T := (univ ×ˢ V) ×ˢ (extChartAt I α).target) fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  have hL {R : ℝ} (hZR : ↑Z ⊆ ball (0 : ℝ × ℝ) R) :=
    h.tendsto_setIntegral_ball_add_sum (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p := fun _ ↦ ())
      he he_inj (isOpen_univ.prod hV) (hX₁ hXs) (hX₁ hXt) tendsto_const_nhds ⟨trivial, hz₀⟩ hε hε₀
      hsw hρ (hBV.mono fun n hn y hy ↦ ⟨trivial, hn hy⟩) hu hZR
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, (↑Z : Set (ℝ × ℝ)) ⊆ ball 0 R₀ := Z.finite_toSet.isBounded.subset_ball 0
  -- The area of the sphere over `B_{2R}(0) \ B_{R/4}(0)` tends to `0` as `R → ∞`.
  have hA := (aecover_ball (μ := volume) (x := (0 : ℝ × ℝ))
    tendsto_id).integral_tendsto_of_countably_generated h.integrable
  have hsmall := (hA.comp (tendsto_id.const_mul_atTop two_pos)).sub
    (hA.comp (tendsto_id.atTop_div_const four_pos))
  rw [sub_self] at hsmall
  filter_upwards [hsmall.eventually (gt_mem_nhds hη), eventually_ge_atTop 8,
    eventually_ge_atTop (4 * R₀)] with R hRη hR8 hRZ
  simp only [comp_apply, id_eq] at hRη
  have hlim := (hL (R := 2 * R) (hR₀.trans (ball_subset_ball (by linarith)))).sub
    (hL (R := R / 4) (hR₀.trans (ball_subset_ball (by linarith))))
  rw [add_sub_add_right_eq_sub] at hlim
  filter_upwards [h.eventually_comparison hω hJt hε (by positivity : 0 < ρ / 8) (by linarith) R hBV
      hfl (eventually_continuousOn_floerEnergyDensity_ball hXs hXt hBV hu),
    hlim.eventually (gt_mem_nhds hRη)] with n ⟨hκ, hab, hcσ, _, hJ', hfl', hint'⟩ hn
  rw [mul_left_comm _ 2, mul_div_assoc'] at hn
  rw [mul_comm R]
  exact (setIntegral_inner_collar_le_sub hω hJ' hfl' hint' hκ hR8 hab hcσ).trans_lt hn

omit [I.Boundaryless] [CompactSpace M] in
/-- **The outer collars of a level carry little energy.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_pos_eventually_setIntegral_neck_lt` on the solutions
and the mass at `w₀`, for every `η > 0` and all small `r > 0` the outer collars
`r εₙ / 2 ≤ |w - cₙ| ≤ 3 r εₙ / 2` eventually carry energy less than `η`: they lie between two discs
about `sₙ + εₙ w₀` which both carry almost the mass `m`. -/
theorem IsBubbleLevel.eventually_eventually_setIntegral_outer_collar_lt {g : ℝ → ℝ} {m : ℝ}
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m + g r)))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | r * ε n / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (r * ε n) / 2},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η := by
  have hG := hm.and (hg.eventually (Metric.ball_mem_nhds 0 (half_pos hη)))
  -- For `r = 3 t`, compare with the discs of the parent of radii `5 t` and `t / 2`.
  suffices hsuff : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | 3 * (ε n * t) / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (3 * (ε n * t)) / 2},
        ω.floerEnergyDensity Ks Kt (u n) (equivRealProdCLM w) < η by
    filter_upwards [eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 3⁻¹) hsuff]
      with r hr
    filter_upwards [hr] with n hn
    rwa [show 3 * (ε n * (3⁻¹ * r)) = r * ε n by ring] at hn
  filter_upwards [eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 2⁻¹) hG,
    eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 5) hG,
    Ioo_mem_nhdsGT (by positivity : 0 < ρ / 7)] with t ht2 ht5 htρ
  simp only [Real.dist_eq, sub_zero] at ht2 ht5
  filter_upwards [h.eventually_comparison hω hJt hε htρ.1 (by linarith [htρ.2]) 8 hBV hfl
      (eventually_continuousOn_floerEnergyDensity_ball hXs hXt hBV hu),
    (ht5.1.sub ht2.1).eventually (gt_mem_nhds
      (show m + g (5 * t) - (m + g (2⁻¹ * t)) < η by linarith [abs_lt.1 ht5.2, abs_lt.1 ht2.2]))]
    with n ⟨_, _, hcσ, _, hJ', hfl', hint'⟩ hn
  rw [mul_left_comm _ 5, show ε n * (2⁻¹ * t) = ε n * t / 2 by ring] at hn
  exact (setIntegral_outer_collar_le_sub hω hJ' hfl' hint' hcσ).trans_lt hn

end Soft

variable [FiniteDimensional ℝ E] [NormedSpace ℝ F]

/-- **The energy identity of a level of a bubble tree.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`, in the namespace
`TauCeti.SmoothTwoForm`, there is `δ > 0` with the following property. Let `uₙ` be eventually `C³`
solutions of the Floer equation on the discs `B_{εₙ ρ}(sₙ + εₙ w₀)`, which eventually lie in `D`,
for scales `εₙ > 0` converging to some `ε₀` and centres `sₙ + εₙ w₀ → z₀`. Suppose that the
rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at `w₀`: for small `r > 0` the energies of
`uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + g r`, with `g r → 0` as `r → 0⁺`.
Let a level at `w₀` of these rescalings (`TauCeti.SmoothTwoForm.IsBubbleLevel`) have sphere `v`,
bubbling points `Z` with masses `m'`, and normalisation `a`, with `m < a + δ`: the neck between the
level and its parent carries less than `δ`. Then no energy is lost: the mass `m` is the area of the
sphere `v` plus the masses of the bubbling points of the level,
`m = ∫ ω(∂ₛv, ∂ₜv) + ∑_{z ∈ Z} m' z`. -/
theorem IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {V D : Set (ℝ × ℝ)} (hV : IsOpen V) (hD : IsCompact D) (hDV : D ⊆ V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J) (V ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄
      ⦃a m ε₀ ρ : ℝ⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃g : ℝ → ℝ⦄,
      IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) → 0 < ρ →
      (∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ D) →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (ball (s n + ε n • w₀) (ε n * ρ))) →
      (∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
          (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m + g r))) →
      Tendsto g (𝓝[>] 0) (𝓝 0) → m < a + δ →
      m = (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z := by
  obtain ⟨δ, hδ, C, hC⟩ := hω.exists_pos_exists_forall_setIntegral_annulus_le_add_sq he he_inj hV
    hD hDV hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun J₀ u s ε w₀ ε' s' Z v q m' a m ε₀ ρ z₀ g h hε hε₀ hsw hρ hBD hu hfl hm hg hma ↦
    ?_⟩
  have he_cont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have hz₀ : z₀ ∈ V := hDV (hD.isClosed.mem_of_tendsto hsw
    ((hBD.and hε).mono fun n hn ↦ hn.1 (mem_ball_self (mul_pos hn.2 hρ))))
  have hBV : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ V :=
    hBD.mono fun n hn ↦ hn.trans hDV
  have hu₁ : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)) :=
    hu.mono fun n hn ↦ hn.of_le (by norm_num)
  -- The fixed data are the family over the one-point space of parameters `Unit`.
  have hX₁ {K : ℝ × ℝ → M → ℝ} (hK : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K)
      (V ×ˢ (extChartAt I α).target)) (α : M) :=
    continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit) (hK α).continuousOn
      (T := (univ ×ˢ V) ×ˢ (extChartAt I α).target) fun _ hq ↦ ⟨hq.1.2, hq.2⟩
  have hBW : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
      (((), y) : Unit × (ℝ × ℝ)) ∈ univ ×ˢ V :=
    hBV.mono fun n hn y hy ↦ ⟨trivial, hn hy⟩
  -- Lower bound: no energy is created.
  refine le_antisymm ?_ (h.integral_add_sum_le (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt)
    (p := fun _ ↦ ()) (J := fun _ ↦ J) hω he_cont he_inj (isOpen_univ.prod hV) (hX₁ hXs)
    (hX₁ hXt) tendsto_const_nhds ⟨trivial, hz₀⟩ hε hε₀ hsw hρ hBW hu₁
    (hBV.mono fun n hn y hy x ↦ hJt y (hn hy) x) hfl hm hg)
  -- Upper bound: no energy is lost in the neck to the parent, up to any `η > 0`.
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, (↑Z : Set (ℝ × ℝ)) ⊆ ball 0 R₀ := Z.finite_toSet.isBounded.subset_ball 0
  have hcont := eventually_continuousOn_floerEnergyDensity_ball
    (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hBV hu₁
  have hup (η : ℝ) (hη : 0 < η) (hηδ : 2 * η < a + δ - m) :=
    le_add_add_mul_of_forall_eventually_le
      (E := fun n S ↦ ∫ y in S, ω.floerEnergyDensity Ks Kt (u n) y)
      (fun R hR ↦ h.tendsto_setIntegral_ball_add_sum (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt)
        (p := fun _ ↦ ()) he_cont he_inj (isOpen_univ.prod hV) (hX₁ hXs) (hX₁ hXt)
        tendsto_const_nhds ⟨trivial, hz₀⟩ hε hε₀ hsw hρ hBW hu₁ (hR₀.trans (ball_subset_ball hR)))
      ((aecover_ball (x := 0) tendsto_id).integral_tendsto_of_countably_generated h.integrable)
      hm hg hε₀ hρ hδ
      (fun r R hr hrρ hR h7 hb ↦ h.eventually_setIntegral_ball_le_add_mul hω hDV hJt hC hε hr
        hrρ hR hBD hu hfl hcont h7 hb) hη hηδ
  have hlim : Tendsto (fun η ↦ (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
      ∑ z ∈ Z, m' z + (2 + 5 * max C 0) * η) (𝓝[>] 0)
      (𝓝 ((∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using ((continuous_const_mul (2 + 5 * max C 0)).tendsto 0).const_add _)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (a + δ - m) / 2)] with η hη
  exact hup η hη.1 (by linarith [hη.2])

end Identity

end TauCeti.SmoothTwoForm

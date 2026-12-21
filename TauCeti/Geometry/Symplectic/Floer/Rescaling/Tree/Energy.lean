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
could stay in the necks between the level and its parent, or in the necks inside the level between
the sphere and its bubbles. This file proves that it does not, when the necks between the level and
its parent carry little energy: the mass is the area of the sphere plus the masses of the bubbling
points,

`m = ∫ ω(∂ₛv, ∂ₜv) + ∑_{z ∈ Z} m' z`

(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`).
The bubbling points of the level carry their masses in the form the theorem asks of a parent
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball` and
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball_nhdsGT_zero`), so the identity
applies again to a level at one of those points, when the neck between the two levels carries
little energy.

* **Convergence off the bubbling points** (in the namespace `TauCeti.SmoothTwoForm`,
  `IsBubbleLevel.tendstoUniformlyOn_sq_mul_floerEnergyDensity`). On compact sets off `Z`, the energy
  densities `κₙ² ρₙ(cₙ + κₙ w)` of the composed rescalings converge uniformly to the area density of
  `v`. The composed rescalings are Floer solutions for the rescaled data `κₙ K(cₙ + κₙ w)`, a
  family over the parameters `(cₙ, κₙ) → (z₀, 0)`, so this is the convergence of energy densities
  on varying domains, `tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`
  in the namespace `TauCeti.SmoothTwoForm`.
* **The energy of the composed discs** (`IsBubbleLevel.tendsto_setIntegral_ball_add_sum`). For
  `Z ⊆ B_R(0)`, the energies of `uₙ` over the composed discs `B_{κₙ R}(cₙ)` converge to the area of
  `v` over `B_R(0)` plus the masses of the bubbling points: no energy is lost inside the level.
* **No energy is created** (`IsBubbleLevel.integral_add_sum_le`). The composed discs eventually lie
  in the discs of radius `εₙ r` about `sₙ + εₙ w₀` which carry the mass `m`, so the area of `v` plus
  the masses is at most `m`. This needs no hypothesis on the necks.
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
* `IsBubbleLevel.tendsto_setIntegral_ball_nhdsGT_zero`: the area of the sphere over small discs is
  small, so the bubbling points of a level carry their masses in the form of a parent.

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
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

omit [I.Boundaryless] [CompactSpace M] in
/-- Eventually, the closed square of radius `κₙ T` about the composed centre `cₙ = sₙ + εₙ s'ₙ` of a
level at `w₀` lies in the square of radius `εₙ r` about `sₙ + εₙ w₀`, for `r > 0`. -/
private theorem IsBubbleLevel.eventually_closedBall_subset_ball
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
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
private theorem IsBubbleLevel.eventually_forall_add_smul_mem_ball
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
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
/-- The rescaled Hamiltonians `κ K(c + κ w)`, as one family over the parameters `(((), c), κ)` and
the points `w`, have Hamiltonian vector fields read in the charts continuous wherever `c + κ w`
lies in a set `V` on which those of `K` are. -/
private theorem continuousOn_rescale {V : Set (ℝ × ℝ)} {K : ℝ × ℝ → M → ℝ}
    (hK : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
      (V ×ˢ (extChartAt I α).target)) (α : M) :
    ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry fun (p : (Unit × (ℝ × ℝ)) × ℝ)
      (w : ℝ × ℝ) (x : M) ↦ p.2 * K (p.1.2 + p.2 • w) x))
      (((fun p ↦ p.1.1.2 + p.1.2 • p.2) ⁻¹' V) ×ˢ (extChartAt I α).target) :=
  (ω.contDiffOn_hamiltonianVectorFieldInChartAt_rescale (n := 0) (K := fun _ : Unit ↦ K)
    (S := ((fun p ↦ p.1.1.2 + p.1.2 • p.2) ⁻¹' V) ×ˢ (extChartAt I α).target)
    (T := ((univ : Set Unit) ×ˢ V) ×ˢ (extChartAt I α).target)
    (contDiffOn_zero.2 (((hK α).comp (by fun_prop : Continuous fun q : (Unit × (ℝ × ℝ)) × E ↦
      (q.1.2, q.2)).continuousOn fun q
        (hq : q ∈ ((univ : Set Unit) ×ˢ V) ×ˢ (extChartAt I α).target) ↦ ⟨hq.1.2, hq.2⟩).congr
        fun q _ ↦ hamiltonianVectorFieldInChartAt_uncurry ω α _ _ _ _))
    fun q hq ↦ ⟨⟨trivial, hq.1⟩, hq.2⟩).continuousOn

/-- **The energy densities of a level converge off its bubbling points.** Let a level at `w₀` of the
rescalings `w ↦ uₙ(sₙ + εₙ w)` (`TauCeti.SmoothTwoForm.IsBubbleLevel`), for fixed data `K_s`,
`K_t` whose Hamiltonian vector fields read in the charts are continuous on `V × M`, have composed
centres `cₙ = sₙ + εₙ s'ₙ`, composed scales `κₙ = εₙ ε'ₙ`, bubbling points `Z` and sphere `v`.
Suppose that the scales `εₙ > 0` converge, that `sₙ + εₙ w₀ → z₀ ∈ V`, and that the maps `uₙ` are
eventually `C¹` on the discs `B_{εₙ ρ}(sₙ + εₙ w₀)`. Then on every
compact set `K` off `Z` the energy densities `κₙ² ρₙ(cₙ + κₙ w)` of the composed rescalings
converge uniformly to the area density `ω(∂ₛv, ∂ₜv)` of `v`: the rescaled perturbation
disappears in the limit. -/
theorem IsBubbleLevel.tendstoUniformlyOn_sq_mul_floerEnergyDensity
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (he : Continuous e) (he_inj : Injective e) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    {ε₀ ρ : ℝ} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ V) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 ε₀)) (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀))
    (hρ : 0 < ρ)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKZ : K ⊆ (↑Z : Set (ℝ × ℝ))ᶜ) :
    TendstoUniformlyOn (fun n w ↦ (ε n * ε' n) ^ 2 *
      ω.floerEnergyDensity Ks Kt (u n) (s n + ε n • s' n + (ε n * ε' n) • w))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop K := by
  classical
  set c : ℕ → ℝ × ℝ := fun n ↦ s n + ε n • s' n
  set κ : ℕ → ℝ := fun n ↦ ε n * ε' n
  set B : ℕ → Set (ℝ × ℝ) := fun n ↦ ball (s n + ε n • w₀) (ε n * ρ)
  replace hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (B n) := hu
  have hκt : Tendsto κ atTop (𝓝 0) := by
    simpa using hε₀.mul (tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale)
  have hct : Tendsto c atTop (𝓝 z₀) := by
    simpa using h.tendsto_add_smul hε₀ hsw 0
  -- The rescaled maps `u'ₙ(w) = uₙ(cₙ + κₙ w)` on the domains `Ω' n`, the preimages of `B n` once
  -- `uₙ` is `C¹` there, solve the equation of the rescaled data, a family over `(cₙ, κₙ)`.
  set Ω' : ℕ → Set (ℝ × ℝ) := fun n ↦
    if ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (B n) then (fun w ↦ c n + κ n • w) ⁻¹' B n else ∅
  set W : Set (((Unit × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) := (fun p ↦ p.1.1.2 + p.1.2 • p.2) ⁻¹' V
  have hdom : ∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ, ∃ N ∈ 𝓝 y, ∀ᶠ n in atTop, N ⊆ Ω' n := by
    intro y _
    refine ⟨ball y 1, ball_mem_nhds y one_pos, ?_⟩
    filter_upwards [hu, h.eventually_forall_add_smul_mem_ball hε (‖y‖ + 1) hρ] with n hun hn w hw
    simp only [Ω', hun, ↓reduceIte, mem_preimage]
    refine hn w (mem_closedBall_zero_iff.2 ?_)
    have := norm_sub_norm_le w y
    linarith [mem_ball_iff_norm.1 hw]
  have hloc := tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset
    (ω := ω) (K := univ) (W := W) isCompact_univ (fun α _ ↦ continuousOn_rescale hXs α)
    (fun α _ ↦ continuousOn_rescale hXt α)
    he.continuousOn he_inj.injOn Z.finite_toSet.isClosed.isOpen_compl
    (p := fun n ↦ (((), c n), κ n)) (p₀ := (((), z₀), 0))
    ((tendsto_const_nhds.prodMk_nhds hct).prodMk_nhds hκt)
    (fun w _ ↦ (hV.preimage (by fun_prop)).mem_nhds (by simpa [W] using hz₀)) hdom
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
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a) {R : ℝ}
    (hZR : ↑Z ⊆ ball (0 : ℝ × ℝ) R) :
    ∃ r > 0, (∀ z ∈ Z, Tendsto
      (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity Ks Kt (u n) y) atTop
      (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
      (∀ z ∈ Z, ball z r ⊆ ball 0 R) ∧
      Set.Pairwise (Z : Set (ℝ × ℝ)) (Disjoint on fun z ↦ ball z r) := by
  have hev : ∀ᶠ r in 𝓝[>] 0, (∀ z ∈ Z, Tendsto
      (fun n ↦ ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity Ks Kt (u n) y) atTop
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
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendstoUniformlyOn_sq_mul_floerEnergyDensity`, for every `R`
with `Z ⊆ B_R(0)` the energies of `uₙ` over the composed discs `B_{κₙ R}(cₙ)` converge to the area
of `v` over `B_R(0)` plus the masses `m'` of the bubbling points: off the bubbling points the
energy densities converge uniformly, and each bubbling point carries its mass. -/
theorem IsBubbleLevel.tendsto_setIntegral_ball_add_sum
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (he : Continuous e) (he_inj : Injective e) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    {ε₀ ρ R : ℝ} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ V) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 ε₀)) (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀))
    (hρ : 0 < ρ) (hBV : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ V)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
    (hZR : ↑Z ⊆ ball (0 : ℝ × ℝ) R) :
    Tendsto (fun n ↦ ∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R),
        ω.floerEnergyDensity Ks Kt (u n) y) atTop
      (𝓝 ((∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
        ∑ z ∈ Z, m' z)) := by
  classical
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  set f : ℝ × ℝ → ℝ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v
  set F : ℕ → ℝ × ℝ → ℝ := fun n w ↦ (ε n * ε' n) ^ 2 *
    ω.floerEnergyDensity Ks Kt (u n) (s n + ε n • s' n + (ε n * ε' n) • w)
  -- The energy of `uₙ` over a disc `B_{κₙ r}(cₙ + κₙ z)` is the integral of `Fₙ` over `B_r(z)`.
  have hresc : ∀ᶠ n in atTop, ∀ z r, ∫ w in ball z r, F n w =
      ∫ y in ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r),
        ω.floerEnergyDensity Ks Kt (u n) y := by
    filter_upwards [hε, h.tendsto_scale self_mem_nhdsWithin] with n hεn hε'n z r
    rw [← ω.setIntegral_floerEnergyDensity_rescale_ball (mul_pos hεn hε'n) z r]
    exact setIntegral_congr_fun measurableSet_ball fun w _ ↦ ω.floerEnergyDensity_rescale.symm
  -- The densities `Fₙ` are eventually continuous on `closedBall 0 R`.
  have hFc : ∀ᶠ n in atTop, ContinuousOn (F n) (closedBall 0 R) := by
    filter_upwards [hBV, hu, h.eventually_forall_add_smul_mem_ball hε R hρ] with n hBVn hun hsub
    have hρc := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball hun
      (fun α ↦ (hXs α).mono (prod_mono hBVn subset_rfl))
      (fun α ↦ (hXt α).mono (prod_mono hBVn subset_rfl))
    exact continuousOn_const.mul (hρc.comp (by fun_prop) hsub)
  -- A radius `r` at which every bubbling point carries its mass, with disjoint discs in `B_R(0)`.
  obtain ⟨r, hr0, hrlim, hrR, hrdisj⟩ := h.exists_pos_forall_tendsto_setIntegral_ball hZR
  -- Split `closedBall 0 R` into the discs `B_r(z)`, `z ∈ Z`, and the rest `K`, compact off `Z`.
  set U : Set (ℝ × ℝ) := ⋃ z ∈ Z, ball z r with hU
  set K : Set (ℝ × ℝ) := closedBall 0 R \ U with hK
  have hUR : U ⊆ closedBall 0 R := iUnion₂_subset fun z hz ↦ (hrR z hz).trans ball_subset_closedBall
  have hUm : MeasurableSet U := Z.measurableSet_biUnion fun z _ ↦ measurableSet_ball
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_biUnion fun z _ ↦ isOpen_ball)
  have hKZ : K ⊆ (↑Z : Set (ℝ × ℝ))ᶜ := fun w hw hwZ ↦ hw.2 (mem_biUnion hwZ (mem_ball_self hr0))
  have hsplit {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (closedBall 0 R)) :
      ∫ y in ball 0 R, g y = (∫ y in K, g y) + ∑ z ∈ Z, ∫ y in ball z r, g y := by
    calc ∫ y in ball 0 R, g y = ∫ y in K ∪ U, g y := by
          rw [hK, sdiff_union_of_subset hUR]
          exact setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 R).symm
      _ = (∫ y in K, g y) + ∫ y in U, g y :=
        setIntegral_union disjoint_sdiff_left hUm (hg.mono_set sdiff_subset) (hg.mono_set hUR)
      _ = (∫ y in K, g y) + ∑ z ∈ Z, ∫ y in ball z r, g y := by
        rw [hU, integral_biUnion_finset Z (fun z _ ↦ measurableSet_ball) hrdisj
          fun z hz ↦ hg.mono_set ((hrR z hz).trans ball_subset_closedBall)]
  -- Off the discs the densities converge uniformly; each disc carries its mass.
  have hKlim := (h.tendstoUniformlyOn_sq_mul_floerEnergyDensity he he_inj hV hXs hXt hz₀ hε hε₀
    hsw hρ hu hKc hKZ).tendsto_setIntegral_of_continuousOn (μ := volume) hKc
      (isClosed_closedBall.sdiff (isOpen_biUnion fun z _ ↦ isOpen_ball)).measurableSet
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

variable {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [I.Boundaryless] [CompactSpace M] in
/-- For a Floer solution with tamed structures, a set `S ⊆ T \ U`, with `U ⊆ T`, carries at most
the energy of `T` minus that of `U`, when the density is integrable on `T`. -/
private theorem IsNondegenerate.setIntegral_floerEnergyDensity_le_sub (hω : ω.IsNondegenerate)
    {u : ℝ × ℝ → M} {S T U : Set (ℝ × ℝ)}
    (hJ : ∀ z ∈ T, (hω.symplecticFormAt (u z)).Tames (J z (u z)))
    (hfl : ∀ z ∈ T, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) T) (hUT : U ⊆ T) (hU : MeasurableSet U)
    (hS : S ⊆ T \ U) :
    ∫ z in S, ω.floerEnergyDensity Ks Kt u z ≤
      (∫ z in T, ω.floerEnergyDensity Ks Kt u z) - ∫ z in U, ω.floerEnergyDensity Ks Kt u z := by
  rw [← setIntegral_sdiff hU hint hUT]
  exact hω.setIntegral_floerEnergyDensity_mono_set hS (hint.mono_set sdiff_subset)
    (J := fun z ↦ J z (u z)) (fun z hz ↦ hJ z hz.1) (fun z hz ↦ hfl z hz.1)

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
    calc ‖y - σ‖ ≤ ‖y - c‖ + ‖c - σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 7 * (ε * r) := by linarith
  · obtain ⟨-, h₂⟩ := hy
    have := (map_sub equivRealProdCLM.symm y c ▸ norm_le_norm_equivRealProdCLM_symm (y - c))
    rw [mem_ball_iff_norm]
    calc ‖y - σ‖ ≤ ‖y - c‖ + ‖c - σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 7 * (ε * r) := by linarith
  · obtain ⟨h₁, -⟩ := hy
    have := (map_sub equivRealProdCLM.symm y c ▸ norm_equivRealProdCLM_symm_le_two_mul (y - c))
    rw [mem_ball_iff_norm, not_lt]
    linarith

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
    have := (map_sub equivRealProdCLM.symm y c ▸ norm_le_norm_equivRealProdCLM_symm (y - c))
    rw [mem_closedBall_iff_norm]
    calc ‖y - σ‖ ≤ ‖y - c‖ + ‖c - σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 7 * (ε * r) := by linarith
  have hD₂ : MeasurableSet D₂ :=
    ((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)).measurableSet
  have hdisj : Disjoint D₁ D₂ := disjoint_left.2 fun y h₁ h₂ ↦ (h₁.trans_le h₂.1).false
  have hint' := hint.mono_set hDG
  have hBG : ball c (κ * R) ⊆ closedBall σ (7 * (ε * r)) := fun y hy ↦ by
    rw [mem_closedBall_iff_norm]
    calc ‖y - σ‖ ≤ ‖y - c‖ + ‖c - σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 7 * (ε * r) := by linarith [mem_ball_iff_norm.1 hy]
  have hmono {S T : Set (ℝ × ℝ)} (hST : S ⊆ T) (hT : T ⊆ closedBall σ (7 * (ε * r))) :
      ∫ y in S, ω.floerEnergyDensity Ks Kt u y ≤ ∫ y in T, ω.floerEnergyDensity Ks Kt u y :=
    hω.setIntegral_floerEnergyDensity_mono_set hST (hint.mono_set hT) (J := fun z ↦ J z (u z))
      (fun z hz ↦ hJ z (hT hz)) (fun z hz ↦ hfl z (hT hz))
  calc ∫ y in ball σ (ε * r), ω.floerEnergyDensity Ks Kt u y
      ≤ ∫ y in D₁ ∪ D₂, ω.floerEnergyDensity Ks Kt u y := by
        refine hmono (fun y hy ↦ ?_) hDG
        have := (map_sub equivRealProdCLM.symm y c ▸ norm_equivRealProdCLM_symm_le_two_mul (y - c))
        have h₁ : ‖y - c‖ < ε * r + ε * r / 8 := by
          calc ‖y - c‖ ≤ ‖y - σ‖ + ‖σ - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ε * r + ε * r / 8 := by
              rw [norm_sub_rev σ c]; linarith [mem_ball_iff_norm.1 hy]
        by_cases hy₁ : d y < κ * R
        · exact Or.inl hy₁
        · exact Or.inr ⟨not_lt.1 hy₁, by linarith⟩
    _ = (∫ y in D₁, ω.floerEnergyDensity Ks Kt u y) + ∫ y in D₂, ω.floerEnergyDensity Ks Kt u y :=
        setIntegral_union hdisj hD₂ (hint'.mono_set subset_union_left)
          (hint'.mono_set subset_union_right)
    _ ≤ (∫ y in ball c (κ * R), ω.floerEnergyDensity Ks Kt u y) +
          ∫ y in D₂, ω.floerEnergyDensity Ks Kt u y := by
        refine add_le_add_left (hmono (fun y hy ↦ ?_) hBG) _
        rw [mem_ball_iff_norm]
        exact (map_sub equivRealProdCLM.symm y c ▸
          norm_le_norm_equivRealProdCLM_symm (y - c)).trans_lt (show d y < κ * R from hy)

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
    calc ‖y - σ‖ ≤ ‖y - c‖ + ‖c - σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 7 * (ε * r) := by linarith [mem_ball_iff_norm.1 hy]
  refine hω.setIntegral_floerEnergyDensity_le_sub (fun z hz ↦ hJ z (hT hz))
    (fun z hz ↦ hfl z (hT hz)) (hint.mono_set hT) (ball_subset_ball (by linarith))
    measurableSet_ball fun y hy ↦ ⟨?_, ?_⟩
  · have := (map_sub equivRealProdCLM.symm y c ▸ norm_le_norm_equivRealProdCLM_symm (y - c))
    rw [mem_ball_iff_norm]
    linarith [hy.2]
  · have := (map_sub equivRealProdCLM.symm y c ▸ norm_equivRealProdCLM_symm_le_two_mul (y - c))
    rw [mem_ball_iff_norm, not_lt]
    linarith [hy.1]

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
  · have := (map_sub equivRealProdCLM.symm y c ▸ norm_le_norm_equivRealProdCLM_symm (y - c))
    rw [mem_ball_iff_norm]
    calc ‖y - σ‖ ≤ ‖y - c‖ + ‖c - σ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 5 * (ε * r) := by linarith [hy.2]
  · have := (map_sub equivRealProdCLM.symm y c ▸ norm_equivRealProdCLM_symm_le_two_mul (y - c))
    have h₁ : ‖y - c‖ ≤ ‖y - σ‖ + ‖σ - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev σ c] at h₁
    rw [mem_ball_iff_norm, not_lt]
    linarith [hy.1]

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

variable {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [I.Boundaryless] [CompactSpace M] in
/-- The area of the sphere of a level over the square `B_R(0)` tends to its area as `R → ∞`. -/
private theorem IsBubbleLevel.tendsto_setIntegral_ball_atTop
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a) :
    Tendsto (fun R ↦ ∫ y in ball (0 : ℝ × ℝ) R,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) atTop
      (𝓝 (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)) := by
  have hU : ⋃ R : ℝ, ball (0 : ℝ × ℝ) R = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨‖y‖ + 1, mem_ball_zero_iff.2 (by linarith)⟩
  have := tendsto_setIntegral_of_monotone (μ := volume)
    (fun R : ℝ ↦ measurableSet_ball (x := (0 : ℝ × ℝ)) (ε := R))
    (fun R R' hRR' ↦ ball_subset_ball hRR') h.integrable.integrableOn
  rwa [hU, setIntegral_univ] at this

omit [I.Boundaryless] [CompactSpace M] in
/-- **The masses of a level, in the form of a concentration.** The area of the sphere of a level
over the discs `B_r(z)` tends to `0` as `r → 0⁺`. With the field
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball` this says that the rescalings at the
composed centres and scales of a level concentrate the mass `m' z` at each of its bubbling points
`z`, in the form in which
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_eq_integral_add_sum_of_isBubbleLevel`
takes the mass of the parent of a level, with `g r = ∫_{B_r(z)} ω(∂ₛv, ∂ₜv)`. -/
theorem IsBubbleLevel.tendsto_setIntegral_ball_nhdsGT_zero
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (z : ℝ × ℝ) :
    Tendsto (fun r ↦ ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)
      (𝓝[>] 0) (𝓝 0) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine h.integrable.tendsto_setIntegral_nhds_zero ?_
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) * volume (ball (0 : ℝ × ℝ) 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal ((continuous_pow 2).tendsto (0 : ℝ))).mono_left
        nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h₀ (Or.inr measure_ball_lt_top.ne)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
  simp [Measure.addHaar_ball_of_pos volume z hr]


/-- **No energy is created in a level of a bubble tree.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball_add_sum`, let the maps `uₙ` solve the
Floer equation on the discs `B_{εₙ ρ}(sₙ + εₙ w₀)` for structures `J(z, x)` tamed by `ω` on `V`,
and let the rescalings `w ↦ uₙ(sₙ + εₙ w)` concentrate a mass `m` at `w₀`: for small `r > 0` the
energies of `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + g r`, with `g r → 0` as
`r → 0⁺`. Then the area of the sphere `v` of the level plus the masses of its bubbling points is at
most `m`. -/
theorem IsBubbleLevel.integral_add_sum_le (hω : ω.IsNondegenerate)
    (h : IsBubbleLevel ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (he : Continuous e) (he_inj : Injective e) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (V ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (V ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ V, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {m ε₀ ρ : ℝ} {z₀ : ℝ × ℝ} {g : ℝ → ℝ} (hz₀ : z₀ ∈ V) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 ε₀)) (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀))
    (hρ : 0 < ρ) (hBV : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ V)
    (hu : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)))
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ ball (s n + ε n • w₀) (ε n * ρ),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity Ks Kt (u n) y) atTop (𝓝 (m + g r)))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    (∫ y, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) + ∑ z ∈ Z, m' z ≤ m := by
  obtain ⟨R₀, hR₀⟩ := Z.finite_toSet.isBounded.subset_ball 0
  refine le_of_tendsto (h.tendsto_setIntegral_ball_atTop.add_const _)
    ((eventually_ge_atTop R₀).mono fun R hR ↦ ge_of_tendsto (by simpa using hg.const_add m) ?_)
  -- For small `r`, the composed discs `B_{κₙ R}(cₙ)` eventually lie in the discs of the parent.
  filter_upwards [hm, Ioo_mem_nhdsGT hρ] with r hr hr'
  refine le_of_tendsto_of_tendsto (h.tendsto_setIntegral_ball_add_sum he he_inj hV hXs hXt hz₀ hε
    hε₀ hsw hρ hBV hu (hR₀.trans (ball_subset_ball hR))) hr ?_
  filter_upwards [h.eventually_closedBall_subset_ball hε R hr'.1, hε, hBV, hu, hfl]
    with n hsubn hεn hBVn hun hfln
  have hcb : closedBall (s n + ε n • w₀) (ε n * r) ⊆ ball (s n + ε n • w₀) (ε n * ρ) :=
    closedBall_subset_ball (mul_lt_mul_of_pos_left hr'.2 hεn)
  have hcn := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball hun
    (fun α ↦ (hXs α).mono (prod_mono hBVn subset_rfl))
    (fun α ↦ (hXt α).mono (prod_mono hBVn subset_rfl))
  exact hω.setIntegral_floerEnergyDensity_mono_set (ball_subset_closedBall.trans hsubn)
    (((hcn.mono hcb).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) (J := fun z ↦ J z (u n z))
    (fun z hz ↦ hJt _ (hBVn (hcb (ball_subset_closedBall hz))) _)
    (fun z hz ↦ hfln z (hcb (ball_subset_closedBall hz)))

omit [I.Boundaryless] [CompactSpace M] in
/-- **The discs of the parent through the neck.** Let `C` and `δ` be the constants of the neck
estimate `IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq`, in the
namespace `TauCeti.SmoothTwoForm`, for solutions on open subsets of `D`. Let a level at `w₀` of
the rescalings `w ↦ uₙ(sₙ + εₙ w)` have composed centres `cₙ` and composed scales `κₙ`, let the
`uₙ` be eventually `C³` solutions of the Floer equation on the discs `B_{εₙ ρ}(sₙ + εₙ w₀) ⊆ D`, and
let `r > 0` with `7 r < ρ` and `R ≥ 8` be such that eventually `ε'ₙ R < 3 r`, the disc of radius
`7 εₙ r` about `sₙ + εₙ w₀` carries less than `a + δ`, and `(3 εₙ r)² < δ`. Then eventually the
disc of radius `εₙ r` about `sₙ + εₙ w₀` carries at most the energy of the composed disc
`B_{κₙ R}(cₙ)` plus `max C 0` times the energies of the shells `B_{2 κₙ R}(cₙ) \ B_{κₙ R / 4}(cₙ)`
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
    (hb : ∀ᶠ n in atTop, (3 * (ε n * r)) ^ 2 < δ) (habR : ∀ᶠ n in atTop, ε' n * R < 3 * r) :
    ∀ᶠ n in atTop, ∫ y in ball (s n + ε n • w₀) (ε n * r), ω.floerEnergyDensity Ks Kt (u n) y ≤
      (∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R), ω.floerEnergyDensity Ks Kt (u n) y) +
        max C 0 * (((∫ y in ball (s n + ε n • s' n) (2 * (ε n * ε' n * R)),
            ω.floerEnergyDensity Ks Kt (u n) y) -
          ∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R / 4),
            ω.floerEnergyDensity Ks Kt (u n) y) +
        ((∫ y in ball (s n + ε n • w₀) (5 * (ε n * r)), ω.floerEnergyDensity Ks Kt (u n) y) -
          ∫ y in ball (s n + ε n • w₀) (ε n * r / 2), ω.floerEnergyDensity Ks Kt (u n) y) +
        (3 * (ε n * r)) ^ 2) := by
  filter_upwards [hε, h.tendsto_scale self_mem_nhdsWithin, hBD, hu, hfl, hcont,
    h.eventually_setIntegral_ball_eq, h7, hb, habR,
    h.eventually_closedBall_subset_ball hε 0 (by positivity : (0 : ℝ) < r / 8)]
    with n hεn hε'n hBDn hun hfln hcn haeq h7n hbn habn hcl
  have hκn : 0 < ε n * ε' n := mul_pos hεn hε'n
  -- The composed centre is within `εₙ r / 8` of the centre of the parent's disc.
  have hcσ : ‖s n + ε n • s' n - (s n + ε n • w₀)‖ < ε n * r / 8 := by
    have := hcl (mem_closedBall_self (by simp))
    rwa [mem_ball_iff_norm, ← mul_div_assoc] at this
  have hab' : ε n * ε' n * R ≤ 3 * (ε n * r) := by nlinarith
  -- Everything happens in the square of radius `7 εₙ r`, inside the domain of `uₙ`.
  have hG7 : closedBall (s n + ε n • w₀) (7 * (ε n * r)) ⊆ ball (s n + ε n • w₀) (ε n * ρ) :=
    closedBall_subset_ball (by nlinarith)
  have hJ' : ∀ z ∈ closedBall (s n + ε n • w₀) (7 * (ε n * r)),
      (hω.symplecticFormAt (u n z)).Tames (J z (u n z)) :=
    fun z hz ↦ hJt _ (hDV (hBDn (hG7 hz))) _
  have hfl' := fun z hz ↦ hfln z (hG7 hz)
  have hint' := (hcn.mono hG7).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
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
    (hε' : Tendsto ε' atTop (𝓝 0)) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hchain : ∀ r R, 0 < r → 7 * r < ρ → 8 ≤ R →
      (∀ᶠ n in atTop, E n (ball (s n + ε n • w₀) (7 * (ε n * r))) < a + δ) →
      (∀ᶠ n in atTop, (3 * (ε n * r)) ^ 2 < δ) → (∀ᶠ n in atTop, ε' n * R < 3 * r) →
      ∀ᶠ n in atTop, E n (ball (s n + ε n • w₀) (ε n * r)) ≤
        E n (ball (s n + ε n • s' n) (ε n * ε' n * R)) + max C 0 *
          ((E n (ball (s n + ε n • s' n) (2 * (ε n * ε' n * R))) -
            E n (ball (s n + ε n • s' n) (ε n * ε' n * R / 4))) +
          (E n (ball (s n + ε n • w₀) (5 * (ε n * r))) -
            E n (ball (s n + ε n • w₀) (ε n * r / 2))) + (3 * (ε n * r)) ^ 2))
    (hη : 0 < η) (hηδ : 2 * η < a + δ - m) :
    m ≤ A + S₀ + (2 + 5 * max C 0) * η := by
  have hscale (k : ℝ) (hk : 0 < k) : Tendsto (fun r : ℝ ↦ k * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_mul k).tendsto 0),
      eventually_nhdsWithin_of_forall fun r hr ↦ mul_pos hk hr⟩
  -- A radius `R ≥ 8` with `R / 4 ≥ R₀` at which `F R`, `F (2 R)` and `F (R / 4)` are within `η` of
  -- `A`.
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
    ((hscale 2⁻¹ (by norm_num)).eventually hG)).and ((hscale 5 (by norm_num)).eventually hG)).and
    ((hscale 7 (by norm_num)).eventually hG)).and
    (Ioo_mem_nhdsGT (by positivity : 0 < ρ / 7))).and hsq).and self_mem_nhdsWithin).exists
  simp only [id, dist_zero_right, Real.norm_eq_abs] at hR1 hR2 hR4 hr1 hr2 hr5 hr7
  have hr0' : (0 : ℝ) < r := hr0
  -- The limits of the terms of the chain, with the radii in the form used there.
  have h2 : Tendsto (fun n ↦ E n (ball (s n + ε n • w₀) (ε n * r / 2))) atTop
      (𝓝 (m + g (2⁻¹ * r))) :=
    hr2.1.congr fun n ↦ by rw [show ε n * (2⁻¹ * r) = ε n * r / 2 by ring]
  have h5 : Tendsto (fun n ↦ E n (ball (s n + ε n • w₀) (5 * (ε n * r)))) atTop
      (𝓝 (m + g (5 * r))) :=
    hr5.1.congr fun n ↦ by rw [mul_left_comm]
  have h7 : Tendsto (fun n ↦ E n (ball (s n + ε n • w₀) (7 * (ε n * r)))) atTop
      (𝓝 (m + g (7 * r))) :=
    hr7.1.congr fun n ↦ by rw [mul_left_comm]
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
    (hb.eventually (gt_mem_nhds (show (3 * (ε₀ * r)) ^ 2 < δ by linarith)))
    ((hε'.mul_const R).eventually (gt_mem_nhds (by simpa using hr0'))))
  -- Collect the bounds of the choices of `R` and `r`.
  have hX : F (2 * R) + S₀ - (F (R / 4) + S₀) + (m + g (5 * r) - (m + g (2⁻¹ * r))) +
      (3 * (ε₀ * r)) ^ 2 ≤ 5 * η := by
    linarith [abs_lt.1 hR2, abs_lt.1 hR4, abs_lt.1 hr5.2, abs_lt.1 hr2.2, min_le_right δ η]
  have := mul_le_mul_of_nonneg_left hX (le_max_right C 0)
  linarith [abs_lt.1 hR1, abs_lt.1 hr1.2]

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
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄
      ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄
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
  refine ⟨δ, hδ, fun u s ε w₀ ε' s' Z v q m' a m ε₀ ρ z₀ g h hε hε₀ hsw hρ hBD hu hfl hm hg hma ↦
    ?_⟩
  have he_cont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  have hz₀ : z₀ ∈ V := hDV (hD.isClosed.mem_of_tendsto hsw
    ((hBD.and hε).mono fun n hn ↦ hn.1 (mem_ball_self (mul_pos hn.2 hρ))))
  have hBV : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * ρ) ⊆ V :=
    hBD.mono fun n hn ↦ hn.trans hDV
  have hu₁ : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u n) (ball (s n + ε n • w₀) (ε n * ρ)) :=
    hu.mono fun n hn ↦ hn.of_le (by norm_num)
  -- Lower bound: no energy is created.
  refine le_antisymm ?_ (h.integral_add_sum_le hω he_cont he_inj hV
    (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hJt hz₀ hε hε₀ hsw hρ hBV hu₁
    hfl hm hg)
  -- Upper bound: no energy is lost in the neck to the parent, up to any `η > 0`.
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, (↑Z : Set (ℝ × ℝ)) ⊆ ball 0 R₀ := Z.finite_toSet.isBounded.subset_ball 0
  have hcont : ∀ᶠ n in atTop, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n))
      (ball (s n + ε n • w₀) (ε n * ρ)) := by
    filter_upwards [hBV, hu₁] with n hBVn hun
    exact ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball hun
      (fun α ↦ (hXs α).continuousOn.mono (prod_mono hBVn subset_rfl))
      (fun α ↦ (hXt α).continuousOn.mono (prod_mono hBVn subset_rfl))
  have hup (η : ℝ) (hη : 0 < η) (hηδ : 2 * η < a + δ - m) :=
    le_add_add_mul_of_forall_eventually_le
      (E := fun n S ↦ ∫ y in S, ω.floerEnergyDensity Ks Kt (u n) y)
      (fun R hR ↦ h.tendsto_setIntegral_ball_add_sum he_cont he_inj hV
        (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hz₀ hε hε₀ hsw hρ hBV hu₁
        (hR₀.trans (ball_subset_ball hR)))
      h.tendsto_setIntegral_ball_atTop hm hg hε₀
      (tendsto_nhds_of_tendsto_nhdsWithin h.tendsto_scale) hρ hδ
      (fun r R hr hrρ hR h7 hb habR ↦ h.eventually_setIntegral_ball_le_add_mul hω hDV hJt hC hε hr
        hrρ hR hBD hu hfl hcont h7 hb habR) hη hηδ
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

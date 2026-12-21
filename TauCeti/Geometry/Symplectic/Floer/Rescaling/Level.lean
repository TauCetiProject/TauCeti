/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Soft
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.WholePlane
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Integral.SoftRescaling
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Algebra.Order.Field

/-!
# The levels of the bubble tree at a bubbling point

Let `uₙ` be Floer solutions on a disc `B_ρ(z₀)` in a closed manifold `M` whose energy
concentrates a mass `m` at `z₀`: for small `r > 0` the energies of `uₙ` over `B_r(z₀)` converge to
`m` plus the energy of a limit `f` over the punctured disc `B_r(z₀) \ {z₀}`, as at each bubbling
point of Gromov–Floer compactness (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`).
Gromov compactness builds the tree of spheres at `z₀` by rescaling the solutions there, level by
level. This file constructs one level: the rescaling, its limit on each window `B_R(0)` of the
rescaled plane, and the bubbling points of the rescaled maps, whose masses are strictly smaller
than `m`. It does so at a bubbling point of the solutions themselves and, so that the construction
can be repeated, at a bubbling point of a rescaled sequence.

The solutions may belong to a family of Floer data over a parameter window: `uₙ` solves the Floer
equation for the data `K_{s,p}`, `K_{t,p}`, `J_p` at a parameter `pₙ`, with `pₙ → p₀`, as for the
members of the parameter families of the pair-of-pants product. The levels are then holomorphic for
the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter and at `z₀`. Fixed data are the case of
a constant family, over a one-point space of parameters.

**One level of the tree** (in the namespace `TauCeti.SmoothTwoForm`,
`IsNondegenerate.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball`).
Suppose the structure `J_{p₀}(z₀, ·)` is a smooth almost complex structure `J₀`. For each
window radius `R > 0` there is a threshold `δ > 0` such that, for every part `0 < a < m` of the
mass, there are scales `εₙ → 0⁺` and centres `sₙ → z₀` with the following properties.

* The disc `B_{εₙ}(sₙ)` eventually carries energy exactly `a`.
* Along a subsequence, the rescaled maps `w ↦ uₙ(sₙ + εₙ w)` converge in `C¹` on `B_R(0)` off a
  finite set `Z`, through an injective map `e : M → F` and with their derivatives in every chart.
* Their limit extends to a smooth map `v` on all of `B_R(0)` which is holomorphic for `J₀`, with no
  perturbation, and has finite area there.
* Every point `z ∈ Z` carries a mass `m' z` with `δ ≤ m' z ≤ a`: for small `r > 0` the energies of
  `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ z)` converge to `m' z` plus the area of `v` over `B_r(z)`.
* The area of `v` over `B_R(0)` and the masses at the points of `Z` add up to at most the energy
  bound of the solutions.

**A level at a bubbling point of a rescaled sequence** (in the same namespace,
`IsNondegenerate.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul`). The
bubbling points of a level carry their masses in the coordinates of the rescaled plane: the
energies of `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + ∫_{B_r(w₀) \ {w₀}} f`, with
`sₙ + εₙ w₀ → z₀`. The same construction applies there. It gives scales `ε'ₙ → 0⁺` and centres
`s'ₙ → w₀` of the rescaled plane, and the composed rescalings
`w ↦ uₙ(sₙ + εₙ s'ₙ + εₙ ε'ₙ w)` have all the properties listed above, the disc
`B_{εₙ ε'ₙ}(sₙ + εₙ s'ₙ)` carrying the energy `a`. Along the subsequence, their bubbling points
carry masses at most `a` in the same form, for the composed centres and scales, so the
construction can be repeated at each of them, with the same threshold. The scales `εₙ` need only
converge to some `ε₀`; with `sₙ = 0`, `εₙ = 1` and `w₀ = z₀` this is the first level, which is
derived in this way.

The scales and centres are those of the soft rescaling of McDuff and Salamon
(`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball`), applied in the
rescaled plane to the energy densities `εₙ² ρₙ(sₙ + εₙ w)` of the rescaled maps, which have the
same integrals over discs as the densities `ρₙ` over their images: `ε'ₙ` is the least radius at
which a disc near `w₀` captures the energy `a`. Every disc of that radius then carries at most `a`,
so no point of the twice rescaled plane can carry more
(`TauCeti.le_of_tendsto_setIntegral_ball_add_smul_of_setIntegral_ball_inter_le`). The convergence
of the composed rescalings off finitely many points is, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric`, and the
limit extends across its bubbling points by the removal of singularities
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_eqOn_and_contMDiffOn_of_finite_energy`).

Taking `a = m - δ / 2` when `δ < 2 m`, every bubbling point of a level carries at least `δ`
and at most `m - δ / 2`, so its mass is at least `δ / 2` below `m`. The threshold `δ` depends on
the data near `p₀` and `z₀` and on the window `B_R(0)`, not on the level or the parameters, so
along a chain of levels at the same point `z₀` with a fixed window the masses drop by at least
`δ / 2` at each step.

**The levels are spheres** (in the same namespace,
`IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_add_smul_subseq`). There is a
threshold `δ > 0` such that, when the part `a` of the mass `m` kept in the unit disc satisfies
`m - a < δ`, the composed rescalings of a level converge on the whole rescaled plane off a finite
set `Z` of the closed unit disc, and their limit is a finite-area `J₀`-holomorphic map which
extends smoothly across infinity. The energy of `uₙ` on the annulus of radii `εₙ ε'ₙ` and
`εₙ ε'ₙ R` about `sₙ + εₙ s'ₙ` is eventually at most the energy of a disc `B_{εₙ r}(sₙ + εₙ w₀)`,
which tends to `m` plus the integral of `f` over `B_r(w₀) \ {w₀}`, minus the energy `a` of the
composed unit disc; for small `r` this is less than `δ`. This is the hypothesis of the limit
across infinity (in the same namespace,
`IsNondegenerate.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric`), which
only concerns annuli of radii comparable to the composed scales: the rest of the domain, which
carries the energy of the earlier levels, does not enter.

This file does not prove the no-energy-loss estimate on the necks between levels. The levels are
assembled into a tree in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (the soft rescaling at a bubbling point) and
  the proof of Theorem 5.3.1 (the induction on the levels of the bubble tree).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M}

namespace IsNondegenerate

section Sequence

/-! ### Energy densities in a rescaled plane

In this section the `n`-th map `uₙ` solves the Floer equation for its own data `K_{s,n}`,
`K_{t,n}`, `Jₙ`, as the members of a family do at a sequence of parameters. -/

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The energy density of the rescaled map `w ↦ u(c + ε w)` for the rescaled data `ε K(c + ε w)`,
that is `ε² ρ(c + ε w)` for the energy density `ρ` of `u`, cut off outside the preimage of the
domain `B` of `u` under `w ↦ c + ε w`. -/
private def rescaledDensity (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M)
    (B : Set (ℝ × ℝ)) (c : ℝ × ℝ) (ε : ℝ) : ℝ × ℝ → ℝ :=
  ((fun w ↦ c + ε • w) ⁻¹' B).indicator (ω.floerEnergyDensity (fun w x ↦ ε * Ks (c + ε • w) x)
    (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem rescaledDensity_nonneg (hω : ω.IsNondegenerate) {Ks Kt : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
    {B : Set (ℝ × ℝ)} (hJt : ∀ y ∈ B, ∀ x, (hω.symplecticFormAt x).Tames (J y x))
    (hfl : ∀ y ∈ B, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
      (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) (c : ℝ × ℝ) (ε : ℝ) (w : ℝ × ℝ) :
    0 ≤ rescaledDensity ω Ks Kt u B c ε w := by
  refine indicator_nonneg (fun w hw ↦ ?_) w
  rw [floerEnergyDensity_rescale]
  exact mul_nonneg (sq_nonneg ε) (floerEnergyDensity_nonneg hω (hJt _ hw _) (hfl _ hw))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem integrable_rescaledDensity {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) B)
    (c : ℝ × ℝ) (ε : ℝ) : Integrable (rescaledDensity ω Ks Kt u B c ε) := by
  have hφ : Measurable fun w : ℝ × ℝ ↦ c + ε • w := by fun_prop
  rw [rescaledDensity, integrable_indicator_iff (hφ hB)]
  exact ω.integrableOn_floerEnergyDensity_rescale (hint.mono_set (image_preimage_subset _ _))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- In the rescaled plane, the integral of `rescaledDensity` over a ball `B_r(w)` inside a ball
`B_δ(w₀)` whose image `B_{ε δ}(c + ε w₀)` lies in the domain is the energy of `u` over the image
`B_{ε r}(c + ε w)`. -/
private theorem setIntegral_rescaledDensity_ball {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {c w w₀ : ℝ × ℝ} {ε r δ : ℝ} (hε : 0 < ε)
    (hw : ball w r ⊆ ball w₀ δ) (hδ : ball (c + ε • w₀) (ε * δ) ⊆ B) :
    ∫ y in ball w r, rescaledDensity ω Ks Kt u B c ε y =
      ∫ y in ball (c + ε • w) (ε * r), ω.floerEnergyDensity Ks Kt u y := by
  have hφ : Measurable fun w : ℝ × ℝ ↦ c + ε • w := by fun_prop
  rw [← image_add_smul_ball hε] at hδ
  rw [rescaledDensity, setIntegral_indicator (hφ hB),
    inter_eq_left.2 (image_subset_iff.1 ((image_mono hw).trans hδ)),
    setIntegral_floerEnergyDensity_rescale_ball ω hε]

/-- The rescaled energy densities `rescaledDensity` of the `n`-th maps from the index `N` on, and
`0` before it. When the structures are tame from `N` on, these are nonnegative at every index, as
the soft rescaling requires, and they agree with the rescaled densities eventually. -/
private def cutDensity (ω : SmoothTwoForm I M) (N : ℕ) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (u : ℕ → ℝ × ℝ → M) (B : Set (ℝ × ℝ)) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (n : ℕ) : ℝ × ℝ → ℝ :=
  if N ≤ n then rescaledDensity ω (Ks n) (Kt n) (u n) B (c n) (ε n) else 0

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem cutDensity_nonneg (hω : ω.IsNondegenerate) {N : ℕ} {u : ℕ → ℝ × ℝ → M}
    {B : Set (ℝ × ℝ)} (hJt : ∀ n ≥ N, ∀ y ∈ B, ∀ x, (hω.symplecticFormAt x).Tames (J n y x))
    (hfl : ∀ n, ∀ y ∈ B, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n y (u n y))
      (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (n : ℕ)
    (w : ℝ × ℝ) : 0 ≤ cutDensity ω N Ks Kt u B c ε n w := by
  unfold cutDensity
  split_ifs with hn
  · exact rescaledDensity_nonneg hω (hJt n hn) (hfl n) _ _ w
  · exact le_rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem integrable_cutDensity {N : ℕ} {u : ℕ → ℝ × ℝ → M} {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) B)
    (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (n : ℕ) : Integrable (cutDensity ω N Ks Kt u B c ε n) := by
  unfold cutDensity
  split_ifs
  · exact integrable_rescaledDensity hB (hint n) _ _
  · exact integrable_zero _ _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem eventually_cutDensity_eq (N : ℕ) (u : ℕ → ℝ × ℝ → M) (B : Set (ℝ × ℝ))
    (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) : ∀ᶠ n in atTop,
      cutDensity ω N Ks Kt u B c ε n = rescaledDensity ω (Ks n) (Kt n) (u n) B (c n) (ε n) :=
  (eventually_ge_atTop N).mono fun _ hn ↦ by simp only [cutDensity, hn, ↓reduceIte]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The soft rescaling at a point of a rescaled plane.** Let `uₙ` be Floer solutions on
`B_ρ(z₀)` for data eventually tamed by `ω`, and let the energy of `uₙ` over the discs
`B_{εₙ r}(sₙ + εₙ w₀)` concentrate a mass `m > a > 0`, the rescaled discs `B_{εₙ δ}(sₙ + εₙ w₀)`
eventually lying in `B_ρ(z₀)`. Then there are a radius `0 < δ' ≤ δ`, scales `ε'ₙ → 0⁺` and centres
`s'ₙ → w₀` such that eventually the rescaled disc `B_{εₙ δ'}(sₙ + εₙ w₀)` lies in `B_ρ(z₀)`, every
disc of radius `ε'ₙ` centred in `closedBall w₀ δ'` carries rescaled energy at most `a` in
`B_{δ'}(w₀)`, and the disc `B_{εₙ ε'ₙ}(sₙ + εₙ s'ₙ)` carries energy exactly `a`. -/
private theorem exists_rescale_setIntegral_floerEnergyDensity_ball_add_smul_eq
    (hω : ω.IsNondegenerate) {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hJt : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J n z x))
    {u : ℕ → ℝ × ℝ → M}
    (hfl : ∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball z₀ ρ))
    {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hball : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * δ) ⊆ ball z₀ ρ)
    {m a : ℝ} {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (ball w₀ δ \ {w₀}))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y)))
    (ha : 0 < a) (ham : a < m) :
    ∃ δ' ∈ Ioc 0 δ, ∃ (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ), Tendsto ε' atTop (𝓝[>] 0) ∧
      Tendsto s' atTop (𝓝 w₀) ∧
      (∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * δ') ⊆ ball z₀ ρ) ∧
      (∀ᶠ n in atTop, ∀ x ∈ closedBall w₀ δ', ∫ y in ball x (ε' n) ∩ ball w₀ δ',
        rescaledDensity ω (Ks n) (Kt n) (u n) (ball z₀ ρ) (s n) (ε n) y ≤ a) ∧
      ∀ᶠ n in atTop, ∫ y in ball (s n + ε n • s' n) (ε n * ε' n),
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) y = a := by
  -- The rescaled densities, replaced by `0` before the index `N` from which the data are tame.
  obtain ⟨N, hN⟩ := eventually_atTop.1 hJt
  set g := cutDensity ω N Ks Kt u (ball z₀ ρ) s ε
  have hg0 (n : ℕ) (y : ℝ × ℝ) : 0 ≤ g n y :=
    cutDensity_nonneg hω (fun n hn y hy ↦ hN n hn y (ball_subset_closedBall hy)) hfl s ε n y
  have hgi (n : ℕ) : Integrable (g n) := integrable_cutDensity measurableSet_ball hint s ε n
  have hgN : ∀ᶠ n in atTop, g n = rescaledDensity ω (Ks n) (Kt n) (u n) (ball z₀ ρ) (s n) (ε n) :=
    eventually_cutDensity_eq N u (ball z₀ ρ) s ε
  -- The energies for `g n` of the discs about `w₀` are those of `u n` over the rescaled discs.
  have hmg : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball w₀ r, g n y) atTop
      (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y)) := by
    filter_upwards [hm, Ioc_mem_nhdsGT hδ] with r hr hrδ
    refine hr.congr' ?_
    filter_upwards [hε, hball, hgN] with n hn hb hg
    rw [hg]
    exact (setIntegral_rescaledDensity_ball measurableSet_ball hn (ball_subset_ball hrδ.2) hb).symm
  -- A radius `δ' ≤ δ` at which the concentration holds and `f` carries less than `a` on the
  -- punctured disc.
  have hpunct := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero (μ := volume) hδ hf
  obtain ⟨δ', ⟨hmδ', hfδ'⟩, hδ'⟩ :=
    ((hmg.and (hpunct.eventually (gt_mem_nhds ha))).and (Ioc_mem_nhdsGT hδ)).exists
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨ε', s', hε', hs', -, hev⟩ :=
    exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball (μ := volume)
      (fun x r ↦ Measure.addHaar_sphere volume x r) hδ'.1 (fun n ↦ (hgi n).integrableOn)
      (fun n y _ ↦ hg0 n y) (hf.mono_set (sdiff_subset_sdiff_left (ball_subset_ball hδ'.2)))
      hmδ' hmg ha ham hfδ'
  refine ⟨δ', hδ', ε', s', hε', hs', ?_, ?_, ?_⟩
  · filter_upwards [hε, hball] with n hn hb
    exact (ball_subset_ball (mul_le_mul_of_nonneg_left hδ'.2 hn.le)).trans hb
  · filter_upwards [hev, hgN] with n hn hg
    rw [← hg]
    exact hn.2.2
  -- Eventually `B_{ε' n}(s' n)` lies in `B_{δ'}(w₀)`, and its energy for `g n` is the energy of
  -- `u n` over the rescaled disc.
  filter_upwards [hev, eventually_ball_add_smul_subset_ball hδ'.1
    (tendsto_nhds_of_tendsto_nhdsWithin hε') hs' 0 1, hε, hball, hgN] with n hn hsub hεn hb hg
  simp only [smul_zero, add_zero, mul_one] at hsub
  rw [← setIntegral_rescaledDensity_ball measurableSet_ball hεn
    (hsub.trans (ball_subset_ball hδ'.2)) hb, ← inter_eq_left.2 hsub, ← hg]
  exact hn.2.1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **A point of the twice rescaled plane carries at most the captured energy.** In the setting of
`exists_rescale_setIntegral_floerEnergyDensity_ball_add_smul_eq`, if along a subsequence `φ` the
energies of `uₙ` over the discs `B_{εₙ ε'ₙ r}(sₙ + εₙ s'ₙ + εₙ ε'ₙ z)` converge to `m' + f r`
with `f r ≥ 0` for all small `r > 0`, then `m' ≤ a`. -/
private theorem le_of_tendsto_setIntegral_ball_add_smul_add_smul (hω : ω.IsNondegenerate)
    {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hJt : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J n z x))
    {u : ℕ → ℝ × ℝ → M}
    (hfl : ∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball z₀ ρ))
    {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ} {δ' a : ℝ} (hδ' : 0 < δ')
    (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hball : ∀ᶠ n in atTop, ball (s n + ε n • w₀) (ε n * δ') ⊆ ball z₀ ρ)
    (hε' : Tendsto ε' atTop (𝓝[>] 0)) (hs' : Tendsto s' atTop (𝓝 w₀))
    (hle : ∀ᶠ n in atTop, ∀ x ∈ closedBall w₀ δ', ∫ y in ball x (ε' n) ∩ ball w₀ δ',
      rescaledDensity ω (Ks n) (Kt n) (u n) (ball z₀ ρ) (s n) (ε n) y ≤ a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : ℝ × ℝ} {m' : ℝ} {f : ℝ → ℝ}
    (hf : ∀ᶠ r in 𝓝[>] 0, 0 ≤ f r)
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s (φ n) + ε (φ n) • s' (φ n) +
      (ε (φ n) * ε' (φ n)) • z) (ε (φ n) * ε' (φ n) * r),
      ω.floerEnergyDensity (Ks (φ n)) (Kt (φ n)) (u (φ n)) y) atTop (𝓝 (m' + f r))) :
    m' ≤ a := by
  have hφt := hφ.tendsto_atTop
  -- The rescaled densities along `φ`, replaced by `0` before the index `N` from which the data
  -- are tame.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφt.eventually hJt)
  have hgN := eventually_cutDensity_eq (ω := ω) (Ks := Ks ∘ φ) (Kt := Kt ∘ φ) N (u ∘ φ)
    (ball z₀ ρ) (s ∘ φ) (ε ∘ φ)
  refine le_of_tendsto_setIntegral_ball_add_smul_of_setIntegral_ball_inter_le (μ := volume)
    (e := cutDensity ω N (Ks ∘ φ) (Kt ∘ φ) (u ∘ φ) (ball z₀ ρ) (s ∘ φ) (ε ∘ φ)) (w := z)
    hδ' (fun n ↦ (integrable_cutDensity measurableSet_ball (fun n ↦ hint (φ n)) _ _ n).integrableOn)
    (fun n y _ ↦ cutDensity_nonneg (J := J ∘ φ) hω
      (fun n hn y hy ↦ hN n hn y (ball_subset_closedBall hy)) (fun n ↦ hfl (φ n)) _ _ n y)
    (hε'.comp hφt) (hs'.comp hφt) ?_ hf ?_
  · filter_upwards [hφt.eventually hle, hgN] with n hn hg
    rw [hg]
    exact hn
  -- The rescaled energies of the discs about `s' + ε' z` are those of `u` over the twice
  -- rescaled discs.
  filter_upwards [hm] with r hr
  refine hr.congr' ?_
  filter_upwards [hφt.eventually hε, hφt.eventually hball, eventually_ball_add_smul_subset_ball hδ'
    (tendsto_nhds_of_tendsto_nhdsWithin (hε'.comp hφt)) (hs'.comp hφt) z r, hgN]
    with n hn hb hsub hg
  rw [hg]
  simp only [Function.comp_apply] at hsub ⊢
  rw [setIntegral_rescaledDensity_ball measurableSet_ball hn hsub hb]
  simp only [smul_add, smul_smul, add_assoc, mul_assoc]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The annuli about a softly rescaled bubbling point carry little energy.** Let `uₙ` eventually
solve the Floer equation on `B_ρ(z₀)` for data tamed by `ω`, with integrable energy densities, and
let the energies of `uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to
`m + ∫_{B_r(w₀) \ {w₀}} f` for small `r > 0`, with eventually positive scales `εₙ → ε₀` and
`sₙ + εₙ w₀ → z₀`. Let `ε'ₙ → 0⁺` and `s'ₙ → w₀` be scales and centres of the rescaled plane for
which the disc `B_{εₙ ε'ₙ}(sₙ + εₙ s'ₙ)` eventually carries energy `a`. Then for every `δ > m - a`
and every `R`, the energy of `uₙ` on the annulus of radii `εₙ ε'ₙ` and `εₙ ε'ₙ R` about
`sₙ + εₙ s'ₙ` is eventually less than `δ`. The data `K_{s,n}`, `K_{t,n}`, `Jₙ` of the `n`-th map
may depend on `n`, as for the members of a family at a sequence of parameters. -/
theorem eventually_setIntegral_ball_sdiff_ball_lt (hω : ω.IsNondegenerate) {z₀ : ℝ × ℝ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hJt : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J n z x))
    {u : ℕ → ℝ × ℝ → M}
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap)
    (hint : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball z₀ ρ))
    {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ} {m a ε₀ ρ₁ δ : ℝ} {f : ℝ × ℝ → ℝ}
    (hε : ∀ᶠ n in atTop, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 ε₀))
    (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀)) (hρ₁ : 0 < ρ₁)
    (hf : IntegrableOn f (ball w₀ ρ₁ \ {w₀}))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y)))
    (hε' : Tendsto ε' atTop (𝓝[>] 0)) (hs' : Tendsto s' atTop (𝓝 w₀))
    (ha : ∀ᶠ n in atTop, ∫ y in ball (s n + ε n • s' n) (ε n * ε' n),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y = a)
    (hδ : m - a < δ) (R : ℝ) :
    ∀ᶠ n in atTop, ∫ y in ball (s n + ε n • s' n) (ε n * ε' n * R) \
      ball (s n + ε n • s' n) (ε n * ε' n), ω.floerEnergyDensity (Ks n) (Kt n) (u n) y < δ := by
  -- A radius `r` at which the discs about `sₙ + εₙ w₀` stay in `B_ρ(z₀)` and eventually carry
  -- less than `a + δ`, `f` carrying less than `δ - (m - a)` on `B_r(w₀) \ {w₀}`.
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_mem_Ioc_eventually_ball_mul_subset_ball hε₀ hsw hρ hρ₁
  have hpunct := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero (μ := volume) hδ₁.1
    (hf.mono_set (sdiff_subset_sdiff_left (ball_subset_ball hδ₁.2)))
  obtain ⟨r, ⟨hmr, hfr⟩, hr⟩ := ((hm.and (hpunct.eventually
    (gt_mem_nhds (sub_pos.2 hδ)))).and (Ioc_mem_nhdsGT hδ₁.1)).exists
  -- Eventually the disc `B_{εₙ ε'ₙ max R 1}(sₙ + εₙ s'ₙ)` lies in `B_{εₙ r}(sₙ + εₙ w₀)`.
  have hsub' := eventually_ball_add_smul_subset_ball hr.1
    (tendsto_nhds_of_tendsto_nhdsWithin hε') hs' 0 (max R 1)
  filter_upwards [(tendsto_order.1 hmr).2 (a + δ) (by linarith), ha, hε, hball, hsub',
    hε'.eventually self_mem_nhdsWithin, hJt, hfl, hint]
    with n hn han hεn hbn hsn hε'n hJn hfln hintn
  simp only [smul_zero, add_zero] at hsn
  have hE : 0 ≤ ε n * ε' n := mul_nonneg hεn.le (le_of_lt hε'n)
  have hbig : ball (s n + ε n • s' n) (ε n * ε' n * max R 1) ⊆ ball (s n + ε n • w₀) (ε n * r) := by
    rw [mul_assoc, ← image_add_smul_ball hεn, ← image_add_smul_ball hεn]
    exact image_mono hsn
  have hB : ball (s n + ε n • w₀) (ε n * r) ⊆ ball z₀ ρ :=
    (ball_subset_ball (mul_le_mul_of_nonneg_left hr.2 hεn.le)).trans hbn
  have hsmall : ball (s n + ε n • s' n) (ε n * ε' n) ⊆ ball (s n + ε n • w₀) (ε n * r) :=
    (ball_subset_ball (le_mul_of_one_le_right hE (le_max_right R 1))).trans hbig
  -- The annulus lies in `B_{εₙ r}(sₙ + εₙ w₀) \ B_{εₙ ε'ₙ}(sₙ + εₙ s'ₙ)`, whose energy is that of
  -- the larger disc minus `a`.
  have hint' := hintn.mono_set hB
  calc _ ≤ ∫ y in ball (s n + ε n • w₀) (ε n * r) \ ball (s n + ε n • s' n) (ε n * ε' n),
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) y :=
        setIntegral_mono_set (hint'.mono_set sdiff_subset)
          ((ae_restrict_iff' (measurableSet_ball.diff measurableSet_ball)).2 <| .of_forall
            fun y hy ↦ floerEnergyDensity_nonneg hω (hJn y (ball_subset_closedBall (hB hy.1)) _)
              (hfln y (hB hy.1)))
          (sdiff_subset_sdiff_left ((ball_subset_ball (mul_le_mul_of_nonneg_left
            (le_max_left R 1) hE)).trans hbig)).eventuallySubset
    _ = (∫ y in ball (s n + ε n • w₀) (ε n * r), ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) - a :=
        by rw [setIntegral_sdiff measurableSet_ball hint' hsmall, han]
    _ < δ := by linarith

end Sequence

/-! ### The levels of the bubble tree -/

section Parametric

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **A level of the bubble tree at a bubbling point of rescaled Floer solutions of a family.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and let the family of Floer
data `J_p`, `K_{s,p}`, `K_{t,p}` satisfy the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric`
near `p₀` and `closedBall z₀ ρ`, with the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter
and at `z₀` equal to a smooth almost complex structure `J₀`. For every window radius `R > 0` there
is a threshold `δ > 0` with the following property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities of integral at most `A`. Let `w ↦ uₙ(sₙ + εₙ w)` be
rescalings of them, with eventually positive scales `εₙ → ε₀` and `sₙ + εₙ w₀ → z₀`, whose energy
concentrates a mass `m` at the point `w₀` of the rescaled plane: for small `r > 0` the energies of
`uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + ∫_{B_r(w₀) \ {w₀}} f`, for a function
`f` integrable on `B_{ρ₁}(w₀) \ {w₀}`, `ρ₁ > 0`. Let
`0 < a < m`. Then there are scales `ε'ₙ → 0⁺` and centres `s'ₙ → w₀` of the rescaled plane, a
subsequence `φ`, a finite set `Z ⊆ B_R(0)`, a map `v` and masses `m'` such that, for the composed
rescalings `u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} s'_{φ n} + ε_{φ n} ε'_{φ n} w)`,

* eventually the disc `B_{εₙ ε'ₙ}(sₙ + εₙ s'ₙ)` carries energy `a`;
* every point of `Z` carries a mass `m' z` with `δ ≤ m' z ≤ a < m`;
* `v` is smooth and `J_{p₀}(z₀, ·)`-holomorphic on `B_R(0)`, with integrable area density there;
* on `B_R(0) \ Z` the maps `u'ₙ` converge to `v` locally uniformly through `e`, and with their
  derivatives in every chart;
* for `z ∈ Z` and small `r > 0`, the energies of `u_{φ n}` over the discs of radius
  `ε_{φ n} ε'_{φ n} r` about `s_{φ n} + ε_{φ n} s'_{φ n} + ε_{φ n} ε'_{φ n} z` converge to `m' z`
  plus the area of `v` over `B_r(z)`;
* the area of `v` over `B_R(0)` and the masses together are at most `A`.

Along the subsequence `φ`, the concentration at a point of `Z` is of the form assumed here, for
the composed centres and scales and with `f` the area density of `v`, whose integrals over `B_r(z)`
and `B_r(z) \ {z}` agree. So the theorem applies again at each point of `Z`, with the same
threshold `δ`. -/
theorem exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ R : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hR : 0 < R) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (J₀ : SmoothAlmostComplexStructure I M) (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃A m a ε₀ ρ₁ : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) →
      0 < ρ₁ → IntegrableOn f (ball w₀ ρ₁ \ {w₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y))) →
      0 < a → a < m →
      ∃ (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (m' : ℝ × ℝ → ℝ), Tendsto ε' atTop (𝓝[>] 0) ∧ Tendsto s' atTop (𝓝 w₀) ∧
        (∀ᶠ n in atTop, ∫ y in ball (s n + ε n • s' n) (ε n * ε' n),
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y = a) ∧
        StrictMono φ ∧ ↑Z ⊆ ball (0 : ℝ × ℝ) R ∧ (∀ z ∈ Z, δ ≤ m' z ∧ m' z ≤ a) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v (ball 0 R) ∧
        (∀ y ∈ ball (0 : ℝ × ℝ) R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J p₀ z₀ (v y)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦
            u (φ n) (s (φ n) + ε (φ n) • s' (φ n) + (ε (φ n) * ε' (φ n)) • w))
          (e ∘ v) atTop (ball 0 R \ ↑Z) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦
            u (φ n) (s (φ n) + ε (φ n) • s' (φ n) + (ε (φ n) * ε' (φ n)) • w)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((ball 0 R \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto
          (fun n ↦ ∫ y in ball (s (φ n) + ε (φ n) • s' (φ n) + (ε (φ n) * ε' (φ n)) • z)
            (ε (φ n) * ε' (φ n) * r),
            ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) atTop
          (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
        (∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
          ∑ z ∈ Z, m' z ≤ A := by
  obtain ⟨δ, hδ, hsoft⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric he
      he_inj hW hC hρ hR hCW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun p u s ε w₀ A m a ε₀ ρ₁ f hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm ha ham ↦ ?_⟩
  have hz₀ : z₀ ∈ closedBall z₀ ρ := mem_closedBall_self hρ.le
  have hp₀ : p₀ ∈ C := mem_of_mem_nhds hC
  -- Eventually the parameters lie in `C`, where the data are tame.
  have hJtn : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      (hω.symplecticFormAt x).Tames (J (p n) z x) := (hp.eventually hC).mono fun n hn ↦ hJt _ hn
  -- The soft rescaling at `w₀`, in the discs of the rescaled plane that stay in the domain.
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_mem_Ioc_eventually_ball_mul_subset_ball hε₀ hsw hρ hρ₁
  obtain ⟨δ', hδ', ε', s', hε', hs', hball', hle, hunit⟩ :=
    exists_rescale_setIntegral_floerEnergyDensity_ball_add_smul_eq (J := fun n ↦ J (p n))
      (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω hJtn hfl hint hδ₁.1 hε hball
      (hf.mono_set (sdiff_subset_sdiff_left (ball_subset_ball hδ₁.2))) hm ha ham
  have hS := tendsto_add_smul_of_tendsto_add_smul hε₀ hsw hs'
  have hE := tendsto_mul_nhdsGT_zero hε hε₀ hε'
  -- The rescaled maps converge off finitely many points.
  obtain ⟨φ, Z, v, m', hφ, hZ, hδm, hvC1, hconv, -, hdconv, hveq, hintv, hmass, hsum⟩ :=
    hsoft hu hfl hint hA hp hE hS
  -- The limit extends across its bubbling points.
  obtain ⟨w, hwv, hwC, hwhol, hintw, hwR, hwz⟩ :=
    hω.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite J₀
      (fun x ↦ hJ₀ x ▸ hJt p₀ hp₀ z₀ hz₀ x) he he_inj hc (fun x ↦ hJ₀ x ▸ hJc p₀ hp₀ z₀ hz₀ x)
      isOpen_ball hZ hvC1 (fun y hy ↦ hJ₀ (v y) ▸ hveq y hy) hintv
  -- Every bubbling point of the rescaled maps carries at most `a`.
  have hma (z : ℝ × ℝ) (hz : z ∈ Z) : m' z ≤ a :=
    le_of_tendsto_setIntegral_ball_add_smul_add_smul (J := fun n ↦ J (p n))
      (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω hJtn hfl hint hδ'.1 hε hball' hε' hs'
      hle hφ ((hwz z hz).mono fun r hr ↦ hr.1 ▸ hr.2) (hmass z hz)
  refine ⟨ε', s', φ, Z, w, m', hε', hs', hunit, hφ, hZ, fun z hz ↦ ⟨hδm z hz, hma z hz⟩, hwC,
    fun y hy ↦ (hJ₀ (w y)).symm ▸ hwhol y hy, hintw,
    hconv.congr_right fun y hy ↦ by simp [(hwv y hy).eq_of_nhds], fun α ↦ ?_, fun z hz ↦ ?_,
    hwR ▸ hsum⟩
  · -- The derivatives in the charts of the extension are those of the limit off `Z`.
    have hset : (ball 0 R \ ↑Z) ∩ w ⁻¹' (extChartAt I α).source =
        (ball 0 R \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source := by
      ext y
      simp only [mem_inter_iff, mem_preimage]
      exact and_congr_right fun hy ↦ by rw [(hwv y hy).eq_of_nhds]
    rw [hset]
    exact (hdconv α).congr_right fun y hy ↦ ((hwv y hy.1).fun_comp _).fderiv_eq.symm
  · filter_upwards [hmass z hz, hwz z hz] with r hr hr'
    rwa [← hr'.1]

/-- **One level of the bubble tree at a bubbling point of solutions of a family.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, and let the family of Floer data
`J_p`, `K_{s,p}`, `K_{t,p}` satisfy the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_finset_parametric`
near `p₀` and `closedBall z₀ ρ`, with the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter
and at `z₀` equal to a smooth almost complex structure `J₀`. For every window radius `R > 0` there
is a threshold `δ > 0` with the following property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities of integral at most `A`, whose energy concentrates a
mass `m` at `z₀`: for small `r > 0`, the energies of `uₙ` over `B_r(z₀)` converge to
`m + ∫_{B_r(z₀) \ {z₀}} f`, for a function `f` integrable on `B_ρ(z₀) \ {z₀}`. Let `0 < a < m`.
Then there are scales `εₙ → 0⁺` and centres `sₙ → z₀`, a subsequence `φ`, a finite set
`Z ⊆ B_R(0)`, a map `v` and masses `m'` such that, for the rescaled maps
`u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} w)`,

* eventually the disc `B_{εₙ}(sₙ)` carries energy `a`;
* every point of `Z` carries a mass `m' z` with `δ ≤ m' z ≤ a < m`;
* `v` is smooth and `J_{p₀}(z₀, ·)`-holomorphic on `B_R(0)`, with integrable area density there;
* on `B_R(0) \ Z` the maps `u'ₙ` converge to `v` locally uniformly through `e`, and with their
  derivatives in every chart;
* for `z ∈ Z` and small `r > 0`, the energies of `u_{φ n}` over the discs
  `B_{ε_{φ n} r}(s_{φ n} + ε_{φ n} z)` converge to `m' z` plus the area of `v` over `B_r(z)`;
* the area of `v` over `B_R(0)` and the masses together are at most `A`. -/
theorem exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ R : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hR : 0 < R) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (J₀ : SmoothAlmostComplexStructure I M) (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A m a : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      IntegrableOn f (ball z₀ ρ \ {z₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ r,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball z₀ r \ {z₀}, f y))) →
      0 < a → a < m →
      ∃ (ε : ℕ → ℝ) (s : ℕ → ℝ × ℝ) (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (m' : ℝ × ℝ → ℝ), Tendsto ε atTop (𝓝[>] 0) ∧ Tendsto s atTop (𝓝 z₀) ∧
        (∀ᶠ n in atTop, ∫ y in ball (s n) (ε n),
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y = a) ∧
        StrictMono φ ∧ ↑Z ⊆ ball (0 : ℝ × ℝ) R ∧ (∀ z ∈ Z, δ ≤ m' z ∧ m' z ≤ a) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v (ball 0 R) ∧
        (∀ y ∈ ball (0 : ℝ × ℝ) R, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J p₀ z₀ (v y)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (ball 0 R) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)) (e ∘ v)
          atTop (ball 0 R \ ↑Z) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦ u (φ n) (s (φ n) + ε (φ n) • w)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((ball 0 R \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto
          (fun n ↦ ∫ y in ball (s (φ n) + ε (φ n) • z) (ε (φ n) * r),
            ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) atTop
          (𝓝 (m' z + ∫ y in ball z r, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) ∧
        (∫ y in ball 0 R, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) +
          ∑ z ∈ Z, m' z ≤ A := by
  obtain ⟨δ, hδ, hlevel⟩ :=
    hω.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul he he_inj hW hC hρ hR
      hCW hJ hXs hXt hJt hc hJc hBs hBt J₀ hJ₀
  refine ⟨δ, hδ, fun p u A m a f hu hfl hint hA hp hf hm ha ham ↦ ?_⟩
  -- The rescaling `w ↦ 0 + 1 • w` of the solutions themselves, concentrating at `z₀`.
  obtain ⟨ε, s, φ, Z, v, m', h⟩ := hlevel (s := fun _ ↦ 0) (ε := fun _ ↦ 1) (w₀ := z₀) hu hfl hint
    hA hp (.of_forall fun _ ↦ one_pos) tendsto_const_nhds (by simp) hρ hf
    (by simpa only [zero_add, one_smul, one_mul] using hm) ha ham
  simp only [zero_add, one_smul, one_mul] at h
  exact ⟨ε, s, φ, Z, v, m', h⟩

/-- **The levels of the bubble tree are spheres.** Let `ω` be a nondegenerate two-form on a compact
boundaryless manifold `M`, and let the family of Floer data `J_p`, `K_{s,p}`, `K_{t,p}` satisfy the
hypotheses of `IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_rescale_subseq_off_discrete`
near `p₀` and `closedBall z₀ ρ`, with the structure `J_{p₀}(z₀, ·)` frozen at the limit parameter
and at `z₀` equal to a smooth almost complex structure `J₀`. There is a threshold `δ > 0` with the
following property.

Let `uₙ` be smooth solutions on `B_ρ(z₀)` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities of integral at most `A`. Let `w ↦ uₙ(sₙ + εₙ w)` be
rescalings of them, with eventually positive scales `εₙ → ε₀` and `sₙ + εₙ w₀ → z₀`, whose energy
concentrates a mass `m` at the point `w₀` of the rescaled plane: for small `r > 0` the energies of
`uₙ` over the discs `B_{εₙ r}(sₙ + εₙ w₀)` converge to `m + ∫_{B_r(w₀) \ {w₀}} f`, for a function
`f` integrable on `B_{ρ₁}(w₀) \ {w₀}`, `ρ₁ > 0`. Let
`0 < a < m` with `m - a < δ`. Then there are scales `ε'ₙ → 0⁺` and centres `s'ₙ → w₀` of the
rescaled plane, a subsequence `φ`, a finite set `Z` of the closed unit disc, a map `v` and a point
`q ∈ M` such that, for the composed rescalings
`u'ₙ(w) = u_{φ n}(s_{φ n} + ε_{φ n} s'_{φ n} + ε_{φ n} ε'_{φ n} w)`,

* eventually the disc `B_{εₙ ε'ₙ}(sₙ + εₙ s'ₙ)` carries energy `a`;
* at every point `z ∈ Z` energy concentrates: for some `δ' > 0` and every `r > 0`, the energies of
  `u_{φ n}` over the discs of radius `ε_{φ n} ε'_{φ n} r` about
  `s_{φ n} + ε_{φ n} s'_{φ n} + ε_{φ n} ε'_{φ n} z` are eventually at least `δ'`;
* off `Z` the maps `u'ₙ` converge to `v` in `C¹`: locally uniformly through `e`, pointwise in
  `M`, and with their derivatives in every chart;
* `v` is `C¹` and `J₀`-holomorphic off `Z`, and its area density is integrable there, with integral
  at most `A`;
* `v` has the limit `q` at infinity, and its expression `y ↦ v(y⁻¹)` in the chart at infinity, in
  complex coordinates, filled with `q` at `0`, is smooth and `J₀`-holomorphic on the disc
  `‖y‖ < 1 / 2`.

With `sₙ = 0`, `εₙ = 1` and `w₀ = z₀` this is the first level of the tree, at a bubbling point of
the solutions themselves. This theorem constructs its own soft rescaling at `w₀`, the same way
`IsNondegenerate.exists_pos_forall_exists_rescale_of_tendsto_setIntegral_ball_add_smul` does. -/
theorem exists_pos_forall_exists_tendsto_cocompact_rescale_add_smul_subseq
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {p₀ : P} {z₀ : ℝ × ℝ} {ρ : ℝ}
    (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hρ : 0 < ρ) (hCW : C ×ˢ closedBall z₀ ρ ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    (J₀ : SmoothAlmostComplexStructure I M) (hJ₀ : ∀ x, J p₀ z₀ x = J₀.almostComplexStructureAt x) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄
      ⦃A m a ε₀ ρ₁ : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄,
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ ρ)) →
      (∀ n, ∀ y ∈ ball z₀ ρ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) (ball z₀ ρ)) →
      (∀ n, ∫ y in ball z₀ ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) →
      Tendsto p atTop (𝓝 p₀) →
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 z₀) →
      0 < ρ₁ → IntegrableOn f (ball w₀ ρ₁ \ {w₀}) →
      (∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball (s n + ε n • w₀) (ε n * r),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y))) →
      0 < a → a < m → m - a < δ →
      ∃ (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M),
        Tendsto ε' atTop (𝓝[>] 0) ∧ Tendsto s' atTop (𝓝 w₀) ∧
        (∀ᶠ n in atTop, ∫ y in ball (s n + ε n • s' n) (ε n * ε' n),
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y = a) ∧
        StrictMono φ ∧ ↑Z ⊆ closedBall (0 : ℝ × ℝ) 1 ∧
        (∀ z ∈ Z, ∃ δ' > 0, ∀ r > 0, ∀ᶠ n in atTop, δ' ≤
          ∫ y in ball (s (φ n) + ε (φ n) • s' (φ n) + (ε (φ n) * ε' (φ n)) • z)
            (ε (φ n) * ε' (φ n) * r),
            ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦
            u (φ n) (s (φ n) + ε (φ n) • s' (φ n) + (ε (φ n) * ε' (φ n)) • w))
          (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦
          u (φ n) (s (φ n) + ε (φ n) • s' (φ n) + (ε (φ n) * ε' (φ n)) • y)) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun w ↦
            u (φ n) (s (φ n) + ε (φ n) • s' (φ n) + (ε (φ n) * ε' (φ n)) • w)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J₀.almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (↑Z)ᶜ ∧
        ∫ y in (↑Z : Set (ℝ × ℝ))ᶜ, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y ≤ A ∧
        Tendsto v (cocompact (ℝ × ℝ)) (𝓝 q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
          (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q)
          (Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹) ∧
        ∀ y ∈ Complex.equivRealProdCLM.symm ⁻¹' ball 0 2⁻¹, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt
            (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) y).toLinearMap := by
  obtain ⟨δ, hδ, hsphere⟩ :=
    hω.exists_pos_forall_exists_tendsto_cocompact_rescale_subseq_parametric he he_inj hW hC hρ hCW
      hJ hXs hXt hJt hc hJc hBs hBt J₀ hJ₀
  refine ⟨δ, hδ, fun p u s ε w₀ A m a ε₀ ρ₁ f hu hfl hint hA hp hε hε₀ hsw hρ₁ hf hm ha ham hmδ ↦
    ?_⟩
  -- Eventually the parameters lie in `C`, where the data are tame.
  have hJtn : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ ρ, ∀ x,
      (hω.symplecticFormAt x).Tames (J (p n) z x) := (hp.eventually hC).mono fun n hn ↦ hJt _ hn
  -- The soft rescaling at `w₀`, in the discs of the rescaled plane that stay in the domain.
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_mem_Ioc_eventually_ball_mul_subset_ball hε₀ hsw hρ hρ₁
  obtain ⟨-, -, ε', s', hε', hs', -, -, hunit⟩ :=
    exists_rescale_setIntegral_floerEnergyDensity_ball_add_smul_eq (J := fun n ↦ J (p n))
      (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω hJtn hfl hint hδ₁.1 hε hball
      (hf.mono_set (sdiff_subset_sdiff_left (ball_subset_ball hδ₁.2))) hm ha ham
  have hS := tendsto_add_smul_of_tendsto_add_smul hε₀ hsw hs'
  have hE := tendsto_mul_nhdsGT_zero hε hε₀ hε'
  -- The annuli about the composed centres carry less than `δ`, so the composed rescalings
  -- converge to a sphere.
  obtain ⟨φ, Z, v, q, h⟩ := hsphere hu hfl hint hA hp hE hS fun R ↦
    eventually_setIntegral_ball_sdiff_ball_lt (J := fun n ↦ J (p n)) (Ks := fun n ↦ Ks (p n))
      (Kt := fun n ↦ Kt (p n)) hω hρ hJtn (.of_forall hfl) (.of_forall hint) hε hε₀ hsw hρ₁ hf hm
      hε' hs' hunit hmδ R
  exact ⟨ε', s', φ, Z, v, q, hε', hs', hunit, h⟩

end Parametric

end IsNondegenerate

end TauCeti.SmoothTwoForm

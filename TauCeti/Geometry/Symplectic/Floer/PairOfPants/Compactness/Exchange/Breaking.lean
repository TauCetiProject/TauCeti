/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# Floer cylinders breaking off along the ends of the pair of pants

Graded commutativity of the pair-of-pants product runs through the input-exchange family of Floer
data on `S = ℂ ∖ {0, 1}`: the perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`. Beyond the height `2` of an input end `q ∈ {0, 1}`, every member of the family is the
cylindrical datum `H_q(t) dt` in the end coordinate of `q`, whatever `c`
(`TauCeti.Floer.exchangePerturbation_eq_smul_endAngularForm`). Solutions of the family with bounded
energy converge off finitely many bubbling points to a solution with an asymptotic orbit at each
end (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.LimitOrbit`). Energy may
also escape along an end, where a Floer cylinder breaks off. This file finds it along any end `q`
of `S`, for any perturbations `Kₖ` on `S` which beyond a common height `T₀` of `q` are
`H_q(t) dt`, and then along the input ends for the input-exchange family.

Read the end `q` in its positive end chart `φ'_q(s, t)` (`TauCeti.Floer.positiveEndChart`), in
which `s → ∞` along the end: it is the end chart `φ_q` (`TauCeti.Floer.endChart`) on the input ends
and `(s, t) ↦ φ_∞(-s, -t)` on the output end. In it the datum `H_q(t) dt` reads as the cylindrical
datum `H'_q(t) dt` of the end Hamiltonian `H'_q(t) = ±H_q(±t)`
(`TauCeti.Floer.positiveEndHamiltonian`). Unlike the end chart of a domain with a single puncture,
`φ'_q` meets the other punctures for negative `s`, so the reading `uₖ ∘ φ'_q` of a solution `uₖ` on
`S` is only smooth on a half-cylinder. The breaking of Floer half-cylinders
(`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`) asks for maps smooth on the whole
cylinder, so the height is first truncated: the reading `wₖ(s, t) = uₖ(φ'_q(ϑ(s), t))`, for the
smooth lower truncation `ϑ = TauCeti.smoothLowerTruncation 1 2` of the height, which is `1` on
`(-∞, 1]` and the identity on `[2, ∞)`. Since `ϑ ≥ 1 > 0`, the points `φ'_q(ϑ(s), t)` lie in `S`.
So `wₖ` is smooth on the whole cylinder and of period one in `t`, and it agrees with the reading
`uₖ ∘ φ'_q` near every point with `s > 2`. Beyond the height `max T₀ 2 + 1` it therefore solves
the Floer equation of `H'_q(t) dt` and `J_q(t)`, with energy over the half-strip at most the energy
of `uₖ`, by the readings of the ends of Floer pairs of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback`). The breaking of Floer
half-cylinders applies to the truncated readings, with a threshold `δ` that depends only on the end
data, not on the perturbations, and the convergence passes back to the readings themselves, which
agree with the truncated readings near every point once the heights `Rₖ` are large.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart`: for smooth
  solutions with energy at most `E₀` of perturbations which are `H_q(t) dt` beyond a common height
  of an end `q`, and heights `Rₖ → ∞`, a subsequence of the translated readings
  `uₖ(φ'_q(z + (Rₖ, 0)))` converges in `C¹`, off the translates `Z + (0, n)` of a finite set `Z` of
  the strip with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder of `H'_q(t) dt` and `J_q(t)` of energy at
  most `E₀`, and every disc about a point of `Z` eventually carries energy at least `δ`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart`: when moreover
  the one-periodic orbits of `H'_q` are nondegenerate, the limit cylinder runs from an orbit `x₋`
  of `H'_q` at `s → -∞` to an orbit `x₊` at `s → ∞`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_exchangePerturbation`
  and `exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_exchangePerturbation`:
  the same along the input ends, in the end chart `φ_q` and for `H_q`, for solutions of the
  input-exchange family with parameters `0 ≤ cₖ ≤ 1`.

The output end of the input-exchange family, recentred at `cₖ`, is not treated here, nor are the
bubbles at the points of `Z` and the matching of the levels.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {q : Puncture} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The truncated height -/

/-- The truncation `(s, t) ↦ (ϑ(s), t)` of the height, for the smooth lower truncation
`ϑ = TauCeti.smoothLowerTruncation 1 2`, which is `1` on `(-∞, 1]` and the identity on `[2, ∞)`. -/
private noncomputable def heightTruncation (z : ℝ × ℝ) : ℝ × ℝ :=
  (smoothLowerTruncation 1 2 z.1, z.2)

/-- The truncation of the height is smooth. -/
private theorem contDiff_heightTruncation {n : ℕ∞} : ContDiff ℝ n heightTruncation :=
  ((contDiff_smoothLowerTruncation 1 2).comp contDiff_fst).prodMk contDiff_snd

/-- The truncation of the height fixes the points of height at least `2`. -/
private theorem heightTruncation_of_two_le {z : ℝ × ℝ} (hz : 2 ≤ z.1) : heightTruncation z = z :=
  Prod.ext (smoothLowerTruncation_of_right_le one_lt_two hz) rfl

/-- Beyond the height `2`, the truncation of the height is the identity near every point. -/
private theorem heightTruncation_eventuallyEq {z : ℝ × ℝ} (hz : 2 < z.1) :
    heightTruncation =ᶠ[𝓝 z] id := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with y hy
  exact heightTruncation_of_two_le hy.le

/-- The positive end chart sends every truncated point into `S`, at height at least `1`. -/
private theorem positiveEndChart_heightTruncation_mem (z : ℝ × ℝ) :
    positiveEndChart q (heightTruncation z) ∈ thricePuncturedSphereReal :=
  positiveEndChart_mem_thricePuncturedSphereReal
    (zero_lt_one.trans_le (le_smoothLowerTruncation one_le_two _))

omit [TopologicalSpace M] [CompactSpace M] in
/-- Translated beyond the height `2`, the truncated reading of a map is its reading near every
point. -/
private theorem comp_heightTruncation_add_eventuallyEq (u : ℝ × ℝ → M) {R : ℝ} {y : ℝ × ℝ}
    (hy : 2 < y.1 + R) :
    (fun w ↦ (u ∘ positiveEndChart q ∘ heightTruncation) (w + (R, 0))) =ᶠ[𝓝 y]
      fun w ↦ u (positiveEndChart q (w + (R, 0))) :=
  ((heightTruncation_eventuallyEq (z := y + (R, 0)) (by simpa using hy)).fun_comp
    (u ∘ positiveEndChart q)).comp_tendsto ((continuous_add_const ((R, 0) : ℝ × ℝ)).tendsto y)

omit [TopologicalSpace M] [CompactSpace M] in
/-- **Convergence passes from the truncated readings to the readings.** Let `Φ` read off from a map
on the cylinder a function whose value at a point depends only on the germ of the map there, such
as `f ↦ e ∘ f` or `f ↦ fderiv ℝ (g ∘ f)`. If `Rₙ → ∞` and `Φ` of the translated truncated readings
`(s, t) ↦ uₙ(φ'_q(ϑ(s + Rₙ), t))` converges locally uniformly on a set, then so does `Φ` of the
translated readings `w ↦ uₙ(φ'_q(w + (Rₙ, 0)))`, to the same limit: near every point the two
eventually agree. -/
private theorem tendstoLocallyUniformlyOn_of_comp_heightTruncation_add {β : Type*}
    [UniformSpace β] {Φ : (ℝ × ℝ → M) → ℝ × ℝ → β}
    (hΦ : ∀ ⦃f g : ℝ × ℝ → M⦄ ⦃y : ℝ × ℝ⦄, f =ᶠ[𝓝 y] g → Φ f y = Φ g y)
    {u : ℕ → ℝ × ℝ → M} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {v : ℝ × ℝ → β}
    {s : Set (ℝ × ℝ)}
    (h : TendstoLocallyUniformlyOn
      (fun n ↦ Φ fun w ↦ (u n ∘ positiveEndChart q ∘ heightTruncation) (w + (R n, 0))) v atTop s) :
    TendstoLocallyUniformlyOn (fun n ↦ Φ fun w ↦ u n (positiveEndChart q (w + (R n, 0)))) v atTop
      s := by
  rw [tendstoLocallyUniformlyOn_iff_filter] at h ⊢
  intro x hx
  -- Near `x`, once `R` is large, the two translated readings agree near every point of a fixed
  -- band about `x`.
  have hnear : ∀ᶠ p : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝 x,
      (fun w ↦ (u p.1 ∘ positiveEndChart q ∘ heightTruncation) (w + (R p.1, 0))) =ᶠ[𝓝 p.2]
        fun w ↦ u p.1 (positiveEndChart q (w + (R p.1, 0))) := by
    filter_upwards [(hR.eventually_gt_atTop (3 - x.1)).prod_mk
      (continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (sub_one_lt x.1) (lt_add_one x.1)))] with ⟨n, y⟩ ⟨hn, hy⟩
    exact comp_heightTruncation_add_eventuallyEq (u n) (by linarith [hy.1])
  exact (h x hx).congr ((hnear.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)).mono
    fun p hp ↦ hΦ hp)

/-! ### The end of one solution -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The end of a Floer solution with a cylindrical end solves the Floer equation of a
half-cylinder.** Let `K` be equal to `H_q(t) dt` beyond `T₀` on the end `q` of `S = ℂ ∖ {0, 1}`,
and let `u` be a `C¹` solution on `S` of the Floer equation of `K` for structures `J` which on the
end `q` beyond `T₀` are structures `J_q(t)` in the positive end chart `φ'_q`. Then its reading
`u ∘ φ'_q` solves the Floer equation of the cylindrical datum `H'_q(t) dt`, for the end Hamiltonian
`H'_q` in the positive end chart, and the structures `J_q(t)` beyond the height `max T₀ 2`. -/
private theorem floer_comp_positiveEndChart {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (z : ℝ × ℝ) (hz : max T₀ 2 ≤ z.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (u (positiveEndChart q z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) z).toLinearMap := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  have hS : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right T₀ 2])
  have hJz : J (positiveEndChart q z) = Jq z.2 := funext fun x ↦
    hJe z.1 z.2 x ((le_max_left T₀ 2).trans hz)
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    ((le_max_left T₀ 2).trans hz)
    ((hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).mdifferentiableAt
      one_ne_zero) (hfl _ hS)
  rwa [hJz] at h

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of an end of a Floer solution with a cylindrical end.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on the end `q` of `S = ℂ ∖ {0, 1}`, and let `u` be a `C¹` solution on `S`
of the Floer equation of `K` for structures `J` which on the end `q` beyond `T₀` are structures
`J_q(t)` in the positive end chart `φ'_q`, tamed by `ω`, with energy over `S` at most `E₀ ≥ 0`.
Then the energy density of its reading `u ∘ φ'_q`, for the datum `H'_q(t) dt`, is integrable over
the half-strip `[max T₀ 2 + 1, ∞) × [0, 1)`, with integral at most `E₀`. -/
private theorem integrableOn_and_setIntegral_le_comp_positiveEndChart (hω : ω.IsNondegenerate)
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀) :
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q)) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z ≤ E₀ := by
  set a := max T₀ 2
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  -- Beyond the height `a ≥ 2` the positive end chart maps into `S`.
  have hmem (z : ℝ × ℝ) (hz : a < z.1) : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right T₀ 2])
  -- The energy over the open half-band `(a, ∞) × (0, 1)` is at most that of `u`.
  have hΩ : IsOpen (Ioi a ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
  have hlin := (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q
    hKH hH hHd isOpen_thricePuncturedSphereReal (hu.mdifferentiableOn one_ne_zero)
    (le_max_left T₀ 2) hmem hΩ.measurableSet (t₀ := 0) (by rw [zero_add])).trans hE
  have hnn (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ Ioo (0 : ℝ) 1) :
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) z :=
    floerEnergyDensity_nonneg hω (hJqt _ _)
      (floer_comp_positiveEndChart hKH hH hHs hJe hu hfl z hz.1.le)
  -- The vector fields of the data `0` and `H_q(t) dt` are continuous.
  have hX₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun w : ℝ × ℝ ↦ positiveEndHamiltonian H q w.2) := by
    rw [zero_add]
    exact (contMDiff_uncurry_positiveEndHamiltonian hHs).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨hint, hle⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ subset_rfl
    (hu.comp (contDiff_positiveEndChart q 1).contMDiff.contMDiffOn fun z hz ↦ hmem z hz.1)
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₀).continuous.continuousOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₁).continuous.continuousOn
    hnn hE0 hlin
  -- The half-strip `[a + 1, ∞) × [0, 1)` lies in the half-band up to a null set.
  have hsub : Ici (a + 1) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ioi a ×ˢ Ioo (0 : ℝ) 1 := by
    have h : Ici (a + 1) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ioi a ×ˢ Ico (0 : ℝ) 1 :=
      Eventually.of_forall fun y (hy : y ∈ Ici (a + 1) ×ˢ Ico (0 : ℝ) 1) ↦
        ⟨mem_Ioi.2 (by linarith [mem_Ici.1 hy.1]), hy.2⟩
    exact h.trans (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico.symm).subset
  exact ⟨hint.mono_set_ae hsub,
    (setIntegral_mono_set hint ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ hnn))
      hsub).trans hle⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The truncated end of a Floer solution with a cylindrical end is a Floer half-cylinder.** Let
`K` be equal to `H_q(t) dt` beyond `T₀` on the end `q` of `S = ℂ ∖ {0, 1}`. Let `u` be a smooth
solution on `S` of the Floer equation of `K` for structures `J` which on the end `q` beyond `T₀` are
structures `J_q(t)` in the positive end chart `φ'_q`, tamed by `ω`, with energy over `S` at most
`E₀ ≥ 0`. Then its truncated reading `w(s, t) = u(φ'_q(ϑ(s), t))` is smooth on the whole cylinder,
of period one in `t`, equal to the reading `u ∘ φ'_q` at the points of height at least `2`, and
beyond the height `max T₀ 2 + 1` it solves the Floer equation of `H'_q(t) dt` and `J_q(t)`, with
integrable energy density over the half-strip beyond that height and integral at most `E₀`. These
are the hypotheses of the breaking of Floer half-cylinders. -/
private theorem halfCylinder_comp_heightTruncation (hω : ω.IsNondegenerate)
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hfl : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ positiveEndChart q ∘ heightTruncation) ∧
      (∀ s t, (u ∘ positiveEndChart q ∘ heightTruncation) (s, t + 1) =
        (u ∘ positiveEndChart q ∘ heightTruncation) (s, t)) ∧
      (∀ z : ℝ × ℝ, 2 ≤ z.1 →
        (u ∘ positiveEndChart q ∘ heightTruncation) z = u (positiveEndChart q z)) ∧
      (∀ z : ℝ × ℝ, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u ∘ positiveEndChart q ∘ heightTruncation) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q ∘ heightTruncation) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q ∘ heightTruncation)) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q ∘ heightTruncation) z ≤
          E₀ := by
  have hu1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  obtain ⟨hint, hle⟩ := integrableOn_and_setIntegral_le_comp_positiveEndChart hω hKH hH hHs hJqt
    hJe hu1 hfl hE0 hE
  -- Beyond the height `2` the truncated reading is the reading near every point.
  have hev (z : ℝ × ℝ) (hz : 2 < z.1) :
      u ∘ positiveEndChart q ∘ heightTruncation =ᶠ[𝓝 z] u ∘ positiveEndChart q :=
    (heightTruncation_eventuallyEq hz).fun_comp (u ∘ positiveEndChart q)
  have hlt (z : ℝ × ℝ) (hz : max T₀ 2 + 1 ≤ z.1) : 2 < z.1 := by linarith [le_max_right T₀ 2]
  -- So the energy densities of the two readings agree on the half-strip.
  have hρ : EqOn
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q ∘ heightTruncation))
      (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) := fun z hz ↦
    (ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hev z (hlt z hz.1))).symm
  have hs : MeasurableSet (Ici (max T₀ 2 + 1) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Ici.prod measurableSet_Ico
  refine ⟨fun z ↦ ?_, fun s t ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, hint.congr_fun hρ hs,
    (setIntegral_congr_fun hs hρ).symm.trans_le hle⟩
  · -- The truncated points lie in `S`, where `u` is smooth.
    exact ContMDiffAt.comp z (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (positiveEndChart_heightTruncation_mem z)))
      (((contDiff_positiveEndChart q _).comp contDiff_heightTruncation).contMDiff z)
  · simp only [comp_apply, heightTruncation, positiveEndChart_add_one]
  · simp only [comp_apply, heightTruncation_of_two_le hz]
  · have h := floer_comp_positiveEndChart hKH hH hHs hJe hu1 hfl z
      (by linarith [le_max_right T₀ 2])
    rw [← (hev z (hlt z hz)).eq_of_nhds] at h
    exact ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hev z (hlt z hz)) h

/-! ### Breaking along the ends -/

/-- **The translated ends of Floer solutions with cylindrical ends in a closed manifold converge in
`C¹` to a Floer cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a closed
manifold `M`, let `q` be an end of the pair of pants `S = ℂ ∖ {0, 1}`, read in its positive end
chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), and let `H_q` be `C³` and of period one, with end
Hamiltonian `H'_q(t) = ±H_q(±t)` in that chart (`TauCeti.Floer.positiveEndHamiltonian`). Let
`J_q(t)` be structures on the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the
charts of `M`, and let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth
maps on `S` solving the Floer equation of perturbations `Kₖ` there for structures `Jₖ`, where beyond
the height `T₀` of the end `q` the perturbations `Kₖ` are `H_q(t) dt` and the structures `Jₖ` are
`J_q(t)` in the positive end chart, and with energy over `S` at most `E₀ ≥ 0`. Let `Rₖ → ∞` be
heights. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, for the translated ends
`vₖ(z) = uₖ(φ'_q(z + (Rₖ, 0)))` and writing `G` for the complement of the translates `Z + (0, n)`
of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the datum
  `H'_q(t) dt`;
* `v` is `C¹` on `G`, and the translated ends converge to `v` on `G`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_q(t, v) (∂ₜv - X_{H'_q(t)}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart
    (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in Metric.ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J_q(t)` of the end `q`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun T₀ K u J R E₀ hKH hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The truncated readings are half-cylinders of these data beyond `max T₀ 2 + 1`.
  have hk (k : ℕ) := halfCylinder_comp_heightTruncation hω (hKH k) hH (hHs.of_le (by norm_num))
    hJqt (hJe k) (hu k) (hfl k) hE0 (hE k)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hvC1, hvper, hconv, hpt, hfd, hvfl, hvint, hvE⟩ :=
    h1 hR (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2.1) (fun k ↦ (hk k).2.2.2.2.2)
  have hRφ : Tendsto (fun n ↦ R (φ n)) atTop atTop := hR.comp hφ.tendsto_atTop
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, hvC1, hvper,
    tendstoLocallyUniformlyOn_of_comp_heightTruncation_add (Φ := fun f w ↦ e (f w))
      (fun _ _ _ hfg ↦ congrArg e hfg.eq_of_nhds) (u := fun n ↦ u (φ n)) hRφ hconv,
    fun z hz ↦ ?_, fun α ↦ tendstoLocallyUniformlyOn_of_comp_heightTruncation_add
      (Φ := fun f ↦ fderiv ℝ (extChartAt I α ∘ f)) (fun _ _ _ hfg ↦ (hfg.fun_comp _).fderiv_eq)
      (u := fun n ↦ u (φ n)) hRφ (hfd α), hvfl, hvint, hvE⟩
  · -- Once `R` is large, the energy densities of the two readings agree on the disc.
    filter_upwards [hconc z hz ε hε, hRφ.eventually_gt_atTop (2 + ε - z.1)] with n hn hRn
    refine hn.trans_eq (setIntegral_congr_fun measurableSet_ball fun y hy ↦
      ω.floerEnergyDensity_congr_of_eventuallyEq _ _
        (comp_heightTruncation_add_eventuallyEq (u (φ n)) ?_))
    rw [Metric.mem_ball, Prod.dist_eq] at hy
    have h1 : dist y.1 z.1 < ε := (le_max_left _ _).trans_lt hy
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1]
  · -- Once `R` is large, the truncated reading is the reading at `z`.
    refine (hpt z hz).congr' ((hRφ.eventually_gt_atTop (2 - z.1)).mono fun n hn ↦ ?_)
    exact (hk (φ n)).2.2.1 _ (by simp only [Prod.fst_add]; linarith)

/-- **The translated ends of Floer solutions with cylindrical ends in a closed manifold converge
to a Floer cylinder between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart`, let moreover
`H_q` be `C⁴`, the structures `J_q(t)` be `C³` in the charts of `M`, `e` have injective
differential into a finite-dimensional normed space, and let every one-periodic orbit of the end
Hamiltonian `H'_q` in the positive end chart be nondegenerate. There is a threshold `δ > 0` with the
following property. Let `uₖ` be smooth maps on `S` solving the Floer equation of perturbations `Kₖ`
there for structures `Jₖ`, where beyond the height `T₀` of the end `q` the perturbations `Kₖ` are
`H_q(t) dt` and the structures `Jₖ` are `J_q(t)` in the positive end chart, and with energy over
`S` at most `E₀ ≥ 0`. Let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z`
in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, writing
`G` for the complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G` and solves there the Floer equation of `H'_q(t) dt` and `J_q(t)`;
* along `φ` the translated ends `z ↦ uₖ(φ'_q(z + (Rₖ, 0)))` converge to `v` on `G`, locally
  uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with integral at most `E₀`;
* there are one-periodic orbits `x₋` and `x₊` of `H'_q` such that the loops `t ↦ v(s, t)` converge
  to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
              y).toLinearMap) ∧
        IntegrableOn
          (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J_q(t)` of the end `q`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ K u J R E₀ hKH hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The truncated readings are half-cylinders of these data beyond `max T₀ 2 + 1`.
  have hk (k : ℕ) := halfCylinder_comp_heightTruncation hω (hKH k) hH (hHs.of_le (by norm_num))
    hJqt (hJe k) (hu k) (hfl k) hE0 (hE k)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hxm, hxp⟩ :=
    h1 hR (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2.1) (fun k ↦ (hk k).2.2.2.2.2)
  exact ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper,
    tendstoLocallyUniformlyOn_of_comp_heightTruncation_add (Φ := fun f w ↦ e (f w))
      (fun _ _ _ hfg ↦ congrArg e hfg.eq_of_nhds) (u := fun n ↦ u (φ n))
      (hR.comp hφ.tendsto_atTop) hconv, hvfl, hvint, hvE, hxm, hxp⟩

/-! ### The input-exchange family -/

/-- **The translated input ends of solutions of the input-exchange family in a closed manifold
converge in `C¹` to a Floer cylinder of finite energy.** This is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart`, read in the
end chart of the input end `q`, for the perturbations
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ`, `0 ≤ cₖ ≤ 1`, which beyond the height `2` of the
input end `q` are `H_q(t) dt` whatever `cₖ`: the threshold `δ` depends only on the end data, not on
the parameters `cₖ`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_exchangePerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in Metric.ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H q w.2)
          (fun w ↦ u (φ n) (endChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y ≤
          E₀ := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`.
  rw [positiveEndChart_eq_endChart hq,
    positiveEndHamiltonian_of_endSign_eq_one H (endSign_eq_one hq)] at h
  exact ⟨δ, hδ, fun T₀ c u J R E₀ hc₀ hc₁ hJe ↦ h (T₀ := max T₀ 2)
    (K := fun k ↦ exchangePerturbation H (c k)) (fun k w x hw ↦
      exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
        ((le_max_right _ _).trans hw) x)
    fun k s t x hs ↦ hJe k s t x ((le_max_left _ _).trans hs)⟩

/-- **The translated input ends of solutions of the input-exchange family in a closed manifold
converge to a Floer cylinder between two orbits.** This is
`exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart`, read in the end
chart of the input end `q`, for the perturbations
`K_{cₖ} = TauCeti.Floer.exchangePerturbation H cₖ`, `0 ≤ cₖ ≤ 1`, which beyond the height `2` of the
input end `q` are `H_q(t) dt` whatever `cₖ`: the threshold `δ` depends only on the end data, not on
the parameters `cₖ`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_exchangePerturbation
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H q w.2) v y ≤
          E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  have hH' := positiveEndHamiltonian_of_endSign_eq_one H (endSign_eq_one hq)
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart
      hω hH hHs hJq hJqt hJqp he he_inj hde (by rwa [hH'])
  -- On the input end `q`, the positive end chart and Hamiltonian are `φ_q` and `H_q`.
  rw [positiveEndChart_eq_endChart hq, hH'] at h
  exact ⟨δ, hδ, fun T₀ c u J R E₀ hc₀ hc₁ hJe ↦ h (T₀ := max T₀ 2)
    (K := fun k ↦ exchangePerturbation H (c k)) (fun k w x hw ↦
      exchangePerturbation_eq_smul_endAngularForm (hc₀ k) (hc₁ k) hq
        ((le_max_right _ _).trans hw) x)
    fun k s t x hs ↦ hJe k s t x ((le_max_left _ _).trans hs)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip

/-!
# Floer half-cylinders in a closed weakly exact manifold break off without bubbling

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Let `H` be a Hamiltonian and `J_t` almost complex structures
tamed by `ω`, both of period one in time. Let `uₖ : ℝ × ℝ → M` be maps of period one in `t`, smooth
on an open half-cylinder `s > a`, solving the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`
on the half-cylinder `s ≥ b`, with Floer energy at most `E₀` over the half-strip
`[b, ∞) × [0, 1)`. These are the ends of the Floer domains of Hamiltonian Floer theory read in
cylindrical coordinates: the ends of continuation cylinders, of pairs of pants and of PSS planes.

Read at heights `Rₖ → ∞`, the translates `uₖ(· + (Rₖ, 0))` converge in general off finitely many
bubbling points, at each of which energy concentrates
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). In a weakly exact manifold energy concentration is
impossible: rescaling at a concentration point would produce a nonconstant pseudoholomorphic plane
of finite area, and such a plane has area zero (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact`).
The translates are Floer solutions on every disc once `Rₖ` is large, with energy over a disc of
radius `1/2` at most the energy over a band of width one, which is at most `E₀` by periodicity in
`t`. So no bubbling point remains, and the translates converge on the whole cylinder. This file
draws the consequences, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformly_comp_add_subseq_Ici_of_isWeaklyExact`). Along a subsequence,
  the translates converge in `C¹` on compact sets, on the whole cylinder, to a `C²` Floer cylinder
  of `H_t dt` and `J_t` of energy at most `E₀`.
* **Between two orbits**
  (`exists_mem_periodicSolutions_comp_add_subseq_Ici_of_isWeaklyExact`).
  When the one-periodic orbits of `H` are nondegenerate, the limit runs from an orbit `x₋` at
  `s → -∞` to an orbit `x₊` at `s → ∞`.

This is the bubble-free limit at the given heights `Rₖ`, a candidate level of a broken limit
along the end. Choosing heights that capture all the energy along the end, and assembling the
levels into a broken configuration, is not done here.
The same statement for Floer cylinders defined on the whole cylinder is, in the same namespace,
`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The energy over the disc of radius `1/2` about `z₀` of the translate `u(· + (c, 0))` of a map
`u` of period one in `t`, solving the Floer equation of `H_t dt` and `J_t` for `s ≥ b` with energy
at most `E₀` over `[b, ∞) × [0, 1)`, is at most `E₀` when the disc lies beyond `b - c`: the disc
lies in a band `[b - c, ∞) × [t₀, t₀ + 1)`, whose energy is that over `[b - c, ∞) × [0, 1)` by
periodicity in `t`. -/
private theorem setLIntegral_ball_floerEnergyDensity_comp_add_le (hω : ω.IsNondegenerate)
    (hHper : Periodic H 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {b c E₀ : ℝ}
    {u : ℝ × ℝ → M} (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
      (Ici b ×ˢ Ico 0 1))
    (hE : ∫ z in Ici b ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ E₀)
    {z₀ : ℝ × ℝ} (hz₀ : b ≤ z₀.1 - 1 / 2 + c) :
    ∫⁻ y in ball z₀ (1 / 2), ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0))) y) ≤ ENNReal.ofReal E₀ := by
  -- The translate is a Floer solution of energy at most `E₀` over the translated half-strip.
  have htr := ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
    (U := {z : ℝ × ℝ | b ≤ z.1}) (c := c) (fun z hz ↦ hfl z hz) hint hE
  have hpre : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' (Ici b ×ˢ Ico 0 1) = Ici (b - c) ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp
  set f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (c, 0)))
  set t₀ := z₀.2 - 1 / 2 with ht₀
  have hfper (s t : ℝ) : f (s, t + 1) = f (s, t) :=
    ω.floerEnergyDensity_add_one hHper (fun s t ↦ by simpa using hper (s + c) t) s t
  have hint₁ : IntegrableOn f (Ici (b - c) ×ˢ Ico t₀ (t₀ + 1)) :=
    (integrableOn_prod_Ico_iff_of_periodic (μ := volume) one_pos hfper t₀).2
      (by rw [← Measure.volume_eq_prod, ← hpre]; exact htr.2.1)
        |>.mono_measure (by rw [Measure.volume_eq_prod])
  have hdisc : ball z₀ (1 / 2) ⊆ Ici (b - c) ×ˢ Ico t₀ (t₀ + 1) := by
    intro y hy
    have hy' := mem_ball.1 hy
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy'
    refine ⟨mem_Ici.2 ?_, ?_, ?_⟩ <;>
      linarith [(abs_lt.1 hy'.1).1, (abs_lt.1 hy'.2).1, (abs_lt.1 hy'.2).2, ht₀]
  have hnn : 0 ≤ᵐ[volume.restrict (Ici (b - c) ×ˢ Ico t₀ (t₀ + 1))] f :=
    (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Ico)).2 (Eventually.of_forall
      fun y hy ↦ floerEnergyDensity_nonneg hω (hJt _ _) (htr.1 y (by
        simp only [mem_preimage, mem_ofPred_eq, Prod.fst_add]
        linarith [mem_Ici.1 hy.1])))
  calc ∫⁻ y in ball z₀ (1 / 2), ENNReal.ofReal (f y)
      ≤ ∫⁻ y in Ici (b - c) ×ˢ Ico t₀ (t₀ + 1), ENNReal.ofReal (f y) := lintegral_mono_set hdisc
    _ = ENNReal.ofReal (∫ y in Ici (b - c) ×ˢ Ico t₀ (t₀ + 1), f y) :=
        (ofReal_integral_eq_lintegral_ofReal hint₁ hnn).symm
    _ ≤ ENNReal.ofReal E₀ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Measure.volume_eq_prod, setIntegral_prod_Ico_eq_of_periodic one_pos measurableSet_Ici
          hfper t₀, ← Measure.volume_eq_prod, ← hpre]
        exact htr.2.2

/-- Along the translates `uₖ(· + (Rₖ, 0))`, `Rₖ → ∞`, of Floer half-cylinders in a closed weakly
exact manifold, solving the Floer equation of `H_t dt` and `J_t` for `s ≥ b` and smooth for
`s > a`, with energy at most `E₀` over `[b, ∞) × [0, 1)`, energy `δ > 0` concentrates at no point
`z₀`. Once `Rₖ` is large, the translates are Floer solutions on the disc of radius `1/2` about
`z₀`, with energy at most `E₀` there (`setLIntegral_ball_floerEnergyDensity_comp_add_le`), so
`not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact` applies. -/
private theorem not_forall_eventually_le_setIntegral_ball_comp_add_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {a b E₀ : ℝ} {u : ℕ → ℝ × ℝ → M}
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (Ici b ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀)
    (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ H w.2) (fun w ↦ u n (w + (R n, 0))) y := by
  intro hconc
  -- The structures `J_t` are uniformly tame, by periodicity in `t`, and the data are `C²` in the
  -- charts of `M`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJt t x) he
  have hreg (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH hJ α
  have hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry fun z : ℝ × ℝ ↦ H z.2) :=
    hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hsub (α : M) : ball z₀ (1 / 2) ×ˢ (extChartAt I α).target ⊆
      univ ×ˢ (extChartAt I α).target :=
    prod_mono (subset_univ _) subset_rfl
  -- From the index `N` on, the disc of radius `1/2` about `z₀` lies, after translation, beyond
  -- both `a` and `b`.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hR.eventually (eventually_ge_atTop (max a b - z₀.1 + 1)))
  have hRN (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hball (n : ℕ) {y : ℝ × ℝ} (hy : y ∈ ball z₀ (1 / 2)) : max a b < y.1 + R (n + N) := by
    have hy1 := (mem_ball.1 hy).trans_le' (le_max_left _ _)
    rw [Real.dist_eq] at hy1
    linarith [(abs_lt.1 hy1).1, hRN n]
  refine hω.not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact hW
    (U := ball z₀ (1 / 2)) (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2)
    (E₀ := E₀.toNNReal) isOpen_ball (fun α ↦ ((hreg α).1.of_le one_le_two).mono (hsub α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
    (fun α ↦ ((hreg α).2.of_le one_le_two).mono (hsub α)) (fun z _ ↦ hJt z.2)
    (fun z _ ↦ hJ₀ z.2) (fun _ _ _ ↦ ⟨c, hc, fun z _ x v ↦ hJc z.2 x (mem_univ x) v⟩)
    (fun D hD _ ↦ ?_) he he_inj (u := fun n w ↦ u (n + N) (w + (R (n + N), 0)))
    (fun n ↦ (hu (n + N)).comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      fun y hy ↦ ⟨(le_max_left a b).trans_lt (hball n hy), mem_univ _⟩)
    (fun n y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp)
      ((show (y + (R (n + N), 0)).2 = y.2 by simp) ▸ hfl (n + N) (y + (R (n + N), 0))
        (by simp only [Prod.fst_add]; linarith [hball n hy, le_max_right a b])))
    (fun n ↦ setLIntegral_ball_floerEnergyDensity_comp_add_le hω hHper hJt (hper (n + N))
      (hfl (n + N)) (hint (n + N)) (hE (n + N)) (by linarith [hRN n, le_max_right a b]))
    (mem_ball_self (by norm_num)) hδ fun r hr ↦ ?_
  · -- The Hamiltonian vector fields of `0` and of `H_t` are bounded through `e`.
    obtain ⟨L, hL⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD he
      fun _ _ _ ↦ hKt.contMDiffAt.of_le (by norm_num)
    exact ⟨max 0 L, fun z hz x ↦
      ⟨(norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e x).trans (le_max_left _ _),
        (hL z hz x).trans (le_max_right _ _)⟩⟩
  · -- The concentration at `z₀` along the translates passes to the tail from the index `N`.
    have hrball : ball z₀ r ∩ ball z₀ (1 / 2) = ball z₀ (min r (1 / 2)) := by
      ext y
      simp only [mem_inter_iff, mem_ball, lt_min_iff]
    rw [hrball]
    exact (tendsto_add_atTop_nat N).eventually (hconc _ (lt_min hr (by norm_num)))

/-- **The translates of Floer half-cylinders in a closed weakly exact manifold converge without
bubbling.** Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its
integral over every sphere vanishing (`TauCeti.IsWeaklyExact`). Let `H` be a `C³` Hamiltonian of
period one in time, and let `J_t` be almost complex structures on the tangent spaces of `M`, of
period one in `t`, tamed by `ω` and `C²` in the charts of `M`, with every frozen structure `J_t` a
smooth almost complex structure. Let `e : M → F` be an injective `C¹` map into a normed space, such
as the Whitney embedding. Let `uₖ : ℝ × ℝ → M` be maps of period one in `t`, smooth on an open
half-cylinder `s > a`, which solve the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the
half-cylinder `s ≥ b`, with integrable energy density over the half-strip `[b, ∞) × [0, 1)` and
energy at most `E₀` there, and let `Rₖ → ∞` be heights. Then there are a
subsequence `φ` and a map `v` such that, along `φ`, for the translates `vₖ(z) = uₖ(z + (Rₖ, 0))`,

* `v` is `C²` and of period one in `t`, and the translates converge to `v` on the whole cylinder,
  locally uniformly after applying `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0`, with integrable energy
  density over the strip `ℝ × [0, 1)` and energy at most `E₀` there. -/
theorem exists_tendstoLocallyUniformly_comp_add_subseq_Ici_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {a b E₀ : ℝ} {u : ℕ → ℝ × ℝ → M}
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (Ici b ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (z + (R (φ n), 0))) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
          fun w ↦ u (φ n) (w + (R (φ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω hH hHper hJ hJt hJper he he_inj
  -- The hypotheses still hold beyond `b' = max b (a + 1)`, which exceeds `a`.
  have hbb' : b ≤ max b (a + 1) := le_max_left _ _
  have hsub : Ici (max b (a + 1)) ×ˢ Ico (0 : ℝ) 1 ⊆ Ici b ×ˢ Ico 0 1 :=
    prod_mono (Ici_subset_Ici.2 hbb') subset_rfl
  have hnn (k : ℕ) : 0 ≤ᵐ[volume.restrict (Ici b ×ˢ Ico 0 1)]
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) :=
    (ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Ico)).2 (Eventually.of_forall
      fun z hz ↦ floerEnergyDensity_nonneg hω (hJt _ _) (hfl k z hz.1))
  obtain ⟨φ, Z, v, hφ, -, -, hconc, hv, hvper, hconv, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    h1 hR (lt_of_lt_of_le (lt_add_one a) (le_max_right b (a + 1))) hu hper
      (fun k z hz ↦ hfl k z (hbb'.trans hz)) (fun k ↦ (hint k).mono_set hsub)
      fun k ↦ (setIntegral_mono_set (hint k) (hnn k) (Eventually.of_forall hsub)).trans (hE k)
  -- Energy concentrates at every bubbling point, which a weakly exact manifold rules out.
  have hRφ := hR.comp hφ.tendsto_atTop
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦
    not_forall_eventually_le_setIntegral_ball_comp_add_of_isWeaklyExact hω hW hH hHper hJ hJt
      hJper hJ₀ he he_inj hRφ (fun k ↦ hu (φ k)) (fun k ↦ hper (φ k)) (fun k ↦ hfl (φ k))
      (fun k ↦ hint (φ k)) (fun k ↦ hE (φ k)) z hδ (hconc z hz)
  subst hZ
  have hG : {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))} = univ := by simp
  rw [hG] at hv hconv hpt hvfl
  simp only [hG, univ_inter] at hdconv
  have hvfl' := fun y ↦ hvfl y (mem_univ y)
  -- By elliptic regularity the `C¹` limit is `C²`.
  exact ⟨φ, v, hφ, contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical hω (n := 2) hH hJ
    (contMDiffOn_univ.1 hv) hvfl', hvper, tendstoLocallyUniformlyOn_univ.1 hconv,
    fun z ↦ hpt z (mem_univ z), hdconv, hvfl', hvint, hvE⟩

/-- **The translates of Floer half-cylinders in a closed weakly exact manifold converge to a Floer
cylinder between two orbits.** Under the hypotheses of
`exists_tendstoLocallyUniformly_comp_add_subseq_Ici_of_isWeaklyExact`, let moreover `H` be `C⁴`,
the structures `J_t` be `C³` in the charts of `M`, `e` have injective differential into a
finite-dimensional normed space, and let every one-periodic orbit of `H` be nondegenerate. Then the
subsequence `φ` and the limit `v` of that theorem can be chosen so that, besides its conclusions,
the loops `t ↦ v(s, t)` converge uniformly after applying `e`, and pointwise in `M`, to a
one-periodic orbit `x₋` of `H` as `s → -∞` and to a one-periodic orbit `x₊` of `H` as `s → ∞`. -/
theorem exists_mem_periodicSolutions_comp_add_subseq_Ici_of_isWeaklyExact
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {a b E₀ : ℝ} {u : ℕ → ℝ × ℝ → M} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (Ici b ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (z + (R (φ n), 0))) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
          fun w ↦ u (φ n) (w + (R (φ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ≤ E₀ ∧
      (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
      ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨φ, v, hφ, hv, hvper, hconv, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    exists_tendstoLocallyUniformly_comp_add_subseq_Ici_of_isWeaklyExact hω hW
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJper hJ₀ he he_inj
      hR hu hper hfl hint hE
  -- The limit is a Floer cylinder of finite energy, so it has orbits at its ends. The structures
  -- `J_t` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJt t x) he
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      hH hJ α).1
  have hv' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))} :=
    (hv.of_le one_le_two).contMDiffOn
  have hvfl' (y : ℝ × ℝ) (_ : y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))}) :=
    hvfl y
  exact ⟨φ, v, hφ, hv, hvper, hconv, hpt, hdconv, hvfl, hvint, hvE,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates hH hHper hJ'
      he he_inj hde hc (fun t x ↦ hJc t x (mem_univ x)) hnd hv' hvper hvfl' hvint,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates hH hHper hJ'
      he he_inj hde hc (fun t x ↦ hJc t x (mem_univ x)) hnd hv' hvper hvfl' hvint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

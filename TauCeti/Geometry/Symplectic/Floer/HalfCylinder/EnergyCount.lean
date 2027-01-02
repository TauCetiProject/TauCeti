/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Level
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# No energy is lost along the end of Floer half-cylinders in a weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold, let `H` be a Hamiltonian and `J_t` almost complex structures
tamed by `ω`. Let `u_k : ℝ × ℝ → M` be maps of period one in `t`, `C²` on the half-cylinder
`s > a`, which solve the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` beyond a height `b`.
These are the ends of the Floer domains of Hamiltonian Floer theory read in end coordinates, such as
the readings `u ∘ φ'_q` of a Floer pair of pants in the positive end chart of its end `q`
(`TauCeti.SmoothTwoForm.contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart`).

Along a subsequence such ends converge, on the half-cylinder, to a limit `v`, and at heights
`R_k → ∞` their translates converge to a level `g`, a Floer cylinder. The matching conditions that
join the limit and the levels at orbits
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`) take as hypotheses that
no energy is lost along the necks between them and beyond the last level. This file derives these
energy statements from the action `A_H` of contractible loops (`TauCeti.contractibleLoopAction`),
as `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EnergyCount` does for Floer cylinders.
All results are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **The energy of an end is the drop of the action.** Over a rectangle `[c, d] × [0, 1]` beyond
  the height `b`, the energy of `u` is `A_H(u(c, ·)) - A_H(u(d, ·))`
  (`setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub_of_contMDiffOn`), and
  over `[c, ∞) × [0, 1]` it is `A_H(u(c, ·)) - L` when the actions tend to `L` along the end
  (`setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction_of_contMDiffOn`).
  The first is the identity for Floer cylinders
  (`IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub` in
  `TauCeti.SmoothTwoForm`), applied to the reparametrization `u(θ(s), t)` by a smooth `θ` with
  values in `(a, ∞)` which is the identity beyond a level below `c`: a map on the whole cylinder
  which agrees with `u` near the rectangle
  (`TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod`). The second follows from the
  first on the rectangles `[c, c + n] × [0, 1]`, which exhaust the half-strip.
* **Actions of converging loops.** If maps converge in `C¹` on an open set containing the loops at
  a height `s`, in the form given by the compactness theorems, the actions of their loops at `s`
  converge (`exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn`, in the
  namespace `TauCeti.SmoothTwoForm`). Applied to the limit `v` on the half-cylinder and to the
  translates at the heights of a level
  (`exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn`, in the same namespace),
  this controls the actions at both ends of a neck.
* **No energy is lost along a neck whose action gap closes.** Let the `u_k` converge to `v` on the
  half-cylinder and their translates at heights `R_k → ∞` to a level `g`. If the actions of the
  loops of `v` tend to `a'` along the end, those of `g` tend to `a''` as `s → -∞`, and
  `a' ≤ a''`, then for every `δ > 0` there is `ρ` such that the energy of `u_k` over
  `(ρ, R_k - ρ) × [0, 1]` is eventually less than `δ`
  (`forall_exists_eventually_lintegral_floerEnergyDensity_Ioo_lt_of_tendstoLocallyUniformlyOn`):
  it is `A_H(u_k(ρ, ·)) - A_H(u_k(R_k - ρ, ·))`, which tends to `A_H(v(ρ, ·)) - A_H(g(-ρ, ·))` and
  then to `a' - a'' ≤ 0`. The same holds between two levels at heights `σ_k` and `σ'_k` with
  `σ'_k - σ_k → ∞` (`forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_contMDiffOn`).
* **No energy is lost beyond a level, or along the whole end, whose action reaches that of the
  ends.** If the actions of every `u_k` tend to `a₁` along the end, and those of the level `g` tend
  to at most `a₁` as `s → ∞`, no energy is lost over `(R_k + ρ, ∞) × [0, 1]`
  (`forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_add_lt_of_contMDiffOn`); if those of
  the limit `v` tend to at most `a₁` along the end, none is lost over `(ρ, ∞) × [0, 1]`
  (`forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_tendstoLocallyUniformlyOn`).

For the readings `u_k ∘ φ'_q` of Floer pairs of pants, with the end Hamiltonian
`TauCeti.Floer.positiveEndHamiltonian H q`, the conclusions of the neck, beyond-the-level and
whole-end statements are the energy hypotheses of the matching conditions at the end `q`, and that
of the statement between two levels is the energy hypothesis of the matching of consecutive levels
(`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`). The choice of the heights at
which the actions satisfy the inequalities, and the assembly of the levels into a broken limit, are
not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the energy identity and the energy of the necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The energy of an end -/

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer half-cylinder over a rectangle is the drop of the action.** Let `ω` be
a nondegenerate weakly exact two-form on a finite-dimensional manifold, `H` a `C¹` Hamiltonian and
`J_t` almost complex structures tamed by `ω`. Let `u` be a map of period one in `t`, `C²` on the
half-cylinder `s > a`, one loop of which beyond `a` has a cap, solving the Floer equation of
`H_t dt` and `J_t` on `[c, d] × [0, 1]` for `a < c ≤ d`. Then the energy of `u` over
`[c, d] × [0, 1]` is `A_H(u(c, ·)) - A_H(u(d, ·))`. -/
theorem setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub_of_contMDiffOn
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ)) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hcap : ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u (s₀, t)) {c d : ℝ} (hac : a < c) (hcd : c ≤ d)
    (hfl : ∀ z ∈ Icc c d ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) :
    ∫⁻ z in Icc c d ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((contractibleLoopAction ω.val H fun t ↦ u (c, t)) -
        contractibleLoopAction ω.val H fun t ↦ u (d, t)) := by
  obtain ⟨m, ham, hmc⟩ := exists_between hac
  obtain ⟨u', hu', hper', h⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod ham hu hper
  have hgerm {z : ℝ × ℝ} (hz : c ≤ z.1) : u' =ᶠ[𝓝 z] u :=
    eventuallyEq_nhds_of_forall_lt_fst h (hmc.trans_le hz)
  have hloop {r : ℝ} (hr : c ≤ r) : (fun t ↦ u' (r, t)) = fun t ↦ u (r, t) :=
    funext fun t ↦ h (r, t) (hmc.trans_le hr)
  obtain ⟨w, hw⟩ := exists_isCap_of_contMDiffOn hu hper hcap (hac.trans_le hcd)
  -- The identity for the smoothed map, which agrees with `u` near the rectangle.
  have key := hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu'
    (fun z ↦ hper' z.1 z.2) hcd (v := w) (by rwa [hloop hcd]) (fun z ↦ J z.2 (u' z))
    (fun _ _ ↦ hJt _ _) fun z hz ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1
      (ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (J := J z.2) (hgerm hz.1.1)
        (hfl z hz))
  rw [hloop le_rfl, hloop hcd] at key
  rw [← key]
  exact setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ by
    rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hgerm hz.1.1)]

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer half-cylinder beyond a height is the drop of the action.** Under the
hypotheses of
`setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub_of_contMDiffOn`, with the
Floer equation on `[c, ∞) × [0, 1]`, if the actions of the loops `u(s, ·)` tend to `L` as `s → ∞`,
then the energy of `u` over `[c, ∞) × [0, 1]` is `A_H(u(c, ·)) - L`. -/
theorem setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction_of_contMDiffOn
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ)) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hcap : ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u (s₀, t)) {c : ℝ} (hac : a < c)
    (hfl : ∀ z ∈ Ici c ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) {L : ℝ}
    (hL : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L)) :
    ∫⁻ z in Ici c ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal ((contractibleLoopAction ω.val H fun t ↦ u (c, t)) - L) := by
  set A : ℝ → ℝ := fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)
  -- On each rectangle `[c, c + n] × [0, 1]` the energy is the drop of the action; these
  -- rectangles exhaust the half-strip.
  have hE (n : ℕ) : ∫⁻ z in Icc c (c + n) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (-A (c + n) - -A c) := by
    rw [neg_sub_neg]
    exact setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub_of_contMDiffOn hω
      hωe hH hJt hu hper hcap hac (le_add_of_nonneg_right n.cast_nonneg)
      fun z hz ↦ hfl z ⟨hz.1.1, hz.2⟩
  rw [setLIntegral_Ici_prod_eq_ofReal_of_tendsto (.of_forall hE) hL.neg, sub_neg_eq_add,
    neg_add_eq_sub]

omit [I.Boundaryless] [T2Space M] in
/-- The energy of a Floer half-cylinder over a window `(c, d) × [0, 1]` beyond the heights `a` and
`b` is less than `δ` when the action drops by less than `δ` across it. -/
private theorem lintegral_floerEnergyDensity_Ioo_lt_of_contractibleLoopAction_sub_lt
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {u : ℝ × ℝ → M} {a b : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ)) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z : ℝ × ℝ, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u (s₀, t)) {c d δ : ℝ} (hac : a < c) (hbc : b ≤ c)
    (hcd : c ≤ d) (hδ : 0 < δ)
    (h : (contractibleLoopAction ω.val H fun t ↦ u (c, t)) -
      (contractibleLoopAction ω.val H fun t ↦ u (d, t)) < δ) :
    ∫⁻ z in Ioo c d ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
        ENNReal.ofReal δ := by
  calc _ ≤ ∫⁻ z in Icc c d ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) :=
        lintegral_mono_set (prod_mono Ioo_subset_Icc_self le_rfl)
    _ = _ :=
        hω.setLIntegral_Icc_prod_floerEnergyDensity_eq_contractibleLoopAction_sub_of_contMDiffOn
          hωe hH hJt hu hper hcap hac hcd fun z hz ↦ hfl z (hbc.trans hz.1.1)
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).2 h

omit [I.Boundaryless] [T2Space M] in
/-- The energy of a Floer half-cylinder over `(c, ∞) × [0, 1]` beyond the heights `a` and `b` is
less than `δ` when the action drops by less than `δ` from `c` to its limit `L` as `s → ∞`. -/
private theorem lintegral_floerEnergyDensity_Ioi_lt_of_contractibleLoopAction_sub_lt
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {u : ℝ × ℝ → M} {a b : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ)) (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z : ℝ × ℝ, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hcap : ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u (s₀, t)) {L : ℝ}
    (hL : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop (𝓝 L))
    {c δ : ℝ} (hac : a < c) (hbc : b ≤ c) (hδ : 0 < δ)
    (h : (contractibleLoopAction ω.val H fun t ↦ u (c, t)) - L < δ) :
    ∫⁻ z in Ioi c ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
        ENNReal.ofReal δ := by
  calc _ ≤ ∫⁻ z in Ici c ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) :=
        lintegral_mono_set (prod_mono Ioi_subset_Ici_self le_rfl)
    _ = _ :=
        hω.setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_contractibleLoopAction_of_contMDiffOn
          hωe hH hJt hu hper hcap hac (fun z hz ↦ hfl z (hbc.trans hz.1)) hL
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).2 h

/-! ### Actions of converging loops -/

section Actions

variable [CompactSpace M] {F : Type*} [UniformSpace F] [T2Space F] {e : M → F}

/-- **Actions of loops of converging half-cylinders.** Let maps `u_k`, `C²` on the half-cylinder
`s > a` and of period one in `t`, with a capped loop beyond `a`, converge on the half-cylinder to a
map `v`, `C²` there and of period one in `t`, in the form of
`exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn`. Then for every
`r > a` the actions of the loops `u_k(r, ·)` tend to the action of the loop `v(r, ·)`. -/
private theorem tendsto_contractibleLoopAction_of_contMDiffOn (hωe : IsWeaklyExact ω.val)
    (hH : Continuous (uncurry H)) (he : Continuous e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {a : ℝ} (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hcap : ∀ k, ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u k (s₀, t)) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 v (Ioi a ×ˢ univ)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ v) atTop (Ioi a ×ˢ univ))
    (hvd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ioi a ×ˢ univ) ∩ v ⁻¹' (extChartAt I α).source))
    {r : ℝ} (hr : a < r) :
    Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (r, t)) atTop
      (𝓝 (contractibleLoopAction ω.val H fun t ↦ v (r, t))) :=
  (exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn hωe hH he he_inj
    (isOpen_Ioi.prod isOpen_univ) (fun t ↦ ⟨hr, mem_univ t⟩) (.of_forall hu) (fun k t ↦ hper k r t)
    (.of_forall fun k ↦ exists_isCap_of_contMDiffOn (hu k) (hper k) (hcap k) hr) hv
    (fun t ↦ hvper r t) hvconv hvd).2

/-! ### No energy is lost along the end -/

/-- **No energy is lost along the neck between the limit of the ends and a level.** Let `ω` be a
nondegenerate weakly exact two-form on a closed manifold `M`, `H` a `C¹` Hamiltonian and `J_t`
almost complex structures tamed by `ω`. Let `u_k` be maps of period one in `t`, `C²` on the
half-cylinder `s > a`, with a capped loop beyond `a`, solving the Floer equation of `H_t dt` and
`J_t` beyond the height `b`. Suppose that the `u_k` converge on the half-cylinder to a map `v`,
`C²` there and of period one in `t`, and that their translates `u_k(· + R_k, ·)`, for heights
`R_k → ∞`, converge on the whole cylinder to a `C²` map `g` of period one in `t`, both in the form
given by the compactness theorems: locally uniformly after an injective continuous map `e` into a
Hausdorff uniform space, with their derivatives converging locally uniformly in every extended
chart. If the actions of the loops of `v` tend to `a'` as `s → ∞`, those of `g` tend to `a''` as
`s → -∞`, and `a' ≤ a''`, then no energy is lost along the neck: for every `δ > 0` there is `ρ`
such that the energy of `u_k` over `(ρ, R_k - ρ) × [0, 1]` is less than `δ` for all large `k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_Ioo_lt_of_tendstoLocallyUniformlyOn
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a b : ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k (z : ℝ × ℝ), b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u k (s₀, t)) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 v (Ioi a ×ˢ univ)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ v) atTop (Ioi a ×ˢ univ))
    (hvd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ioi a ×ˢ univ) ∩ v ⁻¹' (extChartAt I α).source))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (R k, 0))) (e ∘ g) atTop)
    (hgd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (R k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    {a' a'' : ℝ}
    (ha' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ v (s, t)) atTop (𝓝 a'))
    (ha'' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atBot (𝓝 a''))
    (haa : a' ≤ a'') :
    ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  -- The energy over the window is the drop `A_H(u_k(ρ, ·)) - A_H(u_k(R_k - ρ, ·))` of the
  -- action, which tends to `A_H(v(ρ, ·)) - A_H(g(-ρ, ·))` as `k → ∞`, and then to `a' - a'' ≤ 0`
  -- as `ρ → ∞`.
  intro δ hδ
  -- A height `ρ`, beyond `a` and `b`, at which `v` and `g` are within `δ / 2` of the limits of
  -- their actions.
  obtain ⟨ρ, ⟨hρv, hρg⟩, hρb, hρa⟩ := (((ha'.eventually
    (gt_mem_nhds (show a' < a' + δ / 2 by linarith))).and
      ((ha''.comp tendsto_neg_atTop_atBot).eventually
        (lt_mem_nhds (show a'' - δ / 2 < a'' by linarith)))).and
    ((eventually_ge_atTop b).and (eventually_gt_atTop a))).exists
  refine ⟨ρ, ?_⟩
  have h₁ := tendsto_contractibleLoopAction_of_contMDiffOn hωe hH.continuous he he_inj hu hper hcap
    hv hvper hvconv hvd hρa
  have h₂ := (exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn hωe
    hH.continuous he he_inj hu hper hcap hR hg hgper hgconv hgd (-ρ)).2
  have hlt : (contractibleLoopAction ω.val H fun t ↦ v (ρ, t)) -
      (contractibleLoopAction ω.val H fun t ↦ g (-ρ, t)) < δ := by
    simp only [comp_apply] at hρg
    linarith
  filter_upwards [(h₁.sub h₂).eventually (gt_mem_nhds hlt), hR.eventually_ge_atTop (2 * ρ)]
    with k hk hkR
  rw [sub_eq_add_neg]
  exact lintegral_floerEnergyDensity_Ioo_lt_of_contractibleLoopAction_sub_lt hω hωe hH hJt (hu k)
    (hper k) (hfl k) (hcap k) hρa hρb (by linarith) hδ hk

/-- **No energy is lost along the neck between two levels of the ends.** Under the hypotheses of
`forall_exists_eventually_lintegral_floerEnergyDensity_Ioo_lt_of_tendstoLocallyUniformlyOn` on the
maps `u_k`, let `σ_k → ∞` and `σ'_k - σ_k → ∞`, and suppose that the translates `u_k(· + σ_k, ·)`
and `u_k(· + σ'_k, ·)` converge to `C²` maps `g` and `g'` of period one in `t`, in the form given by
the compactness theorems. If the actions of the loops of `g` tend to `a'` as `s → ∞`, those of `g'`
tend to `a''` as `s → -∞`, and `a' ≤ a''`, then no energy is lost along the neck: for every
`δ > 0` there is `ρ` such that the energy of `u_k` over `(σ_k + ρ, σ'_k - ρ) × [0, 1]` is less than
`δ` for all large `k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_lt_of_contMDiffOn
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a b : ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k (z : ℝ × ℝ), b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u k (s₀, t)) {σ σ' : ℕ → ℝ}
    (hσ₀ : Tendsto σ atTop atTop) (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    {g g' : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g') (hg'per : ∀ s t, g' (s, t + 1) = g' (s, t))
    (hconv' : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ' k, 0))) (e ∘ g') atTop)
    (hd' : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ' k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g')) atTop (g' ⁻¹' (extChartAt I α).source))
    {a' a'' : ℝ}
    (ha' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 a'))
    (ha'' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g' (s, t)) atBot (𝓝 a''))
    (haa : a' ≤ a'') :
    ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + ρ) (σ' k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  -- The energy over the window is the drop `A_H(u_k(σ_k + ρ, ·)) - A_H(u_k(σ'_k - ρ, ·))` of the
  -- action, which tends to `A_H(g(ρ, ·)) - A_H(g'(-ρ, ·))` as `k → ∞`, and then to `a' - a'' ≤ 0`
  -- as `ρ → ∞`.
  intro δ hδ
  -- A margin `ρ` at which the levels are within `δ / 2` of the limits of their actions.
  obtain ⟨ρ, hρ, hρ'⟩ := ((ha'.eventually (gt_mem_nhds (show a' < a' + δ / 2 by linarith))).and
    ((ha''.comp tendsto_neg_atTop_atBot).eventually
      (lt_mem_nhds (show a'' - δ / 2 < a'' by linarith)))).exists
  refine ⟨ρ, ?_⟩
  have h₁ := (exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn hωe
    hH.continuous he he_inj hu hper hcap hσ₀ hg hgper hconv hd ρ).2
  have hσ'₀ : Tendsto σ' atTop atTop := by
    simpa using hσ₀.atTop_add_atTop hσ
  have h₂ := (exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn hωe
    hH.continuous he he_inj hu hper hcap hσ'₀ hg' hg'per hconv' hd' (-ρ)).2
  have hlt : (contractibleLoopAction ω.val H fun t ↦ g (ρ, t)) -
      (contractibleLoopAction ω.val H fun t ↦ g' (-ρ, t)) < δ := by
    simp only [comp_apply] at hρ'
    linarith
  filter_upwards [(h₁.sub h₂).eventually (gt_mem_nhds hlt), hσ.eventually_ge_atTop (2 * ρ),
    hσ₀.eventually (eventually_gt_atTop (max a b - ρ))] with k hk hkσ hkσ₀
  have hab : max a b < σ k + ρ := by linarith
  rw [sub_eq_add_neg (σ' k)]
  exact lintegral_floerEnergyDensity_Ioo_lt_of_contractibleLoopAction_sub_lt hω hωe hH hJt (hu k)
    (hper k) (hfl k) (hcap k) ((le_max_left _ _).trans_lt hab)
    ((le_max_right _ _).trans hab.le) (by linarith) hδ hk

/-- **No energy is lost beyond a level whose end action is that of the ends.** Under the hypotheses
of `forall_exists_eventually_lintegral_floerEnergyDensity_Ioo_lt_of_tendstoLocallyUniformlyOn` on
the maps `u_k`, suppose that the actions of the loops of every `u_k` tend to `a₁` as `s → ∞`, and
that the translates `u_k(· + R_k, ·)`, for heights `R_k → ∞`, converge to a `C²` map `g` of period
one in `t` in the form given by the compactness theorems. If the actions of the loops of `g` tend to
`a'` as `s → ∞` and `a' ≤ a₁`, then no energy is lost beyond the level: for every `δ > 0` there is
`ρ` such that the energy of `u_k` over `(R_k + ρ, ∞) × [0, 1]` is less than `δ` for all large
`k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_add_lt_of_contMDiffOn
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a b : ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k (z : ℝ × ℝ), b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u k (s₀, t)) {a₁ : ℝ}
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (R k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (R k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    {a' : ℝ} (ha' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 a'))
    (ha'₁ : a' ≤ a₁) :
    ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  -- The energy above `R_k + ρ` is `A_H(u_k(R_k + ρ, ·)) - a₁`, which tends to
  -- `A_H(g(ρ, ·)) - a₁` as `k → ∞`, and then to `a' - a₁ ≤ 0` as `ρ → ∞`.
  intro δ hδ
  -- A margin `ρ` at which the level is within `δ` of the limit of its action.
  obtain ⟨ρ, hρ⟩ := (ha'.eventually (gt_mem_nhds (show a' < a₁ + δ by linarith))).exists
  refine ⟨ρ, ?_⟩
  have h₁ := (exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn hωe
    hH.continuous he he_inj hu hper hcap hR hg hgper hconv hd ρ).2
  filter_upwards [h₁.eventually (gt_mem_nhds hρ),
    hR.eventually (eventually_gt_atTop (max a b - ρ))] with k hk hkR
  have hab : max a b < R k + ρ := by linarith
  exact lintegral_floerEnergyDensity_Ioi_lt_of_contractibleLoopAction_sub_lt hω hωe hH hJt (hu k)
    (hper k) (hfl k) (hcap k) (hu₁ k) ((le_max_left _ _).trans_lt hab)
    ((le_max_right _ _).trans hab.le) hδ (by linarith)

/-- **No energy is lost along the end when the limit keeps the end action.** Under the hypotheses
of `forall_exists_eventually_lintegral_floerEnergyDensity_Ioo_lt_of_tendstoLocallyUniformlyOn` on
the maps `u_k` and their limit `v` on the half-cylinder, suppose that the actions of the loops of
every `u_k` tend to `a₁` as `s → ∞`. If the actions of the loops of `v` tend to `a'` as `s → ∞` and
`a' ≤ a₁`, then no energy is lost along the end: for every `δ > 0` there is `ρ` such that the
energy of `u_k` over `(ρ, ∞) × [0, 1]` is less than `δ` for all large `k`. -/
theorem forall_exists_eventually_lintegral_floerEnergyDensity_Ioi_lt_of_tendstoLocallyUniformlyOn
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a b : ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k (z : ℝ × ℝ), b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u k (s₀, t)) {a₁ : ℝ}
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 v (Ioi a ×ˢ univ))
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ v) atTop (Ioi a ×ˢ univ))
    (hvd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ioi a ×ˢ univ) ∩ v ⁻¹' (extChartAt I α).source))
    {a' : ℝ} (ha' : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ v (s, t)) atTop (𝓝 a'))
    (ha'₁ : a' ≤ a₁) :
    ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z) <
        ENNReal.ofReal δ := by
  -- The energy above `ρ` is `A_H(u_k(ρ, ·)) - a₁`, which tends to `A_H(v(ρ, ·)) - a₁` as
  -- `k → ∞`, and then to `a' - a₁ ≤ 0` as `ρ → ∞`.
  intro δ hδ
  -- A height `ρ`, beyond `a` and `b`, at which `v` is within `δ` of the limit of its action.
  obtain ⟨ρ, hρ, hρb, hρa⟩ := ((ha'.eventually (gt_mem_nhds (show a' < a₁ + δ by linarith))).and
    ((eventually_ge_atTop b).and (eventually_gt_atTop a))).exists
  refine ⟨ρ, ?_⟩
  have h₁ := tendsto_contractibleLoopAction_of_contMDiffOn hωe hH.continuous he he_inj hu hper hcap
    hv hvper hvconv hvd hρa
  filter_upwards [h₁.eventually (gt_mem_nhds hρ)] with k hk
  exact lintegral_floerEnergyDensity_Ioi_lt_of_contractibleLoopAction_sub_lt hω hωe hH hJt (hu k)
    (hper k) (hfl k) (hcap k) (hu₁ k) hρa hρb hδ (by linarith)

end Actions

end TauCeti.SmoothTwoForm.IsNondegenerate

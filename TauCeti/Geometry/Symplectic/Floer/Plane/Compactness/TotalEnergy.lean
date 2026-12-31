/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.TotalEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Order.Filter.AtTopBot.Cluster

/-!
# The total energy of a broken Floer plane

Floer planes `uₙ` in a closed manifold `M`, for data which are cylindrical on the end, converge
along a subsequence to a broken configuration: a solution `v` on the plane, a chain of Floer
cylinders `w i` along the end, seen from heights `σ i n → ∞` which drift apart, and sphere bubbles
at finitely many points `z` of all these pieces, which carry masses, the energies of the `uₙ` lost
there. All the pieces together carry at most the energy of the `uₙ`:

`∫ ρ(v) + ∑ m z + ∑ i, (∫_{ℝ × [0, 1)} ρ(w i) + ∑ μ i z) ≤ liminf ∫ ρ(uₙ)`.

The statement assumes only pointwise convergence to the pieces and the limits defining the masses
(`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_integral_floerEnergyDensity_of_levels`). The
perturbation is that of the positive PSS plane outside a disc and arbitrary on it.

The plane is the sphere without input ends, and the end of the positive plane is its output end
shifted by `log 2 / (2π)` (`TauCeti.Floer.PSSPlane.cylindricalEndLift_negative_eq_inf_add`). So this
is a case of the total energy bound on spheres with moving input ends
(`eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels` in the same namespace, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.TotalEnergy`).

The opposite inequality, that no energy is lost on the necks between the pieces, is not treated
here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6 and 5.3, on the energy of the limits of
  `J`-holomorphic curves and their bubbles.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart realChart_apply)
open scoped Manifold

namespace TauCeti

open Floer in
/-- **The end of the positive plane is the output end of the pair of pants, shifted**, in positive
end coordinates: the positive end chart `(s, t) ↦ 2 exp (2π (s + i t))` at `∞` is the end lift of
the positive plane shifted by `log 2 / (2π)`. -/
private theorem Floer.PSSPlane.positiveEndChart_inf_eq_realChart_positive (ζ : ℝ × ℝ) :
    positiveEndChart .inf ζ =
      realChart positive.cylindricalEndLift (ζ + (Real.log 2 / (2 * Real.pi), 0)) := by
  have h := cylindricalEndLift_negative_eq_inf_add
    (-equivRealProdCLM.symm (ζ + (Real.log 2 / (2 * Real.pi), 0)))
  rw [cylindricalEndLift_negative, neg_neg] at h
  rw [positiveEndChart_eq_realChart, realChart_apply, realChart_apply, h]
  generalize Real.log 2 / (2 * Real.pi) = L
  congr 2
  apply Complex.ext <;> simp

namespace SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

/-- **The pieces of a broken plane carry at most the energy of the planes, all together.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, and let `K`, `J` be Floer data on the plane,
`C²` in the charts of `M` and tamed by `ω`. Outside the disc of radius `exp (2πT)`, `T ≥ 2`, let `K`
be the perturbation of the positive plane for a `C³` Hamiltonian `H` of period one, and let `J` be
`J_∞(t)` at the image `ℓ(s, t)`, `s ≥ T`, under the end lift. Let `uₙ` be smooth solutions on the
plane, of integrable energy density, and let `e : M → F` be an injective `C¹` map. Suppose that

* `uₙ → v` pointwise off a finite set `Z`, with `v` of finite energy, and the points `z ∈ Z` carry
  masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)` converge to
  `m z` plus the energy of `v`;
* there are finitely many heights `σ i n → ∞`, which drift apart, and maps `w i` of period one in
  `t` and finite energy over a period, to which the translated ends `z ↦ uₙ(ℓ(z + (σ i n, 0)))`
  converge pointwise off the translates of a finite set `Z' i ⊆ ℝ × [0, 1)`, whose points `z` carry
  masses `μ i z` in the same sense.

Then `∫ ρ(v) + ∑ m z + ∑ i, (∫_{ℝ × [0, 1)} ρ(w i) + ∑ μ i z)` is at most the lower limit of the
energies of the `uₙ`: every smaller `a` is eventually less than `∫ ρ(uₙ)`. -/
theorem eventually_lt_integral_floerEnergyDensity_of_levels
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T : ℝ} (hT : 2 ≤ T)
    (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ → K w = positive.perturbation H w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ v α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x v) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ s t x, T ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n))
    (hfl : ∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) z).toLinearMap)
    (hint : ∀ n, Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n)))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∉ Z, Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hintv : Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v))
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y)))
    {k : ℕ} {σ : Fin k → ℕ → ℝ} (hσ : ∀ i, Tendsto (σ i) atTop atTop)
    (hσd : ∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop)
    {Z' : Fin k → Finset (ℝ × ℝ)} (hZ' : ∀ i, (Z' i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    {w : Fin k → ℝ × ℝ → M} {μ : Fin k → ℝ × ℝ → ℝ} (hwper : ∀ i s t, w i (s, t + 1) = w i (s, t))
    (hwlim : ∀ i, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z' i},
      Tendsto (fun n ↦ e (u n (realChart positive.cylindricalEndLift (y + (σ i n, 0))))) atTop
        (𝓝 (e (w i y))))
    (hintw : ∀ i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i))
      (univ ×ˢ Ico 0 1))
    (hμ : ∀ i, ∀ z ∈ Z' i, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun w ↦ u n (realChart positive.cylindricalEndLift (w + (σ i n, 0)))) y) atTop
      (𝓝 (μ i z + ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) y)))
    {a : ℝ} (ha : a < (∫ y, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z +
        ∑ i, ((∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) y) + ∑ z ∈ Z' i, μ i z)) :
    ∀ᶠ n in atTop, a < ∫ y, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) y := by
  -- The plane is the sphere without input ends.
  set L : ℝ := Real.log 2 / (2 * Real.pi)
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg one_le_two) Real.two_pi_pos.le
  have hD : movingEndsDomain (Empty.elim : Empty → ℂ) = univ :=
    eq_univ_of_forall fun _ i ↦ i.elim
  have hφ (o : Option Empty) (ζ : ℝ × ℝ) : movingEndChart Empty.elim Empty.elim o ζ =
      realChart positive.cylindricalEndLift (ζ + (L, 0)) := by
    obtain _ | i := o
    · rw [movingEndChart_none, positiveEndChart_inf_eq_realChart_positive]
    · exact i.elim
  -- Beyond the height `T` the perturbation is `H(t) dt`.
  have hKH' (w : ℂ) (x : M) (hw : w ≠ 0) (h : T ≤ positive.endSign * (positive.endCoord w).re) :
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w := by
    rw [hKH w, perturbation_eq_smul_endAngularForm (hT.trans h) x]
    rwa [endSign_mul_re_endCoord, le_div_iff₀ Real.two_pi_pos,
      Real.le_log_iff_exp_le (norm_pos_iff.2 hw), mul_comm T] at h
  have hπ (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      (univ ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  have hshift (i : Fin k) (n : ℕ) (y : ℝ × ℝ) :
      y + (σ i n - L, 0) + (L, 0) = y + (σ i n, 0) := by
    rw [add_assoc]
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero]
  have key := hω.eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels
    (P := ℝ) (c := fun _ ↦ Empty.elim) (a := fun _ ↦ Empty.elim) (J := fun _ ↦ J) (C := univ)
    (Ks := fun _ z x ↦ K (equivRealProdCLM.symm z) x 1)
    (Kt := fun _ z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (H := fun _ ↦ H)
    (Jq := fun _ ↦ Jend) (T₀ := T) (W := univ) (p := fun _ ↦ 0) (p₀ := 0)
    continuousOn_const continuousOn_const (fun _ _ i ↦ i.elim) (fun _ _ i ↦ i.elim)
    (fun _ _ i ↦ i.elim) isOpen_univ (fun _ _ _ _ ↦ mem_univ _)
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX 1 α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX Complex.I α) (hπ α))
    (fun _ _ z _ ↦ hJt z)
    (fun _ _ o ζ hζ v ↦ by
      rw [funext (hφ o), perturbationPullback_comp_add_right]
      exact funext fun x ↦ (positive.perturbationPullback_realChart_cylindricalEndLift_of_le hKH' hH
        (by simpa using hζ.trans (le_add_of_nonneg_right hL)) v x).trans (by simp))
    (fun _ ↦ hH) (fun _ ↦ hHs)
    (fun _ _ o s t x hs ↦ by
      simpa [hφ] using hJe (s + L) t x (hs.trans (le_add_of_nonneg_right hL)))
    he he_inj (fun _ ↦ mem_univ _) (mem_univ _) tendsto_const_nhds (u := u)
    (fun n ↦ (hu n).contMDiffOn) (fun n y _ ↦ hfl n y) (fun n ↦ (hint n).integrableOn) (Z := Z)
    (by simp [hD]) (v := v) (m := m) (fun y hy ↦ hlim y hy.2) hintv.integrableOn
    (by simpa only [hD, inter_univ] using hm) (q := fun _ ↦ none) (σ := fun i n ↦ σ i n - L)
    (fun i ↦ tendsto_atTop_add_const_right _ _ (hσ i))
    (fun i j hij _ ↦ by simpa using tendsto_abs_sub_atTop_of_ne hσd hij) hZ' hwper
    (fun i y hy ↦ by simpa only [hφ, hshift] using hwlim i y hy) hintw
    (by simpa only [hφ, hshift] using hμ) (b := a) (by simpa only [hD, setIntegral_univ] using ha)
  simpa only [hD, setIntegral_univ] using key

end SmoothTwoForm.IsNondegenerate

end TauCeti

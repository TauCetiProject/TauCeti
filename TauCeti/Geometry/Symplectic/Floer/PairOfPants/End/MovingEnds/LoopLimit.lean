/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Velocity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels

/-!
# `C¹` convergence of Floer solutions along an end read through an affine map

The input ends of a sphere with moving input ends are the end of `0` read through the affine maps
`A(w) = c + a w`, and its output end is the end of `∞` read through the identity. Let `u` be a
smooth solution of the Floer equation of finite energy along such an end, in a closed manifold,
whose loops `t ↦ u(A(φ_q(±s, t)))` converge pointwise to a loop `y` as `s → ∞`. This file proves
that `y` is a one-periodic orbit of the end Hamiltonian and that the loops converge to it together
with their velocities (`TauCeti.Floer.HasLoopLimit`). The orbits need not be isolated.

Read through `A` and the positive end chart, `u` is a Floer half-cylinder with cylindrical data
(`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`), and finite-energy
half-cylinders converge to their limit loops in `C¹`
(`tendsto_tangentBundle_mfderiv_atTop_of_floer`), both in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`. On the end of `∞` the positive end chart runs the loops
backwards; the statement here is in the end chart itself, so that the orbit is one of the end
Hamiltonian `H_q` and not of its time reversal.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `mem_periodicSolutions_and_hasLoopLimit_realChart_add_mul_endChart`: the limit loop is an orbit,
  and the loops converge to it in `C¹`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, Proposition 1.21, on the limits of finite-energy trajectories.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- Let `y` be a one-periodic orbit of a smooth time-dependent vector field `X`, and `w` a smooth
map of a half-plane `s > T` whose derivative in the direction `(0, ε)` at `(s, ε t)` converges to
`X_t(y(t))` as `s → ∞`. Then the loops `t ↦ w(s, ε t)` converge to `y` with their velocities. -/
private theorem hasLoopLimit_comp_mul_of_tendsto_mfderiv {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {y : ℝ → M} (hy : y ∈ periodicSolutions X 1) {w : ℝ × ℝ → M} {T ε : ℝ}
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w (Ioi T ×ˢ univ))
    (h : ∀ t, Tendsto
      (fun z ↦ (⟨w z, mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, ε)⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (ε * t)) (𝓝 ⟨y t, X t (y t)⟩)) :
    HasLoopLimit I (fun z ↦ w (z.1, ε * z.2)) y := by
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hR (z : ℝ × ℝ) : R z = (z.1, ε * z.2) := rfl
  refine .of_mem_periodicSolutions (X := X) hX hy (a := T)
    ((hw.of_le (by simp)).comp R.contDiff.contMDiff.contMDiffOn fun z hz ↦ ⟨hz, mem_univ _⟩)
    fun t ↦ ?_
  refine ((h t).comp (tendsto_id.prodMap ((continuous_const_mul ε).tendsto t))).congr' ?_
  filter_upwards [(eventually_gt_atTop T).prod_inl (𝓝 t)] with z hz
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I w (R z) :=
    (hw.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show R z ∈ _ from ⟨hz, mem_univ _⟩))).mdifferentiableAt (by simp)
  have hR₁ : R (0, 1) = (0, ε) := by simp [hR]
  change _ = (⟨w (R z), mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ R) z (0, 1)⟩ : TangentBundle I M)
  rw [mfderiv_comp z hd R.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, R.fderiv]
  exact congrArg (fun v ↦ (⟨w (R z), mfderiv 𝓘(ℝ, ℝ × ℝ) I w (R z) v⟩ : TangentBundle I M))
    hR₁.symm

/-- **A finite-energy solution converges in `C¹` along an end read through an affine map.** Let
`A(w) = c + a w`, `a ≠ 0`, let the datum `w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T` on the end
of `q`, for a smooth Hamiltonian `H_q` of period one on a closed manifold, and let `A` send the part
`s > T` of the positive end chart of `q` into an open set `U`. Let `u` be a smooth solution on `U`
of the Floer equation for `K` and smooth tamed structures `J`, of finite energy, with `J` a
structure `J_q(t, x)` beyond `T` on the end read through `A`. If the loops
`t ↦ u(A(φ_q(±s, t)))` converge pointwise to `y` as `s → ∞`, then `y` is a one-periodic orbit of
`H_q`, and the loops converge to `y` together with their velocities. -/
theorem mem_periodicSolutions_and_hasLoopLimit_realChart_add_mul_endChart
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJq : ∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
      Jq t x)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u) U)
    {y : ℝ → M} (hy : ∀ t, Tendsto (fun s ↦ u (realChart (fun w ↦ c + a * w)
      (endChart q (q.endSign * s, t)))) atTop (𝓝 (y t))) :
    y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ∧
      HasLoopLimit I (fun z ↦ u (realChart (fun w ↦ c + a * w)
        (endChart q (q.endSign * z.1, z.2)))) y := by
  set A := realChart fun w ↦ c + a * w
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_realChart (by fun_prop)
  -- The end structures are those along a circle of the end.
  obtain ⟨hJqs, hJqt, hJqp⟩ := hω.contDiffOn_and_tames_and_periodic_of_comp
    (J := fun _ : ℝ ↦ J) (C := {0}) (W := univ ×ˢ U) (Jq := Jq) (prod_mono_left (subset_univ _))
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ hw ↦ ⟨hw.1.2, hw.2⟩)
    (fun _ _ ↦ hJt) (mem_singleton 0) (c := fun t ↦ A (positiveEndChart q (T + 1, t)))
    (hA.comp ((contDiff_positiveEndChart q _).comp (contDiff_const.prodMk contDiff_id)))
    (fun t ↦ hUq _ (lt_add_one T))
    (fun t ↦ congrArg A (positiveEndChart_add_one q _ t)) fun t x ↦ hJq _ t x (by linarith)
  -- Read in the positive end chart, the end is a Floer half-cylinder of finite energy.
  obtain ⟨-, hE₀, hEl⟩ := hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
    hU.measurableSet (K := fun _ ↦ K) (J := fun _ ↦ J) (u := fun _ ↦ u) (fun _ ↦ hJt)
    (fun _ ↦ hfl) (fun _ ↦ hE) fun _ ↦ le_rfl
  obtain ⟨hw, hwp, hwf, hwE, -⟩ :=
    hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart ha hKH hH
      (hHs.of_le (by simp)) hU hUq (by simp) hu hJq hJqt hfl hE₀ (hEl 0) (lt_add_one T)
  set w := (u ∘ A) ∘ positiveEndChart q
  have hlim (t : ℝ) : Tendsto (fun s ↦ w (s, t)) atTop (𝓝 (y (q.endSign * t))) :=
    (hy (q.endSign * t)).congr fun s ↦ by
      simp only [w, comp_apply, endChart_eq_positiveEndChart, endSign_mul_endSign_mul]
  have hH' := contMDiff_uncurry_positiveEndHamiltonian (hHs.of_le (m := 3) (by simp))
  have hHp := periodic_positiveEndHamiltonian hH
  have hJ' (α : M) := (hJqs α).of_le (m := 2) (by simp)
  have hyo : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 := by
    simpa only [endSign_mul_endSign_mul] using mem_periodicSolutions_comp_endSign_mul
      (hω.mem_periodicSolutions_of_floer_of_tendsto_atTop hH' hHp hJ' hJqt hJqp hw hwp hwf hwE hlim)
  -- In the end chart the end is `w` with the time `±t` of the end.
  have hwR : (fun z : ℝ × ℝ ↦ u (A (endChart q (q.endSign * z.1, z.2)))) =
      fun z ↦ w (z.1, q.endSign * z.2) :=
    funext fun z ↦ by simp only [w, comp_apply, endChart_eq_positiveEndChart]
  rw [hwR]
  refine ⟨hyo, hasLoopLimit_comp_mul_of_tendsto_mfderiv
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs) hyo hw fun t ↦ ?_⟩
  have h := hω.tendsto_tangentBundle_mfderiv_atTop_of_floer hH' hHp hJ' hJqt hJqp hw hwp hwf hwE
    hlim (q.endSign * t) (0, q.endSign)
  simp only [hamiltonianVectorField_positiveEndHamiltonian_endSign_mul, smul_smul, endSign_mul_self,
    one_smul] at h
  exact congrArg (fun r ↦ (⟨y r, ω.hamiltonianVectorField (H q t) (y r)⟩ :
    TangentBundle I M)) (endSign_mul_endSign_mul q t) ▸ h

end TauCeti.SmoothTwoForm.IsNondegenerate

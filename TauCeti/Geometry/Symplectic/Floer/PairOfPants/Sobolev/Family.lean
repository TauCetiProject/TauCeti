/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# The pair-of-pants operator along a family of data with moving end Hamiltonians

Let `u` be a `C¹` map on the pair of pants `S = ℂ ∖ {0, 1}` into a finite-dimensional symplectic
inner product space `(V, ω)`, and let `(J_μ, K_{s,μ}, K_{t,μ})` be a family of Floer data on `S`,
with a parameter `μ` in a real normed space, which far out on every end `q` are the end data of
the member: in the positive end chart `φ'_q` the structures are a fixed `C¹` family `J_q(t)`, and
the perturbation is the pair-of-pants perturbation (`TauCeti.Floer.pairOfPantsPerturbation`) of
period-one Hamiltonians `H_{μ,q}` that depend on the parameter, jointly `C²` in the parameter, the
time and the point. Suppose that `u` solves the Floer equation of every member far out on the ends.
This file proves, in the namespace `TauCeti.SymplecticForm`:

* **Continuity.** The realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer
  operators of the members (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the
  cylindrical weight) depend continuously on the parameter in the operator norm
  (`continuousOn_floerConformalSobolevOperator_pairOfPants_family`).
* **The Fredholm property and the index.** For a family over a preconnected set of real parameters
  along which the loops `x_q` stay nondegenerate one-periodic orbits of the end Hamiltonians, the
  operators of all members are Fredholm as soon as one is, and then they all have the same index
  (`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_family`).

The second statement is the homotopy axiom of the index of the pair-of-pants operator: the index
depends on the end Hamiltonians only through their homotopy class among Hamiltonians for which the
asymptotic orbits stay nondegenerate. Its cylinder counterpart is
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_and_index_eq_of_family`. With fixed end
Hamiltonians it is the invariance of the index under a change of the data over the core
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pairOfPants_data`), which is
proved through it.

**Proof.** The coefficient fields of the operators on conformal jets converge in `L^∞(S)` as the
parameter converges. On the compact truncation `S_T` of `S` they are jointly continuous in the
parameter and the point. Far out on an end only the zeroth-order parts differ, since the structures
are the same. In the end chart, the zeroth-order part `C_end` of the linearized operator of the end
datum `H'_{μ,q}(t) dt` along `u ∘ φ'_q` controls the zeroth-order part in the coordinate of `ℂ`
with the conformal factor of the chart, and so the coefficient fields on conformal jets of two
members differ there by at most `(1 + ‖J‖) / 2π` times the difference of the end coefficients
(`mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_positiveEndChart_le`).
The end coefficients of two Hamiltonians differ by at most
`‖dJ‖ ‖X_{H'_μ} - X_{H'_ν}‖ + ‖J‖ ‖dX_{H'_μ} - dX_{H'_ν}‖` at the point `u`
(`TauCeti.SymplecticForm.norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_le`). Over the
band `t ∈ [0, 1]` the map `u` stays in a bounded set far out on the ends, and on the compact set of
times and points so obtained the vector fields `X_{H'_μ}` and their derivatives converge uniformly
as `μ → ν`. The operators then converge in norm (`TauCeti.continuousOn_jetOperator`), and along a
path of operators with finite-dimensional kernel and closed range the Fredholm property and the
index are locally constant (`ContinuousOn.isFredholm_of_isPreconnected`,
`ContinuousOn.index_eq_of_isPreconnected`). Each member has finite-dimensional kernel and closed
range by the semi-Fredholm estimate
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_pairOfPants`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_pairOfPants`). The slice
defects of `u` tend to zero along the ends for every member once they do for one, because the
vector fields of the end Hamiltonians all agree along the common orbits
(`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the homotopy invariance of the index of `∂s + J ∂t + S`.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Metric Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Uniform convergence of the end vector fields.** For period-one Hamiltonians `H_{p,q}` jointly
`C²` in the parameter `p`, the time and the point, the vector fields `X_{H'_{p,q}(t)}` of the end
Hamiltonians in the positive end chart and their derivatives converge to those of `lam` as
`p → lam`, uniformly over the times `t ∈ [0, 1]` and the points `y` of a closed ball. -/
private theorem eventually_forall_norm_hamiltonianVectorField_positiveEndHamiltonian_sub_le
    (ω : SymplecticForm V) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H : P → Puncture → ℝ → V → ℝ} {q : Puncture}
    (hHs : ContDiff ℝ 2 fun r : P × ℝ × V ↦ H r.1 q r.2.1 r.2.2) (lam : P) (B : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ p in 𝓝 lam, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : V) B,
      ‖ω.hamiltonianVectorField (positiveEndHamiltonian (H p) q t) y -
          ω.hamiltonianVectorField (positiveEndHamiltonian (H lam) q t) y‖ ≤ η ∧
        ‖fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian (H p) q t)) y -
          fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian (H lam) q t)) y‖ ≤ η := by
  -- The end Hamiltonians `H'_{p,q}(t)` are jointly `C²` in `(p, t)` and the point.
  set G : P × ℝ → V → ℝ := fun r ↦ positiveEndHamiltonian (H r.1) q r.2
  have hG : ContDiff ℝ 2 (uncurry G) := by
    have hGeq : uncurry G = fun r : (P × ℝ) × V ↦ q.endSign * H r.1.1 q (q.endSign * r.1.2) r.2 :=
      funext fun r ↦ positiveEndHamiltonian_apply _ _ _ _
    rw [hGeq]
    exact contDiff_const.mul (hHs.comp (contDiff_fst.fst.prodMk
      ((contDiff_const.mul contDiff_fst.snd).prodMk contDiff_snd)))
  have hX := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hG
  have hdX := continuous_fderiv_slice_right (f := fun r ↦ ω.hamiltonianVectorField (G r)) hX
  -- The distance `Φ p` to the vector fields of `lam` and their derivatives is jointly continuous,
  -- and vanishes at `lam`, so it converges to zero uniformly on the compact band.
  set Φ : P → ℝ × V → ℝ := fun p k ↦
    ‖ω.hamiltonianVectorField (G (p, k.1)) k.2 - ω.hamiltonianVectorField (G (lam, k.1)) k.2‖ +
      ‖fderiv ℝ (ω.hamiltonianVectorField (G (p, k.1))) k.2 -
        fderiv ℝ (ω.hamiltonianVectorField (G (lam, k.1))) k.2‖
  have hΦ : Continuous (uncurry Φ) := by
    have hπ : Continuous fun r : P × ℝ × V ↦ ((r.1, r.2.1), r.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    have hπ' : Continuous fun r : P × ℝ × V ↦ ((lam, r.2.1), r.2.2) :=
      (continuous_const.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    exact ((hX.continuous.comp hπ).sub (hX.continuous.comp hπ')).norm.add
      ((hdX.comp hπ).sub (hdX.comp hπ')).norm
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) B) :=
    isCompact_Icc.prod (isCompact_closedBall 0 B)
  have hunif := hK.tendstoUniformlyOn_of_continuousAt (Φ := Φ) (q := lam)
    fun k _ ↦ hΦ.continuousAt
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif η hη] with p hp t ht y hy
  have h := hp (t, y) ⟨ht, hy⟩
  simp only [Φ, G, sub_self, norm_zero, add_zero, Real.dist_eq, zero_sub, abs_neg] at h
  rw [abs_of_nonneg (by positivity)] at h
  constructor <;> linarith [norm_nonneg (ω.hamiltonianVectorField
    (positiveEndHamiltonian (H p) q t) y - ω.hamiltonianVectorField
      (positiveEndHamiltonian (H lam) q t) y), norm_nonneg (fderiv ℝ
        (ω.hamiltonianVectorField (positiveEndHamiltonian (H p) q t)) y - fderiv ℝ
          (ω.hamiltonianVectorField (positiveEndHamiltonian (H lam) q t)) y)]

/-- **Uniform closeness on an end.** Let `(J_p, K_{s,p}, K_{t,p})`, `p ∈ s`, be a family of Floer
data on `S` which beyond the height `R ≥ 2` of the end `q` are the structures `J_q(t)` and the
pair-of-pants perturbation of `H_p`, jointly `C²` in `p`, `t` and the point, along which `u` solves
the Floer equation of every member there and stays in the ball of radius `B` over the band
`t ∈ [0, 1]`. Then for `p ∈ s` near `lam ∈ s` the coefficient fields on conformal jets of the
members `p` and `lam` are uniformly close beyond the height `R` of the end `q`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_sub_le_of_positiveEndChart
    (ω : SymplecticForm V) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {H : P → Puncture → ℝ → V → ℝ} (hH : ∀ p ∈ s, ∀ q, Periodic (H p q) 1) {q : Puncture}
    (hHs : ContDiff ℝ 2 fun r : P × ℝ × V ↦ H r.1 q r.2.1 r.2.2)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {R : ℝ}
    (hR : 2 ≤ R) (hJeq : ∀ p ∈ s, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks (p, z) = (fun x ↦ pairOfPantsPerturbation (H p) (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (p, z) =
          fun x ↦ pairOfPantsPerturbation (H p) (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V} (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    {B : ℝ} (hB : ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 → ‖u (positiveEndChart q ζ)‖ ≤ B)
    {lam : P} (hlam : lam ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[s] lam, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (p, z))
          (fun z ↦ Kt (p, z)) u (positiveEndChart q ζ) -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (lam, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (lam, z))
          (fun z ↦ Kt (lam, z)) u (positiveEndChart q ζ)‖ ≤ ε := by
  -- The structures `J_q(t)` and their derivatives are bounded over the band.
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) B) :=
    isCompact_Icc.prod (isCompact_closedBall 0 B)
  obtain ⟨BJ, hBJ⟩ := hKc.exists_bound_of_continuousOn hJe.continuous.continuousOn
  obtain ⟨BdJ, hBdJ⟩ := hKc.exists_bound_of_continuousOn
    (continuous_fderiv_slice_right (f := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
      hJe).continuousOn
  set κ := (1 + |BJ|) * (|BdJ| + |BJ|) + 1
  have hκ : 0 < κ := by positivity
  set η := 2 * Real.pi * ε / κ
  have hη : 0 < η := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (eventually_forall_norm_hamiltonianVectorField_positiveEndHamiltonian_sub_le ω hHs lam B hη)]
    with p hp hpη ζ hζ hζt
  have hζ2 : 2 ≤ ζ.1 := hR.trans hζ
  have hz : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  have hRz : R ≤ (positiveEndCoord q (positiveEndChart q ζ)).1 := by
    rwa [fst_positiveEndCoord_positiveEndChart]
  set y := u (positiveEndChart q ζ)
  have hk : (ζ.2, y) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) B :=
    ⟨hζt, mem_closedBall_zero_iff.2 (hB ζ hζ hζt)⟩
  have hHt (p : P) (t : ℝ) : ContDiff ℝ 2 (H p q t) :=
    hHs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  -- The coefficient fields differ by at most `(1 + ‖J‖) / 2π` times the end coefficients.
  have hend := ω.mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_positiveEndChart_le
    (H := H p) (H' := H lam) (hH p hp) (hH lam hlam) (hHt p) (hHt lam) hζ2
    (J := fun z ↦ J (p, z)) (J' := fun z ↦ J (lam, z)) (hJeq p hp ζ hζ) (hJeq lam hlam ζ hζ)
    (hK p hp _ hz hRz).1 (hK p hp _ hz hRz).2 (hK lam hlam _ hz hRz).1 (hK lam hlam _ hz hRz).2
    ((hu _ hz).differentiableAt one_ne_zero) (hF p hp _ hz hRz) (hF lam hlam _ hz hRz)
  have hC := ω.norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_le
    (fun ζ' y ↦ (Je ζ'.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
    (fun ζ' ↦ positiveEndHamiltonian (H p) q ζ'.2) (fun ζ' ↦ positiveEndHamiltonian (H lam) q ζ'.2)
    (u ∘ positiveEndChart q) ζ
  obtain ⟨hdist₁, hdist₂⟩ := hpη ζ.2 hζt y hk.2
  have hJb : ‖(Je ζ.2 y).toLinearMap.toContinuousLinearMap‖ ≤ |BJ| :=
    (hBJ _ hk).trans (le_abs_self _)
  have hdJb : ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap) y‖ ≤ |BdJ| :=
    (hBdJ _ hk).trans (le_abs_self _)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * Real.pi)
  calc 2 * Real.pi * ‖_‖ ≤ (1 + |BJ|) * (|BdJ| * η + |BJ| * η) :=
        hend.trans (mul_le_mul (by gcongr) (hC.trans (by gcongr <;> assumption))
          (norm_nonneg _) (by positivity))
    _ = (1 + |BJ|) * (|BdJ| + |BJ|) * η := by ring
    _ ≤ κ * η := mul_le_mul_of_nonneg_right (by simp only [κ]; linarith) hη.le
    _ = 2 * Real.pi * ε := by
        simp only [η]
        field_simp

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- If the loops of `u` in every positive end chart converge uniformly on `[0, 1]` to loops
continuous on `[0, 1]`, then beyond some height `T ≥ R` of every end, over the band `t ∈ [0, 1]`,
the map `u` is bounded. -/
private theorem exists_forall_norm_le_of_tendstoUniformlyOn_positiveEndChart
    {x : Puncture → ℝ → V} (hx : ∀ q, ContinuousOn (x q) (Icc 0 1)) {u : ℝ × ℝ → V}
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1)) (R : ℝ) :
    ∃ T, R ≤ T ∧ ∃ B, ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖u (positiveEndChart q ζ)‖ ≤ B := by
  choose Bq hBq using fun q ↦ isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn
    (hx q) (g := Prod.snd) continuous_snd (hux q)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all.2 hBq).and (eventually_ge_atTop R))
  exact ⟨T, (hT T le_rfl).2, ∑ q, |Bq q|, fun q ζ hζ ht ↦ ((hT ζ.1 hζ).1 q ζ.2 ht).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun q' ↦ |Bq q'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)))⟩

/-- **Continuity of the pair-of-pants operators along a family of data.** Let
`(J_p, K_{s,p}, K_{t,p})`, for `p` in a subset `s` of a normed space `P`, be a family of Floer data
on `S` which beyond the height `R` of every end are the end data of the member: in the positive end
chart `φ'_q` the structures are a fixed `C¹` family `J_q(t)` and the perturbation is the
pair-of-pants perturbation of period-one Hamiltonians `H_{p,q}`, jointly `C²` in the parameter, the
time and the point. Suppose that the data are `C¹` (with `C²` Hamiltonians) jointly in the
parameter, the domain point and the target point along the graph of a map `u` which is `C¹` on `S`,
at every parameter of `s`, and that beyond the height `R` the map `u` solves the Floer equation of
every member, its loops in each end chart converging uniformly to a loop `x_q`, continuous on
`[0, 1]`, with the slice defects of the end Hamiltonians of every member tending uniformly to zero.
Then the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operators of the
members depend continuously on `p ∈ s` in the operator norm. -/
theorem continuousOn_floerConformalSobolevOperator_pairOfPants_family (ω : SymplecticForm V)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {H : P → Puncture → ℝ → V → ℝ} (hH : ∀ p ∈ s, ∀ q, Periodic (H p q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 fun r : P × ℝ × V ↦ H r.1 q r.2.1 r.2.2) {x : Puncture → ℝ → V}
    (hx : ∀ q, ContinuousOn (x q) (Icc 0 1)) {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : P × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : P × (ℝ × ℝ) → V → ℝ} {R : ℝ}
    (hJeq : ∀ p ∈ s, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (p, positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ p ∈ s, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks (p, z) = (fun x ↦ pairOfPantsPerturbation (H p) (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (p, z) =
          fun x ↦ pairOfPantsPerturbation (H p) (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) ((p, z), u z))
    (hKs : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) ((p, z), u z))
    (hKt : ∀ p ∈ s, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) ((p, z), u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hF : ∀ p ∈ s, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (p, w)) (fun w ↦ Kt (p, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ p ∈ s, ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian (H p) q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1)) :
    ContinuousOn (fun p ↦ ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap)
      (fun z ↦ Ks (p, z)) (fun z ↦ Kt (p, z)) u) s := by
  have hHq (p : P) (q : Puncture) : ContDiff ℝ 2 (uncurry (H p q)) :=
    (hHs q).comp (contDiff_const.prodMk contDiff_id)
  have hM (p : P) (hp : p ∈ s) : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (p, z))
      (fun z ↦ Kt (p, z)) u) ∞ (volume.restrict thricePuncturedSphereReal) :=
    ω.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn (hH p hp) (hHq p) hx hJe
      (J := fun z ↦ J (p, z)) (hJeq p hp) (hK p hp)
      (fun z hz ↦ (hJ p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKs p hp z hz).comp_prodMap_prodMk_right)
      (fun z hz ↦ (hKt p hp z hz).comp_prodMap_prodMk_right) hu (hF p hp) hux (hδ p hp)
  simp only [floerConformalSobolevOperator_def]
  refine (continuousOn_jetOperator hM fun lam hlam ↦ ?_).clm_comp continuousOn_const
  -- Far out on the ends, over the band `t ∈ [0, 1]`, the map `u` is bounded.
  obtain ⟨T, hT, B, hB⟩ := exists_forall_norm_le_of_tendstoUniformlyOn_positiveEndChart hx hux
    (max 2 R)
  have h2T : 2 ≤ T := (le_max_left _ _).trans hT
  have hRT : R ≤ T := (le_max_right _ _).trans hT
  -- The coefficient fields of the members converge to that of `lam` in `L^∞(S)`: on the compact
  -- truncation `S_T` they are jointly continuous in `(p, z)`, and far out on each end they are
  -- uniformly close.
  refine tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le (μ := volume)
    (M := fun p ↦ ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J (p, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (p, z))
      (fun z ↦ Kt (p, z)) u)
    isOpen_thricePuncturedSphereReal.measurableSet (isCompact_preimage_truncation T) hlam
    (eventually_nhdsWithin_of_forall fun p hp ↦ (hM p hp).aestronglyMeasurable)
    (fun z hzK ↦ ?_) fun ε hε ↦ ?_
  · have hz := preimage_truncation_subset_thricePuncturedSphereReal T hzK
    exact continuousAt_floerConformalJetCoeff_family ω (u := fun _ ↦ u) (p := (lam, z))
      (J := fun p y ↦ (J p y).toLinearMap.toContinuousLinearMap) (hJ lam hlam z hz)
      (hKs lam hlam z hz) (hKt lam hlam z hz) ((hu z hz).comp _ contDiffAt_snd)
      (isWeight_cylindricalWeight.continuousOn.continuousAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hz))
      (isWeight_cylindricalWeight.pos _ hz)
  filter_upwards [eventually_all.2 fun q ↦
    eventually_forall_norm_floerConformalJetCoeff_sub_le_of_positiveEndChart ω hH (hHs q) (hJe q)
      h2T (fun p hp ζ hζ ↦ hJeq p hp q ζ (hRT.trans hζ))
      (fun p hp z hz hzT ↦ hK p hp q z hz (hRT.trans hzT)) hu
      (fun p hp z hz hzT ↦ hF p hp q z hz (hRT.trans hzT)) (hB q) hlam hε] with p hp z hz hzK
  rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart T hz with hzT | hzT
  · exact absurd hzT hzK
  · obtain ⟨q, ζ, ⟨hζ1, hζ2⟩, rfl⟩ := mem_iUnion.1 hzT
    exact hp q ζ hζ1.le (Ico_subset_Icc_self hζ2)

/-- **The Fredholm property and the index of the pair-of-pants operator along a family of data with
moving end Hamiltonians.** Let `(J_μ, K_{s,μ}, K_{t,μ})`, for `μ` in a preconnected set `P` of real
parameters, be a family of Floer data on `S` that beyond the height `R` of every end are the end
data of the member: the fixed structures `J_q(t)` and the pair-of-pants perturbation of period-one
Hamiltonians `H_{μ,q}`, jointly `C²` in `μ`, the time and the point. Suppose that the data are `C¹`
(with `C²` Hamiltonians) jointly in the parameter, the domain point and the target point along the
graph of a `C¹` map `u`, compatible with `ω` along `u`, that the loops `x_q` are nondegenerate
one-periodic orbits of the end Hamiltonians `H'_{μ,q}` of every member, with `J_q` compatible with
`ω` along them, and that beyond the height `R` the map `u` solves the Floer equation of every
member and converges to the orbits `x_q`, with slice defects for the end Hamiltonians of the member
`μ₀` tending to zero. If the operator of the member `μ₀` is Fredholm, then so is that of every
member `μ₁ ∈ P`, with the same index. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_of_pairOfPants_family
    (ω : SymplecticForm V) {P : Set ℝ} (hP : IsPreconnected P) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P)
    (hμ₁ : μ₁ ∈ P) {H : ℝ → Puncture → ℝ → V → ℝ} (hH : ∀ μ ∈ P, ∀ q, Periodic (H μ q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 fun r : ℝ × ℝ × V ↦ H r.1 q r.2.1 r.2.2)
    {L : ℝ → Puncture → ℝ≥0}
    (hX : ∀ μ ∈ P, ∀ q, LipschitzWith (L μ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian (H μ) q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ μ ∈ P, ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian (H μ) q t) (x q t)) t)
    (hnd : ∀ μ (hμ : μ ∈ P) q, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian (H μ) q) (hX μ hμ q) 0 1) (x q 0))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q t, ω.Compatible (Je q t (x q t)))
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ} {R : ℝ}
    (hJeq : ∀ μ ∈ P, ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (μ, positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ μ ∈ P, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks (μ, z) = (fun x ↦ pairOfPantsPerturbation (H μ) (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt (μ, z) =
          fun x ↦ pairOfPantsPerturbation (H μ) (Complex.equivRealProdCLM.symm z) x Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) ((μ, z), u z))
    (hKs : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) ((μ, z), u z))
    (hKt : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) ((μ, z), u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z)
    (hc : ∀ μ ∈ P, ∀ z ∈ thricePuncturedSphereReal, ω.Compatible (J (μ, z) (u z)))
    (hF : ∀ μ ∈ P, ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (μ, z) (u z))
        (ω.perturbedFDeriv (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ q, TendstoUniformlyOn (fun s t ↦ u (positiveEndChart q (s, t))) (x q) atTop
      (Icc 0 1))
    (hδ : ∀ q, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian (H μ₀) q t))
        (u ∘ positiveEndChart q) (s, t)) 0 atTop (Icc 0 1))
    (h : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ₀, z))
        (fun z ↦ Kt (μ₀, z)) u).IsFredholm) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ₁, z))
        (fun z ↦ Kt (μ₁, z)) u).IsFredholm ∧
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₁, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ₁, z))
        (fun z ↦ Kt (μ₁, z)) u).index =
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J (μ₀, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ₀, z))
        (fun z ↦ Kt (μ₀, z)) u).index := by
  set S := thricePuncturedSphereReal
  have hHq (μ : ℝ) (q : Puncture) : ContDiff ℝ 2 (uncurry (H μ q)) :=
    (hHs q).comp (contDiff_const.prodMk contDiff_id)
  -- The slice defects tend to zero for every member: the end vector fields of all members agree
  -- along the orbits `x_q`.
  have hδμ (μ : ℝ) (hμ : μ ∈ P) (q : Puncture) :=
    ω.tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt
      ((contDiff_uncurry_positiveEndHamiltonian (hHq μ₀ q)).of_le one_le_two)
      ((contDiff_uncurry_positiveEndHamiltonian (hHq μ q)).of_le one_le_two)
      (hx μ₀ hμ₀ q) (hx μ hμ q) (hux q) (hδ q)
  -- The data at a fixed `μ` are regular along `u`: each is a slice of the family.
  have hJμ (μ : ℝ) (hμ : μ ∈ P) (z : ℝ × ℝ) (hz : z ∈ S) : ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J (μ, p.1) p.2).toLinearMap.toContinuousLinearMap) (z, u z) :=
    (hJ μ hμ z hz).comp_prodMap_prodMk_right
  have hKsμ (μ : ℝ) (hμ : μ ∈ P) (z : ℝ × ℝ) (hz : z ∈ S) :
      ContDiffAt ℝ 2 (uncurry fun w ↦ Ks (μ, w)) (z, u z) :=
    (hKs μ hμ z hz).comp_prodMap_prodMk_right
  have hKtμ (μ : ℝ) (hμ : μ ∈ P) (z : ℝ × ℝ) (hz : z ∈ S) :
      ContDiffAt ℝ 2 (uncurry fun w ↦ Kt (μ, w)) (z, u z) :=
    (hKt μ hμ z hz).comp_prodMap_prodMk_right
  -- The operators of the family have finite-dimensional kernel and closed range.
  set T : ℝ → H1 V S cylindricalWeight →L[ℝ] Lp V 2 (volume.restrict S) := fun μ ↦
    ω.floerConformalSobolevOperator S cylindricalWeight
      (fun z y ↦ (J (μ, z) y).toLinearMap.toContinuousLinearMap) (fun z ↦ Ks (μ, z))
      (fun z ↦ Kt (μ, z)) u
  have hker (μ : ℝ) (hμ : μ ∈ P) : FiniteDimensional ℝ (T μ).ker :=
    ω.finiteDimensional_ker_floerConformalSobolevOperator_pairOfPants (hH μ hμ) (hHq μ)
      (hX μ hμ) (hx μ hμ) (hnd μ hμ) hJe hJex (hJeq μ hμ) (hK μ hμ) (hJμ μ hμ) (hKsμ μ hμ)
      (hKtμ μ hμ) hu (hc μ hμ) (hF μ hμ) hux (hδμ μ hμ)
  have hrange (μ : ℝ) (hμ : μ ∈ P) :
      IsClosed ((T μ).range : Set (Lp V 2 (volume.restrict S))) :=
    ω.isClosed_range_floerConformalSobolevOperator_pairOfPants (hH μ hμ) (hHq μ)
      (hX μ hμ) (hx μ hμ) (hnd μ hμ) hJe hJex (hJeq μ hμ) (hK μ hμ) (hJμ μ hμ) (hKsμ μ hμ)
      (hKtμ μ hμ) hu (hc μ hμ) (hF μ hμ) hux (hδμ μ hμ)
  -- They depend continuously on `μ`, so the Fredholm property and the index are constant on `P`.
  have hT : ContinuousOn T P :=
    ω.continuousOn_floerConformalSobolevOperator_pairOfPants_family hH hHs
      (fun q ↦ continuous_iff_continuousAt.2 (fun t ↦ (hx μ₀ hμ₀ q t).continuousAt)
        |>.continuousOn) hJe hJeq hK hJ hKs hKt hu hF hux hδμ
  have hFred (μ : ℝ) (hμ : μ ∈ P) : (T μ).IsFredholm :=
    hT.isFredholm_of_isPreconnected hker hrange hP hμ₀ h hμ
  exact ⟨hFred μ₁ hμ₁, hT.index_eq_of_isPreconnected hFred hP hμ₁ hμ₀⟩

end TauCeti.SymplecticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Exponential.EndpointCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Matrix.Determinant.Sqrt

/-!
# Short-time Jacobian of the reduced Euler endpoint

The derivative of the velocity-to-endpoint map in a spatial chart has a factor of the signed
square-root time. Removing that factor gives a continuous derivative equal to twice the identity
at zero. In any finite basis, the resulting Gram matrix at zero is `4 • G`, where `G` is the Gram
matrix for the terminal metric at the initial point. At each velocity in the local family the
normalized Jacobian tends to `2 ^ dim * √(det G)` as `s → 0⁺`. For an orthonormal basis this
reduces to `2 ^ dim`, the initial Jacobian factor in the Gaussian limit for reduced volume.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartGram_two_smul_at_center {ι : Type*}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (b : Module.Basis ι ℝ E) :
    (Matrix.of fun i j ↦ g.toNondegenerateMetric.chartMetric x (extChartAt I x x)
      ((2 : ℝ) • b i) ((2 : ℝ) • b j)) = (4 : ℝ) • Matrix.of (fun i j ↦ g.inner x (b i) (b j)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply]
  have hm := (g.toNondegenerateMetric.chartMetric_extChartAt_self_apply x (b i) (b j)).trans
    (g.toNondegenerateMetric_apply x (b i) (b j))
  rw [ContinuousLinearMap.map_smul₂, map_smul, hm]
  norm_num [← mul_assoc]

private theorem endpoint_initial_gram [CompleteSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (b : Module.Basis ι ℝ E)
    {β : E → ℝ → E × E} (hstart : ∀ Y, β Y 0 = (extChartAt I x x, (2 : ℝ) • Y)) (Z : E) :
    let D := fderiv ℝ (fun Y ↦ reducedEndpointDisplacement β Y 0) Z
    let A := Matrix.of fun i j ↦
      squareTimeChartMetric g T x (0, (β Z 0).1) (D (b i)) (D (b j))
    let G := Matrix.of fun i j ↦ (g T).inner x (b i) (b j)
    D = (2 : ℝ) • ContinuousLinearMap.id ℝ E ∧
      A = (4 : ℝ) • G ∧ Real.sqrt A.det = (2 : ℝ) ^ Fintype.card ι * Real.sqrt G.det := by
  intro D A G
  have hD : D = (2 : ℝ) • ContinuousLinearMap.id ℝ E :=
    (hasFDerivAt_reducedEndpointDisplacement_zero (β := β)
      (.of_forall fun Y ↦ congrArg Prod.snd (hstart Y))).fderiv
  have hA : A = (4 : ℝ) • G := by
    simp only [A, hD, squareTimeChartMetric_apply, hstart Z,
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    exact chartGram_two_smul_at_center (g T) x b
  refine ⟨hD, hA, ?_⟩
  have hsqrt : Real.sqrt (4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [hA, Matrix.sqrt_det_smul _ (by norm_num : (0 : ℝ) ≤ 4), hsqrt]

variable [FiniteDimensional ℝ E] [T2Space M]

omit [IsManifold I ∞ M] [T2Space M] in
private theorem hasFDerivAt_reducedEulerEndpoint
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ × E → ℝ) {x : M}
    {Γ : E → ℝ → M} {β : E → ℝ → E × E} {W : Set E} {Z : E} {a c s : ℝ}
    (hW : W ∈ 𝓝 Z) (h0 : 0 ∈ Ioo a c) (hs : s ∈ Ioo a c)
    (hφ : DifferentiableAt ℝ (fun p : ℝ × E ↦ reducedEndpointDisplacement β p.2 p.1) (s, Z))
    (hcoord : ∀ Y ∈ W, extChartAt I x (Γ Y s) = (β Y s).1)
    (hstart : ∀ Y, (β Y 0).1 = extChartAt I x x)
    (hode : ∀ Y ∈ W, ∀ r ∈ Ioo a c, HasDerivAt (β Y) (reducedPhase G R (r, β Y r)) r) :
    HasFDerivAt (fun Y ↦ extChartAt I x (Γ Y s))
      (s • fderiv ℝ (fun Y ↦ reducedEndpointDisplacement β Y s) Z) Z := by
  have hdφ := (hasFDerivAt_timeSlice hφ).differentiableAt.hasFDerivAt
  refine (hdφ.const_smul s |>.const_add (extChartAt I x x)).congr_of_eventuallyEq ?_
  filter_upwards [hW] with Y hY
  rw [hcoord Y hY, ← hstart Y]
  exact fst_eq_add_smul_reducedEndpointDisplacement ordConnected_Ioo h0 hs
    (hode Y hY) (fun _ _ ↦ reducedPhase_fst _ _ _)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem reducedEndpoint_displacement_gram_regular {ι : Type*}
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (b : Module.Basis ι ℝ E)
    {β : E → ℝ → E × E} {W : Set E} {a c : ℝ} {U : Set (ℝ × E)}
    (hWo : IsOpen W) (hac : 0 ∈ Ioo a c)
    (hβ : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ β q.1 q.2) (W ×ˢ Ioo a c))
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hU : ∀ p ∈ Ioo a c ×ˢ W, (p.1, (β p.2 p.1).1) ∈ U) :
    let V := Ioo a c ×ˢ W
    let φ (p : ℝ × E) := reducedEndpointDisplacement β p.2 p.1
    let D (p : ℝ × E) := fderiv ℝ (fun Z ↦ φ (p.1, Z)) p.2
    let m (p : ℝ × E) := squareTimeChartMetric g T x (p.1, (β p.2 p.1).1)
    ContDiffOn ℝ ∞ φ V ∧ ContinuousOn D V ∧
      ContinuousOn (fun p ↦ Matrix.of fun i j ↦ m p (D p (b i)) (D p (b j))) V := by
  intro V φ D m
  have hφ : ContDiffOn ℝ ∞ φ V :=
    contDiffOn_reducedEndpointDisplacement_time_fst hWo hac hβ.snd
  have hD : ContinuousOn D V := (hφ.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen (m := 0)
    (uniqueDiffOn_Ioo a c) hWo (by simp)).continuousOn
  have hm : ContinuousOn m V := hG.continuousOn.comp
    (continuousOn_fst.prodMk (hβ.fst.continuousOn.comp
      (continuous_snd.prodMk continuous_fst).continuousOn (mapsTo_swap_prod _ _))) hU
  exact ⟨hφ, hD, continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (hm.clm_apply (hD.clm_apply continuousOn_const)).clm_apply (hD.clm_apply continuousOn_const)⟩

/-- A jointly smooth local family of reduced Euler solutions has a continuous normalized endpoint
derivative and Gram matrix, for signed square-root time `s`. The chart is centered at the initial
point `x`. In the finite basis `b`, the normalized derivative and Gram matrix at `s = 0` are
`2 • id` and `4 • G`, where `G` is the Gram matrix of the metric at time `T` at `x`. At every local
endpoint the chart derivative is `s` times the normalized derivative, and the Riemannian Jacobian
is `|s| ^ dim` times the square root of the normalized Gram determinant. At every velocity in `W`,
the normalized Jacobian of this family tends to `2 ^ dim * √(det G)` as `s → 0⁺`. The time interval
and velocity neighbourhood are common to the family; its coordinate phase is locally unique for
the prescribed initial position and velocity. -/
theorem exists_reducedEulerEndpoint_normalizedJacobian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (Z₀ : E) (b : Module.Basis ι ℝ E)
    (U : Set (ℝ × E)) (hU : IsOpen U)
    (hchart : ∀ z ∈ U, z.2 ∈ (extChartAt I x).target)
    (h0 : (0, extChartAt I x x) ∈ U)
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U) :
    let G := Matrix.of fun i j ↦ (g T).inner x (b i) (b j)
    ∃ (Γ : E → ℝ → M) (β : E → ℝ → E × E) (V : Set (ℝ × E))
      (D : ℝ × E → E →L[ℝ] E) (A : ℝ × E → Matrix ι ι ℝ)
      (W : Set E) (a c : ℝ),
      W ∈ 𝓝 Z₀ ∧ IsOpen W ∧ 0 ∈ Ioo a c ∧ V = Ioo a c ×ˢ W ∧
      ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun p : ℝ × E ↦ Γ p.2 p.1) V ∧
      ContinuousOn D V ∧ ContinuousOn A V ∧
      (∀ Z, (0, Z) ∈ V → D (0, Z) = (2 : ℝ) • ContinuousLinearMap.id ℝ E ∧
        A (0, Z) = (4 : ℝ) • G ∧
        Real.sqrt (A (0, Z)).det = (2 : ℝ) ^ Fintype.card ι * Real.sqrt G.det) ∧
      (∀ p ∈ V,
        Γ p.2 0 = x ∧ curveVelocity I (Γ p.2) 0 = (2 : ℝ) • p.2 ∧
        β p.2 0 = (extChartAt I x x, (2 : ℝ) • p.2) ∧
        Γ p.2 p.1 = (extChartAt I x).symm (β p.2 p.1).1 ∧
        (p.1, (β p.2 p.1).1) ∈ U ∧
        HasDerivAt (β p.2) (reducedPhase (squareTimeChartMetric g T x)
          (squareTimeChartScalar g T x) (p.1, β p.2 p.1)) p.1 ∧
        (∀ (J : Set ℝ), OrdConnected J → 0 ∈ J → ∀ η : ℝ → E × E,
          η 0 = (extChartAt I x x, (2 : ℝ) • p.2) →
          (∀ᶠ s in 𝓝[J] 0, HasDerivWithinAt η
            (reducedPhase (squareTimeChartMetric g T x) (squareTimeChartScalar g T x)
              (s, η s)) J s) → η =ᶠ[𝓝[J] 0] β p.2) ∧
        D p = fderiv ℝ (fun Z ↦ reducedEndpointDisplacement β Z p.1) p.2 ∧
        (∀ i j, A p i j = squareTimeChartMetric g T x (p.1, (β p.2 p.1).1)
          (D p (b i)) (D p (b j))) ∧
        HasFDerivAt (fun Z ↦ extChartAt I x (Γ Z p.1)) (p.1 • D p) p.2 ∧
        (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
          ⟨(g (T - p.1 ^ 2)).toRiemannianMetric⟩
         TauCeti.riemannianJacobian (I := I) b (fun Z ↦ Γ Z p.1) p.2) =
          |p.1| ^ Fintype.card ι * Real.sqrt (A p).det) ∧
      ∀ Z ∈ W, Tendsto (fun s : ℝ ↦
        letI : RiemannianBundle (TangentSpace I : M → Type _) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
        TauCeti.riemannianJacobian (I := I) b (fun Y ↦ Γ Y s) Z / s ^ Fintype.card ι)
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) ^ Fintype.card ι * Real.sqrt G.det)) := by
  obtain ⟨Γ, β, W, hW, hWo, a, c, hac, hΓ, hβ, hstart, hinv, hode⟩ :=
    exists_contMDiffOn_reducedEulerFamily g T x Z₀ U hU hchart h0 hG hR
  let V := Ioo a c ×ˢ W
  have hV : IsOpen V := isOpen_Ioo.prod hWo
  let φ (p : ℝ × E) := reducedEndpointDisplacement β p.2 p.1
  let D (p : ℝ × E) := fderiv ℝ (fun Z ↦ φ (p.1, Z)) p.2
  let m (p : ℝ × E) := squareTimeChartMetric g T x (p.1, (β p.2 p.1).1)
  let A (p : ℝ × E) : Matrix ι ι ℝ := Matrix.of fun i j ↦ m p (D p (b i)) (D p (b j))
  obtain ⟨hφ, hD, hA⟩ := reducedEndpoint_displacement_gram_regular g T x b hWo hac hβ hG
    (fun p hp ↦ ((hode p.2 hp.2).2.1 p.1 hp.1).1)
  have hΓ' : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun p : ℝ × E ↦ Γ p.2 p.1) V :=
    hΓ.comp (ContinuousLinearEquiv.prodComm ℝ ℝ E).contDiff.contMDiff.contMDiffOn
      (mapsTo_swap_prod _ _)
  have hzero Z := endpoint_initial_gram g T x b (fun Y ↦ (hstart Y).2) Z
  have hdata (p : ℝ × E) (hp : p ∈ V) :
      HasFDerivAt (fun Z ↦ extChartAt I x (Γ Z p.1)) (p.1 • D p) p.2 ∧
      (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g (T - p.1 ^ 2)).toRiemannianMetric⟩
       TauCeti.riemannianJacobian (I := I) b (fun Z ↦ Γ Z p.1) p.2) =
        |p.1| ^ Fintype.card ι * Real.sqrt (A p).det := by
    have htarget Y (hY : Y ∈ W) := hchart _ ((hode Y hY).2.1 p.1 hp.1).1
    have hcoord Y (hY : Y ∈ W) : extChartAt I x (Γ Y p.1) = (β Y p.1).1 := by
      rw [hinv, (extChartAt I x).right_inv (htarget Y hY)]
    have hd : HasFDerivAt (fun Z ↦ extChartAt I x (Γ Z p.1)) (p.1 • D p) p.2 :=
      hasFDerivAt_reducedEulerEndpoint _ _ (hWo.mem_nhds hp.2) hac hp.1
        ((hφ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)) hcoord
        (fun Y ↦ congrArg Prod.fst (hstart Y).2)
        (fun Y hY r hr ↦ ((hode Y hY).2.1 r hr).2)
    have hc : ContinuousAt (fun q : ℝ × E ↦ Γ q.2 q.1) (p.1, p.2) :=
      (hΓ'.contMDiffAt (hV.mem_nhds hp)).continuousAt
    have hcont : ContinuousAt (fun Y ↦ Γ Y p.1) p.2 :=
      hc.comp (continuous_const.prodMk continuous_id).continuousAt
    have hs := hinv p.2 p.1 ▸ (extChartAt I x).map_target (htarget p.2 hp.2)
    refine ⟨hd, (g (T - p.1 ^ 2)).riemannianJacobian_eq_abs_pow_mul_sqrt_det b hcont hs hd.fderiv
      fun i j ↦ ?_⟩
    simp only [A, m, Matrix.of_apply, squareTimeChartMetric_apply, hcoord p.2 hp.2]
  refine ⟨Γ, β, V, D, A, W, a, c, hW, hWo, hac, rfl, hΓ', hD, hA,
    fun Z _ ↦ hzero Z, ?_, ?_⟩
  · intro p hp
    obtain ⟨hv, hphase, huniq⟩ := hode p.2 hp.2
    exact ⟨(hstart _).1, hv, (hstart _).2, hinv _ _, (hphase _ hp.1).1, (hphase _ hp.1).2,
      huniq, rfl, fun _ _ ↦ rfl, (hdata p hp).1, (hdata p hp).2⟩
  · intro Z hZ
    rw [← (hzero Z).2.2]
    have hN := hV.mem_nhds (show (0, Z) ∈ V from ⟨hac, hZ⟩)
    have hpair : Tendsto (fun s : ℝ ↦ (s, Z)) (𝓝[>] 0) (𝓝 (0, Z)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ((hA.continuousAt hN).tendsto.comp hpair).div_pow_of_eventuallyEq_abs_pow_mul_sqrt_det
      ?_
    exact (hpair.eventually_mem hN).mono fun s hs ↦ (hdata (s, Z) hs).2

end TauCeti.Manifold

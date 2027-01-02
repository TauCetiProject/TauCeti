/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Exponential.EndpointCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.ReducedPhase.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Exponential.Action
import TauCeti.Geometry.RicciFlow.ReducedAction.Chart.Density
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Gram
import TauCeti.Analysis.Calculus.FDeriv.Det.Sqrt
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Determinant.Sqrt

/-!
# Short-time Jacobian of the reduced Euler endpoint

The derivative of the velocity-to-endpoint map in a spatial chart has a factor of the signed
square-root time. Removing that factor gives a continuous derivative equal to twice the identity
at zero. In any finite basis, the resulting Gram matrix at zero is `4 • G`, where `G` is the Gram
matrix for the terminal metric at the initial point. At each velocity in the local family the
normalized Jacobian tends to `2 ^ dim * √(det G)` as `s → 0⁺`. For an orthonormal basis this
reduces to `2 ^ dim`, the initial Jacobian factor in the Gaussian limit for reduced volume.
For the same local Euler curves, weighting by the exponential of the negative normalized
action gives a positive density at sufficiently small positive times, with a Gaussian limit
and a logarithmic derivative given by half the normalized Gram trace rate minus the
derivative of the normalized action.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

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
    {β : E → ℝ → E × E} (Z : E) (hstart : ∀ᶠ Y in 𝓝 Z,
      β Y 0 = (extChartAt I x x, (2 : ℝ) • Y)) :
    let D := fderiv ℝ (fun Y ↦ reducedEndpointDisplacement β Y 0) Z
    let A := Matrix.of fun i j ↦
      squareTimeChartMetric g T x (0, (β Z 0).1) (D (b i)) (D (b j))
    let G := Matrix.of fun i j ↦ (g T).inner x (b i) (b j)
    D = (2 : ℝ) • ContinuousLinearMap.id ℝ E ∧
      A = (4 : ℝ) • G ∧ Real.sqrt A.det = (2 : ℝ) ^ Fintype.card ι * Real.sqrt G.det := by
  intro D A G
  have hD : D = (2 : ℝ) • ContinuousLinearMap.id ℝ E :=
    (hasFDerivAt_reducedEndpointDisplacement_zero (β := β)
      (hstart.mono fun _ h ↦ congrArg Prod.snd h)).fderiv
  have hA : A = (4 : ℝ) • G := by
    simp only [A, hD, squareTimeChartMetric_apply, hstart.self_of_nhds,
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
    (hstart : ∀ Y ∈ W, (β Y 0).1 = extChartAt I x x)
    (hode : ∀ Y ∈ W, ∀ r ∈ Ioo a c, HasDerivAt (β Y) (reducedPhase G R (r, β Y r)) r) :
    HasFDerivAt (fun Y ↦ extChartAt I x (Γ Y s))
      (s • fderiv ℝ (fun Y ↦ reducedEndpointDisplacement β Y s) Z) Z := by
  have hdφ := (hasFDerivAt_timeSlice hφ).differentiableAt.hasFDerivAt
  refine (hdφ.const_smul s |>.const_add (extChartAt I x x)).congr_of_eventuallyEq ?_
  filter_upwards [hW] with Y hY
  rw [hcoord Y hY, ← hstart Y hY]
  exact fst_eq_add_smul_reducedEndpointDisplacement ordConnected_Ioo h0 hs
    (hode Y hY) (fun _ _ ↦ reducedPhase_fst _ _ _)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem reducedEndpoint_displacement_gram_regular {ι : Type*} [Fintype ι]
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
    ContDiffOn ℝ ∞ φ V ∧ ContDiffOn ℝ ∞ D V ∧
      ContDiffOn ℝ ∞ (fun p ↦ Matrix.of fun i j ↦ m p (D p (b i)) (D p (b j))) V := by
  intro V φ D m
  have hφ : ContDiffOn ℝ ∞ φ V :=
    contDiffOn_reducedEndpointDisplacement_time_fst hWo hac hβ.snd
  have hD : ContDiffOn ℝ ∞ D V := hφ.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen
    (uniqueDiffOn_Ioo a c) hWo (by simp)
  have hm : ContDiffOn ℝ ∞ m V := hG.comp
    (contDiffOn_fst.prodMk (hβ.fst.comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn (mapsTo_swap_prod _ _))) hU
  have hentries : ContDiffOn ℝ ∞ (fun p i j ↦ m p (D p (b i)) (D p (b j))) V :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
      (hm.clm_apply (hD.clm_apply contDiffOn_const)).clm_apply (hD.clm_apply contDiffOn_const)
  let e : (ι → ι → ℝ) ≃L[ℝ] Matrix ι ι ℝ := Matrix.ofContinuousLinearEquiv ℝ
  exact ⟨hφ, hD, by simpa only [e, Matrix.coe_ofContinuousLinearEquiv, Function.comp_def] using
    e.contDiff.comp_contDiffOn hentries⟩

private theorem reducedEuler_endpoint_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (b : Module.Basis ι ℝ E)
    {Γ : E → ℝ → M} {β : E → ℝ → E × E} {W : Set E} {a c : ℝ}
    (hW : IsOpen W) (hac : 0 ∈ Ioo a c)
    (hΓ : ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (fun z : E × ℝ ↦ Γ z.1 z.2) (W ×ˢ Ioo a c))
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ reducedEndpointDisplacement β p.2 p.1)
      (Ioo a c ×ˢ W))
    (hstart : ∀ Z ∈ W, (β Z 0).1 = extChartAt I x x)
    (hphase : ∀ Z ∈ W, ∀ s ∈ Ioo a c, Γ Z s = (extChartAt I x).symm (β Z s).1 ∧
      (β Z s).1 ∈ (extChartAt I x).target ∧ HasDerivAt (β Z) (reducedPhase
        (squareTimeChartMetric g T x) (squareTimeChartScalar g T x) (s, β Z s)) s)
    (p : ℝ × E) (hp : p ∈ Ioo a c ×ˢ W) :
    let D := fderiv ℝ (fun Y ↦ reducedEndpointDisplacement β Y p.1) p.2
    let A := Matrix.of fun i j ↦ squareTimeChartMetric g T x (p.1, (β p.2 p.1).1)
      (D (b i)) (D (b j))
    HasFDerivAt (fun Z ↦ extChartAt I x (Γ Z p.1)) (p.1 • D) p.2 ∧
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - p.1 ^ 2)).toRiemannianMetric⟩
     TauCeti.riemannianJacobian (I := I) b (fun Z ↦ Γ Z p.1) p.2) =
      |p.1| ^ Fintype.card ι * Real.sqrt A.det := by
  intro D A
  have hcoord Y (hY : Y ∈ W) : extChartAt I x (Γ Y p.1) = (β Y p.1).1 := by
    rw [(hphase Y hY p.1 hp.1).1, (extChartAt I x).right_inv (hphase Y hY p.1 hp.1).2.1]
  have hd := hasFDerivAt_reducedEulerEndpoint _ _ (hW.mem_nhds hp.2) hac hp.1
    ((hφ.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds hp)).differentiableAt (by simp)) hcoord
    hstart (fun Y hY r hr ↦ (hphase Y hY r hr).2.2)
  have hcont : ContinuousAt (fun Y ↦ Γ Y p.1) p.2 :=
    (hΓ.contMDiffAt ((hW.prod isOpen_Ioo).mem_nhds ⟨hp.2, hp.1⟩)).continuousAt.comp
    (continuous_id.prodMk continuous_const).continuousAt
  have h := hphase p.2 hp.2 p.1 hp.1
  have hx := h.1 ▸ (extChartAt I x).map_target h.2.1
  refine ⟨hd, (g (T - p.1 ^ 2)).riemannianJacobian_eq_abs_pow_mul_sqrt_det b hcont hx hd.fderiv
    fun i j ↦ ?_⟩
  simp only [A, D, Matrix.of_apply, squareTimeChartMetric_apply, hcoord p.2 hp.2]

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
  have hzero Z := endpoint_initial_gram g T x b Z (.of_forall fun Y ↦ (hstart Y).2)
  have hdata := reducedEuler_endpoint_data g T x b hWo hac hΓ hφ
    (fun Y _ ↦ congrArg Prod.fst (hstart Y).2) fun Y hY r hr ↦
      let h := (hode Y hY).2.1 r hr
      ⟨hinv _ _, hchart _ h.1, h.2⟩
  refine ⟨Γ, β, V, D, A, W, a, c, hW, hWo, hac, rfl, hΓ', hD.continuousOn, hA.continuousOn,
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
    have hlim := (hA.continuousOn.continuousAt hN).tendsto.comp hpair
    refine hlim.div_pow_of_eventuallyEq_abs_pow_mul_sqrt_det ?_
    exact (hpair.eventually_mem hN).mono fun s hs ↦ (hdata (s, Z) hs).2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reduced action weight times the Riemannian Jacobian, with the square-time power
removed. At positive square time `s` this is the density in terminal velocity coordinates
at backward time `s²`, before multiplication by the constant Gaussian normalization.
For positive dimension the quotient at zero is zero by convention; the Gaussian is a
right limit along the local Euler family. -/
def weightedReducedActionJacobian
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) (Z : E) (s : ℝ) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
  Real.exp (-(regularizedReducedAction I g T (Γ Z) 0 s / (2 * s))) *
    (TauCeti.riemannianJacobian (I := I) b (fun Y ↦ Γ Y s) Z / s ^ Fintype.card ι)

/-- The action weight and normalized Riemannian Jacobian defining the local density. -/
theorem weightedReducedActionJacobian_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) (Z : E) (s : ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
    weightedReducedActionJacobian g T b Γ Z s =
      Real.exp (-(regularizedReducedAction I g T (Γ Z) 0 s / (2 * s))) *
        (TauCeti.riemannianJacobian (I := I) b (fun Y ↦ Γ Y s) Z / s ^ Fintype.card ι) :=
  (rfl)

/-- The weighted Riemannian Jacobian is nonnegative at nonnegative square time. -/
theorem weightedReducedActionJacobian_nonneg
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) (Z : E) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ weightedReducedActionJacobian g T b Γ Z s := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
  exact mul_nonneg (Real.exp_pos _).le
    (div_nonneg (riemannianJacobian_nonneg (I := I) b (fun Y ↦ Γ Y s) Z) (pow_nonneg hs _))

/-- In positive dimension the normalized quotient at zero square time is zero. -/
@[simp] theorem weightedReducedActionJacobian_zero [Nonempty ι]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) (Z : E) :
    weightedReducedActionJacobian g T b Γ Z 0 = 0 := by
  simp [weightedReducedActionJacobian, zero_pow (Fintype.card_ne_zero : Fintype.card ι ≠ 0)]

private theorem weightedReducedActionJacobian_eq
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) (Z : E) {s : ℝ}
    (hs : 0 < s) (A : Matrix ι ι ℝ)
    (hJ : (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
     TauCeti.riemannianJacobian (I := I) b (fun Y ↦ Γ Y s) Z) =
      |s| ^ Fintype.card ι * Real.sqrt A.det) :
    weightedReducedActionJacobian g T b Γ Z s =
      Real.exp (-(regularizedReducedAction I g T (Γ Z) 0 s / (2 * s))) * Real.sqrt A.det := by
  simp only [weightedReducedActionJacobian, hJ, abs_of_pos hs,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]

private theorem tendsto_weightedReducedActionJacobian_of_extension
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T : ℝ} {b : Module.Basis ι ℝ E} {Γ : E → ℝ → M} {Z : E}
    {a c : ℝ} {F : ℝ → ℝ} (hac : 0 ∈ Ioo a c) (hF : ContinuousOn F (Ioo a c))
    (heq : ∀ s ∈ Ioo a c, 0 < s → weightedReducedActionJacobian g T b Γ Z s = F s) :
    Tendsto (weightedReducedActionJacobian g T b Γ Z) (𝓝[>] 0) (𝓝 (F 0)) := by
  have hN := Ioo_mem_nhds hac.1 hac.2
  refine (hF.continuousAt hN).continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with s hs0 hs
  exact (heq s hs hs0).symm

private theorem weightedReducedActionJacobian_hasDerivAt
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (b : Module.Basis ι ℝ E) (Γ : E → ℝ → M) (Z : E) {a c : ℝ}
    {A : ℝ → Matrix ι ι ℝ} (hac : 0 ∈ Ioo a c) (hA : ContDiffOn ℝ ∞ A (Ioo a c))
    (hpos : 0 < (A 0).det)
    (hden : ContinuousOn (regularizedReducedActionDensity g T (Γ Z)) (Ioo a c))
    (hfactor : ∀ s ∈ Ioo a c, 0 < s → weightedReducedActionJacobian g T b Γ Z s =
      Real.exp (-(regularizedReducedAction I g T (Γ Z) 0 s / (2 * s))) * Real.sqrt (A s).det) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (A s).det ∧ 0 < weightedReducedActionJacobian g T b Γ Z s ∧
      HasDerivAt (weightedReducedActionJacobian g T b Γ Z)
        (weightedReducedActionJacobian g T b Γ Z s *
          (((A s)⁻¹ * deriv A s).trace / 2 -
            (regularizedReducedActionDensity g T (Γ Z) s -
              regularizedReducedAction I g T (Γ Z) 0 s / (2 * s) * 2) / (2 * s))) s := by
  have hN := Ioo_mem_nhds hac.1 hac.2
  have hdet : ContinuousAt (fun s ↦ (A s).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp (hA.continuousOn.continuousAt hN)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN,
    mem_nhdsWithin_of_mem_nhds (hdet.eventually (lt_mem_nhds hpos))] with s hs0 hs hd
  have hds := (hA.contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
  refine ⟨hd, by rw [hfactor s hs hs0]; exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hd), ?_⟩
  rw [hfactor s hs hs0]
  have haction := hasDerivAt_regularizedReducedAction_div_two_mul g T (Γ Z) hs0.ne'
    (hden.mono (ordConnected_Ioo.uIcc_subset hac hs)).intervalIntegrable
    (Ioo_mem_nhds hs.1 hs.2) hden
  refine (hds.hasDerivAt.exp_neg_mul_sqrt_matrix_det hd.ne' haction).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2, lt_mem_nhds hs0] with r hr hr0
  exact hfactor r hr hr0

/-- A single local Euler family gives a competitor density for bounding reduced volume. The
weight uses the curves' normalized actions, not reduced distance. The density extends jointly
continuously with the Gaussian value at zero. For each velocity near `Z₀`, its logarithmic
derivative at sufficiently small positive square times is half the normalized Gram trace rate
minus the derivative of the normalized action. No minimizing property is assumed. -/
theorem exists_reducedEulerFamily_weightedJacobian
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (Z₀ : E) (b : Module.Basis ι ℝ E)
    (U : Set (ℝ × E)) (hU : U ∈ 𝓝 (0, extChartAt I x x))
    (hchart : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x))
    (hG : ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) U)
    (hR : ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) U) :
    ∃ (Γ : E → ℝ → M) (β : E → ℝ → E × E) (F : E → ℝ → ℝ) (W : Set E) (a c : ℝ),
      IsOpen W ∧ Z₀ ∈ W ∧ 0 ∈ Ioo a c ∧
      ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (fun z : E × ℝ ↦ Γ z.1 z.2) (W ×ˢ Ioo a c) ∧
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ β z.1 z.2) (W ×ˢ Ioo a c) ∧
      (∀ Z ∈ W, Γ Z 0 = x ∧ curveVelocity I (Γ Z) 0 = (2 : ℝ) • Z ∧
        β Z 0 = (extChartAt I x x, (2 : ℝ) • Z)) ∧
      (∀ Z ∈ W, ∀ s ∈ Ioo a c, Γ Z s = (extChartAt I x).symm (β Z s).1 ∧
        (β Z s).1 ∈ (extChartAt I x).target ∧ (s, (β Z s).1) ∈ U ∧
        HasDerivAt (β Z) (reducedPhase (squareTimeChartMetric g T x)
          (squareTimeChartScalar g T x) (s, β Z s)) s) ∧
      (∀ Z ∈ W, ∀ s ∈ Ioo a c, 0 ≤ s → IsReducedActionPath I g T s x (Γ Z s) (Γ Z)) ∧
      ContinuousOn (fun p : E × ℝ ↦ F p.1 p.2) (W ×ˢ Ioo a c) ∧
      (∀ Z ∈ W, F Z 0 = Real.exp (-((g T).inner x Z Z)) * ((2 : ℝ) ^ Fintype.card ι *
        Real.sqrt (Matrix.of fun i j ↦ (g T).inner x (b i) (b j)).det)) ∧
      (∀ Z ∈ W, ∀ s ∈ Ioo a c, 0 < s → weightedReducedActionJacobian g T b Γ Z s = F Z s) ∧
      ∀ Z ∈ W, let D := fun s ↦ fderiv ℝ (fun Y ↦ reducedEndpointDisplacement β Y s) Z
        let A := fun s ↦ Matrix.of fun i j ↦ squareTimeChartMetric g T x (s, (β Z s).1)
          (D s (b i)) (D s (b j))
        Tendsto (weightedReducedActionJacobian g T b Γ Z) (𝓝[>] 0)
          (𝓝 (Real.exp (-((g T).inner x Z Z)) * ((2 : ℝ) ^ Fintype.card ι *
            Real.sqrt (Matrix.of fun i j ↦ (g T).inner x (b i) (b j)).det))) ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (A s).det ∧ 0 < weightedReducedActionJacobian g T b Γ Z s ∧
          HasDerivAt (weightedReducedActionJacobian g T b Γ Z)
            (weightedReducedActionJacobian g T b Γ Z s *
              (((A s)⁻¹ * deriv A s).trace / 2 -
                (regularizedReducedActionDensity g T (Γ Z) s -
                  regularizedReducedAction I g T (Γ Z) 0 s / (2 * s) * 2) / (2 * s))) s := by
  obtain ⟨Γ, β, L, W, a, c, hW, hZ₀, hac, hΓ, hβ, hL, hzero, hphase, hact, hpaths, _⟩ :=
    exists_reducedEulerFamily_normalizedAction g T x Z₀ U hU hchart hG hR
  let D (p : ℝ × E) := fderiv ℝ (fun Y ↦ reducedEndpointDisplacement β Y p.1) p.2
  let A (p : ℝ × E) : Matrix ι ι ℝ := Matrix.of fun i j ↦
    squareTimeChartMetric g T x (p.1, (β p.2 p.1).1) (D p (b i)) (D p (b j))
  let F (Z : E) (s : ℝ) := Real.exp (-L Z s) * Real.sqrt (A (s, Z)).det
  obtain ⟨hφ, _, hgram⟩ := reducedEndpoint_displacement_gram_regular g T x b hW hac hβ hG
    (fun p hp ↦ (hphase p.2 hp.2 p.1 hp.1).2.2.1)
  have hF : ContinuousOn F.uncurry (W ×ˢ Ioo a c) :=
    hL.continuousOn.neg.rexp.mul ((continuous_id.matrix_det.continuousOn.comp
      (hgram.continuousOn.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _))
      (mapsTo_image _ _)).sqrt)
  have hA₀ Z (hZ : Z ∈ W) := endpoint_initial_gram g T x b Z
    (mem_of_superset (hW.mem_nhds hZ) fun Y hY ↦ (hzero Y hY).2.1)
  have hdata := reducedEuler_endpoint_data g T x b hW hac hΓ hφ
    (fun Y hY ↦ congrArg Prod.fst (hzero Y hY).2.1)
    (fun Y hY r hr ↦ let h := hphase Y hY r hr; ⟨h.1, h.2.1, h.2.2.2⟩)
  have hfactor Z (hZ : Z ∈ W) (s : ℝ) (hs : s ∈ Ioo a c) (hs0 : 0 < s) :=
    weightedReducedActionJacobian_eq g T b Γ Z hs0 (A (s, Z)) (hdata (s, Z) ⟨hs, hZ⟩).2
  have heq Z (hZ : Z ∈ W) s (hs : s ∈ Ioo a c) (hs0 : 0 < s) :
      weightedReducedActionJacobian g T b Γ Z s = F Z s := by
    rw [hfactor Z hZ s hs hs0, hact Z hZ s hs,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hs0.ne')]
  refine ⟨Γ, β, F, W, a, c, hW, hZ₀, hac, hΓ, hβ, fun Z hZ ↦
    ⟨(hzero Z hZ).1, (hzero Z hZ).2.2.1, (hzero Z hZ).2.1⟩,
    hphase, hpaths, hF, fun Z hZ ↦ ?_, heq, ?_⟩
  · simp only [F, A, D, (hzero Z hZ).2.2.2, (hA₀ Z hZ).2.2]
  intro Z hZ D' A'
  constructor
  · simpa only [F, A, D, (hzero Z hZ).2.2.2, (hA₀ Z hZ).2.2] using
      tendsto_weightedReducedActionJacobian_of_extension hac (hF.uncurry_left Z hZ) (heq Z hZ)
  have hden := contDiffOn_regularizedReducedActionDensity_of_chart g T x isOpen_Ioo hG hR hβ
    (fun Y hY s hs ↦ by
      obtain ⟨he, ht, hu, hd⟩ := hphase Y hY s hs
      refine ⟨he, ht, hu, ?_⟩
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', reducedPhase_fst] using
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s hd)
  refine weightedReducedActionJacobian_hasDerivAt g T b Γ Z (A := A') hac
    (hgram.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs ↦ ⟨hs, hZ⟩))
    ?_ (hden.continuousOn.uncurry_left
      (f := fun Y ↦ regularizedReducedActionDensity g T (Γ Y)) Z hZ)
    (hfactor Z hZ)
  dsimp only [A', D']
  rw [(hA₀ Z hZ).2.1, Matrix.det_smul]
  let b' : Module.Basis ι ℝ (TangentSpace I x) := b
  exact mul_pos (pow_pos (by norm_num) _) ((g T).posDef_matrix_inner x b'.linearIndependent).det_pos

end TauCeti.Manifold

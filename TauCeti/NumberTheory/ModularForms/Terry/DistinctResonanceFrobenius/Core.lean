/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.DistinctResonanceFrobenius.AnalyticContinuation
/-!
# Fundamental systems on the logarithm cover
The background is TauCetiRoadmap,
`PrincipalPartsOfVectorValuedModularForms/README.md`, §1.2b, "Direct log-free argument for the
semisimple branch". This file constructs invertible fundamental matrices on the logarithm cover
of a punctured disc and proves that they have a constant invertible right deck law, which is the
deck operator that §1.2b's eigenfunction descent acts by. The Levelt factorization itself, the
normalized deck logarithm, a generic Frobenius expansion and any prescribed modular automorphy
law are separate targets and are not claimed here.
-/
public noncomputable section
open Complex Matrix
open scoped Matrix Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
namespace TauCeti
namespace DistinctResonanceFrobenius
/-! ## The logarithm cover and its fundamental matrices -/

section CoverConstruction

variable {d : ℕ}

/-- The logarithm cover of the punctured disc `0 < ‖q‖ < R`, represented by `q = exp z`. -/
@[expose] def coverRegion (R : ℝ) : Set ℂ :=
  {z | z.re < Real.log R}

/-- The exponential half-plane is open. -/
theorem isOpen_coverRegion (R : ℝ) : IsOpen (coverRegion R) := by
  change IsOpen {z : ℂ | z.re < Real.log R}
  exact isOpen_lt Complex.continuous_re continuous_const

/-- The exponential half-plane is convex. -/
theorem convex_coverRegion (R : ℝ) : Convex ℝ (coverRegion R) := by
  exact convex_halfSpace_re_lt (Real.log R)

/-- The half-plane is simply connected. -/
theorem isSimplyConnected_coverRegion (R : ℝ) : IsSimplyConnected (coverRegion R) := by
  let : ContractibleSpace (coverRegion R) :=
    (convex_coverRegion R).contractibleSpace
      ⟨(Real.log R - 1 : ℝ), by change Real.log R - 1 < Real.log R; linarith⟩
  change SimplyConnectedSpace (coverRegion R)
  infer_instance

/-- A canonical point one real unit inside the cover half-plane. -/
def coverBase (R : ℝ) : ℂ :=
  (Real.log R - 1 : ℝ)

@[simp]
theorem coverBase_mem (R : ℝ) : coverBase R ∈ coverRegion R := by
  change Real.log R - 1 < Real.log R
  linarith

/-- Every cover point exponentiates into the open disc of radius `R`. -/
theorem norm_exp_lt_radius {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ∈ coverRegion R) :
    ‖exp z‖ < R := by
  rw [Complex.norm_exp, ← Real.exp_log hR]
  exact Real.exp_lt_exp.mpr hz

/-- A full fundamental matrix on the logarithm cover.  In particular, `represents` records the
required existence and uniqueness of the constant coordinate vector for every analytic solution;
it is a conclusion to be constructed, rather than an input to the generic theorem. -/
structure CoverFundamental (R : ℝ) (A : ℂ → Matrix (Fin d) (Fin d) ℂ) where
  /-- The constructed fundamental matrix on the logarithm cover. -/ Y : ℂ → Matrix (Fin d) (Fin d) ℂ
  isSolution : ∀ z ∈ coverRegion R,
    HasDerivAt Y (A (exp z) * Y z) z
  det_ne_zero : ∀ z ∈ coverRegion R, (Y z).det ≠ 0
  represents : ∀ y : ℂ → Fin d → ℂ,
    (∀ z ∈ coverRegion R, HasDerivAt y (A (exp z) *ᵥ y z) z) →
      ∃! c : Fin d → ℂ, ∀ z ∈ coverRegion R, y z = Y z *ᵥ c
/-- The multiset of deck eigenvalues equals the multiset of residue eigenvalues mapped by
`α ↦ exp (2πiα)`, counting algebraic multiplicities. -/
@[expose] def MonodromySpectrumMatchesResidue
    (A₀ M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (Matrix.charpoly M).roots =
    (Matrix.charpoly A₀).roots.map (fun α => exp (2 * (Real.pi : ℂ) * I * α))
/-- Exact right deck monodromy of a cover fundamental matrix. -/
structure DeckMonodromy {R : ℝ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (F : CoverFundamental R A) where
  /-- The exact right deck matrix. -/ M : Matrix (Fin d) (Fin d) ℂ
  law : ∀ z ∈ coverRegion R,
    F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * M
/-- Analytic coefficients for a matrix system on a disc about zero. -/
structure AnalyticSystemInput (d : ℕ) where
  /-- Radius of the analytic coefficient disc. -/
  R : ℝ
  /-- The coefficient disc has positive radius. -/
  radius_pos : 0 < R
  /-- The actual analytic coefficient matrix. -/
  A : ℂ → Matrix (Fin d) (Fin d) ℂ
  /-- The coefficient matrix is analytic throughout the disc. -/
  analytic : AnalyticOnNhd ℂ A (Metric.ball 0 R)

/-- Pull the punctured-disc coefficient matrix back to the universal logarithm cover. -/
def AnalyticSystemInput.coverCoefficient (input : AnalyticSystemInput d) (z : ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  input.A (exp z)

/-- The pulled-back coefficient matrix is analytic throughout the cover half-plane. -/
theorem AnalyticSystemInput.analytic_coverCoefficient (input : AnalyticSystemInput d) :
    AnalyticOnNhd ℂ input.coverCoefficient (coverRegion input.R) := by
  intro z hz
  have hq : exp z ∈ Metric.ball (0 : ℂ) input.R := by
    simpa [Metric.mem_ball, dist_zero_left] using norm_exp_lt_radius input.radius_pos hz
  change AnalyticAt ℂ (fun w => input.A (exp w)) z
  exact (input.analytic (exp z) hq).comp analyticAt_id.cexp

/-- Construct a global cover solution with any prescribed matrix value at any cover point. -/
theorem AnalyticSystemInput.exists_global_cover_matrix_at (input : AnalyticSystemInput d)
    {a : ℂ} (ha : a ∈ coverRegion input.R) (V : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (coverRegion input.R) ∧
      (∀ z ∈ coverRegion input.R,
        iteratedDeriv 1 Y z = input.coverCoefficient z * Y z) ∧
      Y a = V := by
  obtain ⟨r, hr, hrU, Y₀, hY₀an, hY₀ode, hY₀base⟩ :=
    exists_local_matrix_solution (isOpen_coverRegion input.R)
      input.analytic_coverCoefficient ha V
  have hY₀germ : IsMatrixSolutionGerm input.coverCoefficient (coverRegion input.R)
      a Y₀ :=
    (isMatrixSolutionGerm_of_hasDerivAt Metric.isOpen_ball hY₀an hY₀ode
      (Metric.mem_ball_self hr)).mono hrU
  obtain ⟨Y, hYan, hYode, hYY₀⟩ :=
    hY₀germ.exists_global (isOpen_coverRegion input.R)
      (isSimplyConnected_coverRegion input.R) input.analytic_coverCoefficient
  refine ⟨Y, hYan, hYode, ?_⟩
  exact hYY₀.eq_of_nhds.trans hY₀base

/-- Identity-normalized specialization at the canonical base point. -/
theorem AnalyticSystemInput.exists_global_cover_matrix (input : AnalyticSystemInput d) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (coverRegion input.R) ∧
      (∀ z ∈ coverRegion input.R,
        iteratedDeriv 1 Y z = input.coverCoefficient z * Y z) ∧
      Y (coverBase input.R) = 1 :=
  input.exists_global_cover_matrix_at (coverBase_mem input.R) 1

/-- Derivative-form version of the constructed global cover matrix. -/
theorem AnalyticSystemInput.exists_global_cover_matrix_hasDerivAt
    (input : AnalyticSystemInput d) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (coverRegion input.R) ∧
      (∀ z ∈ coverRegion input.R,
        HasDerivAt Y (input.coverCoefficient z * Y z) z) ∧
      Y (coverBase input.R) = 1 := by
  obtain ⟨Y, hYan, hYode, hYbase⟩ := input.exists_global_cover_matrix
  refine ⟨Y, hYan, fun z hz => ?_, hYbase⟩
  rw [← hYode z hz]
  rw [iteratedDeriv_one]
  exact (hYan z hz).differentiableAt.hasDerivAt

/-- The pulled-back coefficient entries are continuous on the cover half-plane. -/
theorem AnalyticSystemInput.continuousOn_coverCoefficient (input : AnalyticSystemInput d)
    (i j : Fin d) :
    ContinuousOn (fun z => input.coverCoefficient z i j) (coverRegion input.R) := by
  intro z hz
  have hc : ContinuousAt input.coverCoefficient z :=
    (input.analytic_coverCoefficient z hz).continuousAt
  exact (continuousAt_pi.1 (continuousAt_pi.1 hc i) j).continuousWithinAt

/-- Every cover solution has unique constant coordinates in an identity-normalized global matrix
solution. -/
theorem AnalyticSystemInput.unique_coordinates
    (input : AnalyticSystemInput d) {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : ∀ z ∈ coverRegion input.R,
      HasDerivAt Y (input.coverCoefficient z * Y z) z)
    (hYbase : Y (coverBase input.R) = 1)
    (y : ℂ → Fin d → ℂ)
    (hy : ∀ z ∈ coverRegion input.R,
      HasDerivAt y (input.coverCoefficient z *ᵥ y z) z) :
    ∃! c : Fin d → ℂ, ∀ z ∈ coverRegion input.R, y z = Y z *ᵥ c :=
  exists_unique_mulVec_coordinates (isOpen_coverRegion input.R)
    (convex_coverRegion input.R).isPreconnected input.continuousOn_coverCoefficient hY
    (coverBase_mem input.R) (by simp [hYbase]) y hy

/-- The identity-normalized global cover matrix is nonsingular.  The proof constructs a right
inverse from globally normalized solutions, then takes determinants. -/
theorem AnalyticSystemInput.det_ne_zero
    (input : AnalyticSystemInput d) {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : ∀ z ∈ coverRegion input.R,
      HasDerivAt Y (input.coverCoefficient z * Y z) z)
    (hYbase : Y (coverBase input.R) = 1)
    {z : ℂ} (hz : z ∈ coverRegion input.R) : (Y z).det ≠ 0 := by
  obtain ⟨Z, hZan, hZode, hZz⟩ := input.exists_global_cover_matrix_at hz 1
  have hZ : ∀ w ∈ coverRegion input.R,
      HasDerivAt Z (input.coverCoefficient w * Z w) w := by
    intro w hw
    rw [← hZode w hw]
    rw [iteratedDeriv_one]
    exact (hZan w hw).differentiableAt.hasDerivAt
  have hcoord (j : Fin d) : ∃ c : Fin d → ℂ,
      ∀ w ∈ coverRegion input.R, (fun i => Z w i j) = Y w *ᵥ c := by
    apply (input.unique_coordinates hY hYbase (fun w i => Z w i j) ?_).exists
    intro w hw
    change HasDerivAt (fun w i => Z w i j)
      (fun i => ∑ k, input.coverCoefficient w i k * Z w k j) w
    exact HasDerivAt.matrixColumn (d := d) (hZ w hw) j
  choose c hc using hcoord
  let C : Matrix (Fin d) (Fin d) ℂ := fun i j => c j i
  have hright : Y z * C = 1 := by
    ext i j
    have hij := congrFun (hc j z hz).symm i
    change (Y z *ᵥ c j) i = (1 : Matrix (Fin d) (Fin d) ℂ) i j
    simpa [hZz] using hij
  exact Matrix.det_ne_zero_of_right_inverse hright

/-- The full invertible fundamental matrix on the universal logarithm cover, constructed without
assuming a fundamental solution, determinant bound or coordinate theorem. -/
theorem AnalyticSystemInput.exists_coverFundamental (input : AnalyticSystemInput d) :
    Nonempty (CoverFundamental input.R input.A) := by
  obtain ⟨Y, -, hY, hYbase⟩ := input.exists_global_cover_matrix_hasDerivAt
  exact ⟨{
    Y := Y
    isSolution := by simpa only [AnalyticSystemInput.coverCoefficient] using hY
    det_ne_zero := fun z hz => input.det_ne_zero hY hYbase hz
    represents := fun y hy => input.unique_coordinates hY hYbase y (by
      simpa only [AnalyticSystemInput.coverCoefficient] using hy) }⟩

/-- Construct the exact constant right deck matrix of a cover fundamental. Its spectral comparison
with the residue is a separate goal of the regular-singular analysis. -/
theorem CoverFundamental.exists_deckMatrix {R : ℝ}
    {A : ℂ → Matrix (Fin d) (Fin d) ℂ} (F : CoverFundamental R A) :
    ∃ M : Matrix (Fin d) (Fin d) ℂ, ∀ z ∈ coverRegion R,
      F.Y (z + 2 * (Real.pi : ℂ) * I) = F.Y z * M := by
  have hshift (j : Fin d) : ∀ z ∈ coverRegion R,
      HasDerivAt (fun w i => F.Y (w + 2 * (Real.pi : ℂ) * I) i j)
        (A (exp z) *ᵥ fun i => F.Y (z + 2 * (Real.pi : ℂ) * I) i j) z := by
    intro z hz
    change HasDerivAt (fun w i => F.Y (w + 2 * (Real.pi : ℂ) * I) i j)
      (fun i => ∑ k, A (exp z) i k * F.Y (z + 2 * (Real.pi : ℂ) * I) k j) z
    have hz' : z + 2 * (Real.pi : ℂ) * I ∈ coverRegion R := by
      simpa [coverRegion] using hz
    have ht : HasDerivAt (fun w : ℂ => w + 2 * (Real.pi : ℂ) * I) 1 z := by
      simpa using (hasDerivAt_id z).add_const (2 * (Real.pi : ℂ) * I)
    have houter : HasDerivAt F.Y
        (A (exp (z + 2 * (Real.pi : ℂ) * I)) * F.Y (z + 2 * (Real.pi : ℂ) * I))
        ((fun w : ℂ => w + 2 * (Real.pi : ℂ) * I) z) := by
      simpa using F.isSolution (z + 2 * (Real.pi : ℂ) * I) hz'
    have hcol := HasDerivAt.matrixColumn (d := d) houter j
    rw [Complex.exp_periodic] at hcol
    simpa only [Function.comp_def, one_smul, Matrix.mul_apply] using
      hcol.scomp_of_eq z ht rfl
  have hcoord (j : Fin d) : ∃ c : Fin d → ℂ, ∀ z ∈ coverRegion R,
      (fun i => F.Y (z + 2 * (Real.pi : ℂ) * I) i j) = F.Y z *ᵥ c :=
    (F.represents _ (hshift j)).exists
  choose c hc using hcoord
  let M : Matrix (Fin d) (Fin d) ℂ := fun i j => c j i
  refine ⟨M, fun z hz => ?_⟩
  ext i j
  exact congrFun (hc j z hz) i

end CoverConstruction
end DistinctResonanceFrobenius
end TauCeti

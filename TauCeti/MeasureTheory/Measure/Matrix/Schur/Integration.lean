/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.LexChamber
public import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Jacobian
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Patch
import TauCeti.MeasureTheory.Integral.Lebesgue.PositiveDensity
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.LexChamber
import TauCeti.MeasureTheory.Measure.Matrix.Charpoly.Discriminant
import TauCeti.MeasureTheory.Measure.Matrix.Schur.Basic
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Schur integration on complex matrices

Every complex square matrix with simple spectrum is unitarily similar to an upper triangular
matrix whose diagonal lists its eigenvalues in any prescribed order, and the conjugating unitary
is unique up to the diagonal torus. Fixing the order to be increasing for the lexicographic order
of `(Re z, Im z)` (the chamber `TauCeti.lexChamber`) makes the triangular form unique up to
conjugation by the torus. Integrating a unitarily conjugation-invariant test against Lebesgue
measure on the matrix entries then reduces to an integral over these triangular forms, weighted
by the squared Vandermonde of the diagonal
(`TauCeti.exists_lintegral_eq_mul_setLIntegral_schurMatrixEquiv`). This is the Schur change of
variables behind the complex Ginibre eigenvalue density.

The proof follows the self-adjoint spectral integration of
`TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration`. The Schur parametrization
is a local diffeomorphism near the diagonal matrix with entries `0, 1, …, n - 1` with Jacobian the
squared Vandermonde times an angular factor (`Matrix.UnitaryGroup.lintegral_image_schurMatrix`).
Over the whole chamber of lexicographically increasing diagonals and a small ball of angles it is
injective, and its image is a patch that every matrix with simple spectrum meets along the same
proportion of its unitary conjugates (the geometry of
`TauCeti.Analysis.Matrix.Eigenvalues.Schur.Patch`). Averaging over Haar measure on the unitary
group, which preserves Lebesgue measure
(`Matrix.UnitaryGroup.measurePreserving_conjStarAlgAut_volume`), the patch integral is a fixed
multiple of the full integral.

## References

* J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys. 6
  (1965), 440–449.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág,
  *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, AMS, 2009, §6.3.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2010, proof of Theorem 2.5.2.
-/

public section

noncomputable section

open MeasureTheory Matrix Set Matrix.UnitaryGroup Filter
open scoped ENNReal Topology

namespace TauCeti

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Frames" => unitaryGroup (Fin n) ℂ
local notation "Angles" => FinStrictUpper n → ℂ
local notation "Upper" => {ij : Fin n × Fin n // Prod.fst ij ≤ Prod.snd ij} → ℂ

/-! ### Schur patches -/

local notation "conj" => Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)

/-- The triangular matrix with upper triangular entries `a`. -/
local notation "tri" a => schurMatrixEquiv (a, (0 : FinStrictUpper n → ℂ))

/-- The diagonal entries of upper triangular coordinates. -/
private def dg (a : Upper) : Fin n → ℂ := fun i ↦ a ⟨(i, i), le_rfl⟩

private theorem measurableSet_dg_mem_lexChamber : MeasurableSet {a : Upper | dg a ∈ lexChamber n} :=
  measurableSet_lexChamber.preimage (continuous_pi fun _ ↦ continuous_apply _ :
    Continuous (dg (n := n))).measurable

/-- The patch over the lexicographic chamber: the Schur matrices at the identity frame whose
diagonal coordinates lie in the chamber and whose angles lie in `B`. -/
private def schurPatch (B : Set Angles) : Set Mat :=
  schurMatrix 1 '' ({a : Upper | dg a ∈ lexChamber n} ×ˢ B)

/-! ### Integration over the patch -/

/-- **Local Schur change of variables.** On an injective patch, Lebesgue measure on the matrices
is the product of the angular Jacobian on the angles and the squared Vandermonde on the
triangular coordinates; an invariant test only sees the triangular coordinates. -/
private theorem setLIntegral_schurPatch {B : Set Angles} (hB : MeasurableSet B)
    (hinj : InjOn (schurMatrix 1) ({a : Upper | dg a ∈ lexChamber n} ×ˢ B)) {g : Mat → ℝ≥0∞}
    (hg : Measurable g) (hinv : ∀ (U : Frames) (A : Mat), g (conj U A) = g A) :
    ∫⁻ A in schurPatch B, g A =
      (∫⁻ b in B, ENNReal.ofReal |(schurAngularFDeriv b).det|) *
        ∫⁻ a in {a : Upper | dg a ∈ lexChamber n},
          ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖a ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
            a ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2) * g (tri a) := by
  let S : Set Upper := {a | dg a ∈ lexChamber n}
  have hS : MeasurableSet S := measurableSet_dg_mem_lexChamber
  let w (a : Upper) : ℝ := ∏ ij : FinStrictUpper n, ‖a ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
    a ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2
  let F (a : Upper) : ℝ≥0∞ := ENNReal.ofReal (w a) * g (tri a)
  let G (b : Angles) : ℝ≥0∞ := ENNReal.ofReal |(schurAngularFDeriv b).det|
  have htri : Measurable fun a : Upper ↦ tri a := by
    have h := (schurMatrixMeasurableEquiv (ι := Fin n) (R := ℂ)).measurable.comp
      (measurable_id.prodMk (measurable_const : Measurable fun _ : Upper ↦ (0 : Angles)))
    simpa only [Function.comp_def, schurMatrixMeasurableEquiv_apply, id_eq] using h
  have hF : Measurable F :=
    ((by fun_prop : Continuous w).measurable.ennreal_ofReal).mul (hg.comp htri)
  have hG : Measurable G :=
    (continuous_det_schurAngularFDeriv (𝕜 := ℂ)).abs.measurable.ennreal_ofReal
  have hint : ∀ x ∈ S ×ˢ B, ENNReal.ofReal (|(schurAngularFDeriv x.2).det| *
      ∏ ij : FinStrictUpper n, ‖x.1 ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
        x.1 ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2) * g (schurMatrix 1 x) = F x.1 * G x.2 := by
    rintro ⟨a, b⟩ -
    rw [schurMatrix_apply, one_mul, hinv, ENNReal.ofReal_mul (abs_nonneg _)]
    dsimp only [F, G, w]
    ring
  rw [schurPatch, lintegral_image_schurMatrix 1 (hS.prod hB).nullMeasurableSet hinj,
    setLIntegral_congr_fun (hS.prod hB) hint, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hF.aemeasurable hG.aemeasurable, mul_comm]

/-- **Schur integration.** There is a positive finite constant `c` such that for every measurable
test `g` on complex `n × n` matrices that is invariant under unitary conjugation,
`∫ g = c ∫ ∏_{i<j} |aᵢᵢ - aⱼⱼ|² g(T(a)) da`, the integral running over the upper triangular
matrices `T(a)` with entries `a` whose diagonal is strictly increasing for the lexicographic order
of `(Re z, Im z)`, with Lebesgue measure on the upper triangular entries. -/
theorem exists_lintegral_eq_mul_setLIntegral_schurMatrixEquiv :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ g : Mat → ℝ≥0∞, Measurable g →
      (∀ (U : Frames) (A : Mat), g (Unitary.conjStarAlgAut ℂ Mat U A) = g A) →
      ∫⁻ A, g A = c * ∫⁻ a in {a : Upper | (fun i ↦ a ⟨(i, i), le_rfl⟩) ∈ lexChamber n},
        ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖a ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
          a ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2) *
          g (schurMatrixEquiv (a, (0 : FinStrictUpper n → ℂ))) := by
  obtain ⟨r, hr, hinj, hint⟩ :=
    exists_pos_injOn_schurMatrix_one_and_diagonal_mem_interior_image (n := n)
  let B := Metric.ball (0 : Angles) r
  -- `contDiff_schurMatrix` needs a norm on matrices, so continuity goes through the coordinates.
  have hcont : Continuous (schurMatrix (1 : Frames)) := by
    have h := (schurMatrixCLE (𝕜 := ℝ) (ι := Fin n) (R := ℂ)).continuous.comp
      (contDiff_schurCoordinates (1 : Frames) (k := 0)).continuous
    simpa only [Function.comp_def, schurMatrixCLE_apply, schurMatrixEquiv_schurCoordinates] using h
  have hP : MeasurableSet (schurPatch B) := (measurableSet_dg_mem_lexChamber.prod
    measurableSet_ball).image_of_continuousOn_injOn hcont.continuousOn hinj
  -- The frames of the patch: those in the torus cosets of the frames over `B`.
  let R : Set Frames := {W | ∃ b ∈ B, (schurFrame b)⁻¹ * W ∈ unitaryTorus (Fin n)}
  have hbase : (diagonal fun i : Fin n ↦ (i : ℂ)).diag ∈ lexChamber n := by
    rw [diag_diagonal]
    exact interior_subset
      (StrictMono.mem_interior_lexChamber_of_re fun i j hij ↦ by simpa using hij)
  have hR : {U : Frames | conj U (diagonal fun i : Fin n ↦ (i : ℂ)) ∈ schurPatch B} = R :=
    Set.ext (IsUpperTriangular.conjStarAlgAut_mem_image_schurMatrix_one_iff
      (blockTriangular_diagonal _) hbase B)
  have hq : 0 < haarProb Frames R := by
    rw [← hR]
    refine Measure.measure_pos_of_nonempty_interior _ ⟨1, mem_interior_iff_mem_nhds.2 ?_⟩
    have hc : Continuous fun U : Frames ↦ conj U (diagonal fun i : Fin n ↦ (i : ℂ)) :=
      continuous_conjStarAlgAut.comp₂ continuous_id continuous_const
    refine hc.continuousAt.preimage_mem_nhds ?_
    simp only [map_one, StarAlgEquiv.one_apply]
    exact mem_interior_iff_mem_nhds.1 hint
  have hqfin : haarProb Frames R ≠ ⊤ := measure_ne_top _ _
  have hfrac : ∀ᵐ A : Mat, haarProb Frames {U | conj U A ∈ schurPatch B} = haarProb Frames R := by
    filter_upwards [Measure.ae_discr_ne_zero_of_absolutelyContinuous (volume : Measure Mat) .rfl]
      with A hA
    obtain ⟨V, T, hT, hd, rfl⟩ := A.exists_unitary_isUpperTriangular_diag_mem_lexChamber hA
    have hset : {U : Frames | conj U (conj V T) ∈ schurPatch B} = (fun U ↦ U * V) ⁻¹' R := by
      ext U
      rw [mem_ofPred_eq, ← Unitary.conjStarAlgAut_mul_apply]
      exact hT.conjStarAlgAut_mem_image_schurMatrix_one_iff hd B (U * V)
    rw [hset, measure_preimage_mul_right]
  obtain ⟨hk₀, hk⟩ := Measure.setLIntegral_ball_ofReal_mem_Ioo volume
    (continuous_det_schurAngularFDeriv (𝕜 := ℂ) (n := n)).abs (x := 0) (by simp) hr
  refine ⟨(haarProb Frames R)⁻¹ * ∫⁻ b in B, ENNReal.ofReal |(schurAngularFDeriv b).det|,
    ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hqfin) hk₀.ne',
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hq) hk⟩, fun g hg hinv ↦ ?_⟩
  have h := (setLIntegral_eq_mul_lintegral_of_measurePreserving (continuous_conjStarAlgAut.comp
    continuous_swap).measurable (.of_forall measurePreserving_conjStarAlgAut_volume) hP hfrac hg
    fun A U ↦ hinv U A).symm.trans (setLIntegral_schurPatch measurableSet_ball hinj hg hinv)
  apply (ENNReal.mul_right_inj hq.ne' hqfin).mp
  rw [h, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hq.ne' hqfin, one_mul]
  -- Unfolding `dg` and `B` makes the two sides syntactically equal.
  unfold dg B
  rfl

end TauCeti

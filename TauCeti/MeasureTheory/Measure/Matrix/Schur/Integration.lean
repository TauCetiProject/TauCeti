/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Jacobian
public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.LexChamber
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.MeasureTheory.Integral.Lebesgue.PositiveDensity
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Matrix.Charpoly.Discriminant
import TauCeti.MeasureTheory.Measure.Matrix.Schur.Basic
import TauCeti.RepresentationTheory.Compact.Haar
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
(`TauCeti.exists_lintegral_eq_lintegral_schurTriangular`). This is the Schur change of variables
behind the complex Ginibre eigenvalue density.

The proof follows the self-adjoint spectral integration of
`TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration`. The Schur parametrization
is a local diffeomorphism near the diagonal matrix with entries `0, 1, …, n - 1` with Jacobian the
squared Vandermonde times an angular factor (`Matrix.UnitaryGroup.lintegral_image_schurMatrix`).
Over the whole chamber of lexicographically increasing diagonals and a small ball of angles it is
injective, and its image is a patch that every matrix with simple spectrum meets along the same
proportion of its unitary conjugates. Averaging over Haar measure on the unitary group, which
preserves Lebesgue measure (`TauCeti.measurePreserving_conjStarAlgAut_volume`), the patch integral
is a fixed multiple of the full integral.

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

open MeasureTheory Matrix Set Polynomial Matrix.UnitaryGroup Filter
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

private theorem dg_apply (a : Upper) (i : Fin n) : dg a i = a ⟨(i, i), le_rfl⟩ := (rfl)

private theorem continuous_dg : Continuous (dg (n := n)) :=
  continuous_pi fun _ ↦ continuous_apply _

private theorem isUpperTriangular_tri (a : Upper) : (tri a).IsUpperTriangular :=
  (isUpperTriangular_schurMatrixEquiv_iff (a, 0)).2 rfl

private theorem diag_tri (a : Upper) : (tri a).diag = dg a := by
  funext i
  exact schurMatrixEquiv_apply_of_le _ le_rfl

private theorem tri_symm_fst {B : Mat} (hB : B.IsUpperTriangular) :
    (tri (schurMatrixEquiv.symm B).1) = B := by
  have h2 : (schurMatrixEquiv.symm B).2 = 0 :=
    (isUpperTriangular_schurMatrixEquiv_iff (schurMatrixEquiv.symm B)).1 (by simpa using hB)
  have hx : ((schurMatrixEquiv.symm B).1, (0 : FinStrictUpper n → ℂ)) = schurMatrixEquiv.symm B :=
    Prod.ext rfl h2.symm
  rw [hx, LinearEquiv.apply_symm_apply]

private theorem charpoly_conj_tri (V : Frames) (a : Upper) :
    (conj V (tri a)).charpoly = ∏ i, (X - C (dg a i)) := by
  simpa only [schurMatrix_zero, dg_apply] using charpoly_schurMatrix V (a, 0)

private theorem schurMatrix_one_apply (x : SchurCoordinates (Fin n) ℂ) :
    schurMatrix 1 x = conj (schurFrame x.2) (tri x.1) := by
  rw [schurMatrix_apply, one_mul]

/-- Two unitary conjugates of triangular matrices with diagonals in the lexicographic chamber
coincide only when the diagonals agree and the unitaries differ by the diagonal torus. -/
private theorem dg_eq_and_inv_mul_mem_unitaryTorus_of_conj_tri_eq {V W : Frames} {a a' : Upper}
    (h : conj V (tri a) = conj W (tri a')) (ha : dg a ∈ lexChamber n)
    (ha' : dg a' ∈ lexChamber n) : dg a = dg a' ∧ V⁻¹ * W ∈ unitaryTorus (Fin n) := by
  have hd : dg a = dg a' := eq_of_mem_lexChamber_of_prod_eq ha ha' (by
    rw [← charpoly_conj_tri V a, ← charpoly_conj_tri W a', h])
  have hV : star (V : Mat) * conj V (tri a) * V = tri a := by
    rw [← Unitary.conjStarAlgAut_symm_apply (S := ℂ)]
    exact (conj V).symm_apply_apply _
  have hW : star (W : Mat) * conj V (tri a) * W = tri a' := by
    rw [h, ← Unitary.conjStarAlgAut_symm_apply (S := ℂ)]
    exact (conj W).symm_apply_apply _
  refine ⟨hd, (conj V (tri a)).inv_mul_mem_unitaryTorus_of_isUpperTriangular
    (by rw [hV]; exact isUpperTriangular_tri a) (by rw [hW]; exact isUpperTriangular_tri a') ?_ ?_⟩
  · rw [hV, hW, diag_tri, diag_tri, hd]
  · rw [hV, diag_tri]
    exact injective_of_mem_lexChamber ha

/-- Conjugating a triangular matrix by the diagonal torus gives a triangular matrix with the same
diagonal. -/
private theorem exists_conj_tri_of_mem_unitaryTorus {D : Frames} (hD : D ∈ unitaryTorus (Fin n))
    (a : Upper) : ∃ a' : Upper, conj D (tri a) = (tri a') ∧ dg a' = dg a := by
  have h := isUpperTriangular_diag_of_inv_mul_mem_unitaryTorus (tri a) (U := 1) (V := D⁻¹)
    (by simp) (by simpa using inv_mem hD)
  have hc : star ((D⁻¹ : Frames) : Mat) * (tri a) * ((D⁻¹ : Frames) : Mat) = conj D (tri a) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star, star_star, Unitary.conjStarAlgAut_apply]
  rw [hc] at h
  refine ⟨(schurMatrixEquiv.symm (conj D (tri a))).1, (tri_symm_fst h.1).symm, funext fun i ↦ ?_⟩
  have hi := congrFun h.2 i
  simp only [diag_apply, Submonoid.coe_one, star_one, one_mul, mul_one] at hi
  simp only [dg_apply, schurMatrixEquiv_symm_fst, hi]
  exact congrFun (diag_tri a) i

private theorem conj_diagonal_of_mem_unitaryTorus {D : Frames} (hD : D ∈ unitaryTorus (Fin n))
    (d : Fin n → ℂ) : conj D (diagonal d) = diagonal d := by
  have hDdiag : (D : Mat).IsDiag := mem_unitaryTorus_iff.1 hD
  have hcomm : (D : Mat) * diagonal d = diagonal d * D := by
    rw [← hDdiag.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [Unitary.conjStarAlgAut_apply, hcomm, mul_assoc, ← Unitary.coe_star,
    Unitary.coe_mul_star_self, mul_one]

/-- The patch over the lexicographic chamber: the Schur matrices at the identity frame whose
diagonal coordinates lie in the chamber and whose angles lie in `B`. -/
private def schurPatch (B : Set Angles) : Set Mat :=
  schurMatrix 1 '' ({a : Upper | dg a ∈ lexChamber n} ×ˢ B)

/-- A unitary conjugate of a lexicographically ordered triangular matrix lies in the patch exactly
when its frame lies in the torus coset of a frame of the patch. -/
private theorem conj_tri_mem_schurPatch_iff {a : Upper} (ha : dg a ∈ lexChamber n)
    {B : Set Angles} (U : Frames) :
    conj U (tri a) ∈ schurPatch B ↔ ∃ b ∈ B, (schurFrame b)⁻¹ * U ∈ unitaryTorus (Fin n) := by
  constructor
  · rintro ⟨⟨a', b⟩, ⟨ha', hb⟩, h⟩
    rw [schurMatrix_one_apply] at h
    exact ⟨b, hb, (dg_eq_and_inv_mul_mem_unitaryTorus_of_conj_tri_eq h ha' ha).2⟩
  · rintro ⟨b, hb, hD⟩
    obtain ⟨a', h, hd⟩ := exists_conj_tri_of_mem_unitaryTorus hD a
    refine ⟨(a', b), ⟨by simpa only [mem_ofPred_eq, hd] using ha, hb⟩, ?_⟩
    rw [schurMatrix_one_apply, ← h, ← Unitary.conjStarAlgAut_mul_apply, mul_inv_cancel_left]

/-- The diagonal coordinates of `diag(0, 1, …, n - 1)`. -/
private def baseUpper : Upper := (schurMatrixEquiv.symm (diagonal fun i : Fin n ↦ (i : ℂ))).1

private theorem tri_baseUpper : (tri (baseUpper (n := n))) = diagonal fun i : Fin n ↦ (i : ℂ) :=
  tri_symm_fst fun _ _ hij ↦ diagonal_apply_ne _ hij.ne'

private theorem dg_baseUpper : dg (baseUpper (n := n)) = fun i : Fin n ↦ (i : ℂ) := by
  funext i
  simp [baseUpper, dg_apply]

private theorem strictMono_re_dg_baseUpper :
    StrictMono fun i ↦ (dg (baseUpper (n := n)) i).re := by
  intro i j hij
  simpa [dg_baseUpper] using hij

/-- Around the base diagonal, a small ball of angles gives a patch on which the Schur matrix is
injective, whose image contains a neighbourhood of `diag(0, 1, …, n - 1)`. -/
private theorem exists_schurPatch_ball :
    ∃ r > 0, InjOn (schurMatrix 1) ({a : Upper | dg a ∈ lexChamber n} ×ˢ
        Metric.ball (0 : Angles) r) ∧
      (diagonal fun i : Fin n ↦ (i : ℂ)) ∈ interior (schurPatch (Metric.ball (0 : Angles) r)) := by
  have hinj₀ : Function.Injective (dg (baseUpper (n := n))) :=
    strictMono_re_dg_baseUpper.injective.of_comp
  obtain ⟨e, he, hsource, -⟩ := exists_schurMatrix_openPartialHomeomorph (1 : Frames)
    (baseUpper, 0) hinj₀ (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds hsource)
  rw [← ball_prod_same] at hball
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ h
    simp only [schurMatrix_one_apply] at h
    have hD := (dg_eq_and_inv_mul_mem_unitaryTorus_of_conj_tri_eq h ha ha').2
    -- The torus commutes with the base diagonal, so the base Schur matrices agree.
    have hbase : schurMatrix 1 (baseUpper, b) = schurMatrix 1 (baseUpper, b') := by
      have hb' : schurFrame b' = schurFrame b * ((schurFrame b)⁻¹ * schurFrame b') := by
        rw [mul_inv_cancel_left]
      rw [schurMatrix_one_apply, schurMatrix_one_apply, hb', Unitary.conjStarAlgAut_mul_apply,
        tri_baseUpper, conj_diagonal_of_mem_unitaryTorus hD]
    have hbb : b = b' := by
      have hmem (c : Angles) (hc : c ∈ Metric.ball (0 : Angles) δ) :
          ((baseUpper, c) : SchurCoordinates (Fin n) ℂ) ∈ e.source :=
        hball ⟨Metric.mem_ball_self hδ, hc⟩
      have h' := e.injOn (hmem b hb) (hmem b' hb') (by rw [he]; exact hbase)
      exact congrArg Prod.snd h'
    subst hbb
    have htri : (tri a) = tri a' := (conj (schurFrame b)).injective h
    have h2 : a = a' := congrArg Prod.fst (schurMatrixEquiv.injective htri)
    rw [h2]
  · let O : Set (SchurCoordinates (Fin n) ℂ) :=
      (Metric.ball baseUpper δ ∩ dg ⁻¹' interior (lexChamber n)) ×ˢ Metric.ball (0 : Angles) δ
    have hOopen : IsOpen O := (Metric.isOpen_ball.inter
      (isOpen_interior.preimage continuous_dg)).prod Metric.isOpen_ball
    have hOsub : O ⊆ e.source := fun x hx ↦ hball ⟨hx.1.1, hx.2⟩
    have hcenter : (baseUpper, 0) ∈ O :=
      ⟨⟨Metric.mem_ball_self hδ, mem_interior_lexChamber_of_strictMono_re
        strictMono_re_dg_baseUpper⟩, Metric.mem_ball_self hδ⟩
    have he₀ : e (baseUpper, 0) = diagonal fun i : Fin n ↦ (i : ℂ) := by
      rw [he, schurMatrix_one_apply, schurFrame_zero, map_one, StarAlgEquiv.one_apply,
        tri_baseUpper]
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((e.isOpen_image_of_subset_source hOopen hOsub).mem_nhds
        (he₀ ▸ mem_image_of_mem e hcenter)) ?_)
    rw [he]
    exact image_mono (prod_mono (inter_subset_right.trans (preimage_mono interior_subset))
      subset_rfl)

/-! ### Integration over the patch -/

private theorem continuous_conj_apply (A : Mat) : Continuous fun U : Frames ↦ conj U A := by
  simp only [Unitary.conjStarAlgAut_apply]
  fun_prop

private theorem measurable_conj : Measurable fun p : Mat × Frames ↦ conj p.2 p.1 := by
  have h : Continuous fun p : Mat × Frames ↦ (p.2 : Mat) * p.1 * star (p.2 : Mat) := by fun_prop
  simpa only [Unitary.conjStarAlgAut_apply] using h.measurable

/-- A matrix with nonzero discriminant is a unitary conjugate of a triangular matrix whose
diagonal lies in the lexicographic chamber. -/
private theorem exists_conj_tri_of_discr_ne_zero {A : Mat} (hA : A.discr ≠ 0) :
    ∃ (V : Frames) (a : Upper), dg a ∈ lexChamber n ∧ A = conj V (tri a) := by
  obtain ⟨U, hU⟩ := A.exists_unitary_isUpperTriangular
  let t := (star (U : Mat) * A * (U : Mat)).diag
  have hchar : A.charpoly = ∏ i, (X - C (t i)) := by
    rw [← charpoly_unitary_conj A U, charpoly_of_isUpperTriangular _ hU]
    simp only [t, Matrix.diag_apply]
  have ht : Function.Injective t := by
    have hsep := Matrix.discr_ne_zero_iff.1 hA
    rw [hchar] at hsep
    exact hsep.injective_of_prod_X_sub_C
  obtain ⟨σ, hσ⟩ := exists_comp_perm_mem_lexChamber ht
  obtain ⟨V, hV, hVd⟩ := (A.exists_unitary_isUpperTriangular_diag_iff (t ∘ σ)).2 (by
    rw [hchar]
    exact (Equiv.prod_comp σ fun i ↦ X - C (t i)).symm)
  refine ⟨V, (schurMatrixEquiv.symm (star (V : Mat) * A * (V : Mat))).1, ?_, ?_⟩
  · have hdg : dg (schurMatrixEquiv.symm (star (V : Mat) * A * (V : Mat))).1 = t ∘ σ := by
      funext i
      simp only [dg_apply, schurMatrixEquiv_symm_fst]
      exact congrFun hVd i
    rw [hdg]
    exact hσ
  · have h1 : (V : Mat) * star (V : Mat) = 1 := Unitary.mul_star_self_of_mem V.property
    rw [tri_symm_fst hV, Unitary.conjStarAlgAut_apply]
    simp only [← mul_assoc, h1, one_mul]
    rw [mul_assoc, h1, mul_one]

/-- **Haar averaging.** If almost every matrix sees a patch along the same proportion `q` of its
unitary conjugates, the integral of an invariant test over the patch is `q` times its full
integral. -/
private theorem setLIntegral_eq_mul_lintegral {P : Set Mat} (hP : MeasurableSet P) {q : ℝ≥0∞}
    (hq : ∀ᵐ A : Mat, haarProb Frames {U | conj U A ∈ P} = q) {g : Mat → ℝ≥0∞}
    (hg : Measurable g) (hinv : ∀ (U : Frames) (A : Mat), g (conj U A) = g A) :
    ∫⁻ A in P, g A = q * ∫⁻ A, g A := by
  rw [← lintegral_indicator hP, lintegral_eq_lintegral_lintegral_of_measurePreserving
    (ν := haarProb Frames) measurable_conj.aemeasurable
    (.of_forall measurePreserving_conjStarAlgAut_volume)
    (hg.indicator hP).aemeasurable, ← lintegral_const_mul _ hg]
  refine lintegral_congr_ae (hq.mono fun A hA ↦ ?_)
  dsimp only
  have hpre : MeasurableSet {U : Frames | conj U A ∈ P} :=
    hP.preimage (continuous_conj_apply A).measurable
  have heq : (fun U : Frames ↦ P.indicator g (conj U A)) =
      {U : Frames | conj U A ∈ P}.indicator fun _ ↦ g A := by
    funext U
    by_cases h : conj U A ∈ P
    · rw [indicator_of_mem h, indicator_of_mem (by exact h : U ∈ {U | conj U A ∈ P}), hinv]
    · rw [indicator_of_notMem h, indicator_of_notMem (by exact h : U ∉ {U | conj U A ∈ P})]
  rw [heq, lintegral_indicator_const hpre, hA, mul_comm]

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
  have hS : MeasurableSet S := measurableSet_lexChamber.preimage continuous_dg.measurable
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
    rw [schurMatrix_one_apply, hinv, ENNReal.ofReal_mul (abs_nonneg _)]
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
theorem exists_lintegral_eq_lintegral_schurTriangular :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ g : Mat → ℝ≥0∞, Measurable g →
      (∀ (U : Frames) (A : Mat), g (Unitary.conjStarAlgAut ℂ Mat U A) = g A) →
      ∫⁻ A, g A = c * ∫⁻ a in {a : Upper | (fun i ↦ a ⟨(i, i), le_rfl⟩) ∈ lexChamber n},
        ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖a ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
          a ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2) *
          g (schurMatrixEquiv (a, (0 : FinStrictUpper n → ℂ))) := by
  obtain ⟨r, hr, hinj, hint⟩ := exists_schurPatch_ball (n := n)
  let B := Metric.ball (0 : Angles) r
  have hS : MeasurableSet {a : Upper | dg a ∈ lexChamber n} :=
    measurableSet_lexChamber.preimage continuous_dg.measurable
  -- `contDiff_schurMatrix` needs a norm on matrices, so continuity goes through the coordinates.
  have hcont : Continuous (schurMatrix (1 : Frames)) := by
    have h := (schurMatrixCLE (𝕜 := ℝ) (ι := Fin n) (R := ℂ)).continuous.comp
      (contDiff_schurCoordinates (1 : Frames) (k := 0)).continuous
    simpa only [Function.comp_def, schurMatrixCLE_apply, schurMatrixEquiv_schurCoordinates] using h
  have hP : MeasurableSet (schurPatch B) := (hS.prod Metric.isOpen_ball.measurableSet)
    |>.image_of_continuousOn_injOn hcont.continuousOn hinj
  -- The frames of the patch: those in the torus cosets of the frames over `B`.
  let R : Set Frames := {W | ∃ b ∈ B, (schurFrame b)⁻¹ * W ∈ unitaryTorus (Fin n)}
  have hbase : dg (baseUpper (n := n)) ∈ lexChamber n :=
    interior_subset (mem_interior_lexChamber_of_strictMono_re strictMono_re_dg_baseUpper)
  have hR : {U : Frames | conj U (diagonal fun i : Fin n ↦ (i : ℂ)) ∈ schurPatch B} = R := by
    ext U
    rw [mem_ofPred_eq, ← tri_baseUpper]
    exact conj_tri_mem_schurPatch_iff hbase U
  have hq : 0 < haarProb Frames R := by
    rw [← hR]
    refine Measure.measure_pos_of_nonempty_interior _ ⟨1, mem_interior_iff_mem_nhds.2 ?_⟩
    refine (continuous_conj_apply _).continuousAt.preimage_mem_nhds ?_
    simpa only [map_one, StarAlgEquiv.one_apply] using mem_interior_iff_mem_nhds.1 hint
  have hqfin : haarProb Frames R ≠ ⊤ := measure_ne_top _ _
  have hfrac : ∀ᵐ A : Mat, haarProb Frames {U | conj U A ∈ schurPatch B} = haarProb Frames R := by
    filter_upwards [Measure.ae_discr_ne_zero_of_absolutelyContinuous (volume : Measure Mat) .rfl]
      with A hA
    obtain ⟨V, a, ha, rfl⟩ := exists_conj_tri_of_discr_ne_zero hA
    have hset : {U : Frames | conj U (conj V (tri a)) ∈ schurPatch B} =
        (fun U ↦ U * V) ⁻¹' R := by
      ext U
      rw [mem_ofPred_eq, ← Unitary.conjStarAlgAut_mul_apply, conj_tri_mem_schurPatch_iff ha]
      simp only [R, mem_preimage, mem_ofPred_eq]
    rw [hset, measure_preimage_mul_right]
  obtain ⟨hk₀, hk⟩ := setLIntegral_ball_ofReal_mem_Ioo volume
    (continuous_det_schurAngularFDeriv (𝕜 := ℂ) (n := n)).abs (x := 0) (by simp) hr
  refine ⟨(haarProb Frames R)⁻¹ * ∫⁻ b in B, ENNReal.ofReal |(schurAngularFDeriv b).det|,
    ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hqfin) hk₀.ne',
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hq) hk⟩, fun g hg hinv ↦ ?_⟩
  have h := (setLIntegral_eq_mul_lintegral hP hfrac hg hinv).symm.trans
    (setLIntegral_schurPatch Metric.isOpen_ball.measurableSet hinj hg hinv)
  apply (ENNReal.mul_right_inj hq.ne' hqfin).mp
  rw [h, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hq.ne' hqfin, one_mul]
  -- Unfolding `dg` and `B` makes the two sides syntactically equal.
  unfold dg B
  rfl

end TauCeti

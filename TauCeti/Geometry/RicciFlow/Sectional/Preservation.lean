/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.RicciFlow.Sectional.Contact
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Family

/-!
# Sectional curvature preservation on compact three-manifolds

At a local spatial minimum, an orthonormal plane gives a lower time contact for
the negative sectional minimum. The sectional evolution bounds the derivative
of this contact and the compact parabolic comparison applies.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Module Set TauCeti.FourTensor TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

namespace TauCeti.IsRicciFlowOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- A fixed minimizing plane gives a time differentiable upper contact with the sectional
minimum at an interior time, with slope bounded below by the sectional evolution. -/
private theorem exists_sectionalMin_upper_contact {S : Set ℝ} (hf : IsRicciFlowOn r S)
    (hE : finrank ℝ E = 3) {t : ℝ} (ht : t ∈ interior S) (x : M) :
    let k (s : ℝ) (y : M) :=
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
      sectionalMin ((leviCivitaConnection I M).curvatureFourTensor y)
    IsLocalMin (k t) x → ∃ Q d, Q t = k t x ∧ (∀ p, k p x ≤ Q p) ∧
      HasDerivAt Q d t ∧ k t x * ((r t).scalarCurvature x - 2 * k t x) ≤ d := by
  intro k hmin
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  let c := leviCivitaConnection I M
  have hdim : 2 ≤ finrank ℝ (TangentSpace I x) := by rw [finrank_tangentSpace, hE]; decide
  obtain ⟨u, v, huv, heq⟩ := exists_orthonormal_eq_sectionalMin hdim (c.curvatureFourTensor x)
  have huv' := huv.linearIndependent
  obtain ⟨d, hd, hder⟩ := hf.exists_hasDerivAt_sectionalCurvature_ge_of_isLocalMin hE ht x u v
    huv heq hmin
  let Q (p : ℝ) :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p).toRiemannianMetric⟩
    (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x u v
  refine ⟨Q, d, ?_, fun p ↦ ?_, hder, hd⟩
  · -- Evaluate the fixed-plane quotient at its contact time.
    change c.sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x u v = _
    rw [c.sectionalCurvature_eq_curvatureFourTensor_of_orthonormal _ x huv]
    exact heq
  · let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r p).toRiemannianMetric⟩
    exact (leviCivitaConnection I M).sectionalMin_curvatureFourTensor_le_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
      x huv'

variable [CompactSpace M]

/-- The parabolic comparison for the continuous minimum of the slice curvatures. -/
private theorem sectionalMin_nonneg {a b : ℝ}
    (hf : IsRicciFlowOn r (Icc a b)) (hE : finrank ℝ E = 3)
    (hinit : ∀ x : M,
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r a).toRiemannianMetric⟩
      0 ≤ sectionalMin ((leviCivitaConnection I M).curvatureFourTensor x))
    {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    0 ≤ sectionalMin ((leviCivitaConnection I M).curvatureFourTensor x) := by
  let k (s : ℝ) (y : M) :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
    sectionalMin ((leviCivitaConnection I M).curvatureFourTensor y)
  -- Name the sectional minimum used in the time comparison.
  change 0 ≤ k t x
  have hcont := hf.isSmoothMetricFamilyOn.continuousOn_sectionalMin_Icc
  let C : Set (ℝ × M) := Icc a b ×ˢ univ
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  obtain ⟨L, hL⟩ := hC.bddAbove_image
    ((continuousOn_scalarCurvature_Icc r hf.isSmoothMetricFamilyOn).sub
      (continuousOn_const.mul hcont))
  have hL' {s : ℝ} (hs : s ∈ Icc a b) (y : M) : (r s).scalarCurvature y - 2 * k s y ≤ L :=
    hL ⟨(s, y), ⟨hs, mem_univ _⟩, rfl⟩
  refine neg_nonpos.mp (isCompact_univ.nonpos_of_hasDerivWithinAt_lower_contact_le_mul
    (u := fun s y ↦ -k s y) (L := L) hcont.neg (fun y _ ↦ neg_nonpos.mpr (hinit y))
    (by simp) ?_ t ht x (mem_univ _))
  intro s hs y _ hmax hpos
  have hlocal : IsLocalMin (k s) y := by
    filter_upwards [hmax] with z hz
    exact neg_le_neg_iff.mp hz
  obtain ⟨Q, d, hQeq, hQle, hder, hd⟩ :=
    hf.exists_sectionalMin_upper_contact hE (by rwa [interior_Icc]) y hlocal
  have hd' : L * k s y ≤ d :=
    (mul_le_mul_of_nonpos_right (hL' ⟨hs.1.le, hs.2.le⟩ y) (neg_pos.mp hpos).le).trans
      (by simpa only [mul_comm] using hd)
  exact ⟨fun p ↦ -Q p, -d, congrArg Neg.neg hQeq,
    Eventually.of_forall (fun p ↦ neg_le_neg (hQle p)), hder.neg.hasDerivWithinAt, by linarith⟩

/-- A Ricci flow on a compact boundaryless three-manifold preserves nonnegative sectional
curvature on a closed time interval. -/
theorem sectionalCurvature_nonneg {a b : ℝ}
    (hf : IsRicciFlowOn r (Icc a b)) (hE : finrank ℝ E = 3)
    (hinit : ∀ x : M,
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r a).toRiemannianMetric⟩
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        0 ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v)
    {t : ℝ} (ht : t ∈ Icc a b) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v := by
  have h₂ : 2 ≤ finrank ℝ E := by rw [hE]; decide
  have hmin (s : ℝ) (y : M) :
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
      0 ≤ sectionalMin ((leviCivitaConnection I M).curvatureFourTensor y) ↔
        ∀ u v : TangentSpace I y, LinearIndependent ℝ ![u, v] →
          0 ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) y u v := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
    exact (leviCivitaConnection I M).le_sectionalMin_curvatureFourTensor_iff
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
      h₂ y 0
  apply (hmin t x).mp
  exact hf.sectionalMin_nonneg hE (fun y ↦ (hmin a y).mpr (hinit y)) ht x

end TauCeti.IsRicciFlowOn

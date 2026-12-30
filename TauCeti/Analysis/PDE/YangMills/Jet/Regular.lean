/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Coordinates
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Regularity of the second-order equation coordinates

The parameters may vary jointly, including the lower jet, the density, the metric and
their indicated derivatives. Inversion needs a nonsingular coefficient matrix only at
the point being tested. The connection is assumed `C^n` there, like the other data.
Its value is unrestricted, as invertibility depends only on the density and the metric.
-/

public section

namespace TauCeti.YangMillsJet

open scoped Matrix.Module

variable {ι 𝕜 E V : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {n : WithTop ℕ∞} {x : E}

variable (β : V →L[𝕜] V →L[𝕜] V)
  {A : E → ι → V} {P : E → ι → ι → V} {H : E → ι → ι → ι → V}
  {ρ : E → 𝕜} {g : E → Matrix ι ι 𝕜} {dρ : E → ι → 𝕜} {dg : E → ι → Matrix ι ι 𝕜}
  (hA : ∀ i, ContDiffAt 𝕜 n (fun y ↦ A y i) x)
  (hP : ∀ k l, ContDiffAt 𝕜 n (fun y ↦ P y k l) x)
  (hρ : ContDiffAt 𝕜 n ρ x) (hg : ∀ i j, ContDiffAt 𝕜 n (fun y ↦ g y i j) x)
  (hdρ : ∀ i, ContDiffAt 𝕜 n (fun y ↦ dρ y i) x)
  (hdg : ∀ i j k, ContDiffAt 𝕜 n (fun y ↦ dg y i j k) x)
  (hH : ∀ i k l, ContDiffAt 𝕜 n (fun y ↦ H y i k l) x)

include hA hP hρ hg hdρ hdg hH in
/-- Regularity of the equation as a function of the field and background jets. -/
theorem contDiffAt_equation (j : ι) :
    ContDiffAt 𝕜 n (fun y ↦ equation (fun a b ↦ β a b) (A y) (P y) (ρ y) (g y)
      (dρ y) (dg y) (H y) j) x := by
  have hb {u v : E → V} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) :
      ContDiffAt 𝕜 n (fun y ↦ β (u y) (v y)) x :=
    ((contDiffAt_const (c := β)).clm_apply hu).clm_apply hv
  have hf (k l : ι) :
      ContDiffAt 𝕜 n (fun y ↦ curvature (fun a b ↦ β a b) (A y) (P y) k l) x := by
    simp only [curvature_def]
    exact ((hP k l).sub (hP l k)).add (hb (hA k) (hA l))
  simp only [equation_def, fluxDeriv_def, flux_def]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.add ?_ (hb (hA i) ?_)
  · refine ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦ ContDiffAt.add ?_ ?_
    · exact ((hρ.mul (hg i k)).mul (hg j l)).fun_smul
        (((hH i k l).sub (hH i l k)).add ((hb (hP i k) (hA l)).add (hb (hA k) (hP i l))))
    · have hd := ((hdρ i).mul (hg i k)).add (hρ.mul (hdg i i k))
      exact ((hd.mul (hg j l)).add ((hρ.mul (hg i k)).mul (hdg i j l))).fun_smul (hf k l)
  · exact ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
      ((hρ.mul (hg i k)).mul (hg j l)).fun_smul (hf k l)

variable [DecidableEq ι] (r : ι → ι)

omit [Fintype ι] in
private theorem contDiffAt_pureJet {z : E → ι → V}
    (hz : ∀ l, ContDiffAt 𝕜 n (fun y ↦ z y l) x) (i k l : ι) :
    ContDiffAt 𝕜 n (fun y ↦ pureJet r (z y) i k l) x := by
  simp only [pureJet_apply]
  split_ifs <;> first | exact hz l | exact contDiffAt_const

include hA hP hρ hg hdρ hdg hH in
/-- The forward change has the regularity of the input data even at singular metrics. -/
theorem contDiffAt_insertEquation :
    ContDiffAt 𝕜 n (fun y ↦ insertEquation r (fun a b ↦ β a b) (A y) (P y)
      (ρ y) (g y) (dρ y) (dg y) (H y)) x := by
  simp only [insertEquation_def]
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun k ↦ contDiffAt_pi.mpr fun l ↦ ?_
  simp only [Pi.add_apply]
  refine (hH i k l).add (contDiffAt_pureJet r (z := fun y ↦
    equation (fun a b ↦ β a b) (A y) (P y) (ρ y) (g y) (dρ y) (dg y) (H y) -
      selected r (H y)) ?_ i k l)
  intro m
  simp only [Pi.sub_apply, selected_apply]
  exact (contDiffAt_equation β hA hP hρ hg hdρ hdg hH m).sub (hH _ _ _)

include hA hP hρ hg hdρ hdg hH in
/-- The inverse varies smoothly with the data wherever the density-weighted principal
matrix has nonzero determinant. -/
theorem contDiffAt_restoreJet (h : (ρ x • principalMatrix (g x) r).det ≠ 0) :
    ContDiffAt 𝕜 n (fun y ↦ restoreJet r (fun a b ↦ β a b) (A y) (P y)
      (ρ y) (g y) (dρ y) (dg y) (H y)) x := by
  let M := fun y ↦ ρ y • principalMatrix (g y) r
  have hm (i j : ι) : ContDiffAt 𝕜 n (fun y ↦ M y i j) x := by
    simp only [M, Matrix.smul_apply, smul_eq_mul, principalMatrix_apply]
    exact hρ.mul (((hg _ _).mul (hg _ _)).sub ((hg _ _).mul (hg _ _)))
  let z := fun y ↦ (M y)⁻¹ • (selected r (H y) -
    equation (fun a b ↦ β a b) (A y) (P y) (ρ y) (g y) (dρ y) (dg y) (H y))
  have hz (l : ι) : ContDiffAt 𝕜 n (fun y ↦ z y l) x := by
    simp only [z, Matrix.Module.smul_apply, Pi.sub_apply, selected_apply]
    refine ContDiffAt.sum fun j _ ↦ (ContDiffAt.matrix_inv_apply hm h l j).fun_smul ?_
    exact (hH _ _ _).sub (contDiffAt_equation β hA hP hρ hg hdρ hdg hH j)
  simp only [restoreJet_def]
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun k ↦ contDiffAt_pi.mpr fun l ↦ ?_
  exact (hH i k l).add (contDiffAt_pureJet r hz i k l)

end TauCeti.YangMillsJet

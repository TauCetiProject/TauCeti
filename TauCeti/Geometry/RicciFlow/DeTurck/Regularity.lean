/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck.Principal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet.Regularity

/-!
# Smooth dependence of the Ricci–DeTurck coordinate source

The gauge and Ricci–DeTurck source depend smoothly on both metric jets on the
nonsingular locus. The smoothness of the source also follows directly from
smoothness of the background Christoffel symbols and their spatial derivatives.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open TauCeti.Manifold TauCeti.RicciDeTurck
open scoped ContDiff

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω} {x : X}
  {background q : X → MetricTwoJet ι}

/-- The coordinate gauge vector is smooth in the nonsingular current jet and
in the Christoffel symbols of the background jet. -/
theorem ContDiffAt.deTurckVectorOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ (q y).value i j) x)
    (hdet : (q x).value.det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (q y).first a i j) x)
    (hb : ∀ a b k, ContDiffAt ℝ n
      (fun y ↦ TauCeti.Manifold.christoffelOfJet (background y).value (background y).first a b k) x)
    (k : ι) :
    ContDiffAt ℝ n (fun y ↦ deTurckVectorOfJet (background y) (q y) k) x := by
  simp only [deTurckVectorOfJet_def]
  exact ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
    (ContDiffAt.matrix_inv_apply hg hdet a b).mul
      ((ContDiffAt.christoffelOfJet hg hdet hdg a b k).sub (hb a b k))

/-- The coordinate gauge derivative is smooth in the nonsingular current two-jet
and in the background Christoffel symbols and their spatial derivatives. -/
theorem ContDiffAt.deTurckVectorDerivOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ (q y).value i j) x)
    (hdet : (q x).value.det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (q y).first a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ (q y).second a b i j) x)
    (hb : ∀ a b k, ContDiffAt ℝ n
      (fun y ↦ TauCeti.Manifold.christoffelOfJet (background y).value (background y).first a b k) x)
    (hdb : ∀ a b c k, ContDiffAt ℝ n (fun y ↦ TauCeti.Manifold.christoffelDerivOfJet
      (background y).value (background y).first (background y).second a b c k) x) (a k : ι) :
    ContDiffAt ℝ n (fun y ↦ deTurckVectorDerivOfJet (background y) (q y) a k) x := by
  simp only [deTurckVectorDerivOfJet_def]
  exact ContDiffAt.sum fun u _ ↦ ContDiffAt.sum fun v _ ↦
    ((ContDiffAt.invDerivOfJet hg hdet hdg a u v).mul
      ((ContDiffAt.christoffelOfJet hg hdet hdg u v k).sub (hb u v k))).add
      ((ContDiffAt.matrix_inv_apply hg hdet u v).mul
        ((ContDiffAt.christoffelDerivOfJet hg hdet hdg hddg a u v k).sub (hdb a u v k)))

/-- The coordinate Lie derivative in the DeTurck direction inherits smoothness
from the nonsingular current two-jet and the background Christoffel data. -/
theorem ContDiffAt.lieDerivativeOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ (q y).value i j) x)
    (hdet : (q x).value.det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (q y).first a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ (q y).second a b i j) x)
    (hb : ∀ a b k, ContDiffAt ℝ n
      (fun y ↦ TauCeti.Manifold.christoffelOfJet (background y).value (background y).first a b k) x)
    (hdb : ∀ a b c k, ContDiffAt ℝ n (fun y ↦ TauCeti.Manifold.christoffelDerivOfJet
      (background y).value (background y).first (background y).second a b c k) x) (i j : ι) :
    ContDiffAt ℝ n (fun y ↦ lieDerivativeOfJet (background y) (q y) i j) x := by
  have hW := ContDiffAt.deTurckVectorOfJet hg hdet hdg hb
  have hDW := ContDiffAt.deTurckVectorDerivOfJet hg hdet hdg hddg hb hdb
  simp only [lieDerivativeOfJet_def]
  exact ContDiffAt.sum fun k _ ↦ (((hW k).mul (hdg k i j)).add
    ((hg k j).mul (hDW i k))).add ((hg i k).mul (hDW j k))

/-- The source is smooth in the nonsingular current jet and the background
Christoffel data. In particular the background jet can be fixed. -/
theorem ContDiffAt.ricciDeTurckOfJet_of_backgroundChristoffel
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ (q y).value i j) x)
    (hdet : (q x).value.det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (q y).first a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ (q y).second a b i j) x)
    (hb : ∀ a b k, ContDiffAt ℝ n
      (fun y ↦ TauCeti.Manifold.christoffelOfJet (background y).value (background y).first a b k) x)
    (hdb : ∀ a b c k, ContDiffAt ℝ n (fun y ↦ TauCeti.Manifold.christoffelDerivOfJet
      (background y).value (background y).first (background y).second a b c k) x) (i j : ι) :
    ContDiffAt ℝ n (fun y ↦ ricciDeTurckOfJet (background y) (q y) i j) x := by
  simp only [ricciDeTurckOfJet_def]
  exact (contDiffAt_const.mul (ContDiffAt.ricciOfJet hg hdet hdg hddg i j)).add
    (ContDiffAt.lieDerivativeOfJet hg hdet hdg hddg hb hdb i j)

/-- The full coordinate Ricci–DeTurck operator is smooth in both nonsingular metric
two-jets. No symmetry assumptions on the jet slots are needed. -/
theorem ContDiffAt.ricciDeTurckOfJet
    (hg : ∀ i j, ContDiffAt ℝ n (fun y ↦ (q y).value i j) x)
    (hdet : (q x).value.det ≠ 0)
    (hdg : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (q y).first a i j) x)
    (hddg : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ (q y).second a b i j) x)
    (hb : ∀ i j, ContDiffAt ℝ n (fun y ↦ (background y).value i j) x)
    (hbdet : (background x).value.det ≠ 0)
    (hdb : ∀ a i j, ContDiffAt ℝ n (fun y ↦ (background y).first a i j) x)
    (hddb : ∀ a b i j, ContDiffAt ℝ n (fun y ↦ (background y).second a b i j) x) (i j : ι) :
    ContDiffAt ℝ n (fun y ↦ ricciDeTurckOfJet (background y) (q y) i j) x :=
  ContDiffAt.ricciDeTurckOfJet_of_backgroundChristoffel hg hdet hdg hddg
    (ContDiffAt.christoffelOfJet hb hbdet hdb)
    (ContDiffAt.christoffelDerivOfJet hb hbdet hdb hddb) i j

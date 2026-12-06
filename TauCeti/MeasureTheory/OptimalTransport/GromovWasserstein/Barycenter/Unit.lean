/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Barycenter.Basic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Scalar Gromov–Wasserstein barycenters on one-point carriers

The marginal constraints force every feasible singleton plan to have its only entry equal to one.
On feasible plans the objective reduces to the
weighted scalar distance powers, independently of the entropy coefficient. For two equally weighted
inputs the minimizers are the interval between the inputs at exponent one and its midpoint at
exponent two.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Unique ι] [Unique κ]

omit [Fintype ι] in
private theorem pmf_apply_unique (μ : PMF ι) (i : ι) : μ i = 1 := by
  let : Fintype ι := Fintype.ofSubsingleton default
  simpa only [tsum_fintype, Fintype.sum_unique, Subsingleton.elim i default] using μ.tsum_coe

/-- Feasibility of a real plan on singleton carriers fixes its only entry. -/
theorem mem_realPlans_unique_iff (μ : PMF ι) (ν : PMF κ) (F : ι × κ → ℝ) :
    F ∈ RealPlans μ ν ↔ F default = 1 := by
  constructor
  · intro h
    rw [Subsingleton.elim (default : ι × κ) (default, default)]
    simpa [pmf_apply_unique] using h.2.1 default
  · intro h
    have hF (q : ι × κ) : F q = 1 := (congrArg F (Subsingleton.elim q default)).trans h
    exact ⟨fun _ ↦ by simp [hF], fun _ ↦ by simp [hF, pmf_apply_unique],
      fun _ ↦ by simp [hF, pmf_apply_unique]⟩

variable {J : Type*} [Fintype J] {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, Unique (η j)]

/-- On feasible singleton plans the entropy vanishes and the distortion is scalar. -/
theorem finiteGromovWassersteinBarycenterObjective_unique (p ε : ℝ) (w : PMF J) (μ : PMF ι)
    (ν : ∀ j, PMF (η j)) (A : ∀ j, η j × η j → ℝ) (Z : ι × ι → ℝ)
    {F : ∀ j, ι × η j → ℝ} (hF : ∀ j, F j ∈ RealPlans μ (ν j)) :
    finiteGromovWassersteinBarycenterObjective p ε w μ ν A (Z, F) =
      ∑ j, (w j).toReal * |Z default - A j default| ^ p := by
  rw [finiteGromovWassersteinBarycenterObjective_def]
  apply Finset.sum_congr rfl
  intro j _
  have h (q : ι × η j) : F j q = 1 :=
    (congrArg (F j) (Subsingleton.elim q default)).trans ((mem_realPlans_unique_iff ..).1 (hF j))
  have hm : (Matrix.of fun i k ↦ F j (i, k)) =
      Matrix.vecMulVec (fun i ↦ (μ i).toReal) (fun k ↦ (ν j k).toReal) := by
    ext i k
    simp [Matrix.vecMulVec, h, pmf_apply_unique]
  rw [entropicGromovWassersteinObjective_def, hm, Matrix.relEntropy_self]
  have hZ (q : ι × ι) : Z q = Z default := congrArg Z (Subsingleton.elim _ _)
  have hA (q : η j × η j) : A j q = A j default := congrArg (A j) (Subsingleton.elim _ _)
  simp [gromovWassersteinObjective_def, h, Real.dist_eq, hZ, hA]

/-- Joint minimization over all feasible singleton plans is scalar minimization of the kernel. -/
theorem isMinOn_finiteGromovWassersteinBarycenterObjective_unique_iff (p ε : ℝ) (w : PMF J)
    (μ : PMF ι) (ν : ∀ j, PMF (η j)) (A : ∀ j, η j × η j → ℝ)
    (x : (ι × ι → ℝ) × (∀ j, ι × η j → ℝ)) (hx : ∀ j, x.2 j ∈ RealPlans μ (ν j)) :
    IsMinOn (finiteGromovWassersteinBarycenterObjective p ε w μ ν A)
      {y | ∀ j, y.2 j ∈ RealPlans μ (ν j)} x ↔
      IsMinOn (fun z : ℝ ↦ ∑ j, (w j).toReal * |z - A j default| ^ p) univ (x.1 default) := by
  simp only [isMinOn_iff, mem_ofPred_eq, mem_univ, forall_const]
  constructor
  · intro h z
    have H := h (fun _ ↦ z, x.2) hx
    rw [← Prod.mk.eta (p := x)] at H
    simpa only [finiteGromovWassersteinBarycenterObjective_unique p ε w μ ν A _ hx] using H
  · intro h y hy
    calc
      _ = _ := finiteGromovWassersteinBarycenterObjective_unique p ε w μ ν A x.1 hx
      _ ≤ _ := h (y.1 default)
      _ = _ := (finiteGromovWassersteinBarycenterObjective_unique p ε w μ ν A y.1 hy).symm

/-- The scalar distortion objective for two equally weighted singleton inputs. -/
noncomputable def singletonPairObjective (p a b z : ℝ) : ℝ :=
  (|z - a| ^ p + |z - b| ^ p) / 2

/-- Any law on two inputs gives the corresponding weighted two-term scalar objective. -/
theorem finiteGromovWassersteinBarycenterObjective_unit_pair (p ε a b z : ℝ) (w : PMF Bool) :
    finiteGromovWassersteinBarycenterObjective p ε w (PMF.pure ()) (fun _ ↦ PMF.pure ())
      (fun j _ ↦ if j then b else a) (fun _ ↦ z, fun _ _ ↦ 1) =
        (w false).toReal * |z - a| ^ p + (w true).toReal * |z - b| ^ p := by
  rw [finiteGromovWassersteinBarycenterObjective_unique (hF := fun j ↦
    (mem_realPlans_unique_iff _ _ _).2 rfl)]
  simp [add_comm]

/-- An equal-mass pair of singleton inputs has the scalar pair objective. -/
theorem finiteGromovWassersteinBarycenterObjective_unit_pair_eq (p ε a b z : ℝ) (w : PMF Bool)
    (hw : ∀ j, (w j).toReal = 1 / 2) :
    finiteGromovWassersteinBarycenterObjective p ε w (PMF.pure ()) (fun _ ↦ PMF.pure ())
      (fun j _ ↦ if j then b else a) (fun _ ↦ z, fun _ _ ↦ 1) = singletonPairObjective p a b z := by
  rw [finiteGromovWassersteinBarycenterObjective_unit_pair, hw, hw, singletonPairObjective]
  ring

/-- For two equally weighted inputs, joint minimization over feasible plans is the named scalar
pair problem evaluated at the kernel's single value. -/
theorem isMinOn_finiteGromovWassersteinBarycenterObjective_unit_pair_iff (p ε a b : ℝ)
    (w : PMF Bool) (hw : ∀ j, (w j).toReal = 1 / 2)
    (x : (Unit × Unit → ℝ) × (Bool → Unit × Unit → ℝ))
    (hx : ∀ j, x.2 j ∈ RealPlans (PMF.pure ()) (PMF.pure ())) :
    IsMinOn (finiteGromovWassersteinBarycenterObjective p ε w (PMF.pure ()) (fun _ ↦ PMF.pure ())
      (fun j _ ↦ if j then b else a)) {y | ∀ j, y.2 j ∈ RealPlans (PMF.pure ()) (PMF.pure ())} x ↔
      IsMinOn (singletonPairObjective p a b) univ (x.1 default) := by
  rw [isMinOn_finiteGromovWassersteinBarycenterObjective_unique_iff _ _ _ _ _ _ _ hx]
  have h (z : ℝ) : (∑ j : Bool, (w j).toReal * |z - (if j then b else a)| ^ p) =
      singletonPairObjective p a b z := by
    simp only [Fintype.sum_bool, hw, Bool.false_eq_true, ite_false, ite_true,
      singletonPairObjective]
    ring
  exact iff_of_eq (congrArg (fun f ↦ IsMinOn f univ (x.1 default)) (funext h))

/-- On the unordered interval the exponent-one objective equals half the distance of its inputs. -/
theorem singletonPairObjective_one_of_mem_uIcc {a b z : ℝ} (hz : z ∈ uIcc a b) :
    singletonPairObjective 1 a b z = |b - a| / 2 := by
  simp only [singletonPairObjective, Real.rpow_one]
  rcases mem_uIcc.mp hz with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> grind [abs_of_nonneg, abs_of_nonpos]

/-- At exponent one the minimizers form the unordered interval between the two input values. -/
@[simp] theorem isMinOn_singletonPairObjective_one {a b z : ℝ} :
    IsMinOn (singletonPairObjective 1 a b) univ z ↔ z ∈ uIcc a b := by
  simp only [isMinOn_iff, mem_univ, forall_const]
  constructor
  · intro h
    have H := h a
    rw [singletonPairObjective_one_of_mem_uIcc left_mem_uIcc] at H
    simp only [singletonPairObjective, Real.rpow_one] at H
    have hdist : dist a z + dist z b = dist a b := by
      apply le_antisymm _ (dist_triangle a z b)
      rw [Real.dist_eq a z, Real.dist_eq z b, Real.dist_eq a b, abs_sub_comm a z, abs_sub_comm a b]
      linarith
    have hbtw := dist_add_dist_eq_iff.mp hdist
    rcases le_total a b with hab | hba
    · exact (uIcc_of_le hab).symm ▸ (wbtw_iff_of_le hab).1 hbtw
    · exact (uIcc_of_ge hba).symm ▸ (wbtw_iff_of_le hba).1 hbtw.symm
  · intro hz y
    rw [singletonPairObjective_one_of_mem_uIcc hz]
    simp only [singletonPairObjective, Real.rpow_one]
    linarith [abs_sub_le b y a, abs_sub_comm b y]

/-- The quadratic objective splits into squared displacement and its minimum value. -/
theorem singletonPairObjective_two (a b z : ℝ) :
    singletonPairObjective 2 a b z = (z - (a + b) / 2) ^ 2 + ((b - a) / 2) ^ 2 := by
  have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z a b
  rw [Real.dist_eq z a, Real.dist_eq z b, Real.dist_eq z _, Real.dist_eq a b,
    midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, abs_sub_comm a b] at h
  simp only [singletonPairObjective, Real.rpow_two, sq_abs]
  rw [div_pow, sq_abs] at h
  simp only [sq_abs] at h
  linarith only [h]

/-- At exponent two the midpoint is the unique minimizer. -/
@[simp] theorem isMinOn_singletonPairObjective_two (a b z : ℝ) :
    IsMinOn (singletonPairObjective 2 a b) univ z ↔ z = (a + b) / 2 := by
  simp only [isMinOn_iff, mem_univ, forall_const, singletonPairObjective_two]
  constructor
  · intro h
    specialize h ((a + b) / 2)
    nlinarith [sq_nonneg (z - (a + b) / 2)]
  · rintro rfl y
    nlinarith [sq_nonneg (y - (a + b) / 2)]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Barycenter.Basic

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
    apply_eq_one_of_mem_realPlans_unique (hF j) q
  have hm : (Matrix.of fun i k ↦ F j (i, k)) =
      Matrix.vecMulVec (fun i ↦ (μ i).toReal) (fun k ↦ (ν j k).toReal) := by
    ext i k
    simp [Matrix.vecMulVec, h, PMF.apply_eq_one_of_subsingleton]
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

/-- The value of the two-input scalar objective at a candidate. -/
theorem singletonPairObjective_def (p a b z : ℝ) :
    singletonPairObjective p a b z = (|z - a| ^ p + |z - b| ^ p) / 2 := (rfl)

private theorem sum_bool_eq_singletonPairObjective (p z : ℝ) (A : Bool → ℝ) (w : PMF Bool)
    (hw : ∀ j, (w j).toReal = 1 / 2) :
    (∑ j, (w j).toReal * |z - A j| ^ p) = singletonPairObjective p (A false) (A true) z := by
  rw [Fintype.sum_bool, hw, hw, singletonPairObjective_def]
  ring

/-- The weighted two-input objective on arbitrary singleton carriers and feasible plans. -/
theorem finiteGromovWassersteinBarycenterObjective_unique_pair (p ε : ℝ) (w : PMF Bool)
    (μ : PMF ι) (ν : Bool → PMF κ) (A : Bool → κ × κ → ℝ) (Z : ι × ι → ℝ)
    {F : Bool → ι × κ → ℝ} (hF : ∀ j, F j ∈ RealPlans μ (ν j)) :
    finiteGromovWassersteinBarycenterObjective p ε w μ ν A (Z, F) =
      (w false).toReal * |Z default - A false default| ^ p +
      (w true).toReal * |Z default - A true default| ^ p := by
  rw [finiteGromovWassersteinBarycenterObjective_unique p ε w μ ν A Z hF,
    Fintype.sum_bool, add_comm]

/-- At equal weights, the objective on feasible singleton plans equals the scalar pair objective. -/
theorem finiteGromovWassersteinBarycenterObjective_unique_pair_eq (p ε : ℝ) (w : PMF Bool)
    (hw : ∀ j, (w j).toReal = 1 / 2) (μ : PMF ι) (ν : Bool → PMF κ) (A : Bool → κ × κ → ℝ)
    (Z : ι × ι → ℝ) {F : Bool → ι × κ → ℝ} (hF : ∀ j, F j ∈ RealPlans μ (ν j)) :
    finiteGromovWassersteinBarycenterObjective p ε w μ ν A (Z, F) =
      singletonPairObjective p (A false default) (A true default) (Z default) := by
  rw [finiteGromovWassersteinBarycenterObjective_unique p ε w μ ν A Z hF]
  exact sum_bool_eq_singletonPairObjective p _ _ w hw

/-- The scalar pair problem characterizes joint minimizers for any equal-weight singleton inputs. -/
theorem isMinOn_finiteGromovWassersteinBarycenterObjective_unique_pair_iff (p ε : ℝ) (w : PMF Bool)
    (hw : ∀ j, (w j).toReal = 1 / 2) (μ : PMF ι) (ν : Bool → PMF κ) (A : Bool → κ × κ → ℝ)
    (x : (ι × ι → ℝ) × (Bool → ι × κ → ℝ)) (hx : ∀ j, x.2 j ∈ RealPlans μ (ν j)) :
    IsMinOn (finiteGromovWassersteinBarycenterObjective p ε w μ ν A)
      {y | ∀ j, y.2 j ∈ RealPlans μ (ν j)} x ↔
      IsMinOn (singletonPairObjective p (A false default) (A true default)) univ (x.1 default) := by
  rw [isMinOn_finiteGromovWassersteinBarycenterObjective_unique_iff _ _ _ _ _ _ _ hx]
  simp_rw [sum_bool_eq_singletonPairObjective p _ _ w hw]

/-- Any law on two inputs gives the corresponding weighted two-term scalar objective. -/
theorem finiteGromovWassersteinBarycenterObjective_unit_pair (p ε a b z : ℝ) (w : PMF Bool) :
    finiteGromovWassersteinBarycenterObjective p ε w (PMF.pure ()) (fun _ ↦ PMF.pure ())
      (fun j _ ↦ if j then b else a) (fun _ ↦ z, fun _ _ ↦ 1) =
        (w false).toReal * |z - a| ^ p + (w true).toReal * |z - b| ^ p := by
  exact finiteGromovWassersteinBarycenterObjective_unique_pair p ε w _ _ _ _
    (fun j ↦ (mem_realPlans_unique_iff _ _ _).2 rfl)

/-- An equal-mass pair of singleton inputs has the scalar pair objective. -/
theorem finiteGromovWassersteinBarycenterObjective_unit_pair_eq (p ε a b z : ℝ) (w : PMF Bool)
    (hw : ∀ j, (w j).toReal = 1 / 2) :
    finiteGromovWassersteinBarycenterObjective p ε w (PMF.pure ()) (fun _ ↦ PMF.pure ())
      (fun j _ ↦ if j then b else a) (fun _ ↦ z, fun _ _ ↦ 1) = singletonPairObjective p a b z := by
  exact finiteGromovWassersteinBarycenterObjective_unique_pair_eq p ε w hw _ _ _ _
    (fun j ↦ (mem_realPlans_unique_iff _ _ _).2 rfl)

/-- For two equally weighted inputs, joint minimization over feasible plans is the named scalar
pair problem evaluated at the kernel's single value. -/
theorem isMinOn_finiteGromovWassersteinBarycenterObjective_unit_pair_iff (p ε a b : ℝ)
    (w : PMF Bool) (hw : ∀ j, (w j).toReal = 1 / 2)
    (x : (Unit × Unit → ℝ) × (Bool → Unit × Unit → ℝ))
    (hx : ∀ j, x.2 j ∈ RealPlans (PMF.pure ()) (PMF.pure ())) :
    IsMinOn (finiteGromovWassersteinBarycenterObjective p ε w (PMF.pure ()) (fun _ ↦ PMF.pure ())
      (fun j _ ↦ if j then b else a)) {y | ∀ j, y.2 j ∈ RealPlans (PMF.pure ()) (PMF.pure ())} x ↔
      IsMinOn (singletonPairObjective p a b) univ (x.1 default) := by
  exact isMinOn_finiteGromovWassersteinBarycenterObjective_unique_pair_iff p ε w hw _ _ _ x hx

/-- On the unordered interval the exponent-one objective equals half the distance of its inputs. -/
theorem singletonPairObjective_one_of_mem_uIcc {a b z : ℝ} (hz : z ∈ uIcc a b) :
    singletonPairObjective 1 a b z = |b - a| / 2 := by
  simp only [singletonPairObjective_def, Real.rpow_one]
  rcases mem_uIcc.mp hz with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> grind [abs_of_nonneg, abs_of_nonpos]

/-- At exponent one the minimizers form the unordered interval between the two input values. -/
@[simp] theorem isMinOn_singletonPairObjective_one {a b z : ℝ} :
    IsMinOn (singletonPairObjective 1 a b) univ z ↔ z ∈ uIcc a b := by
  simp only [isMinOn_iff, mem_univ, forall_const]
  constructor
  · intro h
    have H := h a
    rw [singletonPairObjective_one_of_mem_uIcc left_mem_uIcc] at H
    simp only [singletonPairObjective_def, Real.rpow_one] at H
    rw [mem_uIcc]
    grind [abs_of_nonneg, abs_of_nonpos]
  · intro hz y
    rw [singletonPairObjective_one_of_mem_uIcc hz]
    simp only [singletonPairObjective_def, Real.rpow_one]
    linarith [abs_sub_le b y a, abs_sub_comm b y]

/-- The quadratic objective splits into squared displacement and its minimum value. -/
theorem singletonPairObjective_two (a b z : ℝ) :
    singletonPairObjective 2 a b z = (z - (a + b) / 2) ^ 2 + ((b - a) / 2) ^ 2 := by
  simp only [singletonPairObjective_def, Real.rpow_two, sq_abs]
  ring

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

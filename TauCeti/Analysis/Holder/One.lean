/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.UniformLimitsDeriv
public import TauCeti.Analysis.Holder.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Bounded `C^{1,α}` maps

This file constructs the normed space of bounded continuously differentiable maps whose Fréchet
derivative is bounded and globally Hölder continuous, and proves that it is Banach when the
codomain is Banach.  Its norm is the maximum of the supremum norm of the function and the
`HolderSpace` norm of its derivative.  This is an equivalent form of the usual `C^{1,α}` norm

`‖f‖_∞ + ‖Df‖_∞ + [Df]_α`.

An element is represented by a bounded continuous function and a Hölder-space derivative, subject
to the condition that the latter is the Fréchet derivative of the former.  The derivative field is
therefore uniquely determined, and `C1HolderSpace.ext` only asks for equality of the functions.

This is the first positive-order member of the bounded global `C^{k,α}` scale used in Schauder
estimates.  It extends `TauCeti.HolderSpace`, which supplies the order-zero member and the complete
space in which the derivative fields converge.

## Main declarations

* `TauCeti.C1HolderSpace`: bounded `C¹` maps with bounded globally `α`-Hölder derivative.
* `TauCeti.C1HolderSpace.valueL`: the continuous linear map forgetting the derivative.
* `TauCeti.C1HolderSpace.fderivL`: the continuous linear map returning the Hölder derivative.
* `TauCeti.C1HolderSpace.instCompleteSpace`: the Banach-space structure.
* `TauCeti.C1HolderSpace.apply_eq_apply_of_one_lt`: constancy at exponents greater than one.

## References

L. C. Evans, *Partial Differential Equations*, Section 6.3; D. Gilbarg and N. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Section 4.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter Topology
open scoped NNReal BoundedContinuousFunction

universe u v

variable (α : ℝ≥0) (E : Type u) (F : Type v)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace C1HolderSpace

/-- The ambient jet space for bounded `C^{1,α}` maps: a bounded continuous value field paired with
a bounded globally Hölder derivative field. -/
private abbrev C1HolderJet := (E →ᵇ F) × HolderSpace α E (E →L[ℝ] F)

/-- The space of bounded `C¹` maps whose Fréchet derivative is bounded and globally
`α`-Hölder.  Its inherited product norm is

`max ‖f‖_∞ (‖Df‖_∞ + [Df]_α)`.
-/
-- The module system requires exposure while the declarations below construct and project through
-- this graph alias. The final `irreducible` attribute restores the abstraction boundary.
@[expose] def _root_.TauCeti.C1HolderSpace : Type _ :=
  let graph : Submodule ℝ ((E →ᵇ F) × HolderSpace α E (E →L[ℝ] F)) :=
    { carrier := {J | ∀ x, HasFDerivAt (J.1 : E → F) (J.2 x) x}
      zero_mem' := fun x ↦ by
        have hfun : ((0 : E →ᵇ F) : E → F) = fun _ ↦ 0 := by
          ext
          rfl
        have hder : (0 : HolderSpace α E (E →L[ℝ] F)) x = 0 := rfl
        rw [Prod.fst_zero, Prod.snd_zero, hfun, hder]
        exact hasFDerivAt_const (x := x) (c := (0 : F))
      add_mem' := fun {f g} hf hg x ↦ by
        have hfun : (((f + g).1 : E →ᵇ F) : E → F) =
            (f.1 : E → F) + (g.1 : E → F) := by
          ext
          rfl
        have hder : (f + g).2 x = f.2 x + g.2 x := rfl
        rw [hfun, hder]
        exact (hf x).add (hg x)
      smul_mem' := fun c {f} hf x ↦ by
        have hfun : (((c • f).1 : E →ᵇ F) : E → F) = c • (f.1 : E → F) := by
          ext
          rfl
        have hder : (c • f).2 x = c • f.2 x := rfl
        rw [hfun, hder]
        exact (hf x).const_smul c }
  graph

variable {α : ℝ≥0} {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- The bodies of the next two instances are hidden from other modules, because the kernel ignores
-- the `irreducible` attribute further down in this file and would unfold them.
@[no_expose]
instance instNormedAddCommGroup : NormedAddCommGroup (C1HolderSpace α E F) := by
  unfold C1HolderSpace
  infer_instance

@[no_expose]
instance instNormedSpace : NormedSpace ℝ (C1HolderSpace α E F) := by
  unfold C1HolderSpace
  infer_instance

private abbrev toJet (f : C1HolderSpace α E F) : C1HolderJet α E F := f.val

private theorem norm_toJet (f : C1HolderSpace α E F) : ‖toJet f‖ = ‖f‖ :=
  Submodule.norm_coe f

/-- A bounded `C^{1,α}` element coerces to its underlying function from `E` to `F`. -/
instance instCoeFun : CoeFun (C1HolderSpace α E F) fun _ ↦ E → F :=
  ⟨fun f ↦ f.val.1⟩

attribute [irreducible] instCoeFun

/-- The underlying bounded continuous function of a bounded `C^{1,α}` map. -/
def toBoundedContinuousFunction (f : C1HolderSpace α E F) : E →ᵇ F := f.val.1

/-- The Fréchet derivative, as a bounded globally Hölder function with values in continuous
linear maps. -/
def fderiv (f : C1HolderSpace α E F) : HolderSpace α E (E →L[ℝ] F) := f.val.2

private theorem toBoundedContinuousFunction_eq_fst (f : C1HolderSpace α E F) :
    toBoundedContinuousFunction f = (toJet f).1 := rfl

private theorem fderiv_eq_snd (f : C1HolderSpace α E F) :
    fderiv f = (toJet f).2 := rfl

@[simp]
theorem toBoundedContinuousFunction_apply (f : C1HolderSpace α E F) (x : E) :
    toBoundedContinuousFunction f x = f x := by
  rw [instCoeFun]
  rfl

/-- Construct a bounded `C^{1,α}` map from a function, its Hölder derivative, and the derivative
identity. -/
def mk (f : E →ᵇ F) (f' : HolderSpace α E (E →L[ℝ] F))
    (hf : ∀ x, HasFDerivAt (f : E → F) (f' x) x) : C1HolderSpace α E F :=
  ⟨(f, f'), hf⟩

@[simp]
theorem toBoundedContinuousFunction_mk (f : E →ᵇ F)
    (f' : HolderSpace α E (E →L[ℝ] F)) (hf) :
    toBoundedContinuousFunction (mk f f' hf) = f := (rfl)

@[simp]
theorem fderiv_mk (f : E →ᵇ F) (f' : HolderSpace α E (E →L[ℝ] F)) (hf) :
    fderiv (mk f f' hf) = f' := (rfl)

/-- The constant map as a bounded `C^{1,α}` map. -/
def const (c : F) : C1HolderSpace α E F :=
  mk (BoundedContinuousFunction.const E c) 0 fun x ↦ by
    have hder : (0 : HolderSpace α E (E →L[ℝ] F)) x = 0 := rfl
    rw [hder]
    exact hasFDerivAt_const (x := x) (c := c)

@[simp]
theorem const_apply (c : F) (x : E) : const (α := α) (E := E) c x = c := by
  rw [← toBoundedContinuousFunction_apply, const, toBoundedContinuousFunction_mk]
  exact BoundedContinuousFunction.const_apply' x c

/-- A constant bounded `C^{1,α}` map has zero derivative. -/
@[simp]
theorem fderiv_const (c : F) : fderiv (const (α := α) (E := E) c) = 0 := by
  rw [const, fderiv_mk]

/-- The recorded derivative is the Fréchet derivative of the underlying function. -/
theorem hasFDerivAt (f : C1HolderSpace α E F) (x : E) :
    HasFDerivAt (f : E → F) (fderiv f x) x :=
  by
    rw [instCoeFun, fderiv]
    exact f.property x

/-- The derivative accessor agrees with Mathlib's `fderiv`. -/
@[simp]
theorem fderiv_eq (f : C1HolderSpace α E F) (x : E) :
    _root_.fderiv ℝ (f : E → F) x = fderiv f x :=
  (hasFDerivAt f x).fderiv

/-- A bounded `C^{1,α}` map is differentiable. -/
theorem differentiable (f : C1HolderSpace α E F) : Differentiable ℝ (f : E → F) :=
  fun x ↦ (hasFDerivAt f x).differentiableAt

/-- A bounded `C^{1,α}` map is continuously differentiable. -/
theorem contDiff_one (f : C1HolderSpace α E F) : ContDiff ℝ 1 (f : E → F) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable f, ?_⟩
  have hEq : _root_.fderiv ℝ (f : E → F) =
      ((fderiv f).toBoundedContinuousFunction : E → E →L[ℝ] F) := by
    funext x
    exact (fderiv_eq f x).trans
      (HolderSpace.toBoundedContinuousFunction_apply (fderiv f) x).symm
  rw [hEq]
  exact (fderiv f).toBoundedContinuousFunction.continuous

/-- The derivative field of a bounded `C^{1,α}` map is globally `α`-Hölder. -/
theorem memHolder_fderiv (f : C1HolderSpace α E F) :
    MemHolder α (fun x ↦ _root_.fderiv ℝ (f : E → F) x) := by
  have hEq : (fun x ↦ _root_.fderiv ℝ (f : E → F) x) =
      ((fderiv f).toBoundedContinuousFunction : E → E →L[ℝ] F) := by
    funext x
    exact (fderiv_eq f x).trans
      (HolderSpace.toBoundedContinuousFunction_apply (fderiv f) x).symm
  rw [hEq]
  exact (fderiv f).memHolder

/-- Two bounded `C^{1,α}` maps are equal when their underlying functions agree pointwise. -/
@[ext]
theorem ext {f g : C1HolderSpace α E F} (h : ∀ x, f x = g x) : f = g := by
  have hvalue : toBoundedContinuousFunction f = toBoundedContinuousFunction g := by
    ext x
    rw [toBoundedContinuousFunction_apply, toBoundedContinuousFunction_apply]
    exact h x
  apply Subtype.ext
  apply Prod.ext hvalue
  apply HolderSpace.ext
  intro x
  calc
      fderiv f x = _root_.fderiv ℝ (f : E → F) x := (fderiv_eq f x).symm
      _ = _root_.fderiv ℝ (g : E → F) x := by
        congr 1
        exact funext h
      _ = fderiv g x := fderiv_eq g x

/-- Forgetting the derivative defines a continuous linear map to bounded continuous functions. -/
def valueL : C1HolderSpace α E F →L[ℝ] (E →ᵇ F) :=
  (ContinuousLinearMap.fst ℝ (E →ᵇ F) (HolderSpace α E (E →L[ℝ] F))).comp (by
    unfold C1HolderSpace
    exact Submodule.subtypeL _)

@[simp]
theorem valueL_apply (f : C1HolderSpace α E F) :
    valueL f = toBoundedContinuousFunction f :=
  (rfl)

/-- Returning the derivative defines a continuous linear map to the global Hölder space. -/
def fderivL : C1HolderSpace α E F →L[ℝ] HolderSpace α E (E →L[ℝ] F) :=
  (ContinuousLinearMap.snd ℝ (E →ᵇ F) (HolderSpace α E (E →L[ℝ] F))).comp (by
    unfold C1HolderSpace
    exact Submodule.subtypeL _)

@[simp]
theorem fderivL_apply (f : C1HolderSpace α E F) : fderivL f = fderiv f := (rfl)

@[simp]
theorem toBoundedContinuousFunction_zero :
    toBoundedContinuousFunction (0 : C1HolderSpace α E F) = 0 := by
  simpa only [valueL_apply] using (valueL (α := α) (E := E) (F := F)).map_zero

@[simp]
theorem toBoundedContinuousFunction_add (f g : C1HolderSpace α E F) :
    toBoundedContinuousFunction (f + g) =
      toBoundedContinuousFunction f + toBoundedContinuousFunction g := by
  simpa only [valueL_apply] using (valueL (α := α) (E := E) (F := F)).map_add f g

@[simp]
theorem toBoundedContinuousFunction_smul (c : ℝ) (f : C1HolderSpace α E F) :
    toBoundedContinuousFunction (c • f) = c • toBoundedContinuousFunction f := by
  simpa only [valueL_apply] using (valueL (α := α) (E := E) (F := F)).map_smul c f

@[simp]
theorem fderiv_zero : fderiv (0 : C1HolderSpace α E F) = 0 := by
  simpa only [fderivL_apply] using (fderivL (α := α) (E := E) (F := F)).map_zero

@[simp]
theorem fderiv_add (f g : C1HolderSpace α E F) :
    fderiv (f + g) = fderiv f + fderiv g := by
  simpa only [fderivL_apply] using (fderivL (α := α) (E := E) (F := F)).map_add f g

@[simp]
theorem fderiv_smul (c : ℝ) (f : C1HolderSpace α E F) :
    fderiv (c • f) = c • fderiv f := by
  simpa only [fderivL_apply] using (fderivL (α := α) (E := E) (F := F)).map_smul c f

@[simp]
theorem zero_apply (x : E) : (0 : C1HolderSpace α E F) x = 0 := by
  rw [← toBoundedContinuousFunction_apply, toBoundedContinuousFunction_zero]
  rfl

@[simp]
theorem add_apply (f g : C1HolderSpace α E F) (x : E) :
    (f + g) x = f x + g x := by
  rw [← toBoundedContinuousFunction_apply, toBoundedContinuousFunction_add,
    _root_.add_apply, toBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_apply]

@[simp]
theorem neg_apply (f : C1HolderSpace α E F) (x : E) : (-f) x = -f x := by
  rw [eq_neg_iff_add_eq_zero, ← add_apply, neg_add_cancel, zero_apply]

@[simp]
theorem sub_apply (f g : C1HolderSpace α E F) (x : E) :
    (f - g) x = f x - g x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

@[simp]
theorem smul_apply (c : ℝ) (f : C1HolderSpace α E F) (x : E) :
    (c • f) x = c • f x := by
  rw [← toBoundedContinuousFunction_apply, toBoundedContinuousFunction_smul,
    _root_.smul_apply, toBoundedContinuousFunction_apply]

/-- The `C^{1,α}` norm is the maximum of the supremum norm of the function and the
supremum-plus-Hölder norm of its derivative. -/
theorem norm_eq_max (f : C1HolderSpace α E F) :
    ‖f‖ = max ‖toBoundedContinuousFunction f‖ ‖fderiv f‖ := by
  rw [← norm_toJet f]
  rw [toBoundedContinuousFunction_eq_fst, fderiv_eq_snd]
  simpa only [Submodule.norm_coe] using
    Prod.norm_def (toJet f)

/-- The supremum norm of the function is controlled by the `C^{1,α}` norm. -/
theorem norm_toBoundedContinuousFunction_le (f : C1HolderSpace α E F) :
    ‖toBoundedContinuousFunction f‖ ≤ ‖f‖ := by
  rw [← norm_toJet f]
  rw [toBoundedContinuousFunction_eq_fst]
  simpa only [Submodule.norm_coe] using
    norm_fst_le (toJet f)

/-- Pointwise evaluation is bounded by the `C^{1,α}` norm. -/
theorem norm_apply_le (f : C1HolderSpace α E F) (x : E) : ‖f x‖ ≤ ‖f‖ := by
  rw [← toBoundedContinuousFunction_apply]
  exact (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
    f.norm_toBoundedContinuousFunction_le

/-- The Hölder-space norm of the derivative is controlled by the `C^{1,α}` norm. -/
theorem norm_fderiv_le (f : C1HolderSpace α E F) : ‖fderiv f‖ ≤ ‖f‖ := by
  rw [← norm_toJet f]
  rw [fderiv_eq_snd]
  simpa only [Submodule.norm_coe] using
    norm_snd_le (toJet f)

/-- The first-order derivative graph defining `C1HolderSpace` is closed. -/
private theorem isClosed_c1HolderSpace :
    IsClosed {J : C1HolderJet α E F |
      ∀ x, HasFDerivAt (J.1 : E → F) (J.2 x) x} := by
  let forgetHolder : C1HolderJet α E F →
      (E →ᵇ F) × (E →ᵇ (E →L[ℝ] F)) :=
    fun J ↦ (J.1, HolderSpace.toBoundedContinuousFunctionCLM J.2)
  have hcontinuous : Continuous forgetHolder :=
    continuous_fst.prodMk
      (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp continuous_snd)
  have hset : {J : C1HolderJet α E F |
        ∀ x, HasFDerivAt (J.1 : E → F) (J.2 x) x} =
      forgetHolder ⁻¹' {J | ∀ x, HasFDerivAt (J.1 : E → F) (J.2 x) x} := by
    ext J
    simp only [forgetHolder, Set.mem_ofPred_eq, Set.mem_preimage,
      HolderSpace.toBoundedContinuousFunctionCLM_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
  rw [hset]
  exact (isClosed_setOf_hasFDerivAt (E := E) (Y := F)).preimage hcontinuous

/-- Bounded `C^{1,α}` maps into a Banach space form a Banach space. -/
noncomputable instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (C1HolderSpace α E F) := by
  unfold C1HolderSpace
  exact (isClosed_c1HolderSpace (α := α) (E := E) (F := F)).completeSpace_coe

attribute [irreducible] instNormedAddCommGroup instNormedSpace
  _root_.TauCeti.C1HolderSpace

/-- The max norm of a constant `C1HolderSpace` map is the norm of its value. -/
@[simp]
theorem norm_const (c : F) : ‖const (α := α) (E := E) c‖ = ‖c‖ := by
  have hc : (const (α := α) (E := E) c).toBoundedContinuousFunction =
      BoundedContinuousFunction.const E c := by
    ext x
    simp only [toBoundedContinuousFunction_apply, const_apply,
      BoundedContinuousFunction.const_apply']
  rw [norm_eq_max, hc]
  simp only [fderiv_const, norm_zero, max_eq_left (norm_nonneg _),
    BoundedContinuousFunction.norm_const_eq]

/-- For `1 < α`, every bounded `C^{1,α}` map is constant. -/
theorem apply_eq_apply_of_one_lt (f : C1HolderSpace α E F) (hα : 1 < α) (x y : E) : f x = f y := by
  obtain ⟨C, hC⟩ := f.memHolder_fderiv
  let D := f.fderiv 0
  obtain ⟨c, hc⟩ := isOpen_univ.exists_eq_add_of_fderiv_eq isPreconnected_univ
    (fun z _ ↦ (f.hasFDerivAt z).differentiableAt.differentiableWithinAt)
    D.differentiable.differentiableOn (fun z _ ↦ by
      rw [D.fderiv]
      simpa only [fderiv_eq] using
        (hC.holderOnWith Set.univ).eq_of_one_lt hα isOpen_univ isPreconnected_univ
          (Set.mem_univ z) (Set.mem_univ (0 : E)))
  have haff (z : E) : f z = D z + c := hc (Set.mem_univ z)
  have hbound (z : E) : ‖D z‖ ≤ ‖f‖ + ‖c‖ := by
    have hz : D z = f z - c := by rw [haff z, add_sub_cancel_right]
    rw [hz]
    exact (norm_sub_le _ _).trans (add_le_add_left (f.norm_apply_le z) _)
  have hD : D.toLinearMap = 0 := D.toLinearMap.eq_zero_of_norm_apply_le hbound
  have hDz (z : E) : D z = 0 := by
    rw [← ContinuousLinearMap.coe_coe, hD, LinearMap.zero_apply]
  rw [haff x, haff y, hDz x, hDz y]

end C1HolderSpace

end TauCeti

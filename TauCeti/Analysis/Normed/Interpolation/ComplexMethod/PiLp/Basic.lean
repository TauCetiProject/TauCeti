/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.PiLp

/-!
# Topological and algebraic `PiLp` identifications for the complex method

For a finite family of compatible couples `C : ∀ i : ι, CompatibleCouple ℂ (X₀ i) (X₁ i) (V i)`
whose ambient spaces `V i` are `T₁` topological spaces with continuous addition, and exponents
`1 ≤ q₀, q₁ ≤ ∞`, this file records the coordinatewise identifications for Calderón's complex
interpolation space `(piLpFamily C q₀ q₁).ComplexMethodSpace θ`:

* `TauCeti.CompatibleCouple.piLpFamilyStripTracesEquiv`: the boundary trace space
  `(piLpFamily C q₀ q₁).stripTraces` is continuously linearly equivalent to `∀ i, (C i).stripTraces`
  via coordinatewise projection;
* `TauCeti.CompatibleCouple.ComplexMethodSpace.piLpFamilyContinuousLinearEquiv`: for any `q : ℝ≥0∞`
  and `θ : ℝ`, `(piLpFamily C q₀ q₁).ComplexMethodSpace θ` is continuously linearly equivalent to
  `PiLp q (fun i => (C i).ComplexMethodSpace θ)` via `ComplexMethodSpace.lift` and
  `ContinuousLinearMap.single`, without any exponent relation between `q₀, q₁, q, θ` or `1 ≤ q`.

The isometric theorem under the exponent relation `1 / q = (1 - θ) / q₀ + θ / q₁` is proved in
`TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp.Isometry`.
-/

public noncomputable section

open Complex Set
open scoped ENNReal ZeroAtInfty

namespace TauCeti.CompatibleCouple

section ComplexTraces

variable {ι : Type*} [Fintype ι]
variable {X₀ X₁ V : ι → Type*}
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℂ (X₀ i)]
  [∀ i, NormedAddCommGroup (X₁ i)] [∀ i, NormedSpace ℂ (X₁ i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, TopologicalSpace (V i)] [∀ i, ContinuousAdd (V i)] [∀ i, T1Space (V i)]

section
variable (C : ∀ i, CompatibleCouple ℂ (X₀ i) (X₁ i) (V i)) (q₀ q₁ : ℝ≥0∞)
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]

private def piLpFamilyStripTracesFwd :
    (piLpFamily C q₀ q₁).stripTraces →L[ℂ] ∀ i, (C i).stripTraces :=
  ContinuousLinearMap.pi fun i => stripTracesMap (PiLp.proj q₀ X₀ i) (PiLp.proj q₁ X₁ i)
    (fstToSum_proj_interFst_eq_sndToSum_proj_interSnd C q₀ q₁ i)

private def piLpFamilyStripTracesInv :
    (∀ i, (C i).stripTraces) →L[ℂ] (piLpFamily C q₀ q₁).stripTraces := by classical
  exact ∑ i : ι, (stripTracesMap (PiLp.singleCLM q₀ ℂ X₀ i) (PiLp.singleCLM q₁ ℂ X₁ i)
    (fstToSum_singleCLM_interFst_eq_sndToSum_singleCLM_interSnd C q₀ q₁ i)).comp
    (ContinuousLinearMap.proj i)

private theorem piLpFamilyStripTracesInv_apply_fst (h : ∀ i, (C i).stripTraces) (t : ℝ) (j : ι) :
    ((piLpFamilyStripTracesInv C q₀ q₁ h : C₀(ℝ, PiLp q₀ X₀) × C₀(ℝ, PiLp q₁ X₁)).1 t) j =
      (h j : C₀(ℝ, X₀ j) × C₀(ℝ, X₁ j)).1 t := by classical
  simp only [piLpFamilyStripTracesInv, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Submodule.coe_sum,
    Prod.fst_sum, WithLp.ofLp_sum, stripTracesMap_apply_fst, PiLp.singleCLM_apply]
  rw [Fintype.sum_eq_single j (fun _ h => PiLp.single_eq_of_ne _ h.symm _), PiLp.single_eq_same]

private theorem piLpFamilyStripTracesInv_apply_snd (h : ∀ i, (C i).stripTraces) (t : ℝ) (j : ι) :
    ((piLpFamilyStripTracesInv C q₀ q₁ h : C₀(ℝ, PiLp q₀ X₀) × C₀(ℝ, PiLp q₁ X₁)).2 t) j =
      (h j : C₀(ℝ, X₀ j) × C₀(ℝ, X₁ j)).2 t := by classical
  simp only [piLpFamilyStripTracesInv, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Submodule.coe_sum,
    Prod.snd_sum, WithLp.ofLp_sum, stripTracesMap_apply_snd, PiLp.singleCLM_apply]
  rw [Fintype.sum_eq_single j (fun _ h => PiLp.single_eq_of_ne _ h.symm _), PiLp.single_eq_same]

/-- Admissible boundary traces for `CompatibleCouple.piLpFamily C q₀ q₁` identify canonically with
tuples of admissible boundary traces `∀ i, (C i).stripTraces` via coordinatewise projection. -/
def piLpFamilyStripTracesEquiv : (piLpFamily C q₀ q₁).stripTraces ≃L[ℂ] ∀ i, (C i).stripTraces :=
  ContinuousLinearEquiv.ofContinuousLinearMap (piLpFamilyStripTracesFwd C q₀ q₁)
    (piLpFamilyStripTracesInv C q₀ q₁)
    (ContinuousLinearMap.ext fun _ => funext fun _ => Subtype.ext (Prod.ext
      (ZeroAtInftyContinuousMap.ext fun _ => by simp [piLpFamilyStripTracesFwd,
        piLpFamilyStripTracesInv_apply_fst])
      (ZeroAtInftyContinuousMap.ext fun _ => by simp [piLpFamilyStripTracesFwd,
        piLpFamilyStripTracesInv_apply_snd])))
    (ContinuousLinearMap.ext fun _ => Subtype.ext (Prod.ext
      (ZeroAtInftyContinuousMap.ext fun _ => PiLp.ext fun _ => by
        simp [piLpFamilyStripTracesInv_apply_fst, piLpFamilyStripTracesFwd])
      (ZeroAtInftyContinuousMap.ext fun _ => PiLp.ext fun _ => by
        simp [piLpFamilyStripTracesInv_apply_snd, piLpFamilyStripTracesFwd])))

private theorem piLpFamilyStripTracesEquiv_apply_eq_fwd (g : (piLpFamily C q₀ q₁).stripTraces) :
    piLpFamilyStripTracesEquiv C q₀ q₁ g = piLpFamilyStripTracesFwd C q₀ q₁ g := (rfl)

@[simp] theorem piLpFamilyStripTracesEquiv_apply_fst (g : (piLpFamily C q₀ q₁).stripTraces)
    (i : ι) (t : ℝ) : (piLpFamilyStripTracesEquiv C q₀ q₁ g i : C₀(ℝ, X₀ i) × C₀(ℝ, X₁ i)).1 t =
      (g : C₀(ℝ, PiLp q₀ X₀) × C₀(ℝ, PiLp q₁ X₁)).1 t i := by
  simp [piLpFamilyStripTracesEquiv_apply_eq_fwd, piLpFamilyStripTracesFwd]

@[simp] theorem piLpFamilyStripTracesEquiv_apply_snd (g : (piLpFamily C q₀ q₁).stripTraces)
    (i : ι) (t : ℝ) : (piLpFamilyStripTracesEquiv C q₀ q₁ g i : C₀(ℝ, X₀ i) × C₀(ℝ, X₁ i)).2 t =
      (g : C₀(ℝ, PiLp q₀ X₀) × C₀(ℝ, PiLp q₁ X₁)).2 t i := by
  simp [piLpFamilyStripTracesEquiv_apply_eq_fwd, piLpFamilyStripTracesFwd]

@[simp] theorem piLpFamilyStripTracesEquiv_symm_apply_fst (h : ∀ i, (C i).stripTraces)
    (t : ℝ) (i : ι) : (((piLpFamilyStripTracesEquiv C q₀ q₁).symm h :
      C₀(ℝ, PiLp q₀ X₀) × C₀(ℝ, PiLp q₁ X₁)).1 t) i = (h i : C₀(ℝ, X₀ i) × C₀(ℝ, X₁ i)).1 t := by
  rw [← piLpFamilyStripTracesEquiv_apply_fst, ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem piLpFamilyStripTracesEquiv_symm_apply_snd (h : ∀ i, (C i).stripTraces)
    (t : ℝ) (i : ι) : (((piLpFamilyStripTracesEquiv C q₀ q₁).symm h :
      C₀(ℝ, PiLp q₀ X₀) × C₀(ℝ, PiLp q₁ X₁)).2 t) i = (h i : C₀(ℝ, X₀ i) × C₀(ℝ, X₁ i)).2 t := by
  rw [← piLpFamilyStripTracesEquiv_apply_snd, ContinuousLinearEquiv.apply_symm_apply]

/-- `stripFunction` evaluation at `z` commutes coordinatewise with
`piLpFamilyStripTracesEquiv`. -/
@[simp] theorem stripFunction_piLpFamilyStripTracesEquiv_apply
    (g : (piLpFamily C q₀ q₁).stripTraces) (i : ι) (z : ℂ) :
    (C i).stripFunction (piLpFamilyStripTracesEquiv C q₀ q₁ g i) z =
      piLpFamilySumEquiv C q₀ q₁ ((piLpFamily C q₀ q₁).stripFunction g z) i := by
  rw [← stripEval_apply, ← stripEval_apply, piLpFamilyStripTracesEquiv_apply_eq_fwd,
    piLpFamilyStripTracesFwd, ContinuousLinearMap.pi_apply, stripEval_stripTracesMap _ _ _,
    ← piLpFamilySumEquiv_apply_eq_sumLift]

/-- `stripFunction` evaluation at `z` on a trace pair assembled with
`(piLpFamilyStripTracesEquiv C q₀ q₁).symm h` projects coordinatewise to
`(C i).stripFunction (h i) z`. -/
@[simp] theorem piLpFamilySumEquiv_stripFunction_piLpFamilyStripTracesEquiv_symm
    (h : ∀ i, (C i).stripTraces) (z : ℂ) (i : ι) : piLpFamilySumEquiv C q₀ q₁
      ((piLpFamily C q₀ q₁).stripFunction ((piLpFamilyStripTracesEquiv C q₀ q₁).symm h) z) i =
    (C i).stripFunction (h i) z := by
  rw [← stripFunction_piLpFamilyStripTracesEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

end

end ComplexTraces

namespace ComplexMethodSpace

section PiLpFamilyContinuousLinearEquiv

variable {ι : Type*} [Fintype ι]
variable {X₀ X₁ V : ι → Type*}
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℂ (X₀ i)]
  [∀ i, NormedAddCommGroup (X₁ i)] [∀ i, NormedSpace ℂ (X₁ i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, TopologicalSpace (V i)] [∀ i, ContinuousAdd (V i)] [∀ i, T1Space (V i)]

section
variable (C : ∀ i, CompatibleCouple ℂ (X₀ i) (X₁ i) (V i)) (q₀ q₁ q : ℝ≥0∞)
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] (θ : ℝ)

private def piLpFamilyContinuousLinearEquivFwd :
    (piLpFamily C q₀ q₁).ComplexMethodSpace θ →L[ℂ]
      PiLp q (fun i => (C i).ComplexMethodSpace θ) :=
  lift
    ((PiLp.continuousLinearEquiv q ℂ
      (fun i => (C i).ComplexMethodSpace θ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        (mk θ).comp ((ContinuousLinearMap.proj i).comp
          (piLpFamilyStripTracesEquiv C q₀ q₁).toContinuousLinearMap)))
    fun g hg => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)]
      ext i
      rw [Pi.zero_apply, map_zero, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearEquiv.coe_coe, toSum_mk, stripEval_apply,
        stripFunction_piLpFamilyStripTracesEquiv_apply, ← stripEval_apply, hg, map_zero,
        Pi.zero_apply]

open Classical in
private def piLpFamilyContinuousLinearEquivInvSingle (i : ι) :
    (C i).ComplexMethodSpace θ →L[ℂ] (piLpFamily C q₀ q₁).ComplexMethodSpace θ :=
  lift
    ((mk θ).comp ((piLpFamilyStripTracesEquiv C q₀ q₁).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℂ (fun j => (C j).stripTraces) i)))
    fun h hh => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ← map_zero (mk θ), mk_eq_mk_iff, map_zero]
      apply (piLpFamilySumEquiv C q₀ q₁).injective
      ext j
      rw [map_zero, Pi.zero_apply, stripEval_apply,
        piLpFamilySumEquiv_stripFunction_piLpFamilyStripTracesEquiv_symm,
        ContinuousLinearMap.single_apply]
      rcases eq_or_ne j i with rfl | hji
      · simpa [Pi.single_eq_same, stripEval_apply] using hh
      · simp [Pi.single_eq_of_ne hji]

private def piLpFamilyContinuousLinearEquivInv :
    PiLp q (fun i => (C i).ComplexMethodSpace θ) →L[ℂ]
      (piLpFamily C q₀ q₁).ComplexMethodSpace θ := by
  classical
  exact ∑ i : ι, (piLpFamilyContinuousLinearEquivInvSingle C q₀ q₁ θ i).comp
    ((ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv q ℂ (fun j => (C j).ComplexMethodSpace θ)).toContinuousLinearMap)

private theorem piLpFamilyContinuousLinearEquivFwd_mk (g : (piLpFamily C q₀ q₁).stripTraces) :
    piLpFamilyContinuousLinearEquivFwd C q₀ q₁ q θ (mk θ g) =
      WithLp.toLp q fun i => mk θ (piLpFamilyStripTracesEquiv C q₀ q₁ g i) := by
  simp only [piLpFamilyContinuousLinearEquivFwd, lift_mk, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rfl

private theorem piLpFamilyContinuousLinearEquivInv_mk (h : ∀ i, (C i).stripTraces) :
    piLpFamilyContinuousLinearEquivInv C q₀ q₁ q θ (WithLp.toLp q fun i => mk θ (h i)) =
      mk θ ((piLpFamilyStripTracesEquiv C q₀ q₁).symm h) := by
  classical
  simp only [piLpFamilyContinuousLinearEquivInv, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply,
    PiLp.continuousLinearEquiv_apply, piLpFamilyContinuousLinearEquivInvSingle, lift_mk,
    ContinuousLinearMap.single_apply]
  rw [← map_sum, ← map_sum, Finset.univ_sum_single]

/-- Coordinatewise continuous linear equivalence between `(piLpFamily C q₀ q₁).ComplexMethodSpace θ`
and `PiLp q (fun i => (C i).ComplexMethodSpace θ)`. Constructed via `ComplexMethodSpace.lift` and
`ContinuousLinearMap.single`; unlike `piLpFamilyEquiv`, this topological isomorphism requires no
relation between `q₀`, `q₁`, `q`, and `θ`, and no `1 ≤ q` assumption on `q`. -/
def piLpFamilyContinuousLinearEquiv : (piLpFamily C q₀ q₁).ComplexMethodSpace θ ≃L[ℂ]
    PiLp q (fun i => (C i).ComplexMethodSpace θ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (piLpFamilyContinuousLinearEquivFwd C q₀ q₁ q θ)
    (piLpFamilyContinuousLinearEquivInv C q₀ q₁ q θ)
    (ContinuousLinearMap.ext fun v => by
      have hv : ∀ i, ∃ h : (C i).stripTraces, mk θ h = v i := fun i => mk_surjective (v i)
      choose h hh using hv
      have hv_eq : v = WithLp.toLp q fun i => mk θ (h i) := PiLp.ext fun i => (hh i).symm
      rw [hv_eq]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        piLpFamilyContinuousLinearEquivInv_mk, piLpFamilyContinuousLinearEquivFwd_mk]
      exact PiLp.ext fun i => by simp)
    (ContinuousLinearMap.ext fun u => by
      obtain ⟨g, rfl⟩ := mk_surjective u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        piLpFamilyContinuousLinearEquivFwd_mk, piLpFamilyContinuousLinearEquivInv_mk,
        ContinuousLinearEquiv.symm_apply_apply])

@[simp] theorem piLpFamilyContinuousLinearEquiv_mk_apply (g : (piLpFamily C q₀ q₁).stripTraces)
    (i : ι) : piLpFamilyContinuousLinearEquiv C q₀ q₁ q θ (mk θ g) i =
      mk θ (piLpFamilyStripTracesEquiv C q₀ q₁ g i) :=
  congrArg (fun v => v i) (piLpFamilyContinuousLinearEquivFwd_mk C q₀ q₁ q θ g)

@[simp] theorem toSum_piLpFamilyContinuousLinearEquiv_apply
    (u : (piLpFamily C q₀ q₁).ComplexMethodSpace θ) (i : ι) :
    toSum (piLpFamilyContinuousLinearEquiv C q₀ q₁ q θ u i) =
      piLpFamilySumEquiv C q₀ q₁ (toSum u) i := by
  obtain ⟨g, rfl⟩ := mk_surjective u
  simp [toSum_mk]

@[simp] theorem piLpFamilyContinuousLinearEquiv_symm_mk (h : ∀ i, (C i).stripTraces) :
    (piLpFamilyContinuousLinearEquiv C q₀ q₁ q θ).symm (WithLp.toLp q fun i => mk θ (h i)) =
      mk θ ((piLpFamilyStripTracesEquiv C q₀ q₁).symm h) :=
  piLpFamilyContinuousLinearEquivInv_mk C q₀ q₁ q θ h

@[simp] theorem toSum_piLpFamilyContinuousLinearEquiv_symm
    (v : PiLp q (fun i => (C i).ComplexMethodSpace θ)) :
    toSum ((piLpFamilyContinuousLinearEquiv C q₀ q₁ q θ).symm v) =
      (piLpFamilySumEquiv C q₀ q₁).symm fun i => toSum (v i) := by
  refine (piLpFamilySumEquiv C q₀ q₁).injective (funext fun i => ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply, ← toSum_piLpFamilyContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end

end PiLpFamilyContinuousLinearEquiv

end ComplexMethodSpace

end TauCeti.CompatibleCouple

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Convergence
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Sarason

/-!
# The spaces BMO and VMO

For a measure `μ` on a second-countable pseudometric space `X` and a real normed space `F`, the
space `TauCeti.BMO F μ` consists of the classes `f : X →ₘ[μ] F` of functions of bounded mean
oscillation, with the seminorm `‖f‖ = ‖f‖_{BMO}`. The seminorm vanishes exactly on the classes of
constant functions, so `BMO F μ` is a seminormed space whose separation quotient
`SeparationQuotient (BMO F μ)` is the normed space **BMO modulo constants**. Both are complete if
`F` is, `X` is proper and `μ` is finite on compact sets.

For a field `𝕜` of scalars of `F`, the functions of vanishing mean oscillation form a closed
`𝕜`-subspace `TauCeti.VMO F μ 𝕜` of `BMO F μ`. On a nontrivial finite-dimensional space with an
additive Haar measure it is a proper subspace, the closure of the uniformly continuous functions in
`BMO F μ`.

## Main declarations

* `TauCeti.BMO`, `TauCeti.MemBMO.toBMO`: the space BMO and the class of a function in it.
* `TauCeti.BMO.instSeminormedAddCommGroup`, `TauCeti.BMO.instNormedSpace`: the seminormed space
  structure.
* `TauCeti.BMO.norm_eq_zero_iff`, `TauCeti.BMO.separationQuotientMk_eq_mk_iff`: the seminorm
  vanishes exactly on constants, and two classes agree in the quotient if and only if they differ by
  a constant.
* `TauCeti.BMO.instCompleteSpace`: **BMO is complete**.
* `TauCeti.BMO.ofLpTop`, `TauCeti.BMO.not_surjective_ofLpTop`: the continuous linear map
  `L^∞ → BMO`, of norm at most `2`. It is not surjective, since `log ‖x‖` is not in `L^∞`.
* `TauCeti.VMO`, `TauCeti.VMO.isClosed`: the closed subspace VMO of BMO.
* `TauCeti.VMO.eq_closure_uniformContinuous`: **Sarason's theorem**, VMO is the closure of the
  uniformly continuous functions in BMO.
* `TauCeti.VMO.ne_top`: VMO is a proper subspace of BMO, since `log ‖x‖` is not in it.

## References

* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* D. Sarason, *Functions of vanishing mean oscillation*, Trans. Amer. Math. Soc. **207** (1975),
  391–405.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250, Springer,
  2014, Section 3.1.
-/

public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X F : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

/-! ### The space BMO -/

variable (F μ) in
/-- The space **BMO** of functions of bounded mean oscillation: the additive subgroup of
almost-everywhere classes `f : X →ₘ[μ] F` of locally integrable functions with finite BMO
seminorm. Constants are not quotiented out. -/
def BMO : AddSubgroup (X →ₘ[μ] F) where
  carrier := {f | MemBMO f μ}
  zero_mem' := memBMO_zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {f g} hf hg := (MemBMO.add hf hg).congr_ae (AEEqFun.coeFn_add f g).symm
  neg_mem' {f} hf := (MemBMO.neg hf).congr_ae (AEEqFun.coeFn_neg f).symm

/-- The element of `BMO F μ` given by a function of bounded mean oscillation. -/
def MemBMO.toBMO (f : X → F) (hf : MemBMO f μ) : BMO F μ :=
  ⟨AEEqFun.mk f hf.locallyIntegrable.aestronglyMeasurable,
    hf.congr_ae (AEEqFun.coeFn_mk _ _).symm⟩

namespace BMO

instance instCoeFun : CoeFun (BMO F μ) (fun _ => X → F) :=
  ⟨fun f => ((f : X →ₘ[μ] F) : X → F)⟩

@[ext high]
theorem ext {f g : BMO F μ} (h : f =ᵐ[μ] g) : f = g := by
  ext
  exact h

theorem mem_BMO_iff_memBMO {f : X →ₘ[μ] F} : f ∈ BMO F μ ↔ MemBMO f μ :=
  Iff.rfl

protected theorem memBMO (f : BMO F μ) : MemBMO f μ :=
  f.prop

@[fun_prop]
protected theorem stronglyMeasurable (f : BMO F μ) : StronglyMeasurable f :=
  f.val.stronglyMeasurable

@[fun_prop]
protected theorem aestronglyMeasurable (f : BMO F μ) : AEStronglyMeasurable f μ :=
  f.val.aestronglyMeasurable

variable (F μ) in
theorem coeFn_zero : ⇑(0 : BMO F μ) =ᵐ[μ] 0 :=
  AEEqFun.coeFn_zero

theorem coeFn_neg (f : BMO F μ) : ⇑(-f) =ᵐ[μ] -f :=
  AEEqFun.coeFn_neg _

theorem coeFn_add (f g : BMO F μ) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : BMO F μ) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub _ _

end BMO

namespace MemBMO

variable {f g : X → F}

theorem coeFn_toBMO (hf : MemBMO f μ) : hf.toBMO f =ᵐ[μ] f :=
  AEEqFun.coeFn_mk _ _

@[simp]
theorem toBMO_coeFn (f : BMO F μ) (hf : MemBMO f μ) : hf.toBMO f = f :=
  BMO.ext hf.coeFn_toBMO

@[simp]
theorem toBMO_eq_toBMO_iff (hf : MemBMO f μ) (hg : MemBMO g μ) :
    hf.toBMO f = hg.toBMO g ↔ f =ᵐ[μ] g :=
  ⟨fun h => hf.coeFn_toBMO.symm.trans (h ▸ hg.coeFn_toBMO),
    fun h => BMO.ext (hf.coeFn_toBMO.trans (h.trans hg.coeFn_toBMO.symm))⟩

@[simp]
theorem toBMO_zero (h : MemBMO (0 : X → F) μ) : h.toBMO 0 = 0 :=
  (rfl)

@[simp]
theorem toBMO_neg (hf : MemBMO f μ) : hf.neg.toBMO (-f) = -hf.toBMO f :=
  (rfl)

@[simp]
theorem toBMO_add (hf : MemBMO f μ) (hg : MemBMO g μ) :
    (hf.add hg).toBMO (f + g) = hf.toBMO f + hg.toBMO g :=
  (rfl)

@[simp]
theorem toBMO_sub (hf : MemBMO f μ) (hg : MemBMO g μ) :
    (hf.sub hg).toBMO (f - g) = hf.toBMO f - hg.toBMO g :=
  (rfl)

end MemBMO

namespace BMO

/-! ### The seminorm -/

instance instNorm : Norm (BMO F μ) where
  norm f := (bmoSeminorm f μ).toReal

theorem norm_def (f : BMO F μ) : ‖f‖ = (bmoSeminorm f μ).toReal :=
  (rfl)

theorem ofReal_norm (f : BMO F μ) : ENNReal.ofReal ‖f‖ = bmoSeminorm f μ := by
  rw [norm_def, ENNReal.ofReal_toReal (BMO.memBMO f).bmoSeminorm_ne_top]

@[simp]
theorem norm_toBMO {f : X → F} (hf : MemBMO f μ) : ‖hf.toBMO f‖ = (bmoSeminorm f μ).toReal := by
  rw [norm_def, bmoSeminorm_congr_ae hf.coeFn_toBMO]

/-- The BMO seminorm makes `BMO F μ` a seminormed group. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (BMO F μ) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := (‖·‖ : BMO F μ → ℝ)
      map_zero' := by
        rw [norm_def, bmoSeminorm_congr_ae (coeFn_zero F μ), bmoSeminorm_zero, ENNReal.toReal_zero]
      neg' f := by rw [norm_def, norm_def, bmoSeminorm_congr_ae (coeFn_neg f), bmoSeminorm_neg]
      add_le' f g := by
        have hf := (BMO.memBMO f).bmoSeminorm_ne_top
        have hg := (BMO.memBMO g).bmoSeminorm_ne_top
        rw [norm_def, norm_def, norm_def, bmoSeminorm_congr_ae (coeFn_add f g),
          ← ENNReal.toReal_add hf hg]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, hg⟩)
          (bmoSeminorm_add_le (BMO.aestronglyMeasurable f) (BMO.aestronglyMeasurable g)) }

theorem eNorm_def (f : BMO F μ) : ‖f‖ₑ = bmoSeminorm f μ := by
  rw [← _root_.ofReal_norm, ofReal_norm]

theorem edist_def (f g : BMO F μ) : edist f g = bmoSeminorm (⇑f - ⇑g) μ := by
  rw [eDist_eq_eNorm_sub, eNorm_def, bmoSeminorm_congr_ae (coeFn_sub f g)]

/-! ### Scalar multiplication -/

section SMul

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

theorem const_smul_mem_BMO (c : 𝕜) (f : BMO F μ) : c • (f : X →ₘ[μ] F) ∈ BMO F μ :=
  ((BMO.memBMO f).const_smul c).congr_ae (AEEqFun.coeFn_smul _ _).symm

instance instSMul : SMul 𝕜 (BMO F μ) :=
  ⟨fun c f => ⟨c • (f : X →ₘ[μ] F), const_smul_mem_BMO c f⟩⟩

@[simp, norm_cast]
theorem coe_smul (c : 𝕜) (f : BMO F μ) : ((c • f : BMO F μ) : X →ₘ[μ] F) = c • (f : X →ₘ[μ] F) :=
  (rfl)

instance instModule : Module 𝕜 (BMO F μ) :=
  fast_instance% Subtype.val_injective.module 𝕜 (BMO F μ).subtype coe_smul

theorem coeFn_smul (c : 𝕜) (f : BMO F μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  AEEqFun.coeFn_smul _ _

@[simp]
theorem _root_.TauCeti.MemBMO.toBMO_const_smul {f : X → F} (c : 𝕜) (hf : MemBMO f μ) :
    (hf.const_smul c).toBMO (c • f) = c • hf.toBMO f :=
  (rfl)

/-- `BMO F μ` is a seminormed space over the scalars of `F`. -/
instance instNormedSpace : NormedSpace 𝕜 (BMO F μ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, bmoSeminorm_congr_ae (coeFn_smul c f), bmoSeminorm_const_smul,
      ENNReal.toReal_mul, toReal_eNorm]

end SMul

/-! ### Constants, and the quotient by them -/

section Proper

variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ] [CompleteSpace F]

/-- The seminorm of BMO vanishes exactly on the constants. -/
theorem norm_eq_zero_iff {f : BMO F μ} : ‖f‖ = 0 ↔ ∃ b, f =ᵐ[μ] fun _ => b := by
  rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left (BMO.memBMO f).bmoSeminorm_ne_top,
    bmoSeminorm_eq_zero_iff (BMO.aestronglyMeasurable f)]

/-- Two elements of BMO are equal in the quotient `SeparationQuotient (BMO F μ)` if and only if
they differ by a constant almost everywhere. -/
theorem separationQuotientMk_eq_mk_iff {f g : BMO F μ} :
    SeparationQuotient.mk f = SeparationQuotient.mk g ↔ ∃ b, ∀ᵐ x ∂μ, f x = g x + b := by
  rw [← sub_eq_zero, ← SeparationQuotient.mk_sub, SeparationQuotient.mk_eq_zero_iff,
    norm_eq_zero_iff]
  refine exists_congr fun b => ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, coeFn_sub f g] with x hx hx'
    rw [← hx, hx', Pi.sub_apply, add_sub_cancel]
  · filter_upwards [h, coeFn_sub f g] with x hx hx'
    rw [hx', Pi.sub_apply, hx, add_sub_cancel_left]

/-- **BMO is complete.** Hence so is its quotient `SeparationQuotient (BMO F μ)` by the constants,
which is a Banach space. -/
instance instCompleteSpace : CompleteSpace (BMO F μ) := by
  have hμ (c : X) (r : ℝ) : μ (ball c r) ≠ ∞ := measure_ball_lt_top.ne
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : Tendsto (fun p : ℕ × ℕ => bmoSeminorm (⇑(u p.1) - ⇑(u p.2)) μ) atTop (𝓝 0) := by
    simpa only [← edist_dist, edist_def, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (cauchySeq_iff_tendsto_dist_atTop_0.1 hu)
  obtain ⟨g, -, hgi, hgfin, hg⟩ := exists_tendsto_bmoSeminorm_sub_of_cauchy hμ
    (fun n => BMO.aestronglyMeasurable (u n)) (fun n => (BMO.memBMO (u n)).bmoSeminorm_ne_top) hc
  have hgmem : MemBMO g μ := memBMO_iff.2
    ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, hgi x 1⟩,
      hgfin.lt_top⟩
  refine ⟨hgmem.toBMO g, tendsto_iff_edist_tendsto_0.2 (hg.congr fun n => ?_)⟩
  rw [edist_def]
  exact bmoSeminorm_congr_ae ((ae_eq_refl _).sub hgmem.coeFn_toBMO.symm)

end Proper

/-! ### Essentially bounded functions -/

section LpTop

variable [IsLocallyFiniteMeasure μ] (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

variable (F μ) in
/-- The inclusion `L^∞ ⊆ BMO`, as a continuous linear map. Its norm is at most `2`
(`TauCeti.BMO.norm_ofLpTop_le`). -/
def ofLpTop : Lp F ∞ μ →L[𝕜] BMO F μ :=
  LinearMap.mkContinuous
    { toFun f := (Lp.memLp f).memBMO.toBMO f
      map_add' f g := by
        rw [← MemBMO.toBMO_add, MemBMO.toBMO_eq_toBMO_iff]
        exact Lp.coeFn_add f g
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemBMO.toBMO_const_smul, MemBMO.toBMO_eq_toBMO_iff]
        exact Lp.coeFn_smul c f } 2 fun f => by
    rw [LinearMap.coe_mk, AddHom.coe_mk, norm_toBMO, Lp.norm_def, ← ENNReal.toReal_ofNat,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Lp.eLpNorm_ne_top f))
      (bmoSeminorm_le_two_mul_eLpNorm_top f μ)

theorem ofLpTop_apply (f : Lp F ∞ μ) : ofLpTop F μ 𝕜 f = (Lp.memLp f).memBMO.toBMO f :=
  (rfl)

theorem coeFn_ofLpTop (f : Lp F ∞ μ) : ofLpTop F μ 𝕜 f =ᵐ[μ] f :=
  (Lp.memLp f).memBMO.coeFn_toBMO

theorem norm_ofLpTop_apply_le (f : Lp F ∞ μ) : ‖ofLpTop F μ 𝕜 f‖ ≤ 2 * ‖f‖ := by
  rw [ofLpTop_apply, norm_toBMO, Lp.norm_def, ← ENNReal.toReal_ofNat, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Lp.eLpNorm_ne_top f))
    (bmoSeminorm_le_two_mul_eLpNorm_top f μ)

theorem norm_ofLpTop_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : ‖ofLpTop F μ 𝕜‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two (norm_ofLpTop_apply_le 𝕜)

end LpTop

end BMO

/-! ### The space VMO -/

section VMO

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

variable (F μ) in
/-- The space **VMO** of functions of vanishing mean oscillation, as a `𝕜`-subspace of
`BMO F μ`. -/
def VMO : Submodule 𝕜 (BMO F μ) where
  carrier := {f | MemVMO f μ}
  zero_mem' := memVMO_zero.congr_ae (BMO.coeFn_zero F μ).symm
  add_mem' {f g} hf hg := (MemVMO.add hf hg).congr_ae (BMO.coeFn_add f g).symm
  smul_mem' c f hf := (MemVMO.const_smul hf c).congr_ae (BMO.coeFn_smul c f).symm

variable {𝕜}

namespace VMO

theorem mem_VMO_iff_memVMO {f : BMO F μ} : f ∈ VMO F μ 𝕜 ↔ MemVMO f μ :=
  Iff.rfl

/-- The class in BMO of a function of bounded mean oscillation is in VMO if and only if the function
has vanishing mean oscillation. For instance this holds for uniformly continuous functions of
bounded mean oscillation (`UniformContinuous.memVMO`) and for continuous functions with compact
support (`Continuous.memVMO_of_hasCompactSupport`). -/
@[simp]
theorem toBMO_mem_VMO_iff {f : X → F} (hf : MemBMO f μ) : hf.toBMO f ∈ VMO F μ 𝕜 ↔ MemVMO f μ :=
  ⟨fun h => h.congr_ae hf.coeFn_toBMO, fun h => h.congr_ae hf.coeFn_toBMO.symm⟩

/-- **VMO is closed in BMO.** -/
theorem isClosed : IsClosed (VMO F μ 𝕜 : Set (BMO F μ)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  refine memVMO_of_tendsto_bmoSeminorm (BMO.memBMO f).locallyIntegrable hu
    ((tendsto_iff_edist_tendsto_0.1 hlim).congr fun n => ?_)
  rw [edist_comm, BMO.edist_def]

/-- **VMO is complete**, as a closed subspace of BMO. -/
instance instCompleteSpace [ProperSpace X] [IsFiniteMeasureOnCompacts μ] [CompleteSpace F] :
    CompleteSpace (VMO F μ 𝕜) :=
  isClosed.completeSpace_coe

end VMO

end VMO

/-! ### Finite-dimensional spaces -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- **Sarason's theorem**: on a finite-dimensional space with an additive Haar measure, VMO is the
closure in BMO of the set of classes of uniformly continuous functions. -/
theorem VMO.eq_closure_uniformContinuous [CompleteSpace F] {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    (VMO F ν 𝕜 : Set (BMO F ν)) =
      closure {f : BMO F ν | ∃ g : E → F, UniformContinuous g ∧ f =ᵐ[ν] g} := by
  refine Subset.antisymm (fun f hf => ?_) (closure_minimal ?_ VMO.isClosed)
  · obtain ⟨g, hg, hgb, hlim⟩ := MemVMO.exists_tendsto_bmoSeminorm_sub hf
    refine mem_closure_of_tendsto (f := fun k => (hgb k).toBMO (g k))
      (tendsto_iff_edist_tendsto_0.2 (hlim.congr fun k => ?_))
      (Eventually.of_forall fun k => ⟨g k, hg k, (hgb k).coeFn_toBMO⟩)
    rw [edist_comm, BMO.edist_def]
    exact bmoSeminorm_congr_ae ((ae_eq_refl _).sub (hgb k).coeFn_toBMO.symm)
  · rintro f ⟨g, hg, hfg⟩
    exact (hg.memVMO ((BMO.memBMO f).congr_ae hfg)).congr_ae hfg.symm

/-- On a nontrivial finite-dimensional space, VMO is a proper subspace of BMO: it does not contain
`log ‖x‖`. -/
theorem VMO.ne_top [Nontrivial E] : VMO ℝ ν ℝ ≠ ⊤ := fun h =>
  not_memVMO_log_norm (μ := ν) <|
    (VMO.toBMO_mem_VMO_iff (𝕜 := ℝ) memBMO_log_norm).1 (h ▸ Submodule.mem_top)

/-- On a nontrivial finite-dimensional space, the inclusion `L^∞ → BMO` is not surjective: `log ‖x‖`
is in BMO and is not essentially bounded. -/
theorem BMO.not_surjective_ofLpTop [Nontrivial E] :
    ¬ Function.Surjective (BMO.ofLpTop ℝ ν ℝ) := fun h => by
  obtain ⟨f, hf⟩ := h (memBMO_log_norm.toBMO fun x : E => Real.log ‖x‖)
  refine not_memLp_top_log_norm (μ := ν) ((Lp.memLp f).ae_eq ?_)
  exact (BMO.coeFn_ofLpTop ℝ f).symm.trans (hf ▸ memBMO_log_norm.coeFn_toBMO)

end FiniteDimensional

end TauCeti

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

/-!
# The spaces BMO and VMO

For a measure `μ` on a second-countable pseudometric space `X` and a real normed space `F`, the
space `TauCeti.BMO F μ` consists of the classes `f : X →ₘ[μ] F` of functions of bounded mean
oscillation, with the seminorm `‖f‖ = ‖f‖_{BMO}`. It is a seminormed space over every field `𝕜` of
scalars of `F`. If all balls have finite measure and `F` is complete, the seminorm vanishes exactly
on the classes of constant functions, so the separation quotient `SeparationQuotient (BMO F μ)` is
the normed space **BMO modulo constants**, and both spaces are complete. Balls have finite measure
in particular if `X` is proper and `μ` is finite on compact sets.

The functions of vanishing mean oscillation form a closed additive subgroup `TauCeti.VMO F μ` of
`BMO F μ`, a seminormed space over every field of scalars of `F`.

The construction follows that of `MeasureTheory.Lp` in Mathlib and of `TauCeti.Lorentz`: an
additive subgroup of the almost-everywhere classes `X →ₘ[μ] F`, with the class `MemBMO.toBMO` of a
function of bounded mean oscillation.

On a finite-dimensional space with an additive Haar measure, and for complete `F`, VMO is the
closure of the uniformly continuous functions in BMO (`TauCeti.VMO.eq_closure_uniformContinuous`, in
`TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Sarason`), and for a nontrivial space and a
nontrivial Banach codomain, `log ‖x‖` times a unit vector shows that VMO is a proper subspace and
that `L^∞ → BMO` is not surjective
(`TauCeti.VMO.ne_top`, `TauCeti.BMO.not_surjective_ofLpTop`, in
`TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log`).

## Main declarations

* `TauCeti.BMO`, `TauCeti.MemBMO.toBMO`: the space BMO and the class of a function in it.
* `TauCeti.BMO.instSeminormedAddCommGroup`, `TauCeti.BMO.instNormedSpace`: the seminormed space
  structure.
* `TauCeti.BMO.norm_eq_zero_iff`, `TauCeti.BMO.separationQuotientMk_eq_mk_iff`: if `X` is proper,
  `μ` is finite on compact sets and `F` is complete, the seminorm vanishes exactly on constants,
  and two classes agree in the quotient if and only if they differ by a constant.
* `TauCeti.BMO.instCompleteSpace`: **BMO is complete**, under the same hypotheses.
* `TauCeti.BMO.norm_eq_zero_iff_of_measure_ball_ne_top`,
  `TauCeti.BMO.separationQuotientMk_eq_mk_iff_of_measure_ball_ne_top`,
  `TauCeti.BMO.completeSpace_of_measure_ball_ne_top`: the same results whenever `F` is complete and
  all balls have finite measure.
* `TauCeti.BMO.ofLpTop`: the injective continuous linear map `L^∞ → BMO`, of norm at most `2`, for
  a locally finite measure.
* `TauCeti.VMO`, `TauCeti.VMO.isClosed`: the closed subspace VMO of BMO.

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

@[simp]
theorem eNorm_toBMO {f : X → F} (hf : MemBMO f μ) : ‖hf.toBMO f‖ₑ = bmoSeminorm f μ := by
  rw [eNorm_def, bmoSeminorm_congr_ae hf.coeFn_toBMO]

theorem edist_def (f g : BMO F μ) : edist f g = bmoSeminorm (⇑f - ⇑g) μ := by
  rw [eDist_eq_eNorm_sub, eNorm_def, bmoSeminorm_congr_ae (coeFn_sub f g)]

theorem dist_def (f g : BMO F μ) : dist f g = (bmoSeminorm (⇑f - ⇑g) μ).toReal := by
  rw [dist_edist, edist_def]

@[simp]
theorem edist_toBMO_toBMO {f g : X → F} (hf : MemBMO f μ) (hg : MemBMO g μ) :
    edist (hf.toBMO f) (hg.toBMO g) = bmoSeminorm (f - g) μ := by
  rw [edist_def, bmoSeminorm_congr_ae (hf.coeFn_toBMO.sub hg.coeFn_toBMO)]

/-! ### Scalar multiplication -/

section SMul

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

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

/-- The seminorm of BMO is homogeneous for the scalars of `F`. -/
instance instNormSMulClass : NormSMulClass 𝕜 (BMO F μ) where
  norm_smul c f := by
    rw [norm_def, norm_def, bmoSeminorm_congr_ae (coeFn_smul c f), bmoSeminorm_const_smul,
      ENNReal.toReal_mul, toReal_eNorm]

variable {𝕜' : Type*} [NormedDivisionRing 𝕜'] [Module 𝕜' F] [NormSMulClass 𝕜' F]
  [SMulCommClass ℝ 𝕜' F]

instance instSMulCommClass [SMulCommClass 𝕜 𝕜' F] : SMulCommClass 𝕜 𝕜' (BMO F μ) where
  smul_comm c c' f := Subtype.ext <| smul_comm c c' (f : X →ₘ[μ] F)

instance instIsScalarTower [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] : IsScalarTower 𝕜 𝕜' (BMO F μ) where
  smul_assoc c c' f := Subtype.ext <| smul_assoc c c' (f : X →ₘ[μ] F)

end SMul

/-- `BMO F μ` is a seminormed space over the scalars of `F`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    NormedSpace 𝕜 (BMO F μ) where
  norm_smul_le c f := (norm_smul c f).le

/-! ### Constants, and the quotient by them -/

section Constants

variable [CompleteSpace F]

/-- If all balls have finite measure, the seminorm of BMO vanishes exactly on the constants. -/
theorem norm_eq_zero_iff_of_measure_ball_ne_top (hμ : ∀ (c : X) (r : ℝ), μ (ball c r) ≠ ∞)
    {f : BMO F μ} : ‖f‖ = 0 ↔ ∃ b, f =ᵐ[μ] fun _ => b := by
  rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left (BMO.memBMO f).bmoSeminorm_ne_top,
    bmoSeminorm_eq_zero_iff_of_measure_ball_ne_top hμ (BMO.aestronglyMeasurable f)]

/-- If all balls have finite measure, two elements of BMO are equal in the quotient
`SeparationQuotient (BMO F μ)` if and only if they differ by a constant almost everywhere. -/
theorem separationQuotientMk_eq_mk_iff_of_measure_ball_ne_top
    (hμ : ∀ (c : X) (r : ℝ), μ (ball c r) ≠ ∞) {f g : BMO F μ} :
    SeparationQuotient.mk f = SeparationQuotient.mk g ↔ ∃ b, ∀ᵐ x ∂μ, f x = g x + b := by
  rw [← sub_eq_zero, ← SeparationQuotient.mk_sub, SeparationQuotient.mk_eq_zero_iff,
    norm_eq_zero_iff_of_measure_ball_ne_top hμ]
  refine exists_congr fun b => ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, coeFn_sub f g] with x hx hx'
    rw [← hx, hx', Pi.sub_apply, add_sub_cancel]
  · filter_upwards [h, coeFn_sub f g] with x hx hx'
    rw [hx', Pi.sub_apply, hx, add_sub_cancel_left]

/-- **BMO is complete** if all balls have finite measure. Hence so is its quotient
`SeparationQuotient (BMO F μ)` by the constants, which is a Banach space. -/
theorem completeSpace_of_measure_ball_ne_top (hμ : ∀ (c : X) (r : ℝ), μ (ball c r) ≠ ∞) :
    CompleteSpace (BMO F μ) := by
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
  simpa using (edist_toBMO_toBMO (BMO.memBMO (u n)) hgmem).symm

variable [ProperSpace X] [IsFiniteMeasureOnCompacts μ]

/-- On a proper space with a measure finite on compact sets, the seminorm of BMO vanishes exactly on
the constants. -/
theorem norm_eq_zero_iff {f : BMO F μ} : ‖f‖ = 0 ↔ ∃ b, f =ᵐ[μ] fun _ => b :=
  norm_eq_zero_iff_of_measure_ball_ne_top fun _ _ => measure_ball_lt_top.ne

/-- On a proper space with a measure finite on compact sets, two elements of BMO are equal in the
quotient `SeparationQuotient (BMO F μ)` if and only if they differ by a constant almost
everywhere. -/
theorem separationQuotientMk_eq_mk_iff {f g : BMO F μ} :
    SeparationQuotient.mk f = SeparationQuotient.mk g ↔ ∃ b, ∀ᵐ x ∂μ, f x = g x + b :=
  separationQuotientMk_eq_mk_iff_of_measure_ball_ne_top fun _ _ => measure_ball_lt_top.ne

/-- **BMO is complete** on a proper space with a measure finite on compact sets. -/
instance instCompleteSpace : CompleteSpace (BMO F μ) :=
  completeSpace_of_measure_ball_ne_top fun _ _ => measure_ball_lt_top.ne

end Constants

/-! ### Essentially bounded functions -/

section LpTop

variable [IsLocallyFiniteMeasure μ] (𝕜 : Type*) [NormedDivisionRing 𝕜] [Module 𝕜 F]
  [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F]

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

/-- The inclusion `L^∞ ⊆ BMO` sends the class of `f` in `L^∞` to the class of `f` in BMO. -/
@[simp]
theorem ofLpTop_toLp {f : X → F} (hf : MemLp f ∞ μ) :
    ofLpTop F μ 𝕜 (hf.toLp f) = hf.memBMO.toBMO f := by
  rw [ofLpTop_apply, MemBMO.toBMO_eq_toBMO_iff]
  exact hf.coeFn_toLp

theorem ofLpTop_injective : Function.Injective (ofLpTop F μ 𝕜) := fun f g h =>
  Lp.ext <| (coeFn_ofLpTop 𝕜 f).symm.trans (h ▸ coeFn_ofLpTop 𝕜 g)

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

variable (F μ) in
/-- The space **VMO** of functions of vanishing mean oscillation, as an additive subgroup of
`BMO F μ`. It is a seminormed space over every field of scalars of `F`
(`TauCeti.VMO.instNormedSpace`). -/
def VMO : AddSubgroup (BMO F μ) where
  carrier := {f | MemVMO f μ}
  zero_mem' := memVMO_zero.congr_ae (BMO.coeFn_zero F μ).symm
  add_mem' {f g} hf hg := (MemVMO.add hf hg).congr_ae (BMO.coeFn_add f g).symm
  neg_mem' {f} hf := (MemVMO.neg hf).congr_ae (BMO.coeFn_neg f).symm

namespace VMO

theorem mem_VMO_iff_memVMO {f : BMO F μ} : f ∈ VMO F μ ↔ MemVMO f μ :=
  Iff.rfl

/-- The class in BMO of a function of bounded mean oscillation is in VMO if and only if the function
has vanishing mean oscillation. For instance, for complete `F` and measurable open sets, this holds
for uniformly continuous functions of bounded mean oscillation (`UniformContinuous.memVMO`) and, if
`μ` is also locally finite, for continuous functions with compact support
(`Continuous.memVMO_of_hasCompactSupport`). -/
@[simp]
theorem toBMO_mem_VMO_iff {f : X → F} (hf : MemBMO f μ) : hf.toBMO f ∈ VMO F μ ↔ MemVMO f μ :=
  ⟨fun h => h.congr_ae hf.coeFn_toBMO, fun h => h.congr_ae hf.coeFn_toBMO.symm⟩

section SMul

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]

theorem const_smul_mem (c : 𝕜) {f : BMO F μ} (hf : f ∈ VMO F μ) : c • f ∈ VMO F μ :=
  (MemVMO.const_smul hf c).congr_ae (BMO.coeFn_smul c f).symm

instance instSMul : SMul 𝕜 (VMO F μ) :=
  ⟨fun c f => ⟨c • (f : BMO F μ), const_smul_mem c f.property⟩⟩

@[simp, norm_cast]
theorem coe_smul (c : 𝕜) (f : VMO F μ) : ((c • f : VMO F μ) : BMO F μ) = c • (f : BMO F μ) :=
  (rfl)

instance instModule : Module 𝕜 (VMO F μ) :=
  fast_instance% Subtype.val_injective.module 𝕜 (VMO F μ).subtype coe_smul

/-- The seminorm of VMO is homogeneous for the scalars of `F`. -/
instance instNormSMulClass : NormSMulClass 𝕜 (VMO F μ) where
  norm_smul c f := norm_smul c (f : BMO F μ)

variable {𝕜' : Type*} [NormedDivisionRing 𝕜'] [Module 𝕜' F] [NormSMulClass 𝕜' F]
  [SMulCommClass ℝ 𝕜' F]

instance instSMulCommClass [SMulCommClass 𝕜 𝕜' F] : SMulCommClass 𝕜 𝕜' (VMO F μ) where
  smul_comm c c' f := Subtype.ext <| smul_comm c c' (f : BMO F μ)

instance instIsScalarTower [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] : IsScalarTower 𝕜 𝕜' (VMO F μ) where
  smul_assoc c c' f := Subtype.ext <| smul_assoc c c' (f : BMO F μ)

end SMul

/-- `VMO F μ` is a seminormed space over the scalars of `F`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    NormedSpace 𝕜 (VMO F μ) where
  norm_smul_le c f := norm_smul_le c (f : BMO F μ)

/-- **VMO is closed in BMO.** -/
theorem isClosed : IsClosed (VMO F μ : Set (BMO F μ)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  refine memVMO_of_tendsto_bmoSeminorm (BMO.memBMO f).locallyIntegrable hu
    ((tendsto_iff_edist_tendsto_0.1 hlim).congr fun n => ?_)
  rw [edist_comm, BMO.edist_def]

/-- **VMO is complete** whenever BMO is, as a closed subspace of BMO. -/
instance instCompleteSpace [CompleteSpace (BMO F μ)] : CompleteSpace (VMO F μ) :=
  isClosed.completeSpace_coe

end VMO

end TauCeti

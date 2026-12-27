/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Complex.DeBranges.Basic
public import TauCeti.Analysis.Complex.HermiteBiehler
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.DeBranges.Boundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# De Branges spaces as Hilbert spaces of entire functions

For a Hermite–Biehler function `E`, the entire functions `F` with `F / E` and `F# / E` in `H²` of
the upper half-plane form a Hilbert space `B(E)` with
`‖F‖² = ∫ |F(x) / E(x)|² dx`
(`TauCeti.DeBrangesSpace`). Point evaluations are continuous on it, so it is a reproducing kernel
Hilbert space of functions on `ℂ`, in the sense of Mathlib's `RKHS`.

The hypothesis on `E` enters the instances as `Fact (IsHermiteBiehler E)`. It supplies that `E` is
entire, not identically zero, and has no zeros in the upper half-plane, which the proofs that the
norm is definite and the space complete use.

## Main definitions and results

* `TauCeti.DeBrangesSpace`: the de Branges space `B(E)`.
* `TauCeti.DeBrangesSpace.instInnerProductSpace`, `TauCeti.DeBrangesSpace.instCompleteSpace`: `B(E)`
  is a Hilbert space, with `TauCeti.DeBrangesSpace.inner_eq` and
  `TauCeti.DeBrangesSpace.norm_sq_eq_integral`.
* `TauCeti.DeBrangesSpace.exists_forall_norm_toFun_le`: point evaluations are locally uniformly
  bounded, and `TauCeti.DeBrangesSpace.instRKHS`: `B(E)` is a reproducing kernel Hilbert space.
* `TauCeti.DeBrangesSpace.reflection`: Schwarz reflection is a conjugate-linear isometric
  involution.

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968, §19.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {E F : ℂ → ℂ}

/-- **The de Branges space `B(E)`** of an entire function `E`: the entire functions `F` such that
`F / E` and `F# / E` are in `H²` of the upper half-plane. It is a type synonym of
`TauCeti.deBrangesSubmodule E`; for a Hermite–Biehler function `E` it carries the inner product
`⟪F, G⟫ = ∫ conj (F / E) (G / E)`, which the submodule of `ℂ → ℂ` does not. -/
def DeBrangesSpace (E : ℂ → ℂ) : Type := deBrangesSubmodule E

namespace DeBrangesSpace

/-- The additive group structure of `B(E)` is pointwise. -/
instance instAddCommGroup : AddCommGroup (DeBrangesSpace E) :=
  inferInstanceAs (AddCommGroup (deBrangesSubmodule E))

/-- The module structure of `B(E)` is pointwise. -/
instance instModule : Module ℂ (DeBrangesSpace E) :=
  inferInstanceAs (Module ℂ (deBrangesSubmodule E))

/-- The entire function underlying an element of `B(E)`. -/
def toFun : DeBrangesSpace E →ₗ[ℂ] ℂ → ℂ := (deBrangesSubmodule E).subtype

/-- An element of `B(E)` is determined by its underlying function. -/
theorem toFun_injective : Function.Injective (toFun (E := E)) := Subtype.val_injective

/-- Elements of `B(E)` with the same values are equal. -/
@[ext]
theorem ext {F G : DeBrangesSpace E} (h : ∀ z, toFun F z = toFun G z) : F = G :=
  toFun_injective (funext h)

/-- The function underlying an element of `B(E)` is a de Branges function. -/
theorem memDeBranges_toFun (F : DeBrangesSpace E) : MemDeBranges E (toFun F) :=
  mem_deBrangesSubmodule.1 F.property

/-- The element of `B(E)` given by a de Branges function. -/
def of (F : ℂ → ℂ) (hF : MemDeBranges E F) : DeBrangesSpace E := ⟨F, mem_deBrangesSubmodule.2 hF⟩

/-- The function underlying `of F hF` is `F`. -/
@[simp]
theorem toFun_of (hF : MemDeBranges E F) : toFun (of F hF) = F := (rfl)

/-- Every element of `B(E)` is given by its underlying function. -/
@[simp]
theorem of_toFun (F : DeBrangesSpace E) : of (toFun F) (memDeBranges_toFun F) = F := (rfl)

variable [hE : Fact (IsHermiteBiehler E)]

/-- For `F ∈ B(E)`, the quotient `F / E` is square integrable on the real line. -/
theorem memLp_div (F : DeBrangesSpace E) : MemLp (fun x : ℝ ↦ toFun F x / E x) 2 :=
  (memDeBranges_toFun F).memLp_div_ofReal hE.out.differentiable

/-- The boundary map `F ↦ (F / E)|_ℝ` from `B(E)` to `L²(ℝ)`. The Hilbert space structure of `B(E)`
is the one induced by it. -/
def boundary : DeBrangesSpace E →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun F := (memLp_div F).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp [add_div])
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ by simp [mul_div_assoc])

/-- The boundary map is given almost everywhere by `F(x) / E(x)`. -/
theorem boundary_ae_eq (F : DeBrangesSpace E) : boundary F =ᵐ[volume] fun x : ℝ ↦ toFun F x / E x :=
  (memLp_div F).coeFn_toLp

/-- The `L²` norm of the boundary function of `F` is the de Branges norm of `F`. -/
theorem norm_boundary (F : DeBrangesSpace E) : ‖boundary F‖ = deBrangesNorm E (toFun F) := by
  rw [(memDeBranges_toFun F).deBrangesNorm_eq_eLpNorm hE.out.differentiable]
  exact Lp.norm_toLp _ (memLp_div F)

/-- The boundary map is injective. -/
theorem boundary_injective : Function.Injective (boundary (E := E)) :=
  (injective_iff_map_eq_zero _).2 fun F hF ↦ toFun_injective <| by
    rw [map_zero]
    exact (memDeBranges_toFun F).eq_zero_of_deBrangesNorm_eq_zero (fun _ ↦ hE.out.ne_zero)
      (by rw [← norm_boundary, hF, norm_zero])

/-- The norm of `B(E)`, for a Hermite–Biehler function `E`: `‖F‖² = ∫ |F / E|²`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DeBrangesSpace E) :=
  NormedAddCommGroup.induced _ _ boundary boundary_injective

/-- The inner product of `B(E)`: `⟪F, G⟫ = ∫ conj (F / E) (G / E)`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (DeBrangesSpace E) :=
  InnerProductSpace.induced boundary

/-- The norm of `B(E)` is the de Branges norm. -/
theorem norm_eq (F : DeBrangesSpace E) : ‖F‖ = deBrangesNorm E (toFun F) := norm_boundary F

/-- The boundary map preserves inner products. -/
@[simp]
theorem inner_boundary (F G : DeBrangesSpace E) : ⟪boundary F, boundary G⟫_ℂ = ⟪F, G⟫_ℂ := (rfl)

/-- The inner product of `B(E)` is `⟪F, G⟫ = ∫ conj (F(x) / E(x)) (G(x) / E(x)) dx`. -/
theorem inner_eq (F G : DeBrangesSpace E) :
    ⟪F, G⟫_ℂ = ∫ x : ℝ, conj (toFun F x / E x) * (toFun G x / E x) := by
  rw [← inner_boundary, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [boundary_ae_eq F, boundary_ae_eq G] with x hF hG
  rw [hF, hG, RCLike.inner_apply, mul_comm]

/-- The norm of `B(E)` is given by `‖F‖² = ∫ |F(x) / E(x)|² dx`. -/
theorem norm_sq_eq_integral (F : DeBrangesSpace E) : ‖F‖ ^ 2 = ∫ x : ℝ, ‖toFun F x / E x‖ ^ 2 := by
  rw [norm_eq, ← norm_boundary]
  exact (memLp_div F).norm_toLp_sq

/-- Point evaluations on `B(E)` are bounded, uniformly for `|z| ≤ R`. -/
theorem exists_forall_norm_toFun_le (E : ℂ → ℂ) [hE : Fact (IsHermiteBiehler E)] (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : DeBrangesSpace E) (z : ℂ), ‖z‖ ≤ R → ‖toFun F z‖ ≤ C * ‖F‖ := by
  obtain ⟨C, hC, h⟩ := exists_forall_norm_apply_le_mul_deBrangesNorm hE.out.differentiable
    (fun _ ↦ hE.out.ne_zero) R
  exact ⟨C, hC, fun F z hz ↦ norm_eq F ▸ h _ (memDeBranges_toFun F) z hz⟩

/-- **A de Branges space is a reproducing kernel Hilbert space** of functions on `ℂ`: point
evaluations are continuous. -/
instance instRKHS : RKHS ℂ (DeBrangesSpace E) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi fun z ↦
    LinearMap.mkContinuousOfExistsBound
      ((LinearMap.proj z : (ℂ → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (toFun : DeBrangesSpace E →ₗ[ℂ] ℂ → ℂ)) <| by
      obtain ⟨C, -, hC⟩ := exists_forall_norm_toFun_le E ‖z‖
      exact ⟨C, fun F ↦ hC F z le_rfl⟩
  coeCLM_injective F G h := ext fun z ↦ congrFun h z

/-- The coercion to functions given by the `RKHS` structure is the underlying function. -/
@[simp]
theorem coe_eq_toFun (F : DeBrangesSpace E) : ⇑F = toFun F := (rfl)

/-- Schwarz reflection `F ↦ F#`, `F#(z) = conj (F (conj z))`, as a conjugate-linear isometric
involution of `B(E)`. -/
def reflection : DeBrangesSpace E ≃ₗᵢ⋆[ℂ] DeBrangesSpace E where
  toFun F := of _ (memDeBranges_toFun F).conj
  invFun F := of _ (memDeBranges_toFun F).conj
  map_add' F G := toFun_injective <| by ext z; simp [toFun_of]
  map_smul' c F := toFun_injective <| by ext z; simp [toFun_of]
  left_inv F := toFun_injective <| by ext z; simp [toFun_of]
  right_inv F := toFun_injective <| by ext z; simp [toFun_of]
  norm_map' F := by
    rw [norm_eq, norm_eq]
    exact (memDeBranges_toFun F).deBrangesNorm_conj hE.out.differentiable

/-- `reflection F` is the function `z ↦ conj (F (conj z))`. -/
@[simp]
theorem toFun_reflection (F : DeBrangesSpace E) (z : ℂ) :
    toFun (reflection F) z = conj (toFun F (conj z)) := (rfl)

/-- Schwarz reflection is an involution. -/
@[simp]
theorem reflection_reflection (F : DeBrangesSpace E) : reflection (reflection F) = F :=
  ext fun z ↦ by simp

/-- Schwarz reflection is its own inverse. -/
@[simp]
theorem reflection_symm : (reflection (E := E)).symm = reflection :=
  LinearIsometryEquiv.ext fun F ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, reflection_reflection]

/-- The Hardy norm of `F / E - G / E` is the distance of `F` and `G` in `B(E)`. -/
private theorem upperHalfPlaneHardyNorm_div_sub_div (F G : DeBrangesSpace E) :
    upperHalfPlaneHardyNorm 2 (fun z ↦ toFun F z / E z - toFun G z / E z) =
      ENNReal.ofReal ‖F - G‖ := by
  have h := ((memDeBranges_toFun (F - G)).memUpperHalfPlaneHardy_div).upperHalfPlaneHardyNorm_lt_top
  rw [norm_eq, deBrangesNorm_def, ENNReal.ofReal_toReal h.ne]
  simp [sub_div]

/-- A pointwise limit of a bounded sequence in `B(E)` is in `B(E)` as soon as it is entire. -/
private theorem memDeBranges_of_tendsto {u : ℕ → DeBrangesSpace E} {f : ℂ → ℂ} {B : ℝ}
    (hB : ∀ n, ‖u n‖ ≤ B) (hf : ∀ z, Tendsto (fun n ↦ toFun (u n) z) atTop (𝓝 (f z)))
    (hfd : Differentiable ℂ f) : MemDeBranges E f := by
  have hHB := hE.out
  have hEd : DifferentiableOn ℂ E upperHalfPlaneSet := hHB.differentiable.differentiableOn
  have hEne (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : E z ≠ 0 := hHB.ne_zero hz
  -- The bound of the Hardy norms, applied below to `u n` and to its reflection.
  have hbd {v : DeBrangesSpace E} (hv : ‖v‖ ≤ B) :
      upperHalfPlaneHardyNorm 2 (fun z ↦ toFun v z / E z) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (memDeBranges_toFun
      v).memUpperHalfPlaneHardy_div.upperHalfPlaneHardyNorm_lt_top.ne, ← deBrangesNorm_def,
      ← norm_eq]
    exact ENNReal.ofReal_le_ofReal hv
  refine memDeBranges_iff.2 ⟨hfd, (memUpperHalfPlaneHardy_iff _ _).2
    ⟨hfd.differentiableOn.div hEd hEne, ?_⟩, (memUpperHalfPlaneHardy_iff _ _).2
    ⟨DifferentiableOn.div (fun z _ ↦ (differentiableAt_conj_conj_iff.2
      (hfd (conj z))).differentiableWithinAt) hEd hEne, ?_⟩⟩
  · exact (upperHalfPlaneHardyNorm_le_of_tendsto (l := atTop)
      (G := fun n z ↦ toFun (u n) z / E z)
      (fun z _ ↦ (hf z).div_const _) (.of_forall fun n ↦ hbd (hB n))).trans_lt
      ENNReal.ofReal_lt_top
  · refine (upperHalfPlaneHardyNorm_le_of_tendsto (l := atTop) (C := ENNReal.ofReal B)
      (G := fun n z ↦ toFun (reflection (u n)) z / E z)
      (fun z _ ↦ ?_) (.of_forall fun n ↦ hbd (by simpa using hB n))).trans_lt ENNReal.ofReal_lt_top
    simp only [toFun_reflection]
    exact ((continuous_conj.tendsto _).comp (hf (conj z))).div_const _

/-- **A de Branges space is complete**, hence a Hilbert space. -/
instance instCompleteSpace : CompleteSpace (DeBrangesSpace E) := by
  -- A Cauchy sequence converges locally uniformly on `ℂ`, so its limit is entire, and Fatou's lemma
  -- bounds the Hardy norms of the limit.
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy (R : ℝ) : UniformCauchySeqOn (fun n ↦ toFun (u n)) atTop (closedBall 0 R) := by
    obtain ⟨C, hC0, hC⟩ := exists_forall_norm_toFun_le E R
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    rw [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
    calc ‖toFun (u m - u n) z‖ ≤ C * ‖u m - u n‖ := hC _ z (by simpa using hz)
      _ ≤ (C + 1) * ‖u m - u n‖ := by gcongr; linarith
      _ < ε := by
        have := hN m hm n hn
        rwa [dist_eq_norm, lt_div_iff₀' (by positivity)] at this
  -- The locally uniform limit `f` is entire.
  have hpt (z : ℂ) : ∃ w, Tendsto (fun n ↦ toFun (u n) z) atTop (𝓝 w) :=
    cauchySeq_tendsto_of_complete ((hcauchy ‖z‖).cauchySeq (by simp))
  choose f hf using hpt
  have hloc : TendstoLocallyUniformlyOn (fun n ↦ toFun (u n)) f atTop univ := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun K _ hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ((hcauchy R).tendstoUniformlyOn_of_tendsto fun z _ ↦ hf z).mono hR
  have hfd : Differentiable ℂ f := differentiableOn_univ.1 <| hloc.differentiableOn
    (.of_forall fun n ↦ (memDeBranges_toFun (u n)).differentiable.differentiableOn) isOpen_univ
  obtain ⟨B, hB⟩ := hu.norm_bddAbove
  have hfmem := memDeBranges_of_tendsto (fun n ↦ hB ⟨n, rfl⟩) hf hfd
  refine ⟨of f hfmem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← upperHalfPlaneHardyNorm_div_sub_div, toFun_of]
  refine upperHalfPlaneHardyNorm_le_of_tendsto (l := atTop)
    (G := fun m z ↦ toFun (u n) z / E z - toFun (u m) z / E z)
    (fun z _ ↦ tendsto_const_nhds.sub ((hf z).div_const _)) ?_
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [upperHalfPlaneHardyNorm_div_sub_div, ← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (hN n hn m hm).le

end DeBrangesSpace

end TauCeti

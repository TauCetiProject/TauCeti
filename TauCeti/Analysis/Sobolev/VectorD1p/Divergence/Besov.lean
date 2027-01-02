/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.VectorD1p.Divergence.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.ChangeOfBump
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Connections in `\dot H^1` with divergence in `ℓ¹L²`

Let `E` be a Euclidean space, `V` a real inner product space, and
`a ∈ D^{1,p}(E; E →L[ℝ] V)`, a `V`-valued one-form with `a ∈ L^q` and `∇a ∈ Lᵖ`. Its divergence
`div a = ∑ᵢ ∂ᵢ a(eᵢ)` is the function `TauCeti.VectorD1p.divergenceL a ∈ Lᵖ(E; V)`. This file
defines the subspace `ℋ = TauCeti.DivBesovD1p V φ q p` of the `a` with

`∑ⱼ ‖Pⱼ (div a)‖_p < ∞`,

where `Pⱼ`, `j ∈ ℤ`, are the homogeneous Littlewood–Paley blocks, with the norm
`‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p`, and proves that it is a Banach space. For `p = 2` and `E` of
dimension four, `q = 4`, it is the space `{a ∈ \dot H^1 : ∂^ℓ a_ℓ ∈ ℓ¹L²}` of initial data for the
Yang–Mills heat flow in which the caloric connections form a submanifold.

The condition on `div a` says that its distribution lies in `\dot B^0_{p,1}`
(`TauCeti.DivBesovD1p.mem_range_toVectorD1pL_iff`), so it does not depend on the bump function `φ`
that defines the blocks (`TauCeti.DivBesovD1p.range_toVectorD1pL_eq`). The blocks act on
distributions with complex values, so they are applied to `div a` as a function with values in the
complexification `V_ℂ`.

## Main declarations

* `TauCeti.DivBesovD1p`: the space `ℋ`, a Banach space.
* `TauCeti.DivBesovD1p.toVectorD1pL`: the injective inclusion into `D^{1,p}(E; E →L[ℝ] V)`, and
  `TauCeti.DivBesovD1p.divergenceBlocksL`: the blocks of the divergence.
* `TauCeti.DivBesovD1p.mk`: construction from a one-form and the blocks of its divergence.
* `TauCeti.DivBesovD1p.norm_eq`: the norm of `ℋ`.
* `TauCeti.DivBesovD1p.norm_eq_of_divergenceL_eq_zero`: on divergence-free one-forms it is the norm
  of `D^{1,p}`.
* `TauCeti.DivBesovD1p.ofTestFunctionₗ_mem_range_toVectorD1pL`: for `p = 2` the space contains the
  test functions.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599.
-/

public section

noncomputable section

open Module MeasureTheory TemperedDistribution TopologicalSpace WithLp
open scoped Distributions ENNReal InnerProductSpace SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {φ : ContDiffBump (0 : E)} {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

variable (V φ q p) in
/-- The distribution `Pⱼ (div a)`, continuous in `a`. -/
private def blockDivergenceL (j : ℤ) : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p →L[ℝ]
    𝓢'(E, WithLp 2 (Complexification V)) :=
  ((homogeneousLittlewoodPaleyBlock _ φ j ∘L
    Lp.toTemperedDistributionCLM _ volume p).restrictScalars ℝ).comp
      (((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLpL p volume).comp
        (VectorD1p.divergenceL volume V q p))

private theorem blockDivergenceL_apply (j : ℤ)
    (a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p) :
    blockDivergenceL V φ q p j a = homogeneousLittlewoodPaleyBlock _ φ j
      ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
        (VectorD1p.divergenceL volume V q p a) : 𝓢'(E, WithLp 2 (Complexification V))) :=
  rfl

variable (V φ p) in
/-- The `j`-th term of a sequence of `Lᵖ` functions, as a distribution. -/
private def termL (j : ℤ) :
    lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1 →L[ℝ]
      𝓢'(E, WithLp 2 (Complexification V)) :=
  ((Lp.toTemperedDistributionCLM _ volume p).restrictScalars ℝ).comp (lp.evalCLM ℝ _ 1 j)

private theorem termL_apply (j : ℤ)
    (f : lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1) :
    termL V p j f = (f j : 𝓢'(E, WithLp 2 (Complexification V))) :=
  rfl

variable (V φ q p) in
/-- The closed subspace of `D^{1,p}(E; E →L[ℝ] V) × ℓ¹(ℤ, Lᵖ(E; V_ℂ))`, with norm the sum of the two
norms, of the pairs `(a, f)` with `fⱼ = Pⱼ (div a)` for every `j`. -/
def divBesovD1pSubmodule : ClosedSubmodule ℝ
    (WithLp 1 (VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p ×
      lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1)) :=
  ⨅ j, (⊥ : ClosedSubmodule ℝ _).comap
    ((termL V p j).comp (WithLp.sndL 1 ℝ _ _) -
      (blockDivergenceL V φ q p j).comp (WithLp.fstL 1 ℝ _ _))

/-- A pair `(a, f)` lies in `divBesovD1pSubmodule` exactly when `fⱼ = Pⱼ (div a)` for every `j`. -/
@[simp]
theorem mem_divBesovD1pSubmodule_iff
    {z : WithLp 1 (VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p ×
      lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1)} :
    z ∈ divBesovD1pSubmodule V φ q p ↔ ∀ j : ℤ,
      (z.snd j : 𝓢'(E, WithLp 2 (Complexification V))) = homogeneousLittlewoodPaleyBlock _ φ j
        ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
          (VectorD1p.divergenceL volume V q p z.fst) : 𝓢'(E, WithLp 2 (Complexification V))) := by
  simp only [divBesovD1pSubmodule, ClosedSubmodule.mem_iInf, ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot, sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero, termL_apply,
    blockDivergenceL_apply, WithLp.sndL_apply, WithLp.fstL_apply]

variable (V φ q p) in
/-- **The space `ℋ`** of the one-forms `a ∈ D^{1,p}(E; E →L[ℝ] V)` whose divergence satisfies
`∑ⱼ ‖Pⱼ (div a)‖_p < ∞`, with norm `‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p`. In dimension four, for
`q = 4` and `p = 2`, it is `{a ∈ \dot H^1 : ∂^ℓ a_ℓ ∈ ℓ¹L²}`. -/
def DivBesovD1p : Type _ := (divBesovD1pSubmodule V φ q p).toSubmodule

namespace DivBesovD1p

/-- The norm `‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p` of `ℋ` (`TauCeti.DivBesovD1p.norm_eq`). -/
instance instNormedAddCommGroup : NormedAddCommGroup (DivBesovD1p V φ q p) :=
  inferInstanceAs (NormedAddCommGroup (divBesovD1pSubmodule V φ q p).toSubmodule)

/-- `ℋ` is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (DivBesovD1p V φ q p) :=
  inferInstanceAs (NormedSpace ℝ (divBesovD1pSubmodule V φ q p).toSubmodule)

/-- **`ℋ` is a Banach space.** -/
instance instCompleteSpace : CompleteSpace (DivBesovD1p V φ q p) :=
  (divBesovD1pSubmodule V φ q p).isClosed.completeSpace_coe

variable (V φ q p) in
/-- The inclusion of `ℋ` into `D^{1,p}(E; E →L[ℝ] V)`. -/
def toVectorD1pL :
    DivBesovD1p V φ q p →L[ℝ] VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p :=
  (WithLp.fstL 1 ℝ _ _).comp (divBesovD1pSubmodule V φ q p).toSubmodule.subtypeL

variable (V φ q p) in
/-- The blocks `Pⱼ (div a)`, `j ∈ ℤ`, of the divergence of `a ∈ ℋ`, a summable sequence in `Lᵖ`. -/
def divergenceBlocksL : DivBesovD1p V φ q p →L[ℝ]
    lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1 :=
  (WithLp.sndL 1 ℝ _ _).comp (divBesovD1pSubmodule V φ q p).toSubmodule.subtypeL

private theorem toVectorD1pL_eq_fst (a : DivBesovD1p V φ q p) :
    toVectorD1pL V φ q p a = a.val.fst := (rfl)

private theorem divergenceBlocksL_eq_snd (a : DivBesovD1p V φ q p) :
    divergenceBlocksL V φ q p a = a.val.snd := (rfl)

/-- The `j`-th term of `divergenceBlocksL a` is the block `Pⱼ (div a)`. -/
@[simp]
theorem coe_divergenceBlocksL_apply (a : DivBesovD1p V φ q p) (j : ℤ) :
    (divergenceBlocksL V φ q p a j : 𝓢'(E, WithLp 2 (Complexification V))) =
      homogeneousLittlewoodPaleyBlock _ φ j
        ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
          (VectorD1p.divergenceL volume V q p (toVectorD1pL V φ q p a)) :
            𝓢'(E, WithLp 2 (Complexification V))) := by
  rw [toVectorD1pL_eq_fst, divergenceBlocksL_eq_snd]
  exact mem_divBesovD1pSubmodule_iff.1 a.property j

/-- The element of `ℋ` with one-form `a` and blocks `fⱼ = Pⱼ (div a)`. -/
def mk (a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p)
    (f : lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1)
    (h : ∀ j : ℤ, (f j : 𝓢'(E, WithLp 2 (Complexification V))) =
      homogeneousLittlewoodPaleyBlock _ φ j
        ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
          (VectorD1p.divergenceL volume V q p a) : 𝓢'(E, WithLp 2 (Complexification V)))) :
    DivBesovD1p V φ q p :=
  ⟨WithLp.toLp 1 (a, f), mem_divBesovD1pSubmodule_iff.2 h⟩

@[simp]
theorem toVectorD1pL_mk (a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p)
    (f : lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1)
    (h : ∀ j : ℤ, (f j : 𝓢'(E, WithLp 2 (Complexification V))) =
      homogeneousLittlewoodPaleyBlock _ φ j
        ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
          (VectorD1p.divergenceL volume V q p a) : 𝓢'(E, WithLp 2 (Complexification V)))) :
    toVectorD1pL V φ q p (mk a f h) = a := (rfl)

@[simp]
theorem divergenceBlocksL_mk (a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p)
    (f : lp (fun _ : ℤ ↦ Lp (WithLp 2 (Complexification V)) p (volume : Measure E)) 1)
    (h : ∀ j : ℤ, (f j : 𝓢'(E, WithLp 2 (Complexification V))) =
      homogeneousLittlewoodPaleyBlock _ φ j
        ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
          (VectorD1p.divergenceL volume V q p a) : 𝓢'(E, WithLp 2 (Complexification V)))) :
    divergenceBlocksL V φ q p (mk a f h) = f := (rfl)

/-- An element of `ℋ` is determined by its one-form. -/
@[ext]
theorem ext {a b : DivBesovD1p V φ q p} (h : toVectorD1pL V φ q p a = toVectorD1pL V φ q p b) :
    a = b := by
  have hd : divergenceBlocksL V φ q p a = divergenceBlocksL V φ q p b :=
    lp.ext <| funext fun j ↦ Lp.toTemperedDistribution_injective <| by
      simp only [coe_divergenceBlocksL_apply, h]
  rw [toVectorD1pL_eq_fst, toVectorD1pL_eq_fst] at h
  rw [divergenceBlocksL_eq_snd, divergenceBlocksL_eq_snd] at hd
  exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext h hd))

theorem toVectorD1pL_injective : Function.Injective (toVectorD1pL (E := E) V φ q p) :=
  fun _ _ ↦ ext

/-- The norm of the sequence of blocks of the divergence is `∑ⱼ ‖Pⱼ (div a)‖_p`. -/
theorem norm_divergenceBlocksL (a : DivBesovD1p V φ q p) :
    ‖divergenceBlocksL V φ q p a‖ = ∑' j : ℤ, ‖divergenceBlocksL V φ q p a j‖ := by
  simp [lp.norm_eq_tsum_rpow (p := 1) (by simp)]

/-- **The norm of `ℋ`** is `‖a‖_{D^{1,p}} + ∑ⱼ ‖Pⱼ (div a)‖_p`. -/
theorem norm_eq (a : DivBesovD1p V φ q p) :
    ‖a‖ = ‖toVectorD1pL V φ q p a‖ + ∑' j : ℤ, ‖divergenceBlocksL V φ q p a j‖ := by
  rw [← norm_divergenceBlocksL, toVectorD1pL_eq_fst, divergenceBlocksL_eq_snd]
  exact WithLp.prod_norm_eq_of_L1 a.val

theorem norm_toVectorD1pL_le (a : DivBesovD1p V φ q p) : ‖toVectorD1pL V φ q p a‖ ≤ ‖a‖ := by
  rw [norm_eq]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ norm_nonneg _)

theorem norm_divergenceBlocksL_le (a : DivBesovD1p V φ q p) :
    ‖divergenceBlocksL V φ q p a‖ ≤ ‖a‖ := by
  rw [norm_eq, ← norm_divergenceBlocksL]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- **On divergence-free one-forms the norm of `ℋ` is that of `D^{1,p}`.** -/
theorem norm_eq_of_divergenceL_eq_zero {a : DivBesovD1p V φ q p}
    (h : VectorD1p.divergenceL volume V q p (toVectorD1pL V φ q p a) = 0) :
    ‖a‖ = ‖toVectorD1pL V φ q p a‖ := by
  have h0 (j : ℤ) : divergenceBlocksL V φ q p a j = 0 := Lp.toTemperedDistribution_injective <| by
    simp [h]
  simp [norm_eq, h0]

/-- **A one-form belongs to `ℋ` exactly when its divergence belongs to `\dot B^0_{p,1}`.** -/
theorem mem_range_toVectorD1pL_iff {a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p} :
    a ∈ Set.range (toVectorD1pL V φ q p) ↔
      ((complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
        (VectorD1p.divergenceL volume V q p a) :
          𝓢'(E, WithLp 2 (Complexification V))).MemHomogeneousBesov φ 0 p 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    refine memHomogeneousBesov_iff.2 ⟨fun j ↦ divergenceBlocksL V φ q p a j,
      fun j ↦ (coe_divergenceBlocksL_apply a j).symm, ?_⟩
    simpa using (lp.memℓp (divergenceBlocksL V φ q p a)).norm
  · intro h
    obtain ⟨f, hf, hmem⟩ := memHomogeneousBesov_iff.1 h
    have hf' : Memℓp f 1 := by
      rw [memℓp_gen_iff (by simp)] at hmem ⊢
      simpa using hmem
    exact ⟨mk a ⟨f, hf'⟩ fun j ↦ (hf j).symm, toVectorD1pL_mk _ _ _⟩

/-- **The one-forms in `ℋ` do not depend on the bump function** that defines the blocks. -/
theorem range_toVectorD1pL_eq (φ φ' : ContDiffBump (0 : E)) :
    Set.range (toVectorD1pL V φ q p) = Set.range (toVectorD1pL V φ' q p) :=
  Set.ext fun _ ↦ by
    simp only [mem_range_toVectorD1pL_iff]
    exact ⟨fun h ↦ h.of_bump φ', fun h ↦ h.of_bump φ⟩

/-- A one-form in `D^{1,p}` with divergence zero belongs to `ℋ`. -/
theorem mem_range_toVectorD1pL_of_divergenceL_eq_zero
    {a : VectorD1p (volume : Measure E) ⊤ (E →L[ℝ] V) q p}
    (h : VectorD1p.divergenceL volume V q p a = 0) : a ∈ Set.range (toVectorD1pL V φ q p) := by
  rw [mem_range_toVectorD1pL_iff, h, ContinuousLinearMap.compLp_zero,
    Lp.toTemperedDistribution_zero]
  exact .zero

/-- **The test functions belong to `ℋ`**, for `p = 2`. -/
theorem ofTestFunctionₗ_mem_range_toVectorD1pL
    (χ : 𝓓((⊤ : Opens E), E →L[ℝ] V)) :
    VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2 χ ∈ Set.range (toVectorD1pL V φ q 2) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · refine mem_range_toVectorD1pL_of_divergenceL_eq_zero (Lp.ext ?_)
    filter_upwards [VectorD1p.coeFn_divergenceL (VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2
      χ), Lp.coeFn_zero V 2 (volume : Measure E)] with x h₁ h₂
    rw [h₁, h₂, Subsingleton.elim (VectorD1p.weakFDerivTopL _ _ _ _ _ x) 0, map_zero, Pi.zero_apply]
  have hδ : (complexificationOfRealₗᵢ V).toContinuousLinearMap.compLp
      (VectorD1p.divergenceL volume V q 2 (VectorD1p.ofTestFunctionₗ volume ⊤ (E →L[ℝ] V) q 2 χ)) =
        ((TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM traceL
          (TestFunction.fderivCLM ℝ ⊤ ⊤ χ))).postcompCLM
            (complexificationOfRealₗᵢ V).toContinuousLinearMap).toLp 2 volume := by
    rw [VectorD1p.divergenceL_ofTestFunctionₗ, TestFunction.ambientToLp_eq_toLp_toSchwartzMapCLM,
      SchwartzMap.toLp_postcompCLM]
  rw [mem_range_toVectorD1pL_iff, hδ, Lp.toTemperedDistribution_toLp_eq]
  refine SchwartzMap.memHomogeneousBesov_two _ φ ?_ one_ne_zero
  have := Module.finrank_pos (R := ℝ) (M := E)
  simp [this]

end DivBesovD1p

end TauCeti

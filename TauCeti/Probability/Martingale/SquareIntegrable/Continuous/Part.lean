/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.TerminalValue

/-!
# Continuous and purely discontinuous parts of a square-integrable martingale

Let `E` be a Hilbert space. A square-integrable martingale with values in `E` is *purely
discontinuous* if it is orthogonal, in the inner product space `ℳ²(E)`, to every square-integrable
martingale whose paths almost surely have no jumps.

Assume that the measure is finite and that the filtration contains the null sets. Then `ℳ²(E)` is
complete and the subspace `ℳ²_c(E)` of the martingales without jumps is closed, so `ℳ²_c(E)` is
complete and there is an orthogonal projection onto it. Hence every square-integrable martingale `X`
is the sum of a martingale `Xᶜ` without jumps and a purely discontinuous one `Xᵈ`, and this
decomposition is unique up to indistinguishability. The part `Xᶜ` is the one that enters the
quadratic variation `[X] = ⟨Xᶜ⟩ + ∑ ‖ΔX‖²` and the second-order term of Itô's formula.

The time set is any second-countable linear order with its order topology, and jumps are understood
in the sense of `TauCeti.HasNoJumps`: at a time with an immediate predecessor, the jump is the
increment from it. On `[0, ∞)` the martingale `Xᶜ` has almost surely continuous paths. On `ℕ` it is
constant in time, equal to the initial value of `X`, up to indistinguishability
(`TauCeti.IsAESquareIntegrable.indist_continuousPart_const`). On every time set with a first time
`⊥`, the constants in time belong to `ℳ²_c(E)`, so almost surely `Xᵈ` vanishes at `⊥` and `Xᶜ`
has the initial value of `X`.

## Main definitions

* `TauCeti.IsPurelyDiscontinuous X 𝓕 P`: `X` is indistinguishable from a square-integrable
  martingale, and its class in `ℳ²(E)` is orthogonal to `ℳ²_c(E)`.
* `TauCeti.continuousPart X 𝓕 P`: the continuous part `Xᶜ`, the orthogonal projection of `X` onto
  `ℳ²_c(E)`; it is `0` if `X` is not indistinguishable from a square-integrable martingale.
* `TauCeti.discontinuousPart X 𝓕 P`: the purely discontinuous part `Xᵈ = X - Xᶜ`.

## Main statements

* `TauCeti.isPurelyDiscontinuous_iff_integral_inner_toL2`: in terms of terminal values, `X` is
  purely discontinuous when `E⟪X_∞, Y_∞⟫ = 0` for all `Y` without jumps.
* `TauCeti.isSquareIntegrable_continuousPart`, `TauCeti.IsSquareIntegrable.discontinuousPart`,
  `TauCeti.ae_hasNoJumps_continuousPart`,
  `TauCeti.IsAESquareIntegrable.isPurelyDiscontinuous_discontinuousPart`: the properties of the two
  parts.
* `TauCeti.IsAESquareIntegrable.mk_continuousPart`,
  `TauCeti.IsAESquareIntegrable.mk_discontinuousPart`: the classes of the two parts in `ℳ²(E)`.
* `TauCeti.IsPurelyDiscontinuous.indist_continuousPart`,
  `TauCeti.IsPurelyDiscontinuous.indist_discontinuousPart`: uniqueness of the decomposition.
* `TauCeti.IsPurelyDiscontinuous.ae_bot_eq_zero`,
  `TauCeti.IsAESquareIntegrable.continuousPart_bot_ae_eq`: initial values.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The notions `IsPurelyDiscontinuous`, `continuousPart` and `discontinuousPart` are those of
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/StochasticIntegral/ContinuousSquareIntegrable.lean` by Etienne Marion. The proofs
are independent of that file.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X Y Z : ι → Ω → E}

/-! ### Purely discontinuous martingales -/

/-- A process is purely discontinuous if it is indistinguishable from a square-integrable martingale
and orthogonal in `ℳ²(E)` to every square-integrable martingale whose paths almost surely have no
jumps. -/
def IsPurelyDiscontinuous (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ hX : IsAESquareIntegrable X 𝓕 P,
    SquareIntegrable.mk X hX ∈ (continuousSquareIntegrable E P 𝓕)ᗮ

/-- An a.e. square-integrable process is purely discontinuous if and only if its class is orthogonal
to the subspace `ℳ²_c(E)`. -/
theorem IsAESquareIntegrable.mk_mem_orthogonal_continuousSquareIntegrable
    (hX : IsAESquareIntegrable X 𝓕 P) :
    SquareIntegrable.mk X hX ∈ (continuousSquareIntegrable E P 𝓕)ᗮ ↔
      IsPurelyDiscontinuous X 𝓕 P :=
  ⟨fun h ↦ ⟨hX, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The orthogonal complement of `ℳ²_c(E)` consists of the purely discontinuous martingales. -/
theorem SquareIntegrable.mem_orthogonal_continuousSquareIntegrable {X : SquareIntegrable E P 𝓕} :
    X ∈ (continuousSquareIntegrable E P 𝓕)ᗮ ↔ IsPurelyDiscontinuous X 𝓕 P := by
  rw [← X.isSquareIntegrable.isAESquareIntegrable.mk_mem_orthogonal_continuousSquareIntegrable,
    mk_coeFn]

/-- A process `X` is purely discontinuous if and only if it is indistinguishable from a
square-integrable martingale and `E⟪X_∞, Y_∞⟫ = 0` for every square-integrable martingale `Y` whose
paths almost surely have no jumps, where `X_∞` and `Y_∞` are the terminal values. -/
theorem isPurelyDiscontinuous_iff_integral_inner_toL2 [Nonempty ι] :
    IsPurelyDiscontinuous X 𝓕 P ↔ ∃ hX : IsAESquareIntegrable X 𝓕 P,
      ∀ (Y : ι → Ω → E) (hY : IsAESquareIntegrable Y 𝓕 P), (∀ᵐ ω ∂P, HasNoJumps (Y · ω)) →
        ∫ ω, ⟪SquareIntegrable.toL2 E P 𝓕 (.mk X hX) ω,
          SquareIntegrable.toL2 E P 𝓕 (.mk Y hY) ω⟫_ℝ ∂P = 0 := by
  refine exists_congr fun hX ↦ ?_
  simp_rw [← SquareIntegrable.inner_eq_integral_inner_toL2, Submodule.mem_orthogonal']
  refine ⟨fun h Y hY hYj ↦ h _ ((mk_mem_continuousSquareIntegrable hY).2 hYj), fun h Y hY ↦ ?_⟩
  simpa using h Y Y.isSquareIntegrable.isAESquareIntegrable (mem_continuousSquareIntegrable.1 hY)

/-- The zero process is purely discontinuous. -/
@[simp]
theorem _root_.MeasureTheory.Filtration.isPurelyDiscontinuous_zero (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : IsPurelyDiscontinuous (0 : ι → Ω → E) 𝓕 P :=
  ⟨𝓕.isAESquareIntegrable_zero P, by simp⟩

namespace IsPurelyDiscontinuous

/-- A purely discontinuous process is indistinguishable from a square-integrable martingale. -/
theorem isAESquareIntegrable (hX : IsPurelyDiscontinuous X 𝓕 P) : IsAESquareIntegrable X 𝓕 P :=
  hX.1

/-- A process indistinguishable from a purely discontinuous process is purely discontinuous. -/
theorem congr (hX : IsPurelyDiscontinuous X 𝓕 P) (h : X ≡ᵐ[P] Y) : IsPurelyDiscontinuous Y 𝓕 P :=
  ⟨hX.1.congr h, SquareIntegrable.mk_eq_mk.2 h ▸ hX.2⟩

/-- The sum of two purely discontinuous processes is purely discontinuous. -/
theorem add (hX : IsPurelyDiscontinuous X 𝓕 P) (hY : IsPurelyDiscontinuous Y 𝓕 P) :
    IsPurelyDiscontinuous (X + Y) 𝓕 P :=
  ⟨hX.1.add hY.1, SquareIntegrable.mk_add_mk hX.1 hY.1 ▸ add_mem hX.2 hY.2⟩

/-- A real multiple of a purely discontinuous process is purely discontinuous. -/
theorem const_smul (hX : IsPurelyDiscontinuous X 𝓕 P) (c : ℝ) :
    IsPurelyDiscontinuous (c • X) 𝓕 P :=
  ⟨hX.1.const_smul c, SquareIntegrable.smul_mk c hX.1 ▸ Submodule.smul_mem _ c hX.2⟩

/-- The opposite of a purely discontinuous process is purely discontinuous. -/
theorem neg (hX : IsPurelyDiscontinuous X 𝓕 P) : IsPurelyDiscontinuous (-X) 𝓕 P :=
  ⟨hX.1.neg, SquareIntegrable.neg_mk hX.1 ▸ neg_mem hX.2⟩

/-- The difference of two purely discontinuous processes is purely discontinuous. -/
theorem sub (hX : IsPurelyDiscontinuous X 𝓕 P) (hY : IsPurelyDiscontinuous Y 𝓕 P) :
    IsPurelyDiscontinuous (X - Y) 𝓕 P :=
  ⟨hX.1.sub hY.1, SquareIntegrable.mk_sub_mk hX.1 hY.1 ▸ sub_mem hX.2 hY.2⟩

/-- A purely discontinuous martingale whose paths almost surely have no jumps is indistinguishable
from `0`. -/
theorem indist_zero (hX : IsPurelyDiscontinuous X 𝓕 P) (h : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) :
    X ≡ᵐ[P] 0 :=
  SquareIntegrable.mk_eq_zero.1 <| Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _
    ((mk_mem_continuousSquareIntegrable hX.1).2 h) hX.2

/-- **A purely discontinuous martingale vanishes at the initial time**, almost surely: it
is orthogonal to the martingale constant in time with the same initial value. -/
theorem ae_bot_eq_zero [OrderBot ι] (hX : IsPurelyDiscontinuous X 𝓕 P) : X ⊥ =ᵐ[P] 0 := by
  let M := SquareIntegrable.mk X hX.1
  have hM0 : M ⊥ =ᵐ[P] X ⊥ := (SquareIntegrable.coeFn_mk X hX.1).ae_eq_eval ⊥
  have hM := M.isSquareIntegrable
  -- If the measure is not σ-finite on `𝓕 ⊥`, every martingale vanishes at the initial time.
  by_cases hσ : SigmaFinite (P.trim (𝓕.le ⊥))
  swap
  · exact hM0.symm.trans ((hM.martingale.condExp_ae_eq le_rfl).symm.trans
      (condExp_of_not_sigmaFinite (𝓕.le ⊥) hσ).eventuallyEq)
  have : SigmaFiniteFiltration P 𝓕 :=
    ⟨fun t ↦ sigmaFiniteTrim_mono (𝓕.le t) (𝓕.mono bot_le)⟩
  -- The martingale constant in time is `M` stopped at the initial time.
  have hc : IsAESquareIntegrable (fun _ : ι ↦ M ⊥) 𝓕 P := by
    simpa only [min_bot_left] using (hM.martingale.isSquareIntegrable_const_min hM.isCadlag
      (hM.memLp_two ⊥)).isAESquareIntegrable
  have h0 : SquareIntegrable.evalL2 E P 𝓕 ⊥ M = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), SquareIntegrable.inner_evalL2, ← M.inner_mk_const hc ⊥]
    exact Submodule.inner_left_of_mem_orthogonal
      ((mk_mem_continuousSquareIntegrable hc).2 (ae_of_all _ fun ω ↦ hasNoJumps_const _)) hX.2
  exact hM0.symm.trans <| (SquareIntegrable.coeFn_evalL2 ⊥ M).symm.trans (h0 ▸ Lp.coeFn_zero E 2 P)

end IsPurelyDiscontinuous

/-- Being purely discontinuous depends only on the process up to indistinguishability. -/
theorem _root_.ProbabilityTheory.Indistinguishable.isPurelyDiscontinuous_congr (h : X ≡ᵐ[P] Y) :
    IsPurelyDiscontinuous X 𝓕 P ↔ IsPurelyDiscontinuous Y 𝓕 P :=
  ⟨fun hX ↦ hX.congr h, fun hY ↦ hY.congr h.symm⟩

/-! ### The decomposition -/

section Decomposition

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

open scoped Classical in
/-- The continuous part `Xᶜ` of `X`, for a finite measure and a filtration containing the null sets
(so that `ℳ²_c(E)` is complete): the orthogonal projection of `X` onto the subspace `ℳ²_c(E)` of
the square-integrable martingales without jumps if `X` is indistinguishable from a square-integrable
martingale, and `0` otherwise. -/
def continuousPart (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    [𝓕.IsComplete P] : ι → Ω → E :=
  if hX : IsAESquareIntegrable X 𝓕 P then
    (continuousSquareIntegrable E P 𝓕).starProjection (.mk X hX) else 0

/-- The purely discontinuous part `Xᵈ = X - Xᶜ` of `X`, for a finite measure and a filtration
containing the null sets. -/
def discontinuousPart (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    [𝓕.IsComplete P] : ι → Ω → E :=
  X - continuousPart X 𝓕 P

theorem discontinuousPart_def (X : ι → Ω → E) :
    discontinuousPart X 𝓕 P = X - continuousPart X 𝓕 P :=
  (rfl)

/-- The continuous part of an a.e. square-integrable process is the representative of the orthogonal
projection of its class onto `ℳ²_c(E)`. -/
theorem IsAESquareIntegrable.continuousPart_eq (hX : IsAESquareIntegrable X 𝓕 P) :
    continuousPart X 𝓕 P =
      (continuousSquareIntegrable E P 𝓕).starProjection (SquareIntegrable.mk X hX) :=
  dite_eq_left hX

/-- The continuous part is `0` for a process which is not a.e. square integrable. -/
theorem continuousPart_of_not_isAESquareIntegrable (hX : ¬ IsAESquareIntegrable X 𝓕 P) :
    continuousPart X 𝓕 P = 0 :=
  dite_eq_right hX

/-- `X = Xᶜ + Xᵈ`. -/
@[simp]
theorem continuousPart_add_discontinuousPart (X : ι → Ω → E) :
    continuousPart X 𝓕 P + discontinuousPart X 𝓕 P = X :=
  add_sub_cancel _ _

/-- The continuous part is a square-integrable martingale. -/
theorem isSquareIntegrable_continuousPart (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] : IsSquareIntegrable (continuousPart X 𝓕 P) 𝓕 P := by
  by_cases hX : IsAESquareIntegrable X 𝓕 P
  · exact hX.continuousPart_eq ▸ SquareIntegrable.isSquareIntegrable _
  · exact continuousPart_of_not_isAESquareIntegrable hX ▸ 𝓕.isSquareIntegrable_zero P

/-- The purely discontinuous part of a square-integrable martingale is a square-integrable
martingale. -/
theorem IsSquareIntegrable.discontinuousPart (hX : IsSquareIntegrable X 𝓕 P) :
    IsSquareIntegrable (TauCeti.discontinuousPart X 𝓕 P) 𝓕 P :=
  discontinuousPart_def (𝓕 := 𝓕) (P := P) X ▸ hX.sub (isSquareIntegrable_continuousPart X 𝓕 P)

/-- The purely discontinuous part of a process indistinguishable from a square-integrable martingale
is indistinguishable from a square-integrable martingale. -/
theorem IsAESquareIntegrable.discontinuousPart (hX : IsAESquareIntegrable X 𝓕 P) :
    IsAESquareIntegrable (TauCeti.discontinuousPart X 𝓕 P) 𝓕 P :=
  discontinuousPart_def (𝓕 := 𝓕) (P := P) X ▸
    hX.sub (isSquareIntegrable_continuousPart X 𝓕 P).isAESquareIntegrable

/-- The paths of the continuous part almost surely have no jumps. -/
theorem ae_hasNoJumps_continuousPart (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] : ∀ᵐ ω ∂P, HasNoJumps (continuousPart X 𝓕 P · ω) := by
  by_cases hX : IsAESquareIntegrable X 𝓕 P
  · exact hX.continuousPart_eq ▸
      mem_continuousSquareIntegrable.1 (Submodule.starProjection_apply_mem _ _)
  · exact continuousPart_of_not_isAESquareIntegrable hX ▸ ae_of_all _ fun _ ↦ hasNoJumps_const 0

/-- Indistinguishable processes have the same continuous part. -/
theorem continuousPart_congr (h : X ≡ᵐ[P] Y) : continuousPart X 𝓕 P = continuousPart Y 𝓕 P := by
  by_cases hX : IsAESquareIntegrable X 𝓕 P
  · rw [hX.continuousPart_eq, (hX.congr h).continuousPart_eq,
      SquareIntegrable.mk_eq_mk.2 h]
  · rw [continuousPart_of_not_isAESquareIntegrable hX,
      continuousPart_of_not_isAESquareIntegrable (h.isAESquareIntegrable_congr.not.1 hX)]

/-- Indistinguishable processes have indistinguishable purely discontinuous parts. -/
theorem discontinuousPart_congr (h : X ≡ᵐ[P] Y) :
    discontinuousPart X 𝓕 P ≡ᵐ[P] discontinuousPart Y 𝓕 P := by
  rw [discontinuousPart_def, discontinuousPart_def, continuousPart_congr h]
  exact h.sub .rfl

namespace IsAESquareIntegrable

/-- The class of the continuous part is the orthogonal projection onto `ℳ²_c(E)`. -/
theorem mk_continuousPart (hX : IsAESquareIntegrable X 𝓕 P) :
    SquareIntegrable.mk (continuousPart X 𝓕 P)
        (isSquareIntegrable_continuousPart X 𝓕 P).isAESquareIntegrable =
      (continuousSquareIntegrable E P 𝓕).starProjection (.mk X hX) := by
  simp only [hX.continuousPart_eq, SquareIntegrable.mk_coeFn]

/-- The class of the purely discontinuous part is the difference between the class of `X` and its
orthogonal projection onto `ℳ²_c(E)`. -/
theorem mk_discontinuousPart (hX : IsAESquareIntegrable X 𝓕 P) :
    SquareIntegrable.mk (TauCeti.discontinuousPart X 𝓕 P) hX.discontinuousPart =
      .mk X hX - (continuousSquareIntegrable E P 𝓕).starProjection (.mk X hX) := by
  simp only [← hX.mk_continuousPart, SquareIntegrable.mk_sub_mk, discontinuousPart_def]

/-- The purely discontinuous part of an a.e. square-integrable process is purely discontinuous. -/
theorem isPurelyDiscontinuous_discontinuousPart (hX : IsAESquareIntegrable X 𝓕 P) :
    IsPurelyDiscontinuous (TauCeti.discontinuousPart X 𝓕 P) 𝓕 P :=
  ⟨hX.discontinuousPart,
    hX.mk_discontinuousPart ▸ Submodule.sub_starProjection_mem_orthogonal _⟩

end IsAESquareIntegrable

namespace IsPurelyDiscontinuous

/-- **Uniqueness of the decomposition, continuous part.** If `Z` is indistinguishable from `X + Y`,
where `X` is a square-integrable martingale whose paths almost surely have no jumps and `Y` is
purely discontinuous, then `X` is the continuous part of `Z`, up to indistinguishability. -/
theorem indist_continuousPart (hY : IsPurelyDiscontinuous Y 𝓕 P) (hX : IsAESquareIntegrable X 𝓕 P)
    (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) (hZ : Z ≡ᵐ[P] X + Y) : X ≡ᵐ[P] continuousPart Z 𝓕 P := by
  have hXY := hX.add hY.1
  rw [continuousPart_congr hZ]
  refine (SquareIntegrable.mk_eq_mk (hX := hX)
    (hY := (isSquareIntegrable_continuousPart _ 𝓕 P).isAESquareIntegrable)).1 ?_
  rw [hXY.mk_continuousPart]
  exact (Submodule.eq_starProjection_of_mem_orthogonal'
    ((mk_mem_continuousSquareIntegrable hX).2 hXj) hY.2
    (SquareIntegrable.mk_add_mk hX hY.1).symm).symm

/-- **Uniqueness of the decomposition, purely discontinuous part.** If `Z` is indistinguishable from
`X + Y`, where `X` is a square-integrable martingale whose paths almost surely have no jumps and `Y`
is purely discontinuous, then `Y` is the purely discontinuous part of `Z`, up to
indistinguishability. -/
theorem indist_discontinuousPart (hY : IsPurelyDiscontinuous Y 𝓕 P)
    (hX : IsAESquareIntegrable X 𝓕 P) (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) (hZ : Z ≡ᵐ[P] X + Y) :
    Y ≡ᵐ[P] discontinuousPart Z 𝓕 P := by
  simpa [discontinuousPart_def] using hZ.symm.sub (hY.indist_continuousPart hX hXj hZ)

end IsPurelyDiscontinuous

/-- A square-integrable martingale whose paths almost surely have no jumps is its own continuous
part, up to indistinguishability. -/
theorem IsAESquareIntegrable.indist_continuousPart_self (hX : IsAESquareIntegrable X 𝓕 P)
    (h : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) : X ≡ᵐ[P] continuousPart X 𝓕 P :=
  (𝓕.isPurelyDiscontinuous_zero P).indist_continuousPart hX h (by simp)

/-- An a.e. square-integrable process is purely discontinuous if and only if its continuous part
is indistinguishable from `0`. -/
theorem IsAESquareIntegrable.isPurelyDiscontinuous_iff_continuousPart
    (hX : IsAESquareIntegrable X 𝓕 P) :
    IsPurelyDiscontinuous X 𝓕 P ↔ continuousPart X 𝓕 P ≡ᵐ[P] 0 := by
  refine ⟨fun h ↦ (h.indist_continuousPart (𝓕.isAESquareIntegrable_zero P)
    (ae_of_all _ fun _ ↦ hasNoJumps_const 0) (by simp)).symm, fun h ↦ ?_⟩
  refine hX.isPurelyDiscontinuous_discontinuousPart.congr ?_
  simpa [discontinuousPart_def] using (Indistinguishable.refl P X).sub h

/-- The continuous part is additive on a.e. square-integrable processes, up to
indistinguishability. -/
theorem continuousPart_add (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    continuousPart (X + Y) 𝓕 P ≡ᵐ[P] continuousPart X 𝓕 P + continuousPart Y 𝓕 P := by
  refine ((hX.isPurelyDiscontinuous_discontinuousPart.add
    hY.isPurelyDiscontinuous_discontinuousPart).indist_continuousPart
    ((isSquareIntegrable_continuousPart X 𝓕 P).add
      (isSquareIntegrable_continuousPart Y 𝓕 P)).isAESquareIntegrable ?_ ?_).symm
  · filter_upwards [ae_hasNoJumps_continuousPart X 𝓕 P, ae_hasNoJumps_continuousPart Y 𝓕 P]
      with ω h1 h2 using h1.add h2
  · rw [add_add_add_comm, continuousPart_add_discontinuousPart,
      continuousPart_add_discontinuousPart]

/-- The continuous part of an a.e. square-integrable process commutes with multiplication by a real
number, up to indistinguishability. -/
theorem continuousPart_const_smul (hX : IsAESquareIntegrable X 𝓕 P) (c : ℝ) :
    continuousPart (c • X) 𝓕 P ≡ᵐ[P] c • continuousPart X 𝓕 P := by
  refine ((hX.isPurelyDiscontinuous_discontinuousPart.const_smul c).indist_continuousPart
    ((isSquareIntegrable_continuousPart X 𝓕 P).const_smul c).isAESquareIntegrable ?_ ?_).symm
  · filter_upwards [ae_hasNoJumps_continuousPart X 𝓕 P] with ω h using h.const_smul c
  · rw [← smul_add, continuousPart_add_discontinuousPart]

/-- The continuous part of an a.e. square-integrable process commutes with negation, up to
indistinguishability. -/
theorem continuousPart_neg (hX : IsAESquareIntegrable X 𝓕 P) :
    continuousPart (-X) 𝓕 P ≡ᵐ[P] -continuousPart X 𝓕 P := by
  simpa only [neg_one_smul] using continuousPart_const_smul hX (-1)

/-- The continuous part commutes with subtraction of a.e. square-integrable processes, up to
indistinguishability. -/
theorem continuousPart_sub (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    continuousPart (X - Y) 𝓕 P ≡ᵐ[P] continuousPart X 𝓕 P - continuousPart Y 𝓕 P := by
  simpa only [sub_eq_add_neg] using
    (continuousPart_add hX hY.neg).trans (.add .rfl (continuousPart_neg hY))

/-- The purely discontinuous part is additive on a.e. square-integrable processes, up to
indistinguishability. -/
theorem discontinuousPart_add (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    discontinuousPart (X + Y) 𝓕 P ≡ᵐ[P] discontinuousPart X 𝓕 P + discontinuousPart Y 𝓕 P := by
  simpa only [discontinuousPart_def, add_sub_add_comm] using
    (Indistinguishable.refl P (X + Y)).sub (continuousPart_add hX hY)

/-- The purely discontinuous part of an a.e. square-integrable process commutes with multiplication
by a real number, up to indistinguishability. -/
theorem discontinuousPart_const_smul (hX : IsAESquareIntegrable X 𝓕 P) (c : ℝ) :
    discontinuousPart (c • X) 𝓕 P ≡ᵐ[P] c • discontinuousPart X 𝓕 P := by
  simpa only [discontinuousPart_def, smul_sub] using
    (Indistinguishable.refl P (c • X)).sub (continuousPart_const_smul hX c)

/-- The purely discontinuous part of an a.e. square-integrable process commutes with negation, up to
indistinguishability. -/
theorem discontinuousPart_neg (hX : IsAESquareIntegrable X 𝓕 P) :
    discontinuousPart (-X) 𝓕 P ≡ᵐ[P] -discontinuousPart X 𝓕 P := by
  simpa only [neg_one_smul] using discontinuousPart_const_smul hX (-1)

/-- The purely discontinuous part commutes with subtraction of a.e. square-integrable processes, up
to indistinguishability. -/
theorem discontinuousPart_sub (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    discontinuousPart (X - Y) 𝓕 P ≡ᵐ[P] discontinuousPart X 𝓕 P - discontinuousPart Y 𝓕 P := by
  simpa only [sub_eq_add_neg] using
    (discontinuousPart_add hX hY.neg).trans (.add .rfl (discontinuousPart_neg hY))

/-! ### Initial values and discrete time -/

namespace IsAESquareIntegrable

variable [OrderBot ι]

/-- The continuous part of `X` has the same initial value as `X`, almost surely. -/
theorem continuousPart_bot_ae_eq (hX : IsAESquareIntegrable X 𝓕 P) :
    continuousPart X 𝓕 P ⊥ =ᵐ[P] X ⊥ := by
  filter_upwards [hX.isPurelyDiscontinuous_discontinuousPart.ae_bot_eq_zero] with ω h
  exact (sub_eq_zero.1 (by simpa [discontinuousPart_def] using h)).symm

/-- On a time set in which every time is finitely many successors away from the initial time, such
as `ℕ`, the continuous part of a square-integrable martingale is, up to indistinguishability,
constant in time and equal to the initial value of the martingale. -/
theorem indist_continuousPart_const [SuccOrder ι] [IsSuccArchimedean ι]
    (hX : IsAESquareIntegrable X 𝓕 P) : continuousPart X 𝓕 P ≡ᵐ[P] fun _ ↦ X ⊥ := by
  filter_upwards [hX.continuousPart_bot_ae_eq, ae_hasNoJumps_continuousPart X 𝓕 P] with ω h0 hj t
  rw [hasNoJumps_iff_forall_eq.1 hj t ⊥, h0]

end IsAESquareIntegrable

end Decomposition

end TauCeti

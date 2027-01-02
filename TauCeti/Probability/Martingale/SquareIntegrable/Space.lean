/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Probability.Martingale.SquareIntegrable.Basic
public import TauCeti.Probability.Process.AEEqProcess
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.SetLIntegral
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# The normed space of square-integrable martingales

The square-integrable martingales with values in a Banach space `E`, taken up to
indistinguishability, form a vector space `ℳ²(E)`. This file defines it and equips it with the norm

`‖X‖ = sup_t ‖X_t‖_{L²}`.

The `L²` seminorms of the values of a martingale increase with time, so the supremum is also the
limit as `t → ∞`, and it is the `L²` norm of the last value when the index has a last time. For
values in a Hilbert space, `X_t` converges in `L²` to a terminal value `X_∞` and the norm is
`‖X_∞‖_{L²}` (see `TauCeti.Probability.Martingale.SquareIntegrable.TerminalValue`). The definition
by a supremum makes sense without a terminal value, for every Banach space and every measure. It
separates points because countably many times determine right-continuous paths. For a finite
measure, the norm is equivalent to `‖sup_t ‖X_t‖‖_{L²}` by Doob's inequality. This is why
convergence in `ℳ²(E)` controls the paths uniformly in time.

This is the space in which the stochastic integral against a square-integrable martingale takes its
values: the integral extends from simple to predictable integrands by continuity.

## Main definitions

* `TauCeti.IsAESquareIntegrable X 𝓕 P`: `X` is indistinguishable from a square-integrable
  martingale.
* `TauCeti.squareIntegrableSubmodule E P 𝓕`: the submodule of the processes up to
  indistinguishability which have a square-integrable martingale as a representative.
* `TauCeti.SquareIntegrable E P 𝓕`: the space `ℳ²(E)`, that submodule as a type, with the class
  `SquareIntegrable.mk X hX` of a process and a coercion to processes choosing a representative
  which is a square-integrable martingale, with càdlàg paths for every `ω`.
* `TauCeti.SquareIntegrable.evalL2 t`: the value at time `t`, as a continuous linear map from
  `ℳ²(E)` to `L²(P; E)`. The norm of `ℳ²(E)` is the supremum of the norms of the values
  (`SquareIntegrable.norm_le_iff`).

## Main statements

* `TauCeti.IsAESquareIntegrable.stoppedProcess`, `TauCeti.IsAESquareIntegrable.stopIndicator`:
  stopping preserves square integrability up to indistinguishability.
* `TauCeti.SquareIntegrable.instNormedAddCommGroup`, `TauCeti.SquareIntegrable.instNormedSpace`: the
  normed space structure, with `SquareIntegrable.eNorm_def` and `SquareIntegrable.eNorm_mk`
  computing the norm.
* `TauCeti.SquareIntegrable.tendsto_eLpNorm`: `‖X_t‖_{L²}` tends to `‖X‖` as `t → ∞`.
* `TauCeti.SquareIntegrable.eLpNorm_iSup_eNorm_le`: Doob's inequality
  `‖sup_t ‖X_t‖‖_{L²} ≤ 2 ‖X‖`, for a finite measure.
* `TauCeti.SquareIntegrable.lintegral_iSup_lt_le`: Doob's inequality for a process which coincides
  with a square-integrable martingale strictly before a random time.
* `TauCeti.SquareIntegrable.continuous_setLIntegral_eNorm_sub_sq`: the second moment over an event
  of an increment of `X` is a continuous function of `X`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16–17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The definitions of `IsAESquareIntegrable`, `squareIntegrableSubmodule` and `SquareIntegrable`, with
`mk` and `out`, are those of brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/SquareIntegrable.lean` by Rémy Degenne, with code by Etienne
Marion and Yongxi Lin. There the norm is defined as the `L²` norm of the terminal value.
The proof of `lintegral_iSup_lt_le` is adapted from that of
`IsSquareIntegrable.lintegral_iSup_lt_le` in the same repository and commit, Copyright (c) 2026
Rémy Degenne: file `BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace TauCeti

section Preorder

variable {ι Ω E F : Type*} [Preorder ι] [TopologicalSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X Y : ι → Ω → E}

/-! ### Processes indistinguishable from a square-integrable martingale -/

/-- A process is a.e. square integrable if it is indistinguishable from a square-integrable
martingale. -/
def IsAESquareIntegrable (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ Y, IsSquareIntegrable Y 𝓕 P ∧ X ≡ᵐ[P] Y

theorem isAESquareIntegrable_def :
    IsAESquareIntegrable X 𝓕 P ↔ ∃ Y, IsSquareIntegrable Y 𝓕 P ∧ X ≡ᵐ[P] Y :=
  Iff.rfl

/-- A square-integrable martingale is a.e. square integrable. -/
theorem IsSquareIntegrable.isAESquareIntegrable (hX : IsSquareIntegrable X 𝓕 P) :
    IsAESquareIntegrable X 𝓕 P :=
  ⟨X, hX, .rfl⟩

namespace IsAESquareIntegrable

/-- A process indistinguishable from an a.e. square-integrable process is a.e. square
integrable. -/
theorem congr (hX : IsAESquareIntegrable X 𝓕 P) (h : X ≡ᵐ[P] Y) : IsAESquareIntegrable Y 𝓕 P :=
  let ⟨Z, hZ, hXZ⟩ := hX
  ⟨Z, hZ, h.symm.trans hXZ⟩

/-- An a.e. square-integrable process is a.e. strongly adapted. -/
theorem aestronglyAdapted (hX : IsAESquareIntegrable X 𝓕 P) : AEStronglyAdapted X 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  hZ.martingale.stronglyAdapted.aestronglyAdapted.congr hXZ.symm

/-- The values of an a.e. square-integrable process are in `L²`. -/
theorem memLp_two (hX : IsAESquareIntegrable X 𝓕 P) (t : ι) : MemLp (X t) 2 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  (hZ.memLp_two t).ae_eq (hXZ.ae_eq_eval t).symm

/-- For a finite measure, an a.e. square-integrable process is uniformly integrable. -/
theorem uniformIntegrable [IsFiniteMeasure P] (hX : IsAESquareIntegrable X 𝓕 P) :
    UniformIntegrable X 1 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  hZ.uniformIntegrable.ae_eq fun t ↦ (hXZ.ae_eq_eval t).symm

/-- A strongly adapted process which is a.e. square integrable is a martingale. -/
theorem martingale [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P)
    (hX' : StronglyAdapted 𝓕 X) : Martingale X 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  hZ.martingale.congr hX' fun t ↦ (hXZ.ae_eq_eval t).symm

/-- A strongly adapted process with càdlàg paths which is a.e. square integrable is a
square-integrable martingale. -/
theorem isSquareIntegrable [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P)
    (hX' : StronglyAdapted 𝓕 X) (hc : ∀ ω, IsCadlag (X · ω)) : IsSquareIntegrable X 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  hZ.congr hX' hc fun t ↦ (hXZ.ae_eq_eval t).symm

/-- The zero process is a.e. square integrable. -/
@[simp]
theorem _root_.MeasureTheory.Filtration.isAESquareIntegrable_zero (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : IsAESquareIntegrable (0 : ι → Ω → E) 𝓕 P :=
  (𝓕.isSquareIntegrable_zero P).isAESquareIntegrable

/-- For a finite measure, a process constant in time and in `ω` is a.e. square integrable. -/
@[simp]
theorem _root_.MeasureTheory.Filtration.isAESquareIntegrable_const (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (c : E) : IsAESquareIntegrable (fun _ _ ↦ c) 𝓕 P :=
  (𝓕.isSquareIntegrable_const P c).isAESquareIntegrable

/-- The process constant in time, equal to the initial value of an a.e. square-integrable process,
is a.e. square integrable. The measure is arbitrary: if it is not σ-finite on the initial σ-algebra
`𝓕 ⊥`, then the initial value vanishes almost everywhere. -/
theorem const_bot [OrderBot ι] (hX : IsAESquareIntegrable X 𝓕 P) :
    IsAESquareIntegrable (fun _ : ι ↦ X ⊥) 𝓕 P := by
  obtain ⟨Z, hZ, hXZ⟩ := hX
  by_cases hσ : SigmaFinite (P.trim (𝓕.le ⊥))
  · have : SigmaFiniteFiltration P 𝓕 := ⟨fun t ↦ sigmaFiniteTrim_mono (𝓕.le t) (𝓕.mono bot_le)⟩
    exact ⟨_, (hZ.martingale.stronglyAdapted ⊥).isSquareIntegrable_const_fun
      (hZ.martingale.integrable' ⊥) (hZ.memLp_two ⊥), hXZ.mono fun _ h _ ↦ h ⊥⟩
  · refine (𝓕.isAESquareIntegrable_zero P).congr ?_
    filter_upwards [hXZ, hZ.martingale.ae_eq_zero_of_not_sigmaFinite hσ] with ω h h0 _
    exact ((h ⊥).trans h0).symm

/-- The sum of two a.e. square-integrable processes is a.e. square integrable. -/
theorem add [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) : IsAESquareIntegrable (X + Y) 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  let ⟨_, hT, hYT⟩ := hY
  ⟨_, hZ.add hT, hXZ.add hYT⟩

/-- A real multiple of an a.e. square-integrable process is a.e. square integrable. -/
theorem const_smul [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P) (c : ℝ) :
    IsAESquareIntegrable (c • X) 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  ⟨_, hZ.const_smul c, hXZ.const_smul⟩

/-- The opposite of an a.e. square-integrable process is a.e. square integrable. -/
theorem neg [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P) :
    IsAESquareIntegrable (-X) 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  ⟨_, hZ.neg, hXZ.neg⟩

/-- The difference of two a.e. square-integrable processes is a.e. square integrable. -/
theorem sub [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) : IsAESquareIntegrable (X - Y) 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  let ⟨_, hT, hYT⟩ := hY
  ⟨_, hZ.sub hT, hXZ.sub hYT⟩

/-- A continuous linear map between Banach spaces sends a.e. square-integrable processes to a.e.
square-integrable processes. -/
theorem continuousLinearMap_comp [CompleteSpace E] [CompleteSpace F]
    (hX : IsAESquareIntegrable X 𝓕 P) (L : E →L[ℝ] F) :
    IsAESquareIntegrable (fun t ω ↦ L (X t ω)) 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  ⟨_, hZ.continuousLinearMap_comp L, hXZ.fun_comp L⟩

end IsAESquareIntegrable

/-- Being a.e. square integrable depends only on the process up to indistinguishability. -/
theorem _root_.ProbabilityTheory.Indistinguishable.isAESquareIntegrable_congr (h : X ≡ᵐ[P] Y) :
    IsAESquareIntegrable X 𝓕 P ↔ IsAESquareIntegrable Y 𝓕 P :=
  ⟨fun hX ↦ hX.congr h, fun hY ↦ hY.congr h.symm⟩

/-! ### The vector space of square-integrable martingales -/

variable [CompleteSpace E]

variable (E P 𝓕) in
/-- The submodule of the processes up to indistinguishability which have a square-integrable
martingale as a representative. -/
def squareIntegrableSubmodule : Submodule ℝ (Ω →ₚ[P, 𝓕] E) where
  carrier := {X | IsAESquareIntegrable X 𝓕 P}
  add_mem' hX hY := (hX.add hY).congr (AEEqProcess.coeFn_add _ _).symm
  zero_mem' := (𝓕.isAESquareIntegrable_zero P).congr AEEqProcess.coeFn_zero.symm
  smul_mem' c _ hX := (hX.const_smul c).congr (AEEqProcess.coeFn_smul c _).symm

@[simp]
theorem mem_squareIntegrableSubmodule {X : Ω →ₚ[P, 𝓕] E} :
    X ∈ squareIntegrableSubmodule E P 𝓕 ↔ IsAESquareIntegrable X 𝓕 P :=
  Iff.rfl

variable (E P 𝓕) in
/-- The space `ℳ²(E)` of square-integrable martingales with values in `E`, up to
indistinguishability. -/
def SquareIntegrable : Type _ := squareIntegrableSubmodule E P 𝓕

namespace SquareIntegrable

instance instAddCommGroup : AddCommGroup (SquareIntegrable E P 𝓕) :=
  inferInstanceAs (AddCommGroup (squareIntegrableSubmodule E P 𝓕))

instance instModule : Module ℝ (SquareIntegrable E P 𝓕) :=
  inferInstanceAs (Module ℝ (squareIntegrableSubmodule E P 𝓕))

variable (E P 𝓕) in
/-- The inclusion of the square-integrable martingales in the processes up to
indistinguishability. -/
def toAEEqProcess : SquareIntegrable E P 𝓕 →ₗ[ℝ] (Ω →ₚ[P, 𝓕] E) :=
  (squareIntegrableSubmodule E P 𝓕).subtype

theorem toAEEqProcess_injective : Function.Injective (toAEEqProcess E P 𝓕) :=
  Subtype.val_injective

@[simp]
theorem range_toAEEqProcess :
    LinearMap.range (toAEEqProcess E P 𝓕) = squareIntegrableSubmodule E P 𝓕 :=
  Submodule.range_subtype _

/-- The class of an a.e. square-integrable process. -/
def mk (X : ι → Ω → E) (hX : IsAESquareIntegrable X 𝓕 P) : SquareIntegrable E P 𝓕 :=
  ⟨.mk X hX.aestronglyAdapted, hX.congr (AEEqProcess.coeFn_mk X _).symm⟩

@[simp]
theorem toAEEqProcess_mk (X : ι → Ω → E) (hX : IsAESquareIntegrable X 𝓕 P) :
    toAEEqProcess E P 𝓕 (mk X hX) = .mk X hX.aestronglyAdapted :=
  (rfl)

/-- A representative of an element of `ℳ²(E)` which is a square-integrable martingale. Its paths are
càdlàg for every `ω`. It is a coercion to processes. -/
@[coe]
def out (X : SquareIntegrable E P 𝓕) : ι → Ω → E :=
  X.property.choose

instance instCoeFun : CoeFun (SquareIntegrable E P 𝓕) fun _ ↦ ι → Ω → E := ⟨out⟩

/-- The representative of an element of `ℳ²(E)` is a square-integrable martingale. -/
protected theorem isSquareIntegrable (X : SquareIntegrable E P 𝓕) : IsSquareIntegrable X 𝓕 P :=
  X.property.choose_spec.1

/-- The representative of an element of `ℳ²(E)` is also a representative of its class as a
process. -/
theorem coeFn_toAEEqProcess (X : SquareIntegrable E P 𝓕) : toAEEqProcess E P 𝓕 X ≡ᵐ[P] X :=
  X.property.choose_spec.2

/-- The representative of the class of `X` is indistinguishable from `X`. -/
theorem coeFn_mk (X : ι → Ω → E) (hX : IsAESquareIntegrable X 𝓕 P) : mk X hX ≡ᵐ[P] X :=
  (coeFn_toAEEqProcess _).symm.trans (AEEqProcess.coeFn_mk X hX.aestronglyAdapted)

/-- Two elements of `ℳ²(E)` with indistinguishable representatives are equal. -/
@[ext]
theorem ext {X Y : SquareIntegrable E P 𝓕} (h : X ≡ᵐ[P] Y) : X = Y :=
  toAEEqProcess_injective <| AEEqProcess.ext <|
    (coeFn_toAEEqProcess X).trans (h.trans (coeFn_toAEEqProcess Y).symm)

/-- The class of the representative of `X` is `X`. -/
@[simp]
theorem mk_coeFn (X : SquareIntegrable E P 𝓕) (hX : IsAESquareIntegrable X 𝓕 P) : mk X hX = X :=
  ext (coeFn_mk _ _)

/-- Two a.e. square-integrable processes have the same class iff they are indistinguishable. -/
@[simp]
theorem mk_eq_mk {hX : IsAESquareIntegrable X 𝓕 P} {hY : IsAESquareIntegrable Y 𝓕 P} :
    mk X hX = mk Y hY ↔ X ≡ᵐ[P] Y :=
  ⟨fun h ↦ (coeFn_mk X hX).symm.trans (h ▸ coeFn_mk Y hY),
    fun h ↦ ext ((coeFn_mk X hX).trans (h.trans (coeFn_mk Y hY).symm))⟩

/-- A property that holds for the class of every square-integrable martingale holds for every
element of `ℳ²(E)`. -/
@[elab_as_elim]
theorem induction_on (X : SquareIntegrable E P 𝓕) {p : SquareIntegrable E P 𝓕 → Prop}
    (H : ∀ X (hX : IsSquareIntegrable X 𝓕 P), p (mk X hX.isAESquareIntegrable)) : p X :=
  mk_coeFn X X.isSquareIntegrable.isAESquareIntegrable ▸ H X X.isSquareIntegrable

theorem coeFn_zero : ⇑(0 : SquareIntegrable E P 𝓕) ≡ᵐ[P] 0 :=
  (coeFn_toAEEqProcess _).symm.trans (by simpa using AEEqProcess.coeFn_zero)

theorem coeFn_add (X Y : SquareIntegrable E P 𝓕) : ⇑(X + Y) ≡ᵐ[P] ⇑X + ⇑Y :=
  (coeFn_toAEEqProcess _).symm.trans <| by
    simpa using (AEEqProcess.coeFn_add _ _).trans
      ((coeFn_toAEEqProcess X).add (coeFn_toAEEqProcess Y))

theorem coeFn_finsetSum {κ : Type*} (s : Finset κ) (X : κ → SquareIntegrable E P 𝓕) :
    ⇑(∑ k ∈ s, X k) ≡ᵐ[P] ∑ k ∈ s, ⇑(X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeFn_zero
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (coeFn_add _ _).trans (.add .rfl ih)

theorem coeFn_neg (X : SquareIntegrable E P 𝓕) : ⇑(-X) ≡ᵐ[P] -⇑X :=
  (coeFn_toAEEqProcess _).symm.trans <| by
    simpa using (AEEqProcess.coeFn_neg _).trans (coeFn_toAEEqProcess X).neg

theorem coeFn_sub (X Y : SquareIntegrable E P 𝓕) : ⇑(X - Y) ≡ᵐ[P] ⇑X - ⇑Y :=
  (coeFn_toAEEqProcess _).symm.trans <| by
    simpa using (AEEqProcess.coeFn_sub _ _).trans
      ((coeFn_toAEEqProcess X).sub (coeFn_toAEEqProcess Y))

theorem coeFn_smul (c : ℝ) (X : SquareIntegrable E P 𝓕) : ⇑(c • X) ≡ᵐ[P] c • ⇑X :=
  (coeFn_toAEEqProcess _).symm.trans <| by
    simpa using (AEEqProcess.coeFn_smul c _).trans (coeFn_toAEEqProcess X).const_smul

@[simp]
theorem mk_eq_zero {hX : IsAESquareIntegrable X 𝓕 P} : mk X hX = 0 ↔ X ≡ᵐ[P] 0 :=
  ⟨fun h ↦ (coeFn_mk X hX).symm.trans (h ▸ coeFn_zero),
    fun h ↦ ext ((coeFn_mk X hX).trans (h.trans coeFn_zero.symm))⟩

/-- The class of the zero process is `0`. -/
@[simp]
theorem mk_zero (h : IsAESquareIntegrable (0 : ι → Ω → E) 𝓕 P) : mk 0 h = 0 :=
  mk_eq_zero.2 .rfl

@[simp]
theorem mk_add_mk (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    mk X hX + mk Y hY = mk (X + Y) (hX.add hY) :=
  ext <| (coeFn_add _ _).trans <| ((coeFn_mk X hX).add (coeFn_mk Y hY)).trans (coeFn_mk _ _).symm

@[simp]
theorem neg_mk (hX : IsAESquareIntegrable X 𝓕 P) : -mk X hX = mk (-X) hX.neg :=
  ext <| (coeFn_neg _).trans <| (coeFn_mk X hX).neg.trans (coeFn_mk _ _).symm

@[simp]
theorem mk_sub_mk (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    mk X hX - mk Y hY = mk (X - Y) (hX.sub hY) :=
  ext <| (coeFn_sub _ _).trans <| ((coeFn_mk X hX).sub (coeFn_mk Y hY)).trans (coeFn_mk _ _).symm

@[simp]
theorem smul_mk (c : ℝ) (hX : IsAESquareIntegrable X 𝓕 P) :
    c • mk X hX = mk (c • X) (hX.const_smul c) :=
  ext <| (coeFn_smul c _).trans <| (coeFn_mk X hX).const_smul.trans (coeFn_mk _ _).symm

end SquareIntegrable

end Preorder

/-! ### Stopping -/

namespace IsAESquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E} {τ : Ω → WithTop ι}

/-- For a finite measure, a process indistinguishable from a square-integrable martingale remains so
after stopping at a stopping time. -/
protected theorem stoppedProcess [Nonempty ι] [IsFiniteMeasure P]
    (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsAESquareIntegrable (stoppedProcess X τ) 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  ⟨_, hZ.stoppedProcess hτ, hXZ.stoppedProcess τ⟩

/-- If `X` is indistinguishable from a square-integrable martingale, then so is `1_{τ > ⊥} X^τ` for
every stopping time `τ`, for a measure which is σ-finite on the filtration. -/
protected theorem stopIndicator [OrderBot ι] [SigmaFiniteFiltration P 𝓕]
    (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsAESquareIntegrable (stopIndicator τ X) 𝓕 P :=
  let ⟨_, hZ, hXZ⟩ := hX
  ⟨_, hZ.stopIndicator hτ, hXZ.stopIndicator τ⟩

end IsAESquareIntegrable

/-! ### The norm -/

namespace SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A square-integrable martingale whose values all vanish almost everywhere is indistinguishable
from `0`. On each `(-∞, T]`, right-continuous paths are determined by countably many times. -/
private theorem indist_zero_of_iSup_eLpNorm_eq_zero (X : SquareIntegrable E P 𝓕)
    (h : ⨆ t, eLpNorm (X t) 2 P = 0) : X ≡ᵐ[P] 0 := by
  cases isEmpty_or_nonempty ι
  · exact ae_of_all _ fun _ t ↦ isEmptyElim t
  have hX (t : ι) : X t =ᵐ[P] 0 :=
    (eLpNorm_eq_zero_iff two_ne_zero).1 (ENNReal.iSup_eq_zero.1 h t)
  have hsup (T : ι) : ∀ᵐ ω ∂P, ⨆ t ≤ T, ‖X t ω‖ₑ = 0 := by
    obtain ⟨S, hS, -, hST⟩ := exists_countable_subset_Iic_iSup_eNorm_ae_eq (μ := P) (T := T) <|
      ae_of_all _ fun ω t _ ↦ (X.isSquareIntegrable.isCadlag ω).isRightContinuous t
    filter_upwards [hST, (ae_ball_iff hS).2 fun t _ ↦ hX t] with ω hω h0
    simpa [hω] using h0
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  filter_upwards [ae_all_iff.2 fun n ↦ hsup (u n)] with ω hω t
  obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
  simpa using (ENNReal.iSup_eq_zero.1 (ENNReal.iSup_eq_zero.1 (hω n) t)) hn

/-- The norm of `ℳ²(E)`: `‖X‖ = sup_t ‖X_t‖_{L²}`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SquareIntegrable E P 𝓕) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun X := (⨆ t, eLpNorm (X t) 2 P).toReal
      map_zero' := by
        rw [iSup_congr fun t ↦ eLpNorm_congr_ae (coeFn_zero.ae_eq_eval t)]
        simp
      add_le' X Y := by
        have hX := X.isSquareIntegrable.iSup_eLpNorm_lt_top.ne
        have hY := Y.isSquareIntegrable.iSup_eLpNorm_lt_top.ne
        rw [iSup_congr fun t ↦ eLpNorm_congr_ae ((coeFn_add X Y).ae_eq_eval t),
          ← ENNReal.toReal_add hX hY]
        refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX, hY⟩) (iSup_le fun t ↦ ?_)
        exact (eLpNorm_add_le one_le_two).trans
          (add_le_add (le_iSup (fun t ↦ eLpNorm (X t) 2 P) t)
            (le_iSup (fun t ↦ eLpNorm (Y t) 2 P) t))
      neg' X := by simp [iSup_congr fun t ↦ eLpNorm_congr_ae ((coeFn_neg X).ae_eq_eval t)]
      eq_zero_of_map_eq_zero' X hX := by
        have h0 := ((ENNReal.toReal_eq_zero_iff _).1 hX).resolve_right
          X.isSquareIntegrable.iSup_eLpNorm_lt_top.ne
        exact ext ((X.indist_zero_of_iSup_eLpNorm_eq_zero h0).trans coeFn_zero.symm) }

/-- The norm of `ℳ²(E)` is `‖X‖ = sup_t ‖X_t‖_{L²}`, as a real number. -/
theorem norm_def (X : SquareIntegrable E P 𝓕) : ‖X‖ = (⨆ t, eLpNorm (X t) 2 P).toReal := (rfl)

/-- The norm of `ℳ²(E)` is `‖X‖ = sup_t ‖X_t‖_{L²}`. -/
theorem eNorm_def (X : SquareIntegrable E P 𝓕) : ‖X‖ₑ = ⨆ t, eLpNorm (X t) 2 P := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal X.isSquareIntegrable.iSup_eLpNorm_lt_top.ne]

/-- The norm of the class of `X` in `ℳ²(E)` is `sup_t ‖X_t‖_{L²}`. -/
theorem eNorm_mk {X : ι → Ω → E} (hX : IsAESquareIntegrable X 𝓕 P) :
    ‖mk X hX‖ₑ = ⨆ t, eLpNorm (X t) 2 P := by
  rw [eNorm_def, iSup_congr fun t ↦ eLpNorm_congr_ae ((coeFn_mk X hX).ae_eq_eval t)]

/-- The norm of the class of `X` in `ℳ²(E)` is `sup_t ‖X_t‖_{L²}`, as a real number. -/
theorem norm_mk {X : ι → Ω → E} (hX : IsAESquareIntegrable X 𝓕 P) :
    ‖mk X hX‖ = (⨆ t, eLpNorm (X t) 2 P).toReal := by
  rw [← toReal_eNorm, eNorm_mk]

theorem eLpNorm_apply_le (X : SquareIntegrable E P 𝓕) (t : ι) : eLpNorm (X t) 2 P ≤ ‖X‖ₑ :=
  X.eNorm_def ▸ le_iSup (fun t ↦ eLpNorm (X t) 2 P) t

/-- `ℳ²(E)` is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (SquareIntegrable E P 𝓕) where
  norm_smul_le c X := by
    rw [← toReal_eNorm, ← toReal_eNorm c, ← toReal_eNorm X, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) ?_
    rw [eNorm_def, iSup_congr fun t ↦ eLpNorm_congr_ae ((coeFn_smul c X).ae_eq_eval t)]
    exact iSup_le fun t ↦ eLpNorm_const_smul_le.trans (mul_le_mul_right (X.eLpNorm_apply_le t) _)

/-- The `L²` seminorm of the value at time `t` tends to the norm in `ℳ²(E)` as `t → ∞`. -/
theorem tendsto_eLpNorm (X : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ eLpNorm (X t) 2 P) atTop (𝓝 ‖X‖ₑ) :=
  X.eNorm_def ▸ tendsto_atTop_iSup (X.isSquareIntegrable.martingale.eLpNorm_monotone one_le_two)

/-- When the index has a last time, the norm in `ℳ²(E)` is the `L²` norm of the last value. -/
theorem eNorm_eq_eLpNorm_top [OrderTop ι] (X : SquareIntegrable E P 𝓕) :
    ‖X‖ₑ = eLpNorm (X ⊤) 2 P :=
  X.eNorm_def.trans <| le_antisymm
    (iSup_le fun _ ↦ X.isSquareIntegrable.martingale.eLpNorm_monotone one_le_two le_top)
    (le_iSup (fun t ↦ eLpNorm (X t) 2 P) ⊤)

/-- **Doob's `L²` inequality** in `ℳ²(E)`, for a finite measure: `‖sup_t ‖X_t‖‖_{L²} ≤ 2 ‖X‖`. -/
theorem eLpNorm_iSup_eNorm_le [IsFiniteMeasure P] (X : SquareIntegrable E P 𝓕) :
    eLpNorm (fun ω ↦ ⨆ t, ‖X t ω‖ₑ) 2 P ≤ 2 * ‖X‖ₑ := by
  have h2 : (2 : ℝ≥0∞) / (2 - 1) = 2 := by
    rw [ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top one_add_one_eq_two.symm, div_one]
  simpa only [h2, eNorm_def] using X.isSquareIntegrable.martingale.eLpNorm_iSup_eNorm_le_iSup
    (ae_of_all _ fun ω ↦ (X.isSquareIntegrable.isCadlag ω).isRightContinuous)
    ENNReal.one_lt_two ENNReal.ofNat_ne_top

/-- **Doob's `L²` inequality strictly before a random time.** If a process `M` almost surely
coincides with a square-integrable martingale `X` strictly before a random time `τ`, then
`E sup_{t < τ} ‖M_t‖² ≤ 4 ‖X‖²`. -/
theorem lintegral_iSup_lt_le [IsFiniteMeasure P] {M : ι → Ω → E} {τ : Ω → WithTop ι}
    (X : SquareIntegrable E P 𝓕) (hM : ∀ᵐ ω ∂P, ∀ t : ι, t < τ ω → M t ω = X t ω) :
    ∫⁻ ω, ⨆ (t : ι) (_ : t < τ ω), ‖M t ω‖ₑ ^ 2 ∂P ≤ 4 * ‖X‖ₑ ^ 2 := by
  calc ∫⁻ ω, ⨆ (t : ι) (_ : t < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hM] with ω hω
        refine iSup₂_le fun t ht ↦ ?_
        rw [hω t ht]
        gcongr
        exact le_iSup (‖X · ω‖ₑ) t
    _ ≤ 4 * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P := X.isSquareIntegrable.lintegral_iSup_eNorm_sq_le
    _ ≤ 4 * ‖X‖ₑ ^ 2 := by
        gcongr
        refine iSup_le fun t ↦ ?_
        rw [← eLpNorm_two_sq_eq_lintegral (X.isSquareIntegrable.memLp_two t).aestronglyMeasurable]
        gcongr
        exact X.eLpNorm_apply_le t

/-! ### The value at a fixed time -/

variable (E P 𝓕) in
/-- The value at time `t`, as a continuous linear map of norm at most `1` from `ℳ²(E)` to
`L²(P; E)`. -/
def evalL2 (t : ι) : SquareIntegrable E P 𝓕 →L[ℝ] Lp E 2 P :=
  LinearMap.mkContinuous
    { toFun X := (X.isSquareIntegrable.memLp_two t).toLp (X t)
      map_add' X Y := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact (coeFn_add X Y).ae_eq_eval t
      map_smul' c X := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact (coeFn_smul c X).ae_eq_eval t }
    1 fun X ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, ← toReal_eNorm]
      exact ENNReal.toReal_mono eNorm_ne_top (X.eLpNorm_apply_le t)

/-- The value at time `t` is the class in `L²(P; E)` of the representative at time `t`. -/
theorem evalL2_eq_toLp (t : ι) (X : SquareIntegrable E P 𝓕) :
    evalL2 E P 𝓕 t X = (X.isSquareIntegrable.memLp_two t).toLp (X t) := by
  rw [evalL2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

theorem coeFn_evalL2 (t : ι) (X : SquareIntegrable E P 𝓕) : evalL2 E P 𝓕 t X =ᵐ[P] X t :=
  evalL2_eq_toLp t X ▸ (X.isSquareIntegrable.memLp_two t).coeFn_toLp

@[simp]
theorem evalL2_mk (t : ι) {X : ι → Ω → E} (hX : IsAESquareIntegrable X 𝓕 P) :
    evalL2 E P 𝓕 t (mk X hX) = (hX.memLp_two t).toLp (X t) :=
  Lp.ext <| (coeFn_evalL2 t _).trans <|
    ((coeFn_mk X hX).ae_eq_eval t).trans (hX.memLp_two t).coeFn_toLp.symm

theorem eNorm_evalL2 (t : ι) (X : SquareIntegrable E P 𝓕) :
    ‖evalL2 E P 𝓕 t X‖ₑ = eLpNorm (X t) 2 P := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_evalL2 t X)]

theorem norm_evalL2_apply_le (t : ι) (X : SquareIntegrable E P 𝓕) : ‖evalL2 E P 𝓕 t X‖ ≤ ‖X‖ :=
  eNorm_le_iff_norm_le.1 (eNorm_evalL2 t X ▸ X.eLpNorm_apply_le t)

theorem norm_evalL2_le (t : ι) : ‖evalL2 E P 𝓕 t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by
    simpa using norm_evalL2_apply_le t X

/-- The norm in `ℳ²(E)` is at most `C` iff the norms in `L²(P; E)` of the values are all at most
`C`. -/
theorem norm_le_iff {X : SquareIntegrable E P 𝓕} {C : ℝ} (hC : 0 ≤ C) :
    ‖X‖ ≤ C ↔ ∀ t, ‖evalL2 E P 𝓕 t X‖ ≤ C := by
  refine ⟨fun h t ↦ (norm_evalL2_apply_le t X).trans h, fun h ↦ ?_⟩
  rw [norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hC (iSup_le fun t ↦ ?_)
  rw [← eNorm_evalL2, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h t)

/-- An element of `ℳ²(E)` is determined by its values at all times in `L²(P; E)`. -/
theorem ext_evalL2 {X Y : SquareIntegrable E P 𝓕}
    (h : ∀ t, evalL2 E P 𝓕 t X = evalL2 E P 𝓕 t Y) : X = Y := by
  rw [← sub_eq_zero, ← norm_le_zero_iff, norm_le_iff le_rfl]
  simp [h]

/-- The norm of the value at time `t` in `L²(P; E)` tends to the norm in `ℳ²(E)` as `t → ∞`. -/
theorem tendsto_norm_evalL2 (X : SquareIntegrable E P 𝓕) :
    Tendsto (fun t ↦ ‖evalL2 E P 𝓕 t X‖) atTop (𝓝 ‖X‖) := by
  simpa only [Function.comp_def, ← eNorm_evalL2, toReal_eNorm] using
    (ENNReal.tendsto_toReal eNorm_ne_top).comp X.tendsto_eLpNorm

/-- When the index has a last time, the last value determines the norm in `ℳ²(E)`: the value at
the last time is a linear isometry. -/
@[simp]
theorem norm_evalL2_top [OrderTop ι] (X : SquareIntegrable E P 𝓕) :
    ‖evalL2 E P 𝓕 ⊤ X‖ = ‖X‖ := by
  rw [← toReal_eNorm, eNorm_evalL2, ← eNorm_eq_eLpNorm_top, toReal_eNorm]

/-- The second moment over an event of an increment of `X` is a continuous function of
`X ∈ ℳ²(E)`. -/
theorem continuous_setLIntegral_eNorm_sub_sq (s t : ι) (A : Set Ω) :
    Continuous fun X : SquareIntegrable E P 𝓕 ↦ ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P := by
  have h (X : SquareIntegrable E P 𝓕) : ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω in A, ‖(evalL2 E P 𝓕 t X - evalL2 E P 𝓕 s X : Lp E 2 P) ω‖ₑ ^ 2 ∂P := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Lp.coeFn_sub (evalL2 E P 𝓕 t X) (evalL2 E P 𝓕 s X), coeFn_evalL2 t X,
      coeFn_evalL2 s X] with ω h ht hs
    rw [h, Pi.sub_apply, ht, hs]
  simp_rw [h]
  exact (Lp.continuous_setLIntegral_eNorm_sq A).comp (by fun_prop)

end SquareIntegrable

end TauCeti

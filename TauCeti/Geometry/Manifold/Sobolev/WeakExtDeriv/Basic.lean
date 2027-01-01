/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.Orientation.Chart.Source
public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
public import TauCeti.Geometry.Manifold.Sobolev.WeakExtDeriv.Pairing
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.Measure.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Weak exterior derivatives of forms on a manifold

Let `M` be a manifold without boundary, possibly nonorientable, and let `α` and `β` be locally
integrable forms on `M` of degrees `k` and `k + 1` with values in a normed space `F`. The predicate
`TauCeti.HasWeakMExtDeriv I α β` says that `β` is a weak exterior derivative of `α`: for every open
subset `U` of `M`, every orientation of `U`, every smooth compactly supported real form `φ` on `U`
of the complementary degree, and every continuous linear functional `L` of the coefficients,

`∫_U (L ∘ β) ∧ φ = (-1) ^ (k + 1) ∫_U (L ∘ α) ∧ dφ`.

Open subsets are used because `M` itself may have no orientation. The integral
`TauCeti.integralTopForm` is defined for real top-degree forms. For a Banach space `F` the
functionals `L` express the identity of the corresponding `F`-valued integrals: their coefficients
are integrable because `α` and `β` are locally integrable, so a continuous linear functional passes
under the integral, and the functionals separate the points of `F`. The coordinate form of the
definition, below, is an identity of integrals in `F` itself. It is stated for complete `F`, since
for incomplete `F` the Bochner integral is zero by convention; accordingly
`TauCeti.HasWeakExtDerivFormOn` includes the completeness of `F`.

When `k` is at least the dimension of `M`, no complementary degree exists and there is no test form.
The identity is then no condition, and `β` is zero, as a form of degree above the dimension.

## Main results

The results are for a Hausdorff, σ-compact smooth manifold `M` without boundary, with two
exceptions. The zero form, multiplication by constants, linear maps of the coefficients,
scalarization, `TauCeti.HasWeakMExtDeriv.hasWeakMExtDeriv_deriv_zero` and the case of degrees at
least the dimension hold on manifolds that need not be Hausdorff or σ-compact and may have a
boundary. Uniqueness, `TauCeti.HasWeakMExtDeriv.ae_eq_zero` and the passage from `M` to charts do
not need σ-compactness.

* `TauCeti.hasWeakMExtDeriv_iff_forall_chart`: for `F` complete, `β` is a weak exterior derivative
  of `α` exactly when, in every preferred chart, the coordinate expression of `β` is a weak exterior
  derivative of that of `α` (`TauCeti.HasWeakExtDerivFormOn`);
  `TauCeti.HasWeakMExtDeriv.hasWeakExtDerivFormOn_inChartAt` is the forward direction.
* `TauCeti.hasWeakMExtDeriv_iff_of_oriented_cover`: it suffices to test on one family of oriented
  open sets covering `M`; `TauCeti.hasWeakMExtDeriv_iff_forall_chartSource`: for example on the
  sources of the preferred charts, with their model orientation; and
  `TauCeti.hasWeakMExtDeriv_iff_isWeakExtDerivAgainst`: on an oriented manifold it suffices to test
  on `M` itself.
* `TauCeti.HasWeakMExtDeriv.ae_eq`: a weak exterior derivative is unique almost everywhere.
* `TauCeti.HasWeakMExtDeriv.hasWeakMExtDeriv_deriv_zero`, `TauCeti.HasWeakMExtDeriv.ae_eq_zero`:
  the weak exterior derivative squares to zero.
* `TauCeti.IsSmoothForm.hasWeakMExtDeriv_mextDeriv`: the exterior derivative of a `C¹` form is a
  weak exterior derivative.
* `TauCeti.hasWeakMExtDeriv_iff_forall_dual`: the identity can be checked on the real components.
* `TauCeti.HasWeakMExtDeriv.mpullback_subtype_val`: restriction to an open subset;
  `TauCeti.hasWeakMExtDeriv_iff_of_iSup_eq_top`: locality for open covers.
* `TauCeti.hasWeakMExtDeriv_ofFunction_iff`: in degree zero and for `F` complete, a weak exterior
  derivative of a function is a weak differential; `TauCeti.exists_hasWeakMExtDeriv_ofFunction_iff`:
  for `F` complete, one exists exactly when the function is in `W^{1,1}_loc`.
* `TauCeti.hasWeakMExtDeriv_iff_memLpLocForm_of_finrank_le`: in degrees at least the dimension,
  every locally integrable form has weak exterior derivative zero.

## References

* S. Heikkilä, P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds are
  Euclidean*, arXiv:2302.11440v2, §3, for weak exterior derivatives on a manifold by pairing with
  test forms.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

/-! ### The definition -/

variable [MeasureSpace E] {α α' : RoughForm I M F k} {β β' : RoughForm I M F (k + 1)}

variable (I) in
/-- `HasWeakMExtDeriv I α β` says that the `(k + 1)`-form `β` on the manifold `M` is a **weak
exterior derivative** of the `k`-form `α`: both forms are locally integrable and, for every open
subset `U` of `M` with an orientation `o`, every smooth compactly supported real `l`-form `φ` on
`U`, where `k + l + 1` is the dimension of `M`, and every continuous linear functional `L` of the
coefficients,

`∫_U (L ∘ β) ∧ φ = (-1) ^ (k + 1) ∫_U (L ∘ α) ∧ dφ`.

For `k` at least the dimension there is no such `l`. The definition is meant for manifolds without
boundary: at boundary points the test forms `φ` would not vanish. -/
def HasWeakMExtDeriv [IsManifold I 1 M] (α : RoughForm I M F k) (β : RoughForm I M F (k + 1)) :
    Prop :=
  MemLpLocForm I 1 α ∧ MemLpLocForm I 1 β ∧
    ∀ (L : F →L[ℝ] ℝ) (U : Opens M) (l : ℕ) (o : Manifold.Orientation I U (Fin (k + (l + 1)))),
      IsWeakExtDerivAgainst o (mpullback I I (Subtype.val : U → M) (RoughForm.mapCoeff L α))
        (mpullback I I (Subtype.val : U → M) (RoughForm.mapCoeff L β))

/-- Unfolding characterization of `HasWeakMExtDeriv`. -/
theorem hasWeakMExtDeriv_iff [IsManifold I 1 M] :
    HasWeakMExtDeriv I α β ↔ MemLpLocForm I 1 α ∧ MemLpLocForm I 1 β ∧
      ∀ (L : F →L[ℝ] ℝ) (U : Opens M) (l : ℕ) (o : Manifold.Orientation I U (Fin (k + (l + 1)))),
        IsWeakExtDerivAgainst o (mpullback I I (Subtype.val : U → M) (RoughForm.mapCoeff L α))
          (mpullback I I (Subtype.val : U → M) (RoughForm.mapCoeff L β)) :=
  Iff.rfl

namespace HasWeakMExtDeriv

variable [IsManifold I 1 M]

/-- A form with a weak exterior derivative is locally integrable. -/
theorem memLpLocForm (h : HasWeakMExtDeriv I α β) : MemLpLocForm I 1 α := h.1

/-- A weak exterior derivative is locally integrable. -/
theorem memLpLocForm_deriv (h : HasWeakMExtDeriv I α β) : MemLpLocForm I 1 β := h.2.1

/-- The integration-by-parts identity defining a weak exterior derivative, on an oriented open
subset and for one real component of the forms. -/
theorem isWeakExtDerivAgainst (h : HasWeakMExtDeriv I α β) (L : F →L[ℝ] ℝ) (U : Opens M) {l : ℕ}
    (o : Manifold.Orientation I U (Fin (k + (l + 1)))) :
    IsWeakExtDerivAgainst o (mpullback I I (Subtype.val : U → M) (RoughForm.mapCoeff L α))
      (mpullback I I (Subtype.val : U → M) (RoughForm.mapCoeff L β)) := h.2.2 L U l o

/-- A continuous linear map `T` of the coefficients carries a weak exterior derivative of `α` to a
weak exterior derivative of `T ∘ α`. -/
theorem mapCoeff (h : HasWeakMExtDeriv I α β) (T : F →L[ℝ] G) :
    HasWeakMExtDeriv I (RoughForm.mapCoeff T α) (RoughForm.mapCoeff T β) :=
  ⟨h.memLpLocForm.mapCoeff T, h.memLpLocForm_deriv.mapCoeff T, fun L U _ o ↦ by
    simpa only [RoughForm.mapCoeff_mapCoeff] using h.isWeakExtDerivAgainst (L.comp T) U o⟩

/-- Multiplying a form and its weak exterior derivative by a constant scalar `c`, which need not be
real. -/
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (h : HasWeakMExtDeriv I α β) (c : 𝕜) : HasWeakMExtDeriv I (c • α) (c • β) := by
  have hc {m : ℕ} (θ : RoughForm I M F m) :
      c • θ = RoughForm.mapCoeff (c • ContinuousLinearMap.id ℝ F) θ := by
    ext x v
    simp
  rw [hc, hc]
  exact h.mapCoeff _

/-- The negative of a weak exterior derivative of `α` is one of `-α`. -/
theorem neg (h : HasWeakMExtDeriv I α β) : HasWeakMExtDeriv I (-α) (-β) := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℝ)

end HasWeakMExtDeriv

omit [FiniteDimensional ℝ E] [MeasureSpace E] in
/-- The zero form restricts to zero on an open subset. -/
private theorem mpullback_subtype_val_zero (U : Opens M) {m : ℕ} :
    mpullback I I (Subtype.val : U → M) (0 : RoughForm I M ℝ m) = 0 :=
  funext fun _ ↦ mpullback_apply_eq_zero rfl

/-- The zero form has weak exterior derivative zero. -/
@[simp]
theorem hasWeakMExtDeriv_zero [IsManifold I 1 M] :
    HasWeakMExtDeriv I (0 : RoughForm I M F k) 0 :=
  ⟨memLpLocForm_zero, memLpLocForm_zero, fun L U _ o ↦ by
    simpa only [RoughForm.mapCoeff_zero, mpullback_subtype_val_zero] using
      isWeakExtDerivAgainst_zero o⟩

/-- **A weak exterior derivative is weakly closed**: if `β` is a weak exterior derivative of `α`,
then `0` is a weak exterior derivative of `β`. -/
theorem HasWeakMExtDeriv.hasWeakMExtDeriv_deriv_zero [IsManifold I ∞ M]
    (h : HasWeakMExtDeriv I α β) : HasWeakMExtDeriv I β 0 :=
  ⟨h.memLpLocForm_deriv, memLpLocForm_zero, fun L U _ _ ↦ by
    simpa only [RoughForm.mapCoeff_zero, mpullback_subtype_val_zero] using
      (h.isWeakExtDerivAgainst L U _).isWeakExtDerivAgainst_deriv_zero⟩

/-- In degrees at least the dimension, every locally integrable form has a weak exterior derivative,
and it is the zero form, the only form of its degree. -/
theorem hasWeakMExtDeriv_iff_memLpLocForm_of_finrank_le [IsManifold I 1 M]
    (hk : Module.finrank ℝ E ≤ k) : HasWeakMExtDeriv I α β ↔ MemLpLocForm I 1 α := by
  -- The tangent space at `x` is the model space `E`.
  have hβ : β = 0 := funext fun x ↦
    ContinuousAlternatingMap.eq_zero_of_finrank_lt (show E [⋀^Fin (k + 1)]→L[ℝ] F from β x)
      (by simpa using Nat.lt_succ_of_le hk)
  rw [hβ]
  -- No open subset has an orientation indexed by more vectors than the dimension.
  refine ⟨fun h ↦ h.memLpLocForm, fun h ↦ ⟨h, memLpLocForm_zero, fun _ _ l o ↦ ?_⟩⟩
  have := o.card_eq
  rw [Fintype.card_fin] at this
  omega

/-- **Scalarization.** For locally integrable forms, `β` is a weak exterior derivative of `α`
exactly when, for every continuous linear functional `L` of the coefficients, the real form `L ∘ β`
is a weak exterior derivative of `L ∘ α`. -/
theorem hasWeakMExtDeriv_iff_forall_dual [IsManifold I 1 M] (hα : MemLpLocForm I 1 α)
    (hβ : MemLpLocForm I 1 β) :
    HasWeakMExtDeriv I α β ↔ ∀ L : F →L[ℝ] ℝ,
      HasWeakMExtDeriv I (RoughForm.mapCoeff L α) (RoughForm.mapCoeff L β) :=
  ⟨fun h L ↦ h.mapCoeff L, fun h ↦ ⟨hα, hβ, fun L U _ o ↦ by
    simpa only [RoughForm.mapCoeff_id] using
      (h L).isWeakExtDerivAgainst (ContinuousLinearMap.id ℝ ℝ) U o⟩⟩

/-! ### The coordinate characterization -/

section Chart

variable [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] in
/-- Near a point of an open subset `U`, a weak exterior derivative can be read either from the forms
or from their restrictions to `U`: the coordinate expressions agree on the chart target of `U`. -/
private theorem hasWeakExtDerivFormOn_restrict_iff [IsManifold I 1 M] {U : Opens M} (x : U)
    {Ω : Opens E} (hΩ : (Ω : Set E) ⊆ (extChartAt I x).target) :
    HasWeakExtDerivFormOn volume Ω ((mpullback I I (Subtype.val : U → M) α).inChartAt x)
        ((mpullback I I (Subtype.val : U → M) β).inChartAt x) ↔
      HasWeakExtDerivFormOn volume Ω (α.inChartAt (x : M)) (β.inChartAt (x : M)) := by
  have hae {m : ℕ} (θ : RoughForm I M F m) :
      (mpullback I I (Subtype.val : U → M) θ).inChartAt x =ᵐ[volume.restrict (Ω : Set E)]
        θ.inChartAt (x : M) :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).2 (.of_forall fun _ hz ↦
      RoughForm.inChartAt_mpullback_subtype_val θ x (hΩ hz))
  exact ⟨fun h ↦ (h.congr_ae (hae α)).congr_ae_deriv (hae β),
    fun h ↦ (h.congr_ae (hae α).symm).congr_ae_deriv (hae β).symm⟩

variable [IsManifold I ∞ M] [T2Space M]

/-- The testing identity on an oriented open subset `U`, for real forms, gives the coordinate
identity on the chart targets of `U`. -/
private theorem hasWeakExtDerivFormOn_of_isWeakExtDerivAgainst {α : RoughForm I M ℝ k}
    {β : RoughForm I M ℝ (k + 1)} (hα : MemLpLocForm I 1 α) (hβ : MemLpLocForm I 1 β)
    {U : Opens M} {l : ℕ} {o : Manifold.Orientation I U (Fin (k + (l + 1)))}
    (h : IsWeakExtDerivAgainst o (mpullback I I (Subtype.val : U → M) α)
      (mpullback I I (Subtype.val : U → M) β)) (x : U) :
    HasWeakExtDerivFormOn volume (extChartTargetOpens I x)
      (α.inChartAt (x : M)) (β.inChartAt (x : M)) :=
  (hasWeakExtDerivFormOn_restrict_iff x (coe_extChartTargetOpens x).subset).1
    (h.hasWeakExtDerivFormOn_inChartAt (hα.mpullback_subtype_val U) (hβ.mpullback_subtype_val U) x)

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [IsManifold I ∞ M]
  [T2Space M] in
/-- In degrees at least the dimension, a locally integrable form has weak exterior derivative zero
in every chart. -/
private theorem hasWeakExtDerivFormOn_inChartAt_of_finrank_le [CompleteSpace F]
    (hk : Module.finrank ℝ E ≤ k) (hα : MemLpLocForm I 1 α) (c : M) :
    HasWeakExtDerivFormOn volume (extChartTargetOpens I c)
      (α.inChartAt c) (β.inChartAt c) := by
  have hβ : β.inChartAt c = 0 := funext fun z ↦
    ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hk)
  rw [hβ]
  exact LocallyIntegrableOn.hasWeakExtDerivFormOn_zero_of_finrank_le
    (by simpa only [coe_extChartTargetOpens] using memLpLocForm_one_iff.1 hα c) hk

/-- A weak exterior derivative of real forms is one in every preferred chart. -/
private theorem hasWeakExtDerivFormOn_inChartAt_of_real {α : RoughForm I M ℝ k}
    {β : RoughForm I M ℝ (k + 1)} (h : HasWeakMExtDeriv I α β) (c : M) :
    HasWeakExtDerivFormOn volume (extChartTargetOpens I c) (α.inChartAt c) (β.inChartAt c) := by
  rcases le_or_gt (Module.finrank ℝ E) k with hk | hk
  · exact hasWeakExtDerivFormOn_inChartAt_of_finrank_le hk h.memLpLocForm c
  -- Below the dimension, use the chart source with an orientation.
  obtain ⟨l, hl⟩ : ∃ l, Module.finrank ℝ E = k + (l + 1) :=
    ⟨Module.finrank ℝ E - k - 1, by omega⟩
  let U : Opens M := chartSourceOpens H c
  obtain ⟨o⟩ := Manifold.Orientation.nonempty_orientation_chartSourceOpens (I := I)
    (ι := Fin (k + (l + 1))) (by simp [hl]) c
  let x : U := ⟨c, mem_chartSourceOpens.2 (mem_chart_source H c)⟩
  have htarget : extChartTargetOpens I c ≤ extChartTargetOpens I x := fun z hz ↦ by
    rw [mem_extChartTargetOpens] at hz ⊢
    rw [U.extChartAt_target_eq]
    exact ⟨hz, mem_chartSourceOpens.2 (extChartAt_symm_mem_chart_source hz)⟩
  have ho := h.isWeakExtDerivAgainst (ContinuousLinearMap.id ℝ ℝ) U o
  simp only [RoughForm.mapCoeff_id] at ho
  exact (hasWeakExtDerivFormOn_of_isWeakExtDerivAgainst h.memLpLocForm h.memLpLocForm_deriv ho
    x).mono htarget

/-- **From the manifold to charts.** For forms with values in a Banach space, if `β` is a weak
exterior derivative of `α`, then in every preferred chart the coordinate expression of `β` is a weak
exterior derivative of that of `α`. No countability of `M` is needed; the converse, for σ-compact
`M`, is part of `hasWeakMExtDeriv_iff_forall_chart`. -/
theorem HasWeakMExtDeriv.hasWeakExtDerivFormOn_inChartAt [CompleteSpace F]
    (h : HasWeakMExtDeriv I α β) (c : M) :
    HasWeakExtDerivFormOn volume (extChartTargetOpens I c) (α.inChartAt c) (β.inChartAt c) := by
  refine (hasWeakExtDerivFormOn_iff_forall_dual
    (by simpa only [coe_extChartTargetOpens] using memLpLocForm_one_iff.1 h.memLpLocForm c)
    (by simpa only [coe_extChartTargetOpens] using
      memLpLocForm_one_iff.1 h.memLpLocForm_deriv c)).2 fun L ↦ ?_
  simpa only [RoughForm.inChartAt_mapCoeff] using
    hasWeakExtDerivFormOn_inChartAt_of_real (h.mapCoeff L) c

variable [SigmaCompactSpace M]

/-- The coordinate identity near each point, for the real components of the forms, gives a weak
exterior derivative. -/
private theorem hasWeakMExtDeriv_of_forall_exists_dual (hα : MemLpLocForm I 1 α)
    (hβ : MemLpLocForm I 1 β)
    (h : ∀ (L : F →L[ℝ] ℝ) (y : M), ∃ Ω : Opens E, extChartAt I y y ∈ Ω ∧
      HasWeakExtDerivFormOn volume Ω
        ((RoughForm.mapCoeff L α).inChartAt y) ((RoughForm.mapCoeff L β).inChartAt y)) :
    HasWeakMExtDeriv I α β := by
  refine ⟨hα, hβ, fun L U l o ↦ ?_⟩
  have := Manifold.sigmaCompactSpace_opens I U
  refine isWeakExtDerivAgainst_of_forall_exists (fun y ↦ ?_) o
  obtain ⟨Ω, hyΩ, hΩ⟩ := h L y
  refine ⟨Ω ⊓ extChartTargetOpens I y,
    ⟨by rwa [U.extChartAt_apply], mem_extChartTargetOpens.2 (mem_extChartAt_target y)⟩, ?_⟩
  exact (hasWeakExtDerivFormOn_restrict_iff y
    (inter_subset_right.trans (coe_extChartTargetOpens y).subset)).2 (hΩ.mono inf_le_left)

/-- **The coordinate identity near each point suffices.** Locally integrable forms `α` and `β` such
that each point `y` has a neighbourhood on which the coordinate expression of `β` in the chart at
`y` is a weak exterior derivative of that of `α` satisfy `HasWeakMExtDeriv I α β`. -/
theorem hasWeakMExtDeriv_of_forall_exists (hα : MemLpLocForm I 1 α) (hβ : MemLpLocForm I 1 β)
    (h : ∀ y : M, ∃ Ω : Opens E, extChartAt I y y ∈ Ω ∧
      HasWeakExtDerivFormOn volume Ω (α.inChartAt y) (β.inChartAt y)) :
    HasWeakMExtDeriv I α β :=
  hasWeakMExtDeriv_of_forall_exists_dual hα hβ fun L y ↦ by
    obtain ⟨Ω, hyΩ, hd⟩ := h y
    rw [RoughForm.inChartAt_mapCoeff, RoughForm.inChartAt_mapCoeff]
    exact ⟨Ω, hyΩ, hd.clm_comp L⟩

/-- The coordinate characterization, for the real components of the forms. -/
private theorem hasWeakMExtDeriv_iff_forall_dual_chart :
    HasWeakMExtDeriv I α β ↔ MemLpLocForm I 1 α ∧ MemLpLocForm I 1 β ∧ ∀ (L : F →L[ℝ] ℝ) (c : M),
      HasWeakExtDerivFormOn volume (extChartTargetOpens I c)
        ((RoughForm.mapCoeff L α).inChartAt c) ((RoughForm.mapCoeff L β).inChartAt c) :=
  ⟨fun h ↦ ⟨h.memLpLocForm, h.memLpLocForm_deriv, fun L c ↦
    (h.mapCoeff L).hasWeakExtDerivFormOn_inChartAt c⟩, fun h ↦
    hasWeakMExtDeriv_of_forall_exists_dual h.1 h.2.1 fun L y ↦
      ⟨_, mem_extChartTargetOpens.2 (mem_extChartAt_target y), h.2.2 L y⟩⟩

/-- **Weak exterior derivatives in charts.** For forms with values in a Banach space, `β` is a weak
exterior derivative of `α` exactly when, in every preferred chart, the coordinate expression of `β`
is a weak exterior derivative of the coordinate expression of `α` on the chart target. -/
theorem hasWeakMExtDeriv_iff_forall_chart [CompleteSpace F] :
    HasWeakMExtDeriv I α β ↔ ∀ c : M,
      HasWeakExtDerivFormOn volume (extChartTargetOpens I c)
        (α.inChartAt c) (β.inChartAt c) :=
  ⟨fun h c ↦ h.hasWeakExtDerivFormOn_inChartAt c, fun h ↦ hasWeakMExtDeriv_of_forall_exists
    (memLpLocForm_one_iff.2 fun c ↦ by
      simpa only [coe_extChartTargetOpens] using (h c).locallyIntegrableOn)
    (memLpLocForm_one_iff.2 fun c ↦ by
      simpa only [coe_extChartTargetOpens] using (h c).locallyIntegrableOn_deriv)
    fun y ↦ ⟨_, mem_extChartTargetOpens.2 (mem_extChartAt_target y), h y⟩⟩

/-! ### Testing on an oriented cover -/

/-- **One oriented cover suffices.** Let `U i` be open sets covering `M`, with orientations `o i`.
Then `β` is a weak exterior derivative of `α` exactly when both forms are locally integrable and the
testing identity holds on each `U i`, for each real component of the forms. The sources of the
preferred charts are such a cover: `hasWeakMExtDeriv_iff_forall_chartSource`. -/
theorem hasWeakMExtDeriv_iff_of_oriented_cover {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤)
    {l : ℕ} (o : ∀ i, Manifold.Orientation I (U i) (Fin (k + (l + 1)))) :
    HasWeakMExtDeriv I α β ↔ MemLpLocForm I 1 α ∧ MemLpLocForm I 1 β ∧ ∀ (i : ι) (L : F →L[ℝ] ℝ),
      IsWeakExtDerivAgainst (o i)
        (mpullback I I (Subtype.val : U i → M) (RoughForm.mapCoeff L α))
        (mpullback I I (Subtype.val : U i → M) (RoughForm.mapCoeff L β)) := by
  refine ⟨fun h ↦ ⟨h.memLpLocForm, h.memLpLocForm_deriv, fun i L ↦
    h.isWeakExtDerivAgainst L (U i) (o i)⟩, fun h ↦
    hasWeakMExtDeriv_of_forall_exists_dual h.1 h.2.1 fun L y ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.symm ▸ Opens.mem_top y : y ∈ iSup U)
  refine ⟨_, ?_,
    hasWeakExtDerivFormOn_of_isWeakExtDerivAgainst (h.1.mapCoeff L) (h.2.1.mapCoeff L)
      (h.2.2 i L) ⟨y, hi⟩⟩
  have := mem_extChartAt_target (I := I) (⟨y, hi⟩ : U i)
  rw [(U i).extChartAt_apply] at this
  exact mem_extChartTargetOpens.2 this

/-- **Testing on chart sources.** Let `o` be an orientation of the model vector space. Then `β` is a
weak exterior derivative of `α` exactly when both forms are locally integrable and the testing
identity holds on the source of every preferred chart, with its model orientation, for each real
component of the forms. -/
theorem hasWeakMExtDeriv_iff_forall_chartSource {l : ℕ}
    (o : _root_.Orientation ℝ E (Fin (k + (l + 1))))
    (ho : Fintype.card (Fin (k + (l + 1))) = Module.finrank ℝ E) :
    HasWeakMExtDeriv I α β ↔ MemLpLocForm I 1 α ∧ MemLpLocForm I 1 β ∧ ∀ (c : M) (L : F →L[ℝ] ℝ),
      IsWeakExtDerivAgainst (Manifold.Orientation.modelChartSource I o ho c)
        (mpullback I I (Subtype.val : chartSourceOpens H c → M) (RoughForm.mapCoeff L α))
        (mpullback I I (Subtype.val : chartSourceOpens H c → M) (RoughForm.mapCoeff L β)) :=
  hasWeakMExtDeriv_iff_of_oriented_cover (eq_top_iff.2 fun c _ ↦
    Opens.mem_iSup.2 ⟨c, mem_chartSourceOpens.2 (mem_chart_source H c)⟩) _

/-- **Oriented manifolds.** On an oriented manifold it suffices to test on the whole manifold. -/
theorem hasWeakMExtDeriv_iff_isWeakExtDerivAgainst {l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + (l + 1)))) :
    HasWeakMExtDeriv I α β ↔ MemLpLocForm I 1 α ∧ MemLpLocForm I 1 β ∧ ∀ L : F →L[ℝ] ℝ,
      IsWeakExtDerivAgainst o (RoughForm.mapCoeff L α) (RoughForm.mapCoeff L β) := by
  rw [hasWeakMExtDeriv_iff_forall_dual_chart]
  refine and_congr_right fun hα ↦ and_congr_right fun hβ ↦ forall_congr' fun L ↦
    ⟨fun h ↦ isWeakExtDerivAgainst_of_forall_exists
      (fun y ↦ ⟨_, mem_extChartTargetOpens.2 (mem_extChartAt_target y), h y⟩) o,
    fun h c ↦ h.hasWeakExtDerivFormOn_inChartAt (hα.mapCoeff L) (hβ.mapCoeff L) c⟩

/-- On an oriented manifold, for real forms: `β` is a weak exterior derivative of `α` exactly when
both are locally integrable and `∫_M β ∧ φ = (-1) ^ (k + 1) ∫_M α ∧ dφ` for all smooth compactly
supported forms `φ` of the complementary degree. -/
theorem hasWeakMExtDeriv_real_iff_isWeakExtDerivAgainst {α : RoughForm I M ℝ k}
    {β : RoughForm I M ℝ (k + 1)} {l : ℕ} (o : Manifold.Orientation I M (Fin (k + (l + 1)))) :
    HasWeakMExtDeriv I α β ↔ MemLpLocForm I 1 α ∧ MemLpLocForm I 1 β ∧
      IsWeakExtDerivAgainst o α β := by
  refine ⟨fun h ↦ ⟨h.memLpLocForm, h.memLpLocForm_deriv, ?_⟩, fun h ↦
    hasWeakMExtDeriv_of_forall_exists h.1 h.2.1 fun y ↦
      ⟨_, mem_extChartTargetOpens.2 (mem_extChartAt_target y),
        h.2.2.hasWeakExtDerivFormOn_inChartAt h.1 h.2.1 y⟩⟩
  simpa only [RoughForm.mapCoeff_id] using
    ((hasWeakMExtDeriv_iff_isWeakExtDerivAgainst o).1 h).2.2 (ContinuousLinearMap.id ℝ ℝ)

/-! ### Sums, changes on null sets and uniqueness -/

/-- Weak exterior derivatives add. -/
theorem HasWeakMExtDeriv.add (h : HasWeakMExtDeriv I α β) (h' : HasWeakMExtDeriv I α' β') :
    HasWeakMExtDeriv I (α + α') (β + β') := by
  rw [hasWeakMExtDeriv_iff_forall_dual_chart] at h h' ⊢
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun L c ↦ ?_⟩
  simp only [RoughForm.mapCoeff_add, RoughForm.inChartAt_add]
  exact (h.2.2 L c).add (h'.2.2 L c)

/-- Weak exterior derivatives commute with finite sums. -/
theorem HasWeakMExtDeriv.sum {ι : Type*} (s : Finset ι) {α : ι → RoughForm I M F k}
    {β : ι → RoughForm I M F (k + 1)} (h : ∀ i ∈ s, HasWeakMExtDeriv I (α i) (β i)) :
    HasWeakMExtDeriv I (∑ i ∈ s, α i) (∑ i ∈ s, β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hasWeakMExtDeriv_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Weak exterior derivatives subtract. -/
theorem HasWeakMExtDeriv.sub (h : HasWeakMExtDeriv I α β) (h' : HasWeakMExtDeriv I α' β') :
    HasWeakMExtDeriv I (α - α') (β - β') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

omit [T2Space M] [SigmaCompactSpace M] in
/-- Forms that agree off a null set have coordinate expressions, after composition with a linear map
of the coefficients, that agree almost everywhere. -/
private theorem inChartAt_mapCoeff_ae_eq {m : ℕ} {θ θ' : RoughForm I M F m}
    (hθ : ∀ᶠ x in Manifold.ae I M, θ x = θ' x) (L : F →L[ℝ] ℝ) (c : M) :
    (RoughForm.mapCoeff L θ).inChartAt c =ᵐ[volume.restrict (extChartTargetOpens I c)]
      (RoughForm.mapCoeff L θ').inChartAt c := by
  rw [coe_extChartTargetOpens]
  refine RoughForm.inChartAt_ae_eq (hθ.mono fun x hx ↦ ?_) c
  ext v
  rw [RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply, hx]

/-- Changing a form on a null set of `M` keeps its weak exterior derivatives. -/
theorem HasWeakMExtDeriv.congr_ae (h : HasWeakMExtDeriv I α β)
    (hα : ∀ᶠ x in Manifold.ae I M, α x = α' x) : HasWeakMExtDeriv I α' β := by
  rw [hasWeakMExtDeriv_iff_forall_dual_chart] at h ⊢
  exact ⟨h.1.congr_ae hα, h.2.1, fun L c ↦
    (h.2.2 L c).congr_ae (inChartAt_mapCoeff_ae_eq hα L c)⟩

/-- Changing a weak exterior derivative on a null set of `M` gives a weak exterior derivative. -/
theorem HasWeakMExtDeriv.congr_ae_deriv (h : HasWeakMExtDeriv I α β)
    (hβ : ∀ᶠ x in Manifold.ae I M, β x = β' x) : HasWeakMExtDeriv I α β' := by
  rw [hasWeakMExtDeriv_iff_forall_dual_chart] at h ⊢
  exact ⟨h.1, h.2.1.congr_ae hβ, fun L c ↦
    (h.2.2 L c).congr_ae_deriv (inChartAt_mapCoeff_ae_eq hβ L c)⟩

omit [SigmaCompactSpace M] in
/-- Uniqueness of weak exterior derivatives for forms with values in a Banach space. -/
private theorem HasWeakMExtDeriv.ae_eq_of_completeSpace [CompleteSpace F]
    (h : HasWeakMExtDeriv I α β) (h' : HasWeakMExtDeriv I α β') :
    ∀ᶠ x in Manifold.ae I M, β x = β' x := by
  refine (Manifold.ae_iff_of_isAddHaarMeasure volume).2 fun c ↦ ?_
  have hae := (h.hasWeakExtDerivFormOn_inChartAt c).ae_eq (h'.hasWeakExtDerivFormOn_inChartAt c)
  rw [coe_extChartTargetOpens, Filter.EventuallyEq,
    ae_restrict_iff' (measurableSet_extChartAt_target c)] at hae
  filter_upwards [hae] with z hz hzt
  have hs := (extChartAt I c).map_target hzt
  ext v
  rw [RoughForm.apply_eq_inChartAt_mvfderiv β hs, RoughForm.apply_eq_inChartAt_mvfderiv β' hs,
    (extChartAt I c).right_inv hzt, hz hzt]

omit [SigmaCompactSpace M] in
/-- **Uniqueness.** Two weak exterior derivatives of the same form agree almost everywhere on
`M`. -/
theorem HasWeakMExtDeriv.ae_eq (h : HasWeakMExtDeriv I α β) (h' : HasWeakMExtDeriv I α β') :
    ∀ᶠ x in Manifold.ae I M, β x = β' x := by
  -- Pass to the completion of the coefficients.
  let ι : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  refine ((h.mapCoeff ι).ae_eq_of_completeSpace (h'.mapCoeff ι)).mono fun x hx ↦ ?_
  ext v
  have hv := DFunLike.congr_fun hx v
  rw [RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply] at hv
  exact UniformSpace.Completion.coe_injective F hv

/-! ### The weak exterior derivative squares to zero -/

omit [SigmaCompactSpace M] in
/-- **The weak exterior derivative squares to zero**: a weak exterior derivative of a weak exterior
derivative vanishes almost everywhere on `M`. -/
theorem HasWeakMExtDeriv.ae_eq_zero {γ : RoughForm I M F (k + 1 + 1)}
    (h : HasWeakMExtDeriv I α β) (h' : HasWeakMExtDeriv I β γ) :
    ∀ᶠ x in Manifold.ae I M, γ x = 0 :=
  h'.ae_eq h.hasWeakMExtDeriv_deriv_zero

/-! ### Agreement with the exterior derivative -/

/-- **Agreement with the classical exterior derivative.** The exterior derivative of a `C¹` form is
a weak exterior derivative. -/
theorem IsSmoothForm.hasWeakMExtDeriv_mextDeriv (hα : IsSmoothForm I 1 α) :
    HasWeakMExtDeriv I α (mextDeriv α) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  refine hasWeakMExtDeriv_iff_forall_dual_chart.2
    ⟨hα.memLpLocForm, hα.continuous_mextDeriv.memLpLocForm, fun L c ↦ ?_⟩
  have hαL := hα.mapCoeff L
  have ht := isOpen_extChartAt_target (I := I) c
  have hd := hαL.contDiffOn_inChartAt_interior_target c
  rw [← mextDeriv_mapCoeff L hα]
  rw [ht.interior_eq, ← coe_extChartTargetOpens] at hd
  refine hd.hasWeakExtDerivFormOn_extDeriv.congr_ae_deriv
    ((ae_restrict_iff' (extChartTargetOpens I c).isOpen.measurableSet).2 (.of_forall fun z hz ↦ ?_))
  exact (hαL.inChartAt_mextDeriv_eq_extDeriv c
    (by rwa [ht.interior_eq, ← coe_extChartTargetOpens])).symm

/-- A weak exterior derivative of a `C¹` form agrees almost everywhere with its exterior
derivative. -/
theorem HasWeakMExtDeriv.ae_eq_mextDeriv (h : HasWeakMExtDeriv I α β)
    (hα : IsSmoothForm I 1 α) : ∀ᶠ x in Manifold.ae I M, β x = mextDeriv α x :=
  h.ae_eq hα.hasWeakMExtDeriv_mextDeriv

/-! ### Locality -/

/-- **Restriction.** A weak exterior derivative restricts to every open subset `U` of `M`. -/
theorem HasWeakMExtDeriv.mpullback_subtype_val (h : HasWeakMExtDeriv I α β) (U : Opens M) :
    HasWeakMExtDeriv I (mpullback I I (Subtype.val : U → M) α)
      (mpullback I I (Subtype.val : U → M) β) := by
  have := Manifold.sigmaCompactSpace_opens I U
  refine hasWeakMExtDeriv_iff_forall_dual_chart.2 ⟨h.memLpLocForm.mpullback_subtype_val _,
    h.memLpLocForm_deriv.mpullback_subtype_val _, fun L x ↦ ?_⟩
  rw [← mpullback_mapCoeff, ← mpullback_mapCoeff]
  exact (hasWeakExtDerivFormOn_restrict_iff x (coe_extChartTargetOpens x).subset).2
    (((hasWeakMExtDeriv_iff_forall_dual_chart.1 h).2.2 L x).mono fun z hz ↦
      mem_extChartTargetOpens.2 (U.extChartAt_target_subset x (mem_extChartTargetOpens.1 hz)))

/-- **Locality.** Let `U i` be open sets covering `M`. Then `β` is a weak exterior
derivative of `α` exactly when, on each `U i`, the restriction of `β` is a weak exterior derivative
of the restriction of `α`. -/
theorem hasWeakMExtDeriv_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    HasWeakMExtDeriv I α β ↔ ∀ i, HasWeakMExtDeriv I (mpullback I I (Subtype.val : U i → M) α)
      (mpullback I I (Subtype.val : U i → M) β) := by
  have (i : ι) := Manifold.sigmaCompactSpace_opens I (U i)
  refine ⟨fun h i ↦ h.mpullback_subtype_val (U i), fun h ↦ hasWeakMExtDeriv_of_forall_exists_dual
    ((memLpLocForm_iff_of_iSup_eq_top hU).2 fun i ↦ (h i).memLpLocForm)
    ((memLpLocForm_iff_of_iSup_eq_top hU).2 fun i ↦ (h i).memLpLocForm_deriv) fun L y ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.symm ▸ Opens.mem_top y : y ∈ iSup U)
  have hy := (hasWeakMExtDeriv_iff_forall_dual_chart.1 (h i)).2.2 L ⟨y, hi⟩
  rw [← mpullback_mapCoeff, ← mpullback_mapCoeff] at hy
  refine ⟨_, ?_, (hasWeakExtDerivFormOn_restrict_iff ⟨y, hi⟩ (coe_extChartTargetOpens _).subset).1
    hy⟩
  have := mem_extChartAt_target (I := I) (⟨y, hi⟩ : U i)
  rw [(U i).extChartAt_apply] at this
  exact mem_extChartTargetOpens.2 this

/-! ### Degree zero -/

/-- **Degree zero.** For a function `u` with values in a Banach space, read as a `0`-form, a
`1`-form `β` is a weak exterior derivative of `u` exactly when it is a weak differential of `u`. -/
theorem hasWeakMExtDeriv_ofFunction_iff [CompleteSpace F] {u : M → F} {β : RoughForm I M F 1} :
    HasWeakMExtDeriv I (RoughForm.ofFunction I u) β ↔ HasWeakMFDerivFun I u β.evalL := by
  rw [hasWeakMExtDeriv_iff_forall_chart, hasWeakMFDerivFun_iff_of_boundaryless]
  refine forall_congr' fun c ↦ ?_
  have hβ : β.inChartAt c = fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)
      (chartWeakMFDeriv I (chartAt H c) β.evalL z) := by
    funext z
    ext v
    rw [RoughForm.inChartAt_apply, I.range_eq_univ, mfderivWithin_univ,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, chartWeakMFDeriv_apply]
    refine .trans ?_ (RoughForm.evalL_apply β ((extChartAt I c).symm z)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I c).symm z (v 0))).symm
    congr 1
    funext i
    -- Both sides are the image of `v 0` under the derivative of the inverse chart.
    rw [Subsingleton.elim i 0]
    rfl
  have hΩ : extChartTargetOpens I c =
      ⟨((chartAt H c).extend I).target, (chartAt H c).isOpen_extend_target⟩ :=
    Opens.ext (coe_extChartTargetOpens c)
  rw [hβ, RoughForm.inChartAt_ofFunction, hΩ]
  exact hasWeakExtDerivFormOn_constOfIsEmpty_iff

/-- **Degree zero, existence.** A function `u` with values in a Banach space has a weak exterior
derivative exactly when it belongs to `W^{1,1}_loc(M; F)`. -/
theorem exists_hasWeakMExtDeriv_ofFunction_iff [CompleteSpace F] {u : M → F} :
    (∃ β : RoughForm I M F 1, HasWeakMExtDeriv I (RoughForm.ofFunction I u) β) ↔
      MemW1pLocM I 1 u := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  rw [memW1pLocM_one_iff_exists_hasWeakMFDerivFun]
  refine ⟨fun ⟨β, h⟩ ↦ ⟨_, hasWeakMExtDeriv_ofFunction_iff.1 h⟩, fun ⟨Du, h⟩ ↦
    ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1) (Du x),
      hasWeakMExtDeriv_ofFunction_iff.2 (h.congr_deriv fun x ↦ ?_)⟩⟩
  ext v
  rw [RoughForm.evalL_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero]

/-! ### The model space -/

/-- On a normed space seen as a manifold over itself, `β` is a weak exterior derivative of `α`
exactly when it is one on the whole space in the sense of `HasWeakExtDerivFormOn`. -/
theorem hasWeakMExtDeriv_modelWithCornersSelf_iff [CompleteSpace F] {α : RoughForm 𝓘(ℝ, E) E F k}
    {β : RoughForm 𝓘(ℝ, E) E F (k + 1)} :
    HasWeakMExtDeriv 𝓘(ℝ, E) α β ↔ HasWeakExtDerivFormOn volume ⊤ α β := by
  rw [hasWeakMExtDeriv_iff_forall_chart]
  have hΩ (c : E) : extChartTargetOpens 𝓘(ℝ, E) c = ⊤ := by
    ext
    simp
  simp only [hΩ, RoughForm.inChartAt_modelSpace]
  exact forall_const E

end Chart

end TauCeti

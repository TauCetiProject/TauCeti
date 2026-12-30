/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.ConcentrationRadius
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.SmulAdd

/-!
# Concentration radii of rough connections

Let `D` be a connection of class `W^{1,d/2}_loc` on a rough bundle over an open subset `X` of a real
inner product space `E` of finite dimension `d ≥ 3`, with curvature norm
`|F| = (∑_{j<k} |F_{jk}|²)^{1/2}` on `X`
(`TauCeti.CompactMatrixStructureGroup.ConnectionOn.curvatureNorm`). Although `D` has only local potentials, `|F|` is a function on all of `X`, and it measures at which
scales the critical norm `‖F‖_{L^{d/2}}` concentrates.

* The **inner concentration radius** `r_c^η[D]` is the supremum of the `r > 0` with
  `‖F‖_{L^{d/2}(B(x, r) ∩ X)} ≤ η` for all `x ∈ X`.
* The **outer concentration radius** `R_c^η[D]` is the infimum of the `r > 0` with
  `‖F‖_{L^{d/2}(X ∖ B(x, r))} ≤ η` for some `x ∈ E`. It is mainly of interest for `X = E`.

If `F ∈ L^{d/2}(X)`, then for every `η > 0` the inner radius is positive and the outer radius is
finite. Both radii only depend on `|F|`, so equivalent rough connections have the same radii: this
is their gauge invariance. For `c ≠ 0` the pullback of `D` along `x ↦ c x + b` has the radii of `D`
divided by `|c|`; so translations preserve the radii, and dilating a connection by `c > 0` divides
them by `c`. For a connection with a global potential they are the radii of the potential
(`TauCeti.CompactMatrixStructureGroup.innerConcentrationRadius`,
`TauCeti.CompactMatrixStructureGroup.outerConcentrationRadius`).

Balls of radius at most the inner radius carry little curvature, so for small `η` they are the balls
on which Uhlenbeck's lemma gives good gauges.

## Main declarations

In the namespace `TauCeti.CompactMatrixStructureGroup.ConnectionOn`:

* `innerConcentrationRadius`, `outerConcentrationRadius`: the two radii.
* `ofReal_le_innerConcentrationRadius_iff`, `outerConcentrationRadius_le_ofReal`,
  `exists_eLpNorm_restrict_diff_ball_le_of_outerConcentrationRadius_lt`: the bounds on the
  curvature which they encode.
* `innerConcentrationRadius_pos`, `outerConcentrationRadius_lt_top`: positivity and finiteness.
* `innerConcentrationRadius_compSmulAdd`, `outerConcentrationRadius_compSmulAdd`: translations and
  dilations.

In the namespace `TauCeti.CompactMatrixStructureGroup.RoughConnection`:

* `IsEquivalent.innerConcentrationRadius_eq`, `IsEquivalent.outerConcentrationRadius_eq`: gauge
  invariance.
* `innerConcentrationRadius_ofPotential`, `outerConcentrationRadius_ofPotential`: global potentials.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace ClosedSubgroup
open scoped ENNReal

namespace TauCeti.CompactMatrixStructureGroup

universe w₁ w₂ w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {X Y : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]

namespace ConnectionOn

variable {P : RoughBundle.{w₁} S.group X μ} {Q : RoughBundle.{w₂} S.group X μ}

/-- The **inner concentration radius** `r_c^η[D]` of a rough connection `D` on `X`, in dimension
`d ≥ 3`: the supremum of the radii `r > 0` such that `‖F‖_{L^{d/2}(B(x, r) ∩ X)} ≤ η` for every
`x ∈ X`. -/
def innerConcentrationRadius (D : S.ConnectionOn P) (hd : 3 ≤ finrank ℝ E) (η : ℝ≥0∞) : ℝ≥0∞ :=
  MeasureTheory.innerConcentrationRadius (D.curvatureNorm hd) (finrank ℝ E / 2) η X μ

/-- The **outer concentration radius** `R_c^η[D]` of a rough connection `D` on `X`, in dimension
`d ≥ 3`: the infimum of the radii `r > 0` such that `‖F‖_{L^{d/2}(X ∖ B(x, r))} ≤ η` for some centre
`x`. For `X = E` the norm is taken over the complement of the ball. -/
def outerConcentrationRadius (D : S.ConnectionOn P) (hd : 3 ≤ finrank ℝ E) (η : ℝ≥0∞) : ℝ≥0∞ :=
  MeasureTheory.outerConcentrationRadius (D.curvatureNorm hd) (finrank ℝ E / 2) η (μ.restrict X)

variable (D : S.ConnectionOn P) {D' : S.ConnectionOn Q} (hd : 3 ≤ finrank ℝ E) {η : ℝ≥0∞}

/-- The inner concentration radius of a rough connection is that of the function `|F|` on `X`. -/
theorem innerConcentrationRadius_def : D.innerConcentrationRadius hd η =
    MeasureTheory.innerConcentrationRadius (D.curvatureNorm hd) (finrank ℝ E / 2) η X μ := by
  rfl

/-- The outer concentration radius of a rough connection is that of the function `|F|` for the
restriction of the measure to `X`. -/
theorem outerConcentrationRadius_def : D.outerConcentrationRadius hd η =
    MeasureTheory.outerConcentrationRadius (D.curvatureNorm hd) (finrank ℝ E / 2) η
      (μ.restrict X) := by
  rfl

/-! ### The bounds on the curvature -/

/-- A real radius `r` is at most the inner concentration radius exactly when
`‖F‖_{L^{d/2}(B(x, r) ∩ X)} ≤ η` for every `x ∈ X`. In particular the supremum defining the inner
concentration radius is attained when it is positive and finite. -/
theorem ofReal_le_innerConcentrationRadius_iff {r : ℝ} :
    ENNReal.ofReal r ≤ D.innerConcentrationRadius hd η ↔ ∀ x ∈ X,
      eLpNorm (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict (ball x r ∩ X)) ≤ η := by
  simp only [innerConcentrationRadius_def, MeasureTheory.ofReal_le_innerConcentrationRadius_iff,
    SetLike.mem_coe]

/-- The norms over `X ∖ B(x, r)` are those for the measure restricted to `X`, off the ball. -/
private theorem restrict_restrict_compl_ball (x : E) (r : ℝ) :
    (μ.restrict X).restrict (ball x r)ᶜ = μ.restrict (X \ ball x r) := by
  rw [Measure.restrict_restrict measurableSet_ball.compl, inter_comm, diff_eq]

/-- A radius `r` such that `‖F‖_{L^{d/2}(X ∖ B(x, r))} ≤ η` for some centre `x` bounds the outer
concentration radius. -/
theorem outerConcentrationRadius_le_ofReal {r : ℝ} (x : E)
    (hx : eLpNorm (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict (X \ ball x r)) ≤ η) :
    D.outerConcentrationRadius hd η ≤ ENNReal.ofReal r :=
  MeasureTheory.outerConcentrationRadius_le_ofReal x (by rwa [restrict_restrict_compl_ball])

/-- Above the outer concentration radius there is a centre `x` with
`‖F‖_{L^{d/2}(X ∖ B(x, r))} ≤ η`. -/
theorem exists_eLpNorm_restrict_diff_ball_le_of_outerConcentrationRadius_lt {r : ℝ}
    (hr : D.outerConcentrationRadius hd η < ENNReal.ofReal r) :
    ∃ x, eLpNorm (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict (X \ ball x r)) ≤ η := by
  simpa only [restrict_restrict_compl_ball] using
    MeasureTheory.exists_eLpNorm_restrict_compl_ball_le_of_outerConcentrationRadius_lt hr

/-- **Positivity of the inner concentration radius.** If `F ∈ L^{d/2}(X)`, the inner concentration
radius is positive at every threshold `η > 0`. -/
theorem innerConcentrationRadius_pos
    (hF : MemLp (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict X)) (hη : 0 < η) :
    0 < D.innerConcentrationRadius hd η := by
  have : Nontrivial E := finrank_pos_iff.1 (by omega)
  exact MeasureTheory.innerConcentrationRadius_pos
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) two_ne_zero) hF hη

/-- **Finiteness of the outer concentration radius.** If `F ∈ L^{d/2}(X)`, the outer concentration
radius is finite at every threshold `η > 0`. -/
theorem outerConcentrationRadius_lt_top
    (hF : MemLp (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict X)) (hη : 0 < η) :
    D.outerConcentrationRadius hd η < ⊤ :=
  MeasureTheory.outerConcentrationRadius_lt_top
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) two_ne_zero) hF hη

/-- If the whole critical norm `‖F‖_{L^{d/2}(X)}` is at most `η`, the inner concentration radius is
`∞`. -/
theorem innerConcentrationRadius_eq_top
    (hF : eLpNorm (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict X) ≤ η) :
    D.innerConcentrationRadius hd η = ⊤ :=
  MeasureTheory.innerConcentrationRadius_eq_top hF

/-- If the whole critical norm `‖F‖_{L^{d/2}(X)}` is at most `η`, the outer concentration radius is
`0`. -/
theorem outerConcentrationRadius_eq_zero
    (hF : eLpNorm (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict X) ≤ η) :
    D.outerConcentrationRadius hd η = 0 :=
  MeasureTheory.outerConcentrationRadius_eq_zero hF

/-- A flat rough connection has inner concentration radius `∞`. -/
theorem innerConcentrationRadius_eq_top_of_ae_curvatureNorm_eq_zero
    (h : ∀ᵐ x ∂μ, x ∈ X → D.curvatureNorm hd x = 0) : D.innerConcentrationRadius hd η = ⊤ :=
  D.innerConcentrationRadius_eq_top hd <| by
    rw [eLpNorm_congr_ae ((ae_restrict_iff' X.isOpen.measurableSet).2 h)]
    simp

/-- A flat rough connection has outer concentration radius `0`. -/
theorem outerConcentrationRadius_eq_zero_of_ae_curvatureNorm_eq_zero
    (h : ∀ᵐ x ∂μ, x ∈ X → D.curvatureNorm hd x = 0) : D.outerConcentrationRadius hd η = 0 :=
  D.outerConcentrationRadius_eq_zero hd <| by
    rw [eLpNorm_congr_ae ((ae_restrict_iff' X.isOpen.measurableSet).2 h)]
    simp

/-! ### Monotonicity -/

/-- The inner concentration radius increases with the threshold. -/
theorem monotone_innerConcentrationRadius : Monotone (D.innerConcentrationRadius hd) :=
  MeasureTheory.monotone_innerConcentrationRadius

/-- The outer concentration radius decreases as the threshold increases. -/
theorem antitone_outerConcentrationRadius : Antitone (D.outerConcentrationRadius hd) :=
  MeasureTheory.antitone_outerConcentrationRadius

/-- Restricting a rough connection to a smaller open set does not decrease the inner concentration
radius. -/
theorem innerConcentrationRadius_le_restrict (hY : Y ≤ X) :
    D.innerConcentrationRadius hd η ≤ (D.restrict hY).innerConcentrationRadius hd η := by
  rw [innerConcentrationRadius_def, innerConcentrationRadius_def,
    MeasureTheory.innerConcentrationRadius_congr_ae
      ((ae_restrict_iff' Y.isOpen.measurableSet).2 (D.ae_curvatureNorm_restrict hd hY))]
  exact MeasureTheory.innerConcentrationRadius_anti_set hY

/-- Restricting a rough connection to a smaller open set does not increase the outer concentration
radius. -/
theorem outerConcentrationRadius_restrict_le (hY : Y ≤ X) :
    (D.restrict hY).outerConcentrationRadius hd η ≤ D.outerConcentrationRadius hd η := by
  rw [outerConcentrationRadius_def, outerConcentrationRadius_def,
    MeasureTheory.outerConcentrationRadius_congr_ae
      ((ae_restrict_iff' Y.isOpen.measurableSet).2 (D.ae_curvatureNorm_restrict hd hY))]
  exact MeasureTheory.outerConcentrationRadius_mono_measure (Measure.restrict_mono_set μ hY)

/-! ### Gauge invariance -/

variable {D}

/-- **The inner concentration radius only depends on `|F|`** almost everywhere on `X`. -/
theorem innerConcentrationRadius_eq_of_ae_curvatureNorm_eq
    (h : ∀ᵐ x ∂μ, x ∈ X → D'.curvatureNorm hd x = D.curvatureNorm hd x) :
    D'.innerConcentrationRadius hd η = D.innerConcentrationRadius hd η :=
  MeasureTheory.innerConcentrationRadius_congr_ae ((ae_restrict_iff' X.isOpen.measurableSet).2 h)

/-- **The outer concentration radius only depends on `|F|`** almost everywhere on `X`. -/
theorem outerConcentrationRadius_eq_of_ae_curvatureNorm_eq
    (h : ∀ᵐ x ∂μ, x ∈ X → D'.curvatureNorm hd x = D.curvatureNorm hd x) :
    D'.outerConcentrationRadius hd η = D.outerConcentrationRadius hd η :=
  MeasureTheory.outerConcentrationRadius_congr_ae ((ae_restrict_iff' X.isOpen.measurableSet).2 h)

/-- **Transport preserves the inner concentration radius.** -/
theorem IsTransport.innerConcentrationRadius_eq {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (h : D.IsTransport f D') :
    D'.innerConcentrationRadius hd η = D.innerConcentrationRadius hd η :=
  innerConcentrationRadius_eq_of_ae_curvatureNorm_eq hd (h.ae_curvatureNorm_eq hd)

/-- **Transport preserves the outer concentration radius.** -/
theorem IsTransport.outerConcentrationRadius_eq {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (h : D.IsTransport f D') :
    D'.outerConcentrationRadius hd η = D.outerConcentrationRadius hd η :=
  outerConcentrationRadius_eq_of_ae_curvatureNorm_eq hd (h.ae_curvatureNorm_eq hd)

/-! ### Translations and dilations -/

variable (D) {c : ℝ} (hc : c ≠ 0) (b : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hd in
/-- The factor `c²` of the curvature of a pullback is `|c| ^ (d / (d / 2))`. -/
private theorem abs_sq_eq_rpow_finrank_div (c : ℝ) :
    |c ^ 2| = |c| ^ ((finrank ℝ E : ℝ) / (finrank ℝ E / 2 : ℝ≥0∞).toReal) := by
  have hE : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  simp [div_div_cancel₀ hE]

/-- **Scaling of the inner concentration radius**: the pullback of `D` along `x ↦ c x + b`, for
`c ≠ 0`, has inner concentration radius `|c|⁻¹ r_c^η[D]`. -/
theorem innerConcentrationRadius_compSmulAdd :
    (D.compSmulAdd hc b).innerConcentrationRadius hd η =
      ENNReal.ofReal |c|⁻¹ * D.innerConcentrationRadius hd η := by
  have h := μ.innerConcentrationRadius_smul_comp_smul (fun x ↦ D.curvatureNorm hd (x + b)) hc
    (abs_sq_eq_rpow_finrank_div hd c) η ((· + b) ⁻¹' (X : Set E))
  rw [MeasureTheory.innerConcentrationRadius_comp_add_right, ← coe_comap_smulAddMap] at h
  rw [innerConcentrationRadius_def, innerConcentrationRadius_def, ← h]
  exact MeasureTheory.innerConcentrationRadius_congr_ae
    ((ae_restrict_iff' (Opens.isOpen _).measurableSet).2 (D.ae_curvatureNorm_compSmulAdd hd hc b))

/-- **Scaling of the outer concentration radius**: the pullback of `D` along `x ↦ c x + b`, for
`c ≠ 0`, has outer concentration radius `|c|⁻¹ R_c^η[D]`. -/
theorem outerConcentrationRadius_compSmulAdd :
    (D.compSmulAdd hc b).outerConcentrationRadius hd η =
      ENNReal.ofReal |c|⁻¹ * D.outerConcentrationRadius hd η := by
  -- Extend `|F|` by zero to the whole space, where the scaling law is known.
  let φ : E → ℝ := (X : Set E).indicator (D.curvatureNorm hd)
  have hφ : (Opens.comap (smulAddMap c b) X : Set E).indicator
      (fun x ↦ c ^ 2 * D.curvatureNorm hd (c • x + b)) = fun x ↦ c ^ 2 • φ (c • x + b) := by
    ext x
    by_cases hx : c • x + b ∈ X <;> simp [φ, hx]
  have h := μ.outerConcentrationRadius_smul_comp_smul (fun x ↦ φ (x + b)) hc
    (abs_sq_eq_rpow_finrank_div hd c) η
  rw [MeasureTheory.outerConcentrationRadius_comp_add_right, ← hφ,
    ← outerConcentrationRadius_restrict _ (Opens.isOpen _).measurableSet.nullMeasurableSet,
    ← outerConcentrationRadius_restrict _ X.isOpen.measurableSet.nullMeasurableSet] at h
  rw [outerConcentrationRadius_def, outerConcentrationRadius_def, ← h]
  exact MeasureTheory.outerConcentrationRadius_congr_ae
    ((ae_restrict_iff' (Opens.isOpen _).measurableSet).2 (D.ae_curvatureNorm_compSmulAdd hd hc b))

end ConnectionOn

namespace RoughConnection

variable (hd : 3 ≤ finrank ℝ E) {η : ℝ≥0∞}

/-- **Gauge invariance of the inner concentration radius**: equivalent rough connections have the
same inner concentration radius. -/
theorem IsEquivalent.innerConcentrationRadius_eq {D : RoughConnection.{w₁} S X μ}
    {D' : RoughConnection.{w₂} S X μ} (h : D.IsEquivalent D') :
    D'.connection.innerConcentrationRadius hd η = D.connection.innerConcentrationRadius hd η :=
  ConnectionOn.innerConcentrationRadius_eq_of_ae_curvatureNorm_eq hd (h.ae_curvatureNorm_eq hd)

/-- **Gauge invariance of the outer concentration radius**: equivalent rough connections have the
same outer concentration radius. -/
theorem IsEquivalent.outerConcentrationRadius_eq {D : RoughConnection.{w₁} S X μ}
    {D' : RoughConnection.{w₂} S X μ} (h : D.IsEquivalent D') :
    D'.connection.outerConcentrationRadius hd η = D.connection.outerConcentrationRadius hd η :=
  ConnectionOn.outerConcentrationRadius_eq_of_ae_curvatureNorm_eq hd (h.ae_curvatureNorm_eq hd)

/-- The inner concentration radius of the rough connection of a global potential `A` is that of
`A`. -/
theorem innerConcentrationRadius_ofPotential {A : E → E →L[ℝ] S.NormedLieAlgebra}
    (hA : S.IsRoughPotential X A μ) :
    (ofPotential.{w} hA).connection.innerConcentrationRadius hd η =
      S.innerConcentrationRadius X A η μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  rw [hF.innerConcentrationRadius_eq, ConnectionOn.innerConcentrationRadius_def]
  exact MeasureTheory.innerConcentrationRadius_congr_ae
    ((ae_restrict_iff' X.isOpen.measurableSet).2 (ae_curvatureNorm_ofPotential hA hd hF))

/-- The outer concentration radius of the rough connection of a global potential `A` on the whole
space is that of `A`. -/
theorem outerConcentrationRadius_ofPotential {A : E → E →L[ℝ] S.NormedLieAlgebra}
    (hA : S.IsRoughPotential ⊤ A μ) :
    (ofPotential.{w} hA).connection.outerConcentrationRadius hd η =
      S.outerConcentrationRadius A η μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  rw [hF.outerConcentrationRadius_eq, ConnectionOn.outerConcentrationRadius_def, Opens.coe_top,
    Measure.restrict_univ]
  exact MeasureTheory.outerConcentrationRadius_congr_ae
    (by simpa using ae_curvatureNorm_ofPotential hA hd hF)

end RoughConnection

end TauCeti.CompactMatrixStructureGroup

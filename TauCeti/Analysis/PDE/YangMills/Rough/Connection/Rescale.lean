/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Rescale
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.Equivalence
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Translations and dilations of rough connections

For `c ≠ 0` and `b` in the ambient space `E` of dimension `d`, a rough connection on the open set
`X`, with local potentials `A i`, pulls back along `φ x = c x + b` to a rough connection on `φ⁻¹ X`,
with local potentials `x ↦ c A i (c x + b)`. For `c = 1` this is a translation, and for `b = 0` the
dilation `A_c(x) = c A(c x)`. The pullback respects equivalence of rough connections.

The curvature norm of the pullback is `c² |F|(c x + b)`. Hence its `L^q` norm on `φ⁻¹ X` is
`|c|^{2 - d/q}` times the one on `X`. At the critical exponent `q = d/2` it is invariant; for
`d = 4` this is the `L²` norm, whose square is the energy, while for `d = 3` the `L²` norm scales by
`|c|^{1/2}`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.rescale`,
  `TauCeti.CompactMatrixStructureGroup.RoughConnection.rescale`: the pullbacks.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.IsEquivalent.rescale`: the pullback respects
  equivalence.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.ae_curvatureNorm_rescale`: the scaling of `|F|`.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.eLpNorm_curvatureNorm_rescale`,
  `TauCeti.CompactMatrixStructureGroup.ConnectionOn.eLpNorm_curvatureNorm_rescale_finrank_div_two`:
  the scaling of its `L^q` norms and the invariance of the critical one.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ClosedSubgroup
open scoped ENNReal

namespace TauCeti.CompactMatrixStructureGroup

universe w₁ w₂ w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {X : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The translation part of `x ↦ c x + b` maps `{x | x + b ∈ Ω}` into `Ω`. -/
private theorem mapsTo_add_rescale (Ω : Opens E) (b : E) :
    MapsTo (· + b) (Opens.comap (smulAddMap 1 b) Ω : Set E) Ω :=
  fun x hx => by simpa using hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `x ↦ c x + b` maps `Ω'` into `Ω`, its dilation part maps `Ω'` into `{x | x + b ∈ Ω}`. -/
private theorem mapsTo_smul_rescale {Ω Ω' : Opens E} {c : ℝ} {b : E}
    (h : ∀ x ∈ Ω', c • x + b ∈ Ω) :
    MapsTo (c • ·) (Ω' : Set E) (Opens.comap (smulAddMap 1 b) Ω) :=
  fun x hx => by simpa using h x hx

namespace ConnectionOn

/-- The **pullback of a rough connection** along `x ↦ c x + b`, for `c ≠ 0`, with local potentials
`x ↦ c A i (c x + b)`. -/
@[expose, simps]
def rescale {P : RoughBundle.{w} S.group X μ} (D : S.ConnectionOn P) {c : ℝ} (hc : c ≠ 0) (b : E) :
    S.ConnectionOn (P.rescale hc b) where
  potential i x := c • D.potential i (c • x + b)
  isRoughPotential i := by
    exact ((D.isRoughPotential i).comp_add_right (mapsTo_add_rescale _ b)).dilate
      (mapsTo_smul_rescale fun _ => (P.mem_cover_rescale hc b).1)
  isGaugeTransformOn i j := by
    exact ((D.isGaugeTransformOn i j).comp_add_right (mapsTo_add_rescale _ b)).dilate hc
      (mapsTo_smul_rescale fun _ hx =>
        ⟨(P.mem_cover_rescale hc b).1 hx.1, (P.mem_cover_rescale hc b).1 hx.2⟩)

variable {P : RoughBundle.{w₁} S.group X μ} {Q : RoughBundle.{w₂} S.group X μ}
  {D : S.ConnectionOn P} {D' : S.ConnectionOn Q}

/-- The pullback of a transport of connections is a transport. -/
theorem IsTransport.rescale {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (h : D.IsTransport f D') {c : ℝ} (hc : c ≠ 0) (b : E) :
    (D.rescale hc b).IsTransport (f.rescale hc b) (D'.rescale hc b) :=
  isTransport_iff.2 fun k => ((isTransport_iff.1 h k).comp_add_right
    (mapsTo_add_rescale _ b)).dilate hc <|
      mapsTo_smul_rescale fun _ => (f.mem_cover_rescale hc b).1

variable (D) (hd : 3 ≤ finrank ℝ E) {c : ℝ} (hc : c ≠ 0) (b : E)

/-- **Scaling of the curvature norm**: the pullback along `x ↦ c x + b` has curvature norm
`c² |F|(c x + b)`. -/
theorem ae_curvatureNorm_rescale : ∀ᵐ x ∂μ, x ∈ Opens.comap (smulAddMap c b) X →
    (D.rescale hc b).curvatureNorm hd x = c ^ 2 * D.curvatureNorm hd (c • x + b) := by
  choose F hF using fun i => (D.isRoughPotential i).exists_hasCurvatureOn
  have key := (D.rescale hc b).ae_eq_curvatureNorm hd (r := id) (fun _ => le_rfl)
    (P.rescale hc b).iSup_cover (φ := fun x => c ^ 2 * D.curvatureNorm hd (c • x + b))
    (F := fun i x => c ^ 2 • F i (c • x + b))
    (fun i => ((hF i).comp_add_right (mapsTo_add_rescale _ b)).dilate
      (mapsTo_smul_rescale fun _ => (P.mem_cover_rescale hc b).1))
    fun i => by
      filter_upwards [(quasiMeasurePreserving_smulAddMap μ hc b).ae
        (D.ae_curvatureNorm_eq hd (hF i))] with x hx hi
      rw [smulAddMap_apply] at hx
      rw [hx ((P.mem_cover_rescale hc b).1 hi),
        ContinuousLinearMap.bilinearHilbertSchmidtEnergy_smul, mul_left_comm,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_pow, Real.norm_eq_abs,
        sq_abs]
  exact key.mono fun x hx h => (hx h).symm

/-- **Scaling of the `L^q` norms of the curvature**: the pullback along `x ↦ c x + b` multiplies
`‖F‖_{L^q}` by `|c|^{2 - d/q}`. The exponent `d/q` is `d / q.toReal`, which is `0` at `q = ∞`. -/
theorem eLpNorm_curvatureNorm_rescale (q : ℝ≥0∞) :
    eLpNorm ((D.rescale hc b).curvatureNorm hd) q (μ.restrict (Opens.comap (smulAddMap c b) X)) =
      ENNReal.ofReal (|c| ^ (2 - (finrank ℝ E : ℝ) / q.toReal)) *
        eLpNorm (D.curvatureNorm hd) q (μ.restrict X) := by
  have hset : (Opens.comap (smulAddMap c b) X : Set E) = (c • ·) ⁻¹' ((· + b) ⁻¹' (X : Set E)) := by
    ext x
    simp
  have hae := (ae_restrict_iff' (Opens.comap (smulAddMap c b) X).isOpen.measurableSet).2
    (D.ae_curvatureNorm_rescale hd hc b)
  rw [eLpNorm_congr_ae hae]
  change eLpNorm (c ^ 2 • fun x => D.curvatureNorm hd (c • x + b)) q _ = _
  rw [eLpNorm_const_smul, hset, Measure.eLpNorm_comp_smul_restrict_preimage μ
    (fun x => D.curvatureNorm hd (x + b)) hc q,
    eLpNorm_comp_add_right_restrict_preimage, ← mul_assoc]
  congr 1
  rw [Real.eNorm_eq_ofReal_abs, abs_pow, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub (abs_pos.2 hc), Real.rpow_two, div_eq_mul_inv (|c| ^ 2)]

/-- **The critical norm `‖F‖_{L^{d/2}}` is invariant under translations and dilations.** -/
theorem eLpNorm_curvatureNorm_rescale_finrank_div_two :
    eLpNorm ((D.rescale hc b).curvatureNorm hd) (finrank ℝ E / 2)
        (μ.restrict (Opens.comap (smulAddMap c b) X)) =
      eLpNorm (D.curvatureNorm hd) (finrank ℝ E / 2) (μ.restrict X) := by
  have hE : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  rw [eLpNorm_curvatureNorm_rescale]
  simp [div_div_cancel₀ hE]

end ConnectionOn

namespace RoughConnection

/-- The pullback of a rough connection on `X` along `x ↦ c x + b`, for `c ≠ 0`. -/
@[expose, simps]
def rescale (D : RoughConnection.{w} S X μ) {c : ℝ} (hc : c ≠ 0) (b : E) :
    RoughConnection.{w} S (Opens.comap (smulAddMap c b) X) μ :=
  ⟨D.bundle.rescale hc b, D.connection.rescale hc b⟩

/-- Equivalent rough connections have equivalent pullbacks along `x ↦ c x + b`. -/
theorem IsEquivalent.rescale {D : RoughConnection.{w₁} S X μ} {D' : RoughConnection.{w₂} S X μ}
    (h : D.IsEquivalent D') {c : ℝ} (hc : c ≠ 0) (b : E) :
    (D.rescale hc b).IsEquivalent (D'.rescale hc b) :=
  let ⟨f, hf⟩ := isEquivalent_iff.1 h
  isEquivalent_iff.2 ⟨f.rescale hc b, hf.rescale hc b⟩

end RoughConnection

end TauCeti.CompactMatrixStructureGroup

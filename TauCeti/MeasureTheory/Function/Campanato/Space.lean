/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Campanato
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# The Campanato space as a Banach space

Let `X` be a metric space with a measure `μ`, `Ω ⊆ X`, `1 ≤ p < ∞` and `λ ∈ ℝ`. The **Campanato
space** `𝓛^{p,λ}(Ω)` consists of the functions `f ∈ Lᵖ(Ω)` whose Campanato seminorm

`[f]_{p,λ} = (sup_{x ∈ Ω, r > 0} r^(-λ) ∫_{B(x, r) ∩ Ω} ‖f - f_{x,r}‖^p)^(1/p)`

is finite, where `f_{x,r}` is the average of `f` over `B(x, r) ∩ Ω`. This file defines it as the
type `TauCeti.CampanatoSpace μ Ω p lam F` of classes of functions up to almost everywhere equality
on `Ω`, with the norm `‖f‖ = ‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}`, and shows that it is a Banach space when the
codomain `F` is. The seminorm alone vanishes on constants, so the Lebesgue norm is needed.

The `p`-th power `[f]_{p,λ}^p` is `TauCeti.MeasureTheory.campanatoSeminormPow`, so the seminorm is
written `campanatoSeminormPow μ Ω p lam f ^ p⁻¹`. For measurable `f` and `p > 0` it is the supremum
of `r^(-λ/p) ‖f - f_{x,r}‖_{Lᵖ(B(x, r) ∩ Ω)}`
(`TauCeti.MeasureTheory.campanatoSeminormPow_rpow_inv_eq_iSup`), so Minkowski's inequality makes it
subadditive. Each of these quantities is Lipschitz for the distance of `Lᵖ(Ω)`, so the seminorm is
lower semicontinuous on `Lᵖ(Ω)`. Completeness follows: a Cauchy sequence for the Campanato norm
converges in `Lᵖ(Ω)`, and the seminorm of the differences passes to the limit.

## Main declarations

* `TauCeti.MeasureTheory.campanatoSeminormPow_add_rpow_inv_le`,
  `TauCeti.MeasureTheory.campanatoSeminormPow_const_smul`: the Campanato seminorm is subadditive,
  and its `p`-th power is `p`-homogeneous.
* `TauCeti.MeasureTheory.lowerSemicontinuous_campanatoSeminormPow_rpow_inv`: the Campanato seminorm
  is lower semicontinuous on `Lᵖ(Ω)`.
* `TauCeti.CampanatoSpace`: the Campanato space `𝓛^{p,λ}(Ω)`, with its norm
  (`TauCeti.CampanatoSpace.norm_def`, `TauCeti.CampanatoSpace.enorm_def`).
* `TauCeti.CampanatoSpace.toLpL`: the inclusion into `Lᵖ(Ω)`, whose range consists of the functions
  of finite Campanato seminorm (`TauCeti.CampanatoSpace.mem_range_toLp`).
* `TauCeti.CampanatoSpace.of`: the element given by a function.
* `TauCeti.CampanatoSpace.instCompleteSpace`: the Campanato space is complete.
* `TauCeti.CampanatoSpace.exists_toLp_ae_eq_const`: for `λ > n + p`, where `n` is the dimension,
  the Campanato space of a connected open set contains only constants.

The identification with the Hölder space `C^{0,α}(closure Ω)` for `λ = n + p α`, `α > 0`, is in
`TauCeti.MeasureTheory.Function.Campanato.HolderSpace`.

## References

* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Section 5.1.
-/

public section

noncomputable section

open Filter Metric Set MeasureTheory Module
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {Ω : Set X}
  {p lam : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : X → F}

/-! ### The Campanato seminorm -/

namespace MeasureTheory

/-- **The Campanato seminorm as a supremum of `Lᵖ` deviations.** For `p > 0` and measurable `f`, the
Campanato seminorm `[f]_{p,λ}`, the `p`-th root of `campanatoSeminormPow`, is the supremum over
`x ∈ Ω` and `r > 0` of `r^(-λ/p) ‖f - f_{x,r}‖_{Lᵖ(B(x, r) ∩ Ω)}`, where `f_{x,r}` is the average of
`f` over `B(x, r) ∩ Ω`. -/
theorem campanatoSeminormPow_rpow_inv_eq_iSup (hp : 0 < p)
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) :
    campanatoSeminormPow μ Ω p lam f ^ p⁻¹ =
      ⨆ x ∈ Ω, ⨆ (r : ℝ) (_ : 0 < r), ENNReal.ofReal (r ^ (-lam)) ^ p⁻¹ *
        eLpNorm (fun y ↦ f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω) (ENNReal.ofReal p)
          ((μ.restrict Ω).restrict (closedBall x r)) := by
  have hp' : 0 < p⁻¹ := inv_pos.2 hp
  simp only [campanatoSeminormPow_def, ENNReal.iSup_rpow_of_pos hp',
    ENNReal.mul_rpow_of_nonneg _ _ hp'.le]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun y ↦ f y - _)
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (hf.restrict.sub aestronglyMeasurable_const), ENNReal.toReal_ofReal hp.le, one_div]

/-- The Campanato seminorm `[f]_{p,λ}` is subadditive for `p ≥ 1`. -/
theorem campanatoSeminormPow_add_rpow_inv_le (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (μ.restrict Ω)) (hg : AEStronglyMeasurable g (μ.restrict Ω)) :
    campanatoSeminormPow μ Ω p lam (f + g) ^ p⁻¹ ≤
      campanatoSeminormPow μ Ω p lam f ^ p⁻¹ + campanatoSeminormPow μ Ω p lam g ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [campanatoSeminormPow_rpow_inv_eq_iSup hp0 (hf.add hg),
    campanatoSeminormPow_rpow_inv_eq_iSup hp0 hf, campanatoSeminormPow_rpow_inv_eq_iSup hp0 hg]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun r hr ↦ ?_
  grw [eLpNorm_add_sub_setAverage_le _ f g _ (ENNReal.one_le_ofReal.2 hp), mul_add]
  exact add_le_add (le_iSup₂_of_le x hx (le_iSup₂_of_le r hr le_rfl))
    (le_iSup₂_of_le x hx (le_iSup₂_of_le r hr le_rfl))

/-- The `p`-th power of the Campanato seminorm is `p`-homogeneous. -/
theorem campanatoSeminormPow_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (hp : 0 ≤ p) (c : 𝕜) :
    campanatoSeminormPow μ Ω p lam (c • f) = ‖c‖ₑ ^ p * campanatoSeminormPow μ Ω p lam f := by
  simp only [campanatoSeminormPow_def, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have havg : ⨍ z in closedBall x r, (c • f) z ∂μ.restrict Ω =
      c • ⨍ z in closedBall x r, f z ∂μ.restrict Ω := integral_smul c f
  simp_rw [havg, Pi.smul_apply, ← smul_sub, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top), mul_left_comm]

/-- **The Campanato seminorm is lower semicontinuous on `Lᵖ(Ω)`**, for `p ≥ 1`. So the functions
`f ∈ Lᵖ(Ω)` with `[f]_{p,λ} ≤ M` form a closed set. -/
theorem lowerSemicontinuous_campanatoSeminormPow_rpow_inv [hp : Fact (1 ≤ ENNReal.ofReal p)] :
    LowerSemicontinuous fun f : Lp F (ENNReal.ofReal p) (μ.restrict Ω) ↦
      campanatoSeminormPow μ Ω p lam f ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le (ENNReal.one_le_ofReal.1 hp.out)
  simp only [campanatoSeminormPow_rpow_inv_eq_iSup hp0 (Lp.aestronglyMeasurable _)]
  refine lowerSemicontinuous_biSup fun x _ ↦ lowerSemicontinuous_biSup fun r _ ↦ ?_
  -- On each ball, the `Lᵖ` deviation from the average is `2`-Lipschitz for the distance of `Lᵖ`.
  have hcont : Continuous fun f : Lp F (ENNReal.ofReal p) (μ.restrict Ω) ↦
      eLpNorm (fun y ↦ f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω) (ENNReal.ofReal p)
        ((μ.restrict Ω).restrict (closedBall x r)) := by
    refine continuous_of_le_add_edist 2 ENNReal.ofNat_ne_top fun f g ↦ ?_
    have h := (eLpNorm_add_sub_setAverage_le (μ.restrict Ω) g (⇑f - ⇑g) (closedBall x r)
      hp.out).trans (add_le_add le_rfl
        (eLpNorm_sub_setAverage_le_two_mul_eLpNorm (μ.restrict Ω) (⇑f - ⇑g) _ hp.out))
    rw [add_sub_cancel] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [Lp.edist_def]
    exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)
  exact ((ENNReal.continuous_const_mul (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp0.le)
    ENNReal.ofReal_ne_top)).comp hcont).lowerSemicontinuous

end MeasureTheory

open MeasureTheory

/-! ### The space -/

variable (μ Ω p lam F) in
/-- The functions in `Lᵖ(Ω)` of finite Campanato seminorm, as a subspace of `Lᵖ(Ω)`. Its elements
are those of the Campanato space `TauCeti.CampanatoSpace`, which carries a stronger norm. -/
def campanatoSubmodule [hp : Fact (1 ≤ ENNReal.ofReal p)] :
    Submodule ℝ (Lp F (ENNReal.ofReal p) (μ.restrict Ω)) where
  carrier := {f | campanatoSeminormPow μ Ω p lam f ≠ ⊤}
  zero_mem' := by
    have hp0 : 0 < p := ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)
    rw [mem_ofPred_eq, campanatoSeminormPow_congr_ae (Lp.coeFn_zero F _ (μ.restrict Ω)),
      campanatoSeminormPow_zero hp0]
    exact ENNReal.zero_ne_top
  add_mem' {f g} hf hg := by
    have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.1 hp.out
    have hp' : 0 < p⁻¹ := inv_pos.2 (zero_lt_one.trans_le hp1)
    have h := campanatoSeminormPow_add_rpow_inv_le (lam := lam) hp1 (Lp.aestronglyMeasurable f)
      (Lp.aestronglyMeasurable g)
    rw [← campanatoSeminormPow_congr_ae (Lp.coeFn_add f g)] at h
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hp', top_le_iff, ENNReal.add_eq_top,
      ENNReal.rpow_eq_top_iff_of_pos hp', ENNReal.rpow_eq_top_iff_of_pos hp'] at h
    exact h.elim hf hg
  smul_mem' c f hf := by
    have hp0 : 0 ≤ p := (ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)).le
    rw [mem_ofPred_eq, campanatoSeminormPow_congr_ae (Lp.coeFn_smul c f),
      campanatoSeminormPow_const_smul hp0]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 eNorm_ne_top) hf

/-- A function in `Lᵖ(Ω)` lies in `campanatoSubmodule` exactly when its Campanato seminorm is
finite. -/
@[simp]
theorem mem_campanatoSubmodule [Fact (1 ≤ ENNReal.ofReal p)]
    {f : Lp F (ENNReal.ofReal p) (μ.restrict Ω)} :
    f ∈ campanatoSubmodule μ Ω p lam F ↔ campanatoSeminormPow μ Ω p lam f ≠ ⊤ := Iff.rfl

variable (μ Ω p lam F) in
/-- **The Campanato space `𝓛^{p,λ}(Ω)`**: the functions `f ∈ Lᵖ(Ω)`, up to almost everywhere
equality on `Ω`, whose Campanato seminorm `[f]_{p,λ}` is finite. It is a type synonym of
`TauCeti.campanatoSubmodule`, with the norm `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}` instead of the norm of
`Lᵖ(Ω)`. -/
def CampanatoSpace [Fact (1 ≤ ENNReal.ofReal p)] : Type _ := campanatoSubmodule μ Ω p lam F

namespace CampanatoSpace

variable [hp : Fact (1 ≤ ENNReal.ofReal p)]

/-- The additive group structure of the Campanato space is that of `Lᵖ(Ω)`. -/
instance instAddCommGroup : AddCommGroup (CampanatoSpace μ Ω p lam F) :=
  inferInstanceAs (AddCommGroup (campanatoSubmodule μ Ω p lam F))

/-- The module structure of the Campanato space is that of `Lᵖ(Ω)`. -/
instance instModule : Module ℝ (CampanatoSpace μ Ω p lam F) :=
  inferInstanceAs (Module ℝ (campanatoSubmodule μ Ω p lam F))

/-- The element of `Lᵖ(Ω)` underlying an element of the Campanato space. See `toLpL` for the
continuous linear map. -/
def toLp : CampanatoSpace μ Ω p lam F →ₗ[ℝ] Lp F (ENNReal.ofReal p) (μ.restrict Ω) :=
  (campanatoSubmodule μ Ω p lam F).subtype

/-- An element of the Campanato space is determined by its class in `Lᵖ(Ω)`. -/
theorem toLp_injective :
    Function.Injective (toLp (μ := μ) (Ω := Ω) (lam := lam) (F := F) (p := p)) :=
  Subtype.val_injective

/-- Elements of the Campanato space agreeing almost everywhere on `Ω` are equal. -/
@[ext]
theorem ext {f g : CampanatoSpace μ Ω p lam F} (h : toLp f =ᵐ[μ.restrict Ω] toLp g) : f = g :=
  toLp_injective (Lp.ext h)

/-- Elements of the Campanato space have finite Campanato seminorm. -/
theorem campanatoSeminormPow_toLp_ne_top (f : CampanatoSpace μ Ω p lam F) :
    campanatoSeminormPow μ Ω p lam (toLp f) ≠ ⊤ := f.property

/-- The elements of `Lᵖ(Ω)` lying in the Campanato space are those of finite Campanato
seminorm. -/
theorem mem_range_toLp {f : Lp F (ENNReal.ofReal p) (μ.restrict Ω)} :
    f ∈ (toLp (μ := μ) (Ω := Ω) (lam := lam) (F := F) (p := p)).range ↔
      campanatoSeminormPow μ Ω p lam f ≠ ⊤ :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.campanatoSeminormPow_toLp_ne_top, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

/-- The element of the Campanato space given by a function in `Lᵖ(Ω)` of finite Campanato
seminorm. -/
def of (f : X → F) (hf : MemLp f (ENNReal.ofReal p) (μ.restrict Ω))
    (hfin : campanatoSeminormPow μ Ω p lam f ≠ ⊤) : CampanatoSpace μ Ω p lam F :=
  ⟨hf.toLp f, by rwa [mem_campanatoSubmodule, campanatoSeminormPow_congr_ae hf.coeFn_toLp]⟩

/-- The class in `Lᵖ(Ω)` of the element given by `f` is that of `f`. -/
@[simp]
theorem toLp_of (hf : MemLp f (ENNReal.ofReal p) (μ.restrict Ω))
    (hfin : campanatoSeminormPow μ Ω p lam f ≠ ⊤) : toLp (of f hf hfin) = hf.toLp f := (rfl)

/-- The element given by `f` is represented by `f`. -/
theorem toLp_of_ae_eq (hf : MemLp f (ENNReal.ofReal p) (μ.restrict Ω))
    (hfin : campanatoSeminormPow μ Ω p lam f ≠ ⊤) : toLp (of f hf hfin) =ᵐ[μ.restrict Ω] f := by
  rw [toLp_of]
  exact hf.coeFn_toLp

/-- Every element of the Campanato space is given by its underlying function. -/
@[simp]
theorem of_toLp (f : CampanatoSpace μ Ω p lam F) :
    of (toLp f) (Lp.memLp _) f.campanatoSeminormPow_toLp_ne_top = f :=
  ext (toLp_of_ae_eq _ _)

/-! ### The norm -/

/-- The Campanato norm `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}`. -/
instance instNorm : Norm (CampanatoSpace μ Ω p lam F) where
  norm f := ‖toLp f‖ + (campanatoSeminormPow μ Ω p lam (toLp f) ^ p⁻¹).toReal

/-- The norm of the Campanato space is `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}`. -/
theorem norm_def (f : CampanatoSpace μ Ω p lam F) :
    ‖f‖ = ‖toLp f‖ + (campanatoSeminormPow μ Ω p lam (toLp f) ^ p⁻¹).toReal := (rfl)

/-- The Campanato seminorm of an element of the Campanato space is finite. -/
private theorem rpow_inv_ne_top (f : CampanatoSpace μ Ω p lam F) :
    campanatoSeminormPow μ Ω p lam (toLp f) ^ p⁻¹ ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.2 (zero_le_one.trans (ENNReal.one_le_ofReal.1 hp.out)))
    f.campanatoSeminormPow_toLp_ne_top

private theorem norm_smul_eq (c : ℝ) (f : CampanatoSpace μ Ω p lam F) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hp0 : 0 < p := ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)
  rw [norm_def, norm_def, map_smul, campanatoSeminormPow_congr_ae (Lp.coeFn_smul c _),
    campanatoSeminormPow_const_smul hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ENNReal.rpow_rpow_inv hp0.ne',
    ENNReal.toReal_mul, toReal_eNorm, norm_smul, mul_add]

/-- The norm `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}` makes the Campanato space a normed group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (CampanatoSpace μ Ω p lam F) :=
  let core : NormedSpace.Core ℝ (CampanatoSpace μ Ω p lam F) :=
    { norm_nonneg := fun f ↦ by
        rw [norm_def]
        positivity
      norm_smul := fun c f ↦ by exact norm_smul_eq c f
      norm_triangle := fun f g ↦ by
        have h := campanatoSeminormPow_add_rpow_inv_le (lam := lam)
          (ENNReal.one_le_ofReal.1 hp.out) (Lp.aestronglyMeasurable (toLp f))
          (Lp.aestronglyMeasurable (toLp g))
        rw [← campanatoSeminormPow_congr_ae (Lp.coeFn_add (toLp f) (toLp g))] at h
        have h' := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨f.rpow_inv_ne_top, g.rpow_inv_ne_top⟩) h
        rw [ENNReal.toReal_add f.rpow_inv_ne_top g.rpow_inv_ne_top] at h'
        rw [norm_def, norm_def, norm_def, map_add]
        linarith [norm_add_le (toLp f) (toLp g)]
      norm_eq_zero_iff := fun f ↦ by
        constructor
        · intro hf
          rw [norm_def] at hf
          refine toLp_injective (norm_le_zero_iff.1 ?_ |>.trans (map_zero _).symm)
          linarith [ENNReal.toReal_nonneg
            (a := campanatoSeminormPow μ Ω p lam (toLp f) ^ p⁻¹)]
        · rintro rfl
          have hp0 : 0 < p := ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)
          rw [norm_def, map_zero, campanatoSeminormPow_congr_ae (Lp.coeFn_zero F _ (μ.restrict Ω)),
            campanatoSeminormPow_zero hp0, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)]
          simp }
  NormedAddCommGroup.ofCore core

/-- The Campanato space is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (CampanatoSpace μ Ω p lam F) where
  norm_smul_le c f := by exact (norm_smul_eq c f).le

/-- The extended norm of the Campanato space is `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}`, with both terms in
`ℝ≥0∞`. -/
theorem enorm_def (f : CampanatoSpace μ Ω p lam F) :
    ‖f‖ₑ = eLpNorm (toLp f) (ENNReal.ofReal p) (μ.restrict Ω) +
      campanatoSeminormPow μ Ω p lam (toLp f) ^ p⁻¹ := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal f.rpow_inv_ne_top, ofReal_norm, Lp.eNorm_def]

/-- The extended norm of the element given by a function `f` is `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}`. -/
theorem enorm_of (hf : MemLp f (ENNReal.ofReal p) (μ.restrict Ω))
    (hfin : campanatoSeminormPow μ Ω p lam f ≠ ⊤) :
    ‖of f hf hfin‖ₑ = eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) +
      campanatoSeminormPow μ Ω p lam f ^ p⁻¹ := by
  rw [enorm_def, campanatoSeminormPow_congr_ae (toLp_of_ae_eq hf hfin),
    eLpNorm_congr_ae (toLp_of_ae_eq hf hfin)]

/-- The Campanato norm dominates the norm of `Lᵖ(Ω)`. -/
theorem norm_toLp_le (f : CampanatoSpace μ Ω p lam F) : ‖toLp f‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- The Campanato norm dominates the Campanato seminorm. -/
theorem campanatoSeminormPow_rpow_inv_le_enorm (f : CampanatoSpace μ Ω p lam F) :
    campanatoSeminormPow μ Ω p lam (toLp f) ^ p⁻¹ ≤ ‖f‖ₑ := by
  rw [enorm_def]
  exact le_add_self

/-- The inclusion of the Campanato space into `Lᵖ(Ω)`, as a continuous linear map. -/
def toLpL : CampanatoSpace μ Ω p lam F →L[ℝ] Lp F (ENNReal.ofReal p) (μ.restrict Ω) :=
  toLp.mkContinuous 1 fun f ↦ by simpa using f.norm_toLp_le

@[simp]
theorem toLpL_apply (f : CampanatoSpace μ Ω p lam F) : toLpL f = toLp f := (rfl)

/-- The inclusion of the Campanato space into `Lᵖ(Ω)` has norm at most one. -/
theorem norm_toLpL_le_one : ‖toLpL (μ := μ) (Ω := Ω) (lam := lam) (F := F) (p := p)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **The Campanato space is a Banach space** when its codomain is. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (CampanatoSpace μ Ω p lam F) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- The sequence converges to some `g` in `Lᵖ(Ω)`.
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (toLpL.uniformContinuous.comp_cauchySeq hu)
  have hg' (n : ℕ) : Tendsto (fun m ↦ toLp (u n) - toLp (u m)) atTop (𝓝 (toLp (u n) - g)) :=
    tendsto_const_nhds.sub hg
  -- By lower semicontinuity, bounds on the seminorms of the differences pass to the limit.
  have hlim {ε : ℝ≥0∞} {N : ℕ} (hN : ∀ n ≥ N, ∀ m ≥ N, edist (u n) (u m) ≤ ε) (n : ℕ)
      (hn : N ≤ n) : campanatoSeminormPow μ Ω p lam (toLp (u n) - g) ^ p⁻¹ ≤ ε := by
    refine (lowerSemicontinuous_campanatoSeminormPow_rpow_inv.isClosed_preimage ε).mem_of_tendsto
      (hg' n) (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
    rw [mem_preimage, mem_Iic, ← map_sub]
    exact (campanatoSeminormPow_rpow_inv_le_enorm _).trans
      ((eDist_eq_eNorm_sub _ _).symm.trans_le (hN n hn m hm))
  have hp0 : 0 < p := ENNReal.ofReal_pos.1 (zero_lt_one.trans_le hp.out)
  -- So `g` lies in the Campanato space.
  obtain ⟨v, rfl⟩ : g ∈ (toLp (μ := μ) (Ω := Ω) (lam := lam) (F := F) (p := p)).range := by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu 1 one_pos
    have h := ne_top_of_le_ne_top ENNReal.one_ne_top
      (hlim (fun n hn m hm ↦ (hN n hn m hm).le) N le_rfl)
    rw [Ne, ENNReal.rpow_eq_top_iff_of_pos (inv_pos.2 hp0), ← Ne, ← mem_range_toLp] at h
    simpa using Submodule.sub_mem _ (LinearMap.mem_range_self toLp (u N)) h
  refine ⟨v, tendsto_iff_edist_tendsto_0.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_)⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu (ε / 2) hε2
  filter_upwards [eventually_ge_atTop N, (EMetric.tendsto_nhds.1 hg) (ε / 2) hε2] with n hn hn'
  rw [eDist_eq_eNorm_sub, enorm_def, ← Lp.eNorm_def, map_sub, ← ENNReal.add_halves ε,
    ← eDist_eq_eNorm_sub]
  exact add_le_add hn'.le (hlim (fun n hn m hm ↦ (hN n hn m hm).le) n hn)

/-! ### Large exponents -/

/-- **The Campanato space is trivial for `λ > n + p`**, where `n` is the dimension: on a
preconnected open set its elements are constant. For instance, `TauCeti.CampanatoSpace.of` of a
constant function is such an element when `Ω` has finite measure. -/
theorem exists_toLp_ae_eq_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [CompleteSpace F] {Ω : Set E} (hlam : finrank ℝ E + p < lam) (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (f : CampanatoSpace μ Ω p lam F) :
    ∃ a : F, toLp f =ᵐ[μ.restrict Ω] fun _ ↦ a :=
  (exists_ae_eq_const_iff_campanatoSeminormPow_ne_top hlam (ENNReal.one_le_ofReal.1 hp.out) hΩ hΩc
    ((Lp.memLp _).locallyIntegrable hp.out)).2 f.campanatoSeminormPow_toLp_ne_top

end CampanatoSpace

end TauCeti

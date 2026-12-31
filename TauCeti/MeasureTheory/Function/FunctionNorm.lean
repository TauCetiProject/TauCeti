/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Function.AEEqFun

/-!
# Function norms and the spaces they define

A *function norm* `ρ` on a measure space `(α, μ)` assigns to every almost-everywhere class of
measurable functions `f : α → ℝ≥0∞` a value `ρ f : ℝ≥0∞` such that

* `ρ f = 0` exactly when `f = 0` almost everywhere,
* `ρ (f + g) ≤ ρ f + ρ g`,
* `ρ (c • f) = c * ρ f` for finite constants `c ≥ 0`, and
* `ρ f ≤ ρ g` whenever `f ≤ g` almost everywhere.

Since `ρ` acts on almost-everywhere classes, it is invariant under almost-everywhere equality by
construction. A function norm has the *Fatou property* if `ρ (f n) ↑ ρ f` whenever `f n ↑ f`
almost everywhere. The integral `∫⁻ f ∂μ` is a function norm with the Fatou property
(`TauCeti.FunctionNorm.lintegral`); rearrangement-invariant norms such as the
Marcinkiewicz norms are further examples.

The space `ρ.space` is the subspace of the almost-everywhere quotient `α →ₘ[μ] ℝ` of classes
`f` with `ρ ‖f‖ₑ < ∞`, normed by `‖f‖ = ρ ‖f‖ₑ`. It is a real normed lattice with solid norm for
the almost-everywhere order, and it is complete when `ρ` has the Fatou property (the
Riesz–Fischer theorem for Banach function spaces). Every such space has the countable
interpolation property: if every term of one sequence lies below every term of another, some
element of `ρ.space` lies between the two sequences.

The order instances on `ρ.space` follow `Mathlib/MeasureTheory/Function/LpOrder.lean`
(`MeasureTheory.Lp.instLattice`, `MeasureTheory.Lp.coeFn_le` and
`MeasureTheory.Lp.instHasSolidNorm`).

## Main declarations

* `TauCeti.FunctionNorm`: function norms on `μ`.
* `TauCeti.FunctionNorm.ae_lt_top`: a class of finite function norm is finite almost
  everywhere.
* `TauCeti.FunctionNorm.HasFatouProperty`: the Fatou property, and its consequence
  `TauCeti.FunctionNorm.HasFatouProperty.map_le_tsum`, countable subadditivity.
* `TauCeti.FunctionNorm.lintegral`: the integral as a function norm.
* `TauCeti.FunctionNorm.space`: the space `E_ρ(μ)` of real classes of finite norm, with
  its `NormedAddCommGroup`, `NormedSpace ℝ`, `Lattice`, `IsOrderedAddMonoid`,
  `IsOrderedModule ℝ` and `HasSolidNorm` instances.
* `TauCeti.FunctionNorm.ae_eq_zero_or_eq_zero_of_abs_inf_abs_eq_zero`: lattice-disjoint
  elements of `ρ.space` have almost everywhere disjoint supports, with converse
  `TauCeti.FunctionNorm.abs_inf_abs_eq_zero_of_ae_eq_zero_or_eq_zero`.
* `TauCeti.FunctionNorm.completeSpace_space`: completeness under the Fatou property.
* `TauCeti.FunctionNorm.exists_between_of_forall_le`: countable interpolation.

## References

* A. C. Zaanen, *Integration*, North-Holland, 1967, Chapter 15.
* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 1,
  Definition 1.1 and Theorem 1.6.
* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Definitions 3.1 and 3.3 and Lemmas 3.2 and 3.4.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A **function norm** on a measure space `(α, μ)`: a map `ρ` from almost-everywhere classes of
`ℝ≥0∞`-valued functions to `ℝ≥0∞` that vanishes exactly at zero, is subadditive, positively
homogeneous for finite constants, and monotone for the almost-everywhere order. -/
structure FunctionNorm (μ : Measure α) where
  /-- The value of the function norm at a class of nonnegative functions. -/
  toFun : (α →ₘ[μ] ℝ≥0∞) → ℝ≥0∞
  eq_zero_iff' (f : α →ₘ[μ] ℝ≥0∞) : toFun f = 0 ↔ f = 0
  add_le' (f g : α →ₘ[μ] ℝ≥0∞) : toFun (f + g) ≤ toFun f + toFun g
  smul' (c : ℝ≥0) (f : α →ₘ[μ] ℝ≥0∞) : toFun (c • f) = c * toFun f
  mono' : Monotone toFun

namespace FunctionNorm

instance : FunLike (FunctionNorm μ) (α →ₘ[μ] ℝ≥0∞) ℝ≥0∞ where
  coe := FunctionNorm.toFun
  coe_injective ρ ρ' h := by cases ρ; cases ρ'; congr

variable {ρ : FunctionNorm μ} {f g : α →ₘ[μ] ℝ≥0∞}

@[ext]
theorem ext {ρ ρ' : FunctionNorm μ} (h : ∀ f, ρ f = ρ' f) : ρ = ρ' :=
  DFunLike.ext _ _ h

@[simp]
theorem toFun_eq_coe : ρ.toFun = ⇑ρ :=
  (rfl)

@[simp]
theorem coe_mk (F : (α →ₘ[μ] ℝ≥0∞) → ℝ≥0∞) (h₁ h₂ h₃ h₄) :
    ⇑(⟨F, h₁, h₂, h₃, h₄⟩ : FunctionNorm μ) = F :=
  (rfl)

@[simp]
theorem eq_zero_iff : ρ f = 0 ↔ f = 0 :=
  ρ.eq_zero_iff' f

@[simp]
theorem map_zero (ρ : FunctionNorm μ) : ρ (0 : α →ₘ[μ] ℝ≥0∞) = 0 :=
  eq_zero_iff.2 rfl

theorem map_add_le (ρ : FunctionNorm μ) (f g : α →ₘ[μ] ℝ≥0∞) : ρ (f + g) ≤ ρ f + ρ g :=
  ρ.add_le' f g

@[simp]
theorem map_smul (ρ : FunctionNorm μ) (c : ℝ≥0) (f : α →ₘ[μ] ℝ≥0∞) : ρ (c • f) = c * ρ f :=
  ρ.smul' c f

theorem monotone (ρ : FunctionNorm μ) : Monotone ρ :=
  ρ.mono'

@[gcongr]
theorem map_mono (h : f ≤ g) : ρ f ≤ ρ g :=
  ρ.mono' h

/-- A class of nonnegative functions with finite function norm is finite almost everywhere. -/
theorem ae_lt_top (hf : ρ f ≠ ∞) : ∀ᵐ x ∂μ, f x < ∞ := by
  set A := {x | f x = ∞}
  have hA : AEStronglyMeasurable (A.indicator fun _ ↦ (1 : ℝ≥0∞)) μ :=
    (measurable_const.indicator (f.measurable (measurableSet_singleton ∞))).aestronglyMeasurable
  set χ : α →ₘ[μ] ℝ≥0∞ := AEEqFun.mk _ hA
  have hχ (n : ℕ) : (n : ℝ≥0∞) * ρ χ ≤ ρ f := by
    have : (n : ℝ≥0) • χ ≤ f := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_smul (n : ℝ≥0) χ, AEEqFun.coeFn_mk _ hA] with x h₁ h₂
      rw [h₁, Pi.smul_apply, h₂]
      by_cases hx : f x = ∞ <;> simp [A, hx, Set.indicator]
    simpa using map_mono (ρ := ρ) this
  have h0 : χ = 0 := by
    refine (eq_zero_iff (ρ := ρ)).1 (by_contra fun h ↦ ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h hf
    exact (hχ n).not_gt hn
  filter_upwards [AEEqFun.coeFn_mk _ hA, AEEqFun.coeFn_zero (μ := μ) (β := ℝ≥0∞)] with x h₁ h₂
  rw [← h0, h₁] at h₂
  by_contra hx
  simp [A, Set.indicator, top_le_iff.1 (not_lt.1 hx)] at h₂

/-! ### The Fatou property -/

/-- A function norm has the **Fatou property** when `ρ (f n) ↑ ρ g` whenever the classes `f n`
increase almost everywhere to `g`. -/
def HasFatouProperty (ρ : FunctionNorm μ) : Prop :=
  ∀ ⦃f : ℕ → α →ₘ[μ] ℝ≥0∞⦄ ⦃g : α →ₘ[μ] ℝ≥0∞⦄,
    Monotone f → (∀ᵐ x ∂μ, g x = ⨆ n, f n x) → ρ g = ⨆ n, ρ (f n)

theorem hasFatouProperty_iff : ρ.HasFatouProperty ↔
    ∀ ⦃f : ℕ → α →ₘ[μ] ℝ≥0∞⦄ ⦃g : α →ₘ[μ] ℝ≥0∞⦄,
      Monotone f → (∀ᵐ x ∂μ, g x = ⨆ n, f n x) → ρ g = ⨆ n, ρ (f n) :=
  Iff.rfl

theorem HasFatouProperty.map_eq_iSup (hρ : ρ.HasFatouProperty) {f : ℕ → α →ₘ[μ] ℝ≥0∞}
    (hf : Monotone f) (hg : ∀ᵐ x ∂μ, g x = ⨆ n, f n x) : ρ g = ⨆ n, ρ (f n) :=
  hρ hf hg

/-- A function norm with the Fatou property is countably subadditive. -/
theorem HasFatouProperty.map_le_tsum (hρ : ρ.HasFatouProperty) {f : ℕ → α →ₘ[μ] ℝ≥0∞}
    (hg : ∀ᵐ x ∂μ, g x = ∑' n, f n x) : ρ g ≤ ∑' n, ρ (f n) := by
  have hmono : Monotone fun N ↦ ∑ i ∈ Finset.range N, f i := fun M N hMN ↦ by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_finsetSum (Finset.range M) f,
      AEEqFun.coeFn_finsetSum (Finset.range N) f] with x h₁ h₂
    simpa [h₁, h₂] using Finset.sum_le_sum_of_subset (Finset.range_mono hMN)
  rw [hρ.map_eq_iSup hmono (g := g), ENNReal.tsum_eq_iSup_nat]
  · exact iSup_mono fun N ↦ Finset.le_sum_of_subadditive ρ ρ.map_zero.le ρ.map_add_le _ _
  · filter_upwards [hg, ae_all_iff.2 fun N ↦ AEEqFun.coeFn_finsetSum (Finset.range N) f]
      with x hx hN
    simp [hx, hN, ENNReal.tsum_eq_iSup_nat]

/-! ### The integral as a function norm -/

/-- The integral `f ↦ ∫⁻ f ∂μ` as a function norm. -/
def lintegral (μ : Measure α) : FunctionNorm μ where
  toFun := AEEqFun.lintegral
  eq_zero_iff' _ := AEEqFun.lintegral_eq_zero_iff
  add_le' f g := (AEEqFun.lintegral_add f g).le
  smul' c f := by
    induction f using AEEqFun.induction_on with
    | H f hf =>
      simp only [AEEqFun.smul_mk, AEEqFun.lintegral_mk, Pi.smul_apply, ENNReal.smul_def,
        smul_eq_mul]
      exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  mono' _ _ := AEEqFun.lintegral_mono

@[simp]
theorem lintegral_apply (f : α →ₘ[μ] ℝ≥0∞) : lintegral μ f = ∫⁻ x, f x ∂μ :=
  (AEEqFun.lintegral_coeFn f).symm

/-- The integral has the Fatou property, by the monotone convergence theorem. -/
theorem hasFatouProperty_lintegral : (lintegral μ).HasFatouProperty := by
  intro f g hf hg
  simp only [lintegral_apply]
  rw [lintegral_congr_ae hg]
  exact lintegral_iSup' (fun n ↦ (f n).aemeasurable) (AEEqFun.ae_monotone_coeFn hf)

/-! ### The norm of a real class -/

variable (ρ) in
/-- The function norm `ρ ‖f‖ₑ` of the modulus of a real class `f`. -/
def eNormOf (f : α →ₘ[μ] ℝ) : ℝ≥0∞ :=
  ρ (f.comp (‖·‖ₑ) continuous_eNorm)

theorem eNormOf_def (f : α →ₘ[μ] ℝ) : ρ.eNormOf f = ρ (f.comp (‖·‖ₑ) continuous_eNorm) :=
  (rfl)

/-- The class `‖f‖ₑ` is represented almost everywhere by `x ↦ ‖f x‖ₑ`. -/
private theorem coeFn_comp_eNorm (f : α →ₘ[μ] ℝ) :
    ⇑(f.comp (‖·‖ₑ) continuous_eNorm) =ᵐ[μ] fun x ↦ ‖f x‖ₑ :=
  AEEqFun.coeFn_comp _ continuous_eNorm f

/-- `ρ ‖f‖ₑ ≤ ρ g` when `‖f‖ₑ ≤ g` almost everywhere. -/
theorem eNormOf_le_of_ae {f : α →ₘ[μ] ℝ} (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ g x) : ρ.eNormOf f ≤ ρ g := by
  refine map_mono ?_
  rw [← AEEqFun.coeFn_le]
  filter_upwards [hfg, coeFn_comp_eNorm f] with x hx hf
  rwa [hf]

theorem eNormOf_le_add_of_ae {f g h : α →ₘ[μ] ℝ} (hfgh : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖ + ‖h x‖) :
    ρ.eNormOf f ≤ ρ.eNormOf g + ρ.eNormOf h := by
  refine (eNormOf_le_of_ae ?_).trans (ρ.map_add_le _ _)
  filter_upwards [hfgh, coeFn_comp_eNorm g, coeFn_comp_eNorm h,
    AEEqFun.coeFn_add (g.comp (‖·‖ₑ) continuous_eNorm) (h.comp (‖·‖ₑ) continuous_eNorm)]
    with x hx hg hh hgh
  simpa only [hgh, Pi.add_apply, hg, hh, ENNReal.ofReal_add, norm_nonneg, _root_.ofReal_norm]
    using ENNReal.ofReal_le_ofReal hx

theorem eNormOf_mono_ae {f g : α →ₘ[μ] ℝ} (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    ρ.eNormOf f ≤ ρ.eNormOf g :=
  eNormOf_le_of_ae <| by
    filter_upwards [hfg, coeFn_comp_eNorm g] with x hx hg
    simpa only [hg, _root_.ofReal_norm] using ENNReal.ofReal_le_ofReal hx

theorem eNormOf_add_le (f g : α →ₘ[μ] ℝ) : ρ.eNormOf (f + g) ≤ ρ.eNormOf f + ρ.eNormOf g :=
  eNormOf_le_add_of_ae <| by
    filter_upwards [AEEqFun.coeFn_add f g] with x hx
    simpa [hx] using norm_add_le (f x) (g x)

/-- `ρ ‖f + g‖ₑ ≤ ρ (‖f‖ₑ + ‖g‖ₑ)`: the triangle inequality before applying the subadditivity of
`ρ`. -/
theorem eNormOf_add_le_map_add (f g : α →ₘ[μ] ℝ) :
    ρ.eNormOf (f + g) ≤ ρ (f.comp (‖·‖ₑ) continuous_eNorm + g.comp (‖·‖ₑ) continuous_eNorm) :=
  eNormOf_le_of_ae <| by
    filter_upwards [AEEqFun.coeFn_add f g, coeFn_comp_eNorm f, coeFn_comp_eNorm g,
      AEEqFun.coeFn_add (f.comp (‖·‖ₑ) continuous_eNorm) (g.comp (‖·‖ₑ) continuous_eNorm)]
      with x hfg hf hg hsum
    rw [hfg, hsum, Pi.add_apply, Pi.add_apply, hf, hg]
    exact eNorm_add_le _ _

@[simp]
theorem eNormOf_eq_zero_iff {f : α →ₘ[μ] ℝ} : ρ.eNormOf f = 0 ↔ f = 0 := by
  rw [eNormOf, eq_zero_iff, AEEqFun.ext_iff, AEEqFun.ext_iff]
  refine eventually_congr ?_
  filter_upwards [coeFn_comp_eNorm f,
    AEEqFun.coeFn_zero (μ := μ) (β := ℝ≥0∞), AEEqFun.coeFn_zero (μ := μ) (β := ℝ)]
    with x h₁ h₂ h₃
  simp [h₁, h₂, h₃]

@[simp]
theorem eNormOf_zero : ρ.eNormOf 0 = 0 :=
  eNormOf_eq_zero_iff.2 rfl

@[simp]
theorem eNormOf_smul (c : ℝ) (f : α →ₘ[μ] ℝ) : ρ.eNormOf (c • f) = ‖c‖ₑ * ρ.eNormOf f := by
  rw [eNormOf, eNormOf, eNorm_eq_nnNorm c, ← map_smul]
  congr 1
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_comp_eNorm (c • f), AEEqFun.coeFn_smul c f,
    AEEqFun.coeFn_smul ‖c‖₊ (f.comp (‖·‖ₑ) continuous_eNorm), coeFn_comp_eNorm f]
    with x h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, Pi.smul_apply]
  simp [ENNReal.smul_def, eNorm_eq_nnNorm]

@[simp]
theorem eNormOf_neg (f : α →ₘ[μ] ℝ) : ρ.eNormOf (-f) = ρ.eNormOf f := by
  simpa using eNormOf_smul (ρ := ρ) (-1) f

/-! ### The space of a function norm -/

variable (ρ) in
/-- The space `E_ρ(μ)` of a function norm: real almost-everywhere classes `f` with
`ρ ‖f‖ₑ < ∞`. -/
def space : Submodule ℝ (α →ₘ[μ] ℝ) where
  carrier := {f | ρ.eNormOf f < ∞}
  add_mem' {f g} hf hg := (eNormOf_add_le f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  zero_mem' := by simp
  smul_mem' c f hf := by
    simpa [eNormOf_smul] using ENNReal.mul_lt_top eNorm_lt_top hf

theorem mem_space_iff {f : α →ₘ[μ] ℝ} : f ∈ ρ.space ↔ ρ.eNormOf f < ∞ :=
  Iff.rfl

/-- A nonnegative extended-real class of finite function norm is represented by a
nonnegative element of the real function space, with the same function norm. -/
theorem exists_mem_space_of_map_lt_top (hf : ρ f < ∞) :
    ∃ v : ρ.space, (∀ᵐ x ∂μ, 0 ≤ v.val x) ∧ (fun x ↦ ‖v.val x‖ₑ) =ᵐ[μ] f ∧
      ρ.eNormOf v.val = ρ f := by
  let v : α →ₘ[μ] ℝ := AEEqFun.mk (fun x ↦ (f x).toReal)
    f.aemeasurable.ennreal_toReal.aestronglyMeasurable
  have hv : ⇑v =ᵐ[μ] fun x ↦ (f x).toReal := AEEqFun.coeFn_mk _ _
  have hnorm : (fun x ↦ ‖v x‖ₑ) =ᵐ[μ] f := by
    filter_upwards [hv, ae_lt_top hf.ne] with x hx hfin
    simp only [hx, Real.eNorm_toReal hfin.ne]
  have he : ρ.eNormOf v = ρ f := by
    rw [eNormOf_def, AEEqFun.ext ((coeFn_comp_eNorm v).trans hnorm)]
  exact ⟨⟨v, mem_space_iff.2 (he.symm ▸ hf)⟩,
    hv.mono (fun _ hx ↦ hx ▸ ENNReal.toReal_nonneg), hnorm, he⟩

theorem mem_space_of_ae_norm_le_add {f g h : α →ₘ[μ] ℝ} (hg : g ∈ ρ.space) (hh : h ∈ ρ.space)
    (hfgh : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖ + ‖h x‖) : f ∈ ρ.space :=
  (eNormOf_le_add_of_ae hfgh).trans_lt (ENNReal.add_lt_top.2 ⟨hg, hh⟩)

theorem eNormOf_lt_top (f : ρ.space) : ρ.eNormOf f < ∞ :=
  f.property

instance : Norm ρ.space :=
  ⟨fun f ↦ (ρ.eNormOf f).toReal⟩

theorem norm_def (f : ρ.space) : ‖f‖ = (ρ.eNormOf f).toReal :=
  (rfl)

theorem ofReal_norm_eq_eNormOf (f : ρ.space) : ENNReal.ofReal ‖f‖ = ρ.eNormOf f :=
  ENNReal.ofReal_toReal (eNormOf_lt_top f).ne

instance : NormedAddCommGroup ρ.space :=
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (‖·‖)
        map_zero' := by simp [norm_def]
        neg' f := by simp [norm_def]
        add_le' f g := by
          simp only [norm_def, Submodule.coe_add]
          rw [← ENNReal.toReal_add (eNormOf_lt_top f).ne (eNormOf_lt_top g).ne]
          exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨eNormOf_lt_top f, eNormOf_lt_top g⟩).ne
            (eNormOf_add_le _ _)
        eq_zero_of_map_eq_zero' f hf := by
          rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
          exact Subtype.ext <| eNormOf_eq_zero_iff.1 <| hf.resolve_right (eNormOf_lt_top f).ne }
    with }

instance : NormedSpace ℝ ρ.space where
  norm_smul_le c f := by
    simp [norm_def, eNormOf_smul, ENNReal.toReal_mul]

/-! ### Order structure -/

instance : Lattice ρ.space :=
  Subtype.lattice
    (fun {f g} hf hg ↦ mem_space_of_ae_norm_le_add hf hg <| by
      filter_upwards [AEEqFun.coeFn_sup f g] with x hx
      simpa [hx] using norm_sup_le_add (f x) (g x))
    (fun {f g} hf hg ↦ mem_space_of_ae_norm_le_add hf hg <| by
      filter_upwards [AEEqFun.coeFn_inf f g] with x hx
      simpa [hx] using norm_inf_le_add (f x) (g x))

@[simp, norm_cast]
theorem coe_sup (f g : ρ.space) :
    ((f ⊔ g : ρ.space) : α →ₘ[μ] ℝ) = (f : α →ₘ[μ] ℝ) ⊔ (g : α →ₘ[μ] ℝ) :=
  (rfl)

@[simp, norm_cast]
theorem coe_inf (f g : ρ.space) :
    ((f ⊓ g : ρ.space) : α →ₘ[μ] ℝ) = (f : α →ₘ[μ] ℝ) ⊓ (g : α →ₘ[μ] ℝ) :=
  (rfl)

@[simp]
theorem coe_abs (f : ρ.space) : ((|f| : ρ.space) : α →ₘ[μ] ℝ) = |(f : α →ₘ[μ] ℝ)| := by
  simp [abs]

theorem coeFn_le {f g : ρ.space} : (f : α → ℝ) ≤ᵐ[μ] g ↔ f ≤ g := by
  rw [← Subtype.coe_le_coe, ← AEEqFun.coeFn_le]

theorem coeFn_nonneg {f : ρ.space} : 0 ≤ᵐ[μ] (f : α → ℝ) ↔ 0 ≤ f := by
  rw [← coeFn_le, Submodule.coe_zero]
  exact ⟨AEEqFun.coeFn_zero.trans_le, AEEqFun.coeFn_zero.symm.trans_le⟩

theorem coeFn_sup (f g : ρ.space) : ((f ⊔ g : ρ.space) : α → ℝ) =ᵐ[μ] (f : α → ℝ) ⊔ g :=
  AEEqFun.coeFn_sup _ _

theorem coeFn_inf (f g : ρ.space) : ((f ⊓ g : ρ.space) : α → ℝ) =ᵐ[μ] (f : α → ℝ) ⊓ g :=
  AEEqFun.coeFn_inf _ _

theorem coeFn_abs (f : ρ.space) : ((|f| : ρ.space) : α → ℝ) =ᵐ[μ] fun x ↦ |(f : α → ℝ) x| := by
  rw [coe_abs]
  exact AEEqFun.coeFn_abs _

/-- A finite linear combination in `ρ.space` is almost everywhere the pointwise linear
combination of representatives. -/
theorem coeFn_finsetSum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ρ.space) :
    ((∑ i ∈ s, c i • f i : ρ.space) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * (f i : α → ℝ) x := by
  have hcoe : ((∑ i ∈ s, c i • f i : ρ.space) : α →ₘ[μ] ℝ) =
      ∑ i ∈ s, c i • ((f i : ρ.space) : α →ₘ[μ] ℝ) := by
    simp
  filter_upwards [AEEqFun.coeFn_finsetSum s fun i ↦ c i • ((f i : ρ.space) : α →ₘ[μ] ℝ),
    (eventually_all_finset s).2 fun i _ ↦ AEEqFun.coeFn_smul (c i) ((f i : ρ.space) : α →ₘ[μ] ℝ)]
    with x hsum hsmul
  rw [hcoe, hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hsmul i hi, Pi.smul_apply, smul_eq_mul]

/-- Elements `f` and `g` of `ρ.space` with `|f| ⊓ |g| = 0` have almost everywhere disjoint
supports. -/
theorem ae_eq_zero_or_eq_zero_of_abs_inf_abs_eq_zero {f g : ρ.space} (hfg : |f| ⊓ |g| = 0) :
    ∀ᵐ x ∂μ, (f : α → ℝ) x = 0 ∨ (g : α → ℝ) x = 0 := by
  have h0 : ((|f| ⊓ |g| : ρ.space) : α → ℝ) =ᵐ[μ] 0 := by
    rw [hfg, Submodule.coe_zero]
    exact AEEqFun.coeFn_zero
  filter_upwards [h0, coeFn_inf |f| |g|, coeFn_abs f, coeFn_abs g] with x h0 hinf hf hg
  rw [hinf, Pi.inf_apply, hf, hg, Pi.zero_apply] at h0
  rcases le_total |(f : α → ℝ) x| |(g : α → ℝ) x| with hle | hle
  · exact Or.inl (abs_eq_zero.1 ((inf_eq_left.2 hle).symm.trans h0))
  · exact Or.inr (abs_eq_zero.1 ((inf_eq_right.2 hle).symm.trans h0))

instance : IsOrderedAddMonoid ρ.space where
  add_le_add_left f g hfg h := by
    rw [← coeFn_le] at hfg ⊢
    filter_upwards [hfg, AEEqFun.coeFn_add (f : α →ₘ[μ] ℝ) h,
      AEEqFun.coeFn_add (g : α →ₘ[μ] ℝ) h] with x hx h₁ h₂
    simp only [Submodule.coe_add, h₁, h₂, Pi.add_apply]
    exact add_le_add_left hx _

/-- Elements `f` and `g` of `ρ.space` with almost everywhere disjoint supports have
`|f| ⊓ |g| = 0`. -/
theorem abs_inf_abs_eq_zero_of_ae_eq_zero_or_eq_zero {f g : ρ.space}
    (h : ∀ᵐ x ∂μ, (f : α → ℝ) x = 0 ∨ (g : α → ℝ) x = 0) : |f| ⊓ |g| = 0 := by
  refine le_antisymm ?_ (le_inf (abs_nonneg f) (abs_nonneg g))
  rw [← coeFn_le, Submodule.coe_zero]
  filter_upwards [coeFn_inf |f| |g|, coeFn_abs f, coeFn_abs g,
    AEEqFun.coeFn_zero (μ := μ) (β := ℝ), h] with x hinf hf hg h0 hx
  rw [hinf, h0, Pi.inf_apply, hf, hg, Pi.zero_apply]
  rcases hx with hx | hx
  · exact inf_le_left.trans (by rw [hx, abs_zero])
  · exact inf_le_right.trans (by rw [hx, abs_zero])

instance : IsOrderedModule ℝ ρ.space where
  smul_le_smul_of_nonneg_left c hc f g hfg := by
    rw [← coeFn_le] at hfg ⊢
    filter_upwards [hfg, AEEqFun.coeFn_smul c (f : α →ₘ[μ] ℝ),
      AEEqFun.coeFn_smul c (g : α →ₘ[μ] ℝ)] with x hx h₁ h₂
    simp only [Submodule.coe_smul, h₁, h₂, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hx hc
  smul_le_smul_of_nonneg_right f hf c d hcd := by
    rw [← coeFn_le] at hf ⊢
    filter_upwards [hf, AEEqFun.coeFn_smul c (f : α →ₘ[μ] ℝ),
      AEEqFun.coeFn_smul d (f : α →ₘ[μ] ℝ), AEEqFun.coeFn_zero (μ := μ) (β := ℝ)]
      with x hx h₁ h₂ h₃
    simp only [Submodule.coe_smul, h₁, h₂, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcd (by simpa [h₃] using hx)

instance : HasSolidNorm ρ.space where
  solid f g hfg := by
    rw [← coeFn_le] at hfg
    rw [norm_def, norm_def, ENNReal.toReal_le_toReal (eNormOf_lt_top f).ne (eNormOf_lt_top g).ne]
    refine eNormOf_mono_ae ?_
    filter_upwards [hfg, coeFn_abs f, coeFn_abs g] with x hx hf hg
    rw [hf, hg] at hx
    simpa [Real.norm_eq_abs] using hx

/-! ### Completeness -/

/-- Under the Fatou property, `ρ (∑ ‖f n‖ₑ) ≤ ∑ ρ ‖f n‖ₑ`. -/
private theorem HasFatouProperty.map_le_tsum_eNormOf (hρ : ρ.HasFatouProperty)
    {f : ℕ → α →ₘ[μ] ℝ} (hg : ∀ᵐ x ∂μ, g x = ∑' n, ‖f n x‖ₑ) :
    ρ g ≤ ∑' n, ρ.eNormOf (f n) :=
  hρ.map_le_tsum <| by
    filter_upwards [hg, ae_all_iff.2 fun n ↦ AEEqFun.coeFn_comp _ continuous_eNorm (f n)]
      with x hx hn
    simp [hx, hn]

/-- The **Riesz–Fischer theorem** for function norms: the space of a function norm with the
Fatou property is complete. -/
theorem completeSpace_space (hρ : ρ.HasFatouProperty) : CompleteSpace ρ.space := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  set F : ℕ → α → ℝ := fun n ↦ (u n : α →ₘ[μ] ℝ)
  -- The tails `∑' n, ‖F (n + N)‖ₑ` have norm at most the tails of `∑' n, ‖u n‖`.
  have hmeas (N : ℕ) : AEStronglyMeasurable (fun x ↦ ∑' n, ‖F (n + N) x‖ₑ) μ :=
    (Measurable.tsum fun n ↦ (u (n + N) : α →ₘ[μ] ℝ).measurable.eNorm).aestronglyMeasurable
  have htail (N : ℕ) : ρ (AEEqFun.mk _ (hmeas N)) ≤ ENNReal.ofReal (∑' n, ‖u (n + N)‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ((summable_nat_add_iff N).2 hu)]
    simp_rw [ofReal_norm_eq_eNormOf]
    exact hρ.map_le_tsum_eNormOf (AEEqFun.coeFn_mk _ _)
  -- Hence the series `∑ F n` converges absolutely almost everywhere.
  have hsum : ∀ᵐ x ∂μ, Summable fun n ↦ F n x := by
    filter_upwards [ae_lt_top ((htail 0).trans_lt ENNReal.ofReal_lt_top).ne,
      AEEqFun.coeFn_mk _ (hmeas 0)] with x hx h
    rw [h] at hx
    exact Summable.of_nnNorm <| ENNReal.tsum_coe_ne_top_iff_summable.1 <| by
      simpa only [eNorm_eq_nnNorm, add_zero] using hx.ne
  set L : α → ℝ := fun x ↦ ∑' n, F n x
  have hL : AEStronglyMeasurable L μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (Finset.measurable_sum (Finset.range N) fun i _ ↦
        (u i : α →ₘ[μ] ℝ).measurable).aestronglyMeasurable)
      (hsum.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat)
  -- The distance from the sum `L` to the partial sums is at most the tails.
  have hdist (N : ℕ) : ρ.eNormOf (AEEqFun.mk L hL - ∑ i ∈ Finset.range N, (u i : α →ₘ[μ] ℝ)) ≤
      ENNReal.ofReal (∑' n, ‖u (n + N)‖) := by
    refine (eNormOf_le_of_ae ?_).trans (htail N)
    filter_upwards [hsum,
      AEEqFun.coeFn_sub (AEEqFun.mk L hL) (∑ i ∈ Finset.range N, (u i : α →ₘ[μ] ℝ)),
      AEEqFun.coeFn_mk L hL, AEEqFun.coeFn_finsetSum (Finset.range N) fun i ↦ (u i : α →ₘ[μ] ℝ),
      AEEqFun.coeFn_mk _ (hmeas N)] with x hx h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, Pi.sub_apply, Finset.sum_apply]
    have : L x - ∑ i ∈ Finset.range N, F i x = ∑' n, F (n + N) x := by
      simp only [L]
      rw [← hx.sum_add_tsum_nat_add N, add_sub_cancel_left]
    exact (congrArg (‖·‖ₑ) this).le.trans eNorm_tsum_le_tsum_eNorm
  have hmem : AEEqFun.mk L hL ∈ ρ.space :=
    mem_space_iff.2 <| by simpa using (hdist 0).trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨_, hmem⟩, tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (tendsto_sum_nat_add fun n ↦ ‖u n‖)⟩
  rw [norm_sub_rev, norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _) (by simpa using hdist N)

/-! ### Countable interpolation -/

/-- **Countable interpolation**: if every term of a countable family `u` lies below every term of
a countable family `v`, then some element of `ρ.space` lies above every `u i` and below every
`v j`. -/
theorem exists_between_of_forall_le {ι κ : Type*} [Countable ι] [Countable κ] [Nonempty ι]
    [Nonempty κ] {u : ι → ρ.space} {v : κ → ρ.space} (huv : ∀ i j, u i ≤ v j) :
    (upperBounds (range u) ∩ lowerBounds (range v)).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hle : ∀ᵐ x ∂μ, ∀ i j, (u i : α →ₘ[μ] ℝ) x ≤ (v j : α →ₘ[μ] ℝ) x :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ coeFn_le.2 (huv i j)
  set W : α → ℝ := fun x ↦ ⨆ i, (u i : α →ₘ[μ] ℝ) x
  have hW : AEStronglyMeasurable W μ :=
    (Measurable.iSup fun i ↦ (u i : α →ₘ[μ] ℝ).measurable).aestronglyMeasurable
  have hu (i : ι) : (u i : α →ₘ[μ] ℝ) ≤ AEEqFun.mk W hW := by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [hle, AEEqFun.coeFn_mk W hW] with x hx h
    rw [h]
    exact le_ciSup ⟨_, forall_mem_range.2 fun i ↦ hx i j₀⟩ i
  have hv (j : κ) : AEEqFun.mk W hW ≤ (v j : α →ₘ[μ] ℝ) := by
    rw [← AEEqFun.coeFn_le]
    filter_upwards [hle, AEEqFun.coeFn_mk W hW] with x hx h
    rw [h]
    exact ciSup_le fun i ↦ hx i j
  have hmem : AEEqFun.mk W hW ∈ ρ.space := by
    refine mem_space_of_ae_norm_le_add (u i₀).property (v j₀).property ?_
    filter_upwards [AEEqFun.coeFn_le.2 (hu i₀), AEEqFun.coeFn_le.2 (hv j₀)] with x h₁ h₂
    simp only [Real.norm_eq_abs]
    exact (abs_le_max_abs_abs h₁ h₂).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  exact ⟨⟨_, hmem⟩, forall_mem_range.2 hu, forall_mem_range.2 hv⟩

end FunctionNorm

end TauCeti

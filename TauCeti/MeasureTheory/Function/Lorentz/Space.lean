/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Lorentz spaces

For a measure `μ` on `α`, a normed group `E` and exponents `p, q ∈ [0, ∞]`, the **Lorentz space**
`TauCeti.Lorentz E p q μ` is the additive subgroup of the almost-everywhere quotient `α →ₘ[μ] E`
consisting of the classes `f` with finite Lorentz gauge `‖f‖_{p, q} = TauCeti.eLorentzNorm f p q μ`.
It carries the norm `‖f‖ = ‖f‖_{p, q}` for all exponents. For secondary exponent `q = 1` and
`1 ≤ p ≤ ∞` the gauge is subadditive (`TauCeti.eLorentzNorm_one_add_le`) and definite
(`TauCeti.eLorentzNorm_eq_zero_iff`), so `Lorentz E p 1 μ` is a normed group, and a normed space
over the scalars of `E`. This is the space `L^{p, 1}(μ; E)` through which operators dominated by
the gauge `‖·‖_{p, 1}` factor.

The construction follows that of `MeasureTheory.Lp`. Unlike `TauCeti.FunctionNorm.space`, which
consists of real-valued classes, `Lorentz E p q μ` takes values in an arbitrary normed group, as
needed for operators on spaces of complex or vector-valued continuous functions.

## Main declarations

* `TauCeti.Lorentz`: the Lorentz space `L^{p, q}(μ; E)` as an additive subgroup of `α →ₘ[μ] E`.
* `TauCeti.MemLorentz.toLorentz`: the class of a function of `L^{p, q}(μ; E)`.
* `TauCeti.Lorentz.norm_def`: the norm is the Lorentz gauge.
* `TauCeti.Lorentz.instNormedAddCommGroup`, `TauCeti.Lorentz.instNormedSpace`: the normed space
  structure of `L^{p, 1}(μ; E)` for `1 ≤ p`.

## References

* R. A. Hunt, *On L(p, q) spaces*, Enseign. Math. (2) **12** (1966), 249–276.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., GTM 249, Springer, 2014, §1.4.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E] {p q : ℝ≥0∞}
  {μ : Measure α}

variable (E p q μ) in
/-- The **Lorentz space** `L^{p, q}(μ; E)`: the additive subgroup of almost-everywhere classes
`f : α →ₘ[μ] E` with finite Lorentz gauge `‖f‖_{p, q}`. -/
def Lorentz : AddSubgroup (α →ₘ[μ] E) where
  carrier := {f | MemLorentz f p q μ}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, memLorentz_congr_ae AEEqFun.coeFn_zero]
    exact MemLorentz.zero
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, memLorentz_congr_ae (AEEqFun.coeFn_add f g)]
    exact MemLorentz.add hf hg
  neg_mem' {f} hf := by
    rw [Set.mem_ofPred_eq, memLorentz_congr_ae (AEEqFun.coeFn_neg f)]
    exact MemLorentz.neg hf

/-- The element of `Lorentz E p q μ` given by a function of `L^{p, q}(μ; E)`. -/
def MemLorentz.toLorentz (f : α → E) (hf : MemLorentz f p q μ) : Lorentz E p q μ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, (memLorentz_congr_ae (AEEqFun.coeFn_mk _ _)).2 hf⟩

theorem MemLorentz.coeFn_toLorentz {f : α → E} (hf : MemLorentz f p q μ) :
    hf.toLorentz f =ᵐ[μ] f :=
  AEEqFun.coeFn_mk _ _

namespace Lorentz

instance instCoeFun : CoeFun (Lorentz E p q μ) (fun _ ↦ α → E) :=
  ⟨fun f ↦ ((f : α →ₘ[μ] E) : α → E)⟩

@[ext high]
theorem ext {f g : Lorentz E p q μ} (h : f =ᵐ[μ] g) : f = g := by
  ext
  exact h

theorem mem_Lorentz_iff_memLorentz {f : α →ₘ[μ] E} : f ∈ Lorentz E p q μ ↔ MemLorentz f p q μ :=
  Iff.rfl

protected theorem memLorentz (f : Lorentz E p q μ) : MemLorentz f p q μ :=
  f.prop

theorem eLorentzNorm_lt_top (f : Lorentz E p q μ) : eLorentzNorm f p q μ < ∞ :=
  (Lorentz.memLorentz f).eLorentzNorm_lt_top

theorem eLorentzNorm_ne_top (f : Lorentz E p q μ) : eLorentzNorm f p q μ ≠ ∞ :=
  (Lorentz.memLorentz f).eLorentzNorm_ne_top

@[fun_prop]
protected theorem stronglyMeasurable (f : Lorentz E p q μ) : StronglyMeasurable f :=
  f.val.stronglyMeasurable

@[fun_prop]
protected theorem aestronglyMeasurable (f : Lorentz E p q μ) : AEStronglyMeasurable f μ :=
  f.val.aestronglyMeasurable

@[simp]
theorem toLorentz_coeFn (f : Lorentz E p q μ) (hf : MemLorentz f p q μ) : hf.toLorentz f = f :=
  ext hf.coeFn_toLorentz

variable (E p q μ) in
theorem coeFn_zero : ⇑(0 : Lorentz E p q μ) =ᵐ[μ] 0 :=
  AEEqFun.coeFn_zero

theorem coeFn_neg (f : Lorentz E p q μ) : ⇑(-f) =ᵐ[μ] -f :=
  AEEqFun.coeFn_neg _

theorem coeFn_add (f g : Lorentz E p q μ) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : Lorentz E p q μ) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub _ _

/-! ### The norm -/

instance instNorm : Norm (Lorentz E p q μ) where
  norm f := (eLorentzNorm f p q μ).toReal

theorem norm_def (f : Lorentz E p q μ) : ‖f‖ = (eLorentzNorm f p q μ).toReal :=
  (rfl)

theorem ofReal_norm (f : Lorentz E p q μ) : ENNReal.ofReal ‖f‖ = eLorentzNorm f p q μ := by
  rw [norm_def, ENNReal.ofReal_toReal (eLorentzNorm_ne_top f)]

@[simp]
theorem norm_toLorentz {f : α → E} (hf : MemLorentz f p q μ) :
    ‖hf.toLorentz f‖ = (eLorentzNorm f p q μ).toReal := by
  rw [norm_def, eLorentzNorm_congr_ae hf.coeFn_toLorentz]

theorem norm_sub_eq (f g : Lorentz E p q μ) :
    ‖f - g‖ = (eLorentzNorm (⇑f - ⇑g) p q μ).toReal := by
  rw [norm_def, eLorentzNorm_congr_ae (coeFn_sub f g)]

/-- For `1 ≤ p`, the Lorentz gauge with secondary exponent `1` makes `L^{p, 1}(μ; E)` a normed
group. -/
instance instNormedAddCommGroup [hp : Fact (1 ≤ p)] : NormedAddCommGroup (Lorentz E p 1 μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := (‖·‖ : Lorentz E p 1 μ → ℝ)
      map_zero' := by
        rw [norm_def, eLorentzNorm_congr_ae (coeFn_zero E p 1 μ), eLorentzNorm_zero,
          ENNReal.toReal_zero]
      neg' f := by
        rw [norm_def, norm_def, eLorentzNorm_congr_ae (coeFn_neg f), eLorentzNorm_neg]
      add_le' f g := by
        rw [norm_def, norm_def, norm_def, eLorentzNorm_congr_ae (coeFn_add f g),
          ← ENNReal.toReal_add (eLorentzNorm_ne_top f) (eLorentzNorm_ne_top g)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨eLorentzNorm_ne_top f,
          eLorentzNorm_ne_top g⟩) (eLorentzNorm_one_add_le hp.out _ _)
      eq_zero_of_map_eq_zero' f hf := by
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
        refine ext <| .trans ?_ (coeFn_zero E p 1 μ).symm
        exact (eLorentzNorm_eq_zero_iff (Lorentz.aestronglyMeasurable f) hp0 one_ne_zero).1 <|
          (ENNReal.toReal_eq_zero_iff _).1 hf |>.resolve_right (eLorentzNorm_ne_top f) }

/-! ### Scalar multiplication -/

theorem const_smul_mem_Lorentz {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (f : Lorentz E p q μ) : c • (f : α →ₘ[μ] E) ∈ Lorentz E p q μ := by
  rw [mem_Lorentz_iff_memLorentz, memLorentz_congr_ae (AEEqFun.coeFn_smul _ _)]
  exact (Lorentz.memLorentz f).const_smul c

/-- The `𝕜`-submodule of `α →ₘ[μ] E` underlying `Lorentz E p q μ`. Its body is exposed so that
the module structure of `Lorentz E p q μ` can be read off from it. -/
@[expose] def lorentzSubmodule (𝕜 E : Type*) [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] (p q : ℝ≥0∞) (μ : Measure α) : Submodule 𝕜 (α →ₘ[μ] E) :=
  { Lorentz E p q μ with smul_mem' := fun c f hf ↦ const_smul_mem_Lorentz c ⟨f, hf⟩ }

section IsBoundedSMul

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

theorem coe_lorentzSubmodule : (lorentzSubmodule 𝕜 E p q μ).toAddSubgroup = Lorentz E p q μ :=
  (rfl)

theorem mem_lorentzSubmodule_iff {f : α →ₘ[μ] E} :
    f ∈ lorentzSubmodule 𝕜 E p q μ ↔ MemLorentz f p q μ :=
  Iff.rfl

instance instModule : Module 𝕜 (Lorentz E p q μ) :=
  (lorentzSubmodule 𝕜 E p q μ).module

theorem coeFn_smul (c : 𝕜) (f : Lorentz E p q μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  AEEqFun.coeFn_smul _ _

end IsBoundedSMul

/-- For `1 ≤ p`, `L^{p, 1}(μ; E)` is a normed space over the scalars of `E`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [Fact (1 ≤ p)] :
    NormedSpace 𝕜 (Lorentz E p 1 μ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, eLorentzNorm_congr_ae (coeFn_smul c f), eLorentzNorm_const_smul,
      ENNReal.toReal_mul, toReal_eNorm]

end Lorentz

namespace MemLorentz

@[simp]
theorem toLorentz_eq_toLorentz_iff {f g : α → E} (hf : MemLorentz f p q μ)
    (hg : MemLorentz g p q μ) : hf.toLorentz f = hg.toLorentz g ↔ f =ᵐ[μ] g := by
  constructor
  · intro h
    exact hf.coeFn_toLorentz.symm.trans (h ▸ hg.coeFn_toLorentz)
  · intro h
    exact Lorentz.ext (hf.coeFn_toLorentz.trans (h.trans hg.coeFn_toLorentz.symm))

@[simp]
theorem toLorentz_zero (h : MemLorentz (0 : α → E) p q μ) : h.toLorentz 0 = 0 :=
  (rfl)

@[simp]
theorem toLorentz_add {f g : α → E} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) :
    (hf.add hg).toLorentz (f + g) = hf.toLorentz f + hg.toLorentz g :=
  (rfl)

@[simp]
theorem toLorentz_neg {f : α → E} (hf : MemLorentz f p q μ) :
    hf.neg.toLorentz (-f) = -hf.toLorentz f :=
  (rfl)

@[simp]
theorem toLorentz_sub {f g : α → E} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) :
    (hf.sub hg).toLorentz (f - g) = hf.toLorentz f - hg.toLorentz g :=
  (rfl)

@[simp]
theorem toLorentz_const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {f : α → E} (c : 𝕜) (hf : MemLorentz f p q μ) :
    (hf.const_smul c).toLorentz (c • f) = c • hf.toLorentz f :=
  (rfl)

end MemLorentz

end TauCeti

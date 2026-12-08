/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
import Mathlib.MeasureTheory.Group.Integral

/-!
# Forms of a type and the Petersson product on adelic unitary groups

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`. This file defines the objects of automorphic forms on `G(s)`
that depend on a kernel `e` on the archimedean group `G_∞(s)`.

Neither `G_∞(s)` nor `G(s)` carries a distinguished measure here, so the measures are parameters:
a measure `μ` on `G_∞(s)`, meant to be a Haar measure, for the convolution, and a measure `ν` on
`G(s)`, meant to be the quotient measure of `Γ_V \ G(s)` (the cutoff measure
`MeasureTheory.Measure.cutoffMeasure` of the counting measure on the rational points and a Haar
measure on `G(s)`), for the Petersson product.

## Main definitions

* `TauCeti.adelicUnitaryGroup.infiniteConv μ k F`: right convolution over the real points,
  `R(k)F(g) = ∫ k(z) F(g z) dμ(z)` over `G_∞(s)`.
* `TauCeti.infiniteAdelicUnitaryGroup.IsCuspKernel B e μ`: `e` is a cusp kernel of order `B` on
  `G_∞(s)`: an idempotent kernel with a moment of order `B + 1`, decay of order `B` for the
  product of the operator norms at the infinite places, and reproduced by convolution with a
  continuous compactly supported function.
* `TauCeti.FramedHermitianSpace.formsOfType V μ e`: the space `𝒜(V, e)` of forms of type `e`,
  the bounded automorphic functions `F` with `R(e)F = F` when `e` is integrable, as a
  subrepresentation of the right translation action of `G_f`;
  `TauCeti.FramedHermitianSpace.formsOfTypeOfLevel` is its subspace `𝒜(V, e, K)` of level `K`.
* `TauCeti.adelicUnitaryGroup.petersson ν F F'`: the Petersson product `∫ conj F · F' dν`, and
  `TauCeti.FramedHermitianSpace.peterssonForm V ν`, the sesquilinear form it defines on bounded
  automorphic functions when `ν` is finite.

## Main results

* `TauCeti.adelicUnitaryGroup.infiniteConv_comp_mul_ofFinite`: right convolution over the real
  points commutes with right translation by `G_f`.
* `TauCeti.adelicUnitaryGroup.conj_petersson`, `TauCeti.adelicUnitaryGroup.petersson_self`: the
  Petersson product is conjugate symmetric and `⟨F, F⟩ = ∫ ‖F‖²`.
* `TauCeti.FramedHermitianSpace.peterssonForm_self_eq_zero_iff`: for finite `ν`, `⟨F, F⟩ = 0`
  exactly when `F` vanishes `ν`-almost everywhere.
* `TauCeti.FramedHermitianSpace.peterssonForm_boundedAutomorphicRepresentation`: right
  translation by `G_f` preserves the Petersson product for a right invariant `ν`.

## Attribution

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/Adelic/AutomorphicForms/Basic.lean` (`New.realConv`, `New.Space.IsForm`,
`New.Space.petersson`, `New.Space.formSubmodule`, `New.Space.formRep`) and
`src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` (`New.IsCuspKernel`), which descend from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0). Here forms of type `e` are a
subrepresentation of the bounded automorphic functions
`TauCeti.FramedHermitianSpace.boundedAutomorphicRepresentation`, and the measures are parameters.
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction ComplexConjugate Matrix.Norms.L2Operator

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-! ### Right convolution over the real points -/

namespace adelicUnitaryGroup

/-- In `G(s) = G_∞(s) × G_f`, the archimedean and the finite factors commute:
`(z, 1) (1, a) = (1, a) (z, 1)`. -/
theorem ofInfinite_mul_ofFinite (z : infiniteAdelicUnitaryGroup E s)
    (a : finiteAdelicUnitaryGroup E ι) :
    ofInfinite E s z * ofFinite E s a = ofFinite E s a * ofInfinite E s z :=
  Subtype.ext <| Prod.ext (by simp) (by simp)

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- **Right convolution over the real points**: for a measure `μ` and a function `k` on
`G_∞(s)`, and a function `F` on `G(s)`, `R(k)F(g) = ∫ k(z) F(g (z, 1)) dμ(z)`. -/
def infiniteConv (μ : Measure (infiniteAdelicUnitaryGroup E s))
    (k : infiniteAdelicUnitaryGroup E s → ℂ) (F : adelicUnitaryGroup E s → ℂ)
    (g : adelicUnitaryGroup E s) : ℂ :=
  ∫ z, k z * F (g * ofInfinite E s z) ∂μ

variable {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}

theorem infiniteConv_apply (F : adelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) :
    infiniteConv μ k F g = ∫ z, k z * F (g * ofInfinite E s z) ∂μ :=
  (rfl)

/-- Right convolution over the real points commutes with left translations:
`R(k)(F(a ·))(g) = R(k)F(a g)`. -/
theorem infiniteConv_comp_mul_left (F : adelicUnitaryGroup E s → ℂ)
    (a g : adelicUnitaryGroup E s) :
    infiniteConv μ k (fun x ↦ F (a * x)) g = infiniteConv μ k F (a * g) := by
  simp only [infiniteConv_apply, mul_assoc]

/-- Right convolution over the real points commutes with right translation by `G_f`:
`R(k)(F(· (1, a)))(g) = R(k)F(g (1, a))`. -/
theorem infiniteConv_comp_mul_ofFinite (F : adelicUnitaryGroup E s → ℂ)
    (a : finiteAdelicUnitaryGroup E ι) (g : adelicUnitaryGroup E s) :
    infiniteConv μ k (fun x ↦ F (x * ofFinite E s a)) g =
      infiniteConv μ k F (g * ofFinite E s a) := by
  simp only [infiniteConv_apply, mul_assoc, ofInfinite_mul_ofFinite]

variable [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- For integrable `k` and bounded continuous `F`, the integrand `z ↦ k(z) F(g (z, 1))` of
`R(k)F(g)` is integrable. -/
theorem integrable_mul_comp_mul_ofInfinite (hk : Integrable k μ)
    (F : adelicUnitaryGroup E s →ᵇ ℂ) (g : adelicUnitaryGroup E s) :
    Integrable (fun z ↦ k z * F (g * ofInfinite E s z)) μ :=
  hk.mul_bdd
    (F.continuous.comp (continuous_const.mul (continuous_ofInfinite s))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ F.norm_coe_le_norm _)

/-- Right convolution over the real points with an integrable `k` is additive on bounded
continuous functions. -/
theorem infiniteConv_add (hk : Integrable k μ) (F F' : adelicUnitaryGroup E s →ᵇ ℂ) :
    infiniteConv μ k ⇑(F + F') = infiniteConv μ k F + infiniteConv μ k F' := by
  funext g
  simp only [infiniteConv_apply, FunLike.coe_add, Pi.add_apply, mul_add]
  exact integral_add (integrable_mul_comp_mul_ofInfinite hk F g)
    (integrable_mul_comp_mul_ofInfinite hk F' g)

omit [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- Right convolution over the real points is homogeneous. -/
theorem infiniteConv_smul (c : ℂ) (F : adelicUnitaryGroup E s → ℂ) :
    infiniteConv μ k (c • F) = c • infiniteConv μ k F := by
  funext g
  simp only [infiniteConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm (k _) c,
    integral_const_mul]

end adelicUnitaryGroup

/-! ### Cusp kernels -/

namespace infiniteAdelicUnitaryGroup

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- A **cusp kernel of order `B`** on `G_∞(s)` for the measure `μ`: an idempotent kernel `e`
such that, with `‖x‖ = ∏_w ‖x_w‖` the product over the infinite places of the `ℓ²` operator
norms, `|e(x)| ‖x‖^(B + 1)` is integrable, `α ∗ e = e` for some continuous compactly supported
`α`, and `|e(x)| ‖x‖^B` is bounded. -/
structure IsCuspKernel (B : ℕ) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) : Prop
    extends IsIdempotentKernel e μ where
  /-- The moment of order `B + 1`: `|e(x)| ‖x‖^(B + 1)` is integrable. -/
  integrable_moment : Integrable (fun x ↦ ‖e x‖ *
    (∏ w : InfinitePlace E, ‖adelicUnitaryGroup.archMatrixAt w
      (adelicUnitaryGroup.ofInfinite E s x)‖) ^ (B + 1)) μ
  /-- Some continuous compactly supported `α` reproduces `e` by convolution: `α ∗ e = e`. -/
  exists_convolution_eq : ∃ α : CompactlySupportedContinuousMap (infiniteAdelicUnitaryGroup E s) ℂ,
    ∀ y, ∫ x, α x * e (x⁻¹ * y) ∂μ = e y
  /-- Decay of order `B`: `|e(x)| ‖x‖^B` is bounded. -/
  exists_bound : ∃ C : ℝ, ∀ x, ‖e x‖ *
    (∏ w : InfinitePlace E, ‖adelicUnitaryGroup.archMatrixAt w
      (adelicUnitaryGroup.ofInfinite E s x)‖) ^ B ≤ C

end infiniteAdelicUnitaryGroup

/-! ### Forms of type `e` -/

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s) [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)

/-- The space `𝒜(V, e)` of **forms of type `e`**: the bounded automorphic functions `F` on `G(s)`
with `R(e)F = F` (`TauCeti.adelicUnitaryGroup.infiniteConv`) when `e` is integrable for `μ`, as a
subrepresentation of the right translation action of `G_f`. When `e` is not integrable every
bounded automorphic function is a form of type `e`. -/
def formsOfType : Subrepresentation V.boundedAutomorphicRepresentation where
  toSubmodule :=
    { carrier := {F | Integrable e μ → adelicUnitaryGroup.infiniteConv μ e F = F}
      add_mem' {F F'} hF hF' he := by
        rw [Submodule.coe_add, adelicUnitaryGroup.infiniteConv_add he, hF he, hF' he,
          FunLike.coe_add]
      zero_mem' _ := by
        funext g
        simp [adelicUnitaryGroup.infiniteConv_apply]
      smul_mem' c F hF he := by
        rw [Submodule.coe_smul, FunLike.coe_smul,
          adelicUnitaryGroup.infiniteConv_smul, hF he] }
  apply_mem_toSubmodule a F hF he := by
    have hR : ⇑(V.boundedAutomorphicRepresentation a F : adelicUnitaryGroup E s →ᵇ ℂ) =
        fun x ↦ (F : adelicUnitaryGroup E s →ᵇ ℂ) (x * adelicUnitaryGroup.ofFinite E s a) := by
      funext x
      simp
    rw [hR, funext_iff]
    intro g
    rw [adelicUnitaryGroup.infiniteConv_comp_mul_ofFinite, hF he]

variable {V μ e}

/-- A bounded automorphic function is a form of type `e` exactly when `R(e)F = F` whenever `e` is
integrable. -/
@[simp]
theorem mem_formsOfType_iff (F : V.BoundedAutomorphicFunction) :
    F ∈ V.formsOfType μ e ↔
      (Integrable e μ → ∀ g, adelicUnitaryGroup.infiniteConv μ e F g = F g) := by
  -- membership in `formsOfType` is its defining condition
  exact imp_congr_right fun _ ↦ funext_iff

/-- When `e` is not integrable, every bounded automorphic function is a form of type `e`. -/
theorem formsOfType_eq_top (he : ¬Integrable e μ) : V.formsOfType μ e = ⊤ :=
  eq_top_iff.2 fun F _ ↦ (mem_formsOfType_iff F).2 fun h ↦ absurd h he

variable (V μ e)

/-- The representation of `G_f` on `𝒜(V, e)` by right translation. -/
abbrev formsOfTypeRepresentation :
    Representation ℂ (finiteAdelicUnitaryGroup E ι) (V.formsOfType μ e).toSubmodule :=
  (V.formsOfType μ e).toRepresentation

/-- The space `𝒜(V, e, K)` of forms of type `e` and level `K`: the forms of type `e` fixed by
right translation by `K`. -/
def formsOfTypeOfLevel (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    Submodule ℂ V.BoundedAutomorphicFunction :=
  (V.formsOfType μ e).toSubmodule ⊓ V.boundedAutomorphicFunctionsOfLevel K

variable {V μ e}

/-- A form of type `e` and level `K` is a form of type `e` that is right invariant under `K`. -/
@[simp]
theorem mem_formsOfTypeOfLevel_iff (K : Subgroup (finiteAdelicUnitaryGroup E ι))
    (F : V.BoundedAutomorphicFunction) :
    F ∈ V.formsOfTypeOfLevel μ e K ↔ F ∈ V.formsOfType μ e ∧
      ∀ k ∈ K, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g := by
  rw [formsOfTypeOfLevel, Submodule.mem_inf, mem_boundedAutomorphicFunctionsOfLevel_iff]
  -- membership in a subrepresentation is membership in its submodule
  exact Iff.rfl

end FramedHermitianSpace

/-! ### The Petersson product -/

namespace adelicUnitaryGroup

variable [MeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))

/-- The **Petersson product** `⟨F, F'⟩ = ∫ conj F(g) · F'(g) dν(g)` of two functions on `G(s)`
for a measure `ν` on `G(s)`. For left `Γ_V`-invariant `F` and `F'` and the quotient measure `ν`
of `Γ_V \ G(s)`, it is the Petersson product of automorphic functions. -/
def petersson (F F' : adelicUnitaryGroup E s → ℂ) : ℂ :=
  ∫ g, conj (F g) * F' g ∂ν

theorem petersson_def (F F' : adelicUnitaryGroup E s → ℂ) :
    petersson ν F F' = ∫ g, conj (F g) * F' g ∂ν :=
  (rfl)

/-- The Petersson product is conjugate symmetric: `conj ⟨F, F'⟩ = ⟨F', F⟩`. -/
theorem conj_petersson (F F' : adelicUnitaryGroup E s → ℂ) :
    conj (petersson ν F F') = petersson ν F' F := by
  simp only [petersson_def, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]

/-- The Petersson product of a function with itself is `∫ ‖F‖²`. -/
theorem petersson_self (F : adelicUnitaryGroup E s → ℂ) :
    petersson ν F F = ((∫ g, ‖F g‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  simp only [petersson_def, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- The Petersson product of a function with itself has nonnegative real part. -/
theorem re_petersson_self_nonneg (F : adelicUnitaryGroup E s → ℂ) :
    0 ≤ (petersson ν F F).re := by
  rw [petersson_self, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ by positivity

end adelicUnitaryGroup

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
  [OpensMeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
  [IsFiniteMeasure ν]

/-- For bounded automorphic `F` and `F'` and a finite measure `ν`, the integrand
`conj F · F'` of the Petersson product is integrable. -/
theorem integrable_conj_mul (F F' : V.BoundedAutomorphicFunction) :
    Integrable (fun g ↦ conj (F g) * F' g) ν :=
  (star F.val * F'.val).integrable ν

/-- The **Petersson product** on bounded automorphic functions for a finite measure `ν` on
`G(s)`, as a sesquilinear form: conjugate linear in the first and linear in the second
argument. -/
def peterssonForm : V.BoundedAutomorphicFunction →ₗ⋆[ℂ] V.BoundedAutomorphicFunction →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun F F' ↦ adelicUnitaryGroup.petersson ν F F')
    (fun F₁ F₂ F' ↦ by
      simp only [adelicUnitaryGroup.petersson_def, Submodule.coe_add,
        FunLike.coe_add, Pi.add_apply, map_add, add_mul]
      exact integral_add (V.integrable_conj_mul ν F₁ F') (V.integrable_conj_mul ν F₂ F'))
    (fun c F F' ↦ by
      simp only [adelicUnitaryGroup.petersson_def, Submodule.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
        integral_const_mul])
    (fun F F₁ F₂ ↦ by
      simp only [adelicUnitaryGroup.petersson_def, Submodule.coe_add,
        FunLike.coe_add, Pi.add_apply, mul_add]
      exact integral_add (V.integrable_conj_mul ν F F₁) (V.integrable_conj_mul ν F F₂))
    (fun c F F' ↦ by
      simp only [adelicUnitaryGroup.petersson_def, Submodule.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
        integral_const_mul, RingHom.id_apply])

variable {V ν}

@[simp]
theorem peterssonForm_apply (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm ν F F' = adelicUnitaryGroup.petersson ν F F' :=
  (rfl)

/-- For a finite measure `ν`, the Petersson product of a bounded automorphic function `F` with
itself vanishes exactly when `F` vanishes `ν`-almost everywhere. -/
theorem peterssonForm_self_eq_zero_iff (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm ν F F = 0 ↔ (F : adelicUnitaryGroup E s → ℂ) =ᵐ[ν] 0 := by
  have hint : Integrable (fun g ↦ ‖F g‖ ^ 2) ν :=
    (V.integrable_conj_mul ν F F).norm.congr
      (Filter.Eventually.of_forall fun g ↦ by simp only [norm_mul, Complex.norm_conj, sq])
  rw [peterssonForm_apply, adelicUnitaryGroup.petersson_self, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint]
  simp [Filter.EventuallyEq]

/-- Right translation by `G_f` preserves the Petersson product for a right invariant `ν`. -/
theorem peterssonForm_boundedAutomorphicRepresentation [MeasurableMul (adelicUnitaryGroup E s)]
    [ν.IsMulRightInvariant] (a : finiteAdelicUnitaryGroup E ι)
    (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm ν (V.boundedAutomorphicRepresentation a F)
      (V.boundedAutomorphicRepresentation a F') = V.peterssonForm ν F F' := by
  simp only [peterssonForm_apply, adelicUnitaryGroup.petersson_def,
    coe_boundedAutomorphicRepresentation_apply, rightRegular_apply]
  exact integral_mul_right_eq_self (fun g ↦ conj (F g) * F' g) _

end FramedHermitianSpace

end TauCeti

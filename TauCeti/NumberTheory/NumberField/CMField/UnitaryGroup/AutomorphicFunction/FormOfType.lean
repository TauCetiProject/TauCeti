/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# Forms of a type on adelic unitary groups

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`. This file defines the objects of automorphic forms on `G(s)`
that depend on a kernel `e` on the archimedean group `G_∞(s)`.

`G_∞(s)` carries no distinguished measure here, so the measure is a parameter: a measure `μ` on
`G_∞(s)`, meant to be a Haar measure, for the convolution. The Petersson product is in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson`.

## Main definitions

* `TauCeti.adelicUnitaryGroup.infiniteConv μ k F`: right convolution over the real points,
  `R(k)F(g) = ∫ k(z) F(g z) dμ(z)` over `G_∞(s)`.
* `TauCeti.FramedHermitianSpace.formsOfType V μ e`: the space `𝒜(V, e)` of forms of type `e`,
  the bounded automorphic functions `F` with `R(e)F = F` when `e` is integrable, as a
  subrepresentation of the right translation action of `G_f`;
  `TauCeti.FramedHermitianSpace.formsOfTypeOfLevel` is its subspace `𝒜(V, e, K)` of level `K`.

## Main results

* `TauCeti.adelicUnitaryGroup.infiniteConv_comp_mul_ofFinite`: right convolution over the real
  points commutes with right translation by `G_f`.
* `TauCeti.adelicUnitaryGroup.infiniteConv_ite_finitePart`: on a function of the real part cut off
  by a condition on the finite part, right convolution over the real points acts on the real part.
* `TauCeti.adelicUnitaryGroup.integral_mul_indicator_mul_eq_smul_infiniteConv`: integrating
  `k(h_∞) 1_K(h_f) F(g h)` over `G(s)`, for `F` right invariant under `K`, gives `vol(K) R(k)F(g)`.
* `TauCeti.adelicUnitaryGroup.continuous_infiniteConv`,
  `TauCeti.adelicUnitaryGroup.norm_infiniteConv_le`: for integrable `k` and bounded continuous `F`,
  `R(k)F` is continuous and bounded by `‖k‖₁ ‖F‖`.

## Attribution

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
`src/Lib/Adelic/AutomorphicForms/Basic.lean` (`New.realConv`, `New.Space.IsForm`,
`New.Space.formSubmodule`, `New.Space.formRep`), which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0). Here forms of type `e` are a
subrepresentation of the bounded automorphic functions
`TauCeti.FramedHermitianSpace.boundedAutomorphicRepresentation`, and the measure is a parameter.

`TauCeti.adelicUnitaryGroup.norm_infiniteConv_le` and
`TauCeti.adelicUnitaryGroup.continuous_infiniteConv` are adapted from TauCetiProject/TauCeti#48700,
the case of bounded continuous functions of `New.continuous_realConv` in
`src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` of grh-lean at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

`TauCeti.adelicUnitaryGroup.infiniteConv_ite_finitePart` is adapted from the proof of
`New.Filling.Fits.realConv_tsum_cutBessel_classUnipotent` in
`src/New/Spanning/Unfolding/PoincareSeries.lean`, and
`TauCeti.adelicUnitaryGroup.integral_mul_indicator_mul_eq_smul_infiniteConv` from
`New.integral_mul_indicator_mul_eq_smul_realConv` in
`src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`, both of
leanprover-community/riemann-hypothesis at bc0e48a9c6; there the measure on `G(s)` is the product
measure itself.
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-! ### Right convolution over the real points -/

namespace adelicUnitaryGroup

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

/-- Right convolution over the real points preserves right invariance under a set `K ⊂ G_f`: if
`F(g (1, a)) = F(g)` for all `a ∈ K` and `g`, then the same holds for `R(k)F`. -/
theorem infiniteConv_mul_ofFinite_eq_of_forall {F : adelicUnitaryGroup E s → ℂ}
    {K : Set (finiteAdelicUnitaryGroup E ι)} (hK : ∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) :
    ∀ a ∈ K, ∀ g, infiniteConv μ k F (g * ofFinite E s a) = infiniteConv μ k F g := by
  intro a ha g
  rw [← infiniteConv_comp_mul_ofFinite]
  exact congrArg (infiniteConv μ k · g) (funext fun x ↦ hK a ha x)

/-- Right convolution over the real points of a function of the real part, cut off by a condition
`P` on the finite part, acts on the real part alone:
`R(k)(1_P(·_f) w(·_∞))(g) = 1_P(g_f) ∫ k(z) w(g_∞ z) dμ(z)`. -/
theorem infiniteConv_ite_finitePart (P : finiteAdelicUnitaryGroup E ι → Prop) [DecidablePred P]
    (w : infiniteAdelicUnitaryGroup E s → ℂ) (g : adelicUnitaryGroup E s) :
    infiniteConv μ k (fun x ↦ if P (finitePart E s x) then w (infinitePart E s x) else 0) g =
      if P (finitePart E s g) then ∫ z, k z * w (infinitePart E s g * z) ∂μ else 0 := by
  simp only [infiniteConv_apply, map_mul, finitePart_ofInfinite, infinitePart_ofInfinite, mul_one]
  split_ifs <;> simp

/-- **Folding the finite part.** Let a measure `ν` on `G(s)` correspond to `μ × μ_f` on
`G_∞(s) × G_f`, and let `F` be right invariant under a measurable set `K ⊂ G_f`. Integrating
`k(h_∞) 1_K(h_f) F(g h)` over `h ∈ G(s)` gives `μ_f(K)` times the right convolution `R(k)F(g)`. -/
theorem integral_mul_indicator_mul_eq_smul_infiniteConv
    [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)] [SFinite μ]
    {μf : Measure (finiteAdelicUnitaryGroup E ι)} [SFinite μf]
    {ν : Measure (adelicUnitaryGroup E s)}
    (hν : MeasurePreserving (prodEquiv E s) ν (μ.prod μf)) {K : Set (finiteAdelicUnitaryGroup E ι)}
    (hK : MeasurableSet K) {F : adelicUnitaryGroup E s → ℂ}
    (hF : ∀ a ∈ K, ∀ g, F (g * ofFinite E s a) = F g) (g : adelicUnitaryGroup E s) :
    ∫ h, k (infinitePart E s h) * K.indicator 1 (finitePart E s h) * F (g * h) ∂ν =
      μf.real K • infiniteConv μ k F g := by
  let G (x : infiniteAdelicUnitaryGroup E s × finiteAdelicUnitaryGroup E ι) : ℂ :=
    k x.1 * F (g * ofInfinite E s x.1) * K.indicator (fun _ ↦ 1) x.2
  have h_pt (h : adelicUnitaryGroup E s) :
      k (infinitePart E s h) * K.indicator 1 (finitePart E s h) * F (g * h) =
        G (prodEquiv E s h) := by
    simp only [G, prodEquiv_apply]
    by_cases hh : finitePart E s h ∈ K
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, Pi.one_apply, mul_one, mul_one,
        ← hF _ hh (g * ofInfinite E s _), mul_assoc, ofInfinite_mul_ofFinite,
        ofFinite_finitePart_mul_ofInfinite_infinitePart]
    · simp only [Set.indicator_of_notMem hh, mul_zero, zero_mul]
  simp only [h_pt]
  rw [hν.integral_comp (prodEquiv E s).toHomeomorph.measurableEmbedding G,
    integral_prod_mul (fun x ↦ k x * F (g * ofInfinite E s x)) (K.indicator fun _ ↦ (1 : ℂ)),
    integral_indicator_const _ hK, infiniteConv_apply, mul_comm, smul_one_mul]

variable [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- For integrable `k` and bounded continuous `F`, the integrand `z ↦ k(z) F(g (z, 1))` of
`R(k)F(g)` is integrable. -/
theorem integrable_mul_comp_mul_ofInfinite (hk : Integrable k μ)
    (F : adelicUnitaryGroup E s →ᵇ ℂ) (g : adelicUnitaryGroup E s) :
    Integrable (fun z ↦ k z * F (g * ofInfinite E s z)) μ :=
  hk.mul_bdd
    (F.continuous.comp (continuous_const.mul (continuous_ofInfinite s))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ F.norm_coe_le_norm _)

/-- For a finite measure, a bounded continuous function is integrable on each translate of the real
points: `z ↦ F(g (z, 1))` is integrable. -/
theorem integrable_comp_mul_ofInfinite [IsFiniteMeasure μ] (F : adelicUnitaryGroup E s →ᵇ ℂ)
    (g : adelicUnitaryGroup E s) : Integrable (fun z ↦ F (g * ofInfinite E s z)) μ := by
  simpa only [one_mul] using integrable_mul_comp_mul_ofInfinite (integrable_const 1) F g

/-- Right convolution over the real points with an integrable `k` is additive on bounded
continuous functions. -/
theorem infiniteConv_add (hk : Integrable k μ) (F F' : adelicUnitaryGroup E s →ᵇ ℂ) :
    infiniteConv μ k ⇑(F + F') = infiniteConv μ k F + infiniteConv μ k F' := by
  funext g
  simp only [infiniteConv_apply, FunLike.coe_add, Pi.add_apply, mul_add]
  exact integral_add (integrable_mul_comp_mul_ofInfinite hk F g)
    (integrable_mul_comp_mul_ofInfinite hk F' g)

omit [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- Right convolution over the real points of a function bounded by `C` is bounded by `‖k‖₁ C`,
for integrable `k`. -/
theorem norm_infiniteConv_le_of_bound (hk : Integrable k μ) {F : adelicUnitaryGroup E s → ℂ}
    {C : ℝ} (hC : ∀ g, ‖F g‖ ≤ C) (g : adelicUnitaryGroup E s) :
    ‖infiniteConv μ k F g‖ ≤ (∫ z, ‖k z‖ ∂μ) * C := by
  rw [infiniteConv_apply, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hk.norm.mul_const _)
    (Filter.Eventually.of_forall fun _ ↦ norm_mul_le_of_le le_rfl (hC _))

omit [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- **Right convolution over the real points is bounded**: `|R(k)F(g)| ≤ ‖k‖₁ ‖F‖` for integrable
`k` and bounded continuous `F`. -/
theorem norm_infiniteConv_le (hk : Integrable k μ) (F : adelicUnitaryGroup E s →ᵇ ℂ)
    (g : adelicUnitaryGroup E s) :
    ‖infiniteConv μ k F g‖ ≤ (∫ z, ‖k z‖ ∂μ) * ‖F‖ :=
  norm_infiniteConv_le_of_bound hk F.norm_coe_le_norm g

/-- **Right convolution over the real points is continuous** for integrable `k` and bounded
continuous `F`, by dominated convergence. -/
theorem continuous_infiniteConv (hk : Integrable k μ) (F : adelicUnitaryGroup E s →ᵇ ℂ) :
    Continuous (infiniteConv μ k F) :=
  (continuous_of_dominated (bound := fun z ↦ ‖k z‖ * ‖F‖)
    (fun g ↦ (integrable_mul_comp_mul_ofInfinite hk F g).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ norm_mul_le_of_le le_rfl (F.norm_coe_le_norm _))
    (hk.norm.mul_const _)
    (Filter.Eventually.of_forall fun z ↦ continuous_const.mul
      (F.continuous.comp (continuous_mul_const (ofInfinite E s z))))).congr
    fun g ↦ (infiniteConv_apply F g).symm

omit [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- Right convolution over the real points is homogeneous. -/
theorem infiniteConv_smul (c : ℂ) (F : adelicUnitaryGroup E s → ℂ) :
    infiniteConv μ k (c • F) = c • infiniteConv μ k F := by
  funext g
  simp only [infiniteConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm (k _) c,
    integral_const_mul]

omit [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- Right convolution over the real points commutes with complex conjugation:
`R(conj k)(conj F) = conj (R(k)F)`. -/
theorem infiniteConv_star_star (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (F : adelicUnitaryGroup E s → ℂ) :
    infiniteConv μ (star k) (star F) = star (infiniteConv μ k F) := by
  funext g
  simp only [infiniteConv_apply, Pi.star_apply, Complex.star_def, ← integral_conj, map_mul]

end adelicUnitaryGroup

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
  simp [← Subrepresentation.mem_toSubmodule, formsOfType, funext_iff]

/-- When `e` is not integrable, every bounded automorphic function is a form of type `e`. -/
theorem formsOfType_eq_top (he : ¬Integrable e μ) : V.formsOfType μ e = ⊤ :=
  eq_top_iff.2 fun F _ ↦ (mem_formsOfType_iff F).2 fun h ↦ absurd h he

/-- **Rescaling the measure.** For a scalar `c ≠ ∞`, the forms of type `e` for the measure
`c • μ` are the forms of type `c e` for `μ`: both convolutions are `c R(e)`. -/
theorem formsOfType_smul_measure {c : ENNReal} (hc : c ≠ ⊤) :
    V.formsOfType (c • μ) e = V.formsOfType μ fun z ↦ (c.toReal : ℂ) * e z := by
  obtain rfl | hc₀ := eq_or_ne c 0
  · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun F ↦ ?_)
    simp [adelicUnitaryGroup.infiniteConv_apply]
  have hc' : (c.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨hc₀, hc⟩)
  refine Subrepresentation.toSubmodule_injective (Submodule.ext fun F ↦ ?_)
  simp only [Subrepresentation.mem_toSubmodule, mem_formsOfType_iff,
    integrable_smul_measure hc₀ hc, integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc'),
    adelicUnitaryGroup.infiniteConv_apply, integral_smul_measure, mul_assoc, integral_const_mul,
    Complex.real_smul]

section Conj

variable {e' : infiniteAdelicUnitaryGroup E s → ℂ}

/-- The complex conjugate of a form of type `e` is a form of type `e' = conj e`. -/
theorem star_mem_formsOfType (h : e' = star e) {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfType μ e) :
    (⟨star F.val, star_mem_boundedAutomorphicFunctions F⟩ : V.BoundedAutomorphicFunction) ∈
      V.formsOfType μ e' := by
  subst h
  refine (mem_formsOfType_iff _).mpr fun he g ↦ ?_
  have he' : Integrable e μ := by
    simpa using Complex.conjCLE.toContinuousLinearMap.integrable_comp he
  simp only [BoundedContinuousFunction.coe_star]
  rw [adelicUnitaryGroup.infiniteConv_star_star, Pi.star_apply, Pi.star_apply,
    (mem_formsOfType_iff F).mp hF he' g]

/-- **Conjugate forms.** Complex conjugation `F ↦ conj F`, a conjugate linear map from forms of
type `e` to forms of type `e' = conj e`. -/
def conjForm (h : e' = star e) :
    (V.formsOfType μ e).toSubmodule →ₗ⋆[ℂ] (V.formsOfType μ e').toSubmodule where
  toFun F := ⟨⟨star F.val.val, star_mem_boundedAutomorphicFunctions F.val⟩,
    star_mem_formsOfType h F.property⟩
  map_add' F F' := Subtype.ext <| BoundedAutomorphicFunction.ext fun g ↦ by simp
  map_smul' c F := Subtype.ext <| BoundedAutomorphicFunction.ext fun g ↦ by simp

/-- The function of `conjForm h F` is the complex conjugate of the function of `F`. -/
@[simp]
theorem coe_conjForm (h : e' = star e) (F : (V.formsOfType μ e).toSubmodule) :
    ((conjForm h F).val : adelicUnitaryGroup E s → ℂ) = fun g ↦ conj (F.val g) :=
  (rfl)

end Conj

variable (V μ e)

/-- The space `𝒜(V, e, K)` of forms of type `e` and level `K`: the forms of type `e` fixed by
right translation by `K`. -/
def formsOfTypeOfLevel (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    Submodule ℂ V.BoundedAutomorphicFunction :=
  (V.formsOfType μ e).toSubmodule ⊓ V.boundedAutomorphicFunctionsOfLevel K

/-- The forms of type `e` and level `K` are forms of type `e`. -/
theorem formsOfTypeOfLevel_le_formsOfType (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    V.formsOfTypeOfLevel μ e K ≤ (V.formsOfType μ e).toSubmodule :=
  inf_le_left

variable {V μ e}

/-- A form of type `e` and level `K` is a form of type `e` that is right invariant under `K`. -/
@[simp]
theorem mem_formsOfTypeOfLevel_iff (K : Subgroup (finiteAdelicUnitaryGroup E ι))
    (F : V.BoundedAutomorphicFunction) :
    F ∈ V.formsOfTypeOfLevel μ e K ↔ F ∈ V.formsOfType μ e ∧
      ∀ k ∈ K, ∀ g, F (g * adelicUnitaryGroup.ofFinite E s k) = F g := by
  rw [formsOfTypeOfLevel, Submodule.mem_inf, Subrepresentation.mem_toSubmodule,
    mem_boundedAutomorphicFunctionsOfLevel_iff]

/-- A form of type `e` has level `K` exactly when right translation by every `k ∈ K` fixes it. -/
theorem val_mem_formsOfTypeOfLevel_iff (K : Subgroup (finiteAdelicUnitaryGroup E ι))
    (v : (V.formsOfType μ e).toSubmodule) :
    v.val ∈ V.formsOfTypeOfLevel μ e K ↔
      ∀ k ∈ K, (V.formsOfType μ e).toRepresentation k v = v := by
  rw [mem_formsOfTypeOfLevel_iff]
  refine ⟨fun hv k hk ↦ Subtype.ext (BoundedAutomorphicFunction.ext fun g ↦ ?_),
    fun h ↦ ⟨v.prop, fun k hk g ↦ ?_⟩⟩
  · rw [Subrepresentation.coe_toRepresentation_apply, boundedAutomorphicRepresentation_apply]
    exact hv.2 k hk g
  · have := congrArg (fun F ↦ (F.val : V.BoundedAutomorphicFunction) g) (h k hk)
    simp only [Subrepresentation.coe_toRepresentation_apply,
      boundedAutomorphicRepresentation_apply] at this
    exact this

/-- **Rescaling the measure at a level.** For a scalar `c ≠ ∞`, the forms of type `e` and level `K`
for the measure `c • μ` are the forms of type `c e` and level `K` for `μ`. -/
theorem formsOfTypeOfLevel_smul_measure {c : ENNReal} (hc : c ≠ ⊤)
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    V.formsOfTypeOfLevel (c • μ) e K =
      V.formsOfTypeOfLevel μ (fun z ↦ (c.toReal : ℂ) * e z) K := by
  rw [formsOfTypeOfLevel, formsOfTypeOfLevel, formsOfType_smul_measure hc]

end FramedHermitianSpace

end TauCeti

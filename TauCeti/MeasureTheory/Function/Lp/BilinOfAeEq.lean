/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Bounded bilinear maps from pointwise products in `Lᵖ`

Let `X`, `Y` and `Z` be Banach spaces of functions, embedded continuously in `Lᵖ`, `L^q` and `L^r`
by `iX`, `iY` and an injective `iZ`, as a Sobolev space is embedded in the Lebesgue space of the
same exponent. Let `B : F₁ →L[𝕜] F₂ →L[𝕜] F₃` be continuous bilinear. If for all `x ∈ X` and `y ∈ Y`
some `z ∈ Z` is, almost everywhere, the pointwise product `B (iX x) (iY y)`, then this product is
a bounded bilinear map `X × Y → Z` (`ContinuousLinearMap.bilinOfAeEq`).

So a multiplication theorem for such spaces needs no norm estimate: it suffices that the products
lie in `Z`. Bilinearity holds because the product `z` is determined by `iZ z`. Boundedness comes
from the closed graph theorem, applied in each variable in turn: the triples `(f, g, h)` with
`h = B (f, g)` almost everywhere are closed in `Lᵖ × L^q × L^r`
(`TauCeti.isClosed_setOf_ae_eq_apply_apply`).

## Main declarations

* `ContinuousLinearMap.bilinOfAeEq`: the product as a continuous bilinear map, characterized by
  `ContinuousLinearMap.coeFn_bilinOfAeEq` and `ContinuousLinearMap.eq_bilinOfAeEq_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
  {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {B : F₁ →L[𝕜] F₂ →L[𝕜] F₃} {iX : X →L[𝕜] Lp F₁ p μ} {iY : Y →L[𝕜] Lp F₂ q μ}
  {iZ : Z →L[𝕜] Lp F₃ r μ} {hiZ : Function.Injective iZ}
  {h : ∀ x y, ∃ z, iZ z =ᵐ[μ] fun t ↦ B (iX x t) (iY y t)}

variable (h) in
/-- A chosen product of `x` and `y`; see `ContinuousLinearMap.bilinOfAeEq`. -/
private def mulAux (x : X) (y : Y) : Z :=
  (h x y).choose

private theorem coeFn_mulAux (x : X) (y : Y) :
    iZ (mulAux h x y) =ᵐ[μ] fun t ↦ B (iX x t) (iY y t) :=
  (h x y).choose_spec

include hiZ in
private theorem eq_mulAux_iff {x : X} {y : Y} {z : Z} :
    z = mulAux h x y ↔ iZ z =ᵐ[μ] fun t ↦ B (iX x t) (iY y t) :=
  ⟨fun hz ↦ hz ▸ coeFn_mulAux x y, fun hz ↦ hiZ (Lp.ext (hz.trans (coeFn_mulAux x y).symm))⟩

include hiZ in
/-- The chosen product is additive and homogeneous in each variable, since the pointwise product
is and the product is determined by its image under `iZ`. -/
private theorem mulAux_smul_add_smul_left (a b : 𝕜) (x x' : X) (y : Y) :
    mulAux h (a • x + b • x') y = a • mulAux h x y + b • mulAux h x' y := by
  refine ((eq_mulAux_iff (h := h) (hiZ := hiZ)).2 ?_).symm
  filter_upwards [Lp.coeFn_add (a • iZ (mulAux h x y)) (b • iZ (mulAux h x' y)),
    Lp.coeFn_smul a (iZ (mulAux h x y)), Lp.coeFn_smul b (iZ (mulAux h x' y)),
    coeFn_mulAux (h := h) x y, coeFn_mulAux (h := h) x' y,
    Lp.coeFn_add (a • iX x) (b • iX x'), Lp.coeFn_smul a (iX x), Lp.coeFn_smul b (iX x')]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [map_add, map_smul, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply]

include hiZ in
private theorem mulAux_smul_add_smul_right (a b : 𝕜) (x : X) (y y' : Y) :
    mulAux h x (a • y + b • y') = a • mulAux h x y + b • mulAux h x y' := by
  refine ((eq_mulAux_iff (h := h) (hiZ := hiZ)).2 ?_).symm
  filter_upwards [Lp.coeFn_add (a • iZ (mulAux h x y)) (b • iZ (mulAux h x y')),
    Lp.coeFn_smul a (iZ (mulAux h x y)), Lp.coeFn_smul b (iZ (mulAux h x y')),
    coeFn_mulAux (h := h) x y, coeFn_mulAux (h := h) x y',
    Lp.coeFn_add (a • iY y) (b • iY y'), Lp.coeFn_smul a (iY y), Lp.coeFn_smul b (iY y')]
    with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [map_add, map_smul, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, Pi.add_apply, Pi.smul_apply]

/-- If `xₙ → x`, `yₙ → y` and `zₙ → z`, with `iZ zₙ = B (iX xₙ) (iY yₙ)` almost everywhere, then
`iZ z = B (iX x) (iY y)` almost everywhere. -/
private theorem ae_eq_of_tendsto {x : ℕ → X} {x₀ : X} {y : ℕ → Y} {y₀ : Y} {z : ℕ → Z} {z₀ : Z}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (hxyz : ∀ n, iZ (z n) =ᵐ[μ] fun t ↦ B (iX (x n) t) (iY (y n) t)) :
    iZ z₀ =ᵐ[μ] fun t ↦ B (iX x₀ t) (iY y₀ t) :=
  (TauCeti.isClosed_setOf_ae_eq_apply_apply p q r B.continuous₂).mem_of_tendsto
    (((iX.continuous.tendsto x₀).comp hx).prodMk_nhds
      (((iY.continuous.tendsto y₀).comp hy).prodMk_nhds ((iZ.continuous.tendsto z₀).comp hz)))
    (.of_forall hxyz)

variable [CompleteSpace Y] [CompleteSpace Z]

variable (hiZ h) in
/-- Multiplication by `x`, as a continuous linear map, by the closed graph theorem. -/
private def mulLeftL (x : X) : Y →L[𝕜] Z :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := { toFun := mulAux h x
            map_add' y y' := by
              simpa using mulAux_smul_add_smul_right (hiZ := hiZ) 1 1 x y y'
            map_smul' a y := by
              simpa using mulAux_smul_add_smul_right (hiZ := hiZ) a 0 x y y })
    fun _ _ _ hy hz ↦ (eq_mulAux_iff (h := h) (hiZ := hiZ)).2 <|
      ae_eq_of_tendsto tendsto_const_nhds hy hz fun n ↦ coeFn_mulAux x _

private theorem mulLeftL_apply (x : X) (y : Y) : mulLeftL hiZ h x y = mulAux h x y := by
  rw [mulLeftL, ContinuousLinearMap.coeFn_ofSeqClosedGraph, LinearMap.coe_mk, AddHom.coe_mk]

variable [CompleteSpace X]

variable (B iX iY hiZ h) in
/-- **The product as a bounded bilinear map.** Let `iX : X → Lᵖ`, `iY : Y → L^q` and an injective
`iZ : Z → L^r` be continuous linear maps of Banach spaces, and `B` a continuous bilinear map, such
that for all `x` and `y` some `z` has `iZ z = B (iX x) (iY y)` almost everywhere (`h`). This `z`
is unique, and `x, y ↦ z` is a continuous bilinear map, characterized by
`ContinuousLinearMap.coeFn_bilinOfAeEq` and `ContinuousLinearMap.eq_bilinOfAeEq_iff`. -/
def bilinOfAeEq : X →L[𝕜] Y →L[𝕜] Z :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := { toFun := mulLeftL hiZ h
            map_add' x x' := ContinuousLinearMap.ext fun y ↦ by
              simpa [mulLeftL_apply] using mulAux_smul_add_smul_left (hiZ := hiZ) 1 1 x x' y
            map_smul' a x := ContinuousLinearMap.ext fun y ↦ by
              simpa [mulLeftL_apply] using mulAux_smul_add_smul_left (hiZ := hiZ) a 0 x x y })
    fun x x₀ T hx hT ↦ ContinuousLinearMap.ext fun y ↦ (eq_mulAux_iff (h := h) (hiZ := hiZ)).2 <|
      -- Evaluation at `y` is continuous, so `xₙ y → T y`.
      ae_eq_of_tendsto hx tendsto_const_nhds
        (((ContinuousLinearMap.apply 𝕜 Z y).continuous.tendsto T).comp hT)
        fun n ↦ coeFn_mulAux (x n) y

private theorem bilinOfAeEq_apply_apply (x : X) (y : Y) :
    bilinOfAeEq B iX iY hiZ h x y = mulAux h x y := by
  rw [bilinOfAeEq, ContinuousLinearMap.coeFn_ofSeqClosedGraph, LinearMap.coe_mk, AddHom.coe_mk,
    mulLeftL_apply]

/-- The product `bilinOfAeEq B iX iY hiZ h x y` is, under `iZ`, the pointwise product. -/
theorem coeFn_bilinOfAeEq (x : X) (y : Y) :
    iZ (bilinOfAeEq B iX iY hiZ h x y) =ᵐ[μ] fun t ↦ B (iX x t) (iY y t) := by
  rw [bilinOfAeEq_apply_apply]
  exact coeFn_mulAux x y

/-- The product `bilinOfAeEq B iX iY hiZ h x y` is the unique `z` such that `iZ z` is the pointwise
product of `iX x` and `iY y`. -/
theorem eq_bilinOfAeEq_iff {x : X} {y : Y} {z : Z} :
    z = bilinOfAeEq B iX iY hiZ h x y ↔ iZ z =ᵐ[μ] fun t ↦ B (iX x t) (iY y t) := by
  rw [bilinOfAeEq_apply_apply]
  exact eq_mulAux_iff (hiZ := hiZ)

end ContinuousLinearMap

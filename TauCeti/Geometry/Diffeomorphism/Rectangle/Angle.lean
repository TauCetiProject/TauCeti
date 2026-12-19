/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Rectangle.Pushforward
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Arg
public import TauCeti.Geometry.Manifold.Instances.Icc.Boundary
import TauCeti.Analysis.Normed.Module.Ball.Opens
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens

/-!
# The angle of the pushed-forward horizontal field: Smale's map on the square

Let `R = [a, b] × [c, d]`, `a < b`, `c < d`, be a closed rectangle, a manifold with corners. For a
`C^n` diffeomorphism `f` of `R` and `m + 1 ≤ n`, the pushforward `f_* ∂ₓ` of the horizontal unit
field, read in the plane, is a nowhere vanishing `C^m` map `V_f : R → ℝ²`
(`Diffeomorph.horizontalPushforward`). This file measures its direction by its angle modulo `2π`,
a `C^m` map `θ_f : R → AddCircle (2π)` (`Diffeomorph.horizontalAngle`): at each point `y`,

`V_f y = r (cos t, sin t)` with `r > 0` exactly when `θ_f y = [t]`

(`Diffeomorph.horizontalAngle_apply_eq_coe_iff`). So `θ_f` is the angle function of the unit field
`V_f / |V_f|`. It is the argument of `V_f` read as a complex number
(`Diffeomorph.horizontalAngle_apply`), which is smooth modulo `2π` away from the origin
(`Complex.contMDiffAt_coe_arg`).

* **`θ_f` vanishes where `f` is the identity**, since there `V_f = (1, 0)`. So if `f` is the
  identity near the boundary of `R`, then `θ_f` vanishes near the boundary
  (`Diffeomorph.eventually_horizontalAngle_eq_zero_of_mem_nhdsFixingSubgroup`).
* **`θ_f` vanishes at `y` exactly when `V_f y` is a positive multiple of `(1, 0)`**
  (`Diffeomorph.horizontalAngle_apply_eq_zero_iff`), that is, when `f` sends the horizontal
  direction at `f⁻¹ y` to the horizontal direction at `y`, preserving its orientation.
* **`θ_f` depends continuously on `f`** for the weak Whitney topologies
  (`Diffeomorph.continuous_horizontalAngle`): it is the superposition of the smooth argument on the
  punctured plane with `V_f`, which depends continuously on `f`.

Together these give **Smale's map** (`Diffeomorph.horizontalAngleMap`), the continuous map

`Diff_∂(R) → {C^m angle functions on R vanishing near ∂R}`, `f ↦ θ_f`,

from the `C^n` diffeomorphisms of `R` equal to the identity near the boundary to the angle functions
of the unit vector fields on `R` equal to `∂ₓ` near the boundary. In Smale's proof that `Diff_∂(R)`
is contractible, this map is a fibration: its base is contractible
(`ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_boundary_Icc_prod`), and so is its fibre over
`0`, which consists of the diffeomorphisms preserving every horizontal segment
(`TauCeti.horizontalRectangleDiff`, `TauCeti.contractibleSpace_horizontalRectangleDiff`). The
homotopy lifting property of the map is not treated here.

## Main definitions

* `Diffeomorph.horizontalAngle`: the angle `θ_f` of the pushforward `f_* ∂ₓ`, a `C^m` map into
  `AddCircle (2π)`.
* `Diffeomorph.horizontalAngleMap`: Smale's map `f ↦ θ_f`, a continuous map from the
  diffeomorphisms equal to the identity near the boundary to the angle functions vanishing near
  the boundary.

## Main results

* `Diffeomorph.horizontalAngle_apply_eq_coe_iff`: `θ_f y = [t]` exactly when `V_f y` is a positive
  multiple of `(cos t, sin t)`.
* `Diffeomorph.horizontalAngle_apply_eq_zero_iff`: `θ_f y = 0` exactly when `V_f y` is a positive
  multiple of `(1, 0)`.
* `Diffeomorph.eventually_horizontalAngle_eq_zero_of_mem_nhdsFixingSubgroup`: `θ_f` vanishes near
  every set near which `f` is the identity.
* `Diffeomorph.continuous_horizontalAngle`: `f ↦ θ_f` is continuous for the weak Whitney
  topologies.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626,
  Theorem B and its proof.
-/

public section

open Set Filter Topology Complex
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

open TauCeti ContMDiffMap

/-- The circle `AddCircle (2π)` of angles has positive length. -/
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {a b c d : ℝ} [Fact (a < b)] [Fact (c < d)] {n m : WithTop ℕ∞}

/-- **The angle of the pushforward `f_* ∂ₓ` of the horizontal field** along a `C^n`
diffeomorphism `f` of the rectangle `[a, b] × [c, d]`, for `m + 1 ≤ n`: the `C^m` map sending `y`
to the angle `t` modulo `2π` with `f_* ∂ₓ (y) = r (cos t, sin t)` for some `r > 0`
(`Diffeomorph.horizontalAngle_apply_eq_coe_iff`). It is the argument of `f_* ∂ₓ` read as a complex
number. -/
noncomputable def horizontalAngle
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) :
    C^m⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓘(ℝ), AddCircle (2 * Real.pi)⟯ :=
  ⟨fun y ↦ (arg (equivRealProdCLM.symm (f.horizontalPushforward hmn y)) : AddCircle (2 * Real.pi)),
    fun y ↦ ContMDiffAt.comp (f := fun y ↦ equivRealProdCLM.symm (f.horizontalPushforward hmn y)) y
      (contMDiffAt_coe_arg (equivRealProdCLM.symm.map_ne_zero_iff.2
        (f.horizontalPushforward_ne_zero hmn y)))
      (equivRealProdCLM.symm.contDiff.contMDiff.comp
        (f.horizontalPushforward hmn).contMDiff).contMDiffAt⟩

/-- The angle of `f_* ∂ₓ` at `y` is the argument of the complex number `V₁ + V₂ i`, where
`(V₁, V₂) = f_* ∂ₓ (y)`. -/
theorem horizontalAngle_apply
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) :
    f.horizontalAngle hmn y = (arg ((f.horizontalPushforward hmn y).1 +
      (f.horizontalPushforward hmn y).2 * I) : AddCircle (2 * Real.pi)) := by
  simp only [horizontalAngle, ContMDiffMap.coeFn_mk, equivRealProdCLM_symm_apply]

/-- **The angle of `f_* ∂ₓ` is its polar angle**: it is `t` modulo `2π` at `y` exactly when
`f_* ∂ₓ (y) = r (cos t, sin t)` for some `r > 0`. -/
theorem horizontalAngle_apply_eq_coe_iff
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) (t : ℝ) :
    f.horizontalAngle hmn y = t ↔
      ∃ r : ℝ, 0 < r ∧ f.horizontalPushforward hmn y = r • (Real.cos t, Real.sin t) := by
  have hne :
      ((f.horizontalPushforward hmn y).1 : ℂ) + (f.horizontalPushforward hmn y).2 * I ≠ 0 := by
    rw [← equivRealProdCLM_symm_apply]
    exact equivRealProdCLM.symm.map_ne_zero_iff.2 (f.horizontalPushforward_ne_zero hmn y)
  rw [horizontalAngle_apply, coe_arg_eq_coe_iff hne]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  simp only [Complex.ext_iff, Prod.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
    I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, zero_mul, sub_zero, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, ← ofReal_cos, ← ofReal_sin]

/-- The angle of `f_* ∂ₓ` vanishes at `y` exactly when `f_* ∂ₓ (y)` is a positive multiple of
`(1, 0)`. -/
theorem horizontalAngle_apply_eq_zero_iff
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) :
    f.horizontalAngle hmn y = 0 ↔ ∃ r : ℝ, 0 < r ∧ f.horizontalPushforward hmn y = (r, 0) := by
  rw [← AddCircle.coe_zero, horizontalAngle_apply_eq_coe_iff, Real.cos_zero, Real.sin_zero]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]

/-- The angle of `f_* ∂ₓ` vanishes wherever `f` is the identity nearby. -/
theorem horizontalAngle_eq_zero_of_eventuallyEq
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hmn : m + 1 ≤ n) {y : Icc a b × Icc c d} (hf : ⇑f =ᶠ[𝓝 y] id) :
    f.horizontalAngle hmn y = 0 :=
  (horizontalAngle_apply_eq_zero_iff f hmn y).2
    ⟨1, one_pos, horizontalPushforward_eq_of_eventuallyEq hmn hf⟩

/-- The angle of the pushforward of the horizontal field along the identity vanishes. -/
@[simp]
theorem horizontalAngle_one (hmn : m + 1 ≤ n) :
    (1 : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d)).horizontalAngle hmn = 0 :=
  ContMDiffMap.ext fun _ ↦ horizontalAngle_eq_zero_of_eventuallyEq hmn (.of_forall fun _ ↦ rfl)

/-- If `f` is the identity near a set `s`, such as the boundary of the rectangle, then the angle of
`f_* ∂ₓ` vanishes near `s`. -/
theorem eventually_horizontalAngle_eq_zero_of_mem_nhdsFixingSubgroup
    {s : Set (Icc a b × Icc c d)}
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ nhdsFixingSubgroup s) (hmn : m + 1 ≤ n) :
    ∀ᶠ y in 𝓝ˢ s, f.horizontalAngle hmn y = 0 := by
  filter_upwards [(mem_nhdsFixingSubgroup_iff.mp hf).eventually_nhdsSet] with y hy
  exact horizontalAngle_eq_zero_of_eventuallyEq hmn hy

/-- **The angle of `f_* ∂ₓ` depends continuously on the diffeomorphism `f`**, for the weak
Whitney topologies on the `C^n` diffeomorphisms and on the `C^m` maps of the rectangle into the
circle, `m + 1 ≤ n`. -/
theorem continuous_horizontalAngle (hmn : m + 1 ≤ n) :
    Continuous fun f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        (Icc a b × Icc c d) ↦ f.horizontalAngle hmn := by
  -- The argument modulo `2π`, as a `C^m` map on the punctured plane.
  let g : C^m⟮𝓘(ℝ, ℝ × ℝ), puncturedSpace (ℝ × ℝ); 𝓘(ℝ), AddCircle (2 * Real.pi)⟯ :=
    ⟨fun v ↦ (arg (equivRealProdCLM.symm (v : ℝ × ℝ)) : AddCircle (2 * Real.pi)), fun v ↦
      contMDiffAt_subtype_iff.2 <| (contMDiffAt_coe_arg (equivRealProdCLM.symm.map_ne_zero_iff.2
        (mem_puncturedSpace.1 v.property))).comp _
          equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt⟩
  -- `θ_f` is the superposition of `g` with `f_* ∂ₓ`, which never vanishes.
  have hV : ∀ (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d)) y, f.horizontalPushforward hmn y ∈ puncturedSpace (ℝ × ℝ) :=
    fun f y ↦ mem_puncturedSpace.2 (f.horizontalPushforward_ne_zero hmn y)
  exact ((continuous_comp_codRestrictOpens_manifoldWeakWhitney ((𝓡∂ 1).prod (𝓡∂ 1))
    (Icc a b × Icc c d) (puncturedSpace (ℝ × ℝ)) g).comp
      ((continuous_horizontalPushforward hmn).subtype_mk hV)).congr fun f ↦
        ContMDiffMap.ext fun y ↦ by
          rw [Function.comp_apply, ContMDiffMap.comp_apply, horizontalAngle_apply]
          simp only [g, ContMDiffMap.coeFn_mk, coe_codRestrictOpens_apply,
            equivRealProdCLM_symm_apply]

/-- **Smale's map** on the rectangle `R = [a, b] × [c, d]`: the continuous map sending a `C^n`
diffeomorphism `f` of `R` equal to the identity near the boundary to the angle of `f_* ∂ₓ`, a `C^m`
map `R → AddCircle (2π)` vanishing near the boundary, for `m + 1 ≤ n`. Its target is the space of
angle functions of the unit vector fields on `R` equal to `∂ₓ` near the boundary. -/
noncomputable def horizontalAngleMap (hmn : m + 1 ≤ n) :
    C(nhdsFixingSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := n)
        (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)),
      nhdsZeroAddSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ))
        (G := AddCircle (2 * Real.pi)) (n := m)
        (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) where
  toFun f := ⟨(f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d)).horizontalAngle hmn,
    mem_nhdsZeroAddSubgroup_iff.2
      (eventually_horizontalAngle_eq_zero_of_mem_nhdsFixingSubgroup f.property hmn)⟩
  continuous_toFun := ((continuous_horizontalAngle hmn).comp continuous_subtypeVal).subtype_mk _

/-- Smale's map sends `f` to the angle of `f_* ∂ₓ`. -/
@[simp]
theorem coe_horizontalAngleMap_apply (hmn : m + 1 ≤ n)
    (f : nhdsFixingSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := n)
      (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) :
    (horizontalAngleMap hmn f : C^m⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓘(ℝ),
      AddCircle (2 * Real.pi)⟯) =
      (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        (Icc a b × Icc c d)).horizontalAngle hmn :=
  (rfl)

/-- Smale's map sends the identity to the zero angle function. -/
@[simp]
theorem horizontalAngleMap_one (hmn : m + 1 ≤ n) :
    horizontalAngleMap (a := a) (b := b) (c := c) (d := d) hmn 1 = 0 :=
  Subtype.ext (horizontalAngle_one hmn)

end Diffeomorph

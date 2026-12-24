/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Rectangle
public import TauCeti.Geometry.Diffeomorphism.Rectangle.Pushforward
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Instances.AddCircle.PlaneAngle
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens

/-!
# Smale's angle map on the diffeomorphisms of a rectangle

Let `R = [a, b] × [c, d]`, `a < b`, `c < d`, be a closed rectangle, and let `T > 0`. For a `C^n`
diffeomorphism `f` of `R` and `m + 1 ≤ n`, the pushforward `V_f = f_* ∂ₓ` of the horizontal unit
field, read in the plane (`Diffeomorph.horizontalPushforward`), is a nowhere vanishing `C^m` map
`R → ℝ²`. This file constructs its **angle function**, the `C^m` map

`θ_f = planeAngle T ∘ V_f : R → AddCircle T`

(`Diffeomorph.horizontalAngle`), where `TauCeti.planeAngle T` is the plane angle modulo `T`, smooth
on the punctured plane (`TauCeti.contMDiffOn_planeAngle`). The angle function encodes the unit
vector field `V_f / |V_f|`:

`V_f / |V_f| = (cos (2π θ_f / T), sin (2π θ_f / T))`

(`Diffeomorph.toCircle_horizontalAngle`, written in `ℂ`).

* **Values.** `θ_f` vanishes at `y` exactly when `V_f y` is a positive multiple of `(1, 0)`
  (`Diffeomorph.horizontalAngle_eq_zero_iff`), so `θ_1 = 0`
  (`Diffeomorph.horizontalAngle_one`), and `θ_f` vanishes near every set `s` near which `f` is
  the identity: it lies in `ContMDiffMap.nhdsZeroAddSubgroup s`
  (`Diffeomorph.horizontalAngle_mem_nhdsZeroAddSubgroup`).
* **Continuity.** `f ↦ θ_f` is continuous for the weak Whitney topologies
  (`Diffeomorph.continuous_horizontalAngle`): it is the continuous map `f ↦ V_f`
  (`Diffeomorph.continuous_horizontalPushforward`) followed by superposition with the plane
  angle on the open set `ℝ² ∖ {0}` containing the values of every `V_f`.

Together these give **Smale's map**

`Diff(R rel s) → {θ : R → AddCircle T | θ = 0 near s}`, `f ↦ θ_f`

(`Diffeomorph.horizontalAngleMap`), a continuous map from the diffeomorphisms equal to the identity
near `s` to the `C^m` circle-valued maps vanishing near `s`. In Smale's proof that the
diffeomorphisms of the square equal to the identity near the boundary form a contractible space,
`s` is the boundary of `R`, and the target is then contractible
(`ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_boundary_Icc_prod`).

* **Fibres.** For `s` the boundary of `R`, let `H` be the subgroup of the diffeomorphisms equal to
  the identity near the boundary which map every horizontal segment `[a, b] × {y}` to itself
  (`TauCeti.horizontalRectangleDiff`); it is a contractible space
  (`TauCeti.contractibleSpace_horizontalRectangleDiff`). The fibres of Smale's map are exactly the
  left cosets `f H`: `θ_f = θ_g` if and only if `f⁻¹ ∘ g ∈ H`
  (`Diffeomorph.horizontalAngle_eq_horizontalAngle_iff`,
  `Diffeomorph.ker_horizontalAngleMap`). In particular its fibre over `0` is `H` itself
  (`Diffeomorph.horizontalAngle_eq_zero_iff_mem_horizontalRectangleDiff`). This rests on the
  chain rule: `(f ∘ k)_* ∂ₓ` at `f (k p)` is `df` applied to `dk_p ∂ₓ`, so `θ_(f ∘ k) = θ_f`
  exactly when `dk` sends `∂ₓ` to a positive multiple of `∂ₓ` at every point
  (`Diffeomorph.horizontalAngle_mul_eq_horizontalAngle_iff`), and for `k` equal to the identity
  near the boundary this says that `k ∈ H`
  (`TauCeti.mem_horizontalRectangleDiff_iff_exists_pos_mfderiv_apply_one_zero_eq`).

So Smale's map induces an injective map from the quotient by `H`. The homotopy lifting property
of Smale's map, which identifies the diffeomorphisms with the product of its image and `H`, is not
treated here.

## Main definitions

* `Diffeomorph.horizontalAngle f T hmn`: the angle function of `f_* ∂ₓ`, in `AddCircle T`.
* `Diffeomorph.horizontalAngleMap T hmn s`: Smale's map `f ↦ θ_f` from the diffeomorphisms equal to
  the identity near `s` to the circle-valued maps vanishing near `s`.

## Main results

* `Diffeomorph.toCircle_horizontalAngle`: the angle function is the direction of `f_* ∂ₓ`.
* `Diffeomorph.horizontalAngle_apply_eq_coe_iff`: `θ_f y = [t]` exactly when `f_* ∂ₓ (y)` is a
  positive multiple of `(cos (2π t / T), sin (2π t / T))`.
* `Diffeomorph.horizontalAngle_eq_zero_iff`: it vanishes exactly where `f_* ∂ₓ` is a positive
  multiple of `∂ₓ`.
* `Diffeomorph.horizontalAngle_mem_nhdsZeroAddSubgroup`: it vanishes near every set near which `f`
  is the identity.
* `Diffeomorph.continuous_horizontalAngle`: it depends continuously on `f`.
* `Diffeomorph.horizontalAngle_mul_eq_horizontalAngle_iff`: `θ_(f ∘ k) = θ_f` exactly when `dk`
  sends `∂ₓ` to a positive multiple of `∂ₓ` everywhere.
* `Diffeomorph.horizontalAngle_mul_of_mem_horizontalRectangleDiff`: Smale's map is invariant under
  right multiplication by the diffeomorphisms preserving the horizontal segments.
* `Diffeomorph.horizontalAngle_eq_zero_iff_mem_horizontalRectangleDiff`: a diffeomorphism equal to
  the identity near the boundary has vanishing angle function exactly when it preserves every
  horizontal segment.
* `Diffeomorph.horizontalAngle_eq_horizontalAngle_iff`, `Diffeomorph.ker_horizontalAngleMap`: the
  fibres of Smale's map are the left cosets of the diffeomorphisms preserving the horizontal
  segments.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626,
  Theorem B and its proof.
-/

public section

open Set Filter Topology Complex
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

open TauCeti ContMDiffMap

variable {a b c d : ℝ} [Fact (a < b)] [Fact (c < d)] {n m : WithTop ℕ∞} (T : ℝ) [Fact (0 < T)]

/-- **The angle function of `f_* ∂ₓ`** for a `C^n` diffeomorphism `f` of the rectangle
`[a, b] × [c, d]` and `m + 1 ≤ n`: the `C^m` map `θ_f : y ↦ planeAngle T (V_f y)` into
`AddCircle T`, the plane angle of the pushforward `V_f = f_* ∂ₓ` of the horizontal unit field
(`Diffeomorph.horizontalPushforward`), so that
`V_f / |V_f| = (cos (2π θ_f / T), sin (2π θ_f / T))`. -/
noncomputable def horizontalAngle
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) :
    C^m⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓘(ℝ), AddCircle T⟯ :=
  ⟨fun y ↦ planeAngle T (f.horizontalPushforward hmn y),
    (contMDiffOn_planeAngle m).comp_contMDiff (f.horizontalPushforward hmn).contMDiff
      fun y ↦ f.horizontalPushforward_ne_zero hmn y⟩

/-- The angle function of `f_* ∂ₓ` at `y` is the plane angle of `f_* ∂ₓ` at `y`. -/
@[simp]
theorem horizontalAngle_apply
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) :
    f.horizontalAngle T hmn y = planeAngle T (f.horizontalPushforward hmn y) :=
  (rfl)

/-- **The angle function is the direction of `f_* ∂ₓ`**: its point `exp (2π i θ_f / T)` on the unit
circle is `z / |z|`, where `z ∈ ℂ` is `f_* ∂ₓ` read in `ℂ = ℝ²`. -/
theorem toCircle_horizontalAngle
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) :
    (AddCircle.toCircle (f.horizontalAngle T hmn y) : ℂ) =
      equivRealProd.symm (f.horizontalPushforward hmn y) /
        (‖equivRealProd.symm (f.horizontalPushforward hmn y)‖ : ℂ) :=
  toCircle_planeAngle (Fact.out : 0 < T).ne' (f.horizontalPushforward_ne_zero hmn y)

/-- **The angle function of `f_* ∂ₓ` is its polar angle**: `θ_f` is `t` modulo `T` at `y` exactly
when `f_* ∂ₓ (y) = r (cos (2π t / T), sin (2π t / T))` for some `r > 0`. -/
theorem horizontalAngle_apply_eq_coe_iff
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) (t : ℝ) :
    f.horizontalAngle T hmn y = t ↔ ∃ r : ℝ, 0 < r ∧
      f.horizontalPushforward hmn y =
        r • (Real.cos (2 * Real.pi / T * t), Real.sin (2 * Real.pi / T * t)) := by
  have hv := f.horizontalPushforward_ne_zero hmn y
  have hz : equivRealProd.symm (f.horizontalPushforward hmn y) ≠ 0 :=
    equivRealProdLm.symm.map_ne_zero_iff.2 hv
  have hn : (‖equivRealProd.symm (f.horizontalPushforward hmn y)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  -- Read `r (cos s, sin s)` in `ℂ` as `r exp (s i)`.
  have key (r : ℝ) : f.horizontalPushforward hmn y =
      r • (Real.cos (2 * Real.pi / T * t), Real.sin (2 * Real.pi / T * t)) ↔
      equivRealProd.symm (f.horizontalPushforward hmn y) =
        r * exp ((2 * Real.pi / T * t : ℝ) * I) := by
    rw [← equivRealProd.symm.injective.eq_iff, exp_mul_I]
    refine Eq.congr_right (Complex.ext ?_ ?_) <;> simp <;> ring
  simp only [key]
  rw [horizontalAngle_apply, planeAngle_eq_iff (Fact.out : 0 < T).ne' hv,
    AddCircle.toCircle_apply_mk, Circle.coe_exp]
  constructor
  · intro h
    exact ⟨_, norm_pos_iff.2 hz, by rw [h, mul_div_cancel₀ _ hn]⟩
  · rintro ⟨r, hr, h⟩
    rw [h, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hr.ne')]

/-- **The angle function vanishes exactly where `f_* ∂ₓ` points in the direction of `∂ₓ`**: `θ_f`
is `0` at `y` exactly when `f_* ∂ₓ` at `y` is a positive multiple of `(1, 0)`. -/
theorem horizontalAngle_eq_zero_iff
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) :
    f.horizontalAngle T hmn y = 0 ↔
      (f.horizontalPushforward hmn y).2 = 0 ∧ 0 < (f.horizontalPushforward hmn y).1 :=
  planeAngle_eq_zero_iff (Fact.out : 0 < T).ne' (f.horizontalPushforward_ne_zero hmn y)

/-- If `f` is the identity near `y`, its angle function vanishes at `y`. -/
theorem horizontalAngle_eq_zero_of_eventuallyEq
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hmn : m + 1 ≤ n) {y : Icc a b × Icc c d} (hf : ⇑f =ᶠ[𝓝 y] id) :
    f.horizontalAngle T hmn y = 0 := by
  rw [horizontalAngle_apply, horizontalPushforward_eq_of_eventuallyEq hmn hf, planeAngle_one_zero]

/-- The angle function of the identity is `0`. -/
@[simp]
theorem horizontalAngle_one (hmn : m + 1 ≤ n) :
    (1 : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d)).horizontalAngle T hmn = 0 :=
  ContMDiffMap.ext fun _ ↦
    horizontalAngle_eq_zero_of_eventuallyEq T hmn (.of_forall fun _ ↦ rfl)

/-- **The angle function vanishes near every set near which `f` is the identity**: if `f` is the
identity near `s`, such as the boundary of the rectangle, then `θ_f` vanishes near `s`. -/
theorem horizontalAngle_mem_nhdsZeroAddSubgroup {s : Set (Icc a b × Icc c d)}
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ nhdsFixingSubgroup s) (hmn : m + 1 ≤ n) :
    f.horizontalAngle T hmn ∈ nhdsZeroAddSubgroup s := by
  rw [mem_nhdsZeroAddSubgroup_iff]
  filter_upwards [(mem_nhdsFixingSubgroup_iff.mp hf).eventually_nhdsSet] with y hy
  exact horizontalAngle_eq_zero_of_eventuallyEq T hmn hy

/-- **The angle function of `f_* ∂ₓ` depends continuously on `f`**, for the weak Whitney topologies
on the `C^n` diffeomorphisms and on the `C^m` maps of the rectangle into `AddCircle T`,
`m + 1 ≤ n`. -/
theorem continuous_horizontalAngle (hmn : m + 1 ≤ n) :
    Continuous fun f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        (Icc a b × Icc c d) ↦ f.horizontalAngle T hmn := by
  -- The plane angle, as a `C^m` map on the punctured plane.
  let g : C^m⟮𝓘(ℝ, ℝ × ℝ), puncturedSpace (ℝ × ℝ); 𝓘(ℝ), AddCircle T⟯ :=
    ⟨fun v ↦ planeAngle T v, fun v ↦ contMDiffAt_subtype_iff.mpr
      ((contMDiffOn_planeAngle m).contMDiffAt
        (isOpen_compl_singleton.mem_nhds (mem_puncturedSpace.mp v.property)))⟩
  have hV (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d)) (y : Icc a b × Icc c d) :
      f.horizontalPushforward hmn y ∈ puncturedSpace (ℝ × ℝ) :=
    mem_puncturedSpace.mpr (f.horizontalPushforward_ne_zero hmn y)
  -- On the maps with values in the punctured plane, `compOpens g 0` is superposition with `g`.
  have hfun : (fun f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d) ↦ f.horizontalAngle T hmn) =
      compOpens g 0 ∘ fun f ↦ f.horizontalPushforward hmn :=
    funext fun f ↦ ContMDiffMap.ext fun y ↦ (compOpens_apply g 0 (hV f) y).symm
  rw [hfun, continuous_iff_continuousAt]
  exact fun f ↦ (continuousAt_compOpens_manifoldWeakWhitney g 0 (hV f)).comp
    (continuous_horizontalPushforward hmn).continuousAt

/-- **Smale's map** `f ↦ θ_f`, sending a `C^n` diffeomorphism of the rectangle equal to the
identity near `s` to the angle function of `f_* ∂ₓ`, a `C^m` map into `AddCircle T` vanishing near
`s`, for `m + 1 ≤ n`. It is continuous for the weak Whitney topologies. -/
noncomputable def horizontalAngleMap (hmn : m + 1 ≤ n) (s : Set (Icc a b × Icc c d)) :
    C(nhdsFixingSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := n) s,
      nhdsZeroAddSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ)) (G := AddCircle T) (n := m) s)
    where
  toFun f := ⟨(f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
    (Icc a b × Icc c d)).horizontalAngle T hmn,
    horizontalAngle_mem_nhdsZeroAddSubgroup T f.property hmn⟩
  continuous_toFun :=
    ((continuous_horizontalAngle T hmn).comp continuous_subtypeVal).subtype_mk _

/-- Smale's map sends `f` to the angle function of `f_* ∂ₓ`. -/
@[simp]
theorem coe_horizontalAngleMap_apply (hmn : m + 1 ≤ n) (s : Set (Icc a b × Icc c d))
    (f : nhdsFixingSubgroup (I := (𝓡∂ 1).prod (𝓡∂ 1)) (n := n) s) :
    (horizontalAngleMap T hmn s f : C^m⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓘(ℝ),
      AddCircle T⟯) =
      (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        (Icc a b × Icc c d)).horizontalAngle T hmn :=
  (rfl)

/-- Smale's map sends the identity to the zero angle function. -/
@[simp]
theorem horizontalAngleMap_one (hmn : m + 1 ≤ n) (s : Set (Icc a b × Icc c d)) :
    horizontalAngleMap T hmn s 1 = 0 :=
  Subtype.ext (horizontalAngle_one T hmn)

/-- **Smale's map is invariant exactly under the maps preserving the direction of `∂ₓ`**: for
`C^n` diffeomorphisms `f` and `k` of the rectangle, the angle functions of `f ∘ k` and `f` agree
exactly when the differential of `k` sends the horizontal unit vector at every point `p` to a
positive multiple of the horizontal unit vector at `k p`. -/
theorem horizontalAngle_mul_eq_horizontalAngle_iff (hmn : m + 1 ≤ n)
    (f k : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)) :
    (f * k).horizontalAngle T hmn = f.horizontalAngle T hmn ↔
      ∀ p : Icc a b × Icc c d, ∃ r : ℝ, 0 < r ∧
        mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) k p
            ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) =
          (r • (1 : TangentSpace (𝓡∂ 1) (k p).1), (0 : TangentSpace (𝓡∂ 1) (k p).2)) := by
  have hn : n ≠ 0 := (zero_lt_one.trans_le (le_trans le_add_self hmn)).ne'
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  -- The two pushforwards at `f (k p)` are `L (dk_p ∂ₓ)` and `L ∂ₓ` for the injective linear map
  -- `L = ι ∘ df_{k p}`, `ι` the inclusion of the rectangle.
  set L : (p : Icc a b × Icc c d) → TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) (k p) →L[ℝ] ℝ × ℝ :=
    fun p ↦ (subtypeValRectangleTangentEquiv (f (k p))).toContinuousLinearMap.comp
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f (k p)) with hL
  have hfk (p : Icc a b × Icc c d) : (f * k).horizontalPushforward hmn (f (k p)) =
      L p (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) k p
        ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2))) :=
    horizontalPushforward_mul_apply_apply hmn f k p
  have hf (p : Icc a b × Icc c d) : f.horizontalPushforward hmn (f (k p)) =
      L p ((1 : TangentSpace (𝓡∂ 1) (k p).1), (0 : TangentSpace (𝓡∂ 1) (k p).2)) :=
    horizontalPushforward_apply_apply f hmn (k p)
  have hLinj (p : Icc a b × Icc c d) : Function.Injective (L p) := by
    obtain ⟨e, he⟩ := f.isInvertible_mfderiv hn (x := k p)
    rw [hL, ContinuousLinearMap.coe_comp, ← he]
    exact (subtypeValRectangleTangentEquiv (f (k p))).injective.comp e.injective
  -- The pair `(r • 1, 0)` of factor tangent vectors is `r • (1, 0)`.
  have hpair (p : Icc a b × Icc c d) (r : ℝ) :
      (r • (1 : TangentSpace (𝓡∂ 1) (k p).1), (0 : TangentSpace (𝓡∂ 1) (k p).2)) =
        r • ((1 : TangentSpace (𝓡∂ 1) (k p).1), (0 : TangentSpace (𝓡∂ 1) (k p).2)) :=
    Prod.ext rfl (smul_zero r).symm
  constructor
  · intro h p
    have hp : planeAngle T ((f * k).horizontalPushforward hmn (f (k p))) =
        planeAngle T (f.horizontalPushforward hmn (f (k p))) := by
      rw [← horizontalAngle_apply, ← horizontalAngle_apply, h]
    -- Both pushforwards are nonzero, so equal angles make them positively proportional.
    obtain ⟨r, hr, hrv⟩ := (planeAngle_eq_planeAngle_iff hT
      (horizontalPushforward_ne_zero f hmn (f (k p)))
      (horizontalPushforward_ne_zero (f * k) hmn (f (k p)))).1 hp.symm
    refine ⟨r, hr, hLinj p ?_⟩
    rw [← hfk, hrv, hf, hpair]
    -- `rw` does not see the pair as a vector of the product tangent space, so this is a term.
    exact ((L p).map_smul r _).symm
  · intro h
    ext y
    obtain ⟨p, rfl⟩ : ∃ p, f (k p) = y := ⟨k.symm (f.symm y), by simp⟩
    obtain ⟨r, hr, hrp⟩ := h p
    rw [horizontalAngle_apply, horizontalAngle_apply, hfk, hf, hrp, hpair]
    exact (congrArg (planeAngle T) ((L p).map_smul r _)).trans (planeAngle_smul hr _)

/-- **Smale's map is invariant under the diffeomorphisms preserving the horizontal segments**:
if `k` maps every horizontal segment of the rectangle to itself and is the identity near the
boundary, then `f ∘ k` and `f` have the same angle function. -/
theorem horizontalAngle_mul_of_mem_horizontalRectangleDiff (hmn : m + 1 ≤ n)
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    {k : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hk : k ∈ horizontalRectangleDiff a b c d n) :
    (f * k).horizontalAngle T hmn = f.horizontalAngle T hmn :=
  (horizontalAngle_mul_eq_horizontalAngle_iff T hmn f k).2
    (exists_pos_mfderiv_apply_one_zero_eq_of_mem_horizontalRectangleDiff
      (zero_lt_one.trans_le (le_trans le_add_self hmn)).ne' hk)

/-- For `k` equal to the identity near the boundary, `f ∘ k` and `f` have the same angle function
exactly when `k` maps every horizontal segment of the rectangle to itself. -/
theorem horizontalAngle_mul_eq_horizontalAngle_iff_mem_horizontalRectangleDiff (hmn : m + 1 ≤ n)
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    {k : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hk : k ∈ nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) :
    (f * k).horizontalAngle T hmn = f.horizontalAngle T hmn ↔
      k ∈ horizontalRectangleDiff a b c d n := by
  rw [horizontalAngle_mul_eq_horizontalAngle_iff,
    mem_horizontalRectangleDiff_iff_exists_pos_mfderiv_apply_one_zero_eq
      (zero_lt_one.trans_le (le_trans le_add_self hmn)).ne']
  exact ⟨fun h ↦ ⟨hk, h⟩, And.right⟩

/-- **The fibre of Smale's map over `0`**: a diffeomorphism of the rectangle equal to the
identity near the boundary has vanishing angle function, that is pushes `∂ₓ` forward to a positive
multiple of `∂ₓ` everywhere, exactly when it maps every horizontal segment `[a, b] × {y}` to
itself. -/
theorem horizontalAngle_eq_zero_iff_mem_horizontalRectangleDiff (hmn : m + 1 ≤ n)
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) :
    f.horizontalAngle T hmn = 0 ↔ f ∈ horizontalRectangleDiff a b c d n := by
  simpa using horizontalAngle_mul_eq_horizontalAngle_iff_mem_horizontalRectangleDiff T hmn 1 hf

/-- **The fibres of Smale's map are the cosets of the diffeomorphisms preserving the horizontal
segments**: two diffeomorphisms `f` and `g` of the rectangle such that `f⁻¹ ∘ g` is the identity
near the boundary, for instance two diffeomorphisms equal to the identity near the boundary, have
the same angle function exactly when `f⁻¹ ∘ g` maps every horizontal segment to itself. -/
theorem horizontalAngle_eq_horizontalAngle_iff (hmn : m + 1 ≤ n)
    {f g : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hfg : f⁻¹ * g ∈ nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) :
    f.horizontalAngle T hmn = g.horizontalAngle T hmn ↔
      f⁻¹ * g ∈ horizontalRectangleDiff a b c d n := by
  rw [← horizontalAngle_mul_eq_horizontalAngle_iff_mem_horizontalRectangleDiff T hmn f hfg,
    mul_inv_cancel_left, eq_comm]

/-- **The fibres of Smale's map are the left cosets** of the diffeomorphisms preserving the
horizontal segments: the equivalence relation of having the same image under Smale's map
`f ↦ θ_f`, on the diffeomorphisms of the rectangle equal to the identity near the boundary, is the
relation `f⁻¹ ∘ g ∈ H` of the subgroup `H` of those preserving every horizontal segment. -/
theorem ker_horizontalAngleMap (hmn : m + 1 ≤ n) :
    Setoid.ker (horizontalAngleMap (a := a) (b := b) (c := c) (d := d) (n := n) T hmn
        (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d))) =
      QuotientGroup.leftRel ((horizontalRectangleDiff a b c d n).subgroupOf
        (nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))) := by
  ext f g
  rw [Setoid.ker_def, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    Subgroup.coe_inv, Subtype.ext_iff, coe_horizontalAngleMap_apply, coe_horizontalAngleMap_apply]
  exact horizontalAngle_eq_horizontalAngle_iff T hmn (mul_mem (inv_mem f.property) g.property)

end Diffeomorph

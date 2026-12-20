/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Rectangle
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Icc.Deriv
public import TauCeti.Geometry.Manifold.Instances.Rectangle
import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
import TauCeti.Geometry.Manifold.Riemannian.Interval.Basic

/-!
# Pushing the horizontal field forward along diffeomorphisms of a rectangle

Let `R = [a, b] × [c, d]`, `a < b`, `c < d`, be a closed rectangle, a manifold with corners, and
let `∂ₓ` be its horizontal unit field, the tangent vector `(1, 0)` at every point. For a `C^n`
diffeomorphism `f` of `R` and `m + 1 ≤ n`, this file constructs the pushforward `f_* ∂ₓ`, read in
the plane through the inclusion `R ⊆ ℝ²`, as a `C^m` map `V_f : R → ℝ × ℝ`
(`Diffeomorph.horizontalPushforward`). Writing `f = (f₁, f₂)` in coordinates,

`V_f (y) = (∂ₓ f₁ (f⁻¹ y), ∂ₓ f₂ (f⁻¹ y))`

(`Diffeomorph.horizontalPushforward_apply`), with one-sided derivatives on the boundary. That is,
`V_f (f p)` is the image of the tangent vector `df_p (∂ₓ)` under the derivative of the inclusion
`R ⊆ ℝ²` (`Diffeomorph.horizontalPushforward_apply_apply`).

* **`V_f` never vanishes** (`Diffeomorph.horizontalPushforward_ne_zero`), since the derivative of
  `f` and that of the inclusion `R ⊆ ℝ²` are injective at every point, including the corners.
* **`V_f` is `∂ₓ` where `f` is the identity**: if `f` is the identity near `y`, then
  `V_f y = (1, 0)` (`Diffeomorph.horizontalPushforward_eq_of_eventuallyEq`). So if `f` is the
  identity near a set `s`, for instance the boundary of `R`, then `V_f = (1, 0)` near `s`
  (`Diffeomorph.eventually_horizontalPushforward_eq_of_mem_nhdsFixingSubgroup`), and
  `V_1 = (1, 0)` (`Diffeomorph.horizontalPushforward_one`).
* **Chain rule.** `V_(f ∘ k)` at `f (k p)` is the image in the plane of `df_{k p} (dk_p ∂ₓ)`
  (`Diffeomorph.horizontalPushforward_mul_apply_apply`).
* **Horizontal `V_f` preserves the horizontal segments**: if `f` is the identity near the boundary
  of `R` and `V_f` has vanishing second coordinate everywhere, then `f` maps every horizontal
  segment to itself
  (`Diffeomorph.mem_horizontalRectangleDiff_of_horizontalPushforward_snd_eq_zero`).
* **`V_f` depends continuously on `f`** for the weak Whitney topologies
  (`Diffeomorph.continuous_horizontalPushforward`). It is assembled from continuous operations:
  the derivative along the interval factor (`ContMDiffMap.derivIcc`), pairing, inversion of
  diffeomorphisms, lowering the order of differentiability and composition.

In Smale's proof that the diffeomorphisms of the square equal to the identity near the boundary
form a contractible space, the map `f ↦ V_f / |V_f|` sends these diffeomorphisms to the unit
vector fields on the square equal to `∂ₓ` near the boundary. Its fibre over `∂ₓ` consists of the
diffeomorphisms preserving every horizontal segment (`TauCeti.horizontalRectangleDiff`), and the
space of such unit vector fields, read through their angle functions, is contractible
(`ContMDiffMap.contractibleSpace_nhdsZeroAddSubgroup_boundary_Icc_prod`). This file supplies the
field `V_f` and its continuity. Its normalization to angle functions is
`Diffeomorph.horizontalAngle`, in `TauCeti.Geometry.Diffeomorphism.Rectangle.Angle`; the homotopy
lifting property of the map is not treated here.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626,
  Theorem B and its proof.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

open TauCeti ContMDiffMap

variable {a b c d : ℝ} [Fact (a < b)] [Fact (c < d)] {n m : WithTop ℕ∞}

/-- The inverse of a `C^n` diffeomorphism of the rectangle, as a `C^m` map for `m + 1 ≤ n`. -/
private noncomputable def symmOfLE
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) :
    C^m⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; (𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d⟯ :=
  ⟨f.symm, f.symm.contMDiff.of_le (le_trans le_self_add hmn)⟩

/-- The inverse of `f` as a `C^m` map evaluates to `f.symm`. -/
private theorem symmOfLE_apply
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) : symmOfLE f hmn y = f.symm y :=
  rfl

/-- **The pushforward `f_* ∂ₓ` of the horizontal unit field** along a `C^n` diffeomorphism `f` of
the rectangle `[a, b] × [c, d]`, for `m + 1 ≤ n`, read in the plane through the inclusion of the
rectangle: the `C^m` map `y ↦ (∂ₓ f₁ (f⁻¹ y), ∂ₓ f₂ (f⁻¹ y))`, where `f₁` and `f₂` are the
coordinates of `f` (`Diffeomorph.horizontalPushforward_apply`). -/
noncomputable def horizontalPushforward
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) :
    C^m⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯ :=
  ((derivIcc hmn ((subtypeValIcc.comp ContMDiffMap.fst).comp f.toContMDiffMap)).prodMkSpace
    (derivIcc hmn ((subtypeValIcc.comp ContMDiffMap.snd).comp f.toContMDiffMap))).comp
      (symmOfLE f hmn)

/-- The pushforward of the horizontal field at `y` is the pair of horizontal derivatives of the
coordinates of `f` at `f⁻¹ y`. -/
theorem horizontalPushforward_apply
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) :
    f.horizontalPushforward hmn y =
      (mvfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (fun p ↦ ((f p).1 : ℝ)) (f.symm y)
          ((1 : TangentSpace (𝓡∂ 1) (f.symm y).1), (0 : TangentSpace (𝓡∂ 1) (f.symm y).2)),
        mvfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (fun p ↦ ((f p).2 : ℝ)) (f.symm y)
          ((1 : TangentSpace (𝓡∂ 1) (f.symm y).1), (0 : TangentSpace (𝓡∂ 1) (f.symm y).2))) := by
  have h1 : ⇑((subtypeValIcc.comp ContMDiffMap.fst).comp f.toContMDiffMap) =
      fun p ↦ ((f p).1 : ℝ) := by
    funext p
    simp only [ContMDiffMap.comp_apply, coe_subtypeValIcc, coe_toContMDiffMap,
      ContMDiffMap.fst_apply]
  have h2 : ⇑((subtypeValIcc.comp ContMDiffMap.snd).comp f.toContMDiffMap) =
      fun p ↦ ((f p).2 : ℝ) := by
    funext p
    simp only [ContMDiffMap.comp_apply, coe_subtypeValIcc, coe_toContMDiffMap,
      ContMDiffMap.snd_apply]
  rw [horizontalPushforward, ContMDiffMap.comp_apply, prodMkSpace_apply, derivIcc_apply,
    derivIcc_apply, h1, h2, symmOfLE_apply]

/-- **The pushforward of the horizontal field at `f p`** is the image in the plane of the tangent
vector `df_p (∂ₓ)`, under the derivative of the inclusion of the rectangle
(`TauCeti.subtypeValRectangleTangentEquiv`). -/
theorem horizontalPushforward_apply_apply
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (p : Icc a b × Icc c d) :
    f.horizontalPushforward hmn (f p) = subtypeValRectangleTangentEquiv (f p)
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p
        ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2))) := by
  have hf := f.contMDiff.mdifferentiableAt (zero_lt_one.trans_le (le_trans le_add_self hmn)).ne'
    (x := p)
  have h := horizontalPushforward_apply f hmn (f p)
  -- Replace `f.symm (f p)` by `p` everywhere, including in the types of the tangent vectors.
  generalize hq : f.symm (f p) = q at h
  rw [symm_apply_apply] at hq
  subst hq
  refine h.trans ((Prod.ext ?_ ?_).trans (subtypeValRectangleTangentEquiv_apply (f p) _).symm)
  · exact (mvfderiv_coe_fst_rectangle_apply hf _).trans (subtypeValIccTangentEquiv_apply _ _)
  · exact (mvfderiv_coe_snd_rectangle_apply hf _).trans (subtypeValIccTangentEquiv_apply _ _)

/-- **The chain rule for the pushforward of the horizontal field**: the pushforward of `∂ₓ` along
`f ∘ k` at `f (k p)` is the image in the plane of the tangent vector `df_{k p} (dk_p ∂ₓ)`. -/
theorem horizontalPushforward_mul_apply_apply (hmn : m + 1 ≤ n)
    (f k : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (p : Icc a b × Icc c d) :
    (f * k).horizontalPushforward hmn (f (k p)) = subtypeValRectangleTangentEquiv (f (k p))
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f (k p)
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) k p
          ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)))) := by
  have hn : n ≠ 0 := (zero_lt_one.trans_le (le_trans le_add_self hmn)).ne'
  have hcomp : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) (f * k) p =
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f (k p)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) k p) := by
    rw [coe_mul]
    exact mfderiv_comp p (f.contMDiff.mdifferentiableAt hn) (k.contMDiff.mdifferentiableAt hn)
  rw [← mul_apply, horizontalPushforward_apply_apply, hcomp]
  -- `rw [ContinuousLinearMap.comp_apply]` fails since the codomain of the composite is the tangent
  -- space at `f (k p)`, not at `(f * k) p`; the two points agree by definition.
  rfl

/-- **The pushforward of the horizontal field never vanishes**, including on the boundary and at
the corners of the rectangle. -/
theorem horizontalPushforward_ne_zero
    (f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
    (hmn : m + 1 ≤ n) (y : Icc a b × Icc c d) : f.horizontalPushforward hmn y ≠ 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, f p = y := ⟨f.symm y, f.apply_symm_apply y⟩
  rw [horizontalPushforward_apply_apply]
  intro h
  -- The derivatives of the inclusion and of the diffeomorphism `f` are injective, so the vector
  -- `(1, 0)` would vanish.
  set v : TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) p :=
    ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2))
  have hv : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p v = 0 :=
    (subtypeValRectangleTangentEquiv _).map_eq_zero_iff.mp h
  obtain ⟨e, he⟩ := f.isInvertible_mfderiv
    (zero_lt_one.trans_le (le_trans le_add_self hmn)).ne' (x := p)
  have hv0 : v = 0 :=
    e.injective ((congrArg (fun L ↦ L v) he).trans (hv.trans (map_zero e).symm))
  have h10 : (1 : TangentSpace (𝓡∂ 1) p.1) = 0 := congrArg Prod.fst hv0
  have h11 := mfderiv_subtypeVal_Icc_one p.1
  rw [h10, map_zero] at h11
  exact zero_ne_one (α := ℝ) h11

/-- **The pushforward of the horizontal field is `∂ₓ` where `f` is the identity**: if `f` is the
identity near `y`, then `f_* ∂ₓ` is `(1, 0)` at `y`. -/
theorem horizontalPushforward_eq_of_eventuallyEq
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hmn : m + 1 ≤ n) {y : Icc a b × Icc c d} (hf : ⇑f =ᶠ[𝓝 y] id) :
    f.horizontalPushforward hmn y = (1, 0) := by
  have hy : f y = y := hf.self_of_nhds
  have hD : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f y =
      ContinuousLinearMap.id ℝ (TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) y) :=
    ((hasMFDerivAt_id y).congr_of_eventuallyEq hf).mfderiv
  have h := horizontalPushforward_apply_apply f hmn y
  rw [hD, hy] at h
  refine h.trans ((subtypeValRectangleTangentEquiv_apply y _).trans (Prod.ext ?_ ?_))
  -- Evaluate the identity at `(1, 0)` and take the components of the pair.
  · dsimp only [ContinuousLinearMap.coe_id', _root_.id]
    -- The unit tangent vector of `[a, b]` has the sign of its chart as coordinate.
    rw [one_tangentSpace_Icc_apply]
    split_ifs <;> norm_num
  · dsimp only [ContinuousLinearMap.coe_id', _root_.id]
    -- The zero tangent vector of `[c, d]` is the zero of the model space
    -- `EuclideanSpace ℝ (Fin 1)`, which `simp` does not see through `TangentSpace`.
    change _ * WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0
    rw [WithLp.ofLp_zero, Pi.zero_apply, mul_zero]

/-- The pushforward of the horizontal field along the identity is the constant field `(1, 0)`. -/
@[simp]
theorem horizontalPushforward_one (hmn : m + 1 ≤ n) :
    (1 : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d)).horizontalPushforward hmn = ContMDiffMap.const (1, 0) :=
  ContMDiffMap.ext fun _ ↦ horizontalPushforward_eq_of_eventuallyEq hmn (.of_forall fun _ ↦ rfl)

/-- If `f` is the identity near a set `s`, such as the boundary of the rectangle, then the
pushforward of the horizontal field is `(1, 0)` near `s`. -/
theorem eventually_horizontalPushforward_eq_of_mem_nhdsFixingSubgroup
    {s : Set (Icc a b × Icc c d)}
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ nhdsFixingSubgroup s) (hmn : m + 1 ≤ n) :
    ∀ᶠ y in 𝓝ˢ s, f.horizontalPushforward hmn y = (1, 0) := by
  filter_upwards [(mem_nhdsFixingSubgroup_iff.mp hf).eventually_nhdsSet] with y hy
  exact horizontalPushforward_eq_of_eventuallyEq hmn hy

/-- **The pushforward of the horizontal field depends continuously on the diffeomorphism**, for
the weak Whitney topologies on the `C^n` diffeomorphisms and on the `C^m` maps of the rectangle,
`m + 1 ≤ n`. -/
theorem continuous_horizontalPushforward (hmn : m + 1 ≤ n) :
    Continuous fun f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
        (Icc a b × Icc c d) ↦ f.horizontalPushforward hmn := by
  have hφ : Continuous fun f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d) ↦ f.toContMDiffMap := continuous_toContMDiffMap
  -- The horizontal derivatives of the two coordinates of `f`.
  have h1 : Continuous fun f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d) ↦
        derivIcc hmn ((subtypeValIcc.comp ContMDiffMap.fst).comp f.toContMDiffMap) :=
    (derivIcc hmn).continuous.comp ((continuous_postcomp_manifoldWeakWhitney _).comp hφ)
  have h2 : Continuous fun f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯
      (Icc a b × Icc c d) ↦
        derivIcc hmn ((subtypeValIcc.comp ContMDiffMap.snd).comp f.toContMDiffMap) :=
    (derivIcc hmn).continuous.comp ((continuous_postcomp_manifoldWeakWhitney _).comp hφ)
  -- The inverse of `f`, as a `C^m` map.
  have hinv : Continuous (X := (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1),
      (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d))
      (Y := C^m⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; (𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d⟯)
      fun f ↦ symmOfLE f hmn :=
    (continuous_mk_of_le_manifoldWeakWhitney (le_trans le_self_add hmn)).comp
      (continuous_toContMDiffMap.comp continuous_symm)
  have hpair := Continuous.comp (continuous_prodMkSpace_manifoldWeakWhitney
    (I := (𝓡∂ 1).prod (𝓡∂ 1)) (M := Icc a b × Icc c d) (F := ℝ) (F' := ℝ) (n := m))
    (h1.prodMk h2)
  exact Continuous.comp continuous_comp_manifoldWeakWhitney (hpair.prodMk hinv)

/-- **A diffeomorphism whose pushforward of `∂ₓ` is horizontal preserves the horizontal
segments**: a diffeomorphism of the rectangle equal to the identity near the boundary, such that
`f_* ∂ₓ` has vanishing second coordinate everywhere, maps every horizontal segment `[a, b] × {y}`
to itself. -/
theorem mem_horizontalRectangleDiff_of_horizontalPushforward_snd_eq_zero (hmn : m + 1 ≤ n)
    {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}
    (hf : f ∈ nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)))
    (h : ∀ y, (f.horizontalPushforward hmn y).2 = 0) : f ∈ horizontalRectangleDiff a b c d n := by
  have hn : n ≠ 0 := (zero_lt_one.trans_le (le_trans le_add_self hmn)).ne'
  refine (mem_horizontalRectangleDiff_iff_snd_mfderiv_apply_eq_zero hn).2 ⟨hf, fun p v ↦ ?_⟩
  -- The image `w` of `(1, 0)` is horizontal: its pushforward to the plane has second
  -- coordinate `0`, and that coordinate is a nonzero multiple of the second component of `w`.
  set w := mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p
    ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2))
  have hw : w.2 = 0 := by
    have h := h (f p)
    rw [horizontalPushforward_apply_apply] at h
    have h' : (if ((f p).2 : ℝ) < d then (1 : ℝ) else -1) * w.2 0 = 0 :=
      (congrArg Prod.snd (subtypeValRectangleTangentEquiv_apply (f p) w)).symm.trans h
    have hs : (if ((f p).2 : ℝ) < d then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    exact PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact (mul_eq_zero.1 h').resolve_left hs
  -- Every tangent vector of `[a, b]` is a multiple of `1`, so `(v, 0)` is a multiple of `(1, 0)`.
  have hv : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p (v, 0) =
      mvfderiv (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) p.1 v • w := by
    have hvv : ((v, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) p) =
        mvfderiv (𝓡∂ 1) (Subtype.val : Icc a b → ℝ) p.1 v •
          ((1 : TangentSpace (𝓡∂ 1) p.1), (0 : TangentSpace (𝓡∂ 1) p.2)) :=
      Prod.ext (eq_mvfderiv_subtypeVal_smul_one_Icc p.1 v) (smul_zero _).symm
    exact (congrArg _ hvv).trans
      ((mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p).map_smul _ _)
  rw [hv]
  exact (Prod.smul_snd _ w).trans (by rw [hw, smul_zero])

end Diffeomorph

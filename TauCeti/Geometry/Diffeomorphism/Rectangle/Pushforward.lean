/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.IccDeriv
public import TauCeti.Geometry.Manifold.Instances.Rectangle
import TauCeti.Geometry.Diffeomorphism.Inversion
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Prod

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
field `V_f` and its continuity; the normalization to angle functions and the homotopy lifting
property of the map are not treated here.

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
    simp only [ContMDiffMap.comp_apply, coe_subtypeValIcc, coe_toContMDiffMap]
    -- `ContMDiffMap.fst` is `Prod.fst` by definition; Mathlib has no `apply` lemma for it.
    rfl
  have h2 : ⇑((subtypeValIcc.comp ContMDiffMap.snd).comp f.toContMDiffMap) =
      fun p ↦ ((f p).2 : ℝ) := by
    funext p
    simp only [ContMDiffMap.comp_apply, coe_subtypeValIcc, coe_toContMDiffMap]
    -- `ContMDiffMap.snd` is `Prod.snd` by definition; Mathlib has no `apply` lemma for it.
    rfl
  rw [horizontalPushforward, ContMDiffMap.comp_apply, prodMkSpace_apply, derivIcc_apply,
    derivIcc_apply, h1, h2]
  -- `symmOfLE f hmn` is `f.symm` by definition.
  rfl

/-- The derivative of the first coordinate of a map into the rectangle is the derivative of the
inclusion of `[a, b]` applied to the first component of the tangent vector. -/
private theorem mvfderiv_coe_fst_apply {f : Icc a b × Icc c d → Icc a b × Icc c d}
    {p : Icc a b × Icc c d}
    (hf : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p)
    (v : TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) p) :
    mvfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (fun q ↦ ((f q).1 : ℝ)) p v =
      subtypeValIccTangentEquiv (f p).1
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p v).1 := by
  have hval := (contMDiff_subtypeVal_Icc (x := a) (y := b) (n := 1)).mdifferentiableAt
    one_ne_zero (x := (f p).1)
  rw [show (fun q ↦ ((f q).1 : ℝ)) = (Subtype.val ∘ Prod.fst) ∘ f from rfl,
    mvfderiv_comp_apply p (hval.comp _ mdifferentiableAt_fst) hf,
    mvfderiv_comp_apply _ hval mdifferentiableAt_fst, mfderiv_fst]
  -- The real derivative of the inclusion is the tangent equivalence of the interval.
  exact (DFunLike.congr_fun (subtypeValIccTangentEquiv_toContinuousLinearMap (f p).1) _).symm

/-- The derivative of the second coordinate of a map into the rectangle is the derivative of the
inclusion of `[c, d]` applied to the second component of the tangent vector. -/
private theorem mvfderiv_coe_snd_apply {f : Icc a b × Icc c d → Icc a b × Icc c d}
    {p : Icc a b × Icc c d}
    (hf : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p)
    (v : TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) p) :
    mvfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) (fun q ↦ ((f q).2 : ℝ)) p v =
      subtypeValIccTangentEquiv (f p).2
        (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) f p v).2 := by
  have hval := (contMDiff_subtypeVal_Icc (x := c) (y := d) (n := 1)).mdifferentiableAt
    one_ne_zero (x := (f p).2)
  rw [show (fun q ↦ ((f q).2 : ℝ)) = (Subtype.val ∘ Prod.snd) ∘ f from rfl,
    mvfderiv_comp_apply p (hval.comp _ mdifferentiableAt_snd) hf,
    mvfderiv_comp_apply _ hval mdifferentiableAt_snd, mfderiv_snd]
  -- The real derivative of the inclusion is the tangent equivalence of the interval.
  exact (DFunLike.congr_fun (subtypeValIccTangentEquiv_toContinuousLinearMap (f p).2) _).symm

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
  · exact (mvfderiv_coe_fst_apply hf _).trans (subtypeValIccTangentEquiv_apply _ _)
  · exact (mvfderiv_coe_snd_apply hf _).trans (subtypeValIccTangentEquiv_apply _ _)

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
  -- The unit tangent vector of `[a, b]` has the sign of its chart as coordinate.
  · have h1 : (if (y.1 : ℝ) < b then (1 : ℝ) else -1) * WithLp.ofLp (p := 2)
        (1 : TangentSpace (𝓡∂ 1) y.1) 0 = 1 := by
      rw [one_tangentSpace_Icc_apply]
      split_ifs <;> norm_num
    exact h1
  · exact mul_zero _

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

end Diffeomorph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Contraction
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Prod

/-!
# The derivative of pullbacks along a family of maps

Let `p : ℝ → M → N` be a family of maps, jointly `C²` in the time `u` and the point `y`, and
write `V_t y = ∂_u p u y |_{u = t}` for its velocity at time `t`, a section of the pullback
bundle `p_t^* TN` (`Manifold.curveVelocity`). For a `C¹` form `ω` on `N`, the pullbacks
`p_u^* ω` vary differentiably with `u`, and their velocity is given by **Cartan's formula for a
moving map**:

`∂_u (p_u^* ω) |_{u = t} = d (C_(p_t, V_t) ω) + C_(p_t, V_t) (dω)`

(`TauCeti.hasDerivAt_mpullback_family`), where `C_(p, V)` is the contraction along a map
(`TauCeti.contractionAlongMap`). In degree zero the first term is absent:
`∂_u (p_u^* f) |_{u = t} = C_(p_t, V_t) (df)` (`TauCeti.hasDerivAt_mpullback_family_zero`), and
the formula is the chain rule.
No invertibility of the maps `p_u` is needed, and the section `V_t` need not come from a vector
field on `N`. When it does, as for the maps of a flow, `V_t = X ∘ p_t`, the contraction is
`p_t^* (ι_X ω)` (`TauCeti.contractionAlongMap_eq_mpullback_interior`), and the formula is the
pullback of Cartan's formula `L_X = d ι_X + ι_X d`.

The proof reads the family as the single map `P (u, y) = p u y` on `ℝ × M`, so that
`p_u^* ω = ι_u^* (P^* ω)` for the slice inclusions `ι_u y = (u, y)`. The velocity of the slices
of a form on `ℝ × M` is the slice of its Lie derivative along the unit time field `∂_t`
(`TauCeti.hasDerivAt_mpullback_prodMk`); Cartan's formula on `ℝ × M` splits that Lie derivative
as `d (ι_{∂_t} P^* ω) + ι_{∂_t} (P^* dω)`, and the slices of the contraction `ι_{∂_t} P^* ω` are
the contractions along `p_t` and its velocity
(`TauCeti.mpullback_prodMk_interior_mpullback_apply`).

In positive degree the source `M` is a boundaryless manifold; the degree-zero case is the chain
rule and needs only differentiability of the curve `u ↦ p u x` and of `f`. The target `N` may have
boundary or corners, and the coefficient space `F` need not be complete. Along the way, the
contraction `C_(p_t, V_t) ω` of a `C^m` form along a `C^n` family with `m + 1 ≤ n` is a `C^m` form
(`ContMDiffAt.contractionAlongMap_curveVelocity_form`).

The form may move as well. A time-dependent family of forms `α_u` on `N` is represented, as in
`TauCeti.hasDerivAt_mpullback_prodMk`, by a single form `α` on `ℝ × N` with slices
`α_u = ι_u^* α`, whose velocity is the slice `(∂_t α)_t = ι_t^* (L_{∂_t} α)` of the Lie derivative
along the unit time field `∂_t = (1, 0)`. For a `C¹` form `α`, the pullbacks `p_u^* α_u` have
velocity

`∂_u (p_u^* α_u) |_{u = t} = p_t^* (∂_t α)_t + d (C_(p_t, V_t) α_t) + C_(p_t, V_t) (dα_t)`

(`TauCeti.hasDerivAt_mpullback_family_mpullback_prodMk`, and
`TauCeti.hasDerivAt_mpullback_family_mpullback_prodMk_zero` in degree zero, where the middle term
is absent). This is the derivative which Moser's argument computes. The proof applies Cartan's
formula for a moving map to the family `q_u y = (u, p u y)` into `ℝ × N`, whose pullbacks of `α`
are the `p_u^* α_u`, and splits its velocity `(1, V_t)` into the time direction, which gives the
first term by Cartan's formula for `L_{∂_t}`, and the slice direction, which gives the other two.

**Along a time-dependent flow.** Let `X` be a time-dependent vector field on a manifold modelled on
a Banach space, with time-dependent flow `φ_{s,u}` (`TauCeti.timeDependentFlowOf`). Wherever the
flow from `(s, x)` is defined up to time `t`, the velocity of the family `u ↦ φ_{s,u}` is
`X_t ∘ φ_{s,t}`, so the contraction along it is a pullback of an interior product,
`C_(φ_{s,t}, V_t) ω = φ_{s,t}^* (ι_{X_t} ω)`
(`TauCeti.contractionAlongMap_curveVelocity_timeDependentFlowOf_apply`), and the derivative of
pullbacks of a moving form along the flow reads

`∂_u (φ_{s,u}^* α_u) |_{u = t} = φ_{s,t}^* (∂_t α)_t + d (φ_{s,t}^* (ι_{X_t} α_t)) +
  φ_{s,t}^* (ι_{X_t} dα_t)`

(`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk_interior`, and
`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk_interior_zero` in degree zero).
The pullback of Cartan's formula along any `C²` map,
`f^* (L_Y β) = d (f^* (ι_Y β)) + f^* (ι_Y dβ)`
(`TauCeti.mpullback_mlieDerivForm_eq_mextDeriv_add_apply`), identifies the last two terms with
`φ_{s,t}^* (L_{X_t} α_t)`
(`TauCeti.mpullback_timeDependentFlowOf_mlieDerivForm_eq_contractionAlongMap_apply`). So along a
flow this derivative is the velocity `φ_{s,t}^* ((∂_t α)_t + L_{X_t} α_t)` of Moser's argument,
which `TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk` computes on
finite-dimensional manifolds by flowing the suspended field.

## Main results

* `TauCeti.mpullback_prodMk_interior_mpullback_apply`: the slice at time `t` of
  `ι_{∂_t} P^* ω` is `C_(p_t, V_t) ω`.
* `TauCeti.hasDerivAt_mpullback_family`: Cartan's formula for a moving map,
  `∂_t (p_t^* ω) = d (C_(p_t, V_t) ω) + C_(p_t, V_t) (dω)`.
* `TauCeti.hasDerivAt_mpullback_family_zero`: its degree-zero case,
  `∂_t (p_t^* f) = C_(p_t, V_t) (df)`.
* `ContMDiffAt.contractionAlongMap_curveVelocity_form`: regularity of `C_(p_t, V_t) ω`.
* `TauCeti.hasDerivAt_mpullback_family_mpullback_prodMk`: Cartan's formula for a moving map and a
  moving form, `∂_t (p_t^* α_t) = p_t^* (∂_t α)_t + d (C_(p_t, V_t) α_t) + C_(p_t, V_t) (dα_t)`.
* `TauCeti.hasDerivAt_mpullback_family_mpullback_prodMk_zero`: its degree-zero case,
  `∂_t (p_t^* f_t) = p_t^* (∂_t f)_t + C_(p_t, V_t) (df_t)`.
* `TauCeti.mpullback_mlieDerivForm_eq_mextDeriv_add_apply`: the pullback of Cartan's formula,
  `f^* (L_Y β) = d (f^* (ι_Y β)) + f^* (ι_Y dβ)`.
* `TauCeti.contractionAlongMap_curveVelocity_timeDependentFlowOf_apply`: along a time-dependent
  flow, `C_(φ_{s,t}, V_t) ω = φ_{s,t}^* (ι_{X_t} ω)`.
* `TauCeti.mpullback_timeDependentFlowOf_mlieDerivForm_eq_contractionAlongMap_apply`:
  `φ_{s,t}^* (L_{X_t} β) = d (C_(φ_{s,t}, V_t) β) + C_(φ_{s,t}, V_t) (dβ)`.
* `TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk_interior`: Cartan's formula
  along a time-dependent flow, for a moving form,
  `∂_t (φ_{s,t}^* α_t) = φ_{s,t}^* (∂_t α)_t + d (φ_{s,t}^* (ι_{X_t} α_t)) +
  φ_{s,t}^* (ι_{X_t} dα_t)`.
* `TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk_interior_zero`: its
  degree-zero case.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012, Chapter 22 (the
  derivative of pullbacks along a time-dependent flow, in Moser's argument) and the proof of
  Theorem 17.10 (the homotopy operator).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 (the homotopy
  operator along a homotopy).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **Slices of the time contraction of a pulled-back form.** Let `P (u, y) = p u y` be
differentiable at `(t, y)`. The slice at time `t` of the contraction of `P^* ω` with the unit time
field `∂_t = (1, 0)` of `ℝ × M` is, at `y`, the contraction of `ω` along `p_t` and its velocity
`V_t z = ∂_u p u z |_{u = t}`. -/
theorem mpullback_prodMk_interior_mpullback_apply {p : ℝ → M → N} {t : ℝ} {y : M}
    (hp : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) (t, y))
    (ω : RoughForm I' N F (k + 1)) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        ((mpullback (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) ω).interior
          (fun _ ↦ ((1 : ℝ), (0 : E)))) y =
      contractionAlongMap I I' (p t) (fun z ↦ Manifold.curveVelocity I' (fun u ↦ p u z) t) ω y := by
  -- `ι_{∂_t} P^* ω` is the contraction of `ω` along `P` and the section `dP (∂_t)`.
  rw [← contractionAlongMap_mfderiv (fun q : ℝ × M ↦ p q.1 q.2) (fun _ ↦ ((1 : ℝ), (0 : E))) ω,
    mpullback_contractionAlongMap_at _ ω
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ, ℝ).prod I) 1
        (Prod.mk t : M → ℝ × M)).mdifferentiableAt one_ne_zero) hp]
  -- At `(t, y)`, the section `dP (∂_t)` is the velocity of the curve `u ↦ p u y`.
  have hvel : Manifold.curveVelocity I' (fun u ↦ p u y) t =
      mfderiv (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) (t, y) ((1 : ℝ), (0 : E)) :=
    hp.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero (f := p) (hasDerivAt_id t)
  ext v
  simp only [contractionAlongMap_apply, Function.comp_def, hvel]

/-- **Cartan's formula for a moving map in degree zero.** Let `p : ℝ → M → N` be a family of maps
whose curve `u ↦ p u x` is differentiable at `t`, with velocity `V_t y = ∂_u p u y |_{u = t}`, and
let `f` be a `0`-form on `N` whose function is differentiable at `p t x`. Then the pullbacks
`p_u^* f` at `x` have velocity `∂_u (p_u^* f) |_{u = t} = C_(p_t, V_t) (df)` at `x`. This is the
chain rule, so neither `M` nor `N` needs further regularity. -/
theorem hasDerivAt_mpullback_family_zero {p : ℝ → M → N} {t : ℝ} {x : M}
    (hp : MDifferentiableAt 𝓘(ℝ, ℝ) I' (fun u ↦ p u x) t) {f : RoughForm I' N F 0}
    (hf : MDifferentiableAt I' 𝓘(ℝ, F) (fun y ↦ f y 0) (p t x)) :
    HasDerivAt (F := E [⋀^Fin 0]→L[ℝ] F) (fun u ↦ mpullback I I' (p u) f x)
      (contractionAlongMap I I' (p t) (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t)
        (mextDeriv f) x) t := by
  obtain ⟨g, rfl⟩ : ∃ g : N → F, f = RoughForm.ofFunction I' g := ⟨_, f.eq_ofFunction⟩
  simp only [RoughForm.ofFunction_apply] at hf
  -- In degree zero, `p_u^* f` at `x` is the constant alternating map with value `g (p u x)`.
  refine (((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv
    |>.hasFDerivAt).comp_hasDerivAt t (Manifold.hasDerivAt_comp_curve hf
      (Manifold.hasMFDerivAt_curveVelocity hp))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
  · -- The two sides are `constOfIsEmpty (g (p u x))`, the second read through the equivalence.
    simp only [mpullback_ofFunction, RoughForm.ofFunction_apply_eq_constOfIsEmpty,
      Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousAlternatingMap.constOfIsEmptyLIE_apply]
    -- The sides differ only in the domain, `TangentSpace I x`, which is by definition `E`.
    rfl
  -- `dg` takes the velocity `V_t x` to the derivative of `g` along it.
  · have hd : contractionAlongMap I I' (p t) (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t)
        (mextDeriv (RoughForm.ofFunction I' g)) x =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
            (mvfderiv I' g (p t x) (Manifold.curveVelocity I' (fun u ↦ p u x) t)) := by
      ext v
      -- Both sides are `dg (V_t x)`: the left inserts `V_t x` into slot `0` of `dg`.
      rw [contractionAlongMap_apply, mextDeriv_ofFunction,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
        ContinuousAlternatingMap.constOfIsEmpty_apply]
    exact hd.symm

/-- **Regularity of the contraction along the velocity of a family.** Let `p : ℝ → M → N` be a
family of maps such that `P (u, y) = p u y` is `C^n` at `(t, x)`, with velocity
`V_t y = ∂_u p u y |_{u = t}`, and let `ω` be a form of positive degree on `N` which is `C^m` at
`p t x`, with `m + 1 ≤ n`. Then the contraction `C_(p_t, V_t) ω` along `p_t` and `V_t` is `C^m`
at `x`. -/
theorem _root_.ContMDiffAt.contractionAlongMap_curveVelocity_form [IsManifold I 1 M]
    [IsManifold I' 1 N] {m n : WithTop ℕ∞} {p : ℝ → M → N} {t : ℝ} {x : M}
    {ω : RoughForm I' N F (k + 1)}
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin (k + 1)]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin (k + 1)]→L[ℝ] F) y (ω y)) (p t x))
    (hp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' n (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (contractionAlongMap I I' (p t)
        (fun z ↦ Manifold.curveVelocity I' (fun u ↦ p u z) t) ω y)) x := by
  -- `C_(p_t, V_t) ω` is the slice at time `t` of the contraction of `P^* ω` with `∂_t`, near `x`.
  have hslice := ContMDiffAt.mpullback_form (f := Prod.mk t) (x := x)
    (RoughForm.contMDiffAt_interior (contMDiff_unitTimeField (t, x))
      (ContMDiffAt.mpullback_form (f := fun q : ℝ × M ↦ p q.1 q.2) (x := (t, x)) hω hp hmn))
    ((contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ, ℝ).prod I) (m + 1)
      (Prod.mk t : M → ℝ × M)).contMDiffAt) le_rfl
  refine hslice.congr_of_eventuallyEq ?_
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hmn
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
    (hp.eventually_mdifferentiableAt hn)] with y hy
  exact congrArg (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y)
    (mpullback_prodMk_interior_mpullback_apply hy ω).symm

variable [IsManifold I 2 M] [I.Boundaryless] [IsManifold I' 2 N]

omit [IsManifold I' 2 N] in
/-- The velocity of the pullbacks `p_u^* ω` is the slice of the Lie derivative of `P^* ω` along
the unit time field, for `P (u, y) = p u y` differentiable near `(t, x)` and `P^* ω`
differentiable at `(t, x)`. -/
private theorem hasDerivAt_mpullback_family_mlieDerivForm {p : ℝ → M → N} {t : ℝ} {x : M}
    (hp : ∀ᶠ q in 𝓝 (t, x), MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) q)
    {ω : RoughForm I' N F k}
    (hα : MDifferentiableAt (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin k]→L[ℝ] F))
      (fun q ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin k]→L[ℝ] F) q
        (mpullback (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) ω q)) (t, x)) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] F) (fun u ↦ mpullback I I' (p u) ω x)
      (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E)))
          (mpullback (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) ω)) x) t := by
  refine (hasDerivAt_mpullback_prodMk t x hα).congr_of_eventuallyEq ?_
  -- Near `t`, `p_u = P ∘ ι_u` with `P` differentiable at `(u, x)`.
  have hu : ∀ᶠ u in 𝓝 t, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I'
      (fun q : ℝ × M ↦ p q.1 q.2) (u, x) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hp
  filter_upwards [hu] with u hu
  exact mpullback_comp_at (f := Prod.mk u) (g := fun q : ℝ × M ↦ p q.1 q.2)
    ((contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ, ℝ).prod I) 1
      (Prod.mk u : M → ℝ × M)).mdifferentiableAt one_ne_zero) hu ω

omit [I.Boundaryless] in
/-- The slice at time `t` of the contraction of `d (P^* ω)` with the unit time field is the
contraction of `dω` along `p_t` and its velocity, for `P (u, y) = p u y` which is `C²` at `(t, x)`
and `ω` which is `C¹` at `p t x`. -/
private theorem mpullback_prodMk_interior_mextDeriv_mpullback_apply {p : ℝ → M → N} {t : ℝ}
    {x : M} (hp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {ω : RoughForm I' N F k}
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (p t x)) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        ((mextDeriv (mpullback (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) ω)).interior
          (fun _ ↦ ((1 : ℝ), (0 : E)))) x =
      contractionAlongMap I I' (p t) (fun z ↦ Manifold.curveVelocity I' (fun u ↦ p u z) t)
        (mextDeriv ω) x := by
  -- At `(t, x)`, `d (P^* ω) = P^* (dω)`, and the slice only reads the value there.
  have hd := mpullback_mextDeriv_at hp hω
  rw [← mpullback_prodMk_interior_mpullback_apply (hp.mdifferentiableAt two_ne_zero),
    mpullback_apply_eq_compContinuousLinearMapCLM, mpullback_apply_eq_compContinuousLinearMapCLM]
  congr 1
  ext v
  rw [RoughForm.interior_apply (fun _ ↦ ((1 : ℝ), (0 : E))),
    RoughForm.interior_apply (fun _ ↦ ((1 : ℝ), (0 : E))), ← hd]

/-- **Cartan's formula for a moving map.** Let `p : ℝ → M → N` be a family of maps such that
`P (u, y) = p u y` is `C²` at `(t, x)`, with velocity `V_t y = ∂_u p u y |_{u = t}` at time `t`,
and let `ω` be a form of positive degree on `N`, `C¹` at `p t x`. Then the pullbacks `p_u^* ω` at
`x` have velocity

`∂_u (p_u^* ω) |_{u = t} = d (C_(p_t, V_t) ω) + C_(p_t, V_t) (dω)`

at `x`, where `C_(p_t, V_t)` is the contraction along `p_t` and the section `V_t` of `p_t^* TN`. -/
theorem hasDerivAt_mpullback_family {p : ℝ → M → N} {t : ℝ} {x : M}
    (hp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {ω : RoughForm I' N F (k + 1)}
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin (k + 1)]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin (k + 1)]→L[ℝ] F) y (ω y)) (p t x)) :
    HasDerivAt (F := E [⋀^Fin (k + 1)]→L[ℝ] F) (fun u ↦ mpullback I I' (p u) ω x)
      (mextDeriv (contractionAlongMap I I' (p t)
          (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t) ω) x +
        contractionAlongMap I I' (p t) (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t)
          (mextDeriv ω) x) t := by
  set P : ℝ × M → N := fun q ↦ p q.1 q.2
  set V : (y : M) → TangentSpace I' (p t y) := fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t
  -- `P` is differentiable near `(t, x)`, and `P^* ω` is `C¹` at `(t, x)`.
  have hpev : ∀ᶠ q in 𝓝 (t, x), MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' P q :=
    hp.eventually_mdifferentiableAt two_ne_zero
  have hα := ContMDiffAt.mpullback_form (f := P) (x := (t, x)) hω hp (by norm_num)
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent 1
      (fun q ↦ (⟨q, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    contMDiff_unitTimeField
  refine (hasDerivAt_mpullback_family_mlieDerivForm hpev
    (hα.mdifferentiableAt one_ne_zero)).congr_deriv ?_
  -- Cartan's formula on `ℝ × M` at `(t, x)`: `L_T (P^* ω) = ι_T d (P^* ω) + d (ι_T P^* ω)`.
  rw [mpullback_apply_eq_compContinuousLinearMapCLM,
    mlieDerivForm_eq_interior_mextDeriv_add_apply (hα.mdifferentiableAt one_ne_zero)
      ((hT (t, x)).mdifferentiableAt one_ne_zero),
    map_add, ← mpullback_apply_eq_compContinuousLinearMapCLM,
    ← mpullback_apply_eq_compContinuousLinearMapCLM,
    mpullback_prodMk_interior_mextDeriv_mpullback_apply hp hω]
  refine (add_comm _ _).trans (congrArg (· + contractionAlongMap I I' (p t) V (mextDeriv ω) x) ?_)
  -- The slices commute with `d`, and the slices of `ι_T P^* ω` are the contractions along `p_t`.
  rw [mpullback_mextDeriv_at
    (contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ, ℝ).prod I) 2
      (Prod.mk t : M → ℝ × M)).contMDiffAt
    (RoughForm.contMDiffAt_interior (hT (t, x)) hα)]
  refine mextDeriv_congr_of_eventuallyEq ?_
  have hy : ∀ᶠ y in 𝓝 x, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' P (t, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hpev
  filter_upwards [hy] with y hy
  exact mpullback_prodMk_interior_mpullback_apply hy ω

/-! ### Time-dependent families of forms -/

omit [IsManifold I' 2 N] in
/-- The velocity of the curve `u ↦ (u, c u)` in `ℝ × N` is `(1, 0) + (0, c' t)`, for `c`
differentiable at `t`. -/
private theorem curveVelocity_prodMk {c : ℝ → N} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I' c t) :
    Manifold.curveVelocity (𝓘(ℝ, ℝ).prod I') (fun u ↦ (u, c u)) t =
      ((1 : ℝ), (0 : E')) + Prod.mk (α := ℝ) (β := E') 0 (Manifold.curveVelocity I' c t) := by
  have h := Manifold.tangentSpaceProdEquiv_curveVelocity_of_hasDerivAt_fst
    (q := fun u ↦ (u, c u)) (mdifferentiableAt_id.prodMk hc) (hasDerivAt_id t)
  rw [Manifold.tangentSpaceProdEquiv_apply] at h
  -- `Prod.snd ∘ (u ↦ (u, c u))` is `c` by definition.
  exact h.trans (Prod.ext (add_zero (1 : ℝ)).symm (zero_add (Manifold.curveVelocity I' c t)).symm)

omit [IsManifold I 2 M] [I.Boundaryless] [IsManifold I' 2 N] in
/-- At a point `y` where `p_t` and the curve `u ↦ p u y` are differentiable, the contraction along
the map `y ↦ (t, p t y)` into `ℝ × N` and its velocity `(1, V_t)` splits into the contraction with
the unit time field `∂_t = (1, 0)`, pulled back, and the contraction along `p_t` and `V_t` of the
slice at time `t`. -/
private theorem contractionAlongMap_prodMk_apply {p : ℝ → M → N} {t : ℝ} {y : M}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I' (fun u ↦ p u y) t)
    (hy : MDifferentiableAt I I' (p t) y)
    (β : RoughForm (𝓘(ℝ, ℝ).prod I') (ℝ × N) F (k + 1)) :
    contractionAlongMap I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
        (fun z ↦ Manifold.curveVelocity (𝓘(ℝ, ℝ).prod I') (fun u ↦ (u, p u z)) t) β y =
      mpullback I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
          (β.interior fun _ ↦ ((1 : ℝ), (0 : E'))) y +
        contractionAlongMap I I' (p t) (fun z ↦ Manifold.curveVelocity I' (fun u ↦ p u z) t)
          (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) β) y := by
  set T : (z : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod I') z := fun _ ↦ ((1 : ℝ), (0 : E'))
  set V : (z : M) → TangentSpace I' (p t z) := fun z ↦ Manifold.curveVelocity I' (fun u ↦ p u z) t
  -- At `y`, the velocity `(1, V_t y)` of `u ↦ (u, p u y)` is `(1, 0) + dι_t (V_t y)`.
  have hsec : contractionAlongMap I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
      (fun z ↦ Manifold.curveVelocity (𝓘(ℝ, ℝ).prod I') (fun u ↦ (u, p u z)) t) β y =
      contractionAlongMap I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
        (fun z ↦ T (t, p t z) + mfderiv I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) (p t z) (V z)) β y := by
    ext v
    rw [contractionAlongMap_apply, contractionAlongMap_apply, curveVelocity_prodMk hc,
      mfderiv_prod_right]
    -- `inr w = (0, w)` by definition.
    rfl
  rw [hsec, contractionAlongMap_add_section, Pi.add_apply]
  -- The first summand is `q_t^* (ι_T β)`; the second is `C_(p_t, V_t) (ι_t^* β)` by naturality.
  exact congrArg₂ (· + ·)
    (congrFun (contractionAlongMap_eq_mpullback_interior (fun z ↦ (t, p t z)) T β) y)
    (contractionAlongMap_mpullback_at (q := Prod.mk t) V β hy
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).symm

omit [IsManifold I 2 M] [I.Boundaryless] [IsManifold I' 2 N] in
/-- The splitting `contractionAlongMap_prodMk_apply` holds near `x` when `P (u, y) = p u y` is
differentiable near `(t, x)`. -/
private theorem eventually_contractionAlongMap_prodMk {p : ℝ → M → N} {t : ℝ} {x : M}
    (hp : ∀ᶠ q in 𝓝 (t, x), MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I' (fun q : ℝ × M ↦ p q.1 q.2) q)
    (β : RoughForm (𝓘(ℝ, ℝ).prod I') (ℝ × N) F (k + 1)) :
    ∀ᶠ y in 𝓝 x, contractionAlongMap I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
        (fun z ↦ Manifold.curveVelocity (𝓘(ℝ, ℝ).prod I') (fun u ↦ (u, p u z)) t) β y =
      (mpullback I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
          (β.interior fun _ ↦ ((1 : ℝ), (0 : E'))) +
        contractionAlongMap I I' (p t) (fun z ↦ Manifold.curveVelocity I' (fun u ↦ p u z) t)
          (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) β)) y := by
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hp] with y hy
  exact contractionAlongMap_prodMk_apply (MDifferentiableAt.curry_left (f := p) hy)
    (MDifferentiableAt.curry_right (f := p) hy) β

omit [IsManifold I 2 M] [I.Boundaryless] in
/-- Cartan's formula `L_{∂_t} α = ι_{∂_t} dα + d ι_{∂_t} α` at `(t, p t x)`, pulled back along
`y ↦ (t, p t y)`: the first term of the velocity of `p_u^* α_u` in terms of contractions with the
unit time field `∂_t`. -/
private theorem mpullback_mpullback_prodMk_mlieDerivForm_apply {p : ℝ → M → N} {t : ℝ} {x : M}
    (hp : MDifferentiableAt I I' (p t) x) {α : RoughForm (𝓘(ℝ, ℝ).prod I') (ℝ × N) F (k + 1)}
    (hα : MDifferentiableAt (𝓘(ℝ, ℝ).prod I')
      ((𝓘(ℝ, ℝ).prod I').prod 𝓘(ℝ, (ℝ × E') [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun q ↦ TotalSpace.mk' ((ℝ × E') [⋀^Fin (k + 1)]→L[ℝ] F) q (α q)) (t, p t x)) :
    mpullback I I' (p t) (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E'))) α)) x =
      mpullback I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
          ((mextDeriv α).interior fun _ ↦ ((1 : ℝ), (0 : E'))) x +
        mpullback I (𝓘(ℝ, ℝ).prod I') (fun z ↦ (t, p t z))
          (mextDeriv (α.interior fun _ ↦ ((1 : ℝ), (0 : E')))) x := by
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I').tangent 1
      (fun z ↦ (⟨z, ((1 : ℝ), (0 : E'))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I') (ℝ × N))) :=
    contMDiff_unitTimeField
  have hmk : MDifferentiableAt I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) (p t x) :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  rw [← mpullback_comp_at hp hmk, Function.comp_def, mpullback_apply_eq_compContinuousLinearMapCLM,
    mpullback_apply_eq_compContinuousLinearMapCLM, mpullback_apply_eq_compContinuousLinearMapCLM,
    mlieDerivForm_eq_interior_mextDeriv_add_apply hα
      ((hT (t, p t x)).mdifferentiableAt one_ne_zero), map_add]

omit [IsManifold I 2 M] [I.Boundaryless] [IsManifold I' 2 N] in
/-- **Cartan's formula for a moving map and a moving form in degree zero.** Let `p : ℝ → M → N`
be a family of maps whose curve `u ↦ p u x` is differentiable at `t`, with velocity
`V_t y = ∂_u p u y |_{u = t}`, and let `f` be a `0`-form on `ℝ × N` whose function is
differentiable at `(t, p t x)`, representing the family of functions `f_u = ι_u^* f`. Then the
pullbacks `p_u^* f_u` at `x` have velocity
`∂_u (p_u^* f_u) |_{u = t} = p_t^* (∂_t f)_t + C_(p_t, V_t) (df_t)` at `x`. This is the chain
rule, so neither `M` nor `N` needs further regularity. -/
theorem hasDerivAt_mpullback_family_mpullback_prodMk_zero {p : ℝ → M → N} {t : ℝ} {x : M}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I' (fun u ↦ p u x) t)
    {f : RoughForm (𝓘(ℝ, ℝ).prod I') (ℝ × N) F 0}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, F) (fun q ↦ f q 0) (t, p t x)) :
    HasDerivAt (F := E [⋀^Fin 0]→L[ℝ] F)
      (fun u ↦ mpullback I I' (p u) (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk u) f) x)
      (mpullback I I' (p t) (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t)
          (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E'))) f)) x +
        contractionAlongMap I I' (p t) (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t)
          (mextDeriv (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) f)) x) t := by
  obtain ⟨g, rfl⟩ : ∃ g : ℝ × N → F, f = RoughForm.ofFunction _ g := ⟨_, f.eq_ofFunction⟩
  simp only [RoughForm.ofFunction_apply] at hf
  have hmk : MDifferentiableAt I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) (p t x) :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  -- The pullbacks of `f_u` along `p_u` are the pullbacks of `f` along `q_u y = (u, p u y)`.
  refine ((hasDerivAt_mpullback_family_zero (I := I) (p := fun u y ↦ (u, p u y))
    (f := RoughForm.ofFunction _ g) (mdifferentiableAt_id.prodMk hc)
      (by simpa using hf)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp only [mpullback_ofFunction, Function.comp_def]
    -- The two sides differ only in the domain, `TangentSpace I x`, which is by definition `E`.
    rfl
  -- `L_{∂_t} f = ι_{∂_t} df` and `d (ι_t^* g) = ι_t^* dg` at `p t x`.
  rw [mlieDerivForm_eq_interior_mextDeriv (fun _ ↦ ((1 : ℝ), (0 : E'))), mpullback_ofFunction,
    contractionAlongMap_apply_congr (mpullback_mextDeriv_ofFunction_apply hmk hf).symm]
  -- Both sides are `dg` at `(t, p t x)`, applied to `(1, V_t x) = (1, 0) + (0, V_t x)`.
  ext v
  simp only [add_apply, contractionAlongMap_apply, mpullback_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
    curveVelocity_prodMk hc, mfderiv_prod_right]
  rw [RoughForm.interior_apply (fun _ ↦ ((1 : ℝ), (0 : E'))), mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  -- `inr w = (0, w)` by definition, and `dg` is additive.
  exact map_add _ _ _

/-- **Cartan's formula for a moving map and a moving form.** Let `p : ℝ → M → N` be a family of
maps such that `P (u, y) = p u y` is `C²` at `(t, x)`, with velocity `V_t y = ∂_u p u y |_{u = t}`
at time `t`, and let `α` be a form of positive degree on `ℝ × N`, `C¹` at `(t, p t x)`, which
represents the time-dependent family of its slices `α_u = ι_u^* α`, pulled back along the
inclusions `ι_u : z ↦ (u, z)`. Then the pullbacks `p_u^* α_u` at `x` have velocity

`∂_u (p_u^* α_u) |_{u = t} = p_t^* (∂_t α)_t + d (C_(p_t, V_t) α_t) + C_(p_t, V_t) (dα_t)`

at `x`, where `(∂_t α)_t = ι_t^* (L_{∂_t} α)` is the slice of the Lie derivative of `α` along the
unit time field `∂_t = (1, 0)`, the velocity of the slices (`TauCeti.hasDerivAt_mpullback_prodMk`),
and `C_(p_t, V_t)` is the contraction along `p_t` and the section `V_t` of `p_t^* TN`. For a form
which does not depend on time the first term vanishes, and this is
`TauCeti.hasDerivAt_mpullback_family`. -/
theorem hasDerivAt_mpullback_family_mpullback_prodMk {p : ℝ → M → N} {t : ℝ} {x : M}
    (hp : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 2 (fun q : ℝ × M ↦ p q.1 q.2) (t, x))
    {α : RoughForm (𝓘(ℝ, ℝ).prod I') (ℝ × N) F (k + 1)}
    (hα : ContMDiffAt (𝓘(ℝ, ℝ).prod I')
      ((𝓘(ℝ, ℝ).prod I').prod 𝓘(ℝ, (ℝ × E') [⋀^Fin (k + 1)]→L[ℝ] F)) 1
      (fun q ↦ TotalSpace.mk' ((ℝ × E') [⋀^Fin (k + 1)]→L[ℝ] F) q (α q)) (t, p t x)) :
    HasDerivAt (F := E [⋀^Fin (k + 1)]→L[ℝ] F)
      (fun u ↦ mpullback I I' (p u) (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk u) α) x)
      (mpullback I I' (p t) (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t)
          (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E'))) α)) x +
        mextDeriv (contractionAlongMap I I' (p t)
          (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t)
          (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) α)) x +
        contractionAlongMap I I' (p t) (fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t)
          (mextDeriv (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) α)) x) t := by
  set T : (z : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod I') z := fun _ ↦ ((1 : ℝ), (0 : E'))
  set V : (y : M) → TangentSpace I' (p t y) := fun y ↦ Manifold.curveVelocity I' (fun u ↦ p u y) t
  set q : ℝ → M → ℝ × N := fun u y ↦ (u, p u y)
  -- The family `q_u y = (u, p u y)` into `ℝ × N` pulls `α` back to `p_u^* α_u`.
  have hQ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') 2 (fun z : ℝ × M ↦ q z.1 z.2)
      (t, x) :=
    contMDiffAt_fst.prodMk hp
  have hqt : ContMDiffAt I (𝓘(ℝ, ℝ).prod I') 2 (q t) x :=
    hQ.comp x (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hmk {u : ℝ} : ContMDiff I' (𝓘(ℝ, ℝ).prod I') 2 (Prod.mk u : N → ℝ × N) :=
    contMDiff_const.prodMk contMDiff_id
  have hpev := hp.eventually_mdifferentiableAt two_ne_zero
  have hια := RoughForm.contMDiffAt_interior (n := 1) (X := T)
    (contMDiff_unitTimeField (t, p t x)) hα
  -- The velocity of `q_u^* α` is Cartan's formula for the moving map `q`.
  refine ((hasDerivAt_mpullback_family hQ hα).congr_of_eventuallyEq ?_).congr_deriv ?_
  · -- For `u` near `t`, `p_u^* α_u = q_u^* α` at `x`.
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hpev]
      with u hu
    exact (mpullback_comp_at (MDifferentiableAt.curry_right (f := p) hu)
      ((hmk (u := u)).mdifferentiableAt two_ne_zero) α).symm
  -- The velocity `(1, V)` of `q` splits the contraction of `α` along `q_t` into two summands,
  -- both `C¹` at `x`, so `d` splits over them.
  have hd := (mextDeriv_congr_of_eventuallyEq (eventually_contractionAlongMap_prodMk hpev α)).trans
    (mextDeriv_add ((RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt _
      ((ContMDiffAt.mpullback_form (f := q t) (x := x) hια hqt (by norm_num)).mdifferentiableAt
        one_ne_zero)))
      (RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt _
        (((ContMDiffAt.mpullback_form (f := Prod.mk t) (x := p t x) hα (hmk (u := t)).contMDiffAt
          (by norm_num)).contractionAlongMap_curveVelocity_form hp (by norm_num)).mdifferentiableAt
            one_ne_zero)))
  -- The slices commute with `d` at `(t, p t x)`.
  have hdα : contractionAlongMap I I' (p t) V
      (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) (mextDeriv α)) x =
      contractionAlongMap I I' (p t) V
        (mextDeriv (mpullback I' (𝓘(ℝ, ℝ).prod I') (Prod.mk t) α)) x :=
    contractionAlongMap_apply_congr (mpullback_mextDeriv_at hmk.contMDiffAt hα)
  rw [hd, (eventually_contractionAlongMap_prodMk hpev (mextDeriv α)).self_of_nhds, Pi.add_apply,
    hdα, mpullback_mpullback_prodMk_mlieDerivForm_apply
      (MDifferentiableAt.curry_right (f := p) hpev.self_of_nhds) (hα.mdifferentiableAt one_ne_zero),
    ← mpullback_mextDeriv_at hqt hια]
  abel

/-! ### The pullback of Cartan's formula -/

omit [I.Boundaryless] in
/-- **The pullback of Cartan's formula.** For a map `f` which is `C²` at `x`, and a vector field
`Y` and a form `β` of positive degree on `N` which are `C¹` at `f x`,

`f^* (L_Y β) = d (f^* (ι_Y β)) + f^* (ι_Y dβ)`

at `x`. This is Cartan's formula `L_Y = d ι_Y + ι_Y d` at `f x`, pulled back along `f`, with `d`
moved past the pullback. -/
theorem mpullback_mlieDerivForm_eq_mextDeriv_add_apply {f : M → N} {x : M}
    (hf : ContMDiffAt I I' 2 f x)
    {Y : (y : N) → TangentSpace I' y}
    (hY : ContMDiffAt I' I'.tangent 1 (fun y ↦ (Y y : TangentBundle I' N)) (f x))
    {β : RoughForm I' N F (k + 1)}
    (hβ : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin (k + 1)]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin (k + 1)]→L[ℝ] F) y (β y)) (f x)) :
    mpullback I I' f (mlieDerivForm Y β) x =
      mextDeriv (mpullback I I' f (β.interior Y)) x +
        mpullback I I' f ((mextDeriv β).interior Y) x := by
  rw [mpullback_apply_eq_compContinuousLinearMapCLM,
    mlieDerivForm_eq_interior_mextDeriv_add_apply (hβ.mdifferentiableAt one_ne_zero)
      (hY.mdifferentiableAt one_ne_zero), map_add,
    ← mpullback_apply_eq_compContinuousLinearMapCLM,
    ← mpullback_apply_eq_compContinuousLinearMapCLM,
    mpullback_mextDeriv_at hf (RoughForm.contMDiffAt_interior hY hβ)]
  exact add_comm _ _

/-! ### Time-dependent flows -/

section Flow

variable [CompleteSpace E] [T2Space M] {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ} {x : M}

omit [IsManifold I 2 M] [I.Boundaryless] [CompleteSpace E] in
/-- **Contraction along a time-dependent flow.** Let `X` be a jointly `C¹` time-dependent vector
field with time-dependent flow `φ`, defined at `x` from time `s` to time `t`. The velocity of the
family `u ↦ φ_{s,u}` at time `t` is `X_t ∘ φ_{s,t}` there, so the contraction along `φ_{s,t}` and
this velocity is the pullback of the interior product: `C_(φ_{s,t}, V_t) ω = φ_{s,t}^* (ι_{X_t} ω)`
at `x`. -/
theorem contractionAlongMap_curveVelocity_timeDependentFlowOf_apply [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) (ω : RoughForm I M F (k + 1)) :
    contractionAlongMap I I (timeDependentFlowOf X s t)
        (fun y ↦ Manifold.curveVelocity I (fun u ↦ timeDependentFlowOf X s u y) t) ω x =
      mpullback I I (timeDependentFlowOf X s t) (ω.interior (X t)) x :=
  contractionAlongMap_apply_eq_mpullback_interior_apply
    (curveVelocity_timeDependentFlowOf hX h).symm ω

omit [IsManifold I 2 M] [I.Boundaryless] [CompleteSpace E] in
/-- **Cartan's formula along a time-dependent flow, for a moving function.** Let `X` be a jointly
`C¹` time-dependent vector field with time-dependent flow `φ`, defined at `x` from time `s` to time
`t`, and let `f` be a `0`-form on `ℝ × M` whose function is differentiable at `(t, φ_{s,t} x)`,
representing the family of functions `f_u = ι_u^* f`. Then the pullbacks `φ_{s,u}^* f_u` at `x`
have velocity `φ_{s,t}^* (∂_t f)_t + φ_{s,t}^* (ι_{X_t} df_t)` at time `t`. This is the chain
rule. -/
theorem hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk_interior_zero [IsManifold I 1 M]
    [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) {f : RoughForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F 0}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) (fun q ↦ f q 0)
      (t, timeDependentFlowOf X s t x)) :
    HasDerivAt (F := E [⋀^Fin 0]→L[ℝ] F)
      (fun u ↦ mpullback I I (timeDependentFlowOf X s u)
        (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk u) f) x)
      (mpullback I I (timeDependentFlowOf X s t) (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
          (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) f)) x +
        mpullback I I (timeDependentFlowOf X s t)
          ((mextDeriv (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) f)).interior (X t)) x) t := by
  rw [← contractionAlongMap_curveVelocity_timeDependentFlowOf_apply hX h]
  exact hasDerivAt_mpullback_family_mpullback_prodMk_zero (p := fun u ↦ timeDependentFlowOf X s u)
    (hasMFDerivAt_timeDependentFlowOf hX h).mdifferentiableAt hf

omit [IsManifold I 2 M] [I.Boundaryless] in
/-- The identification `contractionAlongMap_curveVelocity_timeDependentFlowOf_apply` holds near
`x`, since the domain of the flow is open. -/
private theorem eventually_contractionAlongMap_curveVelocity_timeDependentFlowOf
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) (ω : RoughForm I M F (k + 1)) :
    ∀ᶠ y in 𝓝 x, contractionAlongMap I I (timeDependentFlowOf X s t)
        (fun z ↦ Manifold.curveVelocity I (fun u ↦ timeDependentFlowOf X s u z) t) ω y =
      mpullback I I (timeDependentFlowOf X s t) (ω.interior (X t)) y := by
  filter_upwards [eventually_curveVelocity_timeDependentFlowOf_eq hX continuousAt_id h] with y hy
  exact contractionAlongMap_apply_eq_mpullback_interior_apply hy.symm ω

variable (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
  (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

omit [I.Boundaryless] in
/-- A jointly `C²` time-dependent field has a time-dependent flow `(u, y) ↦ φ_{s,u} y` which is
`C²` at every point `(t, x)` at which it is defined. -/
private theorem contMDiffAt_timeDependentFlowOf_uncurry [BoundarylessManifold I M]
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 2 (fun q : ℝ × M ↦ timeDependentFlowOf X s q.1 q.2) (t, x) :=
  ((contMDiffOn_timeDependentFlowOf (n := 2) (by norm_num) hX).contMDiffAt
    ((isOpen_timeDependentFlowDomain (hX.of_le one_le_two)).mem_nhds h)).comp (t, x)
    ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

omit [I.Boundaryless] in
/-- **The pullback of the Lie derivative along a time-dependent flow.** Let `X` be a jointly `C²`
time-dependent vector field with time-dependent flow `φ`, defined at `x` from time `s` to time `t`,
and let `β` be a form of positive degree, `C¹` at `φ_{s,t} x`. The Lie derivative term
`φ_{s,t}^* (L_{X_t} β)` of the velocity of pullbacks along the flow is the sum of the two terms of
Cartan's formula for the moving map `u ↦ φ_{s,u}`, with velocity `V_t`:

`φ_{s,t}^* (L_{X_t} β) = d (C_(φ_{s,t}, V_t) β) + C_(φ_{s,t}, V_t) (dβ)`

at `x`. So the velocity `p_t^* (∂_t α)_t + d (C_(p_t, V_t) α_t) + C_(p_t, V_t) (dα_t)` of
`TauCeti.hasDerivAt_mpullback_family_mpullback_prodMk`, along the flow `p_u = φ_{s,u}`, is the
velocity `φ_{s,t}^* ((∂_t α)_t + L_{X_t} α_t)` of Moser's argument
(`TauCeti.hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk`). -/
theorem mpullback_timeDependentFlowOf_mlieDerivForm_eq_contractionAlongMap_apply
    [BoundarylessManifold I M] (h : ((s, t), x) ∈ timeDependentFlowDomain X)
    {β : RoughForm I M F (k + 1)}
    (hβ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (β y)) (timeDependentFlowOf X s t x)) :
    mpullback I I (timeDependentFlowOf X s t) (mlieDerivForm (X t) β) x =
      mextDeriv (contractionAlongMap I I (timeDependentFlowOf X s t)
          (fun y ↦ Manifold.curveVelocity I (fun u ↦ timeDependentFlowOf X s u y) t) β) x +
        contractionAlongMap I I (timeDependentFlowOf X s t)
          (fun y ↦ Manifold.curveVelocity I (fun u ↦ timeDependentFlowOf X s u y) t)
          (mextDeriv β) x := by
  have hX₁ := hX.of_le (m := 1) one_le_two
  have hXt : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X t y⟩ : TangentBundle I M)) :=
    hX₁.comp (contMDiff_const.prodMk contMDiff_id)
  rw [mpullback_mlieDerivForm_eq_mextDeriv_add_apply (f := timeDependentFlowOf X s t)
      ((contMDiffAt_timeDependentFlowOf_uncurry hX h).comp x
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt) (hXt _) hβ,
    mextDeriv_congr_of_eventuallyEq
      (eventually_contractionAlongMap_curveVelocity_timeDependentFlowOf hX₁ h β),
    contractionAlongMap_curveVelocity_timeDependentFlowOf_apply hX₁ h]

/-- **Cartan's formula along a time-dependent flow, for a moving form.** Let `X` be a jointly `C²`
time-dependent vector field with time-dependent flow `φ`, defined at `x` from time `s` to time `t`,
and let `α` be a form of positive degree on `ℝ × M`, `C¹` at `(t, φ_{s,t} x)`, representing the
family of its slices `α_u = ι_u^* α`. Then the pullbacks `φ_{s,u}^* α_u` at `x` have velocity

`∂_u (φ_{s,u}^* α_u) |_{u = t} = φ_{s,t}^* (∂_t α)_t + d (φ_{s,t}^* (ι_{X_t} α_t)) +
  φ_{s,t}^* (ι_{X_t} dα_t)`

at `x`, where `(∂_t α)_t = ι_t^* (L_{∂_t} α)`. This is Cartan's formula for the moving map
`u ↦ φ_{s,u}` (`TauCeti.hasDerivAt_mpullback_family_mpullback_prodMk`), whose contractions along
the velocity of the flow are pullbacks of interior products with `X_t`. The model space need only
be complete, and the flow need not be complete. -/
theorem hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk_interior
    (h : ((s, t), x) ∈ timeDependentFlowDomain X)
    {α : RoughForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)}
    (hα : ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F)) 1
      (fun q ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) q (α q))
      (t, timeDependentFlowOf X s t x)) :
    HasDerivAt (F := E [⋀^Fin (k + 1)]→L[ℝ] F)
      (fun u ↦ mpullback I I (timeDependentFlowOf X s u)
        (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk u) α) x)
      (mpullback I I (timeDependentFlowOf X s t) (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
          (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α)) x +
        mextDeriv (mpullback I I (timeDependentFlowOf X s t)
          ((mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α).interior (X t))) x +
        mpullback I I (timeDependentFlowOf X s t)
          ((mextDeriv (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) α)).interior (X t)) x) t := by
  have hX₁ := hX.of_le (m := 1) one_le_two
  rw [← mextDeriv_congr_of_eventuallyEq
      (eventually_contractionAlongMap_curveVelocity_timeDependentFlowOf hX₁ h _),
    ← contractionAlongMap_curveVelocity_timeDependentFlowOf_apply hX₁ h]
  exact hasDerivAt_mpullback_family_mpullback_prodMk (p := fun u ↦ timeDependentFlowOf X s u)
    (contMDiffAt_timeDependentFlowOf_uncurry hX h) hα

end Flow

end TauCeti

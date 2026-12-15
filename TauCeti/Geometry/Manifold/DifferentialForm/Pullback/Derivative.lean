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
boundary or corners, and the coefficient space `F` need not be complete.

## Main results

* `TauCeti.mpullback_prodMk_interior_mpullback_apply`: the slice at time `t` of
  `ι_{∂_t} P^* ω` is `C_(p_t, V_t) ω`.
* `TauCeti.hasDerivAt_mpullback_family`: Cartan's formula for a moving map,
  `∂_t (p_t^* ω) = d (C_(p_t, V_t) ω) + C_(p_t, V_t) (dω)`.
* `TauCeti.hasDerivAt_mpullback_family_zero`: its degree-zero case,
  `∂_t (p_t^* f) = C_(p_t, V_t) (df)`.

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
    contMDiff_const_prod_field (X := fun _ _ ↦ 0) 1
      ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd)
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

end TauCeti

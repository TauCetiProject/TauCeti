/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Eulerian
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Product
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Forms on `S¹ × Y` pulled back from `Y`

Let `Y` be a boundaryless manifold and `X = AddCircle p × Y`, with the unit vector field
`∂ₛ = (1, 0)` of the circle factor. The rotations `(s, y) ↦ (s + [t], y)` of the circle factor
move every point with velocity `∂ₛ`. A form `α` on `X` is the pullback of a form on `Y` when it is
basic for the projection `pr₂`:

* a differentiable form `α` is invariant under every rotation `(s, y) ↦ (s + c, y)` exactly when
  its Lie derivative `L_{∂ₛ} α` vanishes
  (`TauCeti.forall_mpullback_prodMap_add_right_eq_iff_mlieDerivForm_eq_zero`), since the
  rotations form an isotopy whose velocity field is `∂ₛ`;
* hence a differentiable form of positive degree with `ι_{∂ₛ} α = 0` and `L_{∂ₛ} α = 0` is the
  pullback `pr₂^* β` of its restriction `β` to any slice `{c} × Y`
  (`TauCeti.mpullback_snd_mpullback_prodMk_addCircle_of_mlieDerivForm_eq_zero`, with the smooth
  version `TauCeti.SmoothForm.mpullback_snd_mpullback_prodMk_of_mlieDerivForm_eq_zero`), and a
  smooth form of positive degree is a pullback from `Y` exactly when these two conditions hold
  (`TauCeti.SmoothForm.exists_mpullback_snd_eq_iff`);
* for a closed form the invariance follows from `ι_{∂ₛ} α = 0` by Cartan's formula
  `L_{∂ₛ} α = ι_{∂ₛ} dα + d ι_{∂ₛ} α = 0`, so a smooth closed form is the pullback of a closed
  form on `Y` exactly when `ι_{∂ₛ} α = 0`
  (`TauCeti.SmoothForm.exists_isClosed_and_mpullback_snd_eq_iff_interior_eq_zero`). That form is
  unique, since pullback along `pr₂` is injective (`TauCeti.SmoothForm.mpullback_snd_injective`);
* without any closedness or smoothness, a two-form with `ι_{∂ₛ} α = 0` pulls back to zero along
  the map `(s, t) ↦ (s, γ t)`, for every differentiable curve `γ` of `Y`, such as a loop
  (`TauCeti.mpullback_prodMap_id_eq_zero_of_interior_eq_zero`): the derivative of this map takes
  values in the span of `∂ₛ` and of one vector tangent to `Y`, on which `α` vanishes.

The closed case is the last step of the energy argument for the unperturbed Seiberg–Witten
equations on a product `X = S¹ × Y` of a circle with a three-manifold, with the product metric.
There the integrated energy identity forces the curvature of a solution to satisfy
`ι_{∂ₛ} F_A = 0` when `⟨c₁(L)², [X]⟩ ≥ 0`. The real two-form `i F_A` is closed by the Bianchi
identity, so it is the pullback of a closed two-form on `Y`, and the real first Chern class of the
determinant line `L` is pulled back from `Y`. The energy identity itself is not proved here.

## Main results

* `TauCeti.forall_mpullback_prodMap_add_right_eq_iff_mlieDerivForm_eq_zero`: a differentiable
  form is invariant under the rotations of the circle factor exactly when `L_{∂ₛ} α = 0`.
* `TauCeti.mpullback_snd_mpullback_prodMk_addCircle_of_mlieDerivForm_eq_zero`: if a
  differentiable form satisfies `ι_{∂ₛ} α = 0` and `L_{∂ₛ} α = 0`, then `α` is the pullback along
  `pr₂` of its restriction to any slice `{c} × Y`;
  `TauCeti.SmoothForm.mpullback_snd_mpullback_prodMk_of_mlieDerivForm_eq_zero` is the smooth
  version.
* `TauCeti.SmoothForm.exists_mpullback_snd_eq_iff`: a smooth form is a pullback along `pr₂`
  exactly when `ι_{∂ₛ} α = 0` and `L_{∂ₛ} α = 0`.
* `TauCeti.SmoothForm.mpullback_snd_mpullback_prodMk_of_interior_eq_zero`: a smooth closed form
  with `ι_{∂ₛ} α = 0` is the pullback along `pr₂` of its restriction to any slice.
* `TauCeti.SmoothForm.exists_isClosed_and_mpullback_snd_eq_iff_interior_eq_zero`: a smooth
  closed form is pulled back from a closed form on `Y` exactly when `ι_{∂ₛ} α = 0`.
* `TauCeti.mpullback_prodMap_id_eq_zero_of_interior_eq_zero`: a two-form with `ι_{∂ₛ} α = 0`
  pulls back to zero along the map `(s, t) ↦ (s, γ t)`, for every differentiable curve `γ` of `Y`,
  in particular on the torus over a loop.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 12 (Lie derivatives and invariance under flows) and
  Theorem 14.35 (Cartan's formula).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H Y F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {p : ℝ} [Fact (0 < p)]

/-! ### Invariance under the rotations of the circle factor -/

variable (Y p) in
/-- The rotation of the circle factor of `AddCircle p × Y` by `[u]`, as an equivalence. -/
private def rotation (u : ℝ) : AddCircle p × Y ≃ AddCircle p × Y :=
  (Equiv.addRight (u : AddCircle p)).prodCongr (Equiv.refl Y)

omit [TopologicalSpace Y] [Fact (0 < p)] in
private theorem rotation_apply (u : ℝ) (x : AddCircle p × Y) :
    rotation Y p u x = (x.1 + (u : AddCircle p), x.2) :=
  (rfl)

omit [TopologicalSpace Y] [Fact (0 < p)] in
private theorem rotation_symm_apply (u : ℝ) (x : AddCircle p × Y) :
    (rotation Y p u).symm x = (x.1 + ((-u : ℝ) : AddCircle p), x.2) := by
  rw [AddCircle.coe_neg, ← sub_eq_add_neg]
  -- The inverse of `Equiv.addRight a` is `x ↦ x - a` by definition.
  rfl

/-- The rotations of the circle factor depend smoothly on the angle and the point. -/
private theorem contMDiff_rotation :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) 2
      (fun q : ℝ × (AddCircle p × Y) ↦ rotation Y p q.1 q.2) := by
  simp only [rotation_apply]
  exact ((contMDiff_snd.fst).add ((AddCircle.contMDiff_coe p 2).comp contMDiff_fst)).prodMk
    contMDiff_snd.snd

private theorem contMDiff_rotation_symm :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) 2
      (fun q : ℝ × (AddCircle p × Y) ↦ (rotation Y p q.1).symm q.2) := by
  simp only [rotation_symm_apply]
  exact ((contMDiff_snd.fst).add
    ((AddCircle.contMDiff_coe p 2).comp (contMDiff_fst.neg))).prodMk contMDiff_snd.snd

/-- The Eulerian velocity field of the rotations is the unit field `∂ₛ = (1, 0)` of the circle
factor. -/
private theorem eulerianField_rotation (t : ℝ) :
    eulerianField (𝓘(ℝ).prod I) (rotation Y p) t = fun _ ↦ ((1 : ℝ), (0 : E)) := by
  funext y
  obtain ⟨x, rfl⟩ := (rotation Y p t).surjective y
  rw [eulerianField_apply_apply, Manifold.curveVelocity_apply]
  -- The curve `u ↦ (x.1 + [u], x.2)` has velocity `(1, 0)`.
  have h : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I) (fun u ↦ rotation Y p u x) t
      (((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)).prod 0) :=
    (AddCircle.hasMFDerivAt_add_coe_comp (hasDerivAt_id t) x.1).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) x.2 t)
  have hc : ((((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)).prod (0 : ℝ →L[ℝ] E)) 1 : ℝ × E) =
      ((1 : ℝ), (0 : E)) := by
    simp
  rw [h.mfderiv]
  exact hc

/-- A rotation-invariant form has the same restriction to every slice `{s} × Y`. -/
private theorem mpullback_prodMk_eq_of_forall_mpullback_eq
    {α : RoughForm (𝓘(ℝ).prod I) (AddCircle p × Y) F k}
    (hα : ∀ c : AddCircle p,
      mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (· + c) id) α = α)
    (s c : AddCircle p) :
    mpullback I (𝓘(ℝ).prod I) (Prod.mk s) α = mpullback I (𝓘(ℝ).prod I) (Prod.mk c) α := by
  -- The slice at `s` is the slice at `c` followed by the rotation by `s - c`.
  have h : (Prod.mk s : Y → AddCircle p × Y) = Prod.map (· + (s - c)) id ∘ Prod.mk c := by
    funext y
    simp
  rw [h, mpullback_comp (f := Prod.mk c) (g := Prod.map (· + (s - c)) id)
    (mdifferentiable_const.prodMk mdifferentiable_id)
    (mdifferentiable_add_right.prodMap mdifferentiable_id), hα]

section Rotation

variable [I.Boundaryless] [IsManifold I 2 Y]

/-- **Rotation invariance.** A differentiable form on `AddCircle p × Y` is invariant under every
rotation `(s, y) ↦ (s + c, y)` of the circle factor exactly when its Lie derivative along the unit
field `∂ₛ = (1, 0)` of the circle factor vanishes. -/
theorem forall_mpullback_prodMap_add_right_eq_iff_mlieDerivForm_eq_zero
    {α : RoughForm (𝓘(ℝ).prod I) (AddCircle p × Y) F k}
    (hα : MDifferentiable (𝓘(ℝ).prod I) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin k]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin k]→L[ℝ] F) z (α z))) :
    (∀ c : AddCircle p,
      mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (· + c) id) α = α) ↔
      mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α = 0 := by
  have h := forall_mpullback_eq_iff_forall_mlieDerivForm_eulerianField_eq_zero
    (contMDiff_rotation (p := p) (Y := Y) (I := I)) contMDiff_rotation_symm hα
  simp only [eulerianField_rotation, forall_const] at h
  rw [← h]
  -- The rotation by `[u]` is `Prod.map (· + [u]) id`, and the rotation by `[0]` is the identity.
  have hrot (u : ℝ) : (rotation Y p u : AddCircle p × Y → AddCircle p × Y) =
      Prod.map (· + (u : AddCircle p)) id :=
    (rfl)
  have h0 : (Prod.map (· + ((0 : ℝ) : AddCircle p)) id : AddCircle p × Y → AddCircle p × Y) =
      id := by
    funext x
    refine Prod.ext ?_ ?_ <;> simp
  simp only [hrot]
  refine ⟨fun hc s t ↦ by rw [hc, hc], fun hst c ↦ ?_⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [hst u 0, h0, mpullback_id]

/-- **Descent.** If a differentiable form `α` on `AddCircle p × Y` has vanishing contraction with
and vanishing Lie derivative along the unit field `∂ₛ = (1, 0)` of the circle factor, then `α` is
the pullback along the projection to `Y` of its restriction to any slice `{c} × Y`. -/
theorem mpullback_snd_mpullback_prodMk_addCircle_of_mlieDerivForm_eq_zero
    {α : RoughForm (𝓘(ℝ).prod I) (AddCircle p × Y) F (k + 1)}
    (hα : MDifferentiable (𝓘(ℝ).prod I)
      ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun z ↦ TotalSpace.mk' ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] F) z (α z)))
    (hL : mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α = 0)
    (hι : α.interior (fun _ ↦ ((1 : ℝ), (0 : E))) = 0) (c : AddCircle p) :
    mpullback (𝓘(ℝ).prod I) I Prod.snd (mpullback I (𝓘(ℝ).prod I) (Prod.mk c) α) = α :=
  (eq_mpullback_snd_of_interior_eq_zero hι fun s ↦ mpullback_prodMk_eq_of_forall_mpullback_eq
    ((forall_mpullback_prodMap_add_right_eq_iff_mlieDerivForm_eq_zero hα).2 hL) s c).symm

end Rotation

/-! ### Descent along the projection to `Y` -/

namespace SmoothForm

variable [I.Boundaryless] [IsManifold I 2 Y]

/-- **Descent.** If a smooth form `α` on `AddCircle p × Y` has vanishing contraction with and
vanishing Lie derivative along the unit field `∂ₛ = (1, 0)` of the circle factor, then `α` is the
pullback along the projection to `Y` of its restriction to any slice `{c} × Y`. -/
theorem mpullback_snd_mpullback_prodMk_of_mlieDerivForm_eq_zero
    {α : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) F (k + 1)}
    (hL : mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α.val = 0)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := F)
      (fun _ ↦ ((1 : ℝ), (0 : E))) α.val = 0)
    (c : AddCircle p) :
    mpullback Prod.snd contMDiff_snd
      (mpullback (Prod.mk c) (contMDiff_const.prodMk contMDiff_id) α) = α := by
  refine Subtype.ext ?_
  rw [coe_mpullback, coe_mpullback]
  exact TauCeti.mpullback_snd_mpullback_prodMk_addCircle_of_mlieDerivForm_eq_zero
    α.mdifferentiable hL hι c

/-- **Pullbacks from `Y`.** A smooth form of positive degree on `AddCircle p × Y` is the pullback
of a smooth form on `Y` along the projection exactly when its contraction with and its Lie
derivative along the unit field `∂ₛ = (1, 0)` of the circle factor vanish. -/
theorem exists_mpullback_snd_eq_iff {α : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) F (k + 1)} :
    (∃ β : SmoothForm I Y F (k + 1), mpullback Prod.snd contMDiff_snd β = α) ↔
      RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := F)
          (fun _ ↦ ((1 : ℝ), (0 : E))) α.val = 0 ∧
        mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) α.val = 0 := by
  refine ⟨?_, fun ⟨hι, hL⟩ ↦
    ⟨_, mpullback_snd_mpullback_prodMk_of_mlieDerivForm_eq_zero hL hι 0⟩⟩
  rintro ⟨β, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [coe_mpullback]
    exact interior_mpullback_snd_eq_zero β.val
  · -- Pullbacks along the projection are invariant under the rotations of the circle factor.
    refine (forall_mpullback_prodMap_add_right_eq_iff_mlieDerivForm_eq_zero
      (mpullback Prod.snd contMDiff_snd β).mdifferentiable).1 fun c ↦ ?_
    rw [coe_mpullback, ← TauCeti.mpullback_comp
      (mdifferentiable_add_right.prodMap mdifferentiable_id)
      mdifferentiable_snd]
    -- `Prod.snd ∘ Prod.map (· + c) id` is `Prod.snd` by definition.
    rfl

/-- On `AddCircle p × Y`, a smooth closed form `α` whose contraction with `∂ₛ = (1, 0)` vanishes is
the pullback along the second projection of its restriction to any slice `{θ} × Y`:
`α = pr₂^* (ι_θ^* α)`. By Cartan's formula, `L_{∂ₛ} α = d ι_{∂ₛ} α = 0`. -/
theorem mpullback_snd_mpullback_prodMk_of_interior_eq_zero
    {α : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) F (k + 1)} (hα : α.IsClosed)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := F)
      (fun _ ↦ ((1 : ℝ), (0 : E))) α.val = 0) (θ : AddCircle p) :
    mpullback Prod.snd contMDiff_snd
      (mpullback (Prod.mk θ) (contMDiff_const.prodMk contMDiff_id) α) = α := by
  -- `∂ₛ` is the Eulerian velocity field of the rotations, so it is differentiable.
  have hV : MDifferentiable (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent
      (fun q : AddCircle p × Y ↦
        (⟨q, ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ).prod I) (AddCircle p × Y))) := by
    have h := ((contMDiff_eulerianField (m := 1) (n := 2) (by norm_num)
      (contMDiff_rotation (p := p) (Y := Y) (I := I))
      (contMDiff_rotation_symm.of_le one_le_two)).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)).mdifferentiable one_ne_zero
    simp only [eulerianField_rotation] at h
    -- The slice of `(t, q) ↦ (q, (1, 0))` at `t = 0` is `q ↦ (q, (1, 0))`.
    exact h
  refine mpullback_snd_mpullback_prodMk_of_mlieDerivForm_eq_zero ?_ hι θ
  rw [TauCeti.mlieDerivForm_eq_mextDeriv_interior α.mdifferentiable hV ((isClosed_def _).1 hα), hι,
    mextDeriv_zero]

/-- A smooth closed form `α` on `AddCircle p × Y` is the pullback of a closed smooth form on `Y`
along the second projection exactly when its contraction with `∂ₛ = (1, 0)` vanishes. By
`TauCeti.SmoothForm.mpullback_snd_injective`, that form is the only smooth form on `Y`, closed or
not, whose pullback is `α`. -/
theorem exists_isClosed_and_mpullback_snd_eq_iff_interior_eq_zero
    {α : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) F (k + 1)} (hα : α.IsClosed) :
    (∃ β : SmoothForm I Y F (k + 1), β.IsClosed ∧ mpullback Prod.snd contMDiff_snd β = α) ↔
      RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := F)
        (fun _ ↦ ((1 : ℝ), (0 : E))) α.val = 0 := by
  refine ⟨?_, fun hι ↦
    ⟨_, hα.mpullback _ _, mpullback_snd_mpullback_prodMk_of_interior_eq_zero hα hι 0⟩⟩
  rintro ⟨β, -, rfl⟩
  rw [coe_mpullback]
  exact interior_mpullback_snd_eq_zero β.val

end SmoothForm

/-! ### Pullback along curves -/

/-- **A two-form without circle component vanishes on the surfaces swept by curves.** On
`(ℝ / pℤ) × Y`, let `f` be a two-form whose contraction with the unit field `∂ₛ = (1, 0)` of the
circle factor vanishes. For a differentiable curve `γ : N → Y` from a manifold `N` modelled on `ℝ`,
such as a loop `ℝ / qℤ → Y`, the pullback of `f` along the map `(s, t) ↦ (s, γ t)` of
`(ℝ / pℤ) × N` vanishes. -/
theorem mpullback_prodMap_id_eq_zero_of_interior_eq_zero
    {f : RoughForm (𝓘(ℝ).prod I) (AddCircle p × Y) F 2}
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := F)
      (fun _ ↦ ((1 : ℝ), (0 : E))) f = 0)
    {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ N] {γ : N → Y}
    (hγ : MDifferentiable 𝓘(ℝ) I γ) :
    mpullback (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) (Prod.map id γ) f = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  let β : (ℝ × E) [⋀^Fin 2]→L[ℝ] F := f (x.1, γ x.2)
  let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I γ x.2
  let e : ℝ × E := ((1 : ℝ), (0 : E))
  let u : ℝ × E := ((0 : ℝ), D 1)
  -- `f` vanishes as soon as one of its arguments is `∂ₛ`.
  have he (w : ℝ × E) : β ![e, w] = 0 := by
    exact (RoughForm.interior_apply _ f (x.1, γ x.2) ![w]).symm.trans
      congr($hι (x.1, γ x.2) ![w])
  have he' (w : ℝ × E) : β ![w, e] = 0 := by
    rw [β.apply_vecCons_swap, he, neg_zero]
  -- The derivative of `(s, t) ↦ (s, γ t)` sends `(a, b)` to `b • u + a • ∂ₛ`.
  have hd (w : ℝ × ℝ) : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) (Prod.map id γ) x w =
      w.2 • u + w.1 • e := by
    rw [mfderiv_prodMap mdifferentiableAt_id (hγ x.2), mfderiv_id]
    -- The product of the derivatives acts componentwise; the tangent spaces of the factors are the
    -- model spaces `ℝ` and `E`, on which this is `(w.1, D w.2)` by definition.
    change (w.1, D w.2) = w.2 • u + w.1 • e
    refine Prod.ext (by simp [e, u]) ?_
    simp only [Prod.snd_add, Prod.smul_snd, u, e, smul_zero, add_zero]
    rw [← D.map_smul, smul_eq_mul, mul_one]
  have hw : (fun i ↦ mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) (Prod.map id γ) x (v i)) =
      ![(v 0).2 • u + (v 0).1 • e, (v 1).2 • u + (v 1).1 • e] := by
    funext i
    fin_cases i <;> exact hd _
  -- `f` vanishes on two multiples of the same vector `u`.
  have hu (a b : ℝ) : β ![a • u, b • u] = 0 := by
    rw [β.apply_vecCons_smul_right, β.apply_vecCons_swap, β.apply_vecCons_smul_right,
      β.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl Fin.zero_ne_one, smul_zero, neg_zero,
      smul_zero]
  -- `f (b₀ u + a₀ ∂ₛ, b₁ u + a₁ ∂ₛ) = f (b₀ u, b₁ u) = 0`.
  have key : β ![(v 0).2 • u + (v 0).1 • e, (v 1).2 • u + (v 1).1 • e] = 0 := by
    simp [β.apply_vecCons_add_smul_add_smul, he, he', hu]
  rw [mpullback_apply, hw]
  exact key

end TauCeti

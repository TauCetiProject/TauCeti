/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Map

/-!
# The time form and fiber forms of a smooth mapping torus

Let `φ : M ≃ₘ⟮I, I⟯ M` be a diffeomorphism of a locally compact Hausdorff smooth manifold and
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` its smooth mapping torus
(`TauCeti.SmoothMappingTorus φ`), with projection `p : Y_φ → ℝ / ℤ`, `[t, x] ↦ [t]`. This file
puts on `Y_φ` the two kinds of forms that split its geometry into a time direction and a fiber
direction.

* The **time form** `dt = p^* dt_1` (`TauCeti.SmoothMappingTorus.timeForm φ`) is the pullback of
  the time form of the circle `ℝ / ℤ`. It is closed, its pullback along `(t, x) ↦ [t, x]` is the
  differential of the real coordinate of `ℝ × M`, and it vanishes on every fiber.
* The **fiber form** `σ_v` of a form `σ` on `M` with `φ^* σ = σ`
  (`TauCeti.SmoothMappingTorus.fiberForm φ σ hσ`) is the descent of the pullback of `σ` along the
  projection `ℝ × M → M`. That pullback is invariant under the deck transformations
  `(t, x) ↦ (t + k, φ ^ (-k) x)` because `φ` preserves `σ`. The fiber form pulls back to `σ` on
  each fiber `x ↦ [t, x]`, and it is closed exactly when `σ` is.

For a symplectic form `σ` preserved by `φ`, the fiber form is the closed two-form `ω_v` of the
symplectic suspension of `φ`.

Along the flow lines `t ↦ [t, x]` of the suspension flow, the time form integrates to the elapsed
time.

## Main definitions

* `TauCeti.SmoothMappingTorus.timeForm φ`: the time form `dt` of the mapping torus.
* `TauCeti.SmoothMappingTorus.fiberForm φ σ hσ`: the fiber form `σ_v` of a form `σ` preserved by
  `φ`.

## Main results

* `TauCeti.SmoothMappingTorus.timeForm_apply`: the time form is the differential of the
  projection to the circle.
* `TauCeti.SmoothMappingTorus.isClosed_timeForm`,
  `TauCeti.SmoothMappingTorus.mpullback_mk_timeForm`: the time form is closed and vanishes on the
  fibers.
* `TauCeti.SmoothMappingTorus.isSmoothForm_timeForm`,
  `TauCeti.SmoothMappingTorus.mextDeriv_timeForm`: the time form is smooth of order `1` with
  vanishing exterior derivative, the form in which period and primitive results take it.
* `TauCeti.SmoothMappingTorus.mpullback_uncurry_mk_timeForm`: on `ℝ × M`, the time form is the
  differential of the real coordinate.
* `TauCeti.SmoothMappingTorus.timeForm_apply_mfderiv_uncurry_mk`,
  `TauCeti.SmoothMappingTorus.eval₂_fiberForm_mfderiv_uncurry_mk`: on the image of a tangent
  vector `(b, v)` of `ℝ × M` under the differential of `(t, x) ↦ [t, x]`, the time form is `b`
  and the fiber form of a two-form `σ` evaluates as `σ` on the components `v`.
  `TauCeti.SmoothMappingTorus.mpullback_uncurry_mk_timeForm_apply` reads the same value of the
  time form through its pullback to `ℝ × M`, and
  `TauCeti.SmoothMappingTorus.mpullback_uncurry_mk_timeForm_eq_realLineCoordForm` identifies this
  pullback with that of the coordinate form of the real line.
* `TauCeti.SmoothMappingTorus.mpullback_uncurry_mk_fiberForm`: on `ℝ × M`, the fiber form is the
  pullback of `σ` along the second projection; `TauCeti.SmoothMappingTorus.eq_fiberForm_iff` says
  that it is the only form on `Y_φ` with this pullback.
* `TauCeti.SmoothMappingTorus.mpullback_mk_fiberForm`: the fiber form pulls back to `σ` on each
  fiber.
* `TauCeti.SmoothMappingTorus.isClosed_fiberForm_iff`: the fiber form is closed exactly when `σ`
  is.
* `TauCeti.SmoothMappingTorus.fiberForm_neg`: the fiber form of `-σ` is minus that of `σ`.
* `TauCeti.SmoothMappingTorus.mpullback_map_timeForm`,
  `TauCeti.SmoothMappingTorus.mpullback_map_fiberForm`: the map `[t, x] ↦ [t, g x]` induced by a
  smooth map `g` intertwining `φ` and `ψ` pulls the time form back to the time form, and the fiber
  form of `τ` back to the fiber form of `g^* τ`.
* `TauCeti.SmoothMappingTorus.mpullback_flow_timeForm`,
  `TauCeti.SmoothMappingTorus.mpullback_flow_fiberForm`,
  `TauCeti.SmoothMappingTorus.eval₂_fiberForm_mfderiv_flow`: the suspension flow preserves the
  time form and every fiber form.
* `TauCeti.SmoothMappingTorus.pathIntegral_timeForm_mk`: the time form integrates to `b - a` along
  the flow line `t ↦ [t, x]` from `a` to `b`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
-/

public section

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace SmoothMappingTorus

open Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  (φ : M ≃ₘ⟮I, I⟯ M)

omit [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
/-- The projection of the cover to `M` is smooth. -/
private theorem contMDiff_space :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun z : Cover φ ↦ ((ofProd φ).symm z).2 :=
  contMDiff_snd.comp (contMDiff_ofProd_symm φ ∞)

/-! ### The time form -/

/-- The time form `dt` of the mapping torus: the pullback of the time form of the circle `ℝ / ℤ`
along the projection `[t, x] ↦ [t]`. -/
def timeForm : SmoothForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ) ℝ 1 :=
  SmoothForm.mpullback (proj φ) (contMDiff_proj φ) (AddCircle.timeForm 1)

/-- The time form is the pullback of the time form of the circle along the projection. -/
theorem timeForm_def :
    timeForm φ = SmoothForm.mpullback (proj φ) (contMDiff_proj φ) (AddCircle.timeForm 1) :=
  (rfl)

/-- The time form `dt` of the mapping torus is the differential of the projection
`p : Y_φ → ℝ / ℤ`, read in the real tangent lines of the circle. -/
theorem timeForm_apply (y : SmoothMappingTorus φ) (v : Fin 1 → TangentSpace (𝓘(ℝ).prod I) y) :
    (timeForm φ).val y v = mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y (v 0) := by
  rw [timeForm_def, SmoothForm.coe_mpullback, mpullback_apply, AddCircle.timeForm_apply]

/-- The time form of the mapping torus is closed. -/
theorem isClosed_timeForm : (timeForm φ).IsClosed :=
  (AddCircle.isClosed_timeForm 1).mpullback _ _

/-- The time form of the mapping torus is a smooth form of order `1`. -/
theorem isSmoothForm_timeForm : IsSmoothForm (𝓘(ℝ).prod I) 1 (timeForm φ).val :=
  (timeForm φ).isSmoothForm.of_le (by simp)

/-- The exterior derivative of the time form of the mapping torus vanishes. -/
theorem mextDeriv_timeForm : mextDeriv (timeForm φ).val = 0 :=
  (SmoothForm.isClosed_def _).1 (isClosed_timeForm φ)

/-- On `ℝ × M`, the time form is the differential `dt` of the real coordinate: its pullback along
`(t, x) ↦ [t, x]` is the pullback of `dt` along the first projection. -/
theorem mpullback_uncurry_mk_timeForm :
    mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (timeForm φ).val =
      mpullback (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst (mextDeriv (RoughForm.ofFunction 𝓘(ℝ) id)) := by
  have hcomp : proj φ ∘ uncurry (mk φ) = ((↑) : ℝ → UnitAddCircle) ∘ Prod.fst :=
    funext fun p ↦ proj_mk φ p.1 p.2
  rw [← AddCircle.mpullback_coe_timeForm 1, timeForm, SmoothForm.coe_mpullback,
    ← mpullback_comp ((contMDiff_uncurry_mk φ).mdifferentiable (by simp))
      ((contMDiff_proj φ).mdifferentiable (by simp)), hcomp,
    mpullback_comp mdifferentiable_fst
      ((AddCircle.contMDiff_coe 1 ∞).mdifferentiable (by simp))]

/-- The time form sends the image of a tangent vector `(b, v)` of `ℝ × M` under the differential of
`(t, x) ↦ [t, x]` to its real component `b`. -/
theorem timeForm_apply_mfderiv_uncurry_mk (t : ℝ) (x : M)
    (w : TangentSpace (𝓘(ℝ).prod I) (t, x)) :
    (timeForm φ).val (mk φ t x) ![mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x) w] =
      (Manifold.tangentSpaceProdEquiv (t, x) w).1 := by
  have h := DFunLike.congr_fun (congrFun (mpullback_uncurry_mk_timeForm φ) (t, x)) ![w]
  simp only [TauCeti.mpullback_apply, mfderiv_fst, mextDeriv_ofFunction, mvfderiv_eq_fderiv,
    fderiv_id, Matrix.vec_single_eq_const] at h
  -- `uncurry (mk φ) (t, x)` is `mk φ t x`, so `h` evaluates the time form at `[t, x]`.
  refine (congrArg ((timeForm φ).val (mk φ t x)) (Matrix.vec_single_eq_const _)).trans (h.trans ?_)
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.coe_comp,
    comp_apply, ContinuousLinearMap.coe_id', id_eq]
  rw [Manifold.tangentSpaceProdEquiv_apply]
  -- Tangent vectors of `ℝ` are real numbers, on which `NormedSpace.fromTangentSpace` is the
  -- identity.
  rfl

/-- On `ℝ × M`, the pullback of the time form along `(t, x) ↦ [t, x]` sends a tangent vector
`(b, v)` to its real component `b`. -/
theorem mpullback_uncurry_mk_timeForm_apply (p : ℝ × M) (w : TangentSpace (𝓘(ℝ).prod I) p) :
    (SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ)).val p ![w] =
      w.1 := by
  rw [SmoothForm.coe_mpullback, mpullback_apply_one]
  exact (timeForm_apply_mfderiv_uncurry_mk φ p.1 p.2 w).trans
    (congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_apply p w))

/-- On `ℝ × M`, the time form is the pullback of the coordinate form of the real line along the
first projection. -/
@[simp]
theorem mpullback_uncurry_mk_timeForm_eq_realLineCoordForm :
    SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (timeForm φ) =
      SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm := by
  refine Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0] := funext fun i ↦ by rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  rw [hv, mpullback_uncurry_mk_timeForm_apply, SmoothForm.mpullback_fst_realLineCoordForm_apply,
    NormedSpace.fromTangentSpace_apply, Manifold.tangentSpaceProdEquiv_apply]

/-- The time form vanishes on each fiber `x ↦ [t, x]` of the mapping torus. -/
theorem mpullback_mk_timeForm (t : ℝ) :
    SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) (timeForm φ) = 0 := by
  have hconst : proj φ ∘ mk φ t = fun _ ↦ (t : UnitAddCircle) := funext fun x ↦ proj_mk φ t x
  rw [timeForm, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, hconst, mpullback_const one_ne_zero, ZeroMemClass.coe_zero]

/-! ### Fiber forms -/

variable {φ} {σ : SmoothForm I M F k}

omit [T2Space M] [LocallyCompactSpace M] in
/-- The pullback of a form `σ` preserved by `φ` along the projection of the cover to `M` is
invariant under the deck transformations `(t, x) ↦ (t + k, φ ^ (-k) x)`. -/
private theorem mpullback_smul_mpullback_space (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (j : Multiplicative ℤ) :
    SmoothForm.mpullback (j • · : Cover φ → Cover φ) (contMDiff_const_smul j)
        (SmoothForm.mpullback _ (contMDiff_space φ) σ) =
      SmoothForm.mpullback _ (contMDiff_space φ) σ := by
  have hcomp : (fun z : Cover φ ↦ ((ofProd φ).symm z).2) ∘ (j • ·) =
      ⇑(φ ^ (-j.toAdd)) ∘ fun z : Cover φ ↦ ((ofProd φ).symm z).2 :=
    funext fun z ↦ by simp
  rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [hcomp]
  rw [SmoothForm.mpullback_comp _ _ (contMDiff_space φ) (φ ^ (-j.toAdd)).contMDiff,
    LinearMap.comp_apply, SmoothForm.mpullback_zpow_eq_self hσ]

variable (φ σ) in
/-- The fiber form `σ_v` on the mapping torus of a form `σ` on `M` preserved by `φ`: the descent
of the pullback of `σ` along the projection `ℝ × M → M`, which is invariant under the deck
transformations because `φ^* σ = σ`. Its pullback to `ℝ × M` is the pullback of `σ` along the
second projection (`TauCeti.SmoothMappingTorus.mpullback_uncurry_mk_fiberForm`), and it restricts
to `σ` on each fiber (`TauCeti.SmoothMappingTorus.mpullback_mk_fiberForm`). -/
def fiberForm (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) :
    SmoothForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ) F k :=
  SmoothForm.descend (SmoothForm.mpullback _ (contMDiff_space φ) σ)
    (mpullback_smul_mpullback_space hσ)

variable {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-- On `ℝ × M`, the fiber form of `σ` is the pullback of `σ` along the second projection. -/
@[simp]
theorem mpullback_uncurry_mk_fiberForm :
    SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) (fiberForm φ σ hσ) =
      SmoothForm.mpullback Prod.snd contMDiff_snd σ := by
  have hmk : uncurry (mk φ) =
      Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Cover φ)) ∘ ofProd φ :=
    funext fun p ↦ mk_def φ p.1 p.2
  have hsnd : (fun z : Cover φ ↦ ((ofProd φ).symm z).2) ∘ ofProd φ = Prod.snd :=
    funext fun p ↦ by simp
  simp only [hmk]
  rw [SmoothForm.mpullback_comp _ _ (contMDiff_ofProd φ ∞) isLocalDiffeomorph_quotientMk.contMDiff,
    LinearMap.comp_apply, fiberForm, SmoothForm.mpullback_quotientMk_descend,
    ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [hsnd]

/-- The fiber form of `σ` is the unique form on the mapping torus whose pullback to `ℝ × M` is the
pullback of `σ` along the second projection. -/
theorem eq_fiberForm_iff {β : SmoothForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ) F k} :
    β = fiberForm φ σ hσ ↔
      SmoothForm.mpullback (uncurry (mk φ)) (contMDiff_uncurry_mk φ) β =
        SmoothForm.mpullback Prod.snd contMDiff_snd σ := by
  rw [← mpullback_uncurry_mk_fiberForm (hσ := hσ)]
  refine ⟨congrArg _, fun h ↦ Subtype.ext ?_⟩
  refine (isLocalDiffeomorph_uncurry_mk φ).mpullback_injective (by simp)
    (uncurry_mk_surjective φ) ?_
  simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val h

/-- The fiber form of `σ` restricts to `σ` on each fiber `x ↦ [t, x]` of the mapping torus. -/
@[simp]
theorem mpullback_mk_fiberForm (t : ℝ) :
    SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) (fiberForm φ σ hσ) = σ := by
  have hincl : ContMDiff I (𝓘(ℝ).prod I) ∞ fun x : M ↦ (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  have hmk : mk φ t = uncurry (mk φ) ∘ fun x ↦ (t, x) := rfl
  simp only [hmk]
  rw [SmoothForm.mpullback_comp _ _ hincl (contMDiff_uncurry_mk φ), LinearMap.comp_apply,
    mpullback_uncurry_mk_fiberForm, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  have hid : Prod.snd ∘ (fun x : M ↦ (t, x)) = id := rfl
  simp only [hid, SmoothForm.mpullback_id, LinearMap.id_apply]

/-- The fiber form of a two-form `σ` evaluates on the images of tangent vectors `(b, v)` and
`(b', v')` of `ℝ × M` under the differential of `(t, x) ↦ [t, x]` as `σ` on `v` and `v'`. -/
theorem eval₂_fiberForm_mfderiv_uncurry_mk {τ : SmoothForm I M F 2}
    {hτ : SmoothForm.mpullback φ φ.contMDiff τ = τ} (t : ℝ) (x : M)
    (w w' : TangentSpace (𝓘(ℝ).prod I) (t, x)) :
    SmoothBundleForm.eval₂ (fiberForm φ τ hτ) (mk φ t x)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x) w)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x) w') =
      SmoothBundleForm.eval₂ τ x (Manifold.tangentSpaceProdEquiv (t, x) w).2
        (Manifold.tangentSpaceProdEquiv (t, x) w').2 := by
  have h := congrArg (fun β ↦ SmoothBundleForm.eval₂ β (t, x) w w')
    (mpullback_uncurry_mk_fiberForm (hσ := hτ))
  simp only [SmoothForm.eval₂_mpullback, mfderiv_snd] at h
  rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  -- `uncurry (mk φ) (t, x)` is `mk φ t x`, and `ContinuousLinearMap.snd` is `Prod.snd`.
  exact h

/-- The fiber form of a two-form `τ` evaluates on the images of tangent vectors `v` and `w` of `M`
under the differential of a fibre inclusion `x ↦ [t, x]` as `τ` on `v` and `w`. -/
theorem eval₂_fiberForm_mfderiv_mk {τ : SmoothForm I M F 2}
    {hτ : SmoothForm.mpullback φ φ.contMDiff τ = τ} (t : ℝ) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (fiberForm φ τ hτ) (mk φ t x) (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x w) =
      SmoothBundleForm.eval₂ τ x v w := by
  have h := congrArg (fun β ↦ SmoothBundleForm.eval₂ β x v w)
    (mpullback_mk_fiberForm (φ := φ) (hσ := hτ) t)
  simpa only [SmoothForm.eval₂_mpullback] using h

/-- The fiber form of `σ` is closed exactly when `σ` is closed. -/
@[simp]
theorem isClosed_fiberForm_iff : (fiberForm φ σ hσ).IsClosed ↔ σ.IsClosed := by
  refine ⟨fun h ↦ ?_, fun h ↦ SmoothForm.isClosed_descend_iff.mpr (h.mpullback _ _)⟩
  rw [← mpullback_mk_fiberForm (hσ := hσ) 0]
  exact h.mpullback _ _

/-- The fiber form of `-σ` is minus the fiber form of `σ`. -/
theorem fiberForm_neg (hσ' : SmoothForm.mpullback φ φ.contMDiff (-σ) = -σ) :
    fiberForm φ (-σ) hσ' = -fiberForm φ σ hσ :=
  (eq_fiberForm_iff.2 (by rw [map_neg, map_neg, mpullback_uncurry_mk_fiberForm])).symm

/-! ### Naturality under maps of mapping tori -/

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [LocallyCompactSpace N]
  (φ) (ψ : N ≃ₘ⟮J, J⟯ N) {g : M → N} (h : Semiconj g φ ψ) (hg : ContMDiff I J ∞ g)

/-- The map `[t, x] ↦ [t, g x]` of mapping tori pulls the time form back to the time form. -/
@[simp]
theorem mpullback_map_timeForm :
    SmoothForm.mpullback (map φ ψ g h) (contMDiff_map φ ψ g h hg) (timeForm ψ) = timeForm φ := by
  rw [timeForm_def, timeForm_def, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [proj_comp_map]

variable {φ ψ}

/-- The map `[t, x] ↦ [t, g x]` of mapping tori pulls the fiber form of `τ` back to the fiber form
of `σ = g^* τ`. -/
theorem mpullback_map_fiberForm {τ : SmoothForm J N F k}
    (hτ : SmoothForm.mpullback ψ ψ.contMDiff τ = τ)
    (hgτ : SmoothForm.mpullback g hg τ = σ) :
    SmoothForm.mpullback (map φ ψ g h) (contMDiff_map φ ψ g h hg) (fiberForm ψ τ hτ) =
      fiberForm φ σ hσ := by
  rw [eq_fiberForm_iff, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [map_comp_uncurry_mk]
  rw [SmoothForm.mpullback_comp _ _ (contMDiff_id.prodMap hg) (contMDiff_uncurry_mk ψ),
    LinearMap.comp_apply, mpullback_uncurry_mk_fiberForm,
    SmoothForm.mpullback_prodMap_mpullback_snd contMDiff_id hg, hgτ]

end Map

/-! ### Invariance under the suspension flow -/

section Flow

variable (φ) in
/-- The suspension flow preserves the time form: `Φ_s^* dt = dt`. -/
@[simp]
theorem mpullback_flow_timeForm (s : ℝ) :
    SmoothForm.mpullback (flow φ s) (contMDiff_flow φ s) (timeForm φ) = timeForm φ := by
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, timeForm_def, SmoothForm.coe_mpullback,
    ← mpullback_comp ((contMDiff_flow φ s).mdifferentiable (by simp))
      ((contMDiff_proj φ).mdifferentiable (by simp)), proj_comp_flow,
    mpullback_comp ((contMDiff_proj φ).mdifferentiable (by simp)) mdifferentiable_add_right,
    AddCircle.mpullback_add_right_timeForm]

/-- The suspension flow preserves every fiber form: `Φ_s^* σ_v = σ_v`. -/
@[simp]
theorem mpullback_flow_fiberForm (s : ℝ) :
    SmoothForm.mpullback (flow φ s) (contMDiff_flow φ s) (fiberForm φ σ hσ) =
      fiberForm φ σ hσ := by
  have hadd : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (· + s) := (contDiff_id.add contDiff_const).contMDiff
  have htr : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (Prod.map (· + s) id : ℝ × M → ℝ × M) :=
    hadd.prodMap contMDiff_id
  rw [eq_fiberForm_iff, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  simp only [flow_comp_uncurry_mk]
  rw [SmoothForm.mpullback_comp _ _ htr (contMDiff_uncurry_mk φ), LinearMap.comp_apply,
    mpullback_uncurry_mk_fiberForm, SmoothForm.mpullback_prodMap_mpullback_snd hadd contMDiff_id,
    SmoothForm.mpullback_id, LinearMap.id_apply]

/-- The linearized suspension flow preserves the fiber form of every two-form `τ` preserved by `φ`:
`τ_v(dΦ_s w, dΦ_s w') = τ_v(w, w')`. -/
theorem eval₂_fiberForm_mfderiv_flow {τ : SmoothForm I M F 2}
    {hτ : SmoothForm.mpullback φ φ.contMDiff τ = τ} (s : ℝ) (y : SmoothMappingTorus φ)
    (w w' : TangentSpace (𝓘(ℝ).prod I) y) :
    (fiberForm φ τ hτ).eval₂ (flow φ s y)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) y w)
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) y w') =
      (fiberForm φ τ hτ).eval₂ y w w' := by
  have h := congrArg (fun β ↦ SmoothBundleForm.eval₂ β y w w')
    (mpullback_flow_fiberForm (hσ := hτ) s)
  simpa only [SmoothForm.eval₂_mpullback] using h

end Flow

/-! ### Flow lines -/

/-- The time form integrates to `b - a` along the flow line `t ↦ [t, x]` of the suspension flow
from `a` to `b`. -/
@[simp]
theorem pathIntegral_timeForm_mk (x : M) (a b : ℝ) :
    pathIntegral (timeForm φ).val (fun t ↦ mk φ t x) a b = b - a := by
  have hcomp : proj φ ∘ (fun t ↦ mk φ t x) = ((↑) : ℝ → UnitAddCircle) :=
    funext fun t ↦ proj_mk φ t x
  have hline : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ fun t ↦ mk φ t x :=
    (contMDiff_uncurry_mk φ).comp (contMDiff_id.prodMk contMDiff_const)
  rw [timeForm_def, SmoothForm.coe_mpullback,
    pathIntegral_mpullback _ (fun t _ ↦ ((contMDiff_proj φ).mdifferentiable (by simp)) _)
      (fun t _ ↦ (hline.mdifferentiable (by simp)) t),
    hcomp, AddCircle.pathIntegral_timeForm_coe]

end SmoothMappingTorus

end TauCeti

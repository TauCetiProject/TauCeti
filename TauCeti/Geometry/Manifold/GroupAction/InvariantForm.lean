/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.LinearAlgebra.Alternating.Conormal

/-!
# Forms invariant under a Lie group action

Let a Lie group `G` act smoothly on the left on a finite-dimensional Hausdorff manifold `M` without
boundary. The fundamental vector field `ξ_M` of an element `ξ` of the Lie algebra of `G` is
complete, and its flow is the action of the one-parameter subgroup `t ↦ exp(t ξ)`
(`TauCeti.globalFlow_fundamentalVectorField`). Consequently, a differential form `α` on `M` which
is invariant under every element of `G`, `g^* α = α`, is annihilated by the Lie derivative along
every fundamental vector field:

`L_{ξ_M} α = 0` (`TauCeti.mlieDerivForm_fundamentalVectorField_eq_zero`).

This is the infinitesimal form of invariance. For instance, it turns an action preserving a
primitive `λ` of a symplectic form `ω = -dλ` into the moment map identity
`d (λ(ξ_M)) = ι_{ξ_M} ω`, through Cartan's formula `L_{ξ_M} λ = ι_{ξ_M} dλ + d (λ(ξ_M))`.

An invariant form that moreover vanishes as soon as one of its arguments is an orbit direction
`ξ_M(x)` does not see the group coordinate of a map at all. If two maps `f₁, f₂ : P → M` are
related by a varying group element, `f₂ z = γ z • f₁ z` near `z₀`, then the differential of `f₂` at
`z₀` is the translate by `γ z₀` of that of `f₁`, up to orbit directions coming from the derivative
of `γ`. So `f₁` and `f₂` pull such a form back to the same value at `z₀`
(`TauCeti.mpullback_smul_apply_eq_mpullback_apply`, which only uses the invariance and the
vanishing at the points involved, and `TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`),
and two smooth maps related everywhere pull a smooth such form back to the same form
(`TauCeti.SmoothForm.mpullback_smul_eq_mpullback`). Such forms are those that descend to the orbit
space of a free proper action (`ProperSMul.existsUnique_mpullback_quotientMk_eq`), but neither
freeness nor properness is assumed here. This is what makes the restriction of a symplectic form
to a level of a moment map compatible with the transitions between local slices of the level,
whose group elements vary from point to point.

## Main results

* `TauCeti.isCompleteVectorField_fundamentalVectorField`: fundamental vector fields are complete.
* `TauCeti.globalFlow_fundamentalVectorField`: the flow of `ξ_M` is `(t, x) ↦ exp(t ξ) • x`.
* `TauCeti.mlieDerivForm_fundamentalVectorField_eq_zero`: invariant forms have vanishing Lie
  derivative along fundamental vector fields.
* `TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_zero`: the exterior derivative of an
  invariant one-form pairing fundamental vector fields with constants vanishes on them.
* `TauCeti.SmoothForm.apply_smul_eq_apply_mfderiv_of_mpullback_inv_smul_eq`: pointwise form of the
  invariance of a one-form under a group element.
* `TauCeti.RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq`: a form invariant under the
  inverse of `g` vanishes at `g • x` whenever it vanishes at `x`.
* `TauCeti.SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq`: pointwise form of the invariance
  of a two-form under the action.
* `TauCeti.SmoothForm.eval₂_mfderiv_smul_eq_of_eval₂_mfderiv_eq`: an equivariant map pulling one
  invariant two-form back to another at a point does so along its orbit.
* `TauCeti.SmoothForm.mpullback_smul_mpullback_of_map_smul`: an equivariant smooth map pulls an
  invariant form back to an invariant form.
* `TauCeti.mpullback_smul_apply_eq_mpullback_apply`,
  `TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`,
  `TauCeti.SmoothForm.mpullback_smul_eq_mpullback`: maps related by a varying group element pull
  an invariant form vanishing on orbit directions back to the same form.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 20 (infinitesimal
  generators) and Proposition 12.36 (Lie derivatives of forms along flows).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

section Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Pointwise invariance of a one-form.** If a one-form `α` is invariant under `g⁻¹`, its value
at `g • x` on a tangent vector `w` is its value at `x` on the image of `w` under the differential
of `y ↦ g⁻¹ • y`: `α_{g x}(w) = α_x(d(g⁻¹)_{g x} w)`. -/
theorem SmoothForm.apply_smul_eq_apply_mfderiv_of_mpullback_inv_smul_eq {g : G}
    {α : SmoothForm I M F 1}
    (hα : SmoothForm.mpullback (fun y : M ↦ g⁻¹ • y) (contMDiff_const_smul g⁻¹) α = α) (x : M)
    (w : TangentSpace I (g • x)) :
    α.val (g • x) ![w] = α.val x ![mfderiv I I (fun y : M ↦ g⁻¹ • y) (g • x) w] := by
  -- The differential lands in the tangent space at `g⁻¹ • g • x`, which is only definitionally
  -- that at `x`, so the base points are identified on the form itself rather than by `rw`.
  rw [← congrArg (fun φ : SmoothForm I M F 1 ↦ φ.val (g • x) ![w]) hα,
    SmoothForm.mpullback_apply_one]
  exact congrArg (fun A : E [⋀^Fin 1]→L[ℝ] F ↦ A _)
    (show α.val (g⁻¹ • g • x) = α.val x by rw [inv_smul_smul])

omit [IsManifold I 1 M] [ContMDiffConstSMul I ∞ G M] in
/-- A form invariant under the inverse of a group element `g` vanishes at `g • x` whenever it
vanishes at `x`. -/
theorem RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq {k : ℕ} {γ : RoughForm I M F k}
    {g : G} (hγ : mpullback I I (g⁻¹ • ·) γ = γ) {x : M} (hx : γ x = 0) : γ (g • x) = 0 := by
  rw [← hγ]
  exact mpullback_apply_eq_zero (by rwa [inv_smul_smul])

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  [MulAction G N] [ContMDiffConstSMul I' ∞ G N]

/-- **Pulling back an invariant form along an equivariant map.** If a smooth map `f : M → N`
commutes with the action of `g`, it pulls a form on `N` invariant under `g` back to a form on `M`
invariant under `g`. -/
theorem SmoothForm.mpullback_smul_mpullback_of_map_smul {k : ℕ} {f : M → N}
    (hf : ContMDiff I I' ∞ f) {g : G} (hfg : ∀ x, f (g • x) = g • f x)
    {σ : SmoothForm I' N F k}
    (hσ : TauCeti.mpullback (F := F) (k := k) I' I' (g • ·) σ.val = σ.val) :
    TauCeti.mpullback (F := F) (k := k) I I (g • ·) (SmoothForm.mpullback f hf σ).val =
      (SmoothForm.mpullback f hf σ).val := by
  have hd : MDifferentiable I I' f := hf.mdifferentiable (by simp)
  have hdM := ContMDiffConstSMul.mdifferentiable_const_smul (I := I) (M := M) (n := ∞) (by simp) g
  have hdN := ContMDiffConstSMul.mdifferentiable_const_smul (I := I') (M := N) (n := ∞) (by simp) g
  rw [SmoothForm.coe_mpullback, ← TauCeti.mpullback_comp hdM hd,
    show f ∘ (g • ·) = (g • ·) ∘ f from funext hfg, TauCeti.mpullback_comp hd hdN, hσ]

end Pointwise

section GroupValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **Pullbacks along maps related by a group-valued map, at a point.** Let `γ : P → G` and
`f : P → M` be differentiable at `p`. If the form `α` is invariant at `f p` under `γ p`, and at
`γ p • f p` vanishes as soon as one of its arguments is an orbit direction, then `α` has the same
pullback at `p` along `q ↦ γ q • f q` and along `f`. -/
theorem mpullback_smul_apply_eq_mpullback_apply {α : RoughForm I' M F k} {γ : P → G} {f : P → M}
    {p : P}
    (hγ : MDifferentiableAt J I γ p) (hf : MDifferentiableAt J I' f p)
    (hinv : mpullback I' I' (γ p • ·) α (f p) = α (f p))
    (hvert : ∀ (v : Fin k → TangentSpace I' (γ p • f p)) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent (γ p • f p) →
        α (γ p • f p) v = 0) :
    mpullback J I' (fun q ↦ γ q • f q) α p = mpullback J I' f α p := by
  have hA : MDifferentiableAt (I.prod I') I' (fun x : G × M ↦ x.1 • x.2) (γ p, f p) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).mdifferentiableAt (by simp)
  -- The differential of `q ↦ γ q • f q` is an orbit direction, from `dγ`, plus the image of `df`
  -- under `d(γ p • ·)`.
  have hd (w : TangentSpace J p) : mfderiv J I' (fun q ↦ γ q • f q) p w =
      mfderiv I' I' (γ p • ·) (f p) (mfderiv J I' f p w) +
        mfderiv I I' (· • f p) (γ p) (mfderiv J I γ p w) := by
    -- Write the map as the action composed with `q ↦ (γ q, f q)`, the form the chain rule
    -- `mfderiv_comp_apply` matches; the two agree by unfolding the composition.
    rw [show (fun q ↦ γ q • f q) = (fun x : G × M ↦ x.1 • x.2) ∘ fun q ↦ (γ q, f q) from rfl,
      mfderiv_comp_apply p hA (hγ.prodMk hf), mfderiv_prodMk hγ hf, add_comm]
    exact mfderiv_prod_eq_add_apply hA
  have hmem (w : TangentSpace J p) : mfderiv I I' (· • f p) (γ p) (mfderiv J I γ p w) ∈
      (InfinitesimalAction.fundamental I G I' M).orbitTangent (γ p • f p) := by
    rw [← range_mfderiv_smul_const]
    exact LinearMap.mem_range_self _ _
  ext v
  -- Each argument differs from its image under `d(γ p • ·)` by an orbit direction, which `α`
  -- does not see; the remaining value is computed by the invariance of `α`.
  rw [mpullback_apply, mpullback_apply, ← hinv, mpullback_apply]
  exact Submodule.conormalForms_apply_eq_of_sub_mem
    (α := (α (γ p • f p)).toAlternatingMap) (Submodule.mem_conormalForms.2 hvert)
    fun j ↦ by rw [hd, add_sub_cancel_left]; exact hmem (v j)

variable [IsManifold J 1 P]

/-- **Pullbacks along maps related by a group-valued map.** Let `α` be a smooth form on `M`
invariant under every element of `G` and vanishing as soon as one of its arguments is an orbit
direction. Then for smooth maps `γ : P → G` and `f : P → M`, the pullbacks of `α` along
`q ↦ γ q • f q` and along `f` agree. -/
theorem SmoothForm.mpullback_smul_eq_mpullback {α : SmoothForm I' M F k} {γ : P → G} {f : P → M}
    (hγ : ContMDiff J I ∞ γ) (hf : ContMDiff J I' ∞ f)
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hvert : ∀ x (v : Fin k → TangentSpace I' x) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0) :
    SmoothForm.mpullback (fun q ↦ γ q • f q)
      ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I')).comp (hγ.prodMk hf)) α =
      SmoothForm.mpullback f hf α :=
  Subtype.ext <| funext fun p ↦ by
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
    exact mpullback_smul_apply_eq_mpullback_apply (hγ.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
      (by rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) _), hinv])
      fun v j ↦ hvert _ v j

end GroupValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  [T2Space G] [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

omit [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] in
/-- **Pointwise invariance of a two-form.** If `(g • ·)^* σ = σ` for every `g`, then `σ` is
preserved by the differentials of the action:
`σ_{a • x}(d(a • ·) u, d(a • ·) v) = σ_x(u, v)`. -/
theorem SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {σ : SmoothForm I' M F 2}
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (a : G) (x : M) (u v : TangentSpace I' x) :
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v := by
  rw [← SmoothForm.eval₂_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) a), hG a]

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- **Invariant forms vanishing on orbit directions do not see the group coordinate.** Let `α` be
a form on `M` that is invariant under every element of `G` and vanishes as soon as one of its
arguments is an orbit direction. If two maps `f₁, f₂ : P → M` satisfy `f₂ z = γ z • f₁ z` for `z`
near `z₀`, with `γ : P → G` and `f₁` differentiable at `z₀`, then `f₁` and `f₂` pull `α` back to the
same form at `z₀`. No differentiability of `f₂` is needed: it follows from the relation. -/
theorem RoughForm.mpullback_eq_of_eventually_smul_eq [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : RoughForm I' M F k}
    (hinv : ∀ g : G, TauCeti.mpullback I' I' (fun x : M ↦ g • x) α = α)
    (hvert : ∀ x (v : Fin k → TangentSpace I' x) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α x v = 0)
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {f₁ f₂ : P → M} {γ : P → G} {z₀ : P} (hγ : MDifferentiableAt J I γ z₀)
    (hf₁ : MDifferentiableAt J I' f₁ z₀) (h : ∀ᶠ z in 𝓝 z₀, γ z • f₁ z = f₂ z) :
    TauCeti.mpullback J I' f₂ α z₀ = TauCeti.mpullback J I' f₁ α z₀ := by
  -- Replace `f₂` by `z ↦ γ z • f₁ z`, which agrees with it near `z₀`.
  have h' : (fun z ↦ γ z • f₁ z) =ᶠ[𝓝 z₀] f₂ := h
  rw [← h'.mpullback_eq (I := J) (I' := I') α]
  exact mpullback_smul_apply_eq_mpullback_apply hγ hf₁ (congrFun (hinv (γ z₀)) (f₁ z₀))
    (hvert _)

omit [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] in
/-- **Equivariant maps match invariant two-forms along orbits.** Let `f : M → N` be
`G`-equivariant, and let `σ` on `N` and `τ` on `M` be `G`-invariant two-forms. If `f` pulls `σ`
back to `τ` at `x`, as tensors on `T_x M`, and is differentiable at `x`, then it does so at every
point `a • x` of the orbit. -/
theorem SmoothForm.eval₂_mfderiv_smul_eq_of_eval₂_mfderiv_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H'' N] [IsManifold J ∞ N] [MulAction G N] [ContMDiffSMul I J ∞ G N]
    {σ : SmoothForm J N F 2} {τ : SmoothForm I' M F 2}
    (hσ : ∀ g : G, SmoothForm.mpullback (fun y : N ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hτ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) τ = τ)
    {f : M → N} (hf : ∀ (g : G) x, f (g • x) = g • f x) {x : M} (a : G)
    (hfx : MDifferentiableAt I' J f x)
    (h : ∀ u v : TangentSpace I' x,
      σ.eval₂ (f x) (mfderiv I' J f x u) (mfderiv I' J f x v) = τ.eval₂ x u v)
    (u v : TangentSpace I' (a • x)) :
    σ.eval₂ (f (a • x)) (mfderiv I' J f (a • x) u) (mfderiv I' J f (a • x) v) =
      τ.eval₂ (a • x) u v := by
  -- Translate back to `x` by `a⁻¹`; `f` intertwines the two translations, hence so do their
  -- differentials.
  have hx : a⁻¹ • a • x = x := inv_smul_smul a x
  have hinv : MDifferentiableAt I' I' (a⁻¹ • ·) (a • x) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) a⁻¹ (a • x)).mdifferentiableAt
      (by simp)
  -- `f = (a • ·) ∘ f ∘ (a⁻¹ • ·)` by equivariance, so `f` is differentiable at `a • x`.
  have hfax : MDifferentiableAt I' J f (a • x) := by
    have hcomp := ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) a
      (f (a⁻¹ • a • x))).mdifferentiableAt (by simp)).comp (a • x)
      (((by rwa [hx]) : MDifferentiableAt I' J f (a⁻¹ • a • x)).comp (a • x) hinv)
    convert hcomp using 1
    funext y
    simp [hf]
  have hd (w : TangentSpace I' (a • x)) :
      mfderiv I' J f (a⁻¹ • a • x) (mfderiv I' I' (a⁻¹ • ·) (a • x) w) =
        mfderiv J J (a⁻¹ • ·) (f (a • x)) (mfderiv I' J f (a • x) w) := by
    have h₁ := mfderiv_comp_apply (f := (a⁻¹ • ·)) (x := a • x) (hx ▸ hfx) hinv w
    have h₂ := mfderiv_comp_apply (g := (a⁻¹ • ·)) (x := a • x)
      ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) a⁻¹ (f (a • x))).mdifferentiableAt
        (by simp)) hfax w
    rw [show f ∘ (a⁻¹ • ·) = (a⁻¹ • ·) ∘ f from funext (hf a⁻¹)] at h₁
    exact h₁.symm.trans h₂
  -- The hypothesis at `x`, stated at any point equal to `x`.
  have h' (y : M) (hy : y = x) (u' v' : TangentSpace I' y) :
      σ.eval₂ (f y) (mfderiv I' J f y u') (mfderiv I' J f y v') = τ.eval₂ y u' v' := by
    subst hy
    exact h u' v'
  rw [← SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hσ a⁻¹, ← hd, ← hd,
    ← SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq (I := I) hτ a⁻¹ (a • x), ← hf]
  exact h' _ hx _ _

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M] in
/-- The fundamental vector field of a smooth action is a `C²` section of the tangent bundle. -/
private theorem contMDiff_two_fundamentalVectorField (ξ : GroupLieAlgebra I G) :
    ContMDiff I' I'.tangent 2
      (fun x ↦ (⟨x, fundamentalVectorField I' ξ x⟩ : TangentBundle I' M)) :=
  contMDiff_fundamentalVectorField (m := 2) (n := ∞) (by simp) ξ

omit [FiniteDimensional ℝ E'] in
/-- **Fundamental vector fields are complete**: the integral curve of `ξ_M` through `x` is
`t ↦ exp(t ξ) • x`, defined for all times. -/
theorem isCompleteVectorField_fundamentalVectorField (ξ : GroupLieAlgebra I G) :
    IsCompleteVectorField (fundamentalVectorField I' (M := M) ξ) :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve
    ((contMDiff_two_fundamentalVectorField ξ).of_le one_le_two)).2 fun x ↦
      ⟨_, by simp, isMIntegralCurve_mulInvariantExp_smul_smul ξ x⟩

omit [FiniteDimensional ℝ E'] in
/-- **The flow of a fundamental vector field** is the action of the one-parameter subgroup
generated by `ξ`: `ψ_t(x) = exp(t ξ) • x`. -/
theorem globalFlow_fundamentalVectorField [FiniteDimensional ℝ E'] (ξ : GroupLieAlgebra I G)
    (hv : ContMDiff I' I'.tangent 1
      (fun x ↦ (⟨x, fundamentalVectorField I' ξ x⟩ : TangentBundle I' M)))
    (hc : IsCompleteVectorField (fundamentalVectorField I' (M := M) ξ)) (t : ℝ) (x : M) :
    globalFlow (fundamentalVectorField I' ξ) hv hc t x = mulInvariantExp (t • ξ) • x := by
  simpa using globalFlow_eq_of_isMIntegralCurve hv hc
    (isMIntegralCurve_mulInvariantExp_smul_smul ξ x) t

/-- **Invariant forms are infinitesimally invariant.** If a smooth form `α` is invariant under the
action of every element of `G`, then its Lie derivative along every fundamental vector field
vanishes: `L_{ξ_M} α = 0`. -/
theorem mlieDerivForm_fundamentalVectorField_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    (hα : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (ξ : GroupLieAlgebra I G) :
    mlieDerivForm (fundamentalVectorField I' ξ) α.val = 0 := by
  funext x
  have hZ := contMDiff_two_fundamentalVectorField (I' := I') (M := M) ξ
  have hc := isCompleteVectorField_fundamentalVectorField (I' := I') (M := M) ξ
  -- Along the flow `ψ_t = exp(t ξ) • ·` the pulled-back form is constant, equal to `α`.
  have hconst : (fun s ↦ mpullback I' I' (globalFlow _ (hZ.of_le one_le_two) hc s) α.val x) =
      fun _ ↦ α.val x := by
    funext s
    have hψ : globalFlow _ (hZ.of_le one_le_two) hc s = fun y : M ↦ mulInvariantExp (s • ξ) • y :=
      funext (globalFlow_fundamentalVectorField ξ _ hc s)
    rw [hψ, ← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') _),
      hα]
  have h := hasDerivAt_mpullback_globalFlow_zero hc (hZ.of_le one_le_two) x (α.mdifferentiable x)
  rw [hconst] at h
  exact h.unique (hasDerivAt_const 0 _)

/-- **Horizontality of the exterior derivative.** If a one-form `α` is invariant under the action
of every element of `G` and pairs every fundamental vector field with a constant `c(ξ)`, its
exterior derivative vanishes on every fundamental vector field: `dα(ξ_M, v) = 0`. -/
theorem mextDerivₗ_apply_fundamentalVectorField_eq_zero {α : SmoothForm I' M ℝ 1}
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) (ξ : GroupLieAlgebra I G) (x : M)
    (v : TangentSpace I' x) :
    (mextDerivₗ I' 1 α).val x ![fundamentalVectorField I' ξ x, v] = 0 := by
  have hX : MDifferentiableAt I' I'.tangent
      (fun y ↦ (⟨y, fundamentalVectorField I' ξ y⟩ : TangentBundle I' M)) x :=
    ((contMDiff_two_fundamentalVectorField ξ).mdifferentiable two_ne_zero) x
  -- Cartan's formula: `0 = L_{ξ_M} α = ι_{ξ_M} dα + d(α(ξ_M))`, with `α(ξ_M) = c(ξ)` constant.
  have h := mlieDerivForm_apply_eq_mextDeriv_add (f := fun _ ↦ c ξ) (fun y ↦ hα y ξ)
    (α.mdifferentiableAt x) hX v
  rw [mlieDerivForm_fundamentalVectorField_eq_zero hinv ξ, mvfderiv_const] at h
  rw [mextDerivₗ_apply]
  simpa [eq_comm] using h

end TauCeti

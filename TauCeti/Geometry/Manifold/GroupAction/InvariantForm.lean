/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.TwoForm.Pullback

import TauCeti.Geometry.Lie.FundamentalVectorField.Flow
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Multilinear.Quotient

/-!
# Forms invariant under a Lie group action

Let a Lie group `G` act smoothly on the left on a finite-dimensional Hausdorff manifold `M` without
boundary. The fundamental vector field `ξ_M` of an element `ξ` of the Lie algebra of `G` is
complete, and its flow is the action of the one-parameter subgroup `t ↦ exp(t ξ)`
(`GroupLieAlgebra.globalFlow_fundamentalVectorField`). Consequently, a differential form `α` on `M`
which is invariant under every element of `G`, `g^* α = α`, is annihilated by the Lie derivative
along every fundamental vector field:

`L_{ξ_M} α = 0` (`TauCeti.mlieDerivForm_fundamentalVectorField_eq_zero`).

This is the infinitesimal form of invariance. For instance, it turns an action preserving a
primitive `λ` of a symplectic form `ω = -dλ` into the moment map identity
`d (λ(ξ_M)) = ι_{ξ_M} ω`, through Cartan's formula `L_{ξ_M} λ = ι_{ξ_M} dλ + d (λ(ξ_M))`. For any
invariant one-form `α`, Cartan's formula reads `dα(ξ_M, v) = -d(α(ξ_M))(v)`
(`TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_neg_mvfderiv`).

An invariant form that moreover vanishes as soon as one of its arguments is an orbit direction
`ξ_M(x)` does not see the group coordinate of a map at all. If two maps `f₁, f₂ : P → M` are
related by a varying group element, `f₂ z = γ z • f₁ z` near `z₀`, then the differential of `f₂` at
`z₀` is the translate by `γ z₀` of that of `f₁`, up to orbit directions coming from the derivative
of `γ`. So `f₁` and `f₂` pull such a form back to the same value at `z₀`
(`TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`); only the invariance under `γ z₀` at
`f₁ z₀` and the vanishing at `γ z₀ • f₁ z₀` are used. For smooth maps and a smooth form this gives
an equality of smooth forms (`TauCeti.SmoothForm.mpullback_smul_eq_mpullback`). Such forms are
those that descend to the orbit space of a free proper action
(`ProperSMul.existsUnique_mpullback_quotientMk_eq`), but neither freeness nor properness is
assumed here. This is what makes the restriction of a symplectic form to a level of a moment map
compatible with the transitions between local slices of the level, whose group elements vary from
point to point.

Conversely, a form pulled back to the same form along the projection `G × M → M` and along the
action map is invariant and vanishes on orbit directions. So these are exactly the forms with equal
pullbacks along the two maps (`TauCeti.SmoothForm.mpullback_snd_eq_mpullback_smul_iff`).

## Main results

* `TauCeti.mlieDerivForm_fundamentalVectorField_eq_zero`: invariant forms have vanishing Lie
  derivative along fundamental vector fields.
* `TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_neg_mvfderiv`: Cartan's formula
  `dα(ξ_M, v) = -d(α(ξ_M))(v)` for an invariant one-form `α`.
* `TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_zero`: the exterior derivative of an
  invariant one-form pairing fundamental vector fields with constants vanishes on them.
* `TauCeti.SmoothForm.apply_smul_eq_apply_mfderiv_of_mpullback_inv_smul_eq`: pointwise form of the
  invariance of a one-form under a group element.
* `TauCeti.RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq`: a form invariant under the
  inverse of `g` vanishes at `g • x` whenever it vanishes at `x`.
* `TauCeti.SmoothForm.eval₂_mfderiv_smul_of_mem_stabilizer`: a two-form invariant under an element
  of the stabilizer of `x` is preserved at `x` by the differential of that element.
* `TauCeti.SmoothForm.eval₂_mfderiv_smul_of_mpullback_smul_eq`: pointwise form of the invariance
  of a two-form under the action.
* `TauCeti.SmoothForm.eval₂_mfderiv_smul_eq_of_eval₂_mfderiv_eq`: an equivariant map pulling one
  invariant two-form back to another at a point does so along its orbit.
* `TauCeti.SmoothForm.mpullback_smul_mpullback_of_map_smul`: an equivariant smooth map pulls an
  invariant form back to an invariant form.
* `TauCeti.SmoothForm.mpullback_smul_mpullback_eq_mapCoeff_of_map_smul`: an equivariant smooth
  map pulls a form on which the group acts through a coefficient map back to a form on which it
  acts the same way.
* `TauCeti.SmoothForm.mpullback_apply_fundamentalVectorField_of_map_smul`: the pullback of a
  one-form along an equivariant smooth map takes the same values on fundamental vector fields.
* `TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`: maps related by a varying group element
  pull an invariant form vanishing on orbit directions back to the same form.
* `TauCeti.SmoothForm.mpullback_smul_eq_mpullback`: the same for smooth maps and a smooth form,
  as an equality of smooth forms.
* `TauCeti.SmoothForm.mpullback_snd_eq_mpullback_smul_iff`: a form is invariant and vanishes on
  orbit directions exactly when the projection `G × M → M` and the action map pull it back to the
  same form.
* `TauCeti.SmoothTwoForm.fundamental_mem_ker_bilinFormAt_mpullback`: null orbit directions of a
  two-form pull back along equivariant maps.
* `TauCeti.SmoothTwoForm.ker_bilinFormAt_mpullback_le_map_eval`: if the null directions are orbit
  directions of a subspace `𝔨` of the Lie algebra, so are those of the pullback along an equivariant
  local diffeomorphism.
* `TauCeti.SmoothTwoForm.ker_bilinFormAt_smul_le_map_eval`: the same condition for an invariant form
  passes from `y` to `g • y` when `Ad_g` preserves `𝔨`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 20 (infinitesimal
  generators), Proposition 12.36 (Lie derivatives of forms along flows) and Theorem 14.35 (Cartan's
  formula).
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

/-- **Stabilizers preserve invariant two-forms.** If `g` fixes `x` and `(g • ·)^* σ = σ`, the
differential of `g` at `x` preserves the bilinear form `σ_x` on `T_x M`, which may be degenerate:
`σ_x(dg_x u, dg_x v) = σ_x(u, v)`. -/
theorem SmoothForm.eval₂_mfderiv_smul_of_mem_stabilizer {σ : SmoothForm I M F 2} {g : G} {x : M}
    (hσ : SmoothForm.mpullback (fun y : M ↦ g • y) (contMDiff_const_smul g) σ = σ)
    (hg : g ∈ MulAction.stabilizer G x) (u v : TangentSpace I x) :
    σ.eval₂ x (mfderiv I I (fun y : M ↦ g • y) x u) (mfderiv I I (fun y : M ↦ g • y) x v) =
      σ.eval₂ x u v := by
  have h := SmoothForm.eval₂_mpullback (fun y : M ↦ g • y) (contMDiff_const_smul g) σ x u v
  rw [hσ] at h
  rw [h, MulAction.mem_stabilizer_iff.1 hg]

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

section EquivariantPullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J 1 N] {f : M → N}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Pullback of an equivariantly transforming form along an equivariant map.** If `g` acts on a
form `A` on `N` through a coefficient map `L`, that is `(g • ·)^* A = L ∘ A`, and `f` commutes with
`g`, then `g` acts on the pullback `f^* A` through `L` too. The group need only act by smooth
maps. -/
theorem SmoothForm.mpullback_smul_mpullback_eq_mapCoeff_of_map_smul {G : Type*} [SMul G M]
    [SMul G N] [ContMDiffConstSMul I' ∞ G M] [ContMDiffConstSMul J ∞ G N]
    {k : ℕ} (hf : ContMDiff I' J ∞ f) {g : G} (hfG : ∀ x, f (g • x) = g • f x) {L : V →L[ℝ] V}
    {A : SmoothForm J N V k}
    (hAinv : SmoothForm.mpullback (fun y : N ↦ g • y) (contMDiff_const_smul g) A =
      SmoothForm.mapCoeff (G := V) L A) :
    SmoothForm.mpullback (fun x : M ↦ g • x) (contMDiff_const_smul g)
        (SmoothForm.mpullback f hf A) =
      SmoothForm.mapCoeff (G := V) L (SmoothForm.mpullback f hf A) := by
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hf hf (contMDiff_const_smul g) (funext hfG),
    hAinv]
  exact SmoothForm.mpullback_mapCoeff _ _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [MulAction G N]

/-- **Pullback along an equivariant map, on fundamental vector fields.** An equivariant smooth map
`f` sends `ξ_M` to `ξ_N`, so the pullback `f^* A` of a one-form takes the value of `A` at `f x` on
`ξ_N` when evaluated at `x` on `ξ_M`. -/
theorem SmoothForm.mpullback_apply_fundamentalVectorField_of_map_smul (hf : ContMDiff I' J ∞ f)
    (hfG : ∀ (g : G) x, f (g • x) = g • f x) (A : SmoothForm J N V 1) (x : M)
    (ξ : GroupLieAlgebra I G) :
    (SmoothForm.mpullback f hf A).val x ![fundamentalVectorField I' ξ x] =
      A.val (f x) ![fundamentalVectorField J ξ (f x)] := by
  rw [SmoothForm.mpullback_apply_one, mfderiv_fundamentalVectorField_of_map_smul
    (hf.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (n := 1) x).mdifferentiableAt one_ne_zero)
    (fun g ↦ hfG g x) ξ]

end EquivariantPullback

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

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- **Invariant forms vanishing on orbit directions do not see the group coordinate.** Let
`f₁, f₂ : P → M` satisfy `f₂ z = γ z • f₁ z` for `z` near `z₀`, with `γ : P → G` and `f₁`
differentiable at `z₀`. If the form `α` on `M` is invariant at `f₁ z₀` under `γ z₀`, and at
`γ z₀ • f₁ z₀` vanishes as soon as one of its arguments is an orbit direction, then `f₁` and `f₂`
pull `α` back to the same form at `z₀`. This holds for instance when `α` is invariant under every
element of `G` and vanishes on all orbit directions. No differentiability of `f₂` is needed: it
follows from the relation. -/
theorem RoughForm.mpullback_eq_of_eventually_smul_eq [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : RoughForm I' M F k}
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {f₁ f₂ : P → M} {γ : P → G} {z₀ : P}
    (hinv : TauCeti.mpullback I' I' (fun x : M ↦ γ z₀ • x) α (f₁ z₀) = α (f₁ z₀))
    (hvert : ∀ (v : Fin k → TangentSpace I' (γ z₀ • f₁ z₀)) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent (γ z₀ • f₁ z₀) →
        α (γ z₀ • f₁ z₀) v = 0)
    (hγ : MDifferentiableAt J I γ z₀)
    (hf₁ : MDifferentiableAt J I' f₁ z₀) (h : ∀ᶠ z in 𝓝 z₀, γ z • f₁ z = f₂ z) :
    TauCeti.mpullback J I' f₂ α z₀ = TauCeti.mpullback J I' f₁ α z₀ := by
  set g := γ z₀
  set y := f₁ z₀
  have hA : MDifferentiableAt (I.prod I') I' (fun p : G × M ↦ p.1 • p.2) (g, y) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).mdifferentiableAt (by simp)
  -- Replace `f₂` by `z ↦ γ z • f₁ z`, which agrees with it near `z₀`.
  have h' : (fun z ↦ γ z • f₁ z) =ᶠ[𝓝 z₀] f₂ := h
  rw [← h'.mpullback_eq (I := J) (I' := I') α]
  ext v
  rw [TauCeti.mpullback_apply, TauCeti.mpullback_apply]
  -- By the chain rule, the differential of `z ↦ γ z • f₁ z` is the orbit direction
  -- `d(· • y)_g (dγ w)` plus the translate `d(g • ·)_y (df₁ w)`.
  have hd (w : TangentSpace J z₀) : mfderiv J I' (fun z ↦ γ z • f₁ z) z₀ w =
      mfderiv I I' (fun a : G ↦ a • y) g (mfderiv J I γ z₀ w) +
        mfderiv I' I' (fun x : M ↦ g • x) y (mfderiv J I' f₁ z₀ w) := by
    rw [show (fun z ↦ γ z • f₁ z) = (fun p : G × M ↦ p.1 • p.2) ∘ fun z ↦ (γ z, f₁ z) from rfl,
      mfderiv_comp_apply z₀ hA (hγ.prodMk hf₁), mfderiv_prodMk hγ hf₁,
      mfderiv_prod_eq_add_apply hA]
    -- The two sides now differ only by projections of the explicit pairs `(dγ w, df₁ w)` and
    -- `(g, y)`, as in `TauCeti.mfderiv_smul_slice_apply`.
    rfl
  -- The orbit directions do not contribute, and the translate is undone by invariance under `g`.
  calc α (g • y) (fun j ↦ mfderiv J I' (fun z ↦ γ z • f₁ z) z₀ (v j))
      = α (g • y) (fun j ↦ mfderiv I' I' (fun x : M ↦ g • x) y (mfderiv J I' f₁ z₀ (v j))) :=
        (α (g • y)).toMultilinearMap.apply_eq_of_mkQ_eq
          (fun _ ↦ (InfinitesimalAction.fundamental I G I' M).orbitTangent (g • y))
          (fun u j t ht ↦ hvert _ j (by simpa using ht)) fun j ↦ by
            refine (Submodule.Quotient.eq _).2 ?_
            rw [hd, add_sub_cancel_right, ← range_mfderiv_smul_const]
            exact LinearMap.mem_range_self _ _
    _ = TauCeti.mpullback I' I' (fun x : M ↦ g • x) α y (fun j ↦ mfderiv J I' f₁ z₀ (v j)) :=
        (TauCeti.mpullback_apply _ _ _ _).symm
    _ = α y (fun j ↦ mfderiv J I' f₁ z₀ (v j)) := by rw [hinv]

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- **Pullbacks along maps related by a group-valued map.** Let `α` be a smooth form on `M`
invariant under every element of `G` and vanishing as soon as one of its arguments is an orbit
direction. Then for smooth maps `γ : P → G` and `f : P → M`, the pullbacks of `α` along
`q ↦ γ q • f q` and along `f` agree. -/
theorem SmoothForm.mpullback_smul_eq_mpullback [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold J 1 P]
    {γ : P → G} {f : P → M} (hγ : ContMDiff J I ∞ γ) (hf : ContMDiff J I' ∞ f)
    (hinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (hvert : ∀ x (v : Fin k → TangentSpace I' x) j,
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0) :
    SmoothForm.mpullback (fun q ↦ γ q • f q)
      ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I')).comp (hγ.prodMk hf)) α =
      SmoothForm.mpullback f hf α :=
  Subtype.ext <| funext fun p ↦ by
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
    exact RoughForm.mpullback_eq_of_eventually_smul_eq (I := I)
      (by rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) _), hinv])
      (fun v j ↦ hvert _ v j) (hγ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun _ ↦ rfl)

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M] in
/-- The pullback of a form `α` on `M` along the action map `(h, y) ↦ h • y`, at `(g, x)`, is the
pullback of `α` along `g • ·` evaluated on the vectors `ξ_M(x) + u`, for each argument with
components `(v, u)` and `ξ = d(L_{g⁻¹})_g v`. -/
private theorem SmoothForm.mpullback_smul_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (α : SmoothForm I' M F k) (g : G) (x : M)
    (w : Fin k → TangentSpace (I.prod I') (g, x)) :
    (SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α).val (g, x) w =
      (SmoothForm.mpullback (fun y : M ↦ g • y) (ContMDiffSMul.contMDiff_const_smul (I := I) g)
          α).val x fun i ↦
        fundamentalVectorField (I := I) (G := G) I'
            (mfderiv I I (g⁻¹ * ·) g (mfderiv (I.prod I') I Prod.fst (g, x) (w i))) x +
          mfderiv (I.prod I') I' Prod.snd (g, x) (w i) := by
  have : LieGroup I 1 G := lieGroupOne
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  congr 1
  funext i
  rw [mfderiv_smul_apply, map_add, mfderiv_fst_apply, mfderiv_snd_apply]

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M] in
/-- If the pullbacks of `α` along the projection `G × M → M` and along the action map agree, then
every `g ∈ G` preserves `α`: pull both back along `y ↦ (g, y)`, whose composites with the
projection and the action map are the identity and `g • ·`. -/
private theorem SmoothForm.mpullback_smul_eq_of_mpullback_snd_eq {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    (h : SmoothForm.mpullback (Prod.snd : G × M → M) (contMDiff_snd (I := I) (J := I')) α =
      SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α) (g : G) :
    SmoothForm.mpullback (fun y : M ↦ g • y) (ContMDiffSMul.contMDiff_const_smul (I := I) g) α =
      α := by
  have hι : ContMDiff I' (I.prod I') ∞ fun y : M ↦ (g, y) := contMDiff_const.prodMk contMDiff_id
  have hg := congrArg (SmoothForm.mpullback _ hι) h
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at hg
  have hid := (SmoothForm.mpullback_congr (f := (Prod.snd : G × M → M) ∘ fun y : M ↦ (g, y))
    ((contMDiff_snd (I := I) (J := I')).comp hι) contMDiff_id (funext fun _ ↦ rfl) α).trans
      (LinearMap.congr_fun SmoothForm.mpullback_id α)
  exact hg.symm.trans hid

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- If the pullbacks of `α` along the projection `G × M → M` and along the action map agree, then
`α` vanishes at `x` as soon as one of its arguments is an orbit direction `ξ_M(x)`: test both
pullbacks at `(1, x)` on `(ξ, 0)` in that slot and `(0, v i)` in the others. -/
private theorem SmoothForm.apply_eq_zero_of_mpullback_snd_eq [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k}
    (h : SmoothForm.mpullback (Prod.snd : G × M → M) (contMDiff_snd (I := I) (J := I')) α =
      SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α)
    (x : M) (v : Fin k → TangentSpace I' x) (j : Fin k)
    (hj : v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x) : α.val x v = 0 := by
  classical
  obtain ⟨ξ, hξ⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hj
  rw [InfinitesimalAction.fundamental_apply] at hξ
  let w : Fin k → TangentSpace (I.prod I') ((1 : G), x) := fun i ↦
    if i = j then ((ξ : TangentSpace I (1 : G)), (0 : TangentSpace I' x))
    else ((0 : TangentSpace I (1 : G)), v i)
  have hw := congrArg (fun φ : SmoothForm (I.prod I') (G × M) F k ↦ φ.val (1, x) w) h
  rw [SmoothForm.mpullback_smul_apply, SmoothForm.mpullback_smul_eq_of_mpullback_snd_eq h,
    SmoothForm.mpullback_apply] at hw
  -- The components of the test vectors.
  have hfst (i : Fin k) : mfderiv (I.prod I') I Prod.fst ((1 : G), x) (w i) =
      (if i = j then ξ else 0 : TangentSpace I (1 : G)) := by
    rw [mfderiv_fst_apply]
    by_cases hi : i = j <;> simp only [w, hi, ↓reduceIte]
  have hsnd (i : Fin k) : mfderiv (I.prod I') I' Prod.snd ((1 : G), x) (w i) =
      (if i = j then 0 else v i : TangentSpace I' x) := by
    rw [mfderiv_snd_apply]
    by_cases hi : i = j <;> simp only [w, hi, ↓reduceIte]
  have h0 : fundamentalVectorField (I := I) (G := G) I' (0 : TangentSpace I (1 : G)) x = 0 := by
    simp
  -- The pullback along the action map sees the arguments `v`, the pullback along the projection
  -- sees `0` in the slot `j`.
  have hv : (fun i ↦ fundamentalVectorField (I := I) (G := G) I'
        (mfderiv I I (fun g' : G ↦ (1 : G)⁻¹ * g') 1
          (mfderiv (I.prod I') I Prod.fst ((1 : G), x) (w i))) x +
      mfderiv (I.prod I') I' Prod.snd ((1 : G), x) (w i)) = v := by
    funext i
    rw [hfst, hsnd]
    split_ifs with hi
    · subst hi
      rw [mfderiv_one_inv_mul_apply, add_zero, hξ]
    · rw [mfderiv_one_inv_mul_apply, h0, zero_add]
  have hzero : mfderiv (I.prod I') I' Prod.snd ((1 : G), x) (w j) = 0 := by
    rw [hsnd]
    simp
  exact (congrArg (α.val x) hv).symm.trans (hw.symm.trans ((α.val x).map_coord_zero j hzero))

omit [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [T2Space M] in
/-- **Basic forms by pullbacks to `G × M`.** The pullbacks of a form `α` on `M` along the
projection `(g, x) ↦ x` and along the action map `(g, x) ↦ g • x` agree exactly when `α` is
invariant under every element of `G` and vanishes at each point `x` as soon as one of its arguments
lies in the orbit tangent space at `x`. The converse direction is
`TauCeti.SmoothForm.mpullback_smul_eq_mpullback`. -/
theorem SmoothForm.mpullback_snd_eq_mpullback_smul_iff [CompleteSpace E'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : SmoothForm I' M F k} :
    SmoothForm.mpullback (Prod.snd : G × M → M) (contMDiff_snd (I := I) (J := I')) α =
        SmoothForm.mpullback (fun q : G × M ↦ q.1 • q.2) ContMDiffSMul.contMDiff_smul α ↔
      (∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
          (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
        ∀ (x : M) (v : Fin k → TangentSpace I' x) (j : Fin k),
          v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x → α.val x v = 0 :=
  ⟨fun h ↦ ⟨SmoothForm.mpullback_smul_eq_of_mpullback_snd_eq h,
      SmoothForm.apply_eq_zero_of_mpullback_snd_eq h⟩,
    fun ⟨hG, hξ⟩ ↦ (SmoothForm.mpullback_smul_eq_mpullback contMDiff_fst contMDiff_snd hG hξ).symm⟩

omit [CompleteSpace E] [T2Space G] [BoundarylessManifold I G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M] in
/-- The fundamental vector field of a smooth action is a `C²` section of the tangent bundle. -/
private theorem contMDiff_two_fundamentalVectorField (ξ : GroupLieAlgebra I G) :
    ContMDiff I' I'.tangent 2
      (fun x ↦ (⟨x, fundamentalVectorField I' ξ x⟩ : TangentBundle I' M)) :=
  contMDiff_fundamentalVectorField (m := 2) (n := ∞) (by simp) ξ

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
  have horbit (y : M) : MDifferentiableAt I I' (fun k : G ↦ k • y) 1 :=
    ContMDiffSMul.mdifferentiableAt_smul_const (n := ∞) (by simp) y 1
  have hc := isCompleteVectorField_fundamentalVectorField horbit ξ
  -- Along the flow `ψ_t = exp(t ξ) • ·` the pulled-back form is constant, equal to `α`.
  have hconst : (fun s ↦ mpullback I' I' (globalFlow _ (hZ.of_le one_le_two) hc s) α.val x) =
      fun _ ↦ α.val x := by
    funext s
    have hψ : globalFlow _ (hZ.of_le one_le_two) hc s = fun y : M ↦ mulInvariantExp (s • ξ) • y :=
      funext fun y ↦ ξ.globalFlow_fundamentalVectorField _ hc s y (fun _ _ ↦ horbit _)
    rw [hψ, ← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') _),
      hα]
  have h := hasDerivAt_mpullback_globalFlow_zero hc (hZ.of_le one_le_two) x (α.mdifferentiable x)
  rw [hconst] at h
  exact h.unique (hasDerivAt_const 0 _)

/-- **Cartan's formula for an invariant one-form.** If a one-form `α` is invariant under the action
of every element of `G`, then `dα(ξ_M, v) = -d(α(ξ_M))(v)` for every fundamental vector field
`ξ_M`. -/
theorem mextDerivₗ_apply_fundamentalVectorField_eq_neg_mvfderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : SmoothForm I' M F 1}
    (hα : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') g) α = α)
    (ξ : GroupLieAlgebra I G) (x : M) (v : TangentSpace I' x) :
    (mextDerivₗ I' 1 α).val x ![fundamentalVectorField I' ξ x, v] =
      -mvfderiv I' (fun y ↦ α.val y ![fundamentalVectorField I' ξ y]) x v := by
  have hX : MDifferentiableAt I' I'.tangent
      (fun y ↦ (⟨y, fundamentalVectorField I' ξ y⟩ : TangentBundle I' M)) x :=
    ((contMDiff_two_fundamentalVectorField ξ).mdifferentiable two_ne_zero) x
  -- Cartan's formula: `0 = L_{ξ_M} α = ι_{ξ_M} dα + d(α(ξ_M))`.
  have h := mlieDerivForm_apply_eq_mextDeriv_add (fun _ ↦ rfl) (α.mdifferentiableAt x) hX v
  rw [mlieDerivForm_fundamentalVectorField_eq_zero hα ξ] at h
  rw [mextDerivₗ_apply]
  exact eq_neg_of_add_eq_zero_left h.symm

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
  simp only [mextDerivₗ_apply_fundamentalVectorField_eq_neg_mvfderiv hinv, hα, mvfderiv_const]
  simp

/-! ### Null directions of two-forms under equivariant maps -/

namespace SmoothTwoForm

section NullDirections

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [CompleteSpace EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J ∞ Y]
  [MulAction G Y] [ContMDiffSMul I J ∞ G Y]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX]
  [TopologicalSpace HX] {JX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold JX ∞ X]
  [MulAction G X] [ContMDiffSMul I JX ∞ G X] {f : X → Y}

/-- **Null orbit directions pull back.** Let `f` be a smooth map, equivariant at `x`. A fundamental
vector field in the null space of `η` at `f x` is in the null space of `f^* η` at `x`. -/
theorem fundamental_mem_ker_bilinFormAt_mpullback
    (hf : ContMDiff JX J ∞ f) {x : X} (hfG : ∀ g : G, f (g • x) = g • f x)
    {η : SmoothTwoForm J Y} {ξ : GroupLieAlgebra I G}
    (h : InfinitesimalAction.fundamental I G J Y ξ (f x) ∈ LinearMap.ker (η.bilinFormAt (f x))) :
    InfinitesimalAction.fundamental I G JX X ξ x ∈
      LinearMap.ker ((SmoothForm.mpullback f hf η).bilinFormAt x) := by
  rw [LinearMap.mem_ker] at h ⊢
  ext w
  rw [SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback,
    InfinitesimalAction.mfderiv_fundamental_of_map_smul (hf.mdifferentiableAt (by simp)) hfG,
    ← SmoothForm.bilinFormAt_apply, h, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **Null directions along the orbit pull back.** Let `f` be a smooth map, equivariant at `x`, with
bijective differential at `x`. If every null direction of `η` at `f x` is of the form `ξ_Y(f x)`
with `ξ ∈ 𝔨`, then every null direction of `f^* η` at `x` is of the form `ξ_X(x)` with `ξ ∈ 𝔨`. -/
theorem ker_bilinFormAt_mpullback_le_map_eval
    (hf : ContMDiff JX J ∞ f) {x : X} (hfG : ∀ g : G, f (g • x) = g • f x)
    {η : SmoothTwoForm J Y} {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (hdf : Function.Bijective (mfderiv JX J f x))
    (hker : LinearMap.ker (η.bilinFormAt (f x)) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval (f x))) :
    LinearMap.ker ((SmoothForm.mpullback f hf η).bilinFormAt x) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G JX X).eval x) := by
  intro v hv
  rw [ker_bilinFormAt_mpullback hf _ hdf.2] at hv
  obtain ⟨ξ, hξ, hξv⟩ := hker hv
  refine ⟨ξ, hξ, hdf.1 (Eq.trans ?_ hξv)⟩
  rw [InfinitesimalAction.eval_apply, InfinitesimalAction.eval_apply]
  exact InfinitesimalAction.mfderiv_fundamental_of_map_smul (hf.mdifferentiableAt (by simp))
    hfG ξ

-- The adjoint maps only need a `C¹` Lie group.
attribute [local instance] lieGroupOne

/-- **Null directions along the orbit are invariant.** If the null directions at `y` of a form
invariant under `g` are of the form `ξ_Y(y)` with `ξ ∈ 𝔨`, and `Ad_g` maps `𝔨` into itself, then the
null directions at `g • y` are of the form `ξ_Y(g • y)` with `ξ ∈ 𝔨`. -/
theorem ker_bilinFormAt_smul_le_map_eval {θ : SmoothTwoForm J Y} {g : G}
    (hθG : mpullback J J (g • ·) θ.val = θ.val) {𝔨 : Submodule ℝ (GroupLieAlgebra I G)}
    (h𝔨 : ∀ ξ ∈ 𝔨, Lie.adjointContinuousLinearMap g ξ ∈ 𝔨) {y : Y}
    (hker : LinearMap.ker (θ.bilinFormAt y) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval y)) :
    LinearMap.ker (θ.bilinFormAt (g • y)) ≤
      𝔨.map ((InfinitesimalAction.fundamental I G J Y).eval (g • y)) := by
  have hs := ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) (n := ∞) (M := Y) g
  have hsurj : Function.Surjective (mfderiv J J (fun x : Y ↦ g • x) y) :=
    ((Diffeomorph.smul I J ∞ g).isInvertible_mfderiv (M := Y) (x := y) (by simp)).surjective
  have hθ : SmoothForm.mpullback _ hs θ = θ :=
    Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans hθG)
  intro v hv
  obtain ⟨w, rfl⟩ := hsurj v
  have hw : w ∈ LinearMap.ker (θ.bilinFormAt y) := by
    rw [← hθ, ker_bilinFormAt_mpullback hs θ hsurj]
    exact hv
  obtain ⟨ξ, hξ, rfl⟩ := hker hw
  refine ⟨_, h𝔨 ξ hξ, ?_⟩
  rw [InfinitesimalAction.eval_apply, InfinitesimalAction.eval_apply,
    InfinitesimalAction.fundamental_apply, InfinitesimalAction.fundamental_apply]
  exact (mfderiv_smul_fundamentalVectorField g ξ y).symm

end NullDirections

end SmoothTwoForm

end TauCeti

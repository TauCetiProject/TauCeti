/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Covering.Universal
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering

/-!
# Symmetries and local Riemannian isometries

Let `p : N → M` be a local Riemannian isometry, and let `Φ` and `Ψ` be isometries of `N` and `M`
with `p ∘ Φ = Ψ ∘ p`. This file transfers symmetries along `p` in both directions.

* **Lifting.** If `p` is a covering map and `N` is simply connected, then every symmetry of `M` at
  `p z` lifts to a symmetry of `N` at `z`. So a simply connected Riemannian covering of a Riemannian
  symmetric space is one, and in particular its universal cover is.
* **Descent.** If `p` is surjective and a symmetry `Φ` of `N` at `z` maps fibres of `p` to fibres of
  `p`, then `Φ` descends to a symmetry of `M` at `p z`.

## Main results

* `TauCeti.RiemannianIsometry.IsSymmetryAt.exists_lift`: lifting of a symmetry.
* `TauCeti.RiemannianIsometry.IsSymmetryAt.exists_descend`: descent of a symmetry.
* `TauCeti.IsRiemannianSymmetricSpace.of_isCoveringMap`: a simply connected Riemannian covering of a
  Riemannian symmetric space is a Riemannian symmetric space.
* `TauCeti.UniversalCover.isRiemannianSymmetricSpace`: the universal cover of a Riemannian symmetric
  space is a Riemannian symmetric space.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*.
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {p : N → M}

namespace RiemannianIsometry.IsSymmetryAt

/-- **A symmetry lifts to a simply connected Riemannian covering**: if `p : N → M` is a covering map
and a local Riemannian isometry, with `N` simply connected, then a symmetry `Ψ` of `M` at `p z`
lifts to a symmetry of `N` at `z`. -/
theorem exists_lift [SimplyConnectedSpace N] (hc : IsCoveringMap p)
    (hp : IsLocalRiemannianIsometry J I p) {z : N} {Ψ : Isom I M} (hΨ : Ψ.IsSymmetryAt (p z)) :
    ∃ Φ : Isom J N, Φ.IsSymmetryAt z ∧ p ∘ Φ = Ψ ∘ p := by
  have : LocallyPathConnectedSpace N := J.locallyPathConnectedSpace_of_chartedSpace N
  have hf : IsLocalRiemannianIsometry J I (Ψ ∘ p) := Ψ.isLocalRiemannianIsometry.comp hp
  obtain ⟨φ, hφ, hcomp, hz⟩ := hc.exists_contMDiff_lift
    (hp.isLocalDiffeomorph (by simp) le_rfl) hf.contMDiff z hΨ.apply_self.symm
  -- both `φ ∘ φ` and `id` lift `p` and fix `z`
  have hcomp' (x : N) : p (φ x) = Ψ (p x) := congrFun hcomp x
  have hinv : Involutive φ := congrFun <| hc.eq_of_comp_eq
    (hφ.continuous.comp hφ.continuous) continuous_id
    (funext fun x ↦ by simp [hcomp', hΨ.involutive _]) z (by simp [hz])
  let Φ : Isom J N :=
    { toDiffeomorph := ⟨hinv.toPerm, hφ, hφ⟩
      -- the function underlying this diffeomorphism is `φ` by definition
      inner_mfderiv' := (IsLocalRiemannianIsometry.of_comp_left (hcomp ▸ hf) hp hφ).inner_mfderiv }
  have hΦ : ⇑Φ = φ := rfl
  refine ⟨Φ, ⟨hinv, hz, fun v ↦ hp.mfderiv_injective z ?_⟩, hcomp⟩
  -- compare the differentials at `z` of the two sides of `p ∘ φ = Ψ ∘ p`
  have h := mfderiv_comp_apply_of_eq z (hp.mdifferentiableAt z) (Φ.mdifferentiableAt z) hz v
  have h' := mfderiv_comp_apply z (Ψ.mdifferentiableAt (p z)) (hp.mdifferentiableAt z) v
  rw [hΦ, hcomp] at h
  refine h.symm.trans (h'.trans ?_)
  rw [hΨ.mfderiv_apply]
  exact (map_neg _ v).symm

/-- **A symmetry descends along a surjective local Riemannian isometry** `p : N → M` if it maps
fibres of `p` to fibres of `p`. -/
theorem exists_descend (hs : Surjective p) (hp : IsLocalRiemannianIsometry J I p) {z : N}
    {Φ : Isom J N} (hΦ : Φ.IsSymmetryAt z) (hfib : ∀ x y, p x = p y → p (Φ x) = p (Φ y)) :
    ∃ Ψ : Isom I M, Ψ.IsSymmetryAt (p z) ∧ Ψ ∘ p = p ∘ Φ := by
  let ψ : M → M := fun y ↦ p (Φ (surjInv hs y))
  have hcomp : ψ ∘ p = p ∘ Φ := funext fun x ↦ hfib _ _ (surjInv_eq hs (p x))
  have hcomp' (x : N) : ψ (p x) = p (Φ x) := congrFun hcomp x
  have hinv : Involutive ψ := hs.forall.2 fun x ↦
    (congrArg ψ (hcomp' x)).trans ((hcomp' (Φ x)).trans (congrArg p (hΦ.involutive x)))
  have hf : IsLocalRiemannianIsometry J I (ψ ∘ p) :=
    hcomp ▸ hp.comp Φ.isLocalRiemannianIsometry
  have hψ : ContMDiff I I ∞ ψ :=
    ((hp.isLocalDiffeomorph (by simp) le_rfl).contMDiff_comp_iff hs le_rfl).1 hf.contMDiff
  let Ψ : Isom I M :=
    { toDiffeomorph := ⟨hinv.toPerm, hψ, hψ⟩
      inner_mfderiv' := hs.forall.2 fun x v w ↦ by
        -- The function underlying this diffeomorphism is `ψ` by definition; `change` states the
        -- goal in terms of `ψ`, so that the chain rule for `ψ ∘ p` applies.
        change inner ℝ (mfderiv I I ψ (p x) v) (mfderiv I I ψ (p x) w) = inner ℝ v w
        obtain ⟨v, rfl⟩ := hp.mfderiv_surjective x v
        obtain ⟨w, rfl⟩ := hp.mfderiv_surjective x w
        have hd (u : TangentSpace J x) :=
          mfderiv_comp_apply x (hψ.mdifferentiableAt (by simp)) (hp.mdifferentiableAt x) u
        rw [hp.inner_mfderiv, ← hf.inner_mfderiv x v w, hd, hd, comp_apply] }
  have hΨ : ⇑Ψ = ψ := rfl
  refine ⟨Ψ, ⟨hinv, (hcomp' z).trans (congrArg p hΦ.apply_self), fun v ↦ ?_⟩, hcomp⟩
  obtain ⟨v, rfl⟩ := hp.mfderiv_surjective z v
  -- compare the differentials at `z` of the two sides of `ψ ∘ p = p ∘ Φ`
  have h := mfderiv_comp_apply z (Ψ.mdifferentiableAt (p z)) (hp.mdifferentiableAt z) v
  have h' := mfderiv_comp_apply_of_eq z (hp.mdifferentiableAt z) (Φ.mdifferentiableAt z)
    hΦ.apply_self v
  rw [hΨ, hcomp] at h
  refine h.symm.trans (h'.trans ?_)
  rw [hΦ.mfderiv_apply]
  exact map_neg _ v

end RiemannianIsometry.IsSymmetryAt

/-- **A simply connected Riemannian covering of a Riemannian symmetric space is a Riemannian
symmetric space.** -/
theorem IsRiemannianSymmetricSpace.of_isCoveringMap [SimplyConnectedSpace N]
    [IsRiemannianSymmetricSpace I M] (hc : IsCoveringMap p)
    (hp : IsLocalRiemannianIsometry J I p) : IsRiemannianSymmetricSpace J N where
  exists_isSymmetryAt z :=
    let ⟨Φ, hΦ, _⟩ := (isSymmetryAt_geodesicSymmetry (p z)).exists_lift hc hp
    ⟨Φ, hΦ⟩

open scoped TauCeti in
/-- **The universal cover of a Riemannian symmetric space**, with the metric pulled back
along the projection, is a Riemannian symmetric space. -/
instance UniversalCover.isRiemannianSymmetricSpace [I.Boundaryless]
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
    [CompleteSpace E] [IsRiemannianSymmetricSpace I M] (x₀ : M) :
    IsRiemannianSymmetricSpace I (UniversalCover x₀) :=
  .of_isCoveringMap (UniversalCover.isCoveringMap x₀)
    (UniversalCover.isLocalRiemannianIsometry_proj x₀)

end TauCeti

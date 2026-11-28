/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected

/-!
# Limits of schemes over a base are local on the base

Let `D : I ⥤ Scheme` be a diagram over a connected category, all of whose members lie over a
scheme `X` compatibly with the transition maps, and let `c` be a cone over `D`. Being a limit cone
can be checked over an open cover `𝒰` of `X`: if, for every member `𝒰ₖ` of the cover, the
base changes `Dⱼ ×_X 𝒰ₖ` form a diagram `Eₖ` and the base change of `c` along it is a limit cone
of `Eₖ`, then `c` is a limit cone of `D`, provided `D` has a limit at all.

Indeed, Mathlib's `CategoryTheory.Limits.isLimitOfIsPullbackOfIsConnected` shows that the base
changes `lim D ×_X 𝒰ₖ` of the limit are limits of the `Eₖ`, so the comparison map
`c.pt ⟶ lim D` is an isomorphism over every `𝒰ₖ`, hence an isomorphism. This is how the limit of
a system of schemes affine over `X` is identified from its restrictions to the affine opens of
`X`, as in the construction of absolute Noetherian approximation (Stacks, Proposition 32.5.4
(01ZA)).

## Main declarations

* `AlgebraicGeometry.Scheme.OpenCover.isLimitOfIsPullback`: a cone over a connected diagram of
  schemes over `X` is a limit cone if its base changes to the members of an open cover of `X`
  are.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.OpenCover

variable {I : Type*} [Category* I] [IsConnected I] {X : Scheme.{u}} {D : I ⥤ Scheme.{u}}
  (p : D ⟶ (Functor.const I).obj X) {c : Cone D} (𝒰 : X.OpenCover)
  {E : 𝒰.I₀ → I ⥤ Scheme.{u}} (α : ∀ k, E k ⟶ D)
  (γ : ∀ k, E k ⟶ (Functor.const I).obj (𝒰.X k))
  (hα : ∀ k j, IsPullback ((γ k).app j) ((α k).app j) (𝒰.f k) (p.app j))
  {e : ∀ k, Cone (E k)} (β : ∀ k, (e k).pt ⟶ c.pt)
  (hβ : ∀ k j, IsPullback ((e k).π.app j) (β k) ((α k).app j) (c.π.app j))

/-- The composite of the legs of a cone with a morphism to a constant diagram does not depend on
the leg, as the indexing category is connected. -/
private lemma π_comp_app_eq {F : I ⥤ Scheme.{u}} {Y : Scheme.{u}}
    (δ : F ⟶ (Functor.const I).obj Y) (s : Cone F) (j j' : I) :
    s.π.app j ≫ δ.app j = s.π.app j' ≫ δ.app j' :=
  nat_trans_from_is_connected (s.π ≫ δ) j j'

/-- The projections of `lim D` to `X` through the members of `D` agree. -/
private lemma limit_π_comp_app_eq [HasLimit D] (j j' : I) :
    limit.π D j ≫ p.app j = limit.π D j' ≫ p.app j' :=
  π_comp_app_eq p (limit.cone D) j j'

/-- (Implementation) The legs of the cone of `Eₖ` with point `lim D ×_X 𝒰ₖ`. -/
private noncomputable def limitPullbackπ [HasLimit D] (k : 𝒰.I₀) (j : I) :
    pullback (limit.π D (Classical.arbitrary I) ≫ p.app _) (𝒰.f k) ⟶ (E k).obj j :=
  (hα k j).lift (pullback.snd _ _) (pullback.fst _ _ ≫ limit.π D j) <| by
    rw [Category.assoc, limit_π_comp_app_eq p j, ← pullback.condition]

@[reassoc]
private lemma limitPullbackπ_γ [HasLimit D] (k : 𝒰.I₀) (j : I) :
    limitPullbackπ p 𝒰 α γ hα k j ≫ (γ k).app j = pullback.snd _ _ :=
  (hα k j).lift_fst _ _ _

@[reassoc]
private lemma limitPullbackπ_α [HasLimit D] (k : 𝒰.I₀) (j : I) :
    limitPullbackπ p 𝒰 α γ hα k j ≫ (α k).app j = pullback.fst _ _ ≫ limit.π D j :=
  (hα k j).lift_snd _ _ _

/-- (Implementation) The base change `lim D ×_X 𝒰ₖ` of the limit of `D`, as a cone over `Eₖ`. -/
private noncomputable def limitPullbackCone [HasLimit D] (k : 𝒰.I₀) : Cone (E k) where
  pt := pullback (limit.π D (Classical.arbitrary I) ≫ p.app _) (𝒰.f k)
  π.app j := limitPullbackπ p 𝒰 α γ hα k j
  π.naturality j j' f := (hα k j').hom_ext
    (by simp [limitPullbackπ_γ])
    (by simp [limitPullbackπ_α, limitPullbackπ_α_assoc])

/-- (Implementation) `lim D ×_X 𝒰ₖ` is the base change of `lim D` along each `Eₖ ⟶ D`. -/
private lemma isPullback_limitPullbackπ [HasLimit D] (k : 𝒰.I₀) (j : I) :
    IsPullback (pullback.fst _ _) (limitPullbackπ p 𝒰 α γ hα k j) (limit.π D j)
      ((α k).app j) := by
  refine IsPullback.of_bot ?_ (limitPullbackπ_α p 𝒰 α γ hα k j).symm (hα k j).flip
  rw [limitPullbackπ_γ, ← limit_π_comp_app_eq p (Classical.arbitrary I) j]
  exact IsPullback.of_hasPullback _ _

/-- (Implementation) The base change `lim D ×_X 𝒰ₖ` is a limit of `Eₖ`. -/
private noncomputable def isLimitLimitPullbackCone [HasLimit D] (k : 𝒰.I₀) :
    IsLimit (limitPullbackCone p 𝒰 α γ hα k) :=
  isLimitOfIsPullbackOfIsConnected (α k) _ (limit.cone D)
    { hom := pullback.fst _ _
      w j := (limitPullbackπ_α p 𝒰 α γ hα k j).symm }
    (fun j ↦ (isPullback_limitPullbackπ p 𝒰 α γ hα k j).flip)
    (limit.isLimit D)

/-- (Implementation) The base change of `c` to `𝒰ₖ` maps to that of `lim D`. -/
private noncomputable def toLimitPullback [HasLimit D] (k : 𝒰.I₀) :
    (e k).pt ⟶ pullback (limit.π D (Classical.arbitrary I) ≫ p.app _) (𝒰.f k) :=
  pullback.lift (β k ≫ limit.lift D c) ((e k).π.app _ ≫ (γ k).app _) <| by
    rw [Category.assoc, limit.lift_π_assoc, ← (hβ k _).w_assoc, ← (hα k _).w, Category.assoc]

/-- (Implementation) `toLimitPullback` is a morphism of cones over `Eₖ`. -/
private noncomputable def toLimitPullbackHom [HasLimit D] (k : 𝒰.I₀) :
    e k ⟶ limitPullbackCone p 𝒰 α γ hα k where
  hom := toLimitPullback p 𝒰 α γ hα β hβ k
  w j := (hα k j).hom_ext
    (by
      dsimp [limitPullbackCone]
      rw [Category.assoc, limitPullbackπ_γ, toLimitPullback, pullback.lift_snd]
      exact π_comp_app_eq (γ k) (e k) _ j)
    (by
      dsimp [limitPullbackCone]
      rw [Category.assoc, limitPullbackπ_α, toLimitPullback, pullback.lift_fst_assoc,
        Category.assoc, limit.lift_π, (hβ k j).w])

/-- (Implementation) The square comparing the base changes of `c` and of `lim D` to `𝒰ₖ` is
cartesian, because both are base changes along `𝒰ₖ ⟶ X`. -/
private lemma isPullback_toLimitPullback [HasLimit D] (k : 𝒰.I₀) :
    IsPullback (toLimitPullback p 𝒰 α γ hα β hβ k) (β k) (pullback.fst _ _)
      (limit.lift D c) := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  rw [toLimitPullback, pullback.lift_snd, limit.lift_π_assoc]
  exact (hβ k _).paste_horiz (hα k _)

/-- **Limits of schemes over `X` are local on `X`.** Let `D` be a diagram over a connected
category with a morphism `p` to the constant diagram `X`, and let `𝒰` be an open cover of `X`.
Suppose that for every `k`, the diagram `Eₖ` is the base change of `D` along `𝒰ₖ ⟶ X` (through
`α` and `γ`), and that the cone `eₖ` over `Eₖ` is the base change of the cone `c` over `D` (through
`β`). If every `eₖ` is a limit cone and `D` has a limit, then `c` is a limit cone. -/
noncomputable def isLimitOfIsPullback [HasLimit D] (he : ∀ k, IsLimit (e k)) : IsLimit c := by
  have : IsIso ((limit.isLimit D).lift c) := by
    rw [limit.isLimit_lift]
    refine MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := .isomorphisms _)
      (𝒰.pullback₁ (limit.π D (Classical.arbitrary I) ≫ p.app _)) fun k ↦ ?_
    have := IsLimit.hom_isIso (he k) (isLimitLimitPullbackCone p 𝒰 α γ hα k)
      (toLimitPullbackHom p 𝒰 α γ hα β hβ k)
    have : IsIso (toLimitPullback p 𝒰 α γ hα β hβ k) :=
      (Cone.forget _).map_isIso (toLimitPullbackHom p 𝒰 α γ hα β hβ k)
    have h := (isPullback_toLimitPullback p 𝒰 α γ hα β hβ k).flip
    rw [MorphismProperty.isomorphisms.iff]
    -- The member of the pulled-back cover is the first projection of `lim D ×_X 𝒰ₖ`.
    change IsIso (pullback.snd (limit.lift D c) (pullback.fst _ _))
    rw [← h.isoPullback_inv_snd]
    infer_instance
  exact IsLimit.ofPointIso (limit.isLimit D)

end AlgebraicGeometry.Scheme.OpenCover

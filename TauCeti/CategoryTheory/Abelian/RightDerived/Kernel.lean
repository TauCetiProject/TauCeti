/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.Injective
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# The right derived functors of the kernel of a map of exact functors

Let `β : G ⟶ K` be a natural transformation of functors between abelian categories, with `G` exact
and `K` left exact, and let `α : F ⟶ G` be its kernel, computed objectwise. Suppose that the source
category has enough injectives, and that `β.app I` is an epimorphism for every injective object `I`.
Then `R¹F(X)` is the cokernel of `β.app X`, naturally in `X`. If `K` is exact, then `RⁿF(X) = 0` for
`n ≥ 2`, so the right derived functors of `F` are the cohomology of the two-term complex `G ⟶ K`.

The proof embeds `X` in an injective object `I`. The snake lemma for `0 ⟶ X ⟶ I ⟶ I/X ⟶ 0`
identifies the cokernel of `β.app X` with the cokernel of `F(I) ⟶ F(I/X)`, and this is `R¹F(X)`.
Because `β.app (I/X)` is again an epimorphism, `R¹F(I/X) = 0`, and the rest is dimension shifting.

## Main definitions

* `CategoryTheory.Functor.rightDerivedOneIsoCokernelApp`: the isomorphism of `R¹F(X)` with the
  cokernel of `β.app X`.

## Main results

* `CategoryTheory.Functor.comp_π_rightDerivedOneIsoCokernelApp_hom`: the value of this isomorphism
  on a class represented by a section of `F(Q)`, for any `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective.
* `CategoryTheory.Functor.rightDerivedOneIsoCokernelApp_inv_naturality`: naturality in `X`.
* `CategoryTheory.Functor.isZero_rightDerived_add_two_of_kernel`: `RⁿF = 0` for `n ≥ 2`.
* `CategoryTheory.Functor.rightAcyclic_iff_epi_of_kernel`: `X` is `F`-acyclic if and only if
  `β.app X` is an epimorphism.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

namespace Functor

variable (F : C ⥤ D) {G K : C ⥤ D} [F.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits K]
  {α : F ⟶ G} {β : G ⟶ K} [∀ X, Mono (α.app X)] {w : ∀ X, α.app X ≫ β.app X = 0}
  (hαβ : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).Exact)
  [EnoughInjectives C] (hβ : ∀ (I : C) [Injective I], Epi (β.app I))

include hαβ hβ in
/-- The connecting map `F(I/X) ⟶ coker (β.app X)` of the snake lemma is an epimorphism. -/
private theorem epi_δ_kernelSnakeInput (X : C) :
    Epi ((injectiveCokernelSequence_shortExact X).kernelSnakeInput hαβ).δ := by
  let T := (injectiveCokernelSequence_shortExact X).kernelSnakeInput hαβ
  have : Epi T.v₁₂.τ₂ := hβ (Injective.under X)
  exact T.epi_δ (CokernelCofork.IsColimit.isZero_of_epi T.h₃τ₂)

/-- Let `F` be the kernel of a map `β : G ⟶ K`, with `G` exact and `K` left exact, for which
`β.app I` is an epimorphism for every injective `I`. Then `R¹F(X)` is the cokernel of `β.app X`. The
isomorphism is computed by `Functor.comp_π_rightDerivedOneIsoCokernelApp_hom`. -/
def rightDerivedOneIsoCokernelApp (X : C) : (F.rightDerived 1).obj X ≅ cokernel (β.app X) :=
  let hS := injectiveCokernelSequence_shortExact X
  let T := hS.kernelSnakeInput hαβ
  have := F.preservesFiniteLimits_of_kernel hαβ
  have : Epi T.L₁'.g := F.epi_δ_kernelSnakeInput hαβ hβ X
  F.rightDerivedOneIsoCokernel hS ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso T.L₁'_exact.gIsCokernel ≪≫
    PreservesCokernel.iso ShortComplex.π₁ ((injectiveCokernelSequence X).mapNatTrans β)

/-- The case of the chosen embedding of `X` into an injective object of
`comp_π_rightDerivedOneIsoCokernelApp_hom`. -/
private theorem comp_π_rightDerivedOneIsoCokernelApp_hom_aux [PreservesFiniteLimits F] (X : C)
    {W : D} (z : W ⟶ F.obj (injectiveCokernelSequence X).X₃)
    (y : W ⟶ G.obj (injectiveCokernelSequence X).X₂) (x : W ⟶ K.obj X)
    (hy : y ≫ G.map (injectiveCokernelSequence X).g = z ≫ α.app _)
    (hx : x ≫ K.map (injectiveCokernelSequence X).f = y ≫ β.app _) :
    z ≫ cokernel.π (F.map (injectiveCokernelSequence X).g) ≫
        (F.rightDerivedOneIsoCokernel (injectiveCokernelSequence_shortExact X)).inv ≫
          (F.rightDerivedOneIsoCokernelApp hαβ hβ X).hom =
      x ≫ cokernel.π (β.app X) := by
  let T := (injectiveCokernelSequence_shortExact X).kernelSnakeInput hαβ
  have : Epi T.L₁'.g := F.epi_δ_kernelSnakeInput hαβ hβ X
  have h₁ : cokernel.π (F.map (injectiveCokernelSequence X).g) ≫
      ((cokernelIsCokernel _).coconePointUniqueUpToIso T.L₁'_exact.gIsCokernel).hom = T.δ :=
    (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom T.L₁'_exact.gIsCokernel
      WalkingParallelPair.one
  have h₂ : T.v₂₃.τ₁ ≫ (PreservesCokernel.iso ShortComplex.π₁
      ((injectiveCokernelSequence X).mapNatTrans β)).hom = cokernel.π (β.app X) :=
    PreservesCokernel.π_iso_hom ShortComplex.π₁ ((injectiveCokernelSequence X).mapNatTrans β)
  have h₃ : z ≫ T.δ = x ≫ T.v₂₃.τ₁ := T.δ_eq z y x hy hx
  have h₄ : cokernel.π (F.map (injectiveCokernelSequence X).g) ≫
      (F.rightDerivedOneIsoCokernel (injectiveCokernelSequence_shortExact X)).inv ≫
        (F.rightDerivedOneIsoCokernelApp hαβ hβ X).hom =
      T.δ ≫ (PreservesCokernel.iso ShortComplex.π₁
        ((injectiveCokernelSequence X).mapNatTrans β)).hom := by
    rw [rightDerivedOneIsoCokernelApp, Iso.trans_hom, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)
  -- The objects of `T` are those of the images of the sequence only up to unfolding, so the
  -- equations are composed as terms.
  exact (congrArg (z ≫ ·) h₄).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₃).trans ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) h₂))))

/-- The isomorphism `R¹F(X) ≅ coker (β.app X)` on representatives. Let `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` be exact
with `I` injective, and let `z` be a generalized element of `F(Q)`. Lift its image in `G(Q)` to `y`
in `G(I)`. Then `β` maps `y` to the image in `K(I)` of some `x` in `K(X)`, and the class of `z` in
`R¹F(X)` goes to the class of `x`. The left exactness of `F`, which follows from
`F.preservesFiniteLimits_of_kernel hαβ`, is needed to state this. -/
@[reassoc]
theorem comp_π_rightDerivedOneIsoCokernelApp_hom [PreservesFiniteLimits F] {S : ShortComplex C}
    (hS : S.ShortExact) [Injective S.X₂] {W : D} (z : W ⟶ F.obj S.X₃) (y : W ⟶ G.obj S.X₂)
    (x : W ⟶ K.obj S.X₁) (hy : y ≫ G.map S.g = z ≫ α.app S.X₃)
    (hx : x ≫ K.map S.f = y ≫ β.app S.X₂) :
    z ≫ cokernel.π (F.map S.g) ≫ (F.rightDerivedOneIsoCokernel hS).inv ≫
        (F.rightDerivedOneIsoCokernelApp hαβ hβ S.X₁).hom =
      x ≫ cokernel.π (β.app S.X₁) := by
  let φ := hS.homOfInjective (T := injectiveCokernelSequence S.X₁) (𝟙 S.X₁)
  have hφ : φ.τ₁ = 𝟙 S.X₁ := hS.homOfInjective_τ₁ (T := injectiveCokernelSequence S.X₁) _
  have h := F.rightDerivedOneIsoCokernel_inv_naturality hS
    (injectiveCokernelSequence_shortExact S.X₁) φ
  rw [hφ, CategoryTheory.Functor.map_id, Category.comp_id] at h
  rw [← h, Category.assoc, cokernel.π_desc_assoc, Category.assoc, ← Category.assoc z]
  refine F.comp_π_rightDerivedOneIsoCokernelApp_hom_aux hαβ hβ S.X₁ (z ≫ F.map φ.τ₃)
    (y ≫ G.map φ.τ₂) x ?_ ?_
  · rw [Category.assoc, ← G.map_comp, φ.comm₂₃, G.map_comp, reassoc_of% hy, Category.assoc,
      α.naturality]
  · rw [← Category.id_comp (injectiveCokernelSequence S.X₁).f, ← hS.f_homOfInjective_τ₂,
      K.map_comp, reassoc_of% hx, Category.assoc, β.naturality]

/-- The isomorphism `coker (β.app X) ≅ R¹F(X)` is natural in `X`. -/
@[reassoc]
theorem rightDerivedOneIsoCokernelApp_inv_naturality {X Y : C} (f : X ⟶ Y) :
    cokernel.map (β.app X) (β.app Y) (G.map f) (K.map f) (β.naturality f) ≫
        (F.rightDerivedOneIsoCokernelApp hαβ hβ Y).inv =
      (F.rightDerivedOneIsoCokernelApp hαβ hβ X).inv ≫ (F.rightDerived 1).map f := by
  have := F.preservesFiniteLimits_of_kernel hαβ
  have hX := injectiveCokernelSequence_shortExact X
  have hY := injectiveCokernelSequence_shortExact Y
  let S := injectiveCokernelSequence X
  let φ : S ⟶ injectiveCokernelSequence Y := hX.homOfInjective f
  have hφ : φ.τ₁ = f := hX.homOfInjective_τ₁ (T := injectiveCokernelSequence Y) f
  have h := F.rightDerivedOneIsoCokernel_inv_naturality hX hY φ
  rw [hφ] at h
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    ← cancel_epi (F.rightDerivedOneIsoCokernel hX).inv, ← reassoc_of% h,
    ← cancel_epi (cokernel.π (F.map S.g)), cokernel.π_desc_assoc, Category.assoc]
  -- Test this on the pullback of `G(I) ⟶ G(I/X)` and `F(I/X) ⟶ G(I/X)`, where a lift exists.
  have : Epi (G.map S.g) := (hX.map_of_exact G).epi_g
  let z := pullback.snd (G.map S.g) (α.app S.X₃)
  let y := pullback.fst (G.map S.g) (α.app S.X₃)
  have hy : y ≫ G.map S.g = z ≫ α.app S.X₃ := pullback.condition
  have hK : (S.map K).Exact :=
    hX.exact.map_of_mono_of_preservesKernel K inferInstance inferInstance
  have : Mono (S.map K).f := inferInstanceAs (Mono (K.map S.f))
  let x := hK.lift (y ≫ β.app S.X₂) (by
    rw [ShortComplex.map_g, Category.assoc, ← β.naturality, reassoc_of% hy, w, comp_zero])
  have hx : x ≫ K.map S.f = y ≫ β.app S.X₂ := hK.lift_f _ _
  rw [← cancel_epi z, F.comp_π_rightDerivedOneIsoCokernelApp_hom_assoc hαβ hβ hX z y x hy hx,
    cokernel.π_desc, ← Category.assoc z]
  refine ((F.comp_π_rightDerivedOneIsoCokernelApp_hom hαβ hβ hY (z ≫ F.map φ.τ₃)
    (y ≫ G.map φ.τ₂) (x ≫ K.map f) ?_ ?_).trans (Category.assoc _ _ _)).symm
  · rw [Category.assoc, ← G.map_comp, φ.comm₂₃, G.map_comp, reassoc_of% hy, Category.assoc,
      α.naturality]
  · rw [Category.assoc, ← K.map_comp, ← hX.f_homOfInjective_τ₂ (T := injectiveCokernelSequence Y) f,
      K.map_comp, reassoc_of% hx, Category.assoc, β.naturality]

include hαβ hβ in
/-- Let `F` be the kernel of a map `β : G ⟶ K`, with `G` exact and `K` left exact, for which
`β.app I` is an epimorphism for every injective `I`. Then `R¹F(X) = 0` if and only if `β.app X` is
an epimorphism. -/
theorem isZero_rightDerived_one_iff_epi_of_kernel (X : C) :
    IsZero ((F.rightDerived 1).obj X) ↔ Epi (β.app X) := by
  rw [(F.rightDerivedOneIsoCokernelApp hαβ hβ X).isZero_iff]
  exact (Preadditive.epi_iff_isZero_cokernel _).symm

variable [K.PreservesEpimorphisms]

include hαβ hβ in
/-- Let `F` be the kernel of a map `β : G ⟶ K` of exact functors for which `β.app I` is an
epimorphism for every injective `I`. Then `RⁿF = 0` for `n ≥ 2`. The exactness of `K` is assumed as
left exactness and preservation of epimorphisms. -/
theorem isZero_rightDerived_add_two_of_kernel (n : ℕ) (X : C) :
    IsZero ((F.rightDerived (n + 2)).obj X) := by
  induction n generalizing X with
  | zero =>
    refine (F.isZero_rightDerived_obj_X₃_iff (injectiveCokernelSequence_shortExact X) 0).1
      ((F.isZero_rightDerived_one_iff_epi_of_kernel hαβ hβ _).2 ?_)
    have := hβ (Injective.under X)
    exact epi_of_epi_fac (β.naturality (cokernel.π (Injective.ι X)))
  | succ n ih =>
    exact (F.isZero_rightDerived_obj_X₃_iff (injectiveCokernelSequence_shortExact X) (n + 1)).1
      (ih _)

include hαβ hβ in
/-- Let `F` be the kernel of a map `β : G ⟶ K` of exact functors for which `β.app I` is an
epimorphism for every injective `I`. Then `X` is `F`-acyclic if and only if `β.app X` is an
epimorphism. -/
theorem rightAcyclic_iff_epi_of_kernel (X : C) : F.rightAcyclic X ↔ Epi (β.app X) := by
  rw [← F.isZero_rightDerived_one_iff_epi_of_kernel hαβ hβ, F.rightAcyclic_iff]
  refine ⟨fun h ↦ h 0, fun h q ↦ ?_⟩
  cases q with
  | zero => exact h
  | succ q => exact F.isZero_rightDerived_add_two_of_kernel hαβ hβ q X

end Functor

end CategoryTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Restriction
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.ClosedEmbedding
import TauCeti.Algebra.Homology.Ext.Map.ExactRightAdjoint
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Sections, exact lifts and extensions along a closed immersion

Let `i : X ⟶ S` be a closed immersion with ideal sheaf `J`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_tensorSheafι_app_eq_iff`: if `M ⊗ J ⟶ M` is a monomorphism,
  the sections of `M ⊗ J` over an open are the sections of `M` that pull back to zero along `i`.
* `AlgebraicGeometry.Scheme.Modules.isExactLift_iff`: characterization of exact lifts of `i_* E`.
* `AlgebraicGeometry.Scheme.Modules.exists_mapExactFunctor_pushforward_eq_iff`: the image of
  `Ext¹(E, G) ⟶ Ext¹(i_* E, i_* G)`.

These statements hold for arbitrary sheaves of modules.
-/

public section

open CategoryTheory MonoidalCategory Abelian AlgebraicGeometry Scheme.Modules
  TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (i : X ⟶ S)

/-- `tensorSheafι_pushforward_eq_zero` for the components of the natural transformation. -/
theorem tensorSheafιNatTrans_app_pushforward_eq_zero (G : X.Modules) :
    i.ker.tensorSheafιNatTrans.app ((pushforward i).obj G) = 0 :=
  (i.ker.tensorSheafιNatTrans_app _).trans (i.tensorSheafι_pushforward_eq_zero G)

/-- For any morphism `i : X ⟶ S`, with kernel ideal `J`, and any sheaf of modules `M` on `S`, the
image in `M` of a section of `M ⊗ J` over `U` pulls back to zero along `i`. -/
@[simp↓] -- `↓`: on a pure tensor, `tensorSheafι_app_tmulRight` would rewrite the argument first.
theorem pullbackSections_tensorSheafι_app (M : S.Modules) {U : S.Opens}
    (t : Γ(M ⊗ i.ker.sheaf, U)) : i.pullbackSections M U ((i.ker.tensorSheafι M).app U t) = 0 := by
  rw [i.pullbackSections_apply, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    i.tensorSheafι_comp_unit_app_eq_zero, Scheme.Modules.Hom.zero_app]
  -- Sections over `U` of a pushforward are sections over the preimage of `U` by definition.
  exact AddCommGrpCat.zero_apply _ _ t

/-- Let `i : X ⟶ S` be a closed immersion with ideal `J` such that `M ⊗ J ⟶ M` is a monomorphism. A
section of `M` over `U` comes from `M ⊗ J` over `U` exactly when its pullback along `i` is zero. -/
-- Not `simp`: the `simp` lemma for ideals below, at `I := i.ker`, has the same left-hand side.
theorem exists_tensorSheafι_app_eq_iff [IsClosedImmersion i] (M : S.Modules)
    [Mono (i.ker.tensorSheafι M)] {U : S.Opens} (s : Γ(M, U)) :
    (∃ t : Γ(M ⊗ i.ker.sheaf, U), (i.ker.tensorSheafι M).app U t = s) ↔
      i.pullbackSections M U s = 0 := by
  rw [i.pullbackSections_apply]
  -- Sections over `U` of a pushforward are sections over the preimage of `U` by definition.
  exact (Scheme.Modules.exact_app_of_mono (i.exact_tensorSheafι_unit_app M) U s).symm

/-- For any sheaf of modules `M`, the image in `M` of a section of `M ⊗ I` over `U` restricts to
zero on the closed subscheme cut out by `I`. -/
@[simp↓] -- `↓`: as for `Scheme.Hom.pullbackSections_tensorSheafι_app`.
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.pullbackSections_subschemeι_tensorSheafι_app
    (I : S.IdealSheafData) (M : S.Modules) {U : S.Opens} (t : Γ(M ⊗ I.sheaf, U)) :
    I.subschemeι.pullbackSections M U ((I.tensorSheafι M).app U t) = 0 := by
  have h := I.subschemeι.pullbackSections_tensorSheafι_app M (U := U)
  rw [I.ker_subschemeι] at h
  exact h t

/-- **Sections vanishing along a closed subscheme.** If `M ⊗ I ⟶ M` is a monomorphism, a section of
`M` over `U` comes from `M ⊗ I` over `U` exactly when its restriction to `V(I)` is zero. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.exists_tensorSheafι_app_eq_iff
    (I : S.IdealSheafData) (M : S.Modules) [Mono (I.tensorSheafι M)] {U : S.Opens} (s : Γ(M, U)) :
    (∃ t : Γ(M ⊗ I.sheaf, U), (I.tensorSheafι M).app U t = s) ↔
      I.subschemeι.pullbackSections M U s = 0 := by
  have h := @Scheme.Hom.exists_tensorSheafι_app_eq_iff _ S I.subschemeι _ M
  rw [I.ker_subschemeι] at h
  exact h s

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {i : X ⟶ S} [IsClosedImmersion i]

/-- **Exact lifts.** Let `u : M ⟶ i_* E` be a morphism whose transpose `i^* M ⟶ E` is an
isomorphism. If the multiplication `M ⊗ J ⟶ M` by the ideal sheaf of `i` is a monomorphism, then
`0 ⟶ M ⊗ J ⟶ M ⟶ i_* E ⟶ 0` is exact. -/
theorem isExactLift_of_isIso (M : S.Modules) [Mono (i.ker.tensorSheafι M)]
    {E : X.Modules} (φ : (pullback i).obj M ⟶ E) [IsIso φ] :
    i.ker.tensorSheafιNatTrans.IsExactLift ((pullbackPushforwardAdjunction i).homEquiv M E φ) := by
  rw [Adjunction.homEquiv_unit]
  have h : i.ker.tensorSheafιNatTrans.IsExactLift ((pullbackPushforwardAdjunction i).unit.app M) :=
    ⟨by simpa using i.tensorSheafι_comp_unit_app_eq_zero M, by
      simpa [Hom.tensorKerSequence_eq_mk] using i.shortExact_tensorKerSequence M⟩
  exact h.comp_iso ((pushforward i).mapIso (asIso φ))

/-- If `u : M ⟶ i_* E` is an exact lift, its transpose `i^* M ⟶ E` is an isomorphism. -/
theorem _root_.CategoryTheory.NatTrans.IsExactLift.isIso_homEquiv_symm {M : S.Modules}
    {E : X.Modules} {u : M ⟶ (pushforward i).obj E}
    (h : i.ker.tensorSheafιNatTrans.IsExactLift u) :
    IsIso (((pullbackPushforwardAdjunction i).homEquiv M E).symm u) := by
  let φ := ((pullbackPushforwardAdjunction i).homEquiv M E).symm u
  have hu : (pullbackPushforwardAdjunction i).unit.app M ≫ (pushforward i).map φ = u := by
    exact ((pullbackPushforwardAdjunction i).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ u)
  -- `u` and the unit are both cokernels of the multiplication `M ⊗ J ⟶ M`
  have := h.epi
  have hw : i.ker.tensorSheafιNatTrans.app M ≫
      (pullbackPushforwardAdjunction i).unit.app M = 0 := by
    simpa using i.tensorSheafι_comp_unit_app_eq_zero M
  let ψ : ShortComplex.mk _ _ hw ⟶ ShortComplex.mk (X₂ := M) _ u h.app_comp :=
    ShortComplex.homMk (𝟙 _) (𝟙 M) ((pushforward i).map φ) (by simp) (by simp [hu])
  have : IsIso ψ.τ₁ := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 M))
  have : IsIso ((pushforward i).map φ) :=
    ShortComplex.isIso_τ₃_of_epi_of_isIso ψ h.shortExact.exact
  exact isIso_of_reflects_iso φ (pushforward i)

/-- **Characterization of exact lifts.** A morphism `u : M ⟶ i_* E` is an exact lift if and only if
`M ⊗ J ⟶ M` is a monomorphism and the transpose `i^* M ⟶ E` of `u` is an isomorphism. -/
theorem isExactLift_iff {M : S.Modules} {E : X.Modules}
    {u : M ⟶ (pushforward i).obj E} :
    i.ker.tensorSheafιNatTrans.IsExactLift u ↔ Mono (i.ker.tensorSheafι M) ∧
      IsIso (((pullbackPushforwardAdjunction i).homEquiv M E).symm u) := by
  refine ⟨fun h ↦ ⟨by simpa using h.mono_app, h.isIso_homEquiv_symm⟩, fun ⟨_, _⟩ ↦ ?_⟩
  simpa using isExactLift_of_isIso M (((pullbackPushforwardAdjunction i).homEquiv M E).symm u)

/-- An extension of `i_* E` by `i_* G` comes from an extension of `E` by `G` if and only if its
middle term is annihilated by the ideal sheaf of `i`, that is, if `extMul` vanishes on its class. -/
theorem exists_mapExactFunctor_pushforward_eq_iff {E G : X.Modules}
    (x : Ext.{u} ((pushforward i).obj E) ((pushforward i).obj G) 1) :
    (∃ β : Ext.{u} E G 1, β.mapExactFunctor (pushforward i) = x) ↔
      i.ker.tensorSheafιNatTrans.extMul (i.tensorSheafιNatTrans_app_pushforward_eq_zero G)
        (i.tensorSheafιNatTrans_app_pushforward_eq_zero E) x = 0 := by
  constructor
  · rintro ⟨β, rfl⟩
    obtain ⟨F, f, g, w, hF, rfl⟩ := β.exists_extClass_eq
    rw [Ext.mapExactFunctor_extClass]
    exact (NatTrans.extMul_extClass_eq_zero_iff _ _ _ _).2
      (i.tensorSheafιNatTrans_app_pushforward_eq_zero F)
  · intro hx
    obtain ⟨D, f, g, w, hD, rfl⟩ := x.exists_extClass_eq
    have := (i.isIso_unit_app_iff_tensorSheafι_eq_zero D).2
      ((i.ker.tensorSheafιNatTrans_app D).symm.trans
        ((NatTrans.extMul_extClass_eq_zero_iff _ _ _ _).1 hx))
    exact (pullbackPushforwardAdjunction i).exists_mapExactFunctor_eq_extClass hD

end AlgebraicGeometry.Scheme.Modules

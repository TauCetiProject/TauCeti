/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.ClosedEmbedding
import TauCeti.Algebra.Homology.Ext.Map.ExactRightAdjoint
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Multiplication by the ideal sheaf of a closed immersion

Let `i : X ⟶ S` be a closed immersion with ideal sheaf `J`. An `𝒪_S`-module `M` is a pushforward
from `X` exactly when the multiplication `M ⊗ J ⟶ M` is zero, and in general
`M ⊗ J ⟶ M ⟶ i_* i^* M ⟶ 0` is exact. This file deduces the projection formula for `i`, and
describes the extensions of `i_* E` by `i_* G` that come from extensions of `E` by `G` on `X`. It
also shows that `M` is an exact lift of `i_* i^* M`, in the sense of
`CategoryTheory.NatTrans.IsExactLift`, when `M ⊗ J ⟶ M` is a monomorphism. No condition is put on
`J`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_unit_app_iff_tensorSheafι_eq_zero`: `M ⟶ i_* i^* M` is an
  isomorphism if and only if `M ⊗ J ⟶ M` is zero.
* `AlgebraicGeometry.Scheme.Hom.exact_tensorSheafι_unit_app`: `M ⊗ J ⟶ M ⟶ i_* i^* M` is exact.
* `AlgebraicGeometry.Scheme.Hom.exists_tensorSheafι_app_eq_iff`: if `M ⊗ J ⟶ M` is a monomorphism,
  the sections of `M ⊗ J` over an open are the sections of `M` that pull back to zero along `i`.
* `AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom_of_isClosedImmersion`: the projection
  formula `M ⊗ i_* N ≅ i_* (i^* M ⊗ N)`.
* `AlgebraicGeometry.Scheme.Modules.isExactLift_iff`: characterization of exact lifts of `i_* E`.
* `AlgebraicGeometry.Scheme.Modules.exists_mapExactFunctor_pushforward_eq_iff`: the image of
  `Ext¹(E, G) ⟶ Ext¹(i_* E, i_* G)`.

These statements hold for all sheaves of modules, not only quasi-coherent ones.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian AlgebraicGeometry Scheme.Modules
  TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (i : X ⟶ S) [IsClosedImmersion i]

omit [IsClosedImmersion i] in
/-- The ideal sheaf of a morphism `i` kills pushforwards along `i`. -/
theorem tensorSheafι_pushforward_eq_zero (G : X.Modules) :
    i.ker.tensorSheafι ((pushforward i).obj G) = 0 :=
  (i.ker.tensorSheafι_eq_zero_iff _).2 (i.ker_ideal_le_annihilator_pushforward G)

omit [IsClosedImmersion i] in
/-- `tensorSheafι_pushforward_eq_zero` for the components of the natural transformation. -/
theorem tensorSheafιNatTrans_app_pushforward_eq_zero (G : X.Modules) :
    i.ker.tensorSheafιNatTrans.app ((pushforward i).obj G) = 0 :=
  (i.ker.tensorSheafιNatTrans_app _).trans (i.tensorSheafι_pushforward_eq_zero G)

omit [IsClosedImmersion i] in
/-- The multiplication `M ⊗ J ⟶ M` by the ideal sheaf `J` of `i` followed by the unit
`M ⟶ i_* i^* M` is zero. -/
theorem tensorSheafι_comp_unit_app_eq_zero (M : S.Modules) :
    i.ker.tensorSheafι M ≫ (pullbackPushforwardAdjunction i).unit.app M = 0 := by
  rw [← IdealSheafData.tensorSheafι_naturality]
  dsimp only [Functor.comp_obj]
  rw [i.tensorSheafι_pushforward_eq_zero, comp_zero]

/-- The unit `M ⟶ i_* i^* M` is an isomorphism if and only if the
multiplication by the ideal sheaf of `i` is zero on `M`. -/
theorem isIso_unit_app_iff_tensorSheafι_eq_zero (M : S.Modules) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) ↔ i.ker.tensorSheafι M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isIso_unit_app_of_ker_ideal_le_annihilator i M ((i.ker.tensorSheafι_eq_zero_iff M).1 h)⟩
  exact (cancel_mono ((pullbackPushforwardAdjunction i).unit.app M)).1
    ((i.tensorSheafι_comp_unit_app_eq_zero M).trans zero_comp.symm)

/-- The sequence `M ⊗ J ⟶ M ⟶ i_* i^* M` is exact, where `J` is the ideal sheaf of `i`. -/
theorem exact_tensorSheafι_unit_app (M : S.Modules) :
    (ShortComplex.mk _ _ (i.tensorSheafι_comp_unit_app_eq_zero M)).Exact := by
  let μ := i.ker.tensorSheafι M
  let η := (pullbackPushforwardAdjunction i).unit
  -- the cokernel `Q` of the multiplication is killed by the ideal, so it is a pushforward
  have hQ : i.ker.tensorSheafι (cokernel μ) = 0 := by
    have : (tensorRight i.ker.sheaf).PreservesEpimorphisms := inferInstance
    have : Epi (cokernel.π μ ▷ i.ker.sheaf) :=
      inferInstanceAs (Epi ((tensorRight i.ker.sheaf).map (cokernel.π μ)))
    rw [← cancel_epi (cokernel.π μ ▷ i.ker.sheaf), IdealSheafData.tensorSheafι_naturality,
      cokernel.condition, comp_zero]
  have := (i.isIso_unit_app_iff_tensorSheafι_eq_zero (cokernel μ)).2 hQ
  -- so `M ⟶ Q` factors through the unit, and the kernel of the unit is the image of `μ`
  let r := (pushforward i).map ((Modules.pullback i).map (cokernel.π μ)) ≫ inv (η.app (cokernel μ))
  have hr : η.app M ≫ r = cokernel.π μ := by
    have h : cokernel.π μ ≫ η.app (cokernel μ) =
      η.app M ≫ (pushforward i).map ((Modules.pullback i).map (cokernel.π μ)) := η.naturality _
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ?_
  exact (congrArg (kernel.ι (η.app M) ≫ ·) hr).symm.trans
    ((kernel.condition_assoc (η.app M) r).trans zero_comp)

omit [IsClosedImmersion i] in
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
theorem exists_tensorSheafι_app_eq_iff (M : S.Modules) [Mono (i.ker.tensorSheafι M)] {U : S.Opens}
    (s : Γ(M, U)) : (∃ t : Γ(M ⊗ i.ker.sheaf, U), (i.ker.tensorSheafι M).app U t = s) ↔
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

/-- **The projection formula for a closed immersion.** For sheaves of modules `M` on `S` and `N` on
`X`, the projection morphism `M ⊗ i_* N ⟶ i_* (i^* M ⊗ N)` is an isomorphism. -/
instance isIso_tensorPushforwardHom_of_isClosedImmersion (M : S.Modules)
    (N : X.Modules) : IsIso (i.tensorPushforwardHom M N) := by
  -- the source is annihilated by the ideal sheaf, so the unit is an isomorphism there
  have : IsIso ((pullbackPushforwardAdjunction i).unit.app (M ⊗ (pushforward i).obj N)) :=
    (i.isIso_unit_app_iff_tensorSheafι_eq_zero _).2
      (IdealSheafData.tensorSheafι_tensor_eq_zero_right M (i.tensorSheafι_pushforward_eq_zero N))
  -- and the transpose is an isomorphism because the counit is
  rw [← ((pullbackPushforwardAdjunction i).homEquiv _ _).apply_symm_apply
    (i.tensorPushforwardHom M N), Scheme.Hom.homEquiv_symm_tensorPushforwardHom,
    Adjunction.homEquiv_unit]
  infer_instance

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
      simpa using ShortComplex.ShortExact.mk' (i.exact_tensorSheafι_unit_app M) ‹_› inferInstance⟩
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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
import TauCeti.Algebra.Homology.Ext.Map.ExactRightAdjoint
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Multiplication by the ideal sheaf of a closed immersion

Let `i : X ⟶ S` be a closed immersion with ideal sheaf `J`. A quasi-coherent `𝒪_S`-module `M` is a
pushforward from `X` exactly when the multiplication `M ⊗ J ⟶ M` is zero, and in general
`M ⊗ J ⟶ M ⟶ i_* i^* M ⟶ 0` is exact. This file deduces the projection formula for `i` and
quasi-coherent modules, and describes the extensions of `i_* E` by `i_* G` that come from extensions
of `E` by `G` on `X`. It also shows that `M` is an exact lift of `i_* i^* M`, in the sense of
`CategoryTheory.NatTrans.IsExactLift`, when `M ⊗ J ⟶ M` is a monomorphism. No condition is put on
`J`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_unit_app_iff_tensorSheafι_eq_zero`: `M ⟶ i_* i^* M` is an
  isomorphism if and only if `M ⊗ J ⟶ M` is zero.
* `AlgebraicGeometry.Scheme.Modules.exact_tensorSheafι_unit_app`: `M ⊗ J ⟶ M ⟶ i_* i^* M` is exact.
* `AlgebraicGeometry.Scheme.Modules.isIso_tensorPushforwardHom_of_isClosedImmersion`: the projection
  formula `M ⊗ i_* N ≅ i_* (i^* M ⊗ N)`.
* `AlgebraicGeometry.Scheme.Modules.isExactLift_iff`: characterization of exact lifts of `i_* E`.
* `AlgebraicGeometry.Scheme.Modules.exists_mapExactFunctor_pushforward_eq_iff`: the image of
  `Ext¹(E, G) ⟶ Ext¹(i_* E, i_* G)`.

All modules in these statements are quasi-coherent.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian AlgebraicGeometry Scheme.Modules
  TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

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
  (i.ker.tensorSheafιNatTrans_app _).trans (tensorSheafι_pushforward_eq_zero i G)

omit [IsClosedImmersion i] in
/-- The multiplication `M ⊗ J ⟶ M` by the ideal sheaf `J` of `i` followed by the unit
`M ⟶ i_* i^* M` is zero. -/
theorem tensorSheafι_unit_app_eq_zero (M : S.Modules) :
    i.ker.tensorSheafι M ≫ (pullbackPushforwardAdjunction i).unit.app M = 0 := by
  rw [← IdealSheafData.tensorSheafι_naturality]
  exact (tensorSheafι_pushforward_eq_zero i _).symm ▸ comp_zero

/-- For quasi-coherent `M`, the unit `M ⟶ i_* i^* M` is an isomorphism if and only if the
multiplication by the ideal sheaf of `i` is zero on `M`. -/
theorem isIso_unit_app_iff_tensorSheafι_eq_zero (M : S.Modules) [M.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) ↔ i.ker.tensorSheafι M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isIso_unit_app_of_ker_ideal_le_annihilator i M ((i.ker.tensorSheafι_eq_zero_iff M).1 h)⟩
  exact (cancel_mono ((pullbackPushforwardAdjunction i).unit.app M)).1
    ((tensorSheafι_unit_app_eq_zero i M).trans zero_comp.symm)

/-- For quasi-coherent `M`, the sequence `M ⊗ J ⟶ M ⟶ i_* i^* M` is exact, where `J` is the ideal
sheaf of `i`. -/
theorem exact_tensorSheafι_unit_app (M : S.Modules) [M.IsQuasicoherent] :
    (ShortComplex.mk _ _ (tensorSheafι_unit_app_eq_zero i M)).Exact := by
  let μ := i.ker.tensorSheafι M
  let η := (pullbackPushforwardAdjunction i).unit
  -- the cokernel `Q` of the multiplication is killed by the ideal, so it is a pushforward
  have hQ : i.ker.tensorSheafι (cokernel μ) = 0 := by
    have : (tensorRight i.ker.sheaf).PreservesEpimorphisms := inferInstance
    have : Epi (cokernel.π μ ▷ i.ker.sheaf) :=
      inferInstanceAs (Epi ((tensorRight i.ker.sheaf).map (cokernel.π μ)))
    rw [← cancel_epi (cokernel.π μ ▷ i.ker.sheaf), IdealSheafData.tensorSheafι_naturality,
      cokernel.condition, comp_zero]
  have : (cokernel μ).IsQuasicoherent := inferInstance
  have := (isIso_unit_app_iff_tensorSheafι_eq_zero i (cokernel μ)).2 hQ
  -- so `M ⟶ Q` factors through the unit, and the kernel of the unit is the image of `μ`
  let r := (pushforward i).map ((pullback i).map (cokernel.π μ)) ≫ inv (η.app (cokernel μ))
  have hr : η.app M ≫ r = cokernel.π μ := by
    have h : cokernel.π μ ≫ η.app (cokernel μ) =
      η.app M ≫ (pushforward i).map ((pullback i).map (cokernel.π μ)) := η.naturality _
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ?_
  exact (congrArg (kernel.ι (η.app M) ≫ ·) hr).symm.trans
    ((kernel.condition_assoc (η.app M) r).trans zero_comp)

/-- **The projection formula for a closed immersion.** For quasi-coherent `M` on `S` and `N` on `X`,
the projection morphism `M ⊗ i_* N ⟶ i_* (i^* M ⊗ N)` is an isomorphism. -/
instance isIso_tensorPushforwardHom_of_isClosedImmersion (M : S.Modules) [M.IsQuasicoherent]
    (N : X.Modules) [N.IsQuasicoherent] : IsIso (i.tensorPushforwardHom M N) := by
  -- the source is annihilated by the ideal sheaf, so the unit is an isomorphism there
  have : IsIso ((pullbackPushforwardAdjunction i).unit.app (M ⊗ (pushforward i).obj N)) :=
    (isIso_unit_app_iff_tensorSheafι_eq_zero i _).2
      (IdealSheafData.tensorSheafι_tensor_eq_zero_right M (tensorSheafι_pushforward_eq_zero i N))
  -- and the transpose is an isomorphism because the counit is
  rw [← ((pullbackPushforwardAdjunction i).homEquiv _ _).apply_symm_apply
    (i.tensorPushforwardHom M N), Scheme.Hom.homEquiv_symm_tensorPushforwardHom,
    Adjunction.homEquiv_unit]
  infer_instance

variable {i}

/-- **Exact lifts.** Let `u : M ⟶ i_* E` be a morphism of quasi-coherent `M` whose transpose
`i^* M ⟶ E` is an isomorphism. If the multiplication `M ⊗ J ⟶ M` by the ideal sheaf of `i` is a
monomorphism, then `0 ⟶ M ⊗ J ⟶ M ⟶ i_* E ⟶ 0` is exact. -/
theorem isExactLift_of_isIso (M : S.Modules) [M.IsQuasicoherent] [Mono (i.ker.tensorSheafι M)]
    {E : X.Modules} (φ : (pullback i).obj M ⟶ E) [IsIso φ] :
    i.ker.tensorSheafιNatTrans.IsExactLift ((pullbackPushforwardAdjunction i).homEquiv M E φ) := by
  rw [Adjunction.homEquiv_unit]
  have h : i.ker.tensorSheafιNatTrans.IsExactLift ((pullbackPushforwardAdjunction i).unit.app M) :=
    ⟨by simpa using tensorSheafι_unit_app_eq_zero i M, by
      simpa using ShortComplex.ShortExact.mk' (exact_tensorSheafι_unit_app i M) ‹_› inferInstance⟩
  exact h.comp_iso ((pushforward i).mapIso (asIso φ))

/-- If `u : M ⟶ i_* E` is an exact lift with `M` quasi-coherent, its transpose `i^* M ⟶ E` is an
isomorphism. -/
theorem _root_.CategoryTheory.NatTrans.IsExactLift.isIso_homEquiv_symm {M : S.Modules}
    [M.IsQuasicoherent] {E : X.Modules} {u : M ⟶ (pushforward i).obj E}
    (h : i.ker.tensorSheafιNatTrans.IsExactLift u) :
    IsIso (((pullbackPushforwardAdjunction i).homEquiv M E).symm u) := by
  let φ := ((pullbackPushforwardAdjunction i).homEquiv M E).symm u
  have hu : (pullbackPushforwardAdjunction i).unit.app M ≫ (pushforward i).map φ = u := by
    exact ((pullbackPushforwardAdjunction i).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ u)
  have : Mono (i.ker.tensorSheafι M) := by simpa using h.mono_app
  have := epi_pullbackPushforwardAdjunction_unit_app i M
  -- `u` and the unit are both cokernels of the multiplication `M ⊗ J ⟶ M`
  have := h.epi
  have hw : i.ker.tensorSheafιNatTrans.app M ≫
      (pullbackPushforwardAdjunction i).unit.app M = 0 := by
    simpa using tensorSheafι_unit_app_eq_zero i M
  let d := h.shortExact.exact.desc _ hw
  have hd : u ≫ d = (pullbackPushforwardAdjunction i).unit.app M :=
    h.shortExact.exact.g_desc _ hw
  have : IsIso ((pushforward i).map φ) := ⟨d,
    by rw [← cancel_epi ((pullbackPushforwardAdjunction i).unit.app M), reassoc_of% hu, hd]
       exact (Category.comp_id _).symm,
    by rw [← cancel_epi u, reassoc_of% hd, hu, Category.comp_id]⟩
  exact isIso_of_reflects_iso φ (pushforward i)

/-- **Characterization of exact lifts.** For quasi-coherent `M`, a morphism `u : M ⟶ i_* E` is an
exact lift if and only if `M ⊗ J ⟶ M` is a monomorphism and the transpose `i^* M ⟶ E` of `u` is an
isomorphism. -/
theorem isExactLift_iff {M : S.Modules} [M.IsQuasicoherent] {E : X.Modules}
    {u : M ⟶ (pushforward i).obj E} :
    i.ker.tensorSheafιNatTrans.IsExactLift u ↔ Mono (i.ker.tensorSheafι M) ∧
      IsIso (((pullbackPushforwardAdjunction i).homEquiv M E).symm u) := by
  refine ⟨fun h ↦ ⟨by simpa using h.mono_app, h.isIso_homEquiv_symm⟩, fun ⟨_, _⟩ ↦ ?_⟩
  simpa using isExactLift_of_isIso M (((pullbackPushforwardAdjunction i).homEquiv M E).symm u)

/-- An extension of `i_* E` by `i_* G` comes from an extension of `E` by `G` if and only if its
middle term is annihilated by the ideal sheaf of `i`, that is, if `extMul` vanishes on its class. -/
theorem exists_mapExactFunctor_pushforward_eq_iff {E G : X.Modules} [E.IsQuasicoherent]
    [G.IsQuasicoherent]
    (x : Ext.{u} ((pushforward i).obj E) ((pushforward i).obj G) 1) :
    (∃ β : Ext.{u} E G 1, β.mapExactFunctor (pushforward i) = x) ↔
      i.ker.tensorSheafιNatTrans.extMul (tensorSheafιNatTrans_app_pushforward_eq_zero i G)
        (tensorSheafιNatTrans_app_pushforward_eq_zero i E) x = 0 := by
  constructor
  · rintro ⟨β, rfl⟩
    obtain ⟨F, f, g, w, hF, rfl⟩ := β.exists_extClass_eq
    rw [Ext.mapExactFunctor_extClass]
    exact (NatTrans.extMul_extClass_eq_zero_iff _ _ _ _).2
      (tensorSheafιNatTrans_app_pushforward_eq_zero i F)
  · intro hx
    obtain ⟨D, f, g, w, hD, rfl⟩ := x.exists_extClass_eq
    have : D.IsQuasicoherent := (isQuasicoherent S).prop_X₂_of_shortExact hD
      (inferInstanceAs ((pushforward i).obj G).IsQuasicoherent)
      (inferInstanceAs ((pushforward i).obj E).IsQuasicoherent)
    have := (isIso_unit_app_iff_tensorSheafι_eq_zero i D).2
      ((i.ker.tensorSheafιNatTrans_app D).symm.trans
        ((NatTrans.extMul_extClass_eq_zero_iff _ _ _ _).1 hx))
    exact (pullbackPushforwardAdjunction i).exists_mapExactFunctor_eq_extClass hD

end AlgebraicGeometry.Scheme.Modules

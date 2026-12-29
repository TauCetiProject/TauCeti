/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Tensor.HomExt

/-!
# Vanishing of multiplication by an ideal sheaf

Let `I` be an ideal sheaf on a scheme `X` and `M` an `𝒪_X`-module. The multiplication
`M ⊗ I ⟶ M` sends a pure tensor `m ⊗ r` to `r m`, so it vanishes exactly when `I` annihilates the
sections of `M` over the affine opens. If `X` is quasi-compact and `I` is locally finitely
generated, it follows that a morphism from a module of finite type to a quasi-coherent module which
vanishes away from `V(I)` is annihilated by a power of `I`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_app_tmulRight`: the multiplication
  `M ⊗ I ⟶ M` on pure tensors of sections.
* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafι_eq_zero_iff`: the multiplication
  `M ⊗ I ⟶ M` is zero if and only if `I` annihilates `M`.
* `AlgebraicGeometry.Scheme.IdealSheafData.exists_tensorSheafι_pow_comp_eq_zero`: a morphism into a
  module vanishing away from `V(I)` is annihilated by a power of `I`.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The multiplication `M ⊗ I ⟶ M` sends the pure tensor `m ⊗ r` to `r • m`. -/
@[simp]
theorem tensorSheafι_app_tmulRight (M : X.Modules) {U : X.Opens} (r : Γ(I.sheaf, U))
    (m : Γ(M, U)) :
    (I.tensorSheafι M).app U (tmulRight M r m) = (I.sheafSectionsEquiv U r : Γ(X, U)) • m := by
  have hr : I.sheafιUnit.app U r = (I.sheafSectionsEquiv U r : Γ(X, U)) := by
    rw [coe_sheafSectionsEquiv_apply, sheafιUnit_def]
  rw [tensorSheafι_eq_whiskerLeft_sheafιUnit, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, whiskerLeft_app_tmulRight, hr]
  exact rightUnitor_hom_app_tmulRight M (I.sheafSectionsEquiv U r : Γ(X, U)) m

/-- The multiplication `M ⊗ I ⟶ M` is zero if and only if `I` annihilates the sections of `M` over
every affine open. -/
theorem tensorSheafι_eq_zero_iff (M : X.Modules) :
    I.tensorSheafι M = 0 ↔
      ∀ U : X.affineOpens, I.ideal U ≤ Module.annihilator Γ(X, U) Γ(M, U) := by
  refine ⟨fun h U r hr ↦ Module.mem_annihilator.2 fun m ↦ ?_, fun h ↦
    tensor_hom_ext_of_isAffineOpen fun U hU m r ↦ ?_⟩
  · rw [← I.sections_eq_ideal] at hr
    have := I.tensorSheafι_app_tmulRight M ((I.sheafSectionsEquiv U).symm ⟨r, hr⟩) m
    rw [h, LinearEquiv.apply_symm_apply] at this
    simp only [Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply] at this
    exact this.symm
  · have hr : (I.sheafSectionsEquiv U r : Γ(X, U)) ∈ I.ideal ⟨U, hU⟩ :=
      (I.sections_eq_ideal ⟨U, hU⟩).le (I.sheafSectionsEquiv U r).property
    simp only [Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply]
    exact (I.tensorSheafι_app_tmulRight M r m).trans (Module.mem_annihilator.1 (h ⟨U, hU⟩ hr) m)

variable {I} in
/-- **Powers of an ideal annihilate morphisms into modules supported on its zero locus.** Let `X` be
quasi-compact, `I` a locally finitely generated ideal sheaf, `M` of finite type and `N`
quasi-coherent with zero restriction to an open containing the complement of `V(I)`. Then every
morphism `f : M ⟶ N` is annihilated by a power of `I`. -/
theorem exists_tensorSheafι_pow_comp_eq_zero [CompactSpace X]
    (hI : ∀ W : X.affineOpens, (I.ideal W).FG) {U : X.Opens} (hU : I.support.compl ≤ U)
    {M N : X.Modules} [M.IsFiniteType] [N.IsQuasicoherent]
    (hN : IsZero (N.restrict U.ι)) (f : M ⟶ N) :
    ∃ n : ℕ, (I ^ n).tensorSheafι M ≫ f = 0 := by
  have := isQuasicoherent_image_of_isFiniteType f
  have hfin (W : X.affineOpens) : Module.Finite Γ(X, W) Γ(image f, W) :=
    (image f).finite_sections_of_isAffineOpen W W.property
  have := (Scheme.Modules.restrictFunctor U.ι).map_mono (image.ι f)
  have h := (image f).disjoint_support_annihilator_of_isZero_restrict hfin U
    (hN.of_mono ((Scheme.Modules.restrictFunctor U.ι).map (image.ι f)))
  -- The support of the image of `f` lies in `V(I)`, so its annihilator contains a power of `I`.
  obtain ⟨n, hn⟩ := exists_pow_le_of_support_le (I := (image f).annihilator hfin) hI
    fun x hx ↦ by_contra fun hx' ↦ h.notMem_of_mem_left (hU hx') hx
  have h0 : (I ^ n).tensorSheafι (image f) = 0 :=
    ((I ^ n).tensorSheafι_eq_zero_iff _).mpr fun W ↦
      (hn W).trans_eq (Scheme.Modules.annihilator_ideal _ hfin W)
  exact ⟨n, by rw [← image.fac f, ← Category.assoc, ← tensorSheafι_naturality, h0, comp_zero,
    zero_comp]⟩

end AlgebraicGeometry.Scheme.IdealSheafData

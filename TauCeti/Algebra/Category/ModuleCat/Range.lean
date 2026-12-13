/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Ranges of morphisms of modules followed by an isomorphism or an injection

Following a morphism of modules `f : L ⟶ M` by an isomorphism `e : M ≅ N` transports its range
along `e`: an element `x` of `N` lies in the range of `f ≫ e.hom` exactly when `e.inv x` lies in
the range of `f` (`ModuleCat.mem_range_comp_iso_hom`).

Following it by an injective morphism `g : M ⟶ N` identifies `M` with the range `S` of `g` and the
range of `f` with the range `T` of `f ≫ g`, so the cokernel of `f` is the quotient of `S` by `T`,
seen inside `S` (`ModuleCat.cokernelIsoQuotientOfInjective`); it sends the class of `x : M` to the
class of `g x` (`ModuleCat.cokernel_π_cokernelIsoQuotientOfInjective_hom`). This computes a graded
piece `F_{p+1} / F_p` of a filtration given by subobjects of a module `N` as a quotient of
submodules of `N`.
-/

public section

open CategoryTheory Limits

universe u v

namespace ModuleCat

variable {R : Type u} [Ring R] {L M N : ModuleCat.{v} R}

/-- An element `x` lies in the range of a morphism followed by an isomorphism `e` exactly when
`e.inv x` lies in the range of the morphism. -/
theorem mem_range_comp_iso_hom (f : L ⟶ M) (e : M ≅ N) (x : N) :
    x ∈ LinearMap.range (f ≫ e.hom).hom ↔ e.inv.hom x ∈ LinearMap.range f.hom := by
  rw [hom_comp, LinearMap.range_comp]
  exact Submodule.mem_map_equiv (p := LinearMap.range f.hom) (e := e.toLinearEquiv)

/-- **The cokernel of a morphism into a module embedded in another.** If `g : M ⟶ N` is injective,
the cokernel of `f : L ⟶ M` is the quotient of the range `S` of `g` by the range `T` of `f ≫ g`,
seen inside `S`: `g` identifies `M` with `S`, carrying the range of `f` onto `T`. The ranges are
given as `S` and `T` together with equations, for flexibility. -/
noncomputable def cokernelIsoQuotientOfInjective (f : L ⟶ M) (g : M ⟶ N)
    (hg : Function.Injective g.hom) {S T : Submodule R N} (hS : LinearMap.range g.hom = S)
    (hT : LinearMap.range (f ≫ g).hom = T) :
    cokernel f ≅ ModuleCat.of R (S ⧸ T.comap S.subtype) := by
  subst hS hT
  exact cokernelIsoRangeQuotient f ≪≫
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofInjective g.hom hg) (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range, hom_comp, LinearMap.coe_comp, Function.comp_apply]
      refine exists_congr fun x ↦ ?_
      rw [LinearEquiv.eq_symm_apply, ← Subtype.coe_inj, LinearEquiv.ofInjective_apply])).toModuleIso

/-- The isomorphism `cokernelIsoQuotientOfInjective` sends the class of `x : M` in the cokernel of
`f` to the class of `g x`, seen in the range `S` of `g`. -/
@[reassoc (attr := simp)]
theorem cokernel_π_cokernelIsoQuotientOfInjective_hom (f : L ⟶ M) (g : M ⟶ N)
    (hg : Function.Injective g.hom) {S T : Submodule R N} (hS : LinearMap.range g.hom = S)
    (hT : LinearMap.range (f ≫ g).hom = T) :
    cokernel.π f ≫ (cokernelIsoQuotientOfInjective f g hg hS hT).hom =
      ofHom (LinearMap.codRestrict S g.hom fun x ↦ hS ▸ LinearMap.mem_range_self g.hom x) ≫
        ofHom (T.comap S.subtype).mkQ := by
  subst hS hT
  rw [cokernelIsoQuotientOfInjective, Iso.trans_hom, ← Category.assoc,
    cokernel_π_cokernelIsoRangeQuotient_hom]
  ext x
  simp only [hom_comp, LinearEquiv.toModuleIso_hom, ConcreteCategory.hom_ofHom,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, of_coe]
  exact congrArg _ (Subtype.ext ((LinearEquiv.ofInjective_apply _ _).trans
    (LinearMap.codRestrict_apply _ _ _).symm))

/-- The inverse of `cokernelIsoQuotientOfInjective` sends the class of `g x`, seen in the range `S`
of `g`, to the class of `x : M` in the cokernel of `f`. -/
@[reassoc (attr := simp)]
theorem codRestrict_mkQ_cokernelIsoQuotientOfInjective_inv (f : L ⟶ M) (g : M ⟶ N)
    (hg : Function.Injective g.hom) {S T : Submodule R N} (hS : LinearMap.range g.hom = S)
    (hT : LinearMap.range (f ≫ g).hom = T) :
    ofHom (LinearMap.codRestrict S g.hom fun x ↦ hS ▸ LinearMap.mem_range_self g.hom x) ≫
        ofHom (T.comap S.subtype).mkQ ≫ (cokernelIsoQuotientOfInjective f g hg hS hT).inv =
      cokernel.π f := by
  rw [← Category.assoc, ← cokernel_π_cokernelIsoQuotientOfInjective_hom f g hg hS hT,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end ModuleCat

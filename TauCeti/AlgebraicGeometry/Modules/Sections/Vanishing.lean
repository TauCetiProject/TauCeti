/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Vanishing sections of `𝒪_X`-modules

This file collects two facts about the sections of an `𝒪_X`-module that vanish, either on a
smaller open or under a morphism:

* `AlgebraicGeometry.Scheme.Modules.map_eq_zero_iff_forall_germ_eq_zero`: a section over `U`
  restricts to zero on an open `V ≤ U` if and only if its germs at the points of `V` vanish;
* `AlgebraicGeometry.Scheme.Modules.exists_iso_comp_eq_of_app_eq_zero_iff`: two epimorphisms out
  of `M` that kill the same sections of `M` differ by an isomorphism of their targets. It rests on
  `AlgebraicGeometry.Scheme.Modules.kernel_ι_comp_eq_zero_of_app_eq_zero`: a morphism killing every
  section killed by `f` vanishes on the kernel of `f`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N P : X.Modules}

variable (M) in
/-- A section of an `𝒪_X`-module over `U` restricts to zero on an open `V ≤ U` if and only if its
germs at the points of `V` vanish. -/
theorem map_eq_zero_iff_forall_germ_eq_zero {U V : X.Opens} (hVU : V ≤ U) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE hVU).op s = 0 ↔
      ∀ x (hx : x ∈ U), x ∈ V → M.presheaf.germ U x hx s = 0 := by
  constructor
  · intro h x hx hxV
    rw [← M.presheaf.germ_res_apply (homOfLE hVU) x hxV s, h, map_zero]
  · intro h
    refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ _ _ _ fun x hx ↦ ?_
    exact (M.presheaf.germ_res_apply (homOfLE hVU) x hx s).trans
      ((h x (hVU hx) hx).trans (map_zero _).symm)

/-- If `g` kills every section killed by `f`, then `g` vanishes on the kernel of `f`. -/
theorem kernel_ι_comp_eq_zero_of_app_eq_zero (f : M ⟶ N) (g : M ⟶ P)
    (h : ∀ (U : X.Opens) (s : Γ(M, U)), f.app U s = 0 → g.app U s = 0) :
    Limits.kernel.ι f ≫ g = 0 := by
  refine hom_ext _ _ fun U ↦ ?_
  ext s
  rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.zero_app, AddCommGrpCat.zero_apply]
  refine h U _ ?_
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Limits.kernel.condition, Hom.zero_app,
    AddCommGrpCat.zero_apply]

/-- **Quotients with the same kernel are isomorphic.** Two epimorphisms `f : M ⟶ N` and
`g : M ⟶ P` of `𝒪_X`-modules that kill the same sections of `M` differ by an isomorphism
`N ≅ P`. -/
theorem exists_iso_comp_eq_of_app_eq_zero_iff (f : M ⟶ N) (g : M ⟶ P) [Epi f] [Epi g]
    (h : ∀ (U : X.Opens) (s : Γ(M, U)), f.app U s = 0 ↔ g.app U s = 0) :
    ∃ e : N ≅ P, f ≫ e.hom = g := by
  have hfg := kernel_ι_comp_eq_zero_of_app_eq_zero f g fun U s ↦ (h U s).mp
  have hgf := kernel_ι_comp_eq_zero_of_app_eq_zero g f fun U s ↦ (h U s).mpr
  refine ⟨⟨Abelian.epiDesc f g hfg, Abelian.epiDesc g f hgf, ?_, ?_⟩, Abelian.comp_epiDesc _ _ _⟩
  · rw [← cancel_epi f, Abelian.comp_epiDesc_assoc, Abelian.comp_epiDesc, Category.comp_id]
  · rw [← cancel_epi g, Abelian.comp_epiDesc_assoc, Abelian.comp_epiDesc, Category.comp_id]

end AlgebraicGeometry.Scheme.Modules

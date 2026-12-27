/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Kernel
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Ideal.Stalk

/-!
# The kernel of a morphism of locally ringed spaces

The kernel of a morphism `f : X ⟶ Y` of locally ringed spaces is the ideal sheaf
`AlgebraicGeometry.LocallyRingedSpace.Hom.ker f` of the sections of `O_Y` which `f` pulls back to
zero. If `X` has the topology induced from `Y`, its stalk at a point `f x` is the kernel of the map
of local rings `O_{Y,f(x)} ⟶ O_{X,x}` (`stalkIdeal_ker`); at the points outside the closure of the
image of `f` it is the unit ideal (`Hom.stalkIdeal_ker_eq_top`).

In a commutative square

```
X' --f'--> Y'
|          |
p          q
v          v
X  --f-->  Y
```

the kernel of `f'` contains the pullback of the kernel of `f`: on stalks,
`(ker f)_{q y} · O_{Y',y} ≤ (ker f')_y` (`map_stalkIdeal_ker_le`). If the square is the restriction
of `f` to an open subspace of `Y`, this is an equality (`map_stalkIdeal_ker_of_isOpenImmersion`).
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace
open TauCeti.SheafOfModules SheafOfModules.Submodule

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y X' Y' : LocallyRingedSpace.{u}}

/-- The kernel of the structure-sheaf map `O_Y ⟶ f_* O_X` of a morphism `f : X ⟶ Y`, an ideal sheaf
on `Y`. -/
noncomputable def Hom.ker (f : X ⟶ Y) : (SheafOfModules.unit (ringCatSheaf Y.sheaf)).Submodule :=
  Sheaf.idealKernel (J := Opens.grothendieckTopology Y)
    (⟨f.c⟩ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj X.sheaf)

/-- A section lies in the kernel of `f` exactly when `f` sends it to zero. -/
theorem Hom.mem_ker_sections_iff (f : X ⟶ Y) {U : Opens Y} {s : Y.presheaf.obj (op U)} :
    s ∈ f.ker.sections (op U) ↔ f.c.app (op U) s = 0 := by
  rw [mem_sections (N := f.ker), ker, Sheaf.idealKernel_obj (J := Opens.grothendieckTopology Y)]
  exact RingHom.mem_ker

/-- The sections of the kernel of `f` over `U` form the kernel of the ring map `f.c.app U`.
This is the simp normal form of `mem_ker_sections_iff`, matching `Sheaf.idealKernel_obj`. -/
@[simp]
theorem Hom.ker_toSubmodule_obj (f : X ⟶ Y) (U : (Opens Y)ᵒᵖ) :
    f.ker.toSubmodule.obj U = RingHom.ker (f.c.app U).hom :=
  Sheaf.idealKernel_obj (J := Opens.grothendieckTopology Y) _ U

/-- The kernel of an isomorphism is zero. -/
@[simp]
theorem Hom.ker_eq_bot_of_isIso (f : X ⟶ Y) [IsIso f] : f.ker = ⊥ := by
  let F := forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace
  let φ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj X.sheaf := ⟨f.c⟩
  -- the sheaf map of an isomorphism of presheafed spaces is an isomorphism, and the underlying
  -- presheaf map of `φ` is that sheaf map `(F.map f).c`
  have : IsIso ((sheafToPresheaf _ _).map φ) := PresheafedSpace.c_isIso_of_iso (F.map f)
  have : IsIso φ := isIso_of_fully_faithful (sheafToPresheaf _ _) φ
  exact Sheaf.idealKernel_eq_bot_of_isIso (J := Opens.grothendieckTopology Y) φ

/-- Precomposition can only enlarge the kernel. -/
theorem Hom.le_ker_comp {Z : LocallyRingedSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    g.ker ≤ (f ≫ g).ker :=
  (le_iff_sections (R := Z.sheaf) (N₁ := g.ker)).mpr fun _ _ hs ↦ by
    rw [Hom.mem_ker_sections_iff, comp_c_app]
    exact (congrArg (f.c.app _) (g.mem_ker_sections_iff.mp hs)).trans (map_zero _)

/-! ### Stalks -/

/-- The stalk at `f x` of the kernel of `f : X ⟶ Y` is contained in the kernel of the map of local
rings `O_{Y,f(x)} ⟶ O_{X,x}`. -/
theorem Hom.stalkIdeal_ker_le (f : X ⟶ Y) (x : X) :
    f.ker.stalkIdeal (R := Y.sheaf) (f.base x) ≤ RingHom.ker (f.stalkMap x).hom := by
  intro a ha
  obtain ⟨U, hxU, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
  exact (stalkMap_germ_apply f U x hxU s).trans
    ((f.mem_ker_sections_iff.mp hs).symm ▸ map_zero _)

/-- **Stalks of a kernel.** If the topology of `X` is induced along `f : X ⟶ Y`, then the stalk of
the kernel of `f` at a point `f x` is the kernel of the map of local rings
`O_{Y,f(x)} ⟶ O_{X,x}`. -/
theorem stalkIdeal_ker {f : X ⟶ Y} (hf : Topology.IsInducing f.base) (x : X) :
    f.ker.stalkIdeal (R := Y.sheaf) (f.base x) = RingHom.ker (f.stalkMap x).hom := by
  refine le_antisymm (f.stalkIdeal_ker_le x) fun a ha ↦ ?_
  obtain ⟨U, hxU, s, rfl⟩ := Y.presheaf.exists_germ_eq a
  have hgerm := (stalkMap_germ_apply f U x hxU s).symm.trans ha
  -- the image of `s` vanishes on a neighbourhood of `x`, which contains the preimage of some `V`
  obtain ⟨W, hxW, i, j, h⟩ := TopCat.Presheaf.germ_eq X.presheaf
    (U := (Opens.map f.base).obj U) (V := (Opens.map f.base).obj U) x hxU hxU _ 0
    (hgerm.trans (map_zero _).symm)
  obtain ⟨V, hV, hVW⟩ := hf.isOpen_iff.mp W.isOpen
  let V' : Opens Y := U ⊓ ⟨V, hV⟩
  have hxV : f.base x ∈ V' := ⟨hxU, hVW.symm.subset hxW⟩
  have hV'W : (Opens.map f.base).obj V' ≤ W := fun y hy ↦ hVW.subset hy.2
  have hs : Y.presheaf.map (homOfLE (inf_le_left : V' ≤ U)).op s ∈ f.ker.sections (op V') := by
    rw [Hom.mem_ker_sections_iff, f.c.naturality_apply]
    have := congrArg (X.presheaf.map (homOfLE hV'W).op) h
    rw [map_zero, map_zero, ← CommRingCat.comp_apply, ← Functor.map_comp] at this
    exact this
  rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (inf_le_left : V' ≤ U)) _ hxV]
  exact germ_mem_stalkIdeal (R := Y.sheaf) hs hxV

/-- The kernel of `f : X ⟶ Y` is the unit ideal at the points outside the closure of the image
of `f`. -/
theorem Hom.stalkIdeal_ker_eq_top (f : X ⟶ Y) {y : Y} (hy : y ∉ closure (Set.range f.base)) :
    f.ker.stalkIdeal (R := Y.sheaf) y = ⊤ := by
  let U : Opens Y := ⟨(closure (Set.range f.base))ᶜ, isClosed_closure.isOpen_compl⟩
  have hU : (Opens.map f.base).obj U = ⊥ :=
    Opens.ext (Set.eq_empty_of_forall_notMem fun z hz ↦ hz (subset_closure ⟨z, rfl⟩))
  -- the sections of `O_X` over the empty open `f⁻¹ U` form the zero ring
  have : Subsingleton (X.presheaf.obj (op ((Opens.map f.base).obj U))) :=
    CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hU)
  have h1 : (1 : Y.presheaf.obj (op U)) ∈ f.ker.sections (op U) :=
    f.mem_ker_sections_iff.mpr (this.elim _ _)
  exact (Ideal.eq_top_iff_one _).mpr <|
    map_one (Y.presheaf.germ U y hy).hom ▸ germ_mem_stalkIdeal (R := Y.sheaf) h1 hy

/-! ### Extension along a morphism -/

/-- The extension of the stalks of an ideal sheaf along a composite is the composite of the
extensions. -/
theorem map_stalkMap_comp (𝒥 : (SheafOfModules.unit (ringCatSheaf Y.sheaf)).Submodule)
    (p : X' ⟶ X) (f : X ⟶ Y) (x : X') :
    (𝒥.stalkIdeal (R := Y.sheaf) ((p ≫ f).base x)).map ((p ≫ f).stalkMap x).hom =
      ((𝒥.stalkIdeal (R := Y.sheaf) (f.base (p.base x))).map (f.stalkMap (p.base x)).hom).map
        (p.stalkMap x).hom := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, stalkMap_comp]
  -- The two sides differ in the point `(p ≫ f).base x`, which is `f.base (p.base x)` by definition
  -- of the composition of morphisms of locally ringed spaces.
  rfl

variable {p : X' ⟶ X} {f : X ⟶ Y} {f' : X' ⟶ Y'} {q : Y' ⟶ Y}

/-- In a commutative square, the extension of the stalks of an ideal sheaf does not depend on the
way around the square. -/
theorem map_stalkMap_eq_of_comp_eq (𝒥 : (SheafOfModules.unit (ringCatSheaf Y.sheaf)).Submodule)
    (h : p ≫ f = f' ≫ q) (x : X') :
    ((𝒥.stalkIdeal (R := Y.sheaf) (f.base (p.base x))).map (f.stalkMap (p.base x)).hom).map
        (p.stalkMap x).hom =
      ((𝒥.stalkIdeal (R := Y.sheaf) (q.base (f'.base x))).map (q.stalkMap (f'.base x)).hom).map
        (f'.stalkMap x).hom := by
  rw [← map_stalkMap_comp, ← map_stalkMap_comp, h]

/-- In a commutative square, the kernel of the base change `f'` contains the pullback of the kernel
of `f`, on stalks. -/
theorem map_stalkIdeal_ker_le (h : p ≫ f = f' ≫ q) (y : Y') :
    (f.ker.stalkIdeal (R := Y.sheaf) (q.base y)).map (q.stalkMap y).hom ≤
      f'.ker.stalkIdeal (R := Y'.sheaf) y := by
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
  obtain ⟨U, hyU, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
  have hs' : (p ≫ f).c.app (op U) s = 0 := by
    rw [comp_c_app]
    exact (congrArg (p.c.app _) (f.mem_ker_sections_iff.mp hs)).trans (map_zero _)
  have hq : q.c.app (op U) s ∈ f'.ker.sections (op ((Opens.map q.base).obj U)) := by
    refine f'.mem_ker_sections_iff.mpr ?_
    rw [h, comp_c_app] at hs'
    exact hs'
  exact Ideal.mem_comap.mpr ((stalkMap_germ_apply q U y hyU s).symm ▸
    germ_mem_stalkIdeal (R := Y'.sheaf) hq hyU)

/-- **The kernel of the restriction to an open subspace.** If `q : Y' ⟶ Y` is an open immersion and
`X'` is the part of `X` over the image of `q`, then the kernel of `f' : X' ⟶ Y'` is the pullback of
the kernel of `f`, on stalks. -/
theorem map_stalkIdeal_ker_of_isOpenImmersion [IsOpenImmersion p] [IsOpenImmersion q]
    (h : p ≫ f = f' ≫ q) (hr : f.base ⁻¹' Set.range q.base ⊆ Set.range p.base) (y : Y') :
    (f.ker.stalkIdeal (R := Y.sheaf) (q.base y)).map (q.stalkMap y).hom =
      f'.ker.stalkIdeal (R := Y'.sheaf) y := by
  refine (map_stalkIdeal_ker_le h y).antisymm fun a ha ↦ ?_
  obtain ⟨U, hyU, s, hs, rfl⟩ := mem_stalkIdeal_iff.mp ha
  -- The germ of `s` is the pullback of the germ of a section `t` of `O_Y` over `V`.
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (q.stalkMap y)).2
    (Y'.presheaf.germ U y hyU s)
  obtain ⟨V, hyV, t, rfl⟩ := Y.presheaf.exists_germ_eq b
  obtain ⟨W, hyW, i, j, hW⟩ := TopCat.Presheaf.germ_eq Y'.presheaf
    (U := (Opens.map q.base).obj V) y hyV hyU _ s ((stalkMap_germ_apply q V y hyV t).symm.trans hb)
  -- The pullback of `t` agrees with `s` on `W`; restrict `t` to the image `V'` of `W`.
  have hq : Topology.IsOpenEmbedding q.base :=
    PresheafedSpace.IsOpenImmersion.base_open (f := q.toHom)
  let V' : Opens Y := ⟨q.base '' W, hq.isOpenMap _ W.isOpen⟩
  have hV'V : V' ≤ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact i.le hw
  have hV'W : (Opens.map q.base).obj V' ≤ W := by
    rintro w ⟨w', hw', hww'⟩
    exact hq.injective hww' ▸ hw'
  let u : Y.presheaf.obj (op V') := Y.presheaf.map (homOfLE hV'V).op t
  have hu : q.c.app (op V') u ∈ f'.ker.sections (op ((Opens.map q.base).obj V')) := by
    have h₁ : q.c.app (op V') u =
        Y'.presheaf.map ((homOfLE hV'W).op) (Y'.presheaf.map i.op (q.c.app (op V) t)) :=
      -- both sides restrict `q.c.app (op V) t` from `q⁻¹ V` to `q⁻¹ V'`
      (q.c.naturality_apply (homOfLE hV'V).op t).trans
        (ConcreteCategory.congr_hom (Y'.presheaf.map_comp i.op (homOfLE hV'W).op) _)
    rw [h₁, hW, ← ConcreteCategory.comp_apply, ← Y'.presheaf.map_comp, ← op_comp]
    exact map_sections_le (R := Y'.sheaf) f'.ker _ (Ideal.mem_map_of_mem _ hs)
  have hu' : (p ≫ f).c.app (op V') u = 0 := by
    rw [h, comp_c_app]
    exact f'.mem_ker_sections_iff.mp hu
  -- So `f` kills `u`, as is seen on germs at the points of `X` over `V'`: they come from `X'`.
  have hker : u ∈ f.ker.sections (op V') := by
    refine f.mem_ker_sections_iff.mpr (TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x hx ↦ ?_)
    obtain ⟨x, rfl⟩ := hr (Set.image_subset_range _ _ hx)
    refine (ConcreteCategory.bijective_of_isIso (p.stalkMap x)).1 ?_
    refine (stalkMap_germ_apply p _ x hx _).trans ?_
    rw [map_zero, map_zero]
    rw [comp_c_app] at hu'
    exact (congrArg _ hu').trans (map_zero _)
  refine Eq.subst (motive := (· ∈ _)) hb (Ideal.mem_map_of_mem _ ?_)
  have hyV' : q.base y ∈ V' := ⟨y, hyW, rfl⟩
  rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hV'V) _ hyV']
  exact germ_mem_stalkIdeal (R := Y.sheaf) hker hyV'

end AlgebraicGeometry.LocallyRingedSpace

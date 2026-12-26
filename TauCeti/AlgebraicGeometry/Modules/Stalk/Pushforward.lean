/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.Length
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# Stalks of the direct image of a module

Let `f : X ⟶ Y` be a morphism of schemes and `M` an `𝒪_X`-module. The stalk of the direct image
`f_* M` at `f x` maps to the stalk `M_x` by sending the germ at `f x` of a section over `V` to its
germ at `x` as a section of `M` over `f⁻¹ V`. This map is semilinear along the map of local rings
`f^# : 𝒪_{Y,f x} ⟶ 𝒪_{X,x}`
(`AlgebraicGeometry.Scheme.Modules.stalkPushforwardₛₗ`), and it is bijective when `f` is a
topological embedding, for then the preimages of the neighbourhoods of `f x` are cofinal among the
neighbourhoods of `x`.

For a preimmersion, such as a closed or an open immersion, `f^#` is moreover surjective on
stalks, so a bijective semilinear map along it identifies the submodule lattices: the stalk of
`f_* M` at `f x` has the same length over `𝒪_{Y,f x}` as `M_x` has over `𝒪_{X,x}`
(`AlgebraicGeometry.Scheme.Modules.length_stalk_pushforward`). For the same reason a morphism
`f_* M ⟶ f_* N` is linear over `𝒪_X`, not only over `𝒪_Y`, so it is the direct image of a morphism
`M ⟶ N` (`AlgebraicGeometry.Scheme.Hom.full_pushforward_of_isPreimmersion`).

At a point outside the closure of the image of `f` the stalk of `f_* M` is zero.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.stalkPushforwardₛₗ`: the map `(f_* M)_{f x} → M_x`,
  semilinear along `f^#`.
* `AlgebraicGeometry.Scheme.Modules.stalkPushforwardₛₗ_bijective`: it is bijective when `f` is
  an embedding.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_stalk_pushforward_of_notMem_closure_range`: the
  stalk of `f_* M` is zero outside the closure of the image of `f`.
* `AlgebraicGeometry.Scheme.Modules.length_stalk_pushforward`: along a preimmersion, the
  stalks of `f_* M` and `M` have the same length.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_stalk_pushforward`: the stalks of `f_* M` vanish
  outside the closure of the image of `f`.
* `AlgebraicGeometry.Scheme.Hom.full_pushforward_of_isPreimmersion`: direct image along a
  preimmersion is full.
-/

public section

open CategoryTheory TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) (x : X)

/-- Mathlib's map `(f_* M)_{f x} ⟶ M_x` of abelian stalks sends the germ at `f x` of a section of
`f_* M` over `V` to the germ at `x` of the same section of `M` over `f⁻¹ V`. -/
private theorem stalkPushforward_hom_germ (V : Y.Opens) (hx : f x ∈ V) (s : Γ(M, f ⁻¹ᵁ V)) :
    (M.presheaf.stalkPushforward Ab f.base x).hom
        (((pushforward f).obj M).presheaf.germ V (f x) hx s) =
      M.presheaf.germ (f ⁻¹ᵁ V) x hx s :=
  congrArg (fun g ↦ (ConcreteCategory.hom g) s)
    (TopCat.Presheaf.stalkPushforward_germ Ab f.base M.presheaf V x hx)

/-- The stalk of the direct image `f_* M` at `f x` maps to the stalk `M_x`, semilinearly along
the map of local rings `f^# : 𝒪_{Y,f x} ⟶ 𝒪_{X,x}`. On abelian groups this is Mathlib's
`TopCat.Presheaf.stalkPushforward`, which sends the germ at `f x` of a section over `V` to its germ
at `x` as a section over `f⁻¹ V`. -/
def stalkPushforwardₛₗ :
    ((pushforward f).obj M).presheaf.stalk (f x) →ₛₗ[(f.stalkMap x).hom] M.presheaf.stalk x where
  toFun := (M.presheaf.stalkPushforward Ab f.base x).hom
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨V, hxV, s, rfl⟩ := ((pushforward f).obj M).presheaf.exists_germ_eq m
    obtain ⟨W, hW, hxW, a, rfl⟩ := Y.presheaf.exists_le_germ_eq r hxV
    rw [← ((pushforward f).obj M).presheaf.germ_res_apply (homOfLE hW) (f x) hxW s,
      ← germ_smul]
    generalize ((pushforward f).obj M).presheaf.map (homOfLE hW).op s = t
    -- On `f⁻¹ W`, a function `a` on `W` acts on the sections of `f_* M` through `f^# a`; the
    -- `id` presents `t` as a section of `M`, where that action is `germ_smul` of `M`.
    refine (stalkPushforward_hom_germ f M x W hxW (f.app W a • @id Γ(M, f ⁻¹ᵁ W) t)).trans ?_
    refine (germ_smul M x (f ⁻¹ᵁ W) hxW _ _).trans ?_
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact congrArg _ (stalkPushforward_hom_germ f M x W hxW t).symm

/-- The map `stalkPushforwardₛₗ` sends the germ at `f x` of a section of `f_* M` over `V` to the
germ at `x` of the same section of `M` over `f⁻¹ V`. It is not a `simp` lemma: the type of `s`
is not in `simp` normal form as a section of `f_* M`. -/
theorem stalkPushforwardₛₗ_germ (V : Y.Opens) (hx : f x ∈ V) (s : Γ(M, f ⁻¹ᵁ V)) :
    stalkPushforwardₛₗ f M x (((pushforward f).obj M).presheaf.germ V (f x) hx s) =
      M.presheaf.germ (f ⁻¹ᵁ V) x hx s :=
  stalkPushforward_hom_germ f M x V hx s

/-- Along a morphism that is a topological embedding, the map `(f_* M)_{f x} → M_x` is
bijective: the preimages of the neighbourhoods of `f x` are cofinal among those of `x`. -/
theorem stalkPushforwardₛₗ_bijective (hf : Topology.IsInducing f.base) :
    Function.Bijective (stalkPushforwardₛₗ f M x) := by
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab hf M.presheaf x
  exact ConcreteCategory.bijective_of_isIso (M.presheaf.stalkPushforward Ab f.base x)

omit x in
/-- The stalk of a direct image `f_* M` is zero at a point outside the closure of the image of
`f`. -/
theorem subsingleton_stalk_pushforward_of_notMem_closure_range {y : Y}
    (hy : y ∉ closure (Set.range f)) :
    Subsingleton (((pushforward f).obj M).presheaf.stalk y) :=
  -- the sheaf of abelian groups underlying `f_* M` is by definition the direct image of that
  -- underlying `M`
  AddCommGrpCat.subsingleton_of_isZero
    (TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range f.base
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).obj M) hy)

/-- **Lengths of stalks along a preimmersion.** For a preimmersion `f : X ⟶ Y`, for instance a
closed or an open immersion, and an `𝒪_X`-module `M`, the stalk of `f_* M` at `f x` has the same
length over `𝒪_{Y,f x}` as `M_x` has over `𝒪_{X,x}`. -/
theorem length_stalk_pushforward [IsPreimmersion f] :
    Module.length (Y.presheaf.stalk (f x)) (((pushforward f).obj M).presheaf.stalk (f x)) =
      Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have : RingHomSurjective (f.stalkMap x).hom := ⟨f.stalkMap_surjective x⟩
  exact (stalkPushforwardₛₗ f M x).length_eq_of_bijective
    (stalkPushforwardₛₗ_bijective f M x f.isEmbedding.isInducing)

/-- The stalk of the direct image `f_* M` vanishes outside the closure of the image of `f`. -/
theorem subsingleton_stalk_pushforward {y : Y} (hy : y ∉ closure (Set.range f)) :
    Subsingleton (((pushforward f).obj M).presheaf.stalk y) :=
  -- The abelian sheaf underlying the direct image of a module is, by definition, the direct image
  -- of the underlying abelian sheaf.
  AddCommGrpCat.isZero_iff_subsingleton.1 <|
    TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range f.base
      ((SheafOfModules.toSheaf _).obj M) hy

section Full

variable {f} {M N : X.Modules} (c : (pushforward f).obj M ⟶ (pushforward f).obj N)

/-- The action on sections over `f⁻¹ V` of a morphism `c : f_* M ⟶ f_* N`. -/
private def preimageApp (V : Y.Opens) : Γ(M, f ⁻¹ᵁ V) ⟶ Γ(N, f ⁻¹ᵁ V) := c.app V

/-- The maps `preimageApp c V` commute with all restrictions between the opens `f⁻¹ V`, also with
those that do not come from an inclusion of opens of `Y`. -/
private theorem map_comp_preimageApp {V V' : Y.Opens} (i : f ⁻¹ᵁ V' ⟶ f ⁻¹ᵁ V) :
    M.presheaf.map i.op ≫ preimageApp c V' = preimageApp c V ≫ N.presheaf.map i.op := by
  let j : f ⁻¹ᵁ (V ⊓ V') ⟶ f ⁻¹ᵁ V' := (Opens.map f.base).map (homOfLE inf_le_right)
  let j' : f ⁻¹ᵁ (V ⊓ V') ⟶ f ⁻¹ᵁ V := (Opens.map f.base).map (homOfLE inf_le_left)
  have hj : j = eqToHom (show f ⁻¹ᵁ (V ⊓ V') = f ⁻¹ᵁ V' from inf_eq_right.mpr i.le) :=
    Subsingleton.elim _ _
  have : IsIso j := hj ▸ inferInstance
  have h₁ : M.presheaf.map j.op ≫ preimageApp c (V ⊓ V') =
      preimageApp c V' ≫ N.presheaf.map j.op :=
    c.mapPresheaf.naturality (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op
  have h₂ : M.presheaf.map j'.op ≫ preimageApp c (V ⊓ V') =
      preimageApp c V ≫ N.presheaf.map j'.op :=
    c.mapPresheaf.naturality (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op
  have hij : i.op ≫ j.op = j'.op := Subsingleton.elim _ _
  rw [← cancel_mono (N.presheaf.map j.op), Category.assoc, Category.assoc, ← Functor.map_comp,
    hij, ← h₂, ← hij, Functor.map_comp, Category.assoc, h₁]

/-- Along a preimmersion `f`, the maps `preimageApp c V` are linear over the functions on `f⁻¹ V`,
not only over those on `V`: this holds on stalks, where `f^#` is surjective. -/
private theorem preimageApp_smul [IsPreimmersion f] (V : Y.Opens) (r : Γ(X, f ⁻¹ᵁ V))
    (m : Γ(M, f ⁻¹ᵁ V)) : preimageApp c V (r • m) = r • preimageApp c V m := by
  refine TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ _ _ _ fun x hx ↦ ?_
  -- The germ at `f x` of a section over `f⁻¹ V`, as an element of the stalk of the direct image.
  let γ (m : Γ(M, f ⁻¹ᵁ V)) : ((pushforward f).obj M).presheaf.stalk (f x) :=
    ((pushforward f).obj M).presheaf.germ V (f x) hx m
  have hγ (m : Γ(M, f ⁻¹ᵁ V)) :
      stalkPushforwardₛₗ f M x (γ m) = M.presheaf.germ (f ⁻¹ᵁ V) x hx m :=
    stalkPushforwardₛₗ_germ f M x V hx m
  have hc (m : Γ(M, f ⁻¹ᵁ V)) : stalkPushforwardₛₗ f N x (c.stalkₗ (f x) (γ m)) =
      N.presheaf.germ (f ⁻¹ᵁ V) x hx (preimageApp c V m) :=
    (congrArg _ (c.stalkₗ_germ V (f x) hx m)).trans
      (stalkPushforwardₛₗ_germ f N x V hx (preimageApp c V m))
  obtain ⟨s, hs⟩ := f.stalkMap_surjective x (X.presheaf.germ (f ⁻¹ᵁ V) x hx r)
  have hm : γ (r • m) = s • γ m := by
    apply (stalkPushforwardₛₗ_bijective f M x f.isEmbedding.isInducing).1
    rw [LinearMap.map_smulₛₗ, hγ, hγ, germ_smul]
    exact congrArg (· • _) hs.symm
  refine (hc _).symm.trans (Eq.trans ?_ (N.germ_smul x _ hx r _).symm)
  rw [hm, LinearMap.map_smul, LinearMap.map_smulₛₗ, hc]
  exact congrArg (· • _) hs

/-- Direct image of module sheaves along a preimmersion is full. With
`AlgebraicGeometry.Scheme.Hom.faithful_pushforward_of_isPreimmersion` it is fully faithful. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.full_pushforward_of_isPreimmersion (f : X ⟶ Y)
    [IsPreimmersion f] : (pushforward f).Full where
  map_surjective {M N} c := by
    let hf := f.isEmbedding.isInducing
    -- Every open `U` of `X` is `f⁻¹ V` for the open `V = hf.functorObj U` of `Y`.
    let e (U : X.Opens) : f ⁻¹ᵁ hf.functorObj U ⟶ U := homOfLE (hf.map_functorObj U).le
    let e' (U : X.Opens) : U ⟶ f ⁻¹ᵁ hf.functorObj U := homOfLE (hf.map_functorObj U).ge
    let d : M.presheaf ⟶ N.presheaf :=
      { app U := M.presheaf.map (e U.unop).op ≫ preimageApp c _ ≫ N.presheaf.map (e' U.unop).op
        naturality U U' i := by
          let i' := e U'.unop ≫ i.unop ≫ e' U.unop
          have h₁ : i ≫ (e U'.unop).op = (e U.unop).op ≫ i'.op := Subsingleton.elim _ _
          have h₂ : i'.op ≫ (e' U'.unop).op = (e' U.unop).op ≫ i := Subsingleton.elim _ _
          rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc,
            reassoc_of% map_comp_preimageApp c i', ← Functor.map_comp, h₂, Functor.map_comp,
            Category.assoc, Category.assoc] }
    have hd (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) :
        d.app (.op U) (r • m) = r • d.app (.op U) m := by
      have hr : X.presheaf.map (e' U).op (X.presheaf.map (e U).op r) = r := by
        rw [← Functor.map_comp_apply, Subsingleton.elim ((e U).op ≫ (e' U).op) (𝟙 _),
          Functor.map_id_apply]
      simp only [d, ConcreteCategory.comp_apply, M.map_smul, preimageApp_smul, N.map_smul, hr]
    refine ⟨⟨PresheafOfModules.homMk d fun U ↦ hd U.unop⟩, ?_⟩
    · -- Over `V`, the direct image of `d` is `d` over `f⁻¹ V`, and `c` is `preimageApp c V`.
      ext V : 1
      have h : (e (f ⁻¹ᵁ V)).op ≫ (e' (f ⁻¹ᵁ V)).op = 𝟙 _ := Subsingleton.elim _ _
      change M.presheaf.map (e _).op ≫ preimageApp c _ ≫ N.presheaf.map (e' _).op =
        preimageApp c V
      rw [reassoc_of% map_comp_preimageApp c (e (f ⁻¹ᵁ V)), ← Functor.map_comp, h,
        CategoryTheory.Functor.map_id, Category.comp_id]

end Full

end AlgebraicGeometry.Scheme.Modules

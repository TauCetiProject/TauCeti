/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.ClosedEmbedding
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.RingTheory.Length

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

/-! Mathlib defines `Scheme.Modules.pushforward f` as
`SheafOfModules.pushforward f.toRingCatSheafHom`. Below, the results of `TauCeti.SheafOfModules` on
that functor are applied to `Scheme.Modules.pushforward f` through this definitional equality. -/

/-- The stalk of the direct image `f_* M` at `f x` maps to the stalk `M_x`, semilinearly along
the map of local rings `f^# : 𝒪_{Y,f x} ⟶ 𝒪_{X,x}`. On abelian groups this is Mathlib's
`TopCat.Presheaf.stalkPushforward`, which sends the germ at `f x` of a section over `V` to its germ
at `x` as a section over `f⁻¹ V`. -/
def stalkPushforwardₛₗ :
    ((pushforward f).obj M).presheaf.stalk (f x) →ₛₗ[(f.stalkMap x).hom] M.presheaf.stalk x where
  toFun := (M.presheaf.stalkPushforward Ab f.base x).hom
  map_add' := map_add _
  map_smul' r m := by
    have h := (TauCeti.SheafOfModules.stalkPushforwardₛₗ f.toRingCatSheafHom M x).map_smulₛₗ r m
    have hcoe := congrFun (TauCeti.SheafOfModules.coe_stalkPushforwardₛₗ f.toRingCatSheafHom M x)
    exact (hcoe _).symm.trans (h.trans (congrArg₂ (· • ·)
      congr(($(f.ringStalkMap_toRingCatSheafHom x)).hom r) (hcoe m)))

/-- The map `stalkPushforwardₛₗ` sends the germ at `f x` of a section of `f_* M` over `V` to the
germ at `x` of the same section of `M` over `f⁻¹ V`. It is not a `simp` lemma: the type of `s`
is not in `simp` normal form as a section of `f_* M`. -/
theorem stalkPushforwardₛₗ_germ (V : Y.Opens) (hx : f x ∈ V) (s : Γ(M, f ⁻¹ᵁ V)) :
    stalkPushforwardₛₗ f M x (((pushforward f).obj M).presheaf.germ V (f x) hx s) =
      M.presheaf.germ (f ⁻¹ᵁ V) x hx s :=
  (congrFun (TauCeti.SheafOfModules.coe_stalkPushforwardₛₗ f.toRingCatSheafHom M x) _).symm.trans
    (TauCeti.SheafOfModules.stalkPushforwardₛₗ_germ f.toRingCatSheafHom M x V hx s)

/-- Along a morphism that is a topological embedding, the map `(f_* M)_{f x} → M_x` is
bijective: the preimages of the neighbourhoods of `f x` are cofinal among those of `x`. -/
theorem stalkPushforwardₛₗ_bijective (hf : Topology.IsInducing f.base) :
    Function.Bijective (stalkPushforwardₛₗ f M x) :=
  (congrArg Function.Bijective
    (TauCeti.SheafOfModules.coe_stalkPushforwardₛₗ f.toRingCatSheafHom M x)).mp
      (TauCeti.SheafOfModules.stalkPushforwardₛₗ_bijective f.toRingCatSheafHom M x hf)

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
  TauCeti.SheafOfModules.subsingleton_stalk_pushforward f.toRingCatSheafHom M hy

/-- Direct image of module sheaves along a preimmersion is full. With
`AlgebraicGeometry.Scheme.Hom.faithful_pushforward_of_isPreimmersion` it is fully faithful. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.full_pushforward_of_isPreimmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsPreimmersion f] : (pushforward f).Full :=
  (TauCeti.SheafOfModules.fullyFaithfulPushforward f.toRingCatSheafHom f.isEmbedding.isInducing
    fun x ↦ by
      rw [f.ringStalkMap_toRingCatSheafHom]
      exact f.stalkMap_surjective x).full

end AlgebraicGeometry.Scheme.Modules

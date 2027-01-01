/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.JacobsonSpace
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Topology.Sheaves.Stalks.ClosedPoints

/-!
# Pullback along a flat morphism of ringed spaces is exact

Let `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` be a morphism of ringed spaces whose stalk maps
`𝒪_{X,f(y)} → 𝒪_{Y,y}` are flat. Then pullback of sheaves of modules `f^*` preserves
monomorphisms (`TauCeti.SheafOfModules.preservesMonomorphisms_pullback_of_flat`). Being a left
adjoint, it also preserves finite colimits, so it preserves homology
(`TauCeti.SheafOfModules.preservesHomology_pullback_of_flat`) and finite limits
(`TauCeti.SheafOfModules.preservesFiniteLimits_pullback_of_flat`): `f^*` is exact. No hypothesis
is made on the sheaves of modules; in particular they need not be quasi-coherent, which matters for
injective resolutions.

Injectivity of a morphism of sheaves of modules can be checked on stalks
(`SheafOfModules.mono_iff_forall_injective_stalkMapCommRing`), and the stalk of `f^* G` at `y` is
`𝒪_{Y,y} ⊗_{𝒪_{X,f(y)}} G_{f(y)}`, naturally in `G`
(`TauCeti.SheafOfModules.pullbackStalkEquiv_naturality`). So the stalk map of `f^* g` at `y` is
injective exactly when the base change of the stalk map of `g` at `f y` is
(`TauCeti.SheafOfModules.injective_stalkMapCommRing_pullback_map_iff`), which holds along a flat
ring map when the stalk map of `g` is injective.

The same comparison of stalks shows that pullback along an arbitrary morphism of ringed spaces
preserves a short exact sequence `0 → G₁ → G₂ → G₃ → 0` of `𝒪_X`-modules whose last term `G₃` has
flat stalks at the points `f y` (`TauCeti.SheafOfModules.shortExact_map_pullback_of_flat_X₃`), for
instance a finite locally free `G₃`. Here the stalk maps of `(f, φ)` need not be flat. The sequence
of stalks at `f y` is short exact, and tensoring it with `𝒪_{Y,y}` keeps the first map injective
because `G₃` has a flat stalk there (`LinearMap.lTensor_injective_of_exact_of_flat`). Without
flatness of `G₃` this fails: pulling back `0 → 𝒪 → 𝒪 → 𝒪/(t) → 0`, the first map multiplication by
`t` on the affine line over a field, to the origin gives the zero map on the fibre.

If the stalk maps of a family of morphisms to `X` are faithfully flat at points mapping onto `X`,
then the pullbacks are jointly faithful
(`TauCeti.SheafOfModules.jointlyFaithful_pullback_of_faithfullyFlat`): the maps `m ↦ 1 ⊗ m` from the
stalks of a module to those of its pullbacks are injective. On a Jacobson space `X` it is enough
that the closed points are covered
(`TauCeti.SheafOfModules.jointlyFaithful_pullback_of_faithfullyFlat_closedPoints`), since sections
of a sheaf are determined by their germs at closed points. At a point with faithfully flat stalk map
the stalk of the pullback vanishes exactly when that of the module does
(`TauCeti.SheafOfModules.subsingleton_stalk_pullback_iff_of_faithfullyFlat`).

## References

* The Stacks Project, *Sheaves of Modules*, the section on flat morphisms of ringed spaces.
* The Stacks Project, *Commutative Algebra*, Tag 00HL: tensoring keeps a short exact sequence of
  modules with flat last term short exact.
* The Stacks Project, *Commutative Algebra*, Tag 05CK: a faithfully flat ring map `R → S` is
  universally injective, so `M → S ⊗ M` is injective for every `R`-module `M`.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits (PreservesFiniteLimits)
open SheafOfModules (pullback mono_iff_forall_injective_stalkMapCommRing)

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- **Flat pullback preserves monomorphisms.** If every stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` of a
morphism of ringed spaces `(f, φ)` is flat, then pullback of sheaves of modules along `(f, φ)`
preserves monomorphisms. -/
theorem preservesMonomorphisms_pullback_of_flat (hφ : ∀ y, (ringStalkMap φ y).hom.Flat) :
    (pullback φ).PreservesMonomorphisms where
  preserves {G G'} g hg := by
    rw [mono_iff_forall_injective_stalkMapCommRing] at hg ⊢
    intro y
    let := stalkAlgebra φ y
    -- Flatness of a ring map is flatness of the algebra it defines.
    have : Module.Flat _ _ := hφ y
    rw [injective_stalkMapCommRing_pullback_map_iff, LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (hg (f y))

/-- **Flat pullback is exact.** If every stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` of a morphism of
ringed spaces `(f, φ)` is flat, then pullback of sheaves of modules along `(f, φ)` preserves
homology. -/
theorem preservesHomology_pullback_of_flat (hφ : ∀ y, (ringStalkMap φ y).hom.Flat) :
    (pullback φ).PreservesHomology :=
  have := preservesMonomorphisms_pullback_of_flat φ hφ
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- If every stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` of a morphism of ringed spaces `(f, φ)` is flat,
then pullback of sheaves of modules along `(f, φ)` preserves finite limits. -/
theorem preservesFiniteLimits_pullback_of_flat (hφ : ∀ y, (ringStalkMap φ y).hom.Flat) :
    PreservesFiniteLimits (pullback φ) :=
  have := preservesHomology_pullback_of_flat φ hφ
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- **Pullback of a short exact sequence with flat last term.** Let `0 → G₁ → G₂ → G₃ → 0` be a
short exact sequence of `𝒪_X`-modules such that the stalk of `G₃` at `f y` is flat over
`𝒪_{X,f(y)}` for every `y`, for instance with `G₃` finite locally free. Then its pullback
`0 → f^* G₁ → f^* G₂ → f^* G₃ → 0` along the morphism of ringed spaces `(f, φ)` is short exact. -/
theorem shortExact_map_pullback_of_flat_X₃
    {S : ShortComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X))} (hS : S.ShortExact)
    (h : ∀ y, Module.Flat ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))
      ↑(TopCat.Presheaf.stalk S.X₃.val.presheaf (f y))) :
    (S.map (pullback φ)).ShortExact := by
  have := hS.epi_g
  -- Pullback is right exact, being a left adjoint; it remains to see that `f^* G₁ → f^* G₂` is
  -- injective, which is checked on stalks.
  refine .mk' (hS.exact.map_of_epi_of_preservesCokernel _ inferInstance inferInstance) ?_
    ((pullback φ).map_epi S.g)
  rw [ShortComplex.map_f, mono_iff_forall_injective_stalkMapCommRing]
  intro y
  let := stalkAlgebra φ y
  rw [injective_stalkMapCommRing_pullback_map_iff, LinearMap.baseChange_eq_lTensor]
  -- `h y` is flatness for the module structure `SheafOfModules.stalkModule`. The stalk maps use
  -- that of the stalks of the underlying presheaves of modules, which is the same by definition.
  -- Instance search does not identify the two, so `h y` is passed explicitly.
  exact @LinearMap.lTensor_injective_of_exact_of_flat _ _ _ _ _ _ _ _ _ _ _ (h y) _
    (SheafOfModules.stalkMapCommRing_surjective_of_epi S.g (f y)) _
    ((mono_iff_forall_injective_stalkMapCommRing S.f).1 hS.mono_f (f y))
    (SheafOfModules.exact_stalkMapCommRing_of_exact hS.exact (f y)) _ _ _

/-- If the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` is faithfully flat, then the canonical map from the
stalk of a sheaf of modules at `f y` to the stalk of its pullback at `y` is injective. -/
theorem toPullbackStalk_injective_of_faithfullyFlat (G : SheafOfModules.{u} (ringCatSheaf 𝒪X))
    (y : Y) (hφ : (ringStalkMap φ y).hom.FaithfullyFlat) :
    Function.Injective (toPullbackStalk φ G y) := by
  let := stalkAlgebra φ y
  let := pullbackStalkModule φ G y
  have := pullbackStalk_isScalarTower φ G y
  -- Faithful flatness of a ring map is faithful flatness of the algebra it defines.
  have : Module.FaithfullyFlat _ _ := hφ
  exact (LinearMap.injective_iff_tensorProduct_mk_injective
    (pullbackStalk_isBaseChange φ G y).liftBaseChange_injective).mpr
      (Module.FaithfullyFlat.tensorProduct_mk_injective _)

/-- If the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` is faithfully flat, then the stalk at `y` of the
pullback of a sheaf of modules vanishes if and only if its stalk at `f y` does. So along a morphism
with faithfully flat stalk maps, the support of `f^* G` is the preimage of the support of `G`. -/
theorem subsingleton_stalk_pullback_iff_of_faithfullyFlat
    (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) (y : Y)
    (hφ : (ringStalkMap φ y).hom.FaithfullyFlat) :
    Subsingleton ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) ↔
      Subsingleton ↑(TopCat.Presheaf.stalk G.val.presheaf (f y)) := by
  let := stalkAlgebra φ y
  let := pullbackStalkModule φ G y
  have := pullbackStalk_isScalarTower φ G y
  -- Faithful flatness of a ring map is faithful flatness of the algebra it defines.
  have : Module.FaithfullyFlat _ _ := hφ
  rw [← (pullbackStalk_isBaseChange φ G y).equiv.toEquiv.subsingleton_congr]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _

/-- If two morphisms of sheaves of modules on `X` have the same pullback to `Y`, then the germs of
the images of a section agree at the points `f y` at which the stalk map `𝒪_{X,f(y)} → 𝒪_{Y,y}` is
faithfully flat. -/
theorem germ_val_app_eq_of_pullback_map_eq {G G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    {g g' : G ⟶ G'} (h : (pullback φ).map g = (pullback φ).map g') {y : Y}
    (hφ : (ringStalkMap φ y).hom.FaithfullyFlat) {U : Opens X} (hy : f y ∈ U)
    (m : G.val.obj (op U)) :
    TopCat.Presheaf.germ G'.val.presheaf U (f y) hy (g.val.app (op U) m) =
      TopCat.Presheaf.germ G'.val.presheaf U (f y) hy (g'.val.app (op U) m) := by
  -- The two morphisms agree on the stalks at `f y`, since the stalk of `G'` there embeds in that of
  -- its pullback. Stalk maps send germs to germs.
  have hs (a : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
      PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val a =
        PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g'.val a := by
    apply toPullbackStalk_injective_of_faithfullyFlat φ G' y hφ
    rw [toPullbackStalk_naturality_apply, toPullbackStalk_naturality_apply, h]
  exact (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪X.obj) _ _ _ hy m).symm.trans
    ((hs _).trans (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪X.obj) _ _ _ hy m))

section JointlyFaithful

variable {ι : Type*} {Z : ι → TopCat.{u}}
  {𝒪Z : ∀ i, Sheaf (Opens.grothendieckTopology (Z i)) CommRingCat.{u}} {p : ∀ i, Z i ⟶ X}
  (ψ : ∀ i, ringCatSheaf 𝒪X ⟶
    ((Opens.map (p i)).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf (𝒪Z i)))

/-- **Faithfully flat pullbacks are jointly faithful.** Let `(p i, ψ i)` be a family of morphisms
of ringed spaces to `(X, 𝒪_X)` such that every point of `X` is the image of a point at which the
stalk map is faithfully flat. Then two morphisms of sheaves of modules on `X` are equal as soon as
their pullbacks are. -/
theorem jointlyFaithful_pullback_of_faithfullyFlat
    (hψ : ∀ x, ∃ i z, p i z = x ∧ (ringStalkMap (ψ i) z).hom.FaithfullyFlat) :
    JointlyFaithful fun i ↦ pullback (ψ i) where
  map_injective {G G'} g g' h := by
    -- Sections are determined by their germs.
    ext U m
    refine TopCat.Presheaf.section_ext ⟨G'.val.presheaf, G'.isSheaf⟩ U.unop _ _ fun x hx ↦ ?_
    obtain ⟨i, z, rfl, hz⟩ := hψ x
    exact germ_val_app_eq_of_pullback_map_eq (ψ i) (h i) hz hx m

/-- **On a Jacobson space, faithful flatness over the closed points suffices.** Let `(p i, ψ i)` be
a family of morphisms of ringed spaces to `(X, 𝒪_X)`, with `X` a Jacobson space, such that every
closed point of `X` is the image of a point at which the stalk map is faithfully flat. Then two
morphisms of sheaves of modules on `X` are equal as soon as their pullbacks are. The modules need
not be quasi-coherent. -/
theorem jointlyFaithful_pullback_of_faithfullyFlat_closedPoints [JacobsonSpace X]
    (hψ : ∀ x ∈ closedPoints X, ∃ i z, p i z = x ∧ (ringStalkMap (ψ i) z).hom.FaithfullyFlat) :
    JointlyFaithful fun i ↦ pullback (ψ i) where
  map_injective {G G'} g g' h := by
    ext U m
    refine TopCat.Presheaf.section_ext_closedPoints ⟨G'.val.presheaf, G'.isSheaf⟩ U.unop _ _
      fun x hx hxc ↦ ?_
    obtain ⟨i, z, rfl, hz⟩ := hψ x hxc
    exact germ_val_app_eq_of_pullback_map_eq (ψ i) (h i) hz hx m

end JointlyFaithful

end SheafOfModules

end

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Sheafify
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

/-!
# Module structures on stalks of sheaves of modules

The stalk of a sheaf of modules over a sheaf of rings is a module over the ring stalk.
For commutative coefficient rings, it also retains the module action
of the original commutative ring stalk when the coefficient sheaf forgets commutativity.
The instance `SheafOfModules.stalkModule` exposes Mathlib's commutative presheaf stalk module
structure independently of the internal Hom construction. Instance search does not identify it
with the module structure of the stalk of the underlying presheaf of modules, which the stalk maps
`PresheafOfModules.stalkMapCommRing` carry, so `SheafOfModules.flat_stalk_of_eq_val` transfers
flatness from one to the other. For ordinary ring coefficients, Mathlib's presheaf stalk instance
applies directly to the underlying presheaf of modules.

The linear equivalence `PresheafOfModules.sheafificationStalkEquiv` identifies a module
presheaf stalk with its sheafification stalk, preserving the original commutative-ring
stalk as coefficient ring. Its forward and inverse maps are characterized on germs.

If finitely many sections generate the restriction of a sheaf of modules to a neighbourhood of
`x`, their germs span the stalk at `x` over the ring stalk
(`SheafOfModules.GeneratingSections.span_germ_eq_top`). Thus a linear map out of the stalk of a
sheaf of finite type is determined by its values on the germs of local generators.

A morphism of sheaves of modules is a monomorphism exactly when all its stalk maps are injective
(`SheafOfModules.mono_iff_forall_injective_stalkMapCommRing`), as for the underlying sheaves of
abelian groups. The stalk maps of an epimorphism are surjective
(`SheafOfModules.stalkMapCommRing_surjective_of_epi`), and those of an exact sequence form an
exact pair (`SheafOfModules.exact_stalkMapCommRing_of_exact`).
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf

universe u w

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}}

variable {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- The stalk of a sheaf of modules carries Mathlib's module structure over the stalk of
the original commutative-ring sheaf. The carrier and action are unchanged by forgetting
commutativity in the coefficient sheaf. -/
instance stalkModule (P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) (x : X) :
    Module ↑(TopCat.Presheaf.stalk R.obj x) ↑(TopCat.Presheaf.stalk P.val.presheaf x) :=
  let Q : PresheafOfModules.{u} (R.obj ⋙ forget₂ CommRingCat RingCat.{u}) := P.val
  inferInstanceAs (Module ↑(TopCat.Presheaf.stalk R.obj x)
    ↑(TopCat.Presheaf.stalk Q.presheaf x))

/-- The module structure `SheafOfModules.stalkModule` on the stalk of `P` is by definition that of
the stalk of the underlying presheaf of modules, which `PresheafOfModules.stalkMapCommRing` uses,
but instance search does not identify the two. A presheaf of modules `N` equal to `P.val` carries
the second structure, and flatness of the stalk of `P` is flatness of the stalk of `N`. -/
theorem flat_stalk_of_eq_val {P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
    {x : X} [Module.Flat ↑(TopCat.Presheaf.stalk R.obj x) ↑(TopCat.Presheaf.stalk P.val.presheaf x)]
    {N : PresheafOfModules.{u} (R.obj ⋙ forget₂ CommRingCat RingCat.{u})} (hN : N = P.val) :
    Module.Flat ↑(TopCat.Presheaf.stalk R.obj x) ↑(TopCat.Presheaf.stalk N.presheaf x) := by
  subst hN
  exact ‹_›

end SheafOfModules

namespace PresheafOfModules

variable {X : TopCat.{u}} (S : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  (P : PresheafOfModules.{u} (S.obj ⋙ forget₂ CommRingCat RingCat.{u})) (x : X)

private abbrev sheafified :=
  (sheafification (R := TauCeti.SheafOfModules.ringCatSheaf S)
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).obj P

private def sheafificationUnit : P ⟶ (sheafified S P).val :=
  (sheafificationAdjunction (R := TauCeti.SheafOfModules.ringCatSheaf S)
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app P

private def sheafificationStalkMap :
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) P.presheaf x) →ₗ[
      TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) S.obj x]
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X)
        (sheafified S P).val.presheaf x) :=
  stalkMapCommRing (S := S.obj) x (sheafificationUnit S P)

private lemma sheafificationStalkMap_germ (U : Opens X) (hx : x ∈ U) (m : P.obj (op U)) :
    sheafificationStalkMap S P x (TopCat.Presheaf.germ P.presheaf U x hx m) =
      TopCat.Presheaf.germ (sheafified S P).val.presheaf U x hx
        ((sheafificationUnit S P).app (op U) m) :=
  stalkMapCommRing_germ (S := S.obj) x (sheafificationUnit S P) U hx m

private lemma sheafificationStalkMap_bijective :
    Function.Bijective (sheafificationStalkMap S P x) := by
  refine (bijective_stalkMapCommRing_iff_isIso (S := S.obj) x
    (sheafificationUnit S P)).mpr ?_
  have hunit : (toPresheaf _).map (sheafificationUnit S P) =
      CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf := by
    exact toPresheaf_map_sheafificationAdjunction_unit_app
      (R := TauCeti.SheafOfModules.ringCatSheaf S)
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj) P
  rw [hunit]
  exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
    P.presheaf

/-- Sheafification preserves module stalks, linearly over the original commutative-ring stalk.
The equivalence is induced by the unit of the sheafification adjunction. -/
def sheafificationStalkEquiv :
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) P.presheaf x) ≃ₗ[
      TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := X) S.obj x]
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X)
        ((sheafification (R := TauCeti.SheafOfModules.ringCatSheaf S)
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).obj P).val.presheaf x) :=
  LinearEquiv.ofBijective (sheafificationStalkMap S P x)
    (sheafificationStalkMap_bijective S P x)

/-- The forward map of the sheafification stalk equivalence is the stalk map of the unit. -/
theorem sheafificationStalkEquiv_toLinearMap :
    (P.sheafificationStalkEquiv S x).toLinearMap =
      stalkMapCommRing (S := S.obj) x
        ((sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app P) :=
  (rfl)

/-- The equivalence between the stalks before and after sheafification is natural in the
module presheaf. -/
theorem sheafificationStalkEquiv_naturality
    {Q : PresheafOfModules.{u} (S.obj ⋙ forget₂ CommRingCat RingCat.{u})} (g : P ⟶ Q) :
    (Q.sheafificationStalkEquiv S x).toLinearMap ∘ₗ stalkMapCommRing (S := S.obj) x g =
      stalkMapCommRing (S := S.obj) x
          ((sheafification (R := TauCeti.SheafOfModules.ringCatSheaf S)
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).map g).val ∘ₗ
        (P.sheafificationStalkEquiv S x).toLinearMap := by
  rw [sheafificationStalkEquiv_toLinearMap, sheafificationStalkEquiv_toLinearMap]
  -- The unit target includes restriction along the identity ring map.
  erw [← stalkMapCommRing_comp, ← stalkMapCommRing_comp]
  exact congrArg (stalkMapCommRing (S := S.obj) x)
    ((sheafificationAdjunction (R := TauCeti.SheafOfModules.ringCatSheaf S)
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.naturality g)

/-- The sheafification stalk equivalence sends a germ to the germ of its unit image. -/
theorem sheafificationStalkEquiv_germ (U : Opens X) (hx : x ∈ U) (m : P.obj (op U)) :
    dsimp% only [presheaf_obj_coe, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      sheafCompose_obj_obj]
    (P.sheafificationStalkEquiv S x (TopCat.Presheaf.germ P.presheaf U x hx m) =
      TopCat.Presheaf.germ
        ((sheafification (R := TauCeti.SheafOfModules.ringCatSheaf S)
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).obj P).val.presheaf U x hx
          (((sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app P).app (op U) m)) :=
  sheafificationStalkMap_germ S P x U hx m

/-- The inverse equivalence sends the germ of a unit image back to its original germ. -/
theorem sheafificationStalkEquiv_symm_germ_unit
    (U : Opens X) (hx : x ∈ U) (m : P.obj (op U)) :
    dsimp% only [presheaf_obj_coe, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      sheafCompose_obj_obj, Functor.id_obj]
    ((P.sheafificationStalkEquiv S x).symm
      (TopCat.Presheaf.germ
        ((sheafification (R := TauCeti.SheafOfModules.ringCatSheaf S)
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).obj P).val.presheaf U x hx
          (((sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S).obj)).unit.app P).app (op U) m)) =
      TopCat.Presheaf.germ P.presheaf U x hx m) := by
  exact (P.sheafificationStalkEquiv S x).symm_apply_eq.mpr
    (P.sheafificationStalkEquiv_germ S x U hx m).symm

end PresheafOfModules

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}

/-- If finitely many sections generate the restriction of `M` to a neighbourhood `U` of `x`,
their germs span the stalk of `M` at `x` over the ring stalk. -/
theorem GeneratingSections.span_germ_eq_top {U : Opens X} (G : (M.over U).GeneratingSections)
    [Finite G.I] {x : X} (hx : x ∈ U) :
    Submodule.span ↑(TopCat.Presheaf.stalk R.obj x) (Set.range fun k ↦
      germ M.val.presheaf U x hx ((G.s k).val (op (Over.mk (𝟙 U))))) = ⊤ := by
  have : Fintype G.I := Fintype.ofFinite _
  refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨W, hWU, hxW, m, rfl⟩ := exists_le_germ_eq M.val.presheaf y hx
  -- Near `x`, the section `m` is a linear combination of the restricted generators.
  obtain ⟨S, hS, hSm⟩ := G.exists_sieve_sum_smul_eq (Y := Over.mk (homOfLE hWU)) m
  obtain ⟨V, f, hf, hxV⟩ := hS x hxW
  obtain ⟨a, ha⟩ := hSm _ ((Sieve.overEquiv_iff S f).mp hf)
  have hy : germ M.val.presheaf V x hxV
      (∑ k, a k • (G.s k).eval (op (Over.mk (f ≫ homOfLE hWU)))) =
        germ M.val.presheaf W x hxW m :=
    (congrArg (germ M.val.presheaf V x hxV) ha).trans (germ_res_apply M.val.presheaf f x hxV m)
  rw [← hy]
  -- The sum lives in the sections of the restriction to the slice, which are only
  -- definitionally the sections of `M` over `V`.
  erw [map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have he : (G.s k).eval (op (Over.mk (f ≫ homOfLE hWU))) =
      M.val.map (f ≫ homOfLE hWU).op ((G.s k).val (op (Over.mk (𝟙 U)))) :=
    ((G.s k).property
      (Over.homMk (f ≫ homOfLE hWU) : Over.mk (f ≫ homOfLE hWU) ⟶ Over.mk (𝟙 U)).op).symm
  -- As above, the scalar `a k` is a section of the restricted ring sheaf, which is only
  -- definitionally a section of `R` over `V`.
  erw [M.val.germ_smul (R := R.obj) x V hxV (a k), he,
    germ_res_apply M.val.presheaf (f ≫ homOfLE hWU) x hxV]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A morphism of module sheaves over a sheaf of rings is an isomorphism exactly when
all its underlying additive stalk maps are bijective. -/
theorem isIso_iff_forall_bijective_stalkMap
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{w}}
    {M N : SheafOfModules.{u} R} (g : M ⟶ N) :
    IsIso g ↔ ∀ x : X, Function.Bijective
      ((stalkFunctor AddCommGrpCat x).map ((PresheafOfModules.toPresheaf R.obj).map g.val)) := by
  rw [← isIso_iff_of_reflects_iso g (toSheaf R),
    TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  exact forall_congr' fun x ↦ ConcreteCategory.isIso_iff_bijective _

/-- A morphism of sheaves of modules over a sheaf of commutative rings on a topological space is
a monomorphism exactly when all its stalk maps are injective. -/
theorem mono_iff_forall_injective_stalkMapCommRing
    {N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (g : M ⟶ N) :
    Mono g ↔
      ∀ x : X, Function.Injective (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) := by
  simp only [PresheafOfModules.coe_stalkMapCommRing]
  constructor
  · intro _ x
    exact (AddCommGrpCat.mono_iff_injective _).mp (Functor.map_mono
      (TopCat.Sheaf.forget AddCommGrpCat X ⋙ TopCat.Presheaf.stalkFunctor _ x) ((toSheaf _).map g))
  · intro h
    have (x : X) : Mono ((stalkFunctor AddCommGrpCat x).map ((toSheaf _).map g).hom) :=
      (AddCommGrpCat.mono_iff_injective _).mpr (h x)
    exact (toSheaf _).mono_of_mono_map (TopCat.Presheaf.mono_of_stalk_mono _)

/-- The stalk maps of an epimorphism of sheaves of modules over a sheaf of commutative rings on a
topological space are surjective. -/
theorem stalkMapCommRing_surjective_of_epi
    {N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (g : M ⟶ N) [Epi g] (x : X) :
    Function.Surjective (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) := by
  rw [PresheafOfModules.coe_stalkMapCommRing]
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks ((toSheaf _).map g).hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi ((toSheaf _).map g)).mpr inferInstance) x

/-- The stalk maps at a point of an exact sequence `M₁ ⟶ M₂ ⟶ M₃` of sheaves of modules over a
sheaf of commutative rings on a topological space form an exact pair. -/
theorem exact_stalkMapCommRing_of_exact
    {S : ShortComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))}
    (hS : S.Exact) (x : X) :
    Function.Exact (PresheafOfModules.stalkMapCommRing (S := R.obj) x S.f.val)
      (PresheafOfModules.stalkMapCommRing (S := R.obj) x S.g.val) := by
  have h := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp (hS.map (toSheaf _)) x
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  -- By definition, `(toSheaf _).map g` has underlying presheaf map
  -- `(PresheafOfModules.toPresheaf _).map g.val`, as in `coe_stalkMapCommRing`.
  simp only [ShortComplex.map_f, ShortComplex.map_g, Functor.comp_map] at h
  rw [PresheafOfModules.coe_stalkMapCommRing, PresheafOfModules.coe_stalkMapCommRing]
  exact h

end SheafOfModules

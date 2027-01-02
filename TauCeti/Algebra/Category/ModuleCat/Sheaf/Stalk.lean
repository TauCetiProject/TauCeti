/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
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
structure independently of the internal Hom construction. For ordinary ring coefficients,
Mathlib's presheaf stalk instance applies directly to the underlying presheaf of modules.

The functor `SheafOfModules.stalkFunctor R x` sends a sheaf of modules to its stalk at `x`
as an `R_x`-module and a morphism to the induced linear map.

The linear equivalence `PresheafOfModules.sheafificationStalkEquiv` identifies a module
presheaf stalk with its sheafification stalk, preserving the original commutative-ring
stalk as coefficient ring. Its forward and inverse maps are characterized on germs.

If finitely many sections generate the restriction of a sheaf of modules to a neighbourhood of
`x`, their germs span the stalk at `x` over the ring stalk
(`SheafOfModules.GeneratingSections.span_germ_eq_top`). Conversely, finitely many sections over an
open set whose germs span every stalk there generate the sheaf locally
(`SheafOfModules.locallyGenerates_iff_forall_span_germ_eq_top`). Thus a linear map out of the
stalk of a sheaf of finite type is determined by its values on the germs of local generators.

A morphism of sheaves of modules is a monomorphism exactly when all its stalk maps are injective
(`SheafOfModules.mono_iff_forall_injective_stalkMapCommRing`), and an isomorphism exactly when they
are bijective (`SheafOfModules.isIso_iff_forall_bijective_stalkMapCommRing`), as for the underlying
sheaves of abelian groups. The stalk maps of an epimorphism are surjective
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

variable (R)

/-- The stalk at a point `x`, as a functor from `R`-modules to modules over the commutative ring
`R_x`. -/
@[expose] noncomputable def stalkFunctor (x : X) :
    SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R) ⥤
      ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x) where
  obj M := ModuleCat.of (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)
    ↑(TopCat.Presheaf.stalk M.val.presheaf x)
  map φ := ModuleCat.ofHom (PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val)
  map_id _ := ModuleCat.hom_ext (PresheafOfModules.stalkMapCommRing_id (S := R.obj) x)
  map_comp φ ψ :=
    ModuleCat.hom_ext (PresheafOfModules.stalkMapCommRing_comp (S := R.obj) x φ.val ψ.val)

variable {R} {x : X}

/-- On stalks at `x`, `SheafOfModules.stalkFunctor` is given by the `R_x`-linear stalk map
`PresheafOfModules.stalkMapCommRing` of a morphism of sheaves of modules. -/
theorem stalkFunctor_map_apply
    {F G : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (φ : F ⟶ G)
    (t : (stalkFunctor R x).obj F) :
    (stalkFunctor R x).map φ t = PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val t := (rfl)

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

/-- The germs of finitely many sections that locally generate `M` over `U` span the stalk of `M` at
every point of `U`. -/
theorem LocallyGenerates.span_germ_eq_top {I : Type*} [Fintype I] {U : Opens X}
    {s : I → M.val.obj (op U)} (h : M.LocallyGenerates s) {x : X} (hx : x ∈ U) :
    Submodule.span ↑(TopCat.Presheaf.stalk R.obj x)
      (Set.range fun k ↦ germ M.val.presheaf U x hx (s k)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨W, hWU, hxW, m, rfl⟩ := exists_le_germ_eq M.val.presheaf y hx
  -- Near `x`, the section `m` is a linear combination of the restricted generators.
  obtain ⟨V, f, hf, hxV⟩ := locallyGenerates_iff.mp h (homOfLE hWU) m x hxW
  obtain ⟨a, ha⟩ := TauCeti.SheafOfModules.combinationSieve_apply.mp hf
  rw [← Fintype.range_linearCombination]
  exact ⟨fun k ↦ germ R.obj V x hxV (a k),
    (PresheafOfModules.germ_sum_smul_map (S := R.obj) x M.val (f ≫ homOfLE hWU) hxV a s).symm.trans
      ((congrArg (germ M.val.presheaf V x hxV) ha).trans
        (germ_res_apply M.val.presheaf f x hxV m))⟩

/-- Finitely many sections locally generate a sheaf of modules over `U` exactly when their germs
span the stalk at every point of `U`. -/
theorem locallyGenerates_iff_forall_span_germ_eq_top {I : Type*} [Fintype I] {U : Opens X}
    (s : I → M.val.obj (op U)) :
    M.LocallyGenerates s ↔ ∀ x (hx : x ∈ U), Submodule.span ↑(TopCat.Presheaf.stalk R.obj x)
      (Set.range fun k ↦ germ M.val.presheaf U x hx (s k)) = ⊤ := by
  refine ⟨fun h x hx ↦ h.span_germ_eq_top hx,
    fun h ↦ locallyGenerates_iff.mpr fun Z g m x hx ↦ ?_⟩
  -- Near `x` the germs of `m` are combinations of those of the `s k`; sections of a sheaf with the
  -- same germs agree.
  obtain ⟨W, hWU, hWZ, hxW, a, ha⟩ := PresheafOfModules.exists_forall_germ_eq_linearCombination
    (S := R.obj) x M.val (g.le hx) hx s (fun _ : Unit ↦ m) fun _ ↦ h x (g.le hx) ▸ Submodule.mem_top
  refine ⟨W, homOfLE hWZ, TauCeti.SheafOfModules.combinationSieve_apply.mpr ⟨a (), ?_⟩, hxW⟩
  refine TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩ W _ _ fun y hy ↦ ?_
  exact (PresheafOfModules.germ_sum_smul_map (S := R.obj) y M.val (homOfLE hWU) hy (a ()) s).trans
    ((ha y hy ()).symm.trans (germ_res_apply M.val.presheaf (homOfLE hWZ) y hy m).symm)

/-- If finitely many sections generate the restriction of `M` to a neighbourhood `U` of `x`,
their germs span the stalk of `M` at `x` over the ring stalk. -/
theorem GeneratingSections.span_germ_eq_top {U : Opens X} (G : (M.over U).GeneratingSections)
    [Finite G.I] {x : X} (hx : x ∈ U) :
    Submodule.span ↑(TopCat.Presheaf.stalk R.obj x) (Set.range fun k ↦
      germ M.val.presheaf U x hx ((G.s k).val (op (Over.mk (𝟙 U))))) = ⊤ := by
  have : Fintype G.I := Fintype.ofFinite _
  simp only [← M.overSectionsEquiv_apply U]
  refine ((M.locallyGenerates_iff_epi fun k ↦ M.overSectionsEquiv U (G.s k)).mpr
    ?_).span_germ_eq_top hx
  simpa only [Equiv.symm_apply_apply] using G.epi

/-- A morphism of module sheaves over a sheaf of rings is an isomorphism exactly when
all its underlying additive stalk maps are bijective. -/
theorem isIso_iff_forall_bijective_stalkMap
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{w}}
    {M N : SheafOfModules.{u} R} (g : M ⟶ N) :
    IsIso g ↔ ∀ x : X, Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((PresheafOfModules.toPresheaf R.obj).map g.val)) := by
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
    have (x : X) : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((toSheaf _).map g).hom) :=
      (AddCommGrpCat.mono_iff_injective _).mpr (h x)
    exact (toSheaf _).mono_of_mono_map (TopCat.Presheaf.mono_of_stalk_mono _)

/-- A morphism of sheaves of modules over a sheaf of commutative rings on a topological space is
an isomorphism exactly when all its stalk maps are bijective. -/
theorem isIso_iff_forall_bijective_stalkMapCommRing
    {N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)} (g : M ⟶ N) :
    IsIso g ↔
      ∀ x : X, Function.Bijective (PresheafOfModules.stalkMapCommRing (S := R.obj) x g.val) := by
  simp only [PresheafOfModules.coe_stalkMapCommRing]
  exact isIso_iff_forall_bijective_stalkMap g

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

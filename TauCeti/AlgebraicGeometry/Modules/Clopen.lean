/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.DisjointGlue
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Modules on a disjoint open cover

The restriction units express a module as the product of the pushforwards of its restrictions
to a disjoint open cover, with no finiteness hypothesis. Locally on each member, all other
factors have zero sections, so the comparison is an isomorphism on every member of the cover.
For a finite cover this also gives the finite direct-sum decomposition.

For modules prescribed on the members of the cover, the product of their pushforwards is also
their coproduct (`TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.coproductIso`), with no
finiteness hypothesis. In particular every module is the coproduct of the pushforwards of its
restrictions (`TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverCoproductIso`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry
open scoped Function

universe u

noncomputable section

variable {X : Scheme.{u}} {J : Type u} (U : J → X.Opens)

private def TauCeti.AlgebraicGeometry.Scheme.Modules.unitToClopenCoverProduct
    (M : X.Modules) :
    M ⟶ disjointGlue U fun j ↦ (restrictFunctor (U j).ι).obj M :=
  disjointGlue.lift U _ fun j ↦ (restrictAdjunction (U j).ι).unit.app M

private theorem TauCeti.AlgebraicGeometry.Scheme.Modules.isIso_unitToClopenCoverProduct
    (hcover : ⨆ j, U j = ⊤)
    (hdisj : Pairwise (Disjoint on U)) (M : X.Modules) : IsIso (unitToClopenCoverProduct U M) := by
  apply (isIso_iff_of_isOpenCover (TopologicalSpace.IsOpenCover.mk hcover) _).mpr
  intro j
  have hπ := isIso_restrictFunctor_map_π_disjointGlue
    (fun i ↦ (restrictFunctor (U i).ι).obj M) hdisj j
  have hunit : IsIso ((restrictFunctor (U j).ι).map ((restrictAdjunction (U j).ι).unit.app M)) :=
    isIso_restrictFunctor_map_of_isIso_app _ (U j) fun V hV ↦
      isIso_restrictAdjunction_unit_app_app (U j).ι M (by simpa using hV)
  have hiso : IsIso ((restrictFunctor (U j).ι).map (unitToClopenCoverProduct U M)) := by
    have : IsIso ((restrictFunctor (U j).ι).map (unitToClopenCoverProduct U M) ≫
        (restrictFunctor (U j).ι).map
          (disjointGlue.π U (fun i ↦ (restrictFunctor (U i).ι).obj M) j)) := by
      rw [← Functor.map_comp, unitToClopenCoverProduct, disjointGlue.lift_π]
      exact hunit
    exact IsIso.of_isIso_comp_right _ ((restrictFunctor (U j).ι).map
      (disjointGlue.π U (fun i ↦ (restrictFunctor (U i).ι).obj M) j))
  exact (NatIso.isIso_map_iff (restrictFunctorIsoPullback (U j).ι) _).mp hiso

/-- Restriction to a disjoint open cover identifies a module with `disjointGlue` of its
restrictions, the product of the pushforwards of its restrictions. The cover may be infinite. -/
def TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverProductIso
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules) :
    M ≅ disjointGlue U fun j ↦ (restrictFunctor (U j).ι).obj M := by
  have := isIso_unitToClopenCoverProduct U hcover hdisj M
  exact asIso (unitToClopenCoverProduct U M)

/-- Each projection of the product decomposition is the restriction unit. -/
@[reassoc (attr := simp)]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverProductIso_hom_π
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules) (j : J) :
    (clopenCoverProductIso U hcover hdisj M).hom ≫
      disjointGlue.π U (fun i ↦ (restrictFunctor (U i).ι).obj M) j =
        (restrictAdjunction (U j).ι).unit.app M := by
  simp only [clopenCoverProductIso, asIso_hom, unitToClopenCoverProduct, disjointGlue.lift_π]

/-- When the pushforwards of the restrictions to a disjoint open cover admit a biproduct,
that biproduct is the original module. In particular this applies to finite covers. -/
def TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverCoefficientIso
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules)
    [HasBiproduct (fun j ↦ (pushforward (U j).ι).obj ((restrictFunctor (U j).ι).obj M))] :
    M ≅ ⨁ fun j ↦ (pushforward (U j).ι).obj ((restrictFunctor (U j).ι).obj M) :=
  clopenCoverProductIso U hcover hdisj M ≪≫
    (disjointGlue.isLimit U _).conePointUniqueUpToIso (biproduct.isLimit _)

/-- A morphism of modules is equivalent to a family of morphisms on a disjoint open cover. -/
def TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverHomEquiv
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (F G : X.Modules) :
    (F ⟶ G) ≃ ∀ j, (restrictFunctor (U j).ι).obj F ⟶ (restrictFunctor (U j).ι).obj G :=
  (clopenCoverProductIso U hcover hdisj G).homToEquiv.trans <|
    ((disjointGlue.isLimit U (fun j ↦ (restrictFunctor (U j).ι).obj G)).homEquiv.trans
      ((piEquivalenceFunctorDiscrete J X.Modules).fullyFaithfulFunctor.homEquiv
        (X := fun _ ↦ F)
        (Y := fun j ↦ (pushforward (U j).ι).obj ((restrictFunctor (U j).ι).obj G))).symm).trans <|
    Equiv.piCongrRight fun j ↦
      ((restrictAdjunction (U j).ι).homEquiv F ((restrictFunctor (U j).ι).obj G)).symm

/-- The forward map of the morphism equivalence restricts to each open. -/
@[simp]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverHomEquiv_apply
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) {F G : X.Modules}
    (φ : F ⟶ G) (j : J) :
    clopenCoverHomEquiv U hcover hdisj F G φ j = (restrictFunctor (U j).ι).map φ := by
  let adj := (restrictAdjunction (U j).ι).homEquiv F ((restrictFunctor (U j).ι).obj G)
  have hc := disjointGlue.isLimit U (fun i ↦ (restrictFunctor (U i).ι).obj G)
  have hcomponent := hc.piEquivalenceFunctorDiscrete_homEquiv_apply
    (φ ≫ (clopenCoverProductIso U hcover hdisj G).hom) j
  rw [Fan.mk_π_app, Category.assoc, clopenCoverProductIso_hom_π] at hcomponent
  calc
    _ = adj.symm (φ ≫ (restrictAdjunction (U j).ι).unit.app G) :=
      congrArg adj.symm hcomponent
    _ = _ := by
      apply adj.injective
      rw [Equiv.apply_symm_apply]
      simpa only [adj, Category.comp_id, Adjunction.homEquiv_id] using
        ((restrictAdjunction (U j).ι).homEquiv_naturality_left φ (𝟙 _)).symm

/-- Restricting a glued morphism recovers the supplied morphism on each open. -/
@[simp]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverHomEquiv_symm_restrict
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) {F G : X.Modules}
    (f : ∀ j, (restrictFunctor (U j).ι).obj F ⟶ (restrictFunctor (U j).ι).obj G) (j : J) :
    (restrictFunctor (U j).ι).map ((clopenCoverHomEquiv U hcover hdisj F G).symm f) = f j := by
  rw [← clopenCoverHomEquiv_apply U hcover hdisj, Equiv.apply_symm_apply]

/-- Each projection of the coefficient decomposition is the restriction unit. -/
@[reassoc (attr := simp)]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverCoefficientIso_hom_π
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules)
    [HasBiproduct (fun j ↦ (pushforward (U j).ι).obj ((restrictFunctor (U j).ι).obj M))] (j : J) :
    (clopenCoverCoefficientIso U hcover hdisj M).hom ≫ biproduct.π
      (fun i ↦ (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj M)) j =
        (restrictAdjunction (U j).ι).unit.app M := by
  rw [clopenCoverCoefficientIso, Iso.trans_hom, Category.assoc]
  exact (congrArg _ ((disjointGlue.isLimit U _).conePointUniqueUpToIso_hom_comp
    (biproduct.isLimit _) ⟨j⟩)).trans (clopenCoverProductIso_hom_π U hcover hdisj M j)

/-- **Isomorphisms glue along a disjoint open cover.** For a cover of `X` by pairwise disjoint
opens `U j`, isomorphisms between the restrictions of two modules `M` and `N` to each `U j` glue
to an isomorphism `M ≅ N`. It restricts on each `U j` to the prescribed isomorphism
(`restrictFunctor_map_isoOfClopenCover_hom`), and is determined by this, since morphisms of modules
agreeing on the members of an open cover are equal. -/
def TauCeti.AlgebraicGeometry.Scheme.Modules.isoOfClopenCover
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) {M N : X.Modules}
    (e : ∀ j, (restrictFunctor (U j).ι).obj M ≅ (restrictFunctor (U j).ι).obj N) : M ≅ N :=
  clopenCoverProductIso U hcover hdisj M ≪≫ disjointGlue.mapIso U e ≪≫
    (clopenCoverProductIso U hcover hdisj N).symm

/-- The isomorphism glued along a disjoint open cover restricts on each member of the cover to the
prescribed isomorphism. -/
@[simp]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.restrictFunctor_map_isoOfClopenCover_hom
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) {M N : X.Modules}
    (e : ∀ j, (restrictFunctor (U j).ι).obj M ≅ (restrictFunctor (U j).ι).obj N) (j : J) :
    (restrictFunctor (U j).ι).map (isoOfClopenCover U hcover hdisj e).hom = (e j).hom := by
  -- After restriction to `U j`, the decomposition of a module `P` followed by the projection to
  -- the `j`-th factor and the counit is the restricted unit followed by the counit: the identity.
  have key (P : X.Modules) : (restrictFunctor (U j).ι).map
      (clopenCoverProductIso U hcover hdisj P).hom ≫ (restrictFunctor (U j).ι).map
        (disjointGlue.π U (fun i ↦ (restrictFunctor (U i).ι).obj P) j) ≫
      (restrictAdjunction (U j).ι).counit.app ((restrictFunctor (U j).ι).obj P) = 𝟙 _ := by
    rw [← Functor.map_comp_assoc, clopenCoverProductIso_hom_π]
    exact (restrictAdjunction (U j).ι).left_triangle_components P
  -- So the restricted inverse decomposition of `N` is the projection followed by the counit.
  have hinv : (restrictFunctor (U j).ι).map (clopenCoverProductIso U hcover hdisj N).inv =
      (restrictFunctor (U j).ι).map
        (disjointGlue.π U (fun i ↦ (restrictFunctor (U i).ι).obj N) j) ≫
      (restrictAdjunction (U j).ι).counit.app ((restrictFunctor (U j).ι).obj N) :=
    ((Iso.hom_comp_eq_id ((restrictFunctor (U j).ι).mapIso _)).1 (key N)).symm
  simp only [isoOfClopenCover, Iso.trans_hom, Iso.symm_hom, Functor.map_comp, hinv]
  rw [← Functor.map_comp_assoc (restrictFunctor (U j).ι) (disjointGlue.mapIso U e).hom,
    disjointGlue.mapIso_hom_π, Functor.map_comp_assoc,
    (restrictAdjunction (U j).ι).counit_naturality, reassoc_of% (key M)]

/-- A module pushed forward from a member of a family of disjoint opens restricts to zero on the
other members. -/
private theorem TauCeti.AlgebraicGeometry.Scheme.Modules.isZero_restrictFunctor_obj_pushforward
    (F : ∀ j, (U j).toScheme.Modules) (hdisj : Pairwise (Disjoint on U)) {i j : J} (hij : i ≠ j) :
    IsZero ((restrictFunctor (U i).ι).obj ((pushforward (U j).ι).obj (F j))) :=
  (isZero_restrict_iff _ (U i)).2 fun _ hV ↦
    subsingleton_sections_pushforward_of_disjoint _ ((hdisj hij).mono_left hV)

/-- On a member of a family of disjoint opens, the inclusion of its summand into the coproduct of
the pushforwards is an isomorphism, since the other summands restrict to zero. -/
private theorem TauCeti.AlgebraicGeometry.Scheme.Modules.isIso_restrictFunctor_map_sigmaι
    (F : ∀ j, (U j).toScheme.Modules) (hdisj : Pairwise (Disjoint on U)) (j : J) :
    IsIso ((restrictFunctor (U j).ι).map
      (Sigma.ι (fun i ↦ (pushforward (U i).ι).obj (F i)) j)) :=
  have : PreservesColimitsOfShape (Discrete J) (restrictFunctor (U j).ι) :=
    (restrictAdjunction (U j).ι).leftAdjoint_preservesColimits.preservesColimitsOfShape
  Cofan.IsColimit.isIso_inj_of_isInitial
    (isColimitOfHasCoproductOfPreservesColimit (restrictFunctor (U j).ι) _) j fun _ hi ↦
      (isZero_restrictFunctor_obj_pushforward U F hdisj hi.symm).isInitial

variable (F : ∀ j, (U j).toScheme.Modules)

/-- **The module glued from a disjoint open cover is a coproduct.** For modules `F j` on the
members of a cover of `X` by pairwise disjoint opens `U j`, the product `disjointGlue U F` of the
pushforwards of the `F j` is also their coproduct, including for infinite covers. -/
def TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.coproductIso
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) :
    disjointGlue U F ≅ ∐ fun j ↦ (pushforward (U j).ι).obj (F j) :=
  isoOfClopenCover U hcover hdisj fun j ↦
    have := isIso_restrictFunctor_map_π_disjointGlue F hdisj j
    have := isIso_restrictFunctor_map_sigmaι U F hdisj j
    asIso ((restrictFunctor (U j).ι).map (disjointGlue.π U F j)) ≪≫
      asIso ((restrictFunctor (U j).ι).map (Sigma.ι (fun i ↦ (pushforward (U i).ι).obj (F i)) j))

/-- On each member of the cover, the comparison of `disjointGlue U F` with the coproduct is the
projection to that member's factor followed by the inclusion of its summand. -/
@[simp]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.restrictFunctor_map_coproductIso_hom
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (j : J) :
    (restrictFunctor (U j).ι).map (disjointGlue.coproductIso U F hcover hdisj).hom =
      (restrictFunctor (U j).ι).map (disjointGlue.π U F j ≫
        Sigma.ι (fun i ↦ (pushforward (U i).ι).obj (F i)) j) := by
  rw [disjointGlue.coproductIso, restrictFunctor_map_isoOfClopenCover_hom, Functor.map_comp]
  rfl

/-- The comparison of `disjointGlue U F` with the coproduct carries the projections of the product
to those of the coproduct. -/
@[reassoc (attr := simp)]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.disjointGlue.coproductIso_hom_π [DecidableEq J]
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (j : J) :
    (disjointGlue.coproductIso U F hcover hdisj).hom ≫
      Sigma.π (fun i ↦ (pushforward (U i).ι).obj (F i)) j = disjointGlue.π U F j := by
  apply (clopenCoverHomEquiv U hcover hdisj _ _).injective
  funext i
  rw [clopenCoverHomEquiv_apply, clopenCoverHomEquiv_apply, Functor.map_comp,
    disjointGlue.restrictFunctor_map_coproductIso_hom, ← Functor.map_comp, Category.assoc]
  by_cases hij : i = j
  · subst hij
    simp
  · exact (isZero_restrictFunctor_obj_pushforward U F hdisj hij).eq_of_tgt _ _

/-- The coproduct of the pushforwards of a module's restrictions to a disjoint open cover is
isomorphic to the original module, including for infinite covers. -/
def TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverCoproductIso
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules) :
    M ≅ ∐ fun j ↦ (pushforward (U j).ι).obj ((restrictFunctor (U j).ι).obj M) :=
  clopenCoverProductIso U hcover hdisj M ≪≫ disjointGlue.coproductIso U _ hcover hdisj

/-- On each member of the cover, the coproduct decomposition is the restricted unit followed
by the inclusion of that member's summand. -/
@[simp]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.restrictFunctor_map_clopenCoverCoproductIso_hom
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules) (j : J) :
    (restrictFunctor (U j).ι).map (clopenCoverCoproductIso U hcover hdisj M).hom =
      (restrictFunctor (U j).ι).map ((restrictAdjunction (U j).ι).unit.app M ≫
        Sigma.ι (fun i ↦ (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj M)) j) := by
  rw [clopenCoverCoproductIso, Iso.trans_hom, Functor.map_comp,
    disjointGlue.restrictFunctor_map_coproductIso_hom, ← Functor.map_comp,
    clopenCoverProductIso_hom_π_assoc]

/-- Each projection of the coproduct decomposition is the restriction unit. -/
@[reassoc (attr := simp)]
theorem TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverCoproductIso_hom_π [DecidableEq J]
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U)) (M : X.Modules) (j : J) :
    (clopenCoverCoproductIso U hcover hdisj M).hom ≫
      Sigma.π (fun i ↦ (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj M)) j =
        (restrictAdjunction (U j).ι).unit.app M := by
  rw [clopenCoverCoproductIso, Iso.trans_hom, Category.assoc, disjointGlue.coproductIso_hom_π,
    clopenCoverProductIso_hom_π]

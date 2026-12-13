/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LerayEdge
import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.Topology.Sheaves.Exact

/-!
# Pullback on the Čech cohomology of quasi-coherent sheaves

For an affine scheme morphism, inverse images of affine intersections are affine.
The Čech complexes for the two covers compute sheaf cohomology, and the map on sections induced
by the adjoint coefficient morphism computes the canonical cohomology pullback.

The comparison uses vanishing of positive direct images of the underlying abelian sheaves and
compatibility of the Leray edge map with the Čech isomorphisms.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite
open TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace CategoryTheory.Sheaf.H

variable {C D : Type u} [Category C] [Category D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
  {pb : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u}} [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  {pf : Sheaf K AddCommGrpCat.{u} ⥤ Sheaf J AddCommGrpCat.{u}} (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- Pullback followed by a map of coefficient sheaves factors through the Leray edge map. -/
private theorem lerayEdge_map_homEquiv {G : Sheaf J AddCommGrpCat.{u}}
    {F : Sheaf K AddCommGrpCat.{u}} (φ : pb.obj G ⟶ F) (n : ℕ) (x : H G n) :
    lerayEdge adj c F n (H.map (adj.homEquiv G F φ) n x) =
      H.map φ n (pullback pb c G n x) := by
  rw [lerayEdge_apply, pullback_naturality, ← H.map_comp_apply]
  have h := adj.homEquiv_counit (g := adj.homEquiv G F φ)
  rw [Equiv.symm_apply_apply] at h
  exact congrArg (fun α : pb.obj G ⟶ F ↦ H.map α n (pullback pb c G n x)) h.symm

end CategoryTheory.Sheaf.H

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- The positive direct images of the underlying abelian sheaf of a quasi-coherent module
under an affine scheme morphism vanish. -/
private theorem isZero_rightDerived_abelianPushforward_succ (M : X.Modules) [M.IsQuasicoherent]
    (q : ℕ) :
    IsZero ((((Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).rightDerived
        (q + 1)).obj ((toSheaf X).obj M)) := by
  let pf := (Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let P := injectiveResolution ((toSheaf X).obj M)
  have := pf.additive_of_preserves_binary_products
  refine IsZero.of_iso ?_ (P.isoRightDerivedObj pf (q + 1))
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp)]
  refine TopCat.Sheaf.exact_of_isBasis Y.isBasis_affineOpens ?_
  intro V hV s hs
  -- Sections of the direct image over V are sections over its inverse image.
  exact Sheaf.H'.exists_d_hom_app_eq_of_resolution P.ι₀ P.ι₀_comp_d P.exact_ι₀
    P.cocomplex_exactAt_succ (f ⁻¹ᵁ V)
    (fun j k ↦ Abelian.Ext.subsingleton_of_injective _ (P.cocomplex.X j) k)
    q (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M (hV.preimage f) q) s hs

/-- Computing the cohomology of a quasi-coherent module and its affine direct image
on corresponding affine covers identifies the Čech map with the Leray edge. -/
private theorem homologyCechComplexIsoCohomology_hom_comp_lerayEdge
    {ι : Type u} (U : ι → Y.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    (homologyCechComplexIsoCohomology U hU hcover ((Scheme.Modules.pushforward f).obj M) n).hom ≫
      AddCommGrpCat.ofHom (Sheaf.H.lerayEdge
        ((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y.carrier) (Opens.grothendieckTopology X.carrier))
        ((Opens.map f.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
        ((toSheaf X).obj M) n) =
      HomologicalComplex.homologyMap
        (cechComplexCompIso (Opens.map f.base) U ((toSheaf X).obj M).obj
          fun _ _ ↦ inferInstance).inv n ≫
      (homologyCechComplexIsoCohomology (fun i ↦ f ⁻¹ᵁ U i)
        (f.isAffineOpen_finset_inf_preimage hU) (f.iSup_preimage_eq_top hcover) M n).hom := by
  let V := fun i ↦ f ⁻¹ᵁ U i
  let F := (toSheaf X).obj M
  let G := (toSheaf Y).obj ((Scheme.Modules.pushforward f).obj M)
  have hv := f.iSup_preimage_eq_top hcover
  have hFinF (s : Finset ι) (hs : s.Nonempty) (k : ℕ) :
      Subsingleton (F.H' (k + 1) (s.inf V)) :=
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M
      (f.isAffineOpen_finset_inf_preimage hU s hs) k
  have hFinG (s : Finset ι) (hs : s.Nonempty) (k : ℕ) :
      Subsingleton (G.H' (k + 1) (s.inf U)) :=
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen
      ((Scheme.Modules.pushforward f).obj M) (hU s hs) k
  have hF (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ) :
      Subsingleton (F.H' (k + 1) (∏ᶜ fun j ↦ V (a j))) :=
    CompleteLattice.finite_product_of_forall_finset_inf (p := fun W ↦
      Subsingleton (F.H' (k + 1) W)) V (fun s hs ↦ hFinF s hs k) a
  have hG (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ) :
      Subsingleton (G.H' (k + 1) (∏ᶜ fun j ↦ U (a j))) :=
    CompleteLattice.finite_product_of_forall_finset_inf (p := fun W ↦
      Subsingleton (G.H' (k + 1) W)) U (fun s hs ↦ hFinG s hs k) a
  rw [homologyCechComplexIsoCohomology_def U hU hcover _ hFinG,
    homologyCechComplexIsoCohomology_def V (f.isAffineOpen_finset_inf_preimage hU) hv _ hFinF]
  erw [
    TauCeti.Topology.homologyCechComplexIsoH_def U hcover G hFinG hG,
    TauCeti.Topology.homologyCechComplexIsoH_def V hv F hFinF hF]
  exact TauCeti.CategoryTheory.homologyCechComplexIsoH_hom_comp_lerayEdge
    (Opens.map f.base) U (fun _ _ ↦ inferInstance) isTerminalTop isTerminalTop
    ((Opens.coversTop_iff Y.carrier U).2 hcover) ((Opens.coversTop_iff X.carrier V).2 hv)
    F hF hG (f.isZero_rightDerived_abelianPushforward_succ M) n

omit [IsAffineHom f] in
/-- The map on cohomology induced by an adjoint pair of coefficient maps is the Leray edge
after the map induced by the direct-image coefficient map. -/
private lemma cohomologyMap_pullback_eq_lerayEdge {M : Y.Modules} {N : X.Modules}
    (α : M ⟶ (pushforward f).obj N) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap (((pullbackPushforwardAdjunction f).homEquiv M N).symm α) n
        (f.cohomologyPullback M n x) =
      Sheaf.H.lerayEdge
        ((Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
        ((Opens.map f.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
        ((toSheaf X).obj N) n (cohomologyMap α n x) := by
  let ad := (Opens.map f.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let c := ((Opens.map f.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
    (AddCommGrpCat.of (ULift ℤ))).inv
  let β := ((pullbackPushforwardAdjunction f).homEquiv M N).symm α
  have hβ : (pullbackPushforwardAdjunction f).unit.app M ≫ (pushforward f).map β = α :=
    ((pullbackPushforwardAdjunction f).homEquiv_unit M N β).symm.trans
      (Equiv.apply_symm_apply _ α)
  have hα : ad.unit.app ((toSheaf Y).obj M) ≫
      ((Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
          ((f.toSheafPullbackComparison).app M ≫ (toSheaf X).map β) = (toSheaf Y).map α := by
    rw [Functor.map_comp, ← Category.assoc, ← f.toSheafPullbackComparison_unit M]
    have h := congrArg (fun γ ↦ (toSheaf Y).map γ) hβ
    rw [Functor.map_comp] at h
    exact h
  have hmate := (ad.homEquiv_unit _ _
    ((f.toSheafPullbackComparison).app M ≫ (toSheaf X).map β)).trans hα
  have h := Sheaf.H.lerayEdge_map_homEquiv ad c
    ((f.toSheafPullbackComparison).app M ≫ (toSheaf X).map β) n x
  rw [hmate, Sheaf.H.map_comp_apply] at h
  erw [cohomologyMap_eq, f.cohomologyPullback_apply, cohomologyMap_eq]
  exact h.symm

/-- With affine Čech covers, pullback of cohomology followed by a coefficient map is induced
by the adjoint map on sections over the corresponding opens. -/
theorem cohomologyMap_cohomologyPullback_homologyCechComplexIsoCohomology_hom
    {ι : Type u} (U : ι → Y.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) {M : Y.Modules} [M.IsQuasicoherent]
    {N : X.Modules} [N.IsQuasicoherent] (α : M ⟶ (pushforward f).obj N) (n : ℕ)
    (x : ((cechComplexFunctor U).obj ((toSheaf Y).obj M).obj).homology n) :
    cohomologyMap (((pullbackPushforwardAdjunction f).homEquiv M N).symm α) n
        (f.cohomologyPullback M n ((homologyCechComplexIsoCohomology U hU hcover M n).hom x)) =
      (homologyCechComplexIsoCohomology (fun i ↦ f ⁻¹ᵁ U i)
        (f.isAffineOpen_finset_inf_preimage hU) (f.iSup_preimage_eq_top hcover) N n).hom
        (HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((toSheaf Y).map α).hom ≫
            (cechComplexCompIso (Opens.map f.base) U ((toSheaf X).obj N).obj
              fun _ _ ↦ inferInstance).inv) n x) := by
  have h₁ := ConcreteCategory.congr_hom
    (homologyMap_comp_homologyCechComplexIsoCohomology_hom U hU hcover α n) x
  have h₂ := ConcreteCategory.congr_hom
    (f.homologyCechComplexIsoCohomology_hom_comp_lerayEdge U hU hcover N n)
    (HomologicalComplex.homologyMap ((cechComplexFunctor U).map ((toSheaf Y).map α).hom) n x)
  rw [cohomologyMap_pullback_eq_lerayEdge]
  erw [HomologicalComplex.homologyMap_comp]
  erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, cohomologyFunctor_map] at h₁
  exact (congrArg _ h₁.symm).trans h₂

end AlgebraicGeometry.Scheme.Hom

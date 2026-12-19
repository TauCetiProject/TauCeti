/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Pullback

/-!
# Pullback and Čech cohomology

For quasi-coherent coefficients, an affine morphism, and a cover with affine nonempty finite
intersections, the comparison from Čech cohomology to sheaf cohomology intertwines the pullback
of sections and the canonical pullback of cohomology classes.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {ι : Type u} (U : ι → X.Opens)
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)

/-- On each intersection, the Čech pullback first pulls back the section, then restricts to
the product of the inverse images. -/
theorem cechPullbackMap_f_π_apply (M : X.Modules) (n : ℕ) (a : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj ((toSheaf X).obj M).obj).X n) :
    Pi.π (fun a : Fin (n + 1) → ι ↦ ((toSheaf Y).obj ((Scheme.Modules.pullback g).obj M)).obj.obj
        (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) a
      ((cechPullbackMap U (Opens.map g.base) (fun _ _ ↦ inferInstance)
        (g.toSheafPullbackComparison.app M)).f n x) =
      (((toSheaf Y).obj ((Scheme.Modules.pullback g).obj M)).obj.map
        (homOfLE (g.preimage_finite_product fun j ↦ U (a j)).ge).op) (g.pullbackSections M _
        (Pi.π (fun a : Fin (n + 1) → ι ↦ ((toSheaf X).obj M).obj.obj
          (op (∏ᶜ fun j ↦ U (a j)))) a x)) := by
  let p := Opens.map g.base
  let G := (toSheaf Y).obj ((Scheme.Modules.pullback g).obj M)
  let φ := g.toSheafPullbackComparison.app M
  have hπ := cechPullbackMap_f_π U p (fun _ _ ↦ inferInstance) φ n a
  refine (ConcreteCategory.congr_hom hπ x).trans ?_
  apply congrArg (G.obj.map (homOfLE (g.preimage_finite_product fun j ↦ U (a j)).ge).op)
  -- Express the section map via the adjunction unit at this open set.
  exact (ConcreteCategory.congr_hom (Functor.adjointPresheafMap_app AddCommGrpCat p φ _) _).trans
    (g.toSheafPullbackComparison_unit_apply M _ _)

/-- For a quasi-coherent module pulled back along an affine morphism, the Čech comparison on an
open cover with affine nonempty finite intersections and on its inverse image carries pullback
of sections to the canonical pullback of cohomology classes. -/
theorem homologyCechComplexIsoCohomology_hom_cechPullbackMap [IsAffineHom g]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : ((cechComplexFunctor U).obj ((toSheaf X).obj M).obj).homology n) :
    (homologyCechComplexIsoCohomology (fun i ↦ g ⁻¹ᵁ U i)
      (g.isAffineOpen_finset_inf_preimage hU) (g.iSup_preimage_eq_top hcover)
      ((Scheme.Modules.pullback g).obj M) n).hom
        (HomologicalComplex.homologyMap
          (cechPullbackMap U (Opens.map g.base) (fun _ _ ↦ inferInstance)
            ((g.toSheafPullbackComparison).app M)) n x) =
      g.cohomologyPullback M n ((homologyCechComplexIsoCohomology U hU hcover M n).hom x) := by
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  let N := (Scheme.Modules.pullback g).obj M
  have hM₀ := subsingleton_cohomologyOn_inf_succ U hU M
  have hN₀ := subsingleton_cohomologyOn_inf_succ V (g.isAffineOpen_finset_inf_preimage hU) N
  have hM : IsLerayProd U ((toSheaf X).obj M) := TauCeti.Topology.isLerayProd_of_finset hM₀
  have hN : IsLerayProd V ((toSheaf Y).obj N) := TauCeti.Topology.isLerayProd_of_finset hN₀
  have eM := (homologyCechComplexIsoCohomology_def U hU hcover M hM₀ n).trans
    (TauCeti.Topology.homologyCechComplexIsoH_def U hcover ((toSheaf X).obj M) hM₀ hM n)
  have eN := (homologyCechComplexIsoCohomology_def V (g.isAffineOpen_finset_inf_preimage hU)
    (g.iSup_preimage_eq_top hcover) N hN₀ n).trans
    (TauCeti.Topology.homologyCechComplexIsoH_def V (g.iSup_preimage_eq_top hcover)
      ((toSheaf Y).obj N) hN₀ hN n)
  have h := homologyMap_cechPullbackMap_comp_homologyCechComplexIsoH_hom U isTerminalTop
    ((Opens.coversTop_iff _ U).2 hcover) (Opens.map g.base) (fun _ _ ↦ inferInstance)
    isTerminalTop ((Opens.coversTop_iff _ V).2 (g.iSup_preimage_eq_top hcover)) n hM hN
    ((g.toSheafPullbackComparison).app M)
  let C := (cechComplexFunctor U).obj ((toSheaf X).obj M).obj
  let D := (cechComplexFunctor V).obj ((toSheaf Y).obj N).obj
  let φ : C ⟶ D := cechPullbackMap U (Opens.map g.base) (fun _ _ ↦ inferInstance)
    ((g.toSheafPullbackComparison).app M)
  let y : D.homology n := HomologicalComplex.homologyMap φ n x
  have h₁ := congrArg (fun e : D.homology n ≅ AddCommGrpCat.of (Cohomology N n) ↦ e.hom y) eN
  have h₂ : (homologyCechComplexIsoH V isTerminalTop
      ((Opens.coversTop_iff _ V).2 (g.iSup_preimage_eq_top hcover))
      ((toSheaf Y).obj N) hN n).hom y =
      g.cohomologyPullback M n ((homologyCechComplexIsoH U isTerminalTop
        ((Opens.coversTop_iff _ U).2 hcover) ((toSheaf X).obj M) hM n).hom x) := by
    rw [g.cohomologyPullback_def]
    exact ConcreteCategory.congr_hom h x
  have h₃ := congrArg (fun e : C.homology n ≅ AddCommGrpCat.of (Cohomology M n) ↦
    g.cohomologyPullback M n (e.hom x)) eM
  exact h₁.trans (h₂.trans h₃.symm)

end AlgebraicGeometry.Scheme.Hom

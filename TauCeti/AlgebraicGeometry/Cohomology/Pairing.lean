/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.FilteredColimit
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.LinearAlgebra.Dual.Pi
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Pairing cohomology with a functional

A functional on the cohomology of a fixed sheaf induces a functional on the cohomology of any
sheaf mapping to it. Bijectivity of this pairing is preserved by finite biproducts, descends
through a suitable presentation, and passes to filtered colimits of quasi-coherent sheaves.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {W : X.Modules} {n : ℕ} (τ : Module.Dual R (Scheme.Modules.Cohomology W n))

/-- The pairing of morphisms into `W` with cohomology, through the functional `τ`. -/
def cohomologyFunctionalHom (F : X.Modules) :
    (F ⟶ W) →+ Module.Dual R (Scheme.Modules.Cohomology F n) where
  toFun φ := τ.comp (cohomologyMapBaseLinear R X φ n)
  map_zero' := by rw [cohomologyMapBaseLinear_zero, LinearMap.comp_zero]
  map_add' φ ψ := by rw [cohomologyMapBaseLinear_add, LinearMap.comp_add]

@[simp]
theorem cohomologyFunctionalHom_apply (F : X.Modules) (φ : F ⟶ W) :
    cohomologyFunctionalHom τ F φ = τ.comp (cohomologyMapBaseLinear R X φ n) := (rfl)

/-- Precomposition of sheaf morphisms induces precomposition by their cohomology maps. -/
theorem cohomologyFunctionalHom_comp {F G : X.Modules} (α : F ⟶ G) (φ : G ⟶ W) :
    cohomologyFunctionalHom τ F (α ≫ φ) =
      (cohomologyFunctionalHom τ G φ).comp (cohomologyMapBaseLinear R X α n) := by
  simp only [cohomologyFunctionalHom_apply, cohomologyMapBaseLinear_comp, LinearMap.comp_assoc]

/-- When the cohomology-functional pairings are bijective, the inverses commute with
precomposition by sheaf morphisms. -/
theorem cohomologyFunctionalHom_ofBijective_symm_comp {F G : X.Modules}
    (hF : Function.Bijective (cohomologyFunctionalHom τ F))
    (hG : Function.Bijective (cohomologyFunctionalHom τ G)) (α : F ⟶ G)
    (ℓ : Module.Dual R (Scheme.Modules.Cohomology G n)) :
    (AddEquiv.ofBijective (cohomologyFunctionalHom τ F) hF).symm
      (ℓ.comp (cohomologyMapBaseLinear R X α n)) =
        α ≫ (AddEquiv.ofBijective (cohomologyFunctionalHom τ G) hG).symm ℓ := by
  let eF := AddEquiv.ofBijective (cohomologyFunctionalHom τ F) hF
  let eG := AddEquiv.ofBijective (cohomologyFunctionalHom τ G) hG
  let precompose (l : Module.Dual R (Scheme.Modules.Cohomology G n)) :=
    l.comp (cohomologyMapBaseLinear R X α n)
  apply eF.toEquiv.symm_apply_eq.mpr
  calc
    precompose ℓ = precompose (eG (eG.symm ℓ)) :=
      congrArg precompose (eG.apply_symm_apply ℓ).symm
    _ = precompose (cohomologyFunctionalHom τ G (eG.symm ℓ)) :=
      congrArg precompose (AddEquiv.ofBijective_apply _ _ _)
    _ = cohomologyFunctionalHom τ F (α ≫ eG.symm ℓ) :=
      (cohomologyFunctionalHom_comp τ α (eG.symm ℓ)).symm
    _ = eF (α ≫ eG.symm ℓ) := (AddEquiv.ofBijective_apply _ _ _).symm

/-- If the cohomology pairing is bijective for each summand, it is bijective for their finite
biproduct. -/
theorem bijective_cohomologyFunctionalHom_biproduct {J : Type v} [Finite J]
    (F : J → X.Modules) (hF : ∀ j, Function.Bijective (cohomologyFunctionalHom τ (F j))) :
    Function.Bijective (cohomologyFunctionalHom τ (⨁ F)) := by
  classical
  let := Fintype.ofFinite J
  let e : ((⨁ F) ⟶ W) ≃ ∀ j, F j ⟶ W :=
    (biproduct.isColimit F).homEquiv.trans
      ((piEquivalenceFunctorDiscrete J X.Modules).fullyFaithfulFunctor.homEquiv
        (X := F) (Y := fun _ ↦ W)).symm
  let H := cohomologyBiproductLinearEquiv R F n
  apply TauCeti.bijective_of_sum_component_dualPairings e H
    (fun j ↦ Equiv.ofBijective (cohomologyFunctionalHom τ (F j)) (hF j))
  intro φ x
  have hx := H.symm_apply_apply x
  rw [cohomologyBiproductLinearEquiv_symm_apply] at hx
  conv_lhs => rw [← hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomponent : e φ j = biproduct.ι F j ≫ φ := by
    simpa only [e, Bicone.toCocone_ι_app_mk] using
      (biproduct.isColimit F).piEquivalenceFunctorDiscrete_homEquiv_apply φ j
  rw [Equiv.ofBijective_apply, hcomponent, cohomologyFunctionalHom_comp, LinearMap.comp_apply]

/-- The cohomology pairing descends along an epimorphism `p : P ⟶ F` if it is bijective on
`P`, injective on a sheaf mapping epimorphically onto the kernel of `p`, and `Hⁿ(p)` is
surjective. -/
theorem bijective_cohomologyFunctionalHom_of_presentation {P Q F : X.Modules}
    (p : P ⟶ F) [Epi p] (q : Q ⟶ kernel p) [Epi q]
    (hP : Function.Bijective (cohomologyFunctionalHom τ P))
    (hQ : Function.Injective (cohomologyFunctionalHom τ Q))
    (hp : Function.Surjective (cohomologyMapBaseLinear R X p n)) :
    Function.Bijective (cohomologyFunctionalHom τ F) := by
  constructor
  · intro φ ψ h
    apply (cancel_epi p).mp
    apply hP.injective
    rw [cohomologyFunctionalHom_comp, cohomologyFunctionalHom_comp, h]
  · intro ℓ
    obtain ⟨φ, hφ⟩ := hP.surjective (ℓ.comp (cohomologyMapBaseLinear R X p n))
    have hker : kernel.ι p ≫ φ = 0 := by
      apply (cancel_epi q).mp
      rw [Limits.comp_zero, ← Category.assoc]
      apply hQ
      have hzero : (q ≫ kernel.ι p) ≫ p = 0 := by
        rw [Category.assoc, kernel.condition, Limits.comp_zero]
      rw [cohomologyFunctionalHom_comp, hφ, map_zero, LinearMap.comp_assoc,
        ← cohomologyMapBaseLinear_comp, hzero]
      simp only [cohomologyMapBaseLinear_zero, LinearMap.comp_zero]
    let ψ := Abelian.epiDesc p φ hker
    have hψ : p ≫ ψ = φ := Abelian.comp_epiDesc p φ hker
    refine ⟨ψ, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := hp x
    have h := congrArg (cohomologyFunctionalHom τ P) hψ
    simpa only [cohomologyFunctionalHom_comp, hφ, LinearMap.comp_apply] using
      LinearMap.congr_fun h y

/-- If a cohomology pairing is bijective at each stage of a filtered diagram of quasi-coherent
sheaves on a quasi-compact quasi-separated scheme, it is bijective on the colimit. -/
theorem bijective_cohomologyFunctionalHom_of_isColimit [CompactSpace X] [QuasiSeparatedSpace X]
    {J : Type u} [SmallCategory J] [IsFiltered J] {K : J ⥤ X.Modules} {c : Cocone K}
    (hc : IsColimit c) (hK : ∀ j, (K.obj j).IsQuasicoherent)
    (h : ∀ j, Function.Bijective (cohomologyFunctionalHom τ (K.obj j))) :
    Function.Bijective (cohomologyFunctionalHom τ c.pt) := by
  constructor
  · intro φ ψ heq
    apply hc.hom_ext
    intro j
    apply (h j).injective
    rw [cohomologyFunctionalHom_comp, cohomologyFunctionalHom_comp, heq]
  · intro ℓ
    choose φ hφ using fun j ↦ (h j).surjective
      (ℓ.comp (cohomologyMapBaseLinear R X (c.ι.app j) n))
    let c' : Cocone K :=
      { pt := W
        ι := { app := φ
               naturality := fun i j f ↦ by
                 rw [Functor.const_obj_map]
                 trans φ i
                 · apply (h i).injective
                   have hw : (ℓ.comp (cohomologyMapBaseLinear R X (c.ι.app j) n)).comp
                       (cohomologyMapBaseLinear R X (K.map f) n) =
                         ℓ.comp (cohomologyMapBaseLinear R X (c.ι.app i) n) := by
                     rw [LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp, c.w f]
                   simpa only [cohomologyFunctionalHom_comp, hφ] using hw
                 · exact (Category.comp_id (φ i)).symm } }
    refine ⟨hc.desc c', LinearMap.ext fun x ↦ ?_⟩
    have hH := TauCeti.AlgebraicGeometry.Scheme.Modules.isColimitMapCoconeCohomologyFunctor
      hK hc n
    obtain ⟨j, (y : Scheme.Modules.Cohomology (K.obj j) n), hy⟩ :=
      Concrete.isColimit_exists_rep _ hH x
    have hx : cohomologyMapBaseLinear R X (c.ι.app j) n y = x := by
      rw [Scheme.Modules.cohomologyMapBaseLinear_apply]
      rw [Functor.mapCocone_ι_app] at hy
      exact hy
    have he := cohomologyFunctionalHom_comp τ (c.ι.app j) (hc.desc c')
    rw [hc.fac c' j] at he
    rw [← hx]
    exact (LinearMap.congr_fun he y).symm.trans (LinearMap.congr_fun (hφ j) y)

end

end TauCeti.AlgebraicGeometry

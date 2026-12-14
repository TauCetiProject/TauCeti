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

/-- If the cohomology pairing is bijective for each summand, it is bijective for their finite
biproduct. -/
theorem bijective_cohomologyFunctionalHom_biproduct {J : Type v} [Finite J]
    (F : J → X.Modules) (hF : ∀ j, Function.Bijective (cohomologyFunctionalHom τ (F j))) :
    Function.Bijective (cohomologyFunctionalHom τ (⨁ F)) := by
  classical
  let := Fintype.ofFinite J
  constructor
  · intro φ ψ h
    apply biproduct.hom_ext'
    intro j
    apply (hF j).injective
    rw [cohomologyFunctionalHom_comp, cohomologyFunctionalHom_comp, h]
  · intro ℓ
    choose φ hφ using fun j ↦ (hF j).surjective
      (ℓ.comp (cohomologyMapBaseLinear R X (biproduct.ι F j) n))
    refine ⟨biproduct.desc φ, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (cohomologyBiproductLinearEquiv R F n).symm.surjective x
    rw [cohomologyBiproductLinearEquiv_symm_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (LinearMap.congr_fun
      (cohomologyFunctionalHom_comp τ (biproduct.ι F j) (biproduct.desc φ)) (v j)).symm.trans
        (by rw [biproduct.ι_desc, hφ j, LinearMap.comp_apply])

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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Stalk

/-!
# Monodromy over a field is the Galois action

Let `Ω` be a separable closure of a field `K`. The group `Gal(Ω/K)` acts on the stalk at
`Spec Ω ⟶ Spec K` of an étale sheaf on `Spec K` through the automorphisms `Spec σ` of the geometric
point (`TauCeti.AlgebraicGeometry.Scheme.galoisStalkMap`), and it is the étale
fundamental group at `Spec Ω ⟶ Spec K` by
`CategoryTheory.PreGaloisCategory.toAutContinuousMulEquiv`. For a locally constant sheaf
of finite modules, the image of `σ` acts on the stalk by the monodromy representation as `σ` does
(`TauCeti.FiniteEtaleScheme.monodromyRepresentation_toAutContinuousMulEquiv`).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory
  TauCeti.AlgebraicGeometry.Scheme

universe u

namespace TauCeti.FiniteEtaleScheme

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [IsGalois K Ω]
  {Λ : Type u} [Ring Λ]

/-- **Monodromy over a field is the Galois action.** The image in the étale fundamental group at
`Spec Ω ⟶ Spec K` of `σ ∈ Gal(Ω/K)` acts on the stalk of a locally constant sheaf of finite modules
as `σ` does, through the automorphism `Spec σ` of the geometric point. -/
theorem monodromyRepresentation_toAutContinuousMulEquiv
    (F : FiniteLocallyConstantModuleSheaf (Spec (.of K)) Λ) (σ : Gal(Ω/K))
    (a : (etaleStalk Λ (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj F.obj) :
    monodromyRepresentation _ F (toAutContinuousMulEquiv _ Gal(Ω/K) σ) a =
      (galoisStalkMap K Ω (ModuleCat.{u} Λ) σ).app F.obj a := by
  obtain ⟨X, p, s, rfl⟩ := exists_module_germ_eq F a
  have h : toAutContinuousMulEquiv (fiber (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
      Gal(Ω/K) σ • p = σ • p := by
    rw [toAutContinuousMulEquiv_apply]
    exact toAut_hom_app_apply _ σ p
  rw [monodromyRepresentation_germ, h, germ_def, germ_def]
  refine Eq.trans ?_ (toPresheafFiber_galoisStalkMap_app_apply K Ω _ σ F.obj _ _ s).symm
  congr 3
  -- Both lifts of `Spec Ω ⟶ Spec K` to `X` are the lift given by `p`, precomposed with `Spec σ`.
  refine Over.OverMorphism.ext ((fiberCompInclIso_hom_app_smul_left K Ω X σ p).trans ?_)
  rw [← galoisGeometricPointIso_hom_hom]
  -- `GeometricPoint.toPointFunctor_map_hom_app_left`: a morphism of geometric points acts on lifts
  -- by precomposition. The lift attached to `p` is a lift to `(toEtale _).obj X`, which is `X`.
  rfl

end TauCeti.FiniteEtaleScheme

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Global sections under base change

Bijectivity of the degree-zero cohomology comparison makes pullback of global sections
a scalar extension. The `IsBaseChange` witness gives the basis and functional transport
formulas. Injectivity of the comparison suffices for nonvanishing of a section on which
a linear functional takes the value one, after base change to a nontrivial ring.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (M : X.Modules)

/-- The canonical comparison on global sections when the degree-zero cohomology map is
bijective. -/
def globalSectionsBaseChangeLinearEquiv (h : Function.Bijective (cohomologyBaseChange H M 0)) :
    S ⊗[R] Γ(M, ⊤) ≃ₗ[S] Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
  ((cohomologyZeroBaseLinearEquiv R X M).symm.baseChange R S _ _).trans
    ((LinearEquiv.ofBijective _ h).trans
      (cohomologyZeroBaseLinearEquiv S Y ((Scheme.Modules.pullback g).obj M)))

/-- The comparison multiplies the pullback of a section by the scalar in a pure tensor. -/
@[simp]
theorem globalSectionsBaseChangeLinearEquiv_tmul
    (h : Function.Bijective (cohomologyBaseChange H M 0)) (a : S) (s : Γ(M, ⊤)) :
    globalSectionsBaseChangeLinearEquiv H M h (a ⊗ₜ[R] s) =
      (a • · : Γ((Scheme.Modules.pullback g).obj M, ⊤) → _) (g.pullbackSections M ⊤ s) := by
  obtain ⟨x, rfl⟩ := (cohomologyZeroBaseLinearEquiv R X M).surjective s
  simp only [globalSectionsBaseChangeLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply,
    LinearEquiv.ofBijective_apply, cohomologyBaseChange_tmul, LinearEquiv.map_smul]
  rw [cohomologyZeroBaseLinearEquiv_apply S Y, cohomologyZeroBaseLinearEquiv_apply R X]
  -- Pullback is expressed over the inverse image of top, definitionally the top open.
  exact congrArg (a • · : Γ((Scheme.Modules.pullback g).obj M, ⊤) → _)
    (g.cohomologyZeroEquiv_cohomologyPullback M x)

/-- The comparison sends a unit tensor to the pullback of its section. -/
theorem globalSectionsBaseChangeLinearEquiv_one_tmul
    (h : Function.Bijective (cohomologyBaseChange H M 0)) (s : Γ(M, ⊤)) :
    globalSectionsBaseChangeLinearEquiv H M h ((1 : S) ⊗ₜ[R] s) =
      g.pullbackSections M ⊤ s := by
  exact (globalSectionsBaseChangeLinearEquiv_tmul H M h 1 s).trans (one_smul S _)

/-- The inverse comparison sends a pulled-back section to its unit tensor. -/
@[simp↓]
theorem globalSectionsBaseChangeLinearEquiv_symm_pullbackSections
    (h : Function.Bijective (cohomologyBaseChange H M 0)) (s : Γ(M, ⊤)) :
    (globalSectionsBaseChangeLinearEquiv H M h).symm (g.pullbackSections M ⊤ s) =
      (1 : S) ⊗ₜ[R] s := by
  exact (congrArg (globalSectionsBaseChangeLinearEquiv H M h).symm
    (globalSectionsBaseChangeLinearEquiv_one_tmul H M h s).symm).trans
      ((globalSectionsBaseChangeLinearEquiv H M h).symm_apply_apply _)

/-- Pullback of global sections is scalar extension when the canonical degree-zero
cohomology comparison is bijective. -/
theorem isBaseChange_pullbackSections_of_bijective
    (h : Function.Bijective (cohomologyBaseChange H M 0)) :
    letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
    letI : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
    letI : Module S Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
      inferInstanceAs (Module S Γ((Scheme.Modules.pullback g).obj M, ⊤))
    letI : Module R Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
      Module.compHom _ (algebraMap R S)
    letI : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) :=
      .of_algebraMap_smul fun r s ↦
        (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm
    letI : IsScalarTower S Γ(Y, g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
      .of_algebraMap_smul fun a s ↦
        (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S Y _ a s).symm
    letI : IsScalarTower R S Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ ⊤) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange S (g.pullbackSectionsBaseLinear M ⊤ H.toCommSq) := by
  let N := (Scheme.Modules.pullback g).obj M
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let targetS : Module S Γ(N, g ⁻¹ᵁ ⊤) := inferInstanceAs (Module S Γ(N, ⊤))
  let targetR : Module R Γ(N, g ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R Γ(X, ⊤) Γ(M, ⊤) :=
    .of_algebraMap_smul fun r s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R X M r s).symm
  have : IsScalarTower S Γ(Y, g ⁻¹ᵁ ⊤) Γ(N, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun a s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S Y N a s).symm
  have tower : IsScalarTower R S Γ(N, g ⁻¹ᵁ ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  -- Use the same target action both for the section map and for the scalar extension.
  refine @IsBaseChange.of_equiv R Γ(M, ⊤) Γ(N, g ⁻¹ᵁ ⊤) S _ _ _ _ _ _ targetR targetS tower
    (g.pullbackSectionsBaseLinear M ⊤ H.toCommSq) (globalSectionsBaseChangeLinearEquiv H M h) ?_
  intro s
  exact (globalSectionsBaseChangeLinearEquiv_one_tmul H M h s).trans
    (g.pullbackSectionsBaseLinear_apply M ⊤ H.toCommSq s).symm

/-- A section admitting a functional taking value one stays nonzero after base change
to a nontrivial ring whenever the canonical degree-zero comparison is injective. -/
theorem pullbackSections_ne_zero_of_functional [Nontrivial S]
    (h : Function.Injective (cohomologyBaseChange H M 0)) (s : Γ(M, ⊤))
    (φ : Γ(M, ⊤) →ₗ[R] R) (hs : φ s = 1) : g.pullbackSections M ⊤ s ≠ 0 := by
  intro hzero
  obtain ⟨x, rfl⟩ := (cohomologyZeroBaseLinearEquiv R X M).surjective s
  have htensor : (1 : S) ⊗ₜ[R] x = 0 := by
    apply h
    rw [cohomologyBaseChange_tmul, one_smul, map_zero]
    apply (cohomologyZeroBaseLinearEquiv S Y ((Scheme.Modules.pullback g).obj M)).injective
    rw [map_zero, cohomologyZeroBaseLinearEquiv_apply S Y,
      g.cohomologyZeroEquiv_cohomologyPullback, ← cohomologyZeroBaseLinearEquiv_apply R X]
    exact hzero
  let ψ := (((Algebra.linearMap R S).comp φ).comp
    (cohomologyZeroBaseLinearEquiv R X M).toLinearMap).liftBaseChange S
  exact one_ne_zero (α := S) (by
    simpa only [ψ, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Algebra.linearMap_apply, hs, map_one, one_smul, map_zero] using congrArg ψ htensor)

end TauCeti.AlgebraicGeometry

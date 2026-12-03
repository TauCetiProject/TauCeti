/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.SerreDuality.Coherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FilteredColimit
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian

/-!
# Serre duality through the residue trace for quasi-coherent sheaves

A quasi-coherent sheaf on a proper integral curve is the filtered colimit of its coherent
subsheaves. On a curve with exact constants, codimension-one DVR stalks, and invertible
relative differentials, the residue trace induces Serre duality for all quasi-coherent
coefficients. The proof uses preservation of filtered colimits by first cohomology.

## References

* [The Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2).
* R. Hartshorne, *Algebraic Geometry*, Chapter III, Section 7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order
open _root_.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  (hk : IsIntegrallyClosedIn k X.functionField)

/-- On a proper integral curve with exact constants, codimension-one DVR stalks, and invertible
relative differentials, the residue pairing is bijective for every quasi-coherent sheaf. -/
theorem bijective_residueTraceDualityHom_of_isQuasicoherent (F : X.Modules)
    [F.IsQuasicoherent] :
    Function.Bijective (residueTraceDualityHomOfIsCurveOver hk F) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  let K := F.finiteTypeSubobjectDiagram
  have h (j : F.FiniteTypeSubobjectIndex) :
      Function.Bijective (residueTraceDualityHomOfIsCurveOver hk (K.obj j)) := by
    have := (isPseudoCoherent_of_isLocallyNoetherian (K.obj j)).isFinitePresentation
    exact bijective_residueTraceDualityHom_of_isFinitePresentation hk (K.obj j)
  have hc := bijective_cohomologyFunctionalHom_of_isColimit _
    F.finiteTypeSubobjectIsColimit (fun j ↦ inferInstance) h
  rw [F.finiteTypeSubobjectCocone_pt] at hc
  exact hc

/-- Every functional on first cohomology is induced by a unique morphism to the relative
differentials, by composing its cohomology map with the residue trace. -/
theorem serreDuality_exists_trace (F : X.Modules) [F.IsQuasicoherent]
    (ℓ : Module.Dual k (Scheme.Modules.Cohomology F 1)) :
    ∃! φ : F ⟶ X.relativeDifferentials k, residueTraceDualityHomOfIsCurveOver hk F φ = ℓ :=
  (bijective_residueTraceDualityHom_of_isQuasicoherent hk F).existsUnique ℓ

/-- **Serre duality through the residue trace** on a proper integral curve with exact constants,
codimension-one DVR stalks, and invertible relative differentials. -/
def residueTraceDualityEquiv (F : X.Modules) [F.IsQuasicoherent] :
    (F ⟶ X.relativeDifferentials k) ≃+ Module.Dual k (Scheme.Modules.Cohomology F 1) :=
  AddEquiv.ofBijective (residueTraceDualityHomOfIsCurveOver hk F)
    (bijective_residueTraceDualityHom_of_isQuasicoherent hk F)

@[simp]
theorem residueTraceDualityEquiv_apply (F : X.Modules) [F.IsQuasicoherent]
    (φ : F ⟶ X.relativeDifferentials k) :
    residueTraceDualityEquiv hk F φ = residueTraceDualityHomOfIsCurveOver hk F φ := (rfl)

/-- The inverse is characterized by its residue pairing. -/
@[simp↓]
theorem residueTraceDualityHom_residueTraceDualityEquiv_symm (F : X.Modules) [F.IsQuasicoherent]
    (ℓ : Module.Dual k (Scheme.Modules.Cohomology F 1)) :
    residueTraceDualityHomOfIsCurveOver hk F ((residueTraceDualityEquiv hk F).symm ℓ) = ℓ := by
  rw [← residueTraceDualityEquiv_apply, AddEquiv.apply_symm_apply]

/-- Inverse residue-trace duality recovers a morphism from its residue pairing. -/
@[simp↓]
theorem residueTraceDualityEquiv_symm_residueTraceDualityHom (F : X.Modules) [F.IsQuasicoherent]
    (φ : F ⟶ X.relativeDifferentials k) :
    (residueTraceDualityEquiv hk F).symm (residueTraceDualityHomOfIsCurveOver hk F φ) = φ := by
  rw [← residueTraceDualityEquiv_apply, AddEquiv.symm_apply_apply]

/-- The inverse of residue-trace duality commutes with precomposition by a sheaf morphism. -/
theorem residueTraceDualityEquiv_symm_comp {F G : X.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (α : F ⟶ G) (ℓ : Module.Dual k (Scheme.Modules.Cohomology G 1)) :
    (residueTraceDualityEquiv hk F).symm (ℓ.comp (cohomologyMapBaseLinear k X α 1)) =
      α ≫ (residueTraceDualityEquiv hk G).symm ℓ := by
  apply (bijective_residueTraceDualityHom_of_isQuasicoherent hk F).injective
  rw [residueTraceDualityHom_residueTraceDualityEquiv_symm]
  symm
  calc
    residueTraceDualityHomOfIsCurveOver hk F (α ≫ (residueTraceDualityEquiv hk G).symm ℓ) =
        (residueTraceDualityHomOfIsCurveOver hk G ((residueTraceDualityEquiv hk G).symm ℓ)).comp
          (cohomologyMapBaseLinear k X α 1) :=
      cohomologyFunctionalHom_comp _ α _
    _ = _ := by rw [residueTraceDualityHom_residueTraceDualityEquiv_symm]

end

end TauCeti.AlgebraicGeometry

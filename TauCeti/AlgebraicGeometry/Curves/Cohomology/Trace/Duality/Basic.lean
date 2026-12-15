/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Basic
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Duality.Connected
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.CupDuality
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Disconnected.Basic
import TauCeti.LinearAlgebra.Dual.Pi

/-!
# Serre duality through the ground-field residue trace

Every ground-field-linear form on the first cohomology of a quasi-coherent sheaf on a
smooth proper curve is represented by a unique morphism into the relative differentials. The
canonical ground-field trace uses the connected duality theorem
`bijective_cohomologyFunctionalHom_residueTraceOverGroundFieldOfConnected` on each component.
`clopenCoverProductIso` and `cohomologyConnectedComponentsLinearEquiv`
give the module and cohomology decompositions underlying the assembly.

For an invertible sheaf `L`, the residue cup pairing identifies `H⁰(Ω ⊗ L⁻¹)` with the
ground-field dual of `H¹(L)`. It uses the same functional cup pairing as
`InvertibleSheaf.residueTraceCupPairing` and its perfection theorems.

## References

* J. Tate, *Residues of differentials on curves*, §§3–4.
* The Stacks Project, [Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry Function
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

/-- The pairing of morphisms to relative differentials with first cohomology through
the ground-field residue trace. -/
abbrev groundFieldResidueDualityHom (F : X.Modules) :
    (F ⟶ X.relativeDifferentials k) →+ Module.Dual k (Cohomology F 1) :=
  cohomologyFunctionalHom relativeDifferentialsResidueTraceOverGroundField F

private theorem groundFieldResidueDualityHom_apply_of_not_connected
    (F : X.Modules) (hX : ¬ ConnectedSpace X) (φ : F ⟶ X.relativeDifferentials k)
    (x : Cohomology F 1) :
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    letI := Fintype.ofFinite (ConnectedComponents X)
    groundFieldResidueDualityHom F φ x =
      ∑ C : ConnectedComponents X,
        cohomologyFunctionalHom
          (relativeDifferentialsResidueTraceOverGroundFieldOfConnected
            (k := k) (X := Scheme.Opens.toScheme C.opens))
          ((restrictFunctor (Scheme.Opens.ι C.opens)).obj F)
          ((restrictFunctor (Scheme.Opens.ι C.opens)).map φ ≫
            (relativeDifferentialsRestrictIso k (Scheme.Opens.ι C.opens)).hom)
          (cohomologyConnectedComponentsLinearEquiv k F 1 x C) := by
  classical
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let _ := Fintype.ofFinite (ConnectedComponents X)
  simp only [groundFieldResidueDualityHom, cohomologyFunctionalHom_apply, LinearMap.comp_apply,
    relativeDifferentialsResidueTraceOverGroundField_apply_of_not_connected hX]
  apply Finset.sum_congr rfl
  intro C _
  rw [cohomologyDifferentialsConnectedComponentsLinearEquiv_apply,
    cohomologyConnectedComponentsLinearEquiv_naturality, cohomologyBaseLinearEquivOfIso_apply,
    cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

private theorem bijective_groundFieldResidueDualityHom_of_not_connected
    (F : X.Modules) [F.IsQuasicoherent] (hX : ¬ ConnectedSpace X) :
    Bijective (groundFieldResidueDualityHom (k := k) F) := by
  classical
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let _ := Fintype.ofFinite (ConnectedComponents X)
  let W := X.relativeDifferentials k
  let F' (C : ConnectedComponents X) := (restrictFunctor (Scheme.Opens.ι C.opens)).obj F
  let H := cohomologyConnectedComponentsLinearEquiv k F 1
  let e := (clopenCoverHomEquiv ConnectedComponents.opens ConnectedComponents.iSup_opens
    ConnectedComponents.pairwise_disjoint_opens F W).trans (Equiv.piCongrRight fun C ↦
      (relativeDifferentialsRestrictIso k (Scheme.Opens.ι C.opens)).homToEquiv)
  let T (C : ConnectedComponents X) := cohomologyFunctionalHom
    (relativeDifferentialsResidueTraceOverGroundFieldOfConnected
      (k := k) (X := Scheme.Opens.toScheme C.opens)) (F' C)
  have bij (C : ConnectedComponents X) : Bijective (T C) := by
    have : (F' C).IsQuasicoherent := isQuasicoherent_restrictFunctor (Scheme.Opens.ι C.opens) F
    exact bijective_cohomologyFunctionalHom_residueTraceOverGroundFieldOfConnected (F' C)
  apply TauCeti.bijective_of_sum_component_dualPairings e H
    (fun C ↦ Equiv.ofBijective (T C) (bij C))
  intro φ x
  rw [groundFieldResidueDualityHom_apply_of_not_connected F hX]
  apply Finset.sum_congr rfl
  intro C _
  have he : e φ C = (restrictFunctor (Scheme.Opens.ι C.opens)).map φ ≫
      (relativeDifferentialsRestrictIso k (Scheme.Opens.ι C.opens)).hom := by
    simp only [e, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
      Iso.homToEquiv_apply, clopenCoverHomEquiv_apply]
  rw [Equiv.ofBijective_apply, he]

/-- The ground-field residue pairing is bijective for quasi-coherent coefficients on
every smooth proper curve. -/
theorem bijective_groundFieldResidueDualityHom (F : X.Modules) [F.IsQuasicoherent] :
    Bijective (groundFieldResidueDualityHom (k := k) F) := by
  by_cases h : ConnectedSpace X
  · have := h
    simpa only [groundFieldResidueDualityHom,
      relativeDifferentialsResidueTraceOverGroundField_eq_of_connected] using
      bijective_cohomologyFunctionalHom_residueTraceOverGroundFieldOfConnected (k := k) F
  exact bijective_groundFieldResidueDualityHom_of_not_connected F h

/-- Serre duality through the ground-field residue trace. -/
def groundFieldResidueDualityEquiv (F : X.Modules) [F.IsQuasicoherent] :
    (F ⟶ X.relativeDifferentials k) ≃+ Module.Dual k (Cohomology F 1) :=
  AddEquiv.ofBijective (groundFieldResidueDualityHom F)
    (bijective_groundFieldResidueDualityHom F)

/-- The duality equivalence is induced by the ground-field residue pairing. -/
theorem groundFieldResidueDualityEquiv_apply_eq_groundFieldResidueDualityHom
    (F : X.Modules) [F.IsQuasicoherent]
    (φ : F ⟶ X.relativeDifferentials k) :
    groundFieldResidueDualityEquiv F φ = groundFieldResidueDualityHom F φ := by
  simp only [groundFieldResidueDualityEquiv, AddEquiv.ofBijective_apply]

/-- Pairing the morphism representing a functional recovers that functional. -/
@[simp↓]
theorem groundFieldResidueDualityHom_groundFieldResidueDualityEquiv_symm
    (F : X.Modules) [F.IsQuasicoherent] (ℓ : Module.Dual k (Cohomology F 1)) :
    groundFieldResidueDualityHom F ((groundFieldResidueDualityEquiv F).symm ℓ) = ℓ := by
  rw [← groundFieldResidueDualityEquiv_apply_eq_groundFieldResidueDualityHom,
    AddEquiv.apply_symm_apply]

/-- The duality equivalence evaluates by taking the residue trace after the induced
cohomology map. -/
@[simp]
theorem groundFieldResidueDualityEquiv_apply (F : X.Modules) [F.IsQuasicoherent]
    (φ : F ⟶ X.relativeDifferentials k) (x : Cohomology F 1) :
    groundFieldResidueDualityEquiv F φ x =
      relativeDifferentialsResidueTraceOverGroundField (cohomologyMapBaseLinear k X φ 1 x) :=
  by rw [groundFieldResidueDualityEquiv_apply_eq_groundFieldResidueDualityHom,
    cohomologyFunctionalHom_apply, LinearMap.comp_apply]

/-- Each ground-field-linear form on first cohomology is induced by exactly one morphism
to relative differentials via the residue trace. -/
theorem existsUnique_residueTraceOverGroundField_comp_cohomologyMapBaseLinear_eq
    (F : X.Modules) [F.IsQuasicoherent]
    (ℓ : Module.Dual k (Cohomology F 1)) :
    ∃! φ : F ⟶ X.relativeDifferentials k,
      relativeDifferentialsResidueTraceOverGroundField.comp (cohomologyMapBaseLinear k X φ 1) =
        ℓ := by
  simpa only [groundFieldResidueDualityHom, cohomologyFunctionalHom_apply] using
    (bijective_groundFieldResidueDualityHom (k := k) F).existsUnique ℓ

/-- The inverse duality equivalence commutes with precomposition by a sheaf morphism. -/
theorem groundFieldResidueDualityEquiv_symm_comp {F G : X.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (α : F ⟶ G) (ℓ : Module.Dual k (Cohomology G 1)) :
    (groundFieldResidueDualityEquiv F).symm (ℓ.comp (cohomologyMapBaseLinear k X α 1)) =
      α ≫ (groundFieldResidueDualityEquiv G).symm ℓ :=
  cohomologyFunctionalHom_ofBijective_symm_comp _
    (bijective_groundFieldResidueDualityHom F) (bijective_groundFieldResidueDualityHom G) α ℓ

namespace InvertibleSheaf

/-- The cup pairing into first differential cohomology followed by the ground-field
residue trace. -/
def groundFieldResidueCupPairing (L : InvertibleSheaf X) :
    Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0 →ₗ[k]
      Module.Dual k (Cohomology L.obj 1) :=
  L.cohomologyFunctionalCupPairing relativeDifferentialsResidueTraceOverGroundField

/-- Evaluating the pairing applies the ground-field residue trace to the cup product
after the tensor-dual evaluation. -/
@[simp]
theorem groundFieldResidueCupPairing_apply_apply (L : InvertibleSheaf X)
    (s : Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0) (x : Cohomology L.obj 1) :
    L.groundFieldResidueCupPairing s x =
      relativeDifferentialsResidueTraceOverGroundField
        (cohomologyMapBaseLinear k X (L.tensorDualEvaluation (X.relativeDifferentials k)) 1
          (cohomologyCupZeroLeft k _ L.obj 1 s x)) :=
  L.cohomologyFunctionalCupPairing_apply_apply _ s x

/-- The cup pairing is the residue pairing of the corresponding morphism to differentials. -/
theorem groundFieldResidueCupPairing_apply_eq_groundFieldResidueDualityHom
    (L : InvertibleSheaf X)
    (s : Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0) :
    L.groundFieldResidueCupPairing s =
      groundFieldResidueDualityHom L.obj (L.cohomologyZeroTensorDualEquivHom _ s) :=
  L.cohomologyFunctionalCupPairing_apply_eq_cohomologyFunctionalHom _ s

/-- The ground-field residue cup pairing identifies `H⁰(Ω ⊗ L⁻¹)` with the ground-field
dual of `H¹(L)`. -/
def groundFieldResidueCupEquiv (L : InvertibleSheaf X) :
    Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0 ≃ₗ[k]
      Module.Dual k (Cohomology L.obj 1) :=
  LinearEquiv.ofBijective L.groundFieldResidueCupPairing
    (L.bijective_cohomologyFunctionalCupPairing _ (bijective_groundFieldResidueDualityHom L.obj))

/-- The equivalence evaluates by the ground-field residue cup pairing. -/
@[simp]
theorem groundFieldResidueCupEquiv_apply (L : InvertibleSheaf X)
    (s : Cohomology (X.relativeDifferentials k ⊗ L.dual.obj) 0) :
    L.groundFieldResidueCupEquiv s = L.groundFieldResidueCupPairing s := (rfl)

/-- The cup pairing of the class representing a functional recovers that functional. -/
@[simp↓]
theorem groundFieldResidueCupPairing_groundFieldResidueCupEquiv_symm
    (L : InvertibleSheaf X) (ℓ : Module.Dual k (Cohomology L.obj 1)) :
    L.groundFieldResidueCupPairing (L.groundFieldResidueCupEquiv.symm ℓ) = ℓ := by
  rw [← groundFieldResidueCupEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The ground-field residue cup pairing is also perfect in the degree-one argument. -/
theorem bijective_groundFieldResidueCupPairing_flip (L : InvertibleSheaf X) :
    Bijective (L.groundFieldResidueCupPairing (k := k)).flip := by
  have := finiteDimensional_cohomology_of_smooth (k := k) L.obj 1
  exact LinearMap.flip_bijective_iff₂.mpr (L.groundFieldResidueCupEquiv (k := k)).bijective

end InvertibleSheaf

end TauCeti.AlgebraicGeometry

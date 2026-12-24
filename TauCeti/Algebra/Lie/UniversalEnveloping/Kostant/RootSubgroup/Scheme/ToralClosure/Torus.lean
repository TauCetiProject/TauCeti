/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.Torus

/-!
# The weight torus inside the Kostant toral closure

The Kostant toral closure is generated scheme-theoretically by represented root subgroups and a
represented split torus. This file proves that, when the weights span the character lattice, the
factored torus morphism into that closure is itself a closed immersion. It therefore packages the
split torus as a closed subgroup scheme of the assembled carrier, rather than only as a morphism
to it.

The proof compares two constructions of the diagonal weight representation: the coordinate-map
construction used by the toral closure and the comodule construction, which has a closed-immersion
criterion. Since the inclusion of the toral closure in `GL_n` is a closed immersion, closedness
descends from their composite to the factored torus.

For Chevalley weight data this gives the closed embedding of the torus that a pinning on the
assembled carrier requires; identifying it as a maximal torus and constructing the compatible Borel
subgroup are not treated here.

## Main declarations

* `TauCeti.UniversalEnvelopingAlgebra.isClosedImmersion_kostantWeightTorusToToral`: spanning
  weights make the factored weight torus a closed immersion.
* `TauCeti.UniversalEnvelopingAlgebra.kostantWeightTorusInToral`: the corresponding closed
  subgroup scheme of the Kostant toral closure.

* `TauCeti.UniversalEnvelopingAlgebra.isIso_kostantWeightTorusToToral_of_isEmpty`: without root
  vectors, spanning weights make the factored weight torus an isomorphism.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
* R. W. Carter, *Simple Groups of Lie Type*, §§4.4 and 7.1.
-/

public section

open AlgebraicGeometry CategoryTheory TensorProduct WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.UniversalEnvelopingAlgebra

universe u w

-- Match tensor products to the `ℤ`-algebra structure used by scalar extension.
attribute [local instance high] Algebra.toModule

section WeightTorusComparison

variable {κ : Type} {V : Type} [AddCommGroup V] (M : AddSubgroup V)
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (wt : Fin n → κ → ℤ)

private theorem weightTorusCoordinateMap_eq_diagonalCoordinateMap [Fintype κ] :
    GeneralLinear.weightTorusCoordinateMap (R := ℤ) wt =
      CommHopfAlgCat.ofHom (DiagonalizableGroup.diagonalCoordinateMap b
        fun x => SplitTorus.weightCharacter (wt x)) := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro x
  have hAlg :
      (GeneralLinear.weightTorusCoordinateMap (R := ℤ) wt).hom.toAlgHom =
        (CommHopfAlgCat.ofHom (DiagonalizableGroup.diagonalCoordinateMap b
          fun y => SplitTorus.weightCharacter (wt y))).hom.toAlgHom := by
    apply GeneralLinear.coordinateHopfAlgebra_algHom_ext ℤ n
    intro i j
    let H := MonoidAlgebra ℤ (SplitTorus.characterGroup κ)
    let p : WithConv (H →ₐ[ℤ] H) := toConv (AlgHom.id ℤ H)
    have hmap := GeneralLinear.mapPointsFunctor_weightTorusCoordinateMap_app wt
      (CommAlgCat.of ℤ H) p
    have hleft := congrArg (fun q =>
        ((GeneralLinear.pointsMulEquiv n q : Matrix.GeneralLinearGroup (Fin n) H) :
          Matrix (Fin n) (Fin n) H) i j) hmap
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      GeneralLinear.pointsMulEquiv_diagonalTorusPoints] at hleft
    rw [GeneralLinear.pointsMulEquiv_apply,
      GeneralLinear.pointToGeneralLinear_apply] at hleft
    -- The point-evaluation lemmas leave `hleft` behind the `pointsMulEquiv` wrapper;
    -- expose the underlying coordinate-algebra application used by `hAlg`.
    change (GeneralLinear.weightTorusCoordinateMap wt).hom.toAlgHom
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv ℤ n
          (GeneralLinear.coordinateRingMap ℤ n (MvPolynomial.X (i, j)))) = _ at hleft
    -- `BialgHom.ext` presents the right side through `CommHopfAlgCat.ofHom`; expose its
    -- underlying algebra homomorphism so `diagonalCoordinateMap_X` can rewrite it.
    change _ = DiagonalizableGroup.diagonalCoordinateMap b
      (fun y => SplitTorus.weightCharacter (wt y))
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv ℤ n
          (GeneralLinear.coordinateRingMap ℤ n (MvPolynomial.X (i, j))))
    rw [DiagonalizableGroup.diagonalCoordinateMap_X]
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, ↓reduceIte] at hleft
      rw [GeneralLinear.diagonalTorusCoordinates_pointsMap_weightCharacterMap_id wt i] at hleft
      simpa using hleft
    · simp only [Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, hij, ↓reduceIte] at hleft
      simpa [Matrix.diagonal_apply_ne _ hij] using hleft
  exact DFunLike.congr_fun hAlg x

private theorem weightTorusRepresentation_eq_weightTorus [Fintype κ] :
    weightTorusRepresentation b wt = GeneralLinear.weightTorus (R := ℤ) wt := by
  rw [weightTorusRepresentation_def, DiagonalizableGroup.diagonalGroupSchemeHom_def,
    GeneralLinear.weightTorus_def,
    weightTorusCoordinateMap_eq_diagonalCoordinateMap (M := M) b wt]

end WeightTorusComparison

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {I : Type w} {κ : Type} [Finite κ]
variable {V : Type} [AddCommGroup V] [Module ℚ V]

variable (e : I → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ m ∈ M, ρ u m ∈ M)
variable (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
variable (wt : Fin n → κ → ℤ)

/-- **Spanning weights embed the represented split torus as a closed subgroup of the Kostant
toral closure.** -/
theorem isClosedImmersion_kostantWeightTorusToToral
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) :
    IsClosedImmersion
      (kostantWeightTorusToToral e h ρ M hM hnil b wt).hom.hom.left := by
  classical
  let _ := Fintype.ofFinite κ
  have hcomp : IsClosedImmersion
      ((kostantWeightTorusToToral e h ρ M hM hnil b wt ≫
        kostantToralGroupSchemeι e h ρ M hM hnil b wt).hom.hom.left) := by
    rw [kostantWeightTorusToToral_comp_ι,
      ← weightTorusRepresentation_eq_weightTorus (M := M) b wt]
    exact isClosedImmersion_weightTorusRepresentation b wt hwt
  exact @IsClosedImmersion.of_comp _ _ _
    (kostantWeightTorusToToral e h ρ M hM hnil b wt).hom.hom.left
    (kostantToralGroupSchemeι e h ρ M hM hnil b wt).hom.hom.left hcomp inferInstance

/-- The split weight torus, with spanning weights, as a closed subgroup scheme of the Kostant
toral closure. -/
noncomputable def kostantWeightTorusInToral
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) :
    ClosedSubgroupScheme (kostantToralGroupScheme e h ρ M hM hnil b wt) :=
  have _ := isClosedImmersion_kostantWeightTorusToToral e h ρ M hM hnil b wt hwt
  ClosedSubgroupScheme.mk (kostantWeightTorusToToral e h ρ M hM hnil b wt)

/-- The underlying subobject of the closed weight torus in the toral closure is represented by
the factored weight-torus morphism. -/
@[simp]
theorem coe_kostantWeightTorusInToral
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) :
    let _ := isClosedImmersion_kostantWeightTorusToToral e h ρ M hM hnil b wt hwt
    (kostantWeightTorusInToral e h ρ M hM hnil b wt hwt).val =
      Subobject.mk (kostantWeightTorusToToral e h ρ M hM hnil b wt) := by
  have _ := isClosedImmersion_kostantWeightTorusToToral e h ρ M hM hnil b wt hwt
  rw [kostantWeightTorusInToral]
  exact ClosedSubgroupScheme.coe_mk _

/-- **Without root subgroups the toral closure is the torus**: if there are no root vectors and the
weights span the character lattice, then the factored weight torus is an isomorphism. -/
theorem isIso_kostantWeightTorusToToral_of_isEmpty [IsEmpty I]
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) :
    IsIso (kostantWeightTorusToToral e h ρ M hM hnil b wt) := by
  have hsurj := GeneralLinear.weightTorusCoordinateMap_surjective (R := ℤ) wt hwt
  -- There is no condition from the roots, so the defining ideal is the kernel of the torus
  -- coordinate map.
  have hker : HopfIdeal.kerOfSurjective _ hsurj =
      kostantToralDefiningIdeal e h ρ M hM hnil b wt := by
    refine le_antisymm ((le_kostantToralDefiningIdeal_iff e h ρ M hM hnil b wt _).2
      ⟨isEmptyElim, (HopfIdeal.kerOfSurjective_toIdeal _ hsurj).le⟩)
      (HopfIdeal.toIdeal_le_toIdeal.1 ?_)
    rw [HopfIdeal.kerOfSurjective_toIdeal]
    exact kostantToralDefiningIdeal_toIdeal_le_torus_ker e h ρ M hM hnil b wt
  have hiso : kostantWeightTorusToralCoordinateMap e h ρ M hM hnil b wt =
      (CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq _ hsurj hker).hom :=
    CommHopfAlgCat.mkQuotient_hom_ext (by
      rw [mkQuotient_comp_kostantWeightTorusToralCoordinateMap,
        CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom])
  rw [kostantWeightTorusToToral_def, hiso]
  infer_instance

end TauCeti.UniversalEnvelopingAlgebra

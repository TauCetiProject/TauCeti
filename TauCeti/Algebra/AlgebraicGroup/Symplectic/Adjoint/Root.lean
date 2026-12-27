/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Adjoint.WeightSpace
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Line

/-!
# The nontrivial adjoint weights of the symplectic diagonal torus

The nontrivial weights of the diagonal torus of `Sp₂ₘ` on the Lie algebra of `Sp₂ₘ` are exactly the
roots of the type `Cₘ` root datum `TauCeti.Symplectic.diagonalRootDatum`. The result holds over
every nontrivial commutative ring, including characteristic two, where some brackets of root vectors
vanish but no root vector does.

## Main results

* `TauCeti.Symplectic.ofAdd_root_mem_nontrivialAdjointWeights`: every root is a nontrivial adjoint
  weight, with the Chevalley root vector as a weight vector
  (`TauCeti.Symplectic.cotangentLinearEquiv_symm_rootVector_mem_adjointWeightSpace`).
* `TauCeti.Symplectic.mem_nontrivialAdjointWeights_iff_exists_root` and
  `TauCeti.Symplectic.range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights`: there are no
  other nontrivial adjoint weights.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§21.1 and 24.6.
* The general-linear and special-linear cases are in
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint` and
  `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Adjoint`.
-/

public section

namespace TauCeti.Symplectic

universe u

variable {R : Type u} [CommRing R] {m : ℕ}

/-- The coordinate weights which index the entries of a type-C root line are the standard weights of
the diagonal torus. -/
theorem pairedCoordinateWeight_eq_diagonalTorusWeight (i : Fin m ⊕ Fin m) :
    pairedCoordinateWeight.{u} i = diagonalTorusWeight i := by
  cases i <;> simp [Finsupp.single_neg]

/-- **The Chevalley root vector of a type-C root is a weight vector** of the diagonal torus for the
corresponding character. -/
theorem cotangentLinearEquiv_symm_rootVector_mem_adjointWeightSpace
    (root : GLSymplecticFin.RootSubgroupIndex m) :
    (Derivation.cotangentLinearEquiv (B := R)).symm (rootVector (R := R) (B := R) root) ∈
      Derivation.adjointWeightSpace (diagonalTorusCoordinateMap (R := R) (m := m)).hom
        (Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root)) := by
  rw [mem_adjointWeightSpace_iff]
  intro i j hij
  rw [LinearEquiv.apply_symm_apply, tangentMatrix_rootVector]
  apply root.tangentMatrix_apply_eq_zero_of_int_eq_zero
  apply (tangentMatrix_apply_eq_zero_iff_root_ne.{u} root i j).mpr
  rw [pairedCoordinateWeight_eq_diagonalTorusWeight i,
    pairedCoordinateWeight_eq_diagonalTorusWeight j]
  exact fun h ↦ hij (congrArg Multiplicative.ofAdd h.symm)

/-- A type-C root is a nontrivial adjoint weight of the diagonal torus. -/
theorem ofAdd_root_mem_nontrivialAdjointWeights [Nontrivial R]
    (root : GLSymplecticFin.RootSubgroupIndex m) :
    Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root) ∈
      Derivation.nontrivialAdjointWeights
        (diagonalTorusCoordinateMap (R := R) (m := m)).hom := by
  rw [Derivation.mem_nontrivialAdjointWeights]
  refine ⟨by simpa only [ne_eq, ofAdd_eq_one] using (diagonalRootDatum.{u} m).ne_zero root,
    fun hbot ↦ rootVector_ne_zero (R := R) (B := R) root ?_⟩
  have hv := cotangentLinearEquiv_symm_rootVector_mem_adjointWeightSpace (R := R) root
  rwa [hbot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hv

/-- **The nontrivial adjoint weights of the symplectic diagonal torus are the type-C roots.** -/
theorem mem_nontrivialAdjointWeights_iff_exists_root [Nontrivial R]
    (α : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :
    α ∈ Derivation.nontrivialAdjointWeights
        (diagonalTorusCoordinateMap (R := R) (m := m)).hom ↔
      ∃ root : GLSymplecticFin.RootSubgroupIndex m,
        α = Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hα, hspace⟩ := Derivation.mem_nontrivialAdjointWeights.mp h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hspace
    -- A nonzero weight vector has a nonzero matrix entry, whose position determines the weight.
    have hmatrix : (tangentMatrix m (Derivation.cotangentLinearEquiv (B := R) x) :
        Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) ≠ 0 := by
      intro hz
      apply hx0
      apply (Derivation.cotangentLinearEquiv (B := R)).injective
      apply (tangentLieEquivSp (R := R) (B := R) m).injective
      apply Subtype.ext
      simpa only [LieEquiv.coe_toLieHom, tangentLieEquivSp_apply (R := R) (B := R),
        map_zero, ZeroMemClass.coe_zero] using hz
    obtain ⟨i, j, hij⟩ : ∃ i j,
        (tangentMatrix m (Derivation.cotangentLinearEquiv (B := R) x) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) i j ≠ 0 := by
      by_contra! hz
      exact hmatrix (Matrix.ext hz)
    have hweight := ofAdd_diagonalTorusWeight_sub_eq_of_mem_adjointWeightSpace_of_apply_ne_zero
      hx hij
    have hdiff : diagonalTorusWeight i - diagonalTorusWeight j ≠ 0 := by
      intro hz
      rw [hz, ofAdd_zero] at hweight
      exact hα hweight.symm
    obtain ⟨root, hroot⟩ := exists_root_eq_pairedCoordinateWeight_sub.{u} i j
      (by simpa only [pairedCoordinateWeight_eq_diagonalTorusWeight] using hdiff)
    refine ⟨root, ?_⟩
    rw [hroot, pairedCoordinateWeight_eq_diagonalTorusWeight,
      pairedCoordinateWeight_eq_diagonalTorusWeight, hweight]
  · rintro ⟨root, rfl⟩
    exact ofAdd_root_mem_nontrivialAdjointWeights root

/-- The roots of the type-C diagonal root datum are precisely the nontrivial adjoint weights of the
diagonal torus of `Sp₂ₘ`. -/
theorem range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights [Nontrivial R] :
    Set.range (fun root : GLSymplecticFin.RootSubgroupIndex m ↦
        Multiplicative.ofAdd ((diagonalRootDatum.{u} m).root root)) =
      Derivation.nontrivialAdjointWeights
        (diagonalTorusCoordinateMap (R := R) (m := m)).hom := by
  ext α
  rw [Set.mem_range, mem_nontrivialAdjointWeights_iff_exists_root]
  exact exists_congr fun _ ↦ eq_comm

end TauCeti.Symplectic

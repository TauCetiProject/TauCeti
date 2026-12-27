/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange

/-!
# Base change of faithful comodules

Let `M` be a finite free comodule over a commutative Hopf algebra `H`. After extending both the
coefficient Hopf algebra and `M` along a morphism of commutative rings, the coordinate morphism of
the extended comodule is the scalar extension of the original coordinate morphism, transported
through the canonical base-change isomorphism for `O(GLₙ)`.

Consequently, scalar extension preserves faithful comodules: surjectivity of the coordinate
morphism survives base change.

## Main declarations

* `TauCeti.Comodule.coordinateBialgHom_baseChange`: compatibility of the coordinate morphism with
  scalar extension.
* `TauCeti.Comodule.coordinateBialgHom_baseChange_surjective`: if the coordinate morphism is
  surjective, so is that of the scalar extension, with no restriction on universes.
* `TauCeti.Comodule.IsFaithful.baseChange`: a faithful finite free comodule remains faithful after
  scalar extension.

## References

* J. S. Milne, *Algebraic Groups* (2017), Remarks 4.1 and 4.8.

This transports the faithful representation used to prove base-change invariance of geometric
unipotence.
-/

public section

open CategoryTheory Module
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v

noncomputable section

/-- **Scalar extension preserves closed immersions into `GLₙ`**: if the coordinate morphism of a
comodule in the basis `b` is surjective, so is that of the scalar extension in the extended basis.
The base rings, the Hopf algebra and the comodule may lie in independent universes. -/
theorem coordinateBialgHom_baseChange_surjective {R A H M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [CommRing H] [HopfAlgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M]
    {n : ℕ} {b : Basis (Fin n) R M} (hb : Function.Surjective (coordinateBialgHom (H := H) b)) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    Function.Surjective (coordinateBialgHom (H := A ⊗[R] H) (b.baseChange A)) := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := M) A
  -- The range is a subalgebra stable under the antipode; pull it back along `h ↦ 1 ⊗ h`.
  let S : Subalgebra A (A ⊗[R] H) :=
    (coordinateBialgHom (H := A ⊗[R] H) (b.baseChange A)).toAlgHom.range
  let S' : Subalgebra R H :=
    (S.restrictScalars R).comap (Algebra.TensorProduct.includeRight : H →ₐ[R] A ⊗[R] H)
  have hS : (coordinateBialgHom (H := H) b).toAlgHom.range ≤ S' := by
    rw [← Algebra.map_top, ← GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X,
      AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    -- The generic entry and its antipode map to the entry of the coefficient matrix, resp. to its
    -- antipode, and both are compatible with scalar extension.
    have hX (i j : Fin n) : coordinateBialgHom (H := A ⊗[R] H) (b.baseChange A)
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv A n
          (GeneralLinear.coordinateRingMap A n (MvPolynomial.X (i, j)))) =
        1 ⊗ₜ[R] coefficientMatrix (C := H) b i j := by
      rw [coordinateBialgHom_X, coefficientMatrix_baseChange, Matrix.map_apply,
        TensorProduct.mk_apply]
    rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩, rfl⟩
    · exact ⟨_, (hX i j).trans (congrArg _ (coordinateBialgHom_X b i j).symm)⟩
    · refine ⟨HopfAlgebra.antipode A _,
        ((BialgHomClass.map_antipode _ _).trans (congrArg _ (hX i j))).trans ?_⟩
      rw [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
        HopfAlgebra.antipode_one, ← coordinateBialgHom_X b i j, ← BialgHomClass.map_antipode]
      -- The bialgebra morphism is applied through its underlying algebra morphism on the right.
      exact (Algebra.TensorProduct.includeRight_apply _).symm
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨⟨x', rfl⟩, y', rfl⟩ := And.intro hx hy
    exact ⟨x' + y', map_add _ _ _⟩
  | tmul a h =>
    obtain ⟨z, hz⟩ : (1 : A) ⊗ₜ[R] h ∈ S := hS (hb h)
    refine ⟨a • z, (map_smul _ a z).trans ((congrArg (a • ·) hz).trans ?_)⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable {k H M : Type u} {K : Type max u v} [CommRing k] [CommRing K] [Algebra k K]
variable [CommRing H] [HopfAlgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The coordinate morphism of a base-changed comodule is the scalar extension of its original
coordinate morphism, after identifying the scalar extension of `O(GLₙ)` with `O(GLₙ)` over the
new base. -/
theorem coordinateBialgHom_baseChange {d : ℕ} (b : Basis (Fin d) k M) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    coordinateBialgHom (H := K ⊗[k] H) (b.baseChange K) =
      ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K d).inv ≫
        CommHopfAlgCat.baseChangeMap (K := K)
          (CommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b))).hom := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  apply BialgHom.ext
  intro z
  have hAlg :
      (coordinateBialgHom (H := K ⊗[k] H) (b.baseChange K)).toAlgHom =
        (((GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K d).inv ≫
          CommHopfAlgCat.baseChangeMap (K := K)
            (CommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b))).hom).toAlgHom := by
    apply GeneralLinear.coordinateHopfAlgebra_algHom_ext K d
    intro i j
    erw [coordinateBialgHom_X]
    rw [coefficientMatrix_baseChange, Matrix.map_apply]
    have hx := GeneralLinear.coordinateHopfAlgebraBaseChangeMap_X k K d
      (CommHopfAlgCat.of k H) (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.of k H))
      (CommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b))
      (Iso.refl _) i j
    have hx' := hx.symm
    simp only [Iso.refl_hom, Category.comp_id, CommHopfAlgCat.hom_comp,
      CommHopfAlgCat.hom_ofHom, BialgHom.comp_apply, coordinateBialgHom_X] at hx'
    -- Remove the categorical identity and `ofHom` wrappers so the bialgebra tensor map can be
    -- compared with the algebra tensor map stored in the target `AlgHom`.
    change (1 : K) ⊗ₜ[k] coefficientMatrix (C := H) b i j =
      (Bialgebra.TensorProduct.map (BialgHom.id K K)
        (coordinateBialgHom (H := H) b)).toAlgHom
          ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso k K d).inv.hom.toAlgHom
            (GeneralLinear.coordinateHopfAlgebraAlgEquiv K d
              (GeneralLinear.coordinateRingMap K d (MvPolynomial.X (i, j))))) at hx'
    rw [Bialgebra.TensorProduct.map_toAlgHom] at hx'
    exact hx'
  exact DFunLike.congr_fun hAlg z

namespace IsFaithful

/-- Scalar extension of the coefficient Hopf algebra and underlying module preserves a faithful
finite free comodule. -/
theorem baseChange (hM : IsFaithful (k := k) (H := H) (V := M)) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    IsFaithful (k := K) (H := K ⊗[k] H) (V := K ⊗[k] M) := by
  obtain ⟨d, b, hb⟩ := isFaithful_def.mp hM
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  exact (coordinateBialgHom_surjective_iff_isFaithful _).mp <|
    coordinateBialgHom_baseChange_surjective <|
      (isClosedImmersion_coordinateGroupSchemeHom_iff b).mp hb

end IsFaithful

end

end TauCeti.Comodule

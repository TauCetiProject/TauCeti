/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Matrix.BaseChange
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.LinearAlgebra.Matrix.Determinant.AlgebraEndomorphism

/-!
# Determinants read in matrix splittings

A **matrix splitting** of an `A`-algebra `R` over a commutative `A`-algebra `S` is an `S`-algebra
isomorphism `e : S ⊗[A] R ≃ₐ[S] Matrix n n S`. Two splittings over the same ring differ by an
automorphism of a matrix algebra, which preserves the determinant (`TauCeti.det_apply_matrix`). So
the determinant `(e x).det` of an element `x : S ⊗[A] R` does not depend on the splitting.

## Main results

* `AlgEquiv.map_det_apply_eq_det_apply_map`: the determinants read in two splittings correspond
  under any algebra map between their base rings.
* `AlgEquiv.exists_algebraMap_eq_det_apply`: **faithfully flat descent of the determinant**. For
  `x : S ⊗[A] R`, the determinant of `x` read in a splitting over a faithfully flat `S`-algebra
  comes from `S`.

## References

* A. Grothendieck, *Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses*,
  Séminaire Bourbaki 290, 1964/65, §5.13, pp. 212–213.
-/

public section

open scoped TensorProduct

namespace AlgEquiv

variable {A R n : Type*} [CommSemiring A] [Semiring R] [Algebra A R] [Fintype n] [DecidableEq n]

/-- The determinants read in two splittings correspond under any algebra map between their base
rings. -/
theorem map_det_apply_eq_det_apply_map {S T : Type*} [CommRing S] [Algebra A S] [CommRing T]
    [Algebra A T] (e : S ⊗[A] R ≃ₐ[S] Matrix n n S) (e' : T ⊗[A] R ≃ₐ[T] Matrix n n T)
    (φ : S →ₐ[A] T) (x : S ⊗[A] R) :
    φ (e x).det = (e' (Algebra.TensorProduct.map φ (AlgHom.id A R) x)).det := by
  obtain ⟨e₁, he₁⟩ := e.exists_apply_map_eq_map_apply φ
  have h := TauCeti.det_apply_matrix (e₁.symm.trans e')
    (e₁ (Algebra.TensorProduct.map φ (AlgHom.id A R) x))
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [h, he₁]
  exact φ.toRingHom.map_det (e x)

/-- **The determinant descends along a faithfully flat extension**: if `D` is a faithfully flat
`S`-algebra and `e` is a splitting of `R` over `D`, then for `x : S ⊗[A] R` the determinant of `x`
read in `e` comes from `S`. -/
theorem exists_algebraMap_eq_det_apply {S D : Type*} [CommRing S] [Algebra A S] [CommRing D]
    [Algebra S D] [Algebra A D] [IsScalarTower A S D] [Module.FaithfullyFlat S D]
    (e : D ⊗[A] R ≃ₐ[D] Matrix n n D) (x : S ⊗[A] R) :
    ∃ s : S, algebraMap S D s =
      (e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S D) (AlgHom.id A R) x)).det := by
  let p₁ : D →ₐ[A] D ⊗[S] D := Algebra.TensorProduct.includeLeft
  let p₂ : D →ₐ[A] D ⊗[S] D :=
    (Algebra.TensorProduct.includeRight : D →ₐ[S] D ⊗[S] D).restrictScalars A
  obtain ⟨e', -⟩ := e.exists_apply_map_eq_map_apply p₁
  have hp : p₁.comp (IsScalarTower.toAlgHom A S D) = p₂.comp (IsScalarTower.toAlgHom A S D) := by
    ext s
    simp [p₁, p₂, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  refine ((Algebra.IsEffective.of_faithfullyFlat S D) _).mp ?_
  rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero]
  refine (e.map_det_apply_eq_det_apply_map e' p₁ _).trans
    (Eq.trans ?_ (e.map_det_apply_eq_det_apply_map e' p₂ _).symm)
  simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hp]

end AlgEquiv

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* `AlgEquiv.apply_eq_det_apply_map_of_algebraMap_eq_det`: a determinant descended through one
  splitting over a faithfully flat `S`-algebra agrees with the determinant read in
  every splitting over every `S`-algebra.

## References

* A. Grothendieck, *Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses*,
  Séminaire Bourbaki 290, 1964/65, §5.13, pp. 212–213.
-/

public section

open scoped TensorProduct

namespace AlgEquiv

variable {A R n : Type*} [CommSemiring A] [Semiring R] [Algebra A R] [Fintype n] [DecidableEq n]

/-- The determinants read in two splittings, with possibly different index types, correspond under
any algebra map between their base rings. -/
theorem map_det_apply_eq_det_apply_map {m S T : Type*} [Fintype m] [DecidableEq m] [CommRing S]
    [Algebra A S] [CommRing T] [Algebra A T] (e : S ⊗[A] R ≃ₐ[S] Matrix n n S)
    (e' : T ⊗[A] R ≃ₐ[T] Matrix m m T) (φ : S →ₐ[A] T) (x : S ⊗[A] R) :
    φ (e x).det = (e' (Algebra.TensorProduct.map φ (AlgHom.id A R) x)).det := by
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim _ _
  obtain ⟨e₁, he₁⟩ := e.exists_apply_map_eq_map_apply φ
  -- the two splittings over `T` have index types of the same cardinality
  have hcard : Fintype.card n = Fintype.card m := by
    have h := (e₁.symm.trans e').toLinearEquiv.finrank_eq
    simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at h
    exact Nat.mul_self_inj.mp h
  let r := Matrix.reindexAlgEquiv T T (Fintype.equivOfCardEq hcard)
  have h := TauCeti.det_apply_matrix (r.symm.trans (e₁.symm.trans e'))
    (r (e₁ (Algebra.TensorProduct.map φ (AlgHom.id A R) x)))
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
  rw [h, Matrix.det_reindexAlgEquiv, he₁]
  rw [← AlgHom.coe_toRingHom φ, RingHom.map_det, RingHom.mapMatrix_apply]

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
    apply AlgHom.toRingHom_injective
    -- Passing to ring homs forgets the scalar restriction on p₂ and turns
    -- IsScalarTower.toAlgHom into algebraMap, leaving the two inclusion maps.
    exact Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  -- the determinant has the same image under the two maps `D → D ⊗[S] D`
  have h : p₁ (e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S D) (AlgHom.id A R) x)).det =
      p₂ (e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S D) (AlgHom.id A R) x)).det := by
    rw [e.map_det_apply_eq_det_apply_map e' p₁, e.map_det_apply_eq_det_apply_map e' p₂]
    simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hp]
  refine ((Algebra.IsEffective.of_faithfullyFlat S D) _).mp ?_
  rw [Algebra.TensorProduct.includeLeftSubRight_apply, sub_eq_zero]
  simpa only [p₁, p₂, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply] using h

/-- **A descended determinant agrees with every splitting**: let `D` be a faithfully flat
`S`-algebra and `e₁` a splitting of `R` over `D`. If `s : S` maps to the determinant of
`x : S ⊗[A] R` read in `e₁`, then for every splitting `e` over every `S`-algebra `T`, given by
`ψ : S →ₐ[A] T`, the image of `s` in `T` is the determinant of `x` read in `e`. -/
theorem apply_eq_det_apply_map_of_algebraMap_eq_det {S D T m : Type*} [CommRing S] [Algebra A S]
    [CommRing D] [Algebra S D] [Algebra A D] [IsScalarTower A S D] [Module.FaithfullyFlat S D]
    [CommRing T] [Algebra A T] [Fintype m] [DecidableEq m] {x : S ⊗[A] R} {s : S}
    (e₁ : D ⊗[A] R ≃ₐ[D] Matrix n n D)
    (hs : algebraMap S D s =
      (e₁ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S D) (AlgHom.id A R) x)).det)
    (ψ : S →ₐ[A] T) (e : T ⊗[A] R ≃ₐ[T] Matrix m m T) :
    ψ s = (e (Algebra.TensorProduct.map ψ (AlgHom.id A R) x)).det := by
  let := ψ.toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  -- Compare the splittings over the faithfully flat extension of T obtained from D.
  let ι : T →ₐ[A] T ⊗[S] D := Algebra.TensorProduct.includeLeft
  let Θ : D →ₐ[A] T ⊗[S] D :=
    (Algebra.TensorProduct.includeRight : D →ₐ[S] T ⊗[S] D).restrictScalars A
  have hΘ : Θ.comp (IsScalarTower.toAlgHom A S D) = ι.comp ψ := by
    apply AlgHom.toRingHom_injective
    -- On ring homs, Θ forgets its scalar restriction and ψ is the structure map S → T.
    exact Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  obtain ⟨e₂, -⟩ := e.exists_apply_map_eq_map_apply ι
  apply FaithfulSMul.algebraMap_injective T (T ⊗[S] D)
  have hι : ⇑(algebraMap T (T ⊗[S] D)) = ι := by
    ext
    simp [ι]
  rw [hι]
  calc ι (ψ s) = Θ (algebraMap S D s) := by
        simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] using
          (DFunLike.congr_fun hΘ s).symm
    _ = (e₂ (Algebra.TensorProduct.map (ι.comp ψ) (AlgHom.id A R) x)).det := by
      rw [hs, e₁.map_det_apply_eq_det_apply_map e₂ Θ]
      simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hΘ, AlgHom.comp_id]
    _ = ι (e (Algebra.TensorProduct.map ψ (AlgHom.id A R) x)).det := by
      rw [e.map_det_apply_eq_det_apply_map e₂ ι]
      simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

end AlgEquiv

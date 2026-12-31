/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ComplexConjugation

/-!
# Archimedean components of the absolute global Artin map

Let `K` be a number field and let `F` be a completion at an infinite place. An embedding of
algebraic closures over `K` gives the homomorphism `Field.absoluteGaloisGroup.mapOfAlgebra K F`.
The absolute global Artin symbol of a class supported at this place is the image in `G_K^ab`
of any representative of its archimedean Artin symbol
(`absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt`).

The general criterion `absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict` reduces
this identity to its restrictions to finite abelian extensions, where it follows from
`globalArtinMap_infiniteLocal`. The finite-place comparison is in
`TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal`.

At a real place `w` the Artin symbol of a negative element is represented by a complex conjugation
above `w` (`exists_isComplexConjugation_mk_eq_absoluteGlobalArtinMap_ofCompletion`). In particular
the symbol of `-1` is killed by every character that is trivial at the complex conjugations above
`w` (`lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one`).

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Proposition 5.2 and Theorem 5.3.
-/

public noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- On an idele concentrated at an infinite place the absolute global Artin symbol is
represented by the image of any representative of the archimedean local symbol. -/
theorem absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt
    (w : InfinitePlace K)
    [Algebra (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure w.Completion)]
    (x : w.Completionˣ) {σ : Field.absoluteGaloisGroup w.Completion}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w x) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w x) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K w.Completion σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  apply absoluteGlobalArtinMap_eq_mk_of_forall_decompositionRestrict
  intro L _ _ _ _
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul,
    infiniteLocalArtinAt_apply, hσ]

/-- **Negative elements at a real place and complex conjugation.** The global Artin symbol of a
negative element of the completion at a real place `w` is represented by a complex conjugation
at `w`. -/
theorem exists_isComplexConjugation_mk_eq_absoluteGlobalArtinMap_ofCompletion
    {w : InfinitePlace K} (hw : w.IsReal) {x : w.Completionˣ}
    (hx : InfinitePlace.Completion.extensionEmbeddingOfIsReal hw x < 0) :
    ∃ c : Field.absoluteGaloisGroup K, GaloisRep.IsComplexConjugation w c ∧
      (c : Field.absoluteGaloisGroupAbelianization K) =
        absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w x) := by
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure w.Completion) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure w.Completion).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure w.Completion) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (AlgHom.commutes _ a).symm
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (infiniteArtinAt w x)
  have hτ1 : τ ≠ 1 := by
    rintro rfl
    rw [QuotientGroup.mk_one, eq_comm, infiniteArtinAt_eq_one_iff_of_isReal w hw] at hτ
    exact hx.not_gt hτ
  exact ⟨_, hw.isComplexConjugation_mapOfAlgebra hτ1,
    (absoluteGlobalArtinMap_ofCompletion_eq_of_mk_eq_infiniteArtinAt w x hτ).symm⟩

open scoped ComplexConjugate in
/-- **Characters trivial at the complex conjugations above a real place kill `-1` there.** Let
`Ω` be an algebraic closure of `K` and `w` a real place of `K`. A character of `Gal(Ω/K)` that is
trivial on every element acting as complex conjugation for some embedding `Ω → ℂ` above `w` kills
the global Artin symbol of `-1 ∈ K_wˣ`. -/
theorem lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one
    {Ω : Type*} [Field Ω] [Algebra K Ω] {G : Type*} [CommGroup G] [TopologicalSpace G] [T1Space G]
    (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K)
    {w : InfinitePlace K} (hw : w.IsReal)
    (hreal : ∀ g : Ω ≃ₐ[K] Ω, ∀ σ : Ω →+* ℂ, InfinitePlace.mk (σ.comp (algebraMap K Ω)) = w →
      (∀ x, σ (g x) = conj (σ x)) → χ g = 1) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1))) = 1 := by
  obtain ⟨c, hc, hcw⟩ :=
    exists_isComplexConjugation_mk_eq_absoluteGlobalArtinMap_ofCompletion hw (x := -1) (by simp)
  obtain ⟨σ, hσw, hσ⟩ := GaloisRep.isComplexConjugation_iff.mp hc
  rw [← hcw, TopologicalAbelianization.lift_mk]
  refine hreal _ (σ.comp (ψ : Ω →+* AlgebraicClosure K)) ?_ fun x ↦ ?_
  · -- `σ ∘ ψ` restricts to `σ` on `K`, which lies above `w`
    rw [← hσw]
    congr 1
    ext x
    simp
  -- `ψ` intertwines `ψ⁻¹ g ψ` with `g`
  have h (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
      ψ (ψ.symm.autCongrContinuousMulEquiv g x) = g (ψ x) := by
    simp [AlgEquiv.autCongr_apply]
  exact (congrArg σ (h _)).trans (hσ.eq (ψ x))

end TauCeti.ClassFieldTheory

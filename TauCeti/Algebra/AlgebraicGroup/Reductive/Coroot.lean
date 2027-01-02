/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot.IsCoroot
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Sl2Triple

/-!
# Coroots of the roots of a split reductive group

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero. Every
root vector of a root `α` belongs to an `sl₂`-triple `(h, x, y)` with `y` in the root space of `-α`
(`TauCeti.SplitMaximalTorus.exists_isSl2Triple_of_mem_adjointWeightSpace`), so `α` has a coroot `β`,
and the reflection in `α` is induced by a rational point of `G`. The field need not be algebraically
closed, and the proof does not use the classification of reductive groups of semisimple rank one.

The homomorphism `SL₂ → G` of the triple takes values in the centralizer `Z_G(ker α)`, the closed
subgroup in which the rank-one theory of the root takes place. Its differential is injective and
sends the matrix units to root vectors, and its restriction to the diagonal torus is the coroot `β`.

## Main results

* `TauCeti.SplitMaximalTorus.existsUnique_isCoroot`: every root has a unique coroot.
* `TauCeti.SplitMaximalTorus.IsCoroot.exists_hom_specialLinear`: the homomorphism
  `SL₂ → Z_G(ker α)` of a root.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., §13.18.
* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, Section 4.2.
-/

public section

open CategoryTheory Module Multiplicative TauCeti

universe u

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ} {α : ULift.{u} (Fin r) →₀ ℤ}

/-- **Every root of a reductive group has a unique coroot**, for a split maximal torus over a field
of characteristic zero. In particular the reflection in the root is induced by a rational point,
even if the field is not algebraically closed. -/
theorem existsUnique_isCoroot
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃! β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ, T.IsCoroot α β := by
  obtain ⟨hα₁, hα₂⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₂
  obtain ⟨h, -, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH
    (fun h ↦ hα₁ (ofAdd_eq_one.mpr h)) hx hx₀
  obtain ⟨β, hβ, -⟩ := T.exists_isCoroot_of_isSl2Triple t hx hy
  exact ⟨β, hβ, fun β' hβ' ↦ hβ'.unique hβ T.surjective⟩

/-- **The homomorphism `SL₂ → G` of a root of a reductive group**, over a field of characteristic
zero. Let `β` be the coroot of a root `α` of a split maximal torus `T`. There is a homomorphism
`SL₂ → Z_G(ker α) ⊆ G` with injective differential, which restricts to the coroot `β` on the
diagonal torus and whose differential sends the matrix units `E₀₁` and `E₁₀` into the root spaces of
`α` and `-α`. -/
theorem IsCoroot.exists_hom_specialLinear
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ} (hβ : T.IsCoroot α β)
    (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ φ : CommHopfAlgCat.quotient H (T.centralizerKerHopfIdeal α) ⟶
        SpecialLinear.coordinateHopfAlgebra k 2,
      let f := CommHopfAlgCat.mkQuotient H (T.centralizerKerHopfIdeal α) ≫ φ
      Function.Injective (derivationCompLieHom (B := k) f.hom) ∧
      (SpecialLinear.simpleCorootCocharacter 1 k 0).comp f.hom =
        T.coordinateMap.hom.cocharacter β.toAddMonoidHom.toMultiplicative ∧
      derivationComp (B := k) f.hom ((SpecialLinear.tangentLieEquivSl 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)) ∈
        (Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd α)).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ∧
      derivationComp (B := k) f.hom ((SpecialLinear.tangentLieEquivSl 2).symm
          (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1)) ∈
        (Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (-α))).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap := by
  obtain ⟨-, hα₂⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₂
  obtain ⟨h, -, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hβ.ne_zero hx hx₀
  obtain ⟨β', hβ', -, hc⟩ := T.exists_isCoroot_of_isSl2Triple t hx hy
  obtain rfl := hβ.unique hβ' T.surjective
  obtain ⟨φ, hφ⟩ := T.exists_mkQuotient_comp_eq_sl2CoordinateMap t hx hy
  refine ⟨φ, ?_⟩
  simp only [hφ]
  refine ⟨IsSl2Triple.derivationCompLieHom_sl2CoordinateMap_injective _,
    (IsSl2Triple.cocharacter_def _).symm.trans hc.symm, ?_, ?_⟩
  · rw [IsSl2Triple.derivationComp_sl2CoordinateMap_symm,
      IsSl2TripleOrZero.toLieHom_single_zero_one]
    exact ⟨x, hx, (Derivation.cotangentDualLieEquiv_apply _).symm⟩
  · rw [IsSl2Triple.derivationComp_sl2CoordinateMap_symm,
      IsSl2TripleOrZero.toLieHom_single_one_zero]
    exact ⟨y, hy, (Derivation.cotangentDualLieEquiv_apply _).symm⟩

end TauCeti.SplitMaximalTorus

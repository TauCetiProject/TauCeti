/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.CompletelyFundamental
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Cone
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
import TauCeti.Geometry.Toric.Algebraic.Ray.CompletelyFundamental

/-!
# Completely fundamental solutions and the rays of the solution cone

For an integer matrix `Φ` with finitely many columns, let `E_Φ` be the monoid of the
vectors `α : ι → ℕ` with `Φ α = 0` (`Matrix.solutionMonoid`) and `C_Φ` the cone of the real vectors
`x ≥ 0` with `Φ x = 0` (`Matrix.solutionCone`). The completely fundamental elements of `E_Φ`
(`TauCeti.IsCompletelyFundamental`) are the primitive generators of the rays of `C_Φ`, and they
generate `C_Φ`. So the factors `1 - x^β` of the least denominator of the generating function of
`E_Φ`, one for each completely fundamental `β` (`Matrix.solutionDenominator`), correspond to the
rays of `C_Φ`.

## Main statements

* `Matrix.isCompletelyFundamental_solutionMonoid_iff_exists_primitiveGenerator_eq`: the completely
  fundamental solutions are the primitive generators of the rays of `C_Φ`, whose coordinates are
  nonnegative by `Matrix.primitiveGenerator_solutionCone_nonneg`.
* `Matrix.isCompletelyFundamental_solutionMonoid_iff_exists_mem_toricRay`: they are the solutions
  on the rays of `C_Φ` that are not a proper multiple of a solution.
* `Matrix.hull_image_setOf_isCompletelyFundamental_solutionMonoid`,
  `Matrix.span_image_setOf_isCompletelyFundamental_solutionMonoid`: they generate the cone `C_Φ` and
  its linear span.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5, Proposition 4.5.10.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/CompletelyFundamental.lean` also proves, for the cone of
  rational solutions, the description by rays and the statement on the span
  (`cfSet_solMonoid_eq_extremeRay`, `span_cfSet_solMonoid`), through minimal supports.
-/

public section

open TauCeti TauCeti.Toric

namespace Matrix

variable {κ ι : Type*} [Fintype ι] {Φ : Matrix κ ι ℤ}

omit [Fintype ι] in
private theorem natCast_compLeft_injective :
    Function.Injective ((Nat.castAddMonoidHom ℤ).compLeft ι) :=
  fun _ _ h => funext fun i => by simpa using congrFun h i

/-- The lattice points of the solution cone are the natural solutions, so a vector of natural
numbers is completely fundamental among the former if and only if it is among the latter. -/
private theorem isCompletelyFundamental_latticePoints_solutionCone_iff {β : ι → ℕ} :
    IsCompletelyFundamental (Φ.solutionCone.latticePoints ((Int.castAddHom ℝ).compLeft ι) :
        Set (ι → ℤ)) ((Nat.castAddMonoidHom ℤ).compLeft ι β) ↔
      IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β := by
  rw [latticePoints_solutionCone, AddSubmonoid.coe_map]
  exact isCompletelyFundamental_image_iff natCast_compLeft_injective

/-- A lattice point of the solution cone is a natural solution. -/
private theorem exists_natCast_eq_of_mem_solutionCone {v : ι → ℤ}
    (hv : (Int.castAddHom ℝ).compLeft ι v ∈ Φ.solutionCone) :
    ∃ β ∈ Φ.solutionMonoid, (Nat.castAddMonoidHom ℤ).compLeft ι β = v := by
  rwa [← PointedCone.mem_latticePoints, latticePoints_solutionCone, AddSubmonoid.mem_map] at hv

/-- The primitive generators of the rays of the solution cone have nonnegative coordinates. -/
theorem primitiveGenerator_solutionCone_nonneg (ρ : ToricRay Φ.solutionCone) :
    0 ≤ primitiveGenerator (isIntegralLattice_intCast_compLeft ι) Φ.isToricCone_solutionCone ρ :=
  fun i => by
    simpa using (mem_solutionCone.1 <| ρ.val.isFaceOf.le <| primitiveGenerator_mem
      (isIntegralLattice_intCast_compLeft ι) Φ.isToricCone_solutionCone ρ).1 i

/-- **The completely fundamental solutions are the primitive generators of the rays of the solution
cone.** -/
theorem isCompletelyFundamental_solutionMonoid_iff_exists_primitiveGenerator_eq {β : ι → ℕ} :
    IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β ↔
      ∃ ρ : ToricRay Φ.solutionCone, primitiveGenerator (isIntegralLattice_intCast_compLeft ι)
        Φ.isToricCone_solutionCone ρ = fun i => (β i : ℤ) := by
  rw [← isCompletelyFundamental_latticePoints_solutionCone_iff,
    Φ.isToricCone_solutionCone.isCompletelyFundamental_latticePoints_iff
      (isIntegralLattice_intCast_compLeft ι)]
  simp [funext_iff]

/-- The completely fundamental solutions are the solutions on the rays of the solution cone that are
not a multiple `m • β'` of a solution `β'` with `m ≠ 1` (EC1 Proposition 4.5.10, (i) ⇔ (iii)). -/
theorem isCompletelyFundamental_solutionMonoid_iff_exists_mem_toricRay {β : ι → ℕ} :
    IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β ↔
      (∃ ρ : ToricRay Φ.solutionCone, (fun i => (β i : ℝ)) ∈ ρ) ∧
        ∀ (m : ℕ) (β' : ι → ℕ), β' ∈ Φ.solutionMonoid → β = m • β' → m = 1 := by
  rw [← isCompletelyFundamental_latticePoints_solutionCone_iff,
    Φ.isToricCone_solutionCone.isCompletelyFundamental_latticePoints_iff_exists_mem_toricRay
      (isIntegralLattice_intCast_compLeft ι), intCast_compLeft_natCast_compLeft]
  refine and_congr_right fun _ => ⟨fun h m β' hβ' hm => h m _ ?_ (hm ▸ map_nsmul _ m β'),
    fun h m w hw hm => ?_⟩
  · rw [intCast_compLeft_natCast_compLeft]
    exact natCast_mem_solutionCone_iff.2 hβ'
  · obtain ⟨β', hβ', rfl⟩ := exists_natCast_eq_of_mem_solutionCone hw
    exact h m β' hβ' (natCast_compLeft_injective (hm.trans (map_nsmul _ m β').symm))

/-- The completely fundamental solutions generate the solution cone. -/
theorem hull_image_setOf_isCompletelyFundamental_solutionMonoid (Φ : Matrix κ ι ℤ) :
    PointedCone.hull ℝ ((fun (β : ι → ℕ) i => (β i : ℝ)) ''
      {β | IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β}) = Φ.solutionCone := by
  conv_rhs => rw [← Φ.isToricCone_solutionCone.hull_image_setOf_isCompletelyFundamental
    (isIntegralLattice_intCast_compLeft ι)]
  congr 1
  ext x
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨_, isCompletelyFundamental_latticePoints_solutionCone_iff.2 hβ,
      intCast_compLeft_natCast_compLeft β⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨β, -, rfl⟩ :=
      exists_natCast_eq_of_mem_solutionCone (PointedCone.mem_latticePoints.1 hv.mem)
    exact ⟨β, isCompletelyFundamental_latticePoints_solutionCone_iff.1 hv,
      (intCast_compLeft_natCast_compLeft β).symm⟩

/-- The completely fundamental solutions span the linear span of the solution cone. -/
theorem span_image_setOf_isCompletelyFundamental_solutionMonoid (Φ : Matrix κ ι ℤ) :
    Submodule.span ℝ ((fun (β : ι → ℕ) i => (β i : ℝ)) ''
      {β | IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β}) =
      Submodule.span ℝ (Φ.solutionCone : Set (ι → ℝ)) := by
  conv_rhs => rw [← hull_image_setOf_isCompletelyFundamental_solutionMonoid]
  exact (Submodule.span_span_of_tower _ _ _).symm

end Matrix

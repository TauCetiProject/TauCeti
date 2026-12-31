/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Existence
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Dominant

/-!
# The highest weight of a simple representation of `GLₙ`

Let `k` be a field, `T` the diagonal torus of `GLₙ` and `U⁺` the group of upper unitriangular
matrices. A **highest weight vector** of weight `x` of a representation of `GLₙ` is a nonzero
vector of weight `x` for `T` that is fixed by `U⁺`.

A simple representation `L` of `GLₙ` has a highest weight vector, and all its highest weight
vectors have the same weight
(`TauCeti.GeneralLinear.existsUnique_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one`).
That weight is the **highest weight** `TauCeti.GeneralLinear.highestWeight k n L` of `L`, a
character `(x₀, …, xₙ₋₁)` of `T`. No finite-dimensionality hypothesis is made on `L`, because
a simple representation is finite-dimensional (`TauCeti.Comodule.finite_of_isSimpleOrder`), and
`k` need not be algebraically closed.

The highest weight `x = (x₁, …, xₙ)` is *dominant*: `x₁ ≥ x₂ ≥ ⋯ ≥ xₙ`
(`TauCeti.GeneralLinear.toAdd_highestWeight_antitone`). So it is a dominant weight
`TauCeti.GeneralLinear.highestDominantWeight k n L` of `GLₙ`, an element of
`TauCeti.DominantWeight n`.

## Main results

* `TauCeti.GeneralLinear.highestWeight_eq_of_mem_weightSpace_diagonalTorus`: the weight of any
  highest weight vector of `L` is the highest weight of `L`.
* `TauCeti.GeneralLinear.finrank_weightSpace_highestWeight`: the weight space of the highest
  weight is a line, and
  `TauCeti.GeneralLinear.lTensor_coact_eq_tmul_one_of_mem_weightSpace_highestWeight`: `U⁺` fixes
  it.
* `TauCeti.GeneralLinear.isHighestWeight_highestWeight`: it is a highest weight in the sense of
  `BialgHom.IsHighestWeight` for every dominant cocharacter of `T`.
* `TauCeti.GeneralLinear.dominates_highestWeight`: every weight `y` of `L` lies below the highest
  weight `x` in the dominance order: the two have the same total degree and
  `y₀ + ⋯ + yⱼ₋₁ ≤ x₀ + ⋯ + xⱼ₋₁` for every `j`.
* `TauCeti.GeneralLinear.highestWeight_eq_of_forall_weightSpace_diagonalTorus_eq_bot_iff`: two
  simple representations of `GLₙ` with the same weights have the same highest weight.
* `TauCeti.GeneralLinear.highestWeight_eq_iff_exists_bijective`: two simple representations of
  `GLₙ` are isomorphic if and only if they have the same highest weight. So the highest weight
  is an injective map from the isomorphism classes of simple representations of `GLₙ` to the
  characters of `T`.
* `TauCeti.GeneralLinear.toAdd_highestWeight_antitone`: the highest weight of a simple
  representation is dominant.
* `TauCeti.GeneralLinear.highestDominantWeight`: the highest weight as a dominant weight, with
  `TauCeti.GeneralLinear.highestDominantWeight_eq_iff`: it is `d` exactly when the highest weight
  is the character `t ↦ ∏ᵢ tᵢ ^ dᵢ` of `T`.
* `TauCeti.GeneralLinear.highestDominantWeight_eq_iff_exists_bijective`: two simple
  representations are isomorphic exactly when they have the same highest weight, as a dominant
  weight.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§2.1–2.4.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2.
-/

public section

open TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : ℕ) (L : Type*) [AddCommGroup L] [Module k L]
  [Comodule k (coordinateHopfAlgebra k n) L]
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

/-- **A simple representation of `GLₙ` has exactly one highest weight.** Let `L` be a simple
representation of `GLₙ` over a field. Then there is exactly one character `x` of the diagonal
torus such that `L` has a nonzero vector of weight `x` fixed by the upper unitriangular group. -/
theorem existsUnique_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one :
    ∃! x, ∃ v ∈ weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom x,
      v ≠ 0 ∧ ((UpperUnitriangular.coordinateMap k n).hom.toCoalgHom :
          coordinateHopfAlgebra k n →ₗ[k]
            UpperUnitriangular.coordinateHopfAlgebra k (Fin n)).lTensor L (Comodule.coact v) =
        v ⊗ₜ[k] 1 := by
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k n) L
  obtain ⟨x, v, hv, hv₀, hu⟩ :=
    exists_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one k (n := n) (V := L)
  exact ⟨x, ⟨v, hv, hv₀, hu⟩, fun _ ⟨_, hw, hw₀, hu'⟩ ↦
    (eq_of_mem_weightSpace_diagonalTorus k hv hw hu hu' hv₀ hw₀).symm⟩

/-- The **highest weight** of a simple representation `L` of `GLₙ` over a field: the character
`(x₀, …, xₙ₋₁)` of the diagonal torus such that `L` has a nonzero vector of that weight fixed by
the upper unitriangular group. -/
noncomputable def highestWeight : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) :=
  (existsUnique_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one k n L).exists.choose

/-- A simple representation of `GLₙ` has a highest weight vector of its highest weight: a nonzero
vector of that weight for the diagonal torus, fixed by the upper unitriangular group. -/
theorem exists_mem_weightSpace_highestWeight :
    ∃ v ∈ weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
        (highestWeight k n L),
      v ≠ 0 ∧ ((UpperUnitriangular.coordinateMap k n).hom.toCoalgHom :
          coordinateHopfAlgebra k n →ₗ[k]
            UpperUnitriangular.coordinateHopfAlgebra k (Fin n)).lTensor L (Comodule.coact v) =
        v ⊗ₜ[k] 1 :=
  (existsUnique_mem_weightSpace_diagonalTorus_lTensor_coact_eq_tmul_one k n L).exists.choose_spec

variable {k n L}

/-- **The weight of a highest weight vector of a simple representation of `GLₙ` is its highest
weight.** Let `v` be a nonzero vector of a simple representation `L` of `GLₙ` over a field, of
weight `x` for the diagonal torus and fixed by the upper unitriangular group. Then `x` is the
highest weight of `L`. -/
theorem highestWeight_eq_of_mem_weightSpace_diagonalTorus
    {x : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)} {v : L}
    (hv : v ∈ weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom x)
    (hu : ((UpperUnitriangular.coordinateMap k n).hom.toCoalgHom :
          coordinateHopfAlgebra k n →ₗ[k]
            UpperUnitriangular.coordinateHopfAlgebra k (Fin n)).lTensor L (Comodule.coact v) =
        v ⊗ₜ[k] 1)
    (hv₀ : v ≠ 0) : highestWeight k n L = x := by
  obtain ⟨w, hw, hw₀, hu'⟩ := exists_mem_weightSpace_highestWeight k n L
  exact eq_of_mem_weightSpace_diagonalTorus k hw hv hu' hu hw₀ hv₀

/-- **The highest weight space of a simple representation of `GLₙ` is spanned by each of its
nonzero vectors.** Let `v` be a nonzero vector of the highest weight of a simple representation
of `GLₙ` over a field. Then the weight space of the highest weight is the line through `v`. -/
theorem weightSpace_highestWeight_eq_span_singleton {v : L}
    (hv : v ∈ weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (highestWeight k n L))
    (hv₀ : v ≠ 0) :
    weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (highestWeight k n L) = k ∙ v := by
  -- The weight space is the line through a highest weight vector `w`, which generates `L`.
  obtain ⟨w, hw, hw₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  have h := weightSpace_diagonalTorus_eq_span_singleton k
    (Subcomodule.cyclic_eq_top_iff.mp (Subcomodule.cyclic_eq_top_of_ne_zero hw₀)) hw hu
  rw [h] at hv ⊢
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c (left_ne_zero_of_smul hv₀)) w).symm

variable (k n L) in
/-- **The highest weight space of a simple representation of `GLₙ` is a line.** -/
theorem finrank_weightSpace_highestWeight :
    Module.finrank k (weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (highestWeight k n L)) = 1 := by
  obtain ⟨v, hv, hv₀, -⟩ := exists_mem_weightSpace_highestWeight k n L
  rw [weightSpace_highestWeight_eq_span_singleton hv hv₀]
  exact finrank_span_singleton hv₀

/-- **The upper unitriangular group fixes the vectors of the highest weight of a simple
representation of `GLₙ`.** Every vector `v` of the highest weight of a simple representation
of `GLₙ` over a field is fixed by the upper unitriangular group: its coaction `∑ v₀ ⊗ v₁`
restricts to `v ⊗ 1` on that group. -/
theorem lTensor_coact_eq_tmul_one_of_mem_weightSpace_highestWeight {v : L}
    (hv : v ∈ weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (highestWeight k n L)) :
    ((UpperUnitriangular.coordinateMap k n).hom.toCoalgHom :
          coordinateHopfAlgebra k n →ₗ[k]
            UpperUnitriangular.coordinateHopfAlgebra k (Fin n)).lTensor L (Comodule.coact v) =
        v ⊗ₜ[k] 1 := by
  obtain ⟨w, hw, hw₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  rw [weightSpace_highestWeight_eq_span_singleton hw hw₀] at hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, map_smul, hu, TensorProduct.smul_tmul']

/-- **The weights of a simple representation of `GLₙ` are bounded by its highest weight.** Let
`y` be a weight of a simple representation `L` of `GLₙ` over a field, with highest weight `x`.
Then `⟨x, ψ⟩ ≤ ⟨y, ψ⟩` for every cocharacter `ψ : t ↦ diag(t ^ ψ₀, …, t ^ ψₙ₋₁)` of the diagonal
torus with `ψ₀ ≤ ⋯ ≤ ψₙ₋₁`. -/
theorem pairing_highestWeight_le
    {ψ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : Monotone fun a : Fin n ↦ SplitTorus.cocharEquiv ψ (ULift.up a))
    {y : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (hy : weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom y ≠ ⊥) :
    pairing (highestWeight k n L) ψ ≤ pairing y ψ := by
  obtain ⟨v, hv, hv₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  refine pairing_le_of_cyclic_inf_weightSpace_diagonalTorus_ne_bot k hψ hv hu ?_
  rwa [Subcomodule.cyclic_eq_top_of_ne_zero hv₀, Subcomodule.top_toSubmodule, top_inf_eq]

variable (k n L) in
/-- **The highest weight is a highest weight for every dominant cocharacter.** The highest weight of
a simple representation `L` of `GLₙ` over a field is the weight of a vector fixed by the dynamic
unipotent subgroup of `t ↦ diag(t ^ ψ₀, …, t ^ ψₙ₋₁)`, for all `ψ₀ ≥ ⋯ ≥ ψₙ₋₁`. -/
theorem isHighestWeight_highestWeight
    {ψ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : Antitone fun a : Fin n ↦ SplitTorus.cocharEquiv ψ (ULift.up a)) :
    (diagonalTorusCoordinateMap (R := k) (N := n)).hom.IsHighestWeight ψ L
      (highestWeight k n L) := by
  obtain ⟨v, hv, hv₀, -⟩ := exists_mem_weightSpace_highestWeight k n L
  refine (BialgHom.isHighestWeightVector_of_forall_cocharacterWeightSpace_eq_bot hv₀ hv
    fun m hm ↦ ?_).isHighestWeight
  rw [BialgHom.cocharacterWeightSpace_cocharacter]
  refine iSup₂_eq_bot.mpr fun y hy ↦ by_contra fun h ↦ hm.not_ge ?_
  -- The bound on the weights is stated for increasing exponents, such as those of `ψ⁻¹`.
  have hle := pairing_highestWeight_le (ψ := ψ⁻¹) (fun a b hab ↦ by simpa using hψ hab) h
  rw [pairing_inv_right, pairing_inv_right, neg_le_neg_iff] at hle
  exact hy ▸ hle

/-- **The weights of a simple representation of `GLₙ` lie below its highest weight in the
dominance order.** Let `y = (y₀, …, yₙ₋₁)` be a weight of a simple representation `L` of `GLₙ`
over a field, with highest weight `x`. Then `x` and `y` have the same total degree and
`y₀ + ⋯ + yⱼ₋₁ ≤ x₀ + ⋯ + xⱼ₋₁` for every `j`. Equivalently, `x - y` is a sum of the differences
`eₐ - eₐ₊₁` of consecutive coordinate characters with natural coefficients, by
`TauCeti.dominates_iff_exists_nat_sub_eq_sum`. -/
theorem dominates_highestWeight {y : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (hy : weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom y ≠ ⊥) :
    Dominates (fun a ↦ y.toAdd (ULift.up a)) fun a ↦ (highestWeight k n L).toAdd (ULift.up a) :=
  dominates_of_forall_pairing_le fun _ hψ ↦ pairing_highestWeight_le hψ hy

variable {L' : Type*} [AddCommGroup L'] [Module k L']
  [Comodule k (coordinateHopfAlgebra k n) L']
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L')]

variable (k n L) in
/-- A simple representation of `GLₙ` has a nonzero vector of its highest weight. -/
theorem weightSpace_highestWeight_ne_bot :
    weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (highestWeight k n L) ≠ ⊥ := by
  obtain ⟨v, hv, hv₀, -⟩ := exists_mem_weightSpace_highestWeight k n L
  exact (Submodule.ne_bot_iff _).mpr ⟨v, hv, hv₀⟩

/-- **The highest weight of a simple representation of `GLₙ` is determined by its weights.** Two
simple representations of `GLₙ` over a field with the same weights for the diagonal torus have the
same highest weight. -/
theorem highestWeight_eq_of_forall_weightSpace_diagonalTorus_eq_bot_iff
    (h : ∀ x, weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom x = ⊥ ↔
      weightSpace L' (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom x = ⊥) :
    highestWeight k n L = highestWeight k n L' := by
  -- Each highest weight is a weight of the other representation, so the two dominate each other.
  have h₁ := dominates_highestWeight (L := L')
    ((h _).not.mp (weightSpace_highestWeight_ne_bot k n L))
  have h₂ := dominates_highestWeight (L := L)
    ((h _).not.mpr (weightSpace_highestWeight_ne_bot k n L'))
  exact Multiplicative.toAdd.injective (Finsupp.ext fun ⟨a⟩ ↦ congrFun (h₁.antisymm h₂) a)

/-- An injective morphism between simple representations of `GLₙ` preserves the highest
weight. -/
theorem highestWeight_eq_of_injective (φ : Comodule.Hom k (coordinateHopfAlgebra k n) L L')
    (hφ : Function.Injective φ) : highestWeight k n L = highestWeight k n L' := by
  obtain ⟨v, hv, hv₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  exact (highestWeight_eq_of_mem_weightSpace_diagonalTorus (map_mem_weightSpace _ φ hv)
    (φ.lTensor_coact_apply_eq_tmul hu) ((map_ne_zero_iff φ hφ).mpr hv₀)).symm

variable (k n L L') in
/-- **Two simple representations of `GLₙ` are isomorphic if and only if they have the same
highest weight.** For simple representations `L` and `L'` of `GLₙ` over a field, the highest
weights of `L` and `L'` are equal exactly when there is a bijective morphism of representations
`L → L'`. -/
theorem highestWeight_eq_iff_exists_bijective :
    highestWeight k n L = highestWeight k n L' ↔
      ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L L', Function.Bijective φ := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ highestWeight_eq_of_injective φ hφ.injective⟩
  obtain ⟨v, hv, hv₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  obtain ⟨v', hv', hv₀', hu'⟩ := exists_mem_weightSpace_highestWeight k n L'
  obtain ⟨φ, hφ, -⟩ := exists_bijective_apply_eq_of_mem_weightSpace_diagonalTorus k hv (h ▸ hv')
    hu hu' hv₀ hv₀'
  exact ⟨φ, hφ⟩

/-! ### The highest weight as a dominant weight -/

section Dominant

variable (k n L)

/-- **The highest weight of a simple representation of `GLₙ` is dominant.** The highest weight
`x = (x₁, …, xₙ)` of a simple representation of `GLₙ` over a field satisfies
`x₁ ≥ x₂ ≥ ⋯ ≥ xₙ`. -/
theorem toAdd_highestWeight_antitone :
    Antitone fun i : Fin n ↦ Multiplicative.toAdd (highestWeight k n L) (ULift.up i) := by
  obtain ⟨v, hv, hv₀, hu⟩ := exists_mem_weightSpace_highestWeight k n L
  exact toAdd_antitone_of_mem_weightSpace hv₀ hv hu

/-- The **highest weight** of a simple representation `L` of `GLₙ` over a field, as a dominant
weight of `GLₙ`: the weakly decreasing integer vector `(x₁, …, xₙ)` of the exponents of the
character `TauCeti.GeneralLinear.highestWeight k n L` of the diagonal torus. -/
noncomputable def highestDominantWeight : DominantWeight n :=
  ⟨fun i ↦ Multiplicative.toAdd (highestWeight k n L) (ULift.up i),
    toAdd_highestWeight_antitone k n L⟩

/-- The entries of the highest weight, as a dominant weight, are the exponents of the highest
weight, as a character of the diagonal torus. -/
theorem highestDominantWeight_val_apply (i : Fin n) :
    (highestDominantWeight k n L).val i =
      Multiplicative.toAdd (highestWeight k n L) (ULift.up i) :=
  (rfl)

variable {k n L} in
/-- A simple representation of `GLₙ` has the dominant weight `d` as its highest weight exactly
when its highest weight is the character `t ↦ ∏ᵢ tᵢ ^ dᵢ` of the diagonal torus. -/
theorem highestDominantWeight_eq_iff {d : DominantWeight n} :
    highestDominantWeight k n L = d ↔
      highestWeight k n L =
        SplitTorus.weightCharacter fun i : ULift.{u} (Fin n) ↦ d.val i.down := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  · refine Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)
    rw [SplitTorus.toAdd_weightCharacter, ← h, highestDominantWeight_val_apply, ULift.up_down]
  · rw [highestDominantWeight_val_apply, h, SplitTorus.toAdd_weightCharacter]

/-- The highest weight of a simple representation of `GLₙ` is the character `t ↦ ∏ᵢ tᵢ ^ xᵢ` of
the diagonal torus attached to its highest weight `x`, as a dominant weight. -/
theorem highestWeight_eq_weightCharacter_highestDominantWeight :
    highestWeight k n L = SplitTorus.weightCharacter
      fun i : ULift.{u} (Fin n) ↦ (highestDominantWeight k n L).val i.down :=
  highestDominantWeight_eq_iff.mp rfl

variable (L') in
/-- **Two simple representations of `GLₙ` are isomorphic if and only if they have the same
highest weight**, as a dominant weight: for simple representations `L` and `L'` of `GLₙ` over a
field, the highest weights of `L` and `L'` are equal exactly when there is a bijective morphism
of representations `L → L'`. -/
theorem highestDominantWeight_eq_iff_exists_bijective :
    highestDominantWeight k n L = highestDominantWeight k n L' ↔
      ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L L', Function.Bijective φ := by
  rw [← highestWeight_eq_iff_exists_bijective, highestDominantWeight_eq_iff,
    ← highestWeight_eq_weightCharacter_highestDominantWeight]

end Dominant

end TauCeti.GeneralLinear

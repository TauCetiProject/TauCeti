/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Classification
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.PeterWeyl
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.SemiInvariant
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.AbsolutelySimple

/-!
# The algebraic Peter–Weyl theorem for `GLₙ`

Let `k` be a field. The simple rational representations of `GLₙ` over `k` are the
representations `L(d)` (`TauCeti.GeneralLinear.simpleSubcomodule`), one for each dominant weight
`d = (d₁ ≥ d₂ ≥ ⋯ ≥ dₙ)` of `GLₙ`
(`TauCeti.GeneralLinear.existsUnique_hom_simpleSubcomodule_bijective`). A linear functional `φ`
on `L(d)` and a vector `v` of `L(d)` have a matrix coefficient, the regular function
`g ↦ φ(g v)` on `GLₙ`, and the matrix coefficients of all the `L(d)` assemble into one linear map

```text
⨁_{d dominant} L(d)* ⊗ L(d) → O(GLₙ).
```

This file proves the following about it.

* Over every field, in every characteristic, the map is injective
  (`TauCeti.GeneralLinear.directSumMatrixCoefficientTensor_simpleSubcomodule_injective`): the
  coefficient spaces of the `L(d)` are independent, and the coefficient space of `L(d)` is
  `L(d)* ⊗ L(d)`. The field need not be algebraically closed, because the endomorphisms of each
  `L(d)` are scalars.
* Over every field, the coefficient spaces of the simple representations of `GLₙ` are the
  coefficient spaces of the `L(d)`
  (`TauCeti.GeneralLinear.range_matrixCoefficientSubmodule_simpleSubcomodule`), and distinct
  dominant weights have distinct coefficient spaces
  (`TauCeti.GeneralLinear.matrixCoefficientSubmodule_simpleSubcomodule_injective`). So the
  dominant weights index the simple coefficient spaces of the coordinate ring in every
  characteristic, whether or not these spaces span it.
* If `GLₙ` is linearly reductive over `k`, the map is an isomorphism
  (`TauCeti.GeneralLinear.peterWeylEquiv`): the coordinate ring of `GLₙ` is the direct sum of the
  `L(d)* ⊗ L(d)` over the dominant weights `d`. Equivalently, the coordinate ring is the internal
  direct sum of the coefficient spaces of the `L(d)`
  (`TauCeti.GeneralLinear.isInternal_matrixCoefficientSubmodule_simpleSubcomodule`). The
  hypothesis holds over every field of characteristic zero
  (`TauCeti.GeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra`), and for
  `n ≥ 2` only there
  (`TauCeti.GeneralLinear.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra_iff`).
* The isomorphism is an isomorphism of representations of `GLₙ × GLₙ`
  (`TauCeti.GeneralLinear.biregularCoact_peterWeylEquiv`), for the action
  `((a, b) · f)(g) = f(a⁻¹ g b)` on functions, the first factor acting on the `L(d)*` and the
  second on the `L(d)`.
* For a closed subgroup `N` of a linearly reductive `GLₙ`, the functions on `GLₙ` invariant under
  right translation by `N` are the direct sum of the `L(d)* ⊗ L(d)^N` over the dominant weights
  `d`, and the functions on which `N` acts through a character `χ` are the direct sum of the
  `L(d)* ⊗ L(d)_χ` (`TauCeti.GeneralLinear.semiInvariantsPeterWeylEquiv`). The invariants are
  those of the coaction: `f` is invariant when `(id ⊗ res)(Δ f) = f ⊗ 1`, for the restriction
  `res` of functions to `N`. They are the fixed vectors of the comodule corestricted along `res`
  (`LinearMap.semiInvariants_one_corestrict`).

No surjectivity is asserted when `GLₙ` is not linearly reductive.

## Main declarations

* `TauCeti.GeneralLinear.directSumMatrixCoefficientTensor_simpleSubcomodule_injective`: the
  coefficient map of the simple representations of `GLₙ` is injective over every field.
* `TauCeti.GeneralLinear.range_matrixCoefficientSubmodule_simpleSubcomodule` and
  `TauCeti.GeneralLinear.matrixCoefficientSubmodule_simpleSubcomodule_injective`: the simple
  coefficient spaces of the coordinate ring of `GLₙ` are indexed by the dominant weights, over
  every field.
* `TauCeti.GeneralLinear.peterWeylEquiv`: the algebraic Peter–Weyl isomorphism of a linearly
  reductive `GLₙ`, indexed by the dominant weights.
* `TauCeti.GeneralLinear.peterWeylEquiv_symm_matrixCoefficient`: its inverse on a matrix
  coefficient.
* `TauCeti.GeneralLinear.isInternal_matrixCoefficientSubmodule_simpleSubcomodule`: the coordinate
  ring is the internal direct sum of the coefficient spaces of the `L(d)`.
* `TauCeti.GeneralLinear.biregularCoact_peterWeylEquiv`: the two-sided equivariance of the
  Peter–Weyl isomorphism.
* `TauCeti.GeneralLinear.semiInvariantsPeterWeylEquiv`: the decomposition of the functions
  that are semi-invariant under right translation.
* `TauCeti.GeneralLinear.semiInvariantsPeterWeylEquiv_symm_matrixCoefficient`: its inverse on a
  matrix coefficient.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.3.7 and II.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 12 and Theorem 22.2.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : ℕ)

/-- **The matrix coefficients of the simple representations of `GLₙ` are independent.** Over
every field, the coefficient map `⨁ L(d)* ⊗ L(d) → O(GLₙ)` of the simple representations `L(d)`
of dominant highest weight `d`, sending `φ ⊗ v` in the summand of `L(d)` to the function
`g ↦ φ(g v)`, is injective. -/
theorem directSumMatrixCoefficientTensor_simpleSubcomodule_injective :
    Function.Injective (Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k n) fun d : DominantWeight n ↦ ↥(simpleSubcomodule k d)) :=
  Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id _
    (fun _ _ hd φ ↦ hom_simpleSubcomodule_eq_zero_of_ne hd φ)
    fun _ φ ↦ exists_eq_smul_id_of_isSimpleOrder φ

/-- Every simple representation of `GLₙ` has a nonzero morphism to the simple representation
`L(d)` of some dominant highest weight `d`, to which it is isomorphic. -/
private theorem exists_hom_simpleSubcomodule_ne_zero (L : Type*) [AddCommGroup L] [Module k L]
    [Comodule k (coordinateHopfAlgebra k n) L]
    [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)] :
    ∃ d : DominantWeight n,
      ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (simpleSubcomodule k d), φ ≠ 0 := by
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k n) L
  obtain ⟨d, ⟨φ, hφ⟩, -⟩ := existsUnique_hom_simpleSubcomodule_bijective k n L
  exact ⟨d, φ, Comodule.Hom.ne_zero_of_injective hφ.1⟩

/-- **Distinct dominant weights have distinct coefficient spaces.** Over every field, the
coefficient spaces in the coordinate ring of `GLₙ` of the simple representations `L(d)` and
`L(d')` of dominant highest weights `d ≠ d'` are different. -/
theorem matrixCoefficientSubmodule_simpleSubcomodule_injective :
    Function.Injective fun d : DominantWeight n ↦ Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k n) (M := simpleSubcomodule k d) := fun d d' hdd' ↦ by
  obtain ⟨φ, hφ⟩ := Comodule.matrixCoefficientSubmodule_eq_iff.mp hdd'
  exact by_contra fun hd ↦ hφ (hom_simpleSubcomodule_eq_zero_of_ne hd φ)

/-- **The simple coefficient spaces of `GLₙ` are indexed by the dominant weights.** Over every
field, in every characteristic, the coefficient spaces of the simple representations of `GLₙ`
are exactly the coefficient spaces of the representations `L(d)` of dominant highest weight
`d`. -/
theorem range_matrixCoefficientSubmodule_simpleSubcomodule :
    (Set.range fun d : DominantWeight n ↦ Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k n) (M := simpleSubcomodule k d)) =
      Comodule.simpleCoefficientSubmodules k (coordinateHopfAlgebra k n) := by
  refine Set.Subset.antisymm ?_ fun P hP ↦ ?_
  · rintro _ ⟨d, rfl⟩
    exact Comodule.matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules
  · obtain ⟨M, hM, rfl⟩ := Comodule.mem_simpleCoefficientSubmodules.mp hP
    obtain ⟨d, φ, hφ⟩ := exists_hom_simpleSubcomodule_ne_zero k n M
    exact ⟨d, (Comodule.matrixCoefficientSubmodule_eq_of_ne_zero hφ).symm⟩

variable {k n} (h : linearlyReductiveCommHopfAlgProperty k (coordinateHopfAlgebra k n))

/-- **The algebraic Peter–Weyl theorem for `GLₙ`.** If `GLₙ` is linearly reductive over the
field `k`, as it is in characteristic zero, the coordinate ring of `GLₙ` is the direct sum, over
the dominant weights `d`, of the spaces `L(d)* ⊗ L(d)`, where `L(d)` is the simple representation
of highest weight `d`. The isomorphism sends `φ ⊗ v` in the summand of `L(d)` to the matrix
coefficient `g ↦ φ(g v)`. The field need not be algebraically closed. -/
def peterWeylEquiv :
    (⨁ d : DominantWeight n, Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d)
      ≃ₗ[k] coordinateHopfAlgebra k n :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp h)
    (fun _ _ hd φ ↦ hom_simpleSubcomodule_eq_zero_of_ne hd φ)
    (fun _ φ ↦ exists_eq_smul_id_of_isSimpleOrder φ)
    fun S hS ↦
      haveI := Subcomodule.isSimpleOrder_of_isAtom hS
      exists_hom_simpleSubcomodule_ne_zero k n S

/-- The Peter–Weyl isomorphism of `GLₙ` is the assembled coefficient map of the simple
representations. -/
@[simp]
theorem coe_peterWeylEquiv :
    ⇑(peterWeylEquiv h) = Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k n) fun d : DominantWeight n ↦ ↥(simpleSubcomodule k d) :=
  Coalgebra.IsLinearlyReductive.coe_peterWeylEquivOfForallExistsEqSmulId ..

/-- The inverse Peter–Weyl isomorphism of `GLₙ` sends the matrix coefficient of a functional `φ`
on `L(d)` and a vector `v` of `L(d)` to `φ ⊗ v` in the summand of `L(d)`. -/
@[simp]
theorem peterWeylEquiv_symm_matrixCoefficient (d : DominantWeight n)
    (φ : Module.Dual k (simpleSubcomodule k d)) (v : simpleSubcomodule k d) :
    (peterWeylEquiv h).symm
        (Comodule.matrixCoefficient (C := coordinateHopfAlgebra k n) φ v) =
      DirectSum.lof k (DominantWeight n)
        (fun d ↦ Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) d (φ ⊗ₜ v) :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient ..

include h in
/-- **The coordinate ring of `GLₙ` is the direct sum of the simple coefficient spaces.** If `GLₙ`
is linearly reductive over the field `k`, as it is in characteristic zero, the coordinate ring of
`GLₙ` is the internal direct sum, over the dominant weights `d`, of the coefficient spaces of the
simple representations `L(d)`: the spaces of the functions `g ↦ φ(g v)` for `φ` a functional on
`L(d)` and `v` a vector of `L(d)`. -/
theorem isInternal_matrixCoefficientSubmodule_simpleSubcomodule :
    DirectSum.IsInternal fun d : DominantWeight n ↦ Comodule.matrixCoefficientSubmodule (R := k)
      (C := coordinateHopfAlgebra k n) (M := simpleSubcomodule k d) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Comodule.iSupIndep_matrixCoefficientSubmodule _
      fun _ _ hd φ ↦ hom_simpleSubcomodule_eq_zero_of_ne hd φ) ?_
  rw [← Comodule.range_directSumMatrixCoefficientTensor, LinearMap.range_eq_top,
    ← coe_peterWeylEquiv h]
  exact (peterWeylEquiv h).surjective

/-- **Two-sided equivariance of the Peter–Weyl isomorphism of `GLₙ`.** If `GLₙ` is linearly
reductive over the field `k`, the isomorphism `⨁ L(d)* ⊗ L(d) ≃ O(GLₙ)` intertwines the direct
sum of the external coactions of the dual representations `L(d)*` and the `L(d)` with the
two-sided regular coaction. So it is an isomorphism of representations of `GLₙ × GLₙ`, where
`(a, b)` acts on a function `f` by `((a, b) · f)(g) = f(a⁻¹ g b)`, the first factor acts on the
`L(d)*` and the second on the `L(d)`. -/
theorem biregularCoact_peterWeylEquiv
    (x : ⨁ d : DominantWeight n,
      Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) :
    letI : ∀ d : DominantWeight n,
        Comodule k (coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n)
          (Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) := fun d ↦
      letI := Comodule.dual k (coordinateHopfAlgebra k n) (simpleSubcomodule k d)
      Comodule.externalTensor
    Comodule.biregularCoact k (coordinateHopfAlgebra k n) (peterWeylEquiv h x) =
      (peterWeylEquiv h).toLinearMap.rTensor
        (coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n)
        (Comodule.directSumCoact (R := k)
          (C := coordinateHopfAlgebra k n ⊗[k] coordinateHopfAlgebra k n)
          (fun d : DominantWeight n ↦
            Module.Dual k (simpleSubcomodule k d) ⊗[k] simpleSubcomodule k d) x) :=
  Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquivOfForallExistsEqSmulId ..

variable {D : Type*} [AddCommGroup D] [Module k D] (f : coordinateHopfAlgebra k n →ₗ[k] D) (g : D)

/-- **The semi-invariant functions on a linearly reductive `GLₙ`.** If `GLₙ` is linearly reductive
over the field `k`, as it is in characteristic zero, then for every linear map `f` from the
coordinate ring to a vector space `D` and every element `g` of `D`, the space of the functions
`c` with `(id ⊗ f)(Δ c) = c ⊗ g` is the direct sum, over the dominant weights `d`, of the spaces
`L(d)* ⊗ S(d)`, where `S(d)` is the space of the vectors `v` of the simple representation `L(d)`
with `(id ⊗ f)(ρ v) = v ⊗ g`. The isomorphism sends `φ ⊗ v` to the matrix coefficient
`x ↦ φ(x v)`. For `f` the restriction of functions to a closed subgroup `N` and `g = 1` it reads
`⨁ L(d)* ⊗ L(d)^N ≃ O(GLₙ)^N`, for the invariants under right translation by `N`. -/
def semiInvariantsPeterWeylEquiv :
    (⨁ d : DominantWeight n, Module.Dual k (simpleSubcomodule k d) ⊗[k]
        f.semiInvariants g (simpleSubcomodule k d)) ≃ₗ[k]
      f.semiInvariants g (coordinateHopfAlgebra k n) :=
  Comodule.matrixCoefficientSemiInvariantsEquiv _ f g
    (coe_peterWeylEquiv h ▸ (peterWeylEquiv h).bijective)

/-- The decomposition of the semi-invariant functions on `GLₙ` is the Peter–Weyl isomorphism on
the image of `⨁ L(d)* ⊗ S(d)` in `⨁ L(d)* ⊗ L(d)`. -/
@[simp]
theorem coe_semiInvariantsPeterWeylEquiv_apply
    (x : ⨁ d : DominantWeight n, Module.Dual k (simpleSubcomodule k d) ⊗[k]
      f.semiInvariants g (simpleSubcomodule k d)) :
    (semiInvariantsPeterWeylEquiv h f g x : coordinateHopfAlgebra k n) =
      peterWeylEquiv h (DirectSum.lmap (fun d : DominantWeight n ↦
        (f.semiInvariants g (simpleSubcomodule k d)).subtype.lTensor
          (Module.Dual k (simpleSubcomodule k d))) x) := by
  rw [coe_peterWeylEquiv]
  exact Comodule.coe_matrixCoefficientSemiInvariantsEquiv_apply ..

/-- The inverse decomposition of the semi-invariant functions on `GLₙ` sends the matrix
coefficient of a functional `φ` on `L(d)` and a vector `v` of `S(d)` to `φ ⊗ v` in the summand of
`L(d)`. -/
@[simp]
theorem semiInvariantsPeterWeylEquiv_symm_matrixCoefficient (d : DominantWeight n)
    (φ : Module.Dual k (simpleSubcomodule k d)) (v : f.semiInvariants g (simpleSubcomodule k d))
    (hc : Comodule.matrixCoefficient (C := coordinateHopfAlgebra k n) φ
      (v : simpleSubcomodule k d) ∈ f.semiInvariants g (coordinateHopfAlgebra k n)) :
    (semiInvariantsPeterWeylEquiv h f g).symm
        ⟨Comodule.matrixCoefficient (C := coordinateHopfAlgebra k n) φ
          (v : simpleSubcomodule k d), hc⟩ =
      DirectSum.lof k (DominantWeight n)
        (fun d ↦ Module.Dual k (simpleSubcomodule k d) ⊗[k]
          f.semiInvariants g (simpleSubcomodule k d)) d (φ ⊗ₜ v) :=
  Comodule.matrixCoefficientSemiInvariantsEquiv_symm_matrixCoefficient ..

end TauCeti.GeneralLinear

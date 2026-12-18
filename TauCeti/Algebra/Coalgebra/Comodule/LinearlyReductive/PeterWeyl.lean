/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cosemisimple
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Biregular
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.LinearAlgebra.TensorProduct.Balanced.FiniteDimensional

/-!
# The algebraic Peter–Weyl theorem

Let `C` be a linearly reductive coalgebra over a field `k`, for instance the coordinate Hopf
algebra `O(G)` of a linearly reductive affine group. Let `(Vᵢ)` be a family of simple comodules
containing exactly one copy of each simple comodule up to isomorphism: there is no nonzero
morphism between distinct members, and every simple right coideal of `C` admits a nonzero
morphism to some member. Over an algebraically closed field the coefficient maps
`φ ⊗ v ↦ (φ ⊗ id) ρ(v)` then identify

```text
⨁ᵢ Vᵢ* ⊗ Vᵢ ≃ C
```

(`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquiv`). For `C = O(G)`, the element `φ ⊗ v` of
the summand of `Vᵢ` goes to the regular function `g ↦ φ(g v)`. Surjectivity holds over every
field, since a linearly reductive coalgebra is spanned by the coefficient spaces of its simple
right coideals; injectivity is `TauCeti.Comodule.directSumMatrixCoefficientTensor_injective` and
uses only that `k` is algebraically closed. In particular, a finite family gives
`dim C = ∑ᵢ (dim Vᵢ)²` (`TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq`).

Algebraic closure is used only to make the comodule endomorphisms of each `Vᵢ` scalars. Over any
field, a family of simple comodules with scalar endomorphisms gives the same isomorphism
(`TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId`); this covers a
split group such as `SL₂` over a field of characteristic zero which is not algebraically closed.

The coaction of `C` on itself by comultiplication corresponds to the coaction on the right
factors `Vᵢ` (`TauCeti.Comodule.comul_matrixCoefficient`), and for a Hopf algebra the left regular
coaction corresponds to the dual coaction on the left factors `Vᵢ*`
(`TauCeti.Comodule.leftRegularCoact_matrixCoefficient`). Together: for a linearly reductive Hopf
algebra `H = O(G)`, the Peter–Weyl isomorphism is an isomorphism of representations of `G × G`,
for the two-sided regular action `((a, b) · f)(g) = f(a⁻¹ g b)` on `H` and the action on
`⨁ᵢ Vᵢ* ⊗ Vᵢ` in which the first factor acts on the `Vᵢ*` and the second on the `Vᵢ`
(`TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquiv`).

Over a field which is not algebraically closed the summand `Vᵢ* ⊗ Vᵢ` is larger than the
coefficient space of `Vᵢ` as soon as `Vᵢ` has endomorphisms other than scalars. The assembled
coefficient map is still surjective, and an element is in its kernel exactly when each component
is a combination of the balancing relations `φ ⊗ f v - (φ ∘ f) ⊗ v`, for comodule endomorphisms
`f` of `Vᵢ` (`TauCeti.Comodule.directSumMatrixCoefficientTensor_eq_zero_iff`). So over any field
the coefficient maps identify

```text
⨁ᵢ Vᵢ* ⊗_{Eᵢ} Vᵢ ≃ C,
```

where `Eᵢ` is the division algebra of comodule endomorphisms of `Vᵢ`, acting on `Vᵢ` by
evaluation and on `Vᵢ*` on the right by precomposition, and the balanced tensor product is
`TauCeti.BalancedTensorProduct`
(`TauCeti.Coalgebra.IsLinearlyReductive.balancedPeterWeylEquiv`). No assumption that the simple
comodules have scalar commutant is made. The summand of `Vᵢ` has dimension
`(dim Vᵢ)² / dim Eᵢ`, so a finite family gives `dim C = ∑ᵢ (dim Vᵢ)² / dim Eᵢ`
(`TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq_div_finrank_hom`). For the norm-one
torus of `ℂ` over `ℝ`, the rotation representation on `ℝ²` has `Eᵢ = ℂ` and contributes a
two-dimensional summand, not a four-dimensional one. The decomposition into the actual simple
coefficient spaces is
`TauCeti.Coalgebra.IsLinearlyReductive.isInternal_simpleCoefficientSubmodules`.

For a linearly reductive Hopf algebra `H = O(G)` over any field, this isomorphism is again an
isomorphism of representations of `G × G`. The balancing relations are stable under `G × G`, so
`G × G` acts on each `Vᵢ* ⊗_{Eᵢ} Vᵢ`, the first factor on `Vᵢ*` and the second on `Vᵢ`
(`TauCeti.Comodule.balancedDualTensor`), and the isomorphism intertwines the direct sum of these
actions with the two-sided regular action
(`TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_balancedPeterWeylEquiv`).

## Main declarations

* `TauCeti.Coalgebra.IsLinearlyReductive.directSumMatrixCoefficientTensor_surjective`: the
  coefficient maps of a complete family of simple comodules are jointly surjective.
* `TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId`: the algebraic
  Peter–Weyl isomorphism over any field, for simple comodules with only scalar endomorphisms, and
  `TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquivOfForallExistsEqSmulId`, its
  two-sided equivariance for a Hopf algebra.
* `TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquiv`: the algebraic Peter–Weyl isomorphism.
* `TauCeti.Coalgebra.IsLinearlyReductive.peterWeylEquiv_symm_matrixCoefficient`: its inverse on a
  matrix coefficient.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_peterWeylEquiv`: such an isomorphism exists for
  some family of simple comodules.
* `TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq`: the dimension formula.
* `TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquiv`: for a Hopf algebra, the
  Peter–Weyl isomorphism intertwines the two-sided regular coaction with the direct sum of the
  external coactions of the dual comodules `Vᵢ*` and the `Vᵢ`.
* `TauCeti.Coalgebra.IsLinearlyReductive.balancedPeterWeylEquiv`: the algebraic Peter–Weyl
  isomorphism over an arbitrary field, on the direct sum of the tensor products of `Vᵢ*` and `Vᵢ`
  balanced over the comodule endomorphisms of `Vᵢ`.
* `TauCeti.Coalgebra.IsLinearlyReductive.balancedPeterWeylEquiv_symm_matrixCoefficient`: its
  inverse on a matrix coefficient.
* `TauCeti.Coalgebra.IsLinearlyReductive.exists_balancedPeterWeylEquiv`: such an isomorphism
  exists for some family of simple comodules.
* `TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_finrank_matrixCoefficientSubmodule` and
  `TauCeti.Coalgebra.IsLinearlyReductive.finrank_eq_sum_sq_div_finrank_hom`: the dimension
  formulas over an arbitrary field.
* `TauCeti.Coalgebra.IsLinearlyReductive.biregularCoact_balancedPeterWeylEquiv`: for a Hopf
  algebra over an arbitrary field, the Peter–Weyl isomorphism intertwines the two-sided regular
  coaction with the direct sum of the coactions of `H ⊗ H` on the balanced tensor products of the
  dual comodules `Vᵢ*` and the `Vᵢ`.

## References

* M. Sweedler, *Hopf Algebras* (1969), Chapter XIV, cosemisimple coalgebras.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 12, the regular representation of a linearly
  reductive group.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.Coalgebra.IsLinearlyReductive

universe u v

variable {k : Type u} [Field k]
  {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
  {ι : Type*} [DecidableEq ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Comodule k C (V i)] [∀ i, IsSimpleOrder (Subcomodule k C (V i))]

/-- For a linearly reductive coalgebra over any field, the coefficient maps of a family of simple
comodules to which every simple right coideal admits a nonzero morphism are jointly
surjective. -/
theorem directSumMatrixCoefficientTensor_surjective (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Function.Surjective (Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V) := by
  rw [← LinearMap.range_eq_top, Comodule.range_directSumMatrixCoefficientTensor, eq_top_iff,
    ← hC.iSup_matrixCoefficientSubmodule_eq_top]
  refine iSup₂_le fun S hS ↦ ?_
  have := Subcomodule.isSimpleOrder_of_isAtom hS
  obtain ⟨i, f, hf⟩ := hV S hS
  rw [Comodule.matrixCoefficientSubmodule_eq_of_ne_zero hf]
  exact le_iSup (fun i ↦ Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := V i)) i

/-- **The algebraic Peter–Weyl theorem for simple comodules with scalar endomorphisms.** Over any
field, a linearly reductive coalgebra `C` is the direct sum of the spaces `Vᵢ* ⊗ Vᵢ`, for any
family `(Vᵢ)` of pairwise non-isomorphic simple comodules, each with only the scalars as comodule
endomorphisms, to one of which every simple right coideal admits a nonzero morphism. The
isomorphism sends `φ ⊗ v` in the summand of `Vᵢ` to the matrix coefficient `(φ ⊗ id) ρ(v)`. -/
def peterWeylEquivOfForallExistsEqSmulId (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k C (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k C (V i))
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    (⨁ i, Module.Dual k (V i) ⊗[k] V i) ≃ₗ[k] C :=
  LinearEquiv.ofBijective (Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V)
    ⟨Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id V hV hend,
      directSumMatrixCoefficientTensor_surjective V hC hV'⟩

/-- The Peter–Weyl isomorphism for simple comodules with scalar endomorphisms is the assembled
coefficient map. -/
@[simp]
theorem coe_peterWeylEquivOfForallExistsEqSmulId (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k C (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k C (V i))
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    ⇑(peterWeylEquivOfForallExistsEqSmulId V hC hV hend hV') =
      Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V :=
  (rfl)

/-- The inverse Peter–Weyl isomorphism for simple comodules with scalar endomorphisms sends the
matrix coefficient of `φ ⊗ v` to `φ ⊗ v` in the summand of `Vᵢ`. -/
@[simp]
theorem peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k C (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k C (V i))
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0)
    (i : ι) (φ : Module.Dual k (V i)) (v : V i) :
    (peterWeylEquivOfForallExistsEqSmulId V hC hV hend hV').symm
        (Comodule.matrixCoefficient (C := C) φ v) =
      DirectSum.lof k ι (fun i ↦ Module.Dual k (V i) ⊗[k] V i) i (φ ⊗ₜ v) := by
  rw [LinearEquiv.symm_apply_eq, coe_peterWeylEquivOfForallExistsEqSmulId,
    Comodule.directSumMatrixCoefficientTensor_lof, Comodule.matrixCoefficientTensor_tmul]

/-- **The algebraic Peter–Weyl theorem.** Over an algebraically closed field, a linearly reductive
coalgebra `C` is the direct sum of the spaces `Vᵢ* ⊗ Vᵢ`, for any family `(Vᵢ)` of pairwise
non-isomorphic simple comodules to one of which every simple right coideal admits a nonzero
morphism. The isomorphism sends `φ ⊗ v` in the summand of `Vᵢ` to the matrix coefficient
`(φ ⊗ id) ρ(v)`. -/
def peterWeylEquiv [IsAlgClosed k] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    (⨁ i, Module.Dual k (V i) ⊗[k] V i) ≃ₗ[k] C :=
  peterWeylEquivOfForallExistsEqSmulId V hC hV (fun _ f ↦ f.exists_eq_smul_id) hV'

/-- The Peter–Weyl isomorphism is the assembled coefficient map. -/
@[simp]
theorem coe_peterWeylEquiv [IsAlgClosed k] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    ⇑(peterWeylEquiv V hC hV hV') = Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) V :=
  (rfl)

/-- The inverse Peter–Weyl isomorphism sends the matrix coefficient of `φ ⊗ v` to `φ ⊗ v` in the
summand of `Vᵢ`. -/
@[simp]
theorem peterWeylEquiv_symm_matrixCoefficient [IsAlgClosed k]
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0)
    (i : ι) (φ : Module.Dual k (V i)) (v : V i) :
    (peterWeylEquiv V hC hV hV').symm (Comodule.matrixCoefficient (C := C) φ v) =
      DirectSum.lof k ι (fun i ↦ Module.Dual k (V i) ⊗[k] V i) i (φ ⊗ₜ v) :=
  peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient V hC hV
    (fun _ f ↦ f.exists_eq_smul_id) hV' i φ v

omit [DecidableEq ι] in
/-- **Dimension formula.** Over an algebraically closed field, the dimension of a linearly
reductive coalgebra is the sum of the squares of the dimensions of a finite family of
representatives of its simple comodules. -/
theorem finrank_eq_sum_sq [IsAlgClosed k] [Fintype ι] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Module.finrank k C = ∑ i, Module.finrank k (V i) ^ 2 := by
  classical
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := C)
  rw [← (peterWeylEquiv V hC hV hV').finrank_eq, Module.finrank_directSum]
  simp [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, sq]

/-- Over an algebraically closed field, every linearly reductive coalgebra is isomorphic to
`⨁ᵢ Vᵢ* ⊗ Vᵢ` for some family of simple comodules, by the assembled coefficient map. -/
theorem exists_peterWeylEquiv [IsAlgClosed k] (hC : IsLinearlyReductive.{u, v, u} k C) :
    ∃ (ι : Type v) (_ : DecidableEq ι) (V : ι → ComoduleCat.{u, v, v} k C)
      (_ : ∀ i, IsSimpleOrder (Subcomodule k C (V i)))
      (e : (⨁ i, Module.Dual k (V i) ⊗[k] V i) ≃ₗ[k] C),
      ⇑e = Comodule.directSumMatrixCoefficientTensor (R := k) (C := C) (fun i ↦ V i) := by
  classical
  obtain ⟨ι, V, hsimple, hV, hV'⟩ :=
    Comodule.exists_simple_family_pairwise_complete (k := k) (C := C)
  exact ⟨ι, inferInstance, V, hsimple, peterWeylEquiv _ hC hV hV', coe_peterWeylEquiv _ hC hV hV'⟩

/-! ### Arbitrary fields -/

/-- For a linearly reductive coalgebra over any field, the balanced coefficient maps of a family
of simple comodules to which every simple right coideal admits a nonzero morphism are jointly
surjective. -/
theorem directSumBalancedMatrixCoefficientTensor_surjective
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Function.Surjective
      (Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) V) := by
  have h := directSumMatrixCoefficientTensor_surjective V hC hV
  rw [← Comodule.directSumBalancedMatrixCoefficientTensor_comp_lmap_mkQ, LinearMap.coe_comp] at h
  exact h.of_comp

/-- **The algebraic Peter–Weyl theorem over an arbitrary field.** A linearly reductive coalgebra
`C` over any field is the direct sum of the tensor products of `Vᵢ*` and `Vᵢ` balanced over the
division algebras of comodule endomorphisms of the `Vᵢ`, for any family `(Vᵢ)` of pairwise
non-isomorphic simple comodules to one of which every simple right coideal admits a nonzero
morphism. The isomorphism sends `φ ⊗ v` in the summand of `Vᵢ` to the matrix coefficient
`(φ ⊗ id) ρ(v)`. No simple comodule is assumed to have only scalar endomorphisms. -/
def balancedPeterWeylEquiv (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    (⨁ i, BalancedTensorProduct k (Comodule.Hom k C (V i) (V i)) (Module.Dual k (V i)) (V i))
      ≃ₗ[k] C :=
  LinearEquiv.ofBijective (Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) V)
    ⟨Comodule.directSumBalancedMatrixCoefficientTensor_injective V hV,
      directSumBalancedMatrixCoefficientTensor_surjective V hC hV'⟩

/-- The Peter–Weyl isomorphism over an arbitrary field is the assembled balanced coefficient
map. -/
@[simp]
theorem coe_balancedPeterWeylEquiv (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    ⇑(balancedPeterWeylEquiv V hC hV hV') =
      Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) V :=
  (rfl)

/-- The inverse Peter–Weyl isomorphism over an arbitrary field sends the matrix coefficient of
`φ` and `v` to `φ ⊗ v` in the summand of `Vᵢ`. -/
@[simp]
theorem balancedPeterWeylEquiv_symm_matrixCoefficient (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0)
    (i : ι) (φ : Module.Dual k (V i)) (v : V i) :
    (balancedPeterWeylEquiv V hC hV hV').symm (Comodule.matrixCoefficient (C := C) φ v) =
      DirectSum.lof k ι
        (fun i ↦ BalancedTensorProduct k (Comodule.Hom k C (V i) (V i)) (Module.Dual k (V i)) (V i))
        i (BalancedTensorProduct.tmul k (Comodule.Hom k C (V i) (V i)) φ v) := by
  rw [LinearEquiv.symm_apply_eq, coe_balancedPeterWeylEquiv,
    Comodule.directSumBalancedMatrixCoefficientTensor_lof,
    Comodule.balancedMatrixCoefficientTensor_tmul]

omit [DecidableEq ι] in
/-- Over any field, the dimension of a linearly reductive coalgebra is the sum of the dimensions
of the coefficient spaces of a finite family of representatives of its simple comodules. -/
theorem finrank_eq_sum_finrank_matrixCoefficientSubmodule [Fintype ι]
    (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Module.finrank k C =
      ∑ i, Module.finrank k (Comodule.matrixCoefficientSubmodule (R := k) (C := C) (M := V i)) := by
  classical
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := C)
  rw [← (balancedPeterWeylEquiv V hC hV hV').finrank_eq, Module.finrank_directSum]
  exact Finset.sum_congr rfl fun i _ ↦ (Comodule.balancedMatrixCoefficientEquiv
    Comodule.isCompletelyReducible_of_isSimpleOrder).finrank_eq

omit [DecidableEq ι] in
/-- **Dimension formula over an arbitrary field.** The dimension of a linearly reductive
coalgebra over any field is the sum, over a finite family of representatives of its simple
comodules, of the squares of their dimensions divided by the dimensions of their division algebras
of comodule endomorphisms; each division is exact. -/
theorem finrank_eq_sum_sq_div_finrank_hom [Fintype ι] (hC : IsLinearlyReductive.{u, v, u} k C)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k C (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k C C, IsAtom S → ∃ i, ∃ f : Comodule.Hom k C S (V i), f ≠ 0) :
    Module.finrank k C =
      ∑ i, Module.finrank k (V i) ^ 2 / Module.finrank k (Comodule.Hom k C (V i) (V i)) := by
  rw [finrank_eq_sum_finrank_matrixCoefficientSubmodule V hC hV hV']
  exact Finset.sum_congr rfl fun i _ ↦ Comodule.finrank_matrixCoefficientSubmodule

/-- Over any field, every linearly reductive coalgebra is isomorphic, by the assembled balanced
coefficient map, to the direct sum of the tensor products of `Vᵢ*` and `Vᵢ` balanced over the
comodule endomorphisms of `Vᵢ`, for some family of simple comodules. -/
theorem exists_balancedPeterWeylEquiv (hC : IsLinearlyReductive.{u, v, u} k C) :
    ∃ (ι : Type v) (_ : DecidableEq ι) (V : ι → ComoduleCat.{u, v, v} k C)
      (_ : ∀ i, IsSimpleOrder (Subcomodule k C (V i)))
      (e : (⨁ i, BalancedTensorProduct k (Comodule.Hom k C (V i) (V i)) (Module.Dual k (V i))
        (V i)) ≃ₗ[k] C),
      ⇑e = Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := C) (fun i ↦ V i) := by
  classical
  obtain ⟨ι, V, hsimple, hV, hV'⟩ :=
    Comodule.exists_simple_family_pairwise_complete (k := k) (C := C)
  exact ⟨ι, inferInstance, V, hsimple, balancedPeterWeylEquiv _ hC hV hV',
    coe_balancedPeterWeylEquiv _ hC hV hV'⟩

/-! ### Two-sided equivariance -/

section Biregular

variable {H : Type v} [Ring H] [HopfAlgebra k H]
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Comodule k H (V i)] [∀ i, IsSimpleOrder (Subcomodule k H (V i))]

/-- **Two-sided equivariance of the Peter–Weyl isomorphism for simple comodules with scalar
endomorphisms.** For a linearly reductive Hopf algebra `H` over any field and simple comodules
`Vᵢ` with only scalar endomorphisms, the Peter–Weyl isomorphism `⨁ᵢ Vᵢ* ⊗ Vᵢ ≃ H` intertwines the
direct sum of the external coactions of the dual comodules `Vᵢ*` and the `Vᵢ` with the two-sided
regular coaction of `H ⊗ H` on `H`. For `H = O(G)`, it is an isomorphism of representations of
`G × G`, where `(a, b)` acts on a function `f` by `((a, b) · f)(g) = f(a⁻¹ g b)`, the first
factor of `G × G` acts on the `Vᵢ*` and the second on the `Vᵢ`. -/
theorem biregularCoact_peterWeylEquivOfForallExistsEqSmulId
    (hH : IsLinearlyReductive.{u, v, u} k H)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k H (V i) (V j), f = 0)
    (hend : ∀ i, ∀ f : Comodule.Hom k H (V i) (V i), ∃ c : k, f = c • Comodule.Hom.id k H (V i))
    (hV' : ∀ S : Subcomodule k H H, IsAtom S → ∃ i, ∃ f : Comodule.Hom k H S (V i), f ≠ 0)
    (x : ⨁ i, Module.Dual k (V i) ⊗[k] V i) :
    haveI (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
    letI : ∀ i, Comodule k (H ⊗[k] H) (Module.Dual k (V i) ⊗[k] V i) := fun i ↦
      letI := Comodule.dual k H (V i)
      Comodule.externalTensor
    Comodule.biregularCoact k H (peterWeylEquivOfForallExistsEqSmulId V hH hV hend hV' x) =
      (peterWeylEquivOfForallExistsEqSmulId V hH hV hend hV').toLinearMap.rTensor (H ⊗[k] H)
        (Comodule.directSumCoact (R := k) (C := H ⊗[k] H)
          (fun i ↦ Module.Dual k (V i) ⊗[k] V i) x) := by
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
  have he : (peterWeylEquivOfForallExistsEqSmulId V hH hV hend hV').toLinearMap =
      Comodule.directSumMatrixCoefficientTensor (R := k) (C := H) V :=
    LinearMap.ext fun y ↦ by
      rw [LinearEquiv.coe_toLinearMap, coe_peterWeylEquivOfForallExistsEqSmulId]
  rw [he, coe_peterWeylEquivOfForallExistsEqSmulId]
  exact Comodule.biregularCoact_directSumMatrixCoefficientTensor V x

/-- **Two-sided equivariance of the Peter–Weyl isomorphism.** For a linearly reductive Hopf
algebra `H` over an algebraically closed field, the Peter–Weyl isomorphism `⨁ᵢ Vᵢ* ⊗ Vᵢ ≃ H`
intertwines the direct sum of the external coactions of the dual comodules `Vᵢ*` and the `Vᵢ`
with the two-sided regular coaction of `H ⊗ H` on `H`. For `H = O(G)`, it is an isomorphism of
representations of `G × G`, where `(a, b)` acts on a function `f` by
`((a, b) · f)(g) = f(a⁻¹ g b)`, the first factor of `G × G` acts on the `Vᵢ*` and the second on
the `Vᵢ`. -/
theorem biregularCoact_peterWeylEquiv [IsAlgClosed k] (hH : IsLinearlyReductive.{u, v, u} k H)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k H (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k H H, IsAtom S → ∃ i, ∃ f : Comodule.Hom k H S (V i), f ≠ 0)
    (x : ⨁ i, Module.Dual k (V i) ⊗[k] V i) :
    haveI (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
    letI : ∀ i, Comodule k (H ⊗[k] H) (Module.Dual k (V i) ⊗[k] V i) := fun i ↦
      letI := Comodule.dual k H (V i)
      Comodule.externalTensor
    Comodule.biregularCoact k H (peterWeylEquiv V hH hV hV' x) =
      (peterWeylEquiv V hH hV hV').toLinearMap.rTensor (H ⊗[k] H)
        (Comodule.directSumCoact (R := k) (C := H ⊗[k] H)
          (fun i ↦ Module.Dual k (V i) ⊗[k] V i) x) :=
  biregularCoact_peterWeylEquivOfForallExistsEqSmulId V hH hV (fun _ f ↦ f.exists_eq_smul_id)
    hV' x

/-- **Two-sided equivariance of the Peter–Weyl isomorphism over an arbitrary field.** For a
linearly reductive Hopf algebra `H` over any field, the Peter–Weyl isomorphism
`⨁ᵢ Vᵢ* ⊗_{Eᵢ} Vᵢ ≃ H`, on the tensor products balanced over the division algebras `Eᵢ` of
comodule endomorphisms of the `Vᵢ`, intertwines the direct sum of the coactions of `H ⊗ H` on the
`Vᵢ* ⊗_{Eᵢ} Vᵢ` with the two-sided regular coaction of `H ⊗ H` on `H`. For `H = O(G)`, it is an
isomorphism of representations of `G × G`, where `(a, b)` acts on a function `f` by
`((a, b) · f)(g) = f(a⁻¹ g b)`, the first factor of `G × G` acts on the `Vᵢ*` and the second on
the `Vᵢ`. No simple comodule is assumed to have only scalar endomorphisms. -/
theorem biregularCoact_balancedPeterWeylEquiv (hH : IsLinearlyReductive.{u, v, u} k H)
    (hV : Pairwise fun i j ↦ ∀ f : Comodule.Hom k H (V i) (V j), f = 0)
    (hV' : ∀ S : Subcomodule k H H, IsAtom S → ∃ i, ∃ f : Comodule.Hom k H S (V i), f ≠ 0)
    (x : ⨁ i, BalancedTensorProduct k (Comodule.Hom k H (V i) (V i)) (Module.Dual k (V i))
      (V i)) :
    haveI (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
    letI : ∀ i, Comodule k (H ⊗[k] H)
        (BalancedTensorProduct k (Comodule.Hom k H (V i) (V i)) (Module.Dual k (V i)) (V i)) :=
      fun i ↦ Comodule.balancedDualTensor k H (V i)
    Comodule.biregularCoact k H (balancedPeterWeylEquiv V hH hV hV' x) =
      (balancedPeterWeylEquiv V hH hV hV').toLinearMap.rTensor (H ⊗[k] H)
        (Comodule.directSumCoact (R := k) (C := H ⊗[k] H)
          (fun i ↦ BalancedTensorProduct k (Comodule.Hom k H (V i) (V i)) (Module.Dual k (V i))
            (V i)) x) := by
  have (i : ι) : Module.Finite k (V i) := Comodule.finite_of_isSimpleOrder (C := H)
  have he : (balancedPeterWeylEquiv V hH hV hV').toLinearMap =
      Comodule.directSumBalancedMatrixCoefficientTensor (R := k) (C := H) V :=
    LinearMap.ext fun y ↦ by rw [LinearEquiv.coe_toLinearMap, coe_balancedPeterWeylEquiv]
  rw [he, coe_balancedPeterWeylEquiv]
  exact Comodule.biregularCoact_directSumBalancedMatrixCoefficientTensor V x

end Biregular

end TauCeti.Coalgebra.IsLinearlyReductive

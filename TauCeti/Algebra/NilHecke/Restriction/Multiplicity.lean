/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Classification
public import TauCeti.Algebra.NilHecke.Concatenation.Grading
public import TauCeti.Algebra.NilHecke.Coinvariant.Dimension
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.BaseFinite
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basis
import TauCeti.Algebra.Bigraded.InternalGrading

/-!
# Graded multiplicities in Kato's theorem

Over a field `K`, restrict the normalised coinvariant module `L(n + m)` of the nilHecke algebra
`NHₙ₊ₘ` along the concatenation map `NHₙ ⊗ NHₘ → NHₙ₊ₘ`, with the unsigned total grading on the
tensor product. The result is a finite-dimensional graded `NHₙ ⊗ NHₘ`-module, so it has a class
in the graded Grothendieck group `G₀^gr(fdmod (NHₙ ⊗ NHₘ))` of finite-dimensional graded modules,
a module over `ℤ[q,q⁻¹]` with `[M⟨d⟩] = qᵈ [M]`.

Every graded simple `NHₙ ⊗ NHₘ`-module is a shift of `L(n) ⊠ L(m)`
(`TauCeti.NilHeckeAlgebra.exists_iso_shiftObj_outerCoinvariantModule`), so the class of
`L(n) ⊠ L(m)` spans `G₀^gr`, and since the graded dimension of `L(n) ⊠ L(m)` is the nonzero
`[n]! [m]!`, it is a basis: `G₀^gr(fdmod (NHₙ ⊗ NHₘ))` is free of rank one on `[L(n) ⊠ L(m)]`.
The coordinate of a class in this basis is its graded composition multiplicity of
`L(n) ⊠ L(m)`. Comparing graded dimensions, `[n + m]! = c [n]! [m]!`, gives the graded
multiplicity of Kato's theorem: the Gaussian binomial

`[L(n + m)] = [n + m choose n] [L(n) ⊠ L(m)]`.

## Main definitions

* `TauCeti.NilHeckeAlgebra.restrictedCoinvariantModule`: the coinvariant module of `n + m`
  strands as a graded `NHₙ ⊗ NHₘ`-module.
* `TauCeti.NilHeckeAlgebra.normalizedRestrictedCoinvariantModule`: the restriction of `L(n + m)`.
* `TauCeti.NilHeckeAlgebra.normalizedOuterCoinvariantModule`: the outer tensor product
  `L(n) ⊠ L(m)` of the normalised simple modules.
* `TauCeti.NilHeckeAlgebra.outerCoinvariantClassBasis`: the basis `[L(n) ⊠ L(m)]` of
  `G₀^gr(fdmod (NHₙ ⊗ NHₘ))` over `ℤ[q,q⁻¹]`.

## Main results

* `TauCeti.NilHeckeAlgebra.smulGradedDimension_normalizedOuterCoinvariantModule`:
  `gdim (L(n) ⊠ L(m)) = [n]! [m]!`.
* `TauCeti.NilHeckeAlgebra.laurentK0_baseFinite_of_normalizedRestrictedCoinvariantModule`:
  **Kato's graded multiplicities**, `[L(n + m)] = [n + m choose n] [L(n) ⊠ L(m)]` in `G₀^gr`.
* `TauCeti.NilHeckeAlgebra.outerCoinvariantClassBasis_repr_normalizedRestrictedCoinvariantModule`:
  the graded multiplicity of `L(n) ⊠ L(m)` in the restriction of `L(n + m)` is
  `[n + m choose n]`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11(2), for Kato's theorem on the restriction of `L(n + m)` to
  `NHₙ ⊗ NHₘ`.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open CategoryTheory LaurentPolynomial PolynomialCoinvariant
open scoped TensorProduct

universe u

/-! ### The graded restriction of the coinvariant module -/

section Restriction

variable (R : Type u) [CommRing R] (n m : ℕ)

/-- **The restriction of the graded coinvariant module** `Polₙ₊ₘ/Λₙ₊ₘ⁺Polₙ₊ₘ` to `NHₙ ⊗ NHₘ`,
the first factor acting on the first `n` strands and the second on the last `m`, with the
grading of the coinvariant module, in which the class of a variable has degree two. -/
abbrev restrictedCoinvariantModule : GradedModuleCat (tensorProductGrading R n m).piece where
  carrier := PolynomialCoinvariant R (Fin (n + m))
  grading := coinvariantGrading R (n + m)
  gradedSMul := ⟨fun {_ _} _ _ hz hq ↦ by
    rw [tensorProduct_smul_eq_concat_smul]
    exact (coinvariantModule R (n + m)).gradedSMul.smul_mem (concat_mem_gradedPiece hz) hq⟩

/-- **The restriction of `L(n + m)` to `NHₙ ⊗ NHₘ`**: the restricted coinvariant module shifted
down by `(n + m)(n + m - 1)/2`, like the normalised module `L(n + m)`. -/
abbrev normalizedRestrictedCoinvariantModule :
    GradedModuleCat (tensorProductGrading R n m).piece :=
  (restrictedCoinvariantModule R n m).shiftObj (-((n + m).choose 2 : ℤ))

/-- **The outer tensor product `L(n) ⊠ L(m)`** of the normalised coinvariant modules: the outer
coinvariant module shifted down by `n(n-1)/2 + m(m-1)/2`. -/
abbrev normalizedOuterCoinvariantModule : GradedModuleCat (tensorProductGrading R n m).piece :=
  (outerCoinvariantModule R n m).shiftObj (-(n.choose 2 + m.choose 2 : ℤ))

end Restriction

/-! ### Graded dimensions -/

section GradedDimension

variable (K : Type u) [Field K] (n m : ℕ)

/-- The restriction of `L(n + m)` has the graded dimension `[n + m]!` of `L(n + m)`. -/
theorem smulGradedDimension_normalizedRestrictedCoinvariantModule :
    (normalizedRestrictedCoinvariantModule K n m).smulGradedDimension 1 =
      laurentQuantumFactorial (n + m) := by
  rw [← smulGradedDimension_normalizedCoinvariantModule K (n + m),
    GradedModuleCat.smulGradedDimension_shiftObj, GradedModuleCat.smulGradedDimension_shiftObj]
  congr 1
  ext p
  rw [GradedModuleCat.coeff_smulGradedDimension, GradedModuleCat.coeff_smulGradedDimension,
    one_smul, one_smul]

/-- The outer coinvariant module has graded dimension `q^(n(n-1)/2 + m(m-1)/2) [n]! [m]!`. -/
@[simp]
theorem smulGradedDimension_outerCoinvariantModule :
    (outerCoinvariantModule K n m).smulGradedDimension 1 =
      T (n.choose 2 + m.choose 2 : ℤ) *
        (laurentQuantumFactorial n * laurentQuantumFactorial m) := by
  have hsupp {M : Type u} [AddCommGroup M] [Module K M] [Module.Finite K M]
      (G : InternalGrading K M ℤ) : HasFiniteLaurentSupport K fun p ↦ G.piece p :=
    ⟨fun _ ↦ inferInstance, G.finite_support_finrank_piece⟩
  have h := InternalGrading.gradedDimension_tensorProduct (coinvariantGrading K n)
    (coinvariantGrading K m) basisOfSymmetric_artinMonomialBasis_mem_coinvariantGrading_piece
    basisOfSymmetric_artinMonomialBasis_mem_coinvariantGrading_piece (hsupp _) (hsupp _)
    (hsupp _)
  have hcoinv (r : ℕ) : gradedDimension K (fun p ↦ (coinvariantGrading K r).piece p) (hsupp _) =
      T (r.choose 2 : ℤ) * laurentQuantumFactorial r := by
    rw [← smulGradedDimension_coinvariantModule K r]
    ext p
    rw [coeff_gradedDimension, GradedModuleCat.coeff_smulGradedDimension, one_smul]
  rw [hcoinv, hcoinv] at h
  rw [T_add, mul_mul_mul_comm, ← h]
  ext p
  rw [coeff_gradedDimension, GradedModuleCat.coeff_smulGradedDimension, one_smul]

/-- **`gdim (L(n) ⊠ L(m)) = [n]! [m]!`.** -/
theorem smulGradedDimension_normalizedOuterCoinvariantModule :
    (normalizedOuterCoinvariantModule K n m).smulGradedDimension 1 =
      laurentQuantumFactorial n * laurentQuantumFactorial m := by
  rw [GradedModuleCat.smulGradedDimension_shiftObj, smulGradedDimension_outerCoinvariantModule,
    ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

end GradedDimension

/-! ### Kato's graded multiplicities -/

section Multiplicity

variable (K : Type u) [Field K] (n m : ℕ)

/-- The restriction of `L(n + m)` as a finite-dimensional graded module. -/
abbrev normalizedRestrictedCoinvariantModuleBaseFinite :
    (gradedBaseFiniteModules (tensorProductGrading K n m).piece).FullSubcategory :=
  ⟨normalizedRestrictedCoinvariantModule K n m, gradedBaseFiniteModules_iff.2 inferInstance⟩

/-- `L(n) ⊠ L(m)` as a finite-dimensional graded module. -/
abbrev normalizedOuterCoinvariantModuleBaseFinite :
    (gradedBaseFiniteModules (tensorProductGrading K n m).piece).FullSubcategory :=
  ⟨normalizedOuterCoinvariantModule K n m, gradedBaseFiniteModules_iff.2 inferInstance⟩

/-- Every graded simple `NHₙ ⊗ NHₘ`-module is a shift of `L(n) ⊠ L(m)`: the classification
`TauCeti.NilHeckeAlgebra.exists_iso_shiftObj_outerCoinvariantModule` for the normalised outer
tensor product. -/
theorem exists_iso_shiftObj_normalizedOuterCoinvariantModule
    (M : GradedModuleCat.{u} (tensorProductGrading K n m).piece) [Simple M] :
    ∃ d : ℤ, Nonempty (M ≅ (normalizedOuterCoinvariantModule K n m).shiftObj d) := by
  obtain ⟨e, ⟨φ⟩⟩ := exists_iso_shiftObj_outerCoinvariantModule M
  set c : ℤ := n.choose 2 + m.choose 2
  refine ⟨e + c, ⟨φ ≪≫ eqToIso ?_ ≪≫
    ((GradedModuleCat.shiftFunctorAddIso _ (-c) (e + c)).app _).symm⟩⟩
  rw [show -c + (e + c) = e by ring, GradedModuleCat.shiftFunctor_obj]

/-- **`G₀^gr(fdmod (NHₙ ⊗ NHₘ))` is free of rank one on the class of `L(n) ⊠ L(m)`.** Every
finite-dimensional graded simple is a shift of `L(n) ⊠ L(m)`, so its class spans, and its graded
dimension `[n]! [m]!` is nonzero, so it is linearly independent. -/
def outerCoinvariantClassBasis :
    Module.Basis Unit (LaurentPolynomial ℤ)
      (LaurentK0.{u} (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)) :=
  Module.Basis.mk (v := fun _ ↦ LaurentK0.of.{u}
      (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)
      (normalizedOuterCoinvariantModuleBaseFinite K n m))
    (linearIndependent_laurentK0_baseFinite_of_smulGradedDimension (fun _ ↦ .one)
      (fun _ ↦ SetLike.GradedOne.one_mem) _ (fun _ _ h ↦ absurd rfl h) fun _ ↦ by
        rw [smulGradedDimension_normalizedOuterCoinvariantModule]
        exact mul_ne_zero (laurentQuantumFactorial_ne_zero n) (laurentQuantumFactorial_ne_zero m))
    (span_range_laurentK0_baseFinite_eq_top _ fun M hM ↦ by
      have := hM
      obtain ⟨d, hd⟩ := exists_iso_shiftObj_normalizedOuterCoinvariantModule K n m M.obj
      exact ⟨(), d, hd⟩).ge

/-- The basis vector of `outerCoinvariantClassBasis` is the class of `L(n) ⊠ L(m)`. -/
@[simp]
theorem outerCoinvariantClassBasis_apply (i : Unit) :
    outerCoinvariantClassBasis K n m i =
      LaurentK0.of.{u} (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)
        (normalizedOuterCoinvariantModuleBaseFinite K n m) :=
  Module.Basis.mk_apply _ _ i

/-- **Kato's graded multiplicities.** In the graded Grothendieck group of finite-dimensional
graded `NHₙ ⊗ NHₘ`-modules, the restriction of `L(n + m)` has class
`[n + m choose n] [L(n) ⊠ L(m)]`: its graded composition factors are the shifts of
`L(n) ⊠ L(m)`, with graded multiplicity the Gaussian binomial `[n + m]! / ([n]! [m]!)`. -/
theorem laurentK0_baseFinite_of_normalizedRestrictedCoinvariantModule :
    LaurentK0.of.{u} (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)
        (normalizedRestrictedCoinvariantModuleBaseFinite K n m) =
      laurentQuantumBinomial (n + m) n •
        LaurentK0.of.{u} (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)
          (normalizedOuterCoinvariantModuleBaseFinite K n m) := by
  set b := outerCoinvariantClassBasis K n m
  set x := LaurentK0.of.{u}
    (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)
    (normalizedRestrictedCoinvariantModuleBaseFinite K n m)
  -- `x` is a multiple `c • [L(n) ⊠ L(m)]`; comparing graded dimensions determines `c`.
  have hx : x = b.repr x () • LaurentK0.of.{u}
      (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)
      (normalizedOuterCoinvariantModuleBaseFinite K n m) := by
    simpa [b] using (b.sum_repr x).symm
  have h := congr(gradedBaseFiniteIdempotentCoordinate (𝒜 := (tensorProductGrading K n m).piece)
    (e := 1) .one SetLike.GradedOne.one_mem $hx)
  rw [map_smul, gradedBaseFiniteIdempotentCoordinate_of, gradedBaseFiniteIdempotentCoordinate_of,
    smulGradedDimension_normalizedRestrictedCoinvariantModule,
    smulGradedDimension_normalizedOuterCoinvariantModule, smul_eq_mul] at h
  have hbin := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left, mul_assoc] at hbin
  rw [hx, mul_right_cancel₀ (mul_ne_zero (laurentQuantumFactorial_ne_zero n)
    (laurentQuantumFactorial_ne_zero m)) (h.symm.trans hbin.symm)]

/-- **The graded multiplicity of `L(n) ⊠ L(m)` in the restriction of `L(n + m)`** is the
Gaussian binomial `[n + m choose n]`. -/
@[simp]
theorem outerCoinvariantClassBasis_repr_normalizedRestrictedCoinvariantModule (i : Unit) :
    (outerCoinvariantClassBasis K n m).repr
        (LaurentK0.of.{u} (gradedBaseFiniteModulesExactStructure (tensorProductGrading K n m).piece)
          (normalizedRestrictedCoinvariantModuleBaseFinite K n m)) i =
      laurentQuantumBinomial (n + m) n := by
  rw [laurentK0_baseFinite_of_normalizedRestrictedCoinvariantModule,
    ← outerCoinvariantClassBasis_apply K n m i,
    LinearEquiv.map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

end Multiplicity

end TauCeti.NilHeckeAlgebra

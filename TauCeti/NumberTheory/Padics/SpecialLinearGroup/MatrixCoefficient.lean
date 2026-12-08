/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.SpecialLinearGroup.AlgebraicFunctions
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Instances.Matrix
import TauCeti.Algebra.CentralSimple.End
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.NumberTheory.Padics.SpecialLinearGroup.SymmetricPower
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.MatrixCoefficient
import TauCeti.RingTheory.SimpleRing.Submodule

/-!
# Matrix coefficients of `Symᵏ(K²)` and the graded algebraic functions on `SL₂(ℤ_p)`

Let `G` be a subgroup of `SL_n(ℤ_p)` acting on `W = Symᵏ(Kⁿ)` through `SL_n(ℤ_p) → GL_n(K)`
(`TauCeti.symPowerSubgroupRep`), for a topological field `K` over `ℚ_p`. An endomorphism `A` of `W`
gives the continuous matrix coefficient `g ↦ tr(A ∘ Symᵏ(g))` on `G`
(`TauCeti.symPowerMatrixCoeff`); identifying `End_K(W) = W ⊗ W^*`, it sends `w ⊗ φ` to
`g ↦ φ(g · w)`. Translating a matrix coefficient on both sides, `f ↦ (g ↦ f (g₁ * g * g₂))`,
multiplies `A` on both sides, `A ↦ Symᵏ(g₂) ∘ A ∘ Symᵏ(g₁)`. The matrix coefficients are algebraic
of degree at most `k`: the entries of the matrix of `Symᵏ(g)` are the coefficients of the forms
`Xᵗ(g)`, of degree `k` in the entries of `g`.

For `n = 2` and `G` open, this file shows that for `k = m + 1` the matrix coefficients map
isomorphically onto the graded piece `C^alg_{≤m+1} / C^alg_{≤m}` of the degree filtration of the
algebraic functions (`TauCeti.symPowerMatrixCoeffEquiv`), with `W = Sym^{m+1}(K²)`. The isomorphism
intertwines `A ↦ Sym(g₂) ∘ A ∘ Sym(g₁)` with the translation `f ↦ (g ↦ f (g₁ * g * g₂))`. These
maps are not an action of `G × G`, since they reverse the order in `g₁`; with `g₁⁻¹` in place of
`g₁` they become the actions `A ↦ Sym(g₂) ∘ A ∘ Sym(g₁)⁻¹` and `f ↦ (g ↦ f (g₁⁻¹ * g * g₂))` of
`G × G`, so the graded pieces are `W ⊗ W^*` as representations of `G × G`: the graded form of the
algebraic Peter–Weyl theorem for `G`.

The argument uses no weights. The `K`-subspace of those `A` whose matrix coefficient lies in a
translation-stable subspace of `C(G, K)` is stable under multiplication on both sides by the
operators `Symᵏ(g)`, `g ∈ G`. These span `End_K(W)`, because `W` is absolutely irreducible on the
open subgroup `G` (`TauCeti.span_range_symPowerSubgroupRep_eq_top`), so the
subspace is a two-sided ideal of the simple algebra `End_K(W)`, hence `0` or everything. The
matrix coefficient of the endomorphism `w ↦ w(1, 0) · xᵏ` (with `w` read as a binary form) is
`g ↦ g₀₀ᵏ`; it is nonzero and, for `G` open, not of degree `k - 1`, because an open subgroup is
Zariski dense (`TauCeti.ker_polynomialRestriction_fin_two`). Injectivity onto the graded piece and
the dimension count `(m + 2)²` of `TauCeti.finrank_algebraicFunctionsDegreeLE_quotient` give the
isomorphism.

## Main definitions

* `TauCeti.symPowerSubgroupRep`: the representation `g ↦ Symᵏ(g)` of `G ≤ SL_n(ℤ_p)` on
  `Symᵏ(Kⁿ)`.
* `TauCeti.symPowerMatrixCoeff`: the matrix coefficients `End_K(Symᵏ(Kⁿ)) → C(G, K)`.
* `TauCeti.symPowerMatrixCoeffEquiv`: for open `G ≤ SL₂(ℤ_p)`, the isomorphism
  `End_K(Sym^{m+1}(K²)) ≃ C^alg_{≤m+1} / C^alg_{≤m}`.

## Main results

* `TauCeti.symPowerMatrixCoeff_comp_mul_mul`: translating a matrix coefficient on both sides
  multiplies the endomorphism on both sides.
* `TauCeti.symPowerMatrixCoeff_mem_algebraicFunctionsDegreeLE`: the matrix coefficients of
  `Symᵏ(Kⁿ)` are algebraic of degree at most `k`.
* `TauCeti.span_range_symPowerSubgroupRep_eq_top`: on an open subgroup of `SL₂(ℤ_p)`, the
  operators `Symᵏ(g)` span `End_K(Symᵏ(K²))`.
* `TauCeti.comap_symPowerMatrixCoeff_eq_bot_or_eq_top`: on an open subgroup of `SL₂(ℤ_p)`,
  `End_K(Symᵏ(K²)) = W ⊗ W^*` is irreducible under two-sided translation: the endomorphisms whose
  matrix coefficients lie in a translation-stable subspace of `C(G, K)` are `0` or everything.
* `TauCeti.symPowerMatrixCoeff_injective`: on an open subgroup of `SL₂(ℤ_p)`, the matrix
  coefficients of `Symᵏ(K²)` are linearly independent.
* `TauCeti.symPowerMatrixCoeff_succ_mem_algebraicFunctionsDegreeLE_iff_eq_zero`: on an open
  subgroup of `SL₂(ℤ_p)`, a matrix coefficient of `Sym^{m+1}(K²)` has degree at most `m` only if
  it is zero.
* `TauCeti.symPowerMatrixCoeffEquiv_mul_mul`: the isomorphism with the graded piece intertwines
  multiplication on both sides with two-sided translation.

## References

* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), 123–152, §6, the description of `C^alg_{≤k} / C^alg_{≤k-1}`.
* K. Ardakov and S. Wadsley, *On irreducible representations of compact `p`-adic analytic
  groups*, Ann. of Math. (2) 178 (2013), 453–557, §11.2.
-/

public section

open MvPolynomial Matrix
open scoped TensorProduct

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-! ### Matrix coefficients -/

section MatrixCoeff

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [TopologicalSpace K] [IsTopologicalRing K]
  [ContinuousSMul ℚ_[p] K] {n : ℕ} (G : Subgroup (SpecialLinearGroup (Fin n) ℤ_[p])) (k : ℕ)

omit [TopologicalSpace K] [IsTopologicalRing K] [ContinuousSMul ℚ_[p] K] in
/-- The representation `g ↦ Symᵏ(g)` of a subgroup `G` of `SL_n(ℤ_p)` on `Symᵏ(Kⁿ)`, through
`SL_n(ℤ_p) → GL_n(K)`. -/
noncomputable def symPowerSubgroupRep : Representation K G (Sym[K]^k(Fin n → K)) :=
  (symPowerRep K n k).comp (SpecialLinearGroup.toGL.comp
    ((SpecialLinearGroup.map ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)).comp G.subtype))

omit [TopologicalSpace K] [IsTopologicalRing K] [ContinuousSMul ℚ_[p] K] in
/-- `g ∈ G` acts on `Symᵏ(Kⁿ)` by `Symᵏ` of its image in `GL_n(K)`. -/
@[simp]
theorem symPowerSubgroupRep_apply (g : G) :
    symPowerSubgroupRep K G k g = symPowerRep K n k (SpecialLinearGroup.toGL
      (SpecialLinearGroup.map ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)
        (g : SpecialLinearGroup (Fin n) ℤ_[p]))) :=
  (rfl)

/-- The trace of `A ∘ Symᵏ(g)` depends continuously on `g`: in the basis of pure symmetric tensors
of standard basis vectors, the matrix of `Symᵏ(g)` is the image of a continuous matrix over
`ℤ_p`. -/
private theorem continuous_trace_mul_symPowerSubgroupRep
    (A : Module.End K (Sym[K]^k(Fin n → K))) :
    Continuous fun g : G ↦ LinearMap.trace K _ (A * symPowerSubgroupRep K G k g) := by
  have hι : Continuous ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom) :=
    (continuous_algebraMap ℚ_[p] K).comp continuous_subtypeVal
  simp_rw [LinearMap.trace_eq_matrix_trace K ((Pi.basisFun K (Fin n)).symmetricPower k),
    LinearMap.toMatrix_mul, symPowerSubgroupRep_apply, SpecialLinearGroup.toGL_map,
    toMatrix_symPowerRep_map]
  exact (continuous_const.matrix_mul ((continuous_toMatrix_symPowerRep.comp
    (SpecialLinearGroup.continuous_toGL.comp continuous_subtypeVal)).matrix_map hι)).matrix_trace

/-- **Matrix coefficients of `Symᵏ(Kⁿ)`.** An endomorphism `A` of `Symᵏ(Kⁿ)` gives the continuous
function `g ↦ tr(A ∘ Symᵏ(g))` on a subgroup `G` of `SL_n(ℤ_p)`, which acts through
`SL_n(ℤ_p) → GL_n(K)`. Identifying `End_K(W) = W ⊗ W^*`, it sends `w ⊗ φ` to `g ↦ φ(g · w)`. -/
noncomputable def symPowerMatrixCoeff : Module.End K (Sym[K]^k(Fin n → K)) →ₗ[K] C(G, K) where
  toFun A := ⟨_, continuous_trace_mul_symPowerSubgroupRep K G k A⟩
  map_add' A B := by
    ext g
    simp [add_mul]
  map_smul' c A := by
    ext g
    simp

/-- The matrix coefficient of `A` takes at `g` the value `tr(A ∘ Symᵏ(g))`. -/
@[simp]
theorem symPowerMatrixCoeff_apply (A : Module.End K (Sym[K]^k(Fin n → K))) (g : G) :
    symPowerMatrixCoeff K G k A g = LinearMap.trace K _ (A * symPowerSubgroupRep K G k g) :=
  (rfl)

/-- **Matrix coefficients are equivariant.** Translating the matrix coefficient of `A` on both
sides, `g ↦ f (g₁ * g * g₂)`, gives the matrix coefficient of `Symᵏ(g₂) ∘ A ∘ Symᵏ(g₁)`. -/
theorem symPowerMatrixCoeff_comp_mul_mul (g₁ g₂ : G) (A : Module.End K (Sym[K]^k(Fin n → K))) :
    (symPowerMatrixCoeff K G k A).comp
        ⟨fun g ↦ g₁ * g * g₂, (continuous_const.mul continuous_id).mul continuous_const⟩ =
      symPowerMatrixCoeff K G k
        (symPowerSubgroupRep K G k g₂ * A * symPowerSubgroupRep K G k g₁) := by
  ext g
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, symPowerMatrixCoeff_apply, map_mul]
  -- `tr(A g₁ g g₂) = tr(g₂ A g₁ g)` by cyclicity of the trace.
  rw [← mul_assoc, ← mul_assoc, LinearMap.trace_mul_comm]
  simp only [mul_assoc]

/-- The coefficients of `∏_{i ∈ s} (∑ⱼ gⱼᵢ Xⱼ)`, a polynomial whose coefficients are functions of
`g ∈ G`, are algebraic of degree at most the number of factors. -/
private theorem coeff_prod_map_mem_algebraicFunctionsDegreeLE (s : Multiset (Fin n))
    (u : Fin n →₀ ℕ) :
    (s.map fun i ↦ ∑ j, C (entryFunction K G j i) * X j :
        Multiset (MvPolynomial (Fin n) C(G, K))).prod.coeff u ∈
      algebraicFunctionsDegreeLE K G (Multiset.card s) := by
  classical
  induction s using Multiset.induction_on generalizing u with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs
    · exact (mem_algebraicFunctionsDegreeLE_iff K G).mpr ⟨1, by simp, map_one _⟩
    · exact zero_mem _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul, Multiset.card_cons, add_comm]
    refine Submodule.sum_mem _ fun x _ ↦ mul_mem_algebraicFunctionsDegreeLE K G ?_ (ih x.2)
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · exact (mem_algebraicFunctionsDegreeLE_iff K G).mpr ⟨X (j, i), by simp, by simp⟩
    · rw [mul_zero]
      exact zero_mem _

/-- **Matrix coefficients are algebraic.** Every matrix coefficient of `Symᵏ(Kⁿ)` on a subgroup
`G` of `SL_n(ℤ_p)` is algebraic of degree at most `k`: the entries of the matrix of `Symᵏ(g)` are
coefficients of the forms `Xᵗ(g)`, of degree `k` in the entries of `g`. -/
theorem symPowerMatrixCoeff_mem_algebraicFunctionsDegreeLE
    (A : Module.End K (Sym[K]^k(Fin n → K))) :
    symPowerMatrixCoeff K G k A ∈ algebraicFunctionsDegreeLE K G k := by
  classical
  let b := (Pi.basisFun K (Fin n)).symmetricPower k
  let E : Matrix (Fin n) (Fin n) C(G, K) := Matrix.of fun i j ↦ entryFunction K G i j
  -- `tr(A ∘ Symᵏ(g)) = ∑ₛₜ Aₛₜ Symᵏ(g)ₜₛ`, where `Symᵏ(g)ₜₛ` is the coefficient of `Xᵗ` in
  -- `Xˢ(g)`, the substitution of the matrix `E` of entry functions evaluated at `g`.
  have h : symPowerMatrixCoeff K G k A = ∑ s, ∑ t, LinearMap.toMatrix b b A s t •
      (polynomialAction E (monomial (Multiset.toFinsupp (s : Multiset (Fin n))) 1)).coeff
        (Multiset.toFinsupp (t : Multiset (Fin n))) := by
    ext g
    have hE : E.map (ContinuousMap.evalAlgHom K K g) =
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map
          ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom) (g : SpecialLinearGroup (Fin n) ℤ_[p])) :
            Matrix (Fin n) (Fin n) K) := by
      ext i j
      simp [E, SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.map_apply_coe]
    have hc (s t : Sym (Fin n) k) :
        (polynomialAction E (monomial (Multiset.toFinsupp (s : Multiset (Fin n))) 1)).coeff
          (Multiset.toFinsupp (t : Multiset (Fin n))) g =
        LinearMap.toMatrix b b (symPowerSubgroupRep K G k g) t s := by
      have hm := congr(($(map_linearSubst (ContinuousMap.evalAlgHom K K g : C(G, K) →+* K) Eᵀ
        (monomial (Multiset.toFinsupp (s : Multiset (Fin n))) 1))).coeff
          (Multiset.toFinsupp (t : Multiset (Fin n))))
      simp only [coeff_map, map_monomial, map_one, transpose_map] at hm
      rw [symPowerSubgroupRep_apply, toMatrix_symPowerRep_apply, ← hE,
        polynomialAction_eq_linearSubst_transpose, polynomialAction_eq_linearSubst_transpose]
      exact hm
    simp [LinearMap.trace_eq_matrix_trace K b, LinearMap.toMatrix_mul, Matrix.trace,
      Matrix.mul_apply, hc, Finset.sum_apply]
  rw [h]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
  rw [polynomialAction_eq_linearSubst_transpose, ← prod_map_X_eq_monomial, map_multiset_prod,
    Multiset.map_map]
  simpa [Function.comp_def, E] using
    coeff_prod_map_mem_algebraicFunctionsDegreeLE K G (s : Multiset (Fin n)) _

end MatrixCoeff

/-! ### Open subgroups of `SL₂(ℤ_p)` -/

section FinTwo

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [TopologicalSpace K] [IsTopologicalRing K]
  [ContinuousSMul ℚ_[p] K] {G : Subgroup (SpecialLinearGroup (Fin 2) ℤ_[p])}

omit [Algebra ℚ_[p] K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousSMul ℚ_[p] K] in
/-- The endomorphism `w ↦ w(1, 0) · xᵏ` of `Symᵏ(K²)`, where `w` is read as a binary form of
degree `k` and `xᵏ` is the `k`-th power of the first standard basis vector. Its matrix coefficient
is `g ↦ g₀₀ᵏ`. -/
private noncomputable def firstEntryPowEnd (k : ℕ) : Module.End K (Sym[K]^k(Fin 2 → K)) :=
  (((aeval (Pi.single 0 1 : Fin 2 → K)).toLinearMap ∘ₗ
      (homogeneousSubmodule (Fin 2) K k).subtype) ∘ₗ
    (symPowerRepEquivPolynomialRep K 2 k).toLinearEquiv.toLinearMap).smulRight
    (⨂ₛ[K] _ : Fin k, (Pi.single 0 1 : Fin 2 → K))

/-- The matrix coefficient of `firstEntryPowEnd` is the restriction of `x ^ k`, the `k`-th power
of the upper left entry. -/
private theorem symPowerMatrixCoeff_firstEntryPowEnd (k : ℕ) :
    symPowerMatrixCoeff K G k (firstEntryPowEnd K k) =
      polynomialRestriction K G (X (0, 0) ^ k) := by
  ext g
  have hsr (f : Sym[K]^k(Fin 2 → K) →ₗ[K] K) (x : Sym[K]^k(Fin 2 → K))
      (B : Module.End K (Sym[K]^k(Fin 2 → K))) : f.smulRight x * B = (f ∘ₗ B).smulRight x :=
    LinearMap.ext fun _ ↦ by simp
  simp [firstEntryPowEnd, hsr,
    coe_symPowerRepEquivPolynomialRep_tprod, Fin.sum_univ_two,
    SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.map_apply_coe]

/-- On an open subgroup of `SL₂(ℤ_p)`, the function `g ↦ g₀₀ ^ (m + 1)` is not algebraic of
degree at most `m`. A polynomial `Q` of degree at most `m` restricting to it would make
`x ^ (m + 1) - Q` a multiple of `xw - yz - 1`; substituting the curve `!![t, 1; -1, 0]` of
determinant one gives `t ^ (m + 1) = Q(t, 1, -1, 0)`, which has degree at most `m`. -/
private theorem polynomialRestriction_X_pow_not_mem
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (m : ℕ) :
    polynomialRestriction K G (X (0, 0) ^ (m + 1)) ∉ algebraicFunctionsDegreeLE K G m := by
  intro h
  obtain ⟨Q, hQ, hQe⟩ := (mem_algebraicFunctionsDegreeLE_iff K G).mp h
  have hker : X (0, 0) ^ (m + 1) - Q ∈ RingHom.ker (polynomialRestriction K G) := by
    rw [RingHom.mem_ker, map_sub, hQe, sub_self]
  rw [ker_polynomialRestriction_fin_two K hG, Ideal.mem_span_singleton'] at hker
  obtain ⟨S, hS⟩ := hker
  let c : Fin 2 × Fin 2 → MvPolynomial Unit K := fun ij ↦ ![![X (), 1], ![-1, 0]] ij.1 ij.2
  have hdet : aeval c ((mvPolynomialX (Fin 2) (Fin 2) K).det - 1) = 0 := by
    simp [c, det_fin_two]
  have heq : (X () : MvPolynomial Unit K) ^ (m + 1) = aeval c Q := by
    have := congr(aeval c $hS)
    rw [map_mul, hdet, mul_zero, map_sub, map_pow, aeval_X] at this
    exact (sub_eq_zero.mp this.symm)
  have hdeg : (aeval c Q).totalDegree ≤ m := by
    refine (totalDegree_aeval_le (D := 1) Q fun ij _ ↦ ?_).trans (by simpa using hQ)
    fin_cases ij <;> simp [c, totalDegree_X, totalDegree_neg]
  rw [← heq, totalDegree_X_pow] at hdeg
  omega

/-- The matrix coefficient of `firstEntryPowEnd` is nonzero: it takes the value `1` at `1`. -/
private theorem symPowerMatrixCoeff_firstEntryPowEnd_ne_zero (k : ℕ) :
    symPowerMatrixCoeff K G k (firstEntryPowEnd K k) ≠ 0 := by
  rw [symPowerMatrixCoeff_firstEntryPowEnd]
  intro h
  simpa using congr($h 1)

omit [TopologicalSpace K] [IsTopologicalRing K] [ContinuousSMul ℚ_[p] K] in
/-- **`Symᵏ(K²)` is absolutely irreducible on an open subgroup.** On an open subgroup `G` of
`SL₂(ℤ_p)`, the operators `Symᵏ(g)`, `g ∈ G`, span `End_K(Symᵏ(K²))`. -/
theorem span_range_symPowerSubgroupRep_eq_top
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ℕ) :
    Submodule.span K (Set.range (symPowerSubgroupRep K G k)) = ⊤ := by
  let : Algebra ℤ_[p] K := ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom).toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  -- `symPowerSubgroupRep` acts through `ℤ_p → ℚ_p → K`, the algebra map of the local instance.
  have h := span_range_symPowerRep_specialLinearGroupMap_eq_top (K := K) hG k
  convert h using 3
  ext g : 1
  rw [symPowerSubgroupRep_apply, RingHom.algebraMap_toAlgebra]

/-- **`W ⊗ W^*` is irreducible under two-sided translation.** On an open subgroup `G` of
`SL₂(ℤ_p)`, the endomorphisms of `W = Symᵏ(K²)` whose matrix coefficients lie in a `K`-subspace of
`C(G, K)` stable under two-sided translation form `0` or everything: they form a two-sided ideal of
the simple algebra `End_K(W)`, which `G` spans. -/
theorem comap_symPowerMatrixCoeff_eq_bot_or_eq_top
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ℕ) (P : Submodule K C(G, K))
    (hP : ∀ g₁ g₂ : G, ∀ f ∈ P, f.comp
      ⟨fun g ↦ g₁ * g * g₂, (continuous_const.mul continuous_id).mul continuous_const⟩ ∈ P) :
    P.comap (symPowerMatrixCoeff K G k) = ⊥ ∨ P.comap (symPowerMatrixCoeff K G k) = ⊤ := by
  have : Nontrivial (Sym[K]^k(Fin 2 → K)) := Module.nontrivial_of_finrank_pos (by
    rw [SymmetricPower.finrank_eq_choose, Module.finrank_fin_fun]
    exact Nat.choose_pos (by omega))
  -- The instance arguments are fixed by naming the algebra, before the spanning fact is checked.
  refine IsSimpleRing.eq_bot_or_eq_top_of_mul_mul_mem (K := K)
    (A := Module.End K (Sym[K]^k(Fin 2 → K))) (S := Set.range (symPowerSubgroupRep K G k)) ?_ _ ?_
  · exact span_range_symPowerSubgroupRep_eq_top K hG k
  rintro _ ⟨g₂, rfl⟩ _ ⟨g₁, rfl⟩ A hA
  have h := hP g₁ g₂ _ hA
  rw [symPowerMatrixCoeff_comp_mul_mul] at h
  exact h

/-- **Matrix coefficients are linearly independent.** On an open subgroup `G` of `SL₂(ℤ_p)`, an
endomorphism of `Symᵏ(K²)` is determined by its matrix coefficient: `End_K(W) = W ⊗ W^*` embeds
in `C(G, K)`. -/
theorem symPowerMatrixCoeff_injective (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p])))
    (k : ℕ) : Function.Injective (symPowerMatrixCoeff K G k) := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  rcases comap_symPowerMatrixCoeff_eq_bot_or_eq_top K hG k ⊥
      fun _ _ f hf ↦ by simp [(Submodule.mem_bot K).mp hf] with h | h
  · have hmem : A ∈ (⊥ : Submodule K C(G, K)).comap (symPowerMatrixCoeff K G k) := by
      simp [hA]
    rwa [h, Submodule.mem_bot] at hmem
  · have hmem : firstEntryPowEnd K k ∈ (⊥ : Submodule K C(G, K)).comap
        (symPowerMatrixCoeff K G k) := h ▸ Submodule.mem_top
    exact (symPowerMatrixCoeff_firstEntryPowEnd_ne_zero K k (by simpa using hmem)).elim

/-- **Matrix coefficients of `Sym^{m+1}(K²)` have exact degree `m + 1`.** On an open subgroup `G`
of `SL₂(ℤ_p)`, a matrix coefficient of `Sym^{m+1}(K²)` is algebraic of degree at most `m` only if
it is zero. -/
theorem symPowerMatrixCoeff_succ_mem_algebraicFunctionsDegreeLE_iff_eq_zero
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) {m : ℕ}
    (A : Module.End K (Sym[K]^(m + 1)(Fin 2 → K))) :
    symPowerMatrixCoeff K G (m + 1) A ∈ algebraicFunctionsDegreeLE K G m ↔ A = 0 := by
  rcases comap_symPowerMatrixCoeff_eq_bot_or_eq_top K hG (m + 1) _
      fun g₁ g₂ _ hf ↦ comp_mul_mul_mem_algebraicFunctionsDegreeLE K G g₁ g₂ hf with h | h
  · rw [← Submodule.mem_comap, h, Submodule.mem_bot]
  · refine absurd ?_ (polynomialRestriction_X_pow_not_mem K hG m)
    rw [← symPowerMatrixCoeff_firstEntryPowEnd, ← Submodule.mem_comap, h]
    exact Submodule.mem_top

variable (G) in
/-- The matrix coefficients of `Sym^{m+1}(K²)` followed by the projection to the graded piece
`C^alg_{≤m+1} / C^alg_{≤m}`. -/
private noncomputable def symPowerMatrixCoeffGraded (m : ℕ) :
    Module.End K (Sym[K]^(m + 1)(Fin 2 → K)) →ₗ[K]
      algebraicFunctionsDegreeLE K G (m + 1) ⧸
        (algebraicFunctionsDegreeLE K G m).comap (algebraicFunctionsDegreeLE K G (m + 1)).subtype :=
  Submodule.mkQ _ ∘ₗ (symPowerMatrixCoeff K G (m + 1)).codRestrict _
    (symPowerMatrixCoeff_mem_algebraicFunctionsDegreeLE K G (m + 1))

private theorem symPowerMatrixCoeffGraded_injective
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (m : ℕ) :
    Function.Injective (symPowerMatrixCoeffGraded K G m) := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  rw [symPowerMatrixCoeffGraded, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hA
  exact (symPowerMatrixCoeff_succ_mem_algebraicFunctionsDegreeLE_iff_eq_zero K hG A).mp hA

omit [TopologicalSpace K] [IsTopologicalRing K] [ContinuousSMul ℚ_[p] K] in
private theorem finrank_end_symPower (m : ℕ) :
    Module.finrank K (Module.End K (Sym[K]^(m + 1)(Fin 2 → K))) = (m + 2) ^ 2 := by
  rw [Module.finrank_linearMap, SymmetricPower.finrank_eq_choose, Module.finrank_fin_fun,
    show 2 + (m + 1) - 1 = m + 1 + 1 by omega, Nat.choose_succ_self_right, sq]

/-- Matrix coefficients map `End_K(Sym^{m+1}(K²))` bijectively onto the graded piece: they are
injective, and both sides have dimension `(m + 2)²`. -/
private theorem symPowerMatrixCoeffGraded_bijective
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (m : ℕ) :
    Function.Bijective (symPowerMatrixCoeffGraded K G m) := by
  refine ⟨symPowerMatrixCoeffGraded_injective K hG m, ?_⟩
  -- The spaces are named so that the instance arguments are fixed before `f` is unified.
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K)
    (V := Module.End K (Sym[K]^(m + 1)(Fin 2 → K)))
    (V₂ := algebraicFunctionsDegreeLE K G (m + 1) ⧸
      (algebraicFunctionsDegreeLE K G m).comap (algebraicFunctionsDegreeLE K G (m + 1)).subtype)
    ((finrank_end_symPower K m).trans (finrank_algebraicFunctionsDegreeLE_quotient K hG m).symm)).mp
    (symPowerMatrixCoeffGraded_injective K hG m)

/-- **The graded algebraic functions on an open subgroup of `SL₂(ℤ_p)` are `W ⊗ W^*`.** On an open
subgroup `G` of `SL₂(ℤ_p)`, the matrix coefficients identify `End_K(Sym^{m+1}(K²))`, that is
`W ⊗ W^*` for `W = Sym^{m+1}(K²)`, with the graded piece `C^alg_{≤m+1} / C^alg_{≤m}` of the degree
filtration of the algebraic functions. It intertwines `A ↦ Sym^{m+1}(g₂) ∘ A ∘ Sym^{m+1}(g₁)` with
the translation `f ↦ (g ↦ f (g₁ * g * g₂))` (`TauCeti.symPowerMatrixCoeffEquiv_mul_mul`). -/
noncomputable def symPowerMatrixCoeffEquiv
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (m : ℕ) :
    Module.End K (Sym[K]^(m + 1)(Fin 2 → K)) ≃ₗ[K]
      algebraicFunctionsDegreeLE K G (m + 1) ⧸
        (algebraicFunctionsDegreeLE K G m).comap (algebraicFunctionsDegreeLE K G (m + 1)).subtype :=
  LinearEquiv.ofBijective (symPowerMatrixCoeffGraded K G m)
    (symPowerMatrixCoeffGraded_bijective K hG m)

/-- `symPowerMatrixCoeffEquiv` sends `A` to the class of its matrix coefficient. -/
@[simp]
theorem symPowerMatrixCoeffEquiv_apply (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p])))
    (m : ℕ) (A : Module.End K (Sym[K]^(m + 1)(Fin 2 → K))) :
    symPowerMatrixCoeffEquiv K hG m A = Submodule.Quotient.mk
      ⟨symPowerMatrixCoeff K G (m + 1) A,
        symPowerMatrixCoeff_mem_algebraicFunctionsDegreeLE K G (m + 1) A⟩ :=
  (rfl)

/-- **`symPowerMatrixCoeffEquiv` intertwines two-sided multiplication with two-sided
translation.** Multiplying `A` on both sides,
`A ↦ Sym^{m+1}(g₂) ∘ A ∘ Sym^{m+1}(g₁)`, corresponds to translating the class of its matrix
coefficient `f` to the class of `g ↦ f (g₁ * g * g₂)`. -/
theorem symPowerMatrixCoeffEquiv_mul_mul
    (hG : IsOpen (G : Set (SpecialLinearGroup (Fin 2) ℤ_[p]))) (m : ℕ) (g₁ g₂ : G)
    (A : Module.End K (Sym[K]^(m + 1)(Fin 2 → K))) :
    symPowerMatrixCoeffEquiv K hG m
        (symPowerSubgroupRep K G (m + 1) g₂ * A * symPowerSubgroupRep K G (m + 1) g₁) =
      Submodule.Quotient.mk ⟨(symPowerMatrixCoeff K G (m + 1) A).comp
          ⟨fun g ↦ g₁ * g * g₂, (continuous_const.mul continuous_id).mul continuous_const⟩,
        comp_mul_mul_mem_algebraicFunctionsDegreeLE K G g₁ g₂
          (symPowerMatrixCoeff_mem_algebraicFunctionsDegreeLE K G (m + 1) A)⟩ := by
  simp only [symPowerMatrixCoeffEquiv_apply, symPowerMatrixCoeff_comp_mul_mul]

end FinTwo

end TauCeti

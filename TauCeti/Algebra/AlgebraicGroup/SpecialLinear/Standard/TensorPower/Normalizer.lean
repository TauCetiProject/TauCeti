/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TensorPower.Frobenius
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.TensorPower.Invariants
import TauCeti.Algebra.CharP.Two

/-!
# Invariants of the Frobenius preimages of the normalizer of the torus in `SL₂`

Let `k` be a field of characteristic two, let `V` be the standard representation of `SL₂` over `k`
and let `x_{ij}` be the coordinate functions of `SL₂`. The equations `x₀₀ x₀₁ = 0` and `x₁₀ x₁₁ = 0`
say that a matrix is diagonal or antidiagonal, for matrices over a field: they describe the
normalizer of the diagonal torus. The equations `(x₀₀ x₀₁)^{2^a} = 0` and `(x₁₀ x₁₁)^{2^a} = 0`
describe its preimage `H_a` under the `a`-th power of the Frobenius endomorphism.

The irreducible representations of `H_a` have the highest weights `0, 1, 2, …`, each once, as for
`SL₂`. So the highest weights do not distinguish `H_a` from `SL₂`. The invariants of the tensor
powers of `V` do: for `n = 6 * 2 ^ a - 2`, the group scheme `H_a` is the stabilizer of a vector of
`V^{⊗ n}`, and so it has more invariants in `V^{⊗ n}` than `SL₂`. For `a = 0` the vector is
`e₀ ⊗ e₀ ⊗ e₁ ⊗ e₁ + e₁ ⊗ e₁ ⊗ e₀ ⊗ e₀`. The vector for `a + 1` comes from the vector for `a` by
`TauCeti.SpecialLinear.exists_mem_semiInvariants_iff_comp_frobeniusBialgHom`.

As a consequence, let `H` be a subgroup scheme of `SL₂` such that in every even tensor power of `V`
the dimension of the `H`-invariants is at most the dimension of the invariants of `SL₂` in
characteristic zero. Then the reduced subgroup of `H` is not contained in the normalizer of the
torus.

## Main results

* `TauCeti.SpecialLinear.exists_mem_semiInvariants_standardTensorPow_iff`: `H_a` is the stabilizer
  of a vector of `V^{⊗ (6 * 2 ^ a - 2)}`.
* `TauCeti.SpecialLinear.finrank_fixedSubcomodule_standardTensorPow_lt_of_pow_eq_zero`: a subgroup
  scheme of `H_a` has more invariants in this tensor power than `SL₂`.
* `TauCeti.SpecialLinear.not_and_isNilpotent_of_forall_finrank_fixedSubcomodule_le`: the count of
  invariants in characteristic zero excludes the subgroup schemes of `H_a`, for all `a`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VI.11.1 and Lemma VI.11.2, where representations of highest weight identify `SL₂`.
* S. Doty and A. Henke, *Decomposition of tensor products of modular irreducibles for SL₂*, §1 and
  §5, for the indecomposable tilting modules of `SL₂`. The one of highest weight `n = 6 * 2 ^ a - 2`
  has invariants under `H_a` but none under `SL₂`. The proof here gives the invariant vector
  directly.
-/

public section

namespace TauCeti.SpecialLinear

universe u v w

attribute [local instance] standardComodule

section Ring

variable (R : Type u) [CommRing R] [CharP R 2]

/-- The coordinate functions of `SL₂`: the entries of the coefficient matrix of the standard
representation. -/
local notation "x" => Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2)
  (Pi.basisFun R (Fin 2))

/-- A point of `SL₂` fixes `e₀ ⊗ e₀ ⊗ e₁ ⊗ e₁ + e₁ ⊗ e₁ ⊗ e₀ ⊗ e₀` exactly when its matrix has at
most one nonzero entry in each row, in the sense that the products of the entries vanish. -/
private theorem exists_mem_semiInvariants_four_iff :
    ∃ t : standardTensorPow R 2 4,
      ∀ {A : Type v} [CommRing A] [Algebra R A] (g : coordinateHopfAlgebra R 2 →ₐ[R] A),
        t ∈ g.toLinearMap.semiInvariants 1 (standardTensorPow R 2 4) ↔
          g (x 0 0 * x 0 1) = 0 ∧ g (x 1 0 * x 1 1) = 0 := by
  classical
  refine ⟨(standardTensorPowBasis R 2 4).equivFun.symm
    (Pi.single ![0, 0, 1, 1] 1 + Pi.single ![1, 1, 0, 0] 1), fun {A} _ _ g ↦ ?_⟩
  rw [Module.Basis.equivFun_symm_mem_semiInvariants_iff]
  have hdet := congrArg g (det_coefficientMatrix_basisFun R 2)
  rw [Matrix.det_fin_two, map_one, map_sub, map_mul, map_mul] at hdet
  have hx (i j : Fin 4 → Fin 2) :
      g.toLinearMap (Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2)
        (standardTensorPowBasis R 2 4) i j) = ∏ s, g (x (i s) (j s)) := by
    rw [coefficientMatrix_standardTensorPowBasis, AlgHom.toLinearMap_apply, map_prod]
  simp only [hx, Fin.prod_univ_four, Pi.add_apply, add_smul, Finset.sum_add_distrib,
    Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, map_mul]
  have h2 : (2 : A) = 0 := two_eq_zero_of_algebra (R := R) CharTwo.two_eq_zero
  constructor
  · intro h
    have h₀ := by simpa using h ![0, 0, 0, 1]
    have h₁ := by simpa using h ![0, 1, 1, 1]
    grind
  · rintro ⟨h₀, h₁⟩ i
    obtain ⟨i₀, i₁, i₂, i₃, rfl⟩ : ∃ i₀ i₁ i₂ i₃, i = ![i₀, i₁, i₂, i₃] :=
      ⟨i 0, i 1, i 2, i 3, (FinVec.etaExpand_eq i).symm⟩
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> simp <;> grind

/-- **The preimage of the normalizer of the torus of `SL₂` under a power of the Frobenius
endomorphism is the stabilizer of a vector, in characteristic two.** There is a vector of
`V^{⊗ (6 * 2 ^ a - 2)}` which a point `g` of `SL₂`, with values in any commutative algebra, fixes
exactly when `(g₀₀ g₀₁)^{2^a} = 0` and `(g₁₀ g₁₁)^{2^a} = 0`. -/
theorem exists_mem_semiInvariants_standardTensorPow_iff (a : ℕ) :
    ∃ t : standardTensorPow R 2 (6 * 2 ^ a - 2),
      ∀ {A : Type v} [CommRing A] [Algebra R A] (g : coordinateHopfAlgebra R 2 →ₐ[R] A),
        t ∈ g.toLinearMap.semiInvariants 1 (standardTensorPow R 2 (6 * 2 ^ a - 2)) ↔
          g (x 0 0 * x 0 1) ^ 2 ^ a = 0 ∧ g (x 1 0 * x 1 1) ^ 2 ^ a = 0 := by
  induction a with
  | zero => simpa using exists_mem_semiInvariants_four_iff R
  | succ a ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := exists_mem_semiInvariants_iff_comp_frobeniusBialgHom R t
    have hn : 6 * 2 ^ (a + 1) - 2 = 2 * (6 * 2 ^ a - 2) + 2 := by
      have := Nat.one_le_two_pow (n := a)
      omega
    rw [hn]
    refine ⟨t', fun g ↦ (ht' g).trans ?_⟩
    have hg := ht (g.comp (frobeniusBialgHom R 2 2).toAlgHom)
    have hφ (i : Fin 2) : g.comp (frobeniusBialgHom R 2 2).toAlgHom (x i 0 * x i 1) =
        g (x i 0 * x i 1) ^ 2 := by
      rw [map_mul, AlgHom.comp_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
        frobeniusBialgHom_coefficientMatrix, frobeniusBialgHom_coefficientMatrix, ← map_mul,
        ← mul_pow, map_pow]
    rw [hφ, hφ, ← pow_mul, ← pow_mul, ← pow_succ'] at hg
    exact hg

end Ring

section Field

variable (k : Type u) [Field k] [CharP k 2]

/-- The coordinate functions of `SL₂`: the entries of the coefficient matrix of the standard
representation. -/
local notation "x" => Comodule.coefficientMatrix (C := coordinateHopfAlgebra k 2)
  (Pi.basisFun k (Fin 2))

variable {k} {B : Type v} [CommRing B] [Bialgebra k B] (q : coordinateHopfAlgebra k 2 →ₐc[k] B)

/-- **A subgroup scheme of the Frobenius preimage `H_a` of the normalizer of the torus has more
invariants than `SL₂`.** Let `q` be a morphism from the coordinate algebra of `SL₂` to a commutative
bialgebra, for example the restriction of functions to a closed subgroup scheme, and suppose that
it kills the equations of `H_a`. Then in `V^{⊗ (6 * 2 ^ a - 2)}` the invariants of `SL₂` have
smaller dimension than the invariants along `q`. -/
theorem finrank_fixedSubcomodule_standardTensorPow_lt_of_pow_eq_zero {a : ℕ}
    (h₀ : q (x 0 0 * x 0 1) ^ 2 ^ a = 0)
    (h₁ : q (x 1 0 * x 1 1) ^ 2 ^ a = 0) :
    Module.finrank k (Comodule.fixedSubcomodule k (coordinateHopfAlgebra k 2)
        (standardTensorPow k 2 (6 * 2 ^ a - 2))).toSubmodule <
      Module.finrank k (Comodule.fixedSubcomodule k B
        ((FGComoduleCat.corestrict.{u, u, v, u} q.toCoalgHom).obj
          (standardTensorPow k 2 (6 * 2 ^ a - 2)))).toSubmodule := by
  obtain ⟨t, ht⟩ := exists_mem_semiInvariants_standardTensorPow_iff.{u, v} k a
  have hle (g : coordinateHopfAlgebra k 2 →ₐ[k] B) {v : standardTensorPow k 2 (6 * 2 ^ a - 2)}
      (hv : v ∈ Comodule.fixedSubcomodule k (coordinateHopfAlgebra k 2)
        (standardTensorPow k 2 (6 * 2 ^ a - 2))) :
      v ∈ g.toLinearMap.semiInvariants 1 (standardTensorPow k 2 (6 * 2 ^ a - 2)) := by
    rw [LinearMap.mem_semiInvariants, Comodule.mem_fixedSubcomodule.mp hv, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, map_one]
  have hq : q.toAlgHom.toLinearMap = q.toCoalgHom.toLinearMap := LinearMap.ext fun z ↦ by simp
  have htq := (ht q.toAlgHom).mpr ⟨h₀, h₁⟩
  rw [hq] at htq
  have htO : t ∉ Comodule.fixedSubcomodule k (coordinateHopfAlgebra k 2)
      (standardTensorPow k 2 (6 * 2 ^ a - 2)) := fun hmem ↦ by
    have : Nontrivial B := (Bialgebra.counitAlgHom k B).toRingHom.domain_nontrivial
    obtain ⟨g, hg⟩ := (pointsMulEquiv (R := k) (A := B) 2).surjective
      ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    have h := ((ht g.ofConv).mp (hle _ hmem)).1
    rw [map_mul, ofConv_coefficientMatrix, ofConv_coefficientMatrix, hg] at h
    simp at h
  refine (Submodule.finrank_lt_finrank_of_lt (t := q.toCoalgHom.toLinearMap.semiInvariants 1
    (standardTensorPow k 2 (6 * 2 ^ a - 2))) (lt_iff_le_and_exists_mem_notMem.mpr
      ⟨fun v hv ↦ hq ▸ hle q.toAlgHom hv, t, htq, htO⟩)).trans_eq ?_
  -- The corestricted representation is the same module with the coaction `Comodule.Corestrict`, by
  -- definition of `FGComoduleCat.corestrict`.
  exact congrArg (fun p : Submodule k _ ↦ Module.finrank k p)
    (LinearMap.semiInvariants_one_eq_fixedSubcomodule q.toCoalgHom _)

/-- **The count of invariants in characteristic zero excludes the subgroup schemes of `SL₂` whose
reduced subgroup normalizes the torus.** Let `q` be a morphism from the coordinate algebra of `SL₂`
over a field of characteristic two to a commutative bialgebra. Suppose that in every even tensor
power of `V` the dimension of the invariants along `q` is at most the dimension of the
`SL₂`-invariants over a field, or a domain, `F` of characteristic zero. Then the equations
`x₀₀ x₀₁ = 0` and `x₁₀ x₁₁ = 0` of the normalizer do not both hold up to nilpotents along `q`. -/
theorem not_and_isNilpotent_of_forall_finrank_fixedSubcomodule_le (F : Type w) [CommRing F]
    [IsDomain F] [CharZero F]
    (h : ∀ n, Even n →
      Module.finrank k (Comodule.fixedSubcomodule k B
          ((FGComoduleCat.corestrict.{u, u, v, u} q.toCoalgHom).obj
            (standardTensorPow k 2 n))).toSubmodule ≤
        Module.finrank F (Comodule.fixedSubcomodule F (coordinateHopfAlgebra F 2)
          (standardTensorPow F 2 n)).toSubmodule) :
    ¬ (IsNilpotent (q (x 0 0 * x 0 1)) ∧ IsNilpotent (q (x 1 0 * x 1 1))) := by
  rintro ⟨⟨r, hr⟩, s, hs⟩
  have hlt := (Nat.lt_two_pow_self (n := r + s)).le
  refine (h (6 * 2 ^ (r + s) - 2) ?_).not_gt <|
    (finrank_fixedSubcomodule_standardTensorPow_le_of_charZero F k 2 _).trans_lt <|
      finrank_fixedSubcomodule_standardTensorPow_lt_of_pow_eq_zero q
        (pow_eq_zero_of_le (by omega) hr) (pow_eq_zero_of_le (by omega) hs)
  exact (Nat.even_sub (by have := Nat.one_le_two_pow (n := r + s); omega)).mpr
    (by simp [parity_simps])

end Field

end TauCeti.SpecialLinear

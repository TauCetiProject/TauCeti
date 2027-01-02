/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Analysis.Normed.Unbundled.IsPowMulFaithful
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Idempotents.Connected.PrimeRank
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Kummer extensions inside an ultrametric normed algebra

Let `F` be an ultrametric normed commutative algebra over a normed field `K` which contains a
primitive `n`-th root of unity `ζ`, where `n ≠ 0`, let `A` be a subalgebra of `F`, and let `y ∈ F`
be such that `‖y‖ ≤ 1`, `u = y ^ n` lies in `A` and `‖u - 1‖ < 1`. Suppose that `F` has a
norm-nonincreasing endomorphism which fixes `A` and multiplies `y` by `ζ`. We call such a `y` a
*Kummer generator* over `A` (`TauCeti.IsKummerGenerator`), and study the subalgebra `A[y]` with the
norm of `F`.

The twisted traces `∑ k < n, ζ ^ (-i k) σ ^ k` isolate the terms of `b = ∑ i < n, a_i y ^ i`, which
gives `‖n‖ ‖a_i‖ ≤ ‖b‖`. Hence `A[y]` is the free `A`-module on `1, y, …, y ^ (n - 1)`, with a norm
equivalent to the maximum of the norms of the coefficients, and is the Kummer algebra
`A[Y] / (Y ^ n - u)`. So topological properties of `A` and homomorphisms from `A` extend to `A[y]`.

## Main definitions

* `TauCeti.IsKummerGenerator`: Kummer generators over a subalgebra.
* `TauCeti.IsKummerGenerator.equivAdjoin`: the isomorphism `A[Y] / (Y ^ n - u) ≃ A[y]`.

## Main results

* `TauCeti.IsKummerGenerator.norm_natCast_mul_norm_coe_le`: the bound `‖n‖ ‖a_i‖ ≤ ‖b‖`.
* `TauCeti.IsKummerGenerator.isClosed_adjoin`, `TauCeti.IsKummerGenerator.isSeparable_adjoin`:
  `A[y]` is closed in a complete `F` if `A` is, and it is separable if `A` is.
* `TauCeti.IsKummerGenerator.connectedSpace_primeSpectrum_adjoin`: for `n` prime and
  geometric series summable in `A`, for instance `A` complete, `A[y]` has connected spectrum if `A`
  has and `u` has no `n`-th root in `A`.
* `TauCeti.IsKummerGenerator.exists_algHom_adjoin`: a contractive homomorphism from `A` to an
  algebra with power-multiplicative norm extends to a contractive homomorphism on `A[y]` as soon as
  the image of `u` has an `n`-th root.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439, §5.
-/

public section

open Polynomial Module

namespace TauCeti

variable {K F : Type*} [NormedField K] [NormedCommRing F] [NormedAlgebra K F]

/-- An element `y` of a normed algebra `F` over a normed field `K` is a **Kummer generator** of
degree `n ≠ 0` over a subalgebra `A`, for a primitive `n`-th root of unity `ζ` of `K` and a
norm-nonincreasing endomorphism `σ` of `F` fixing `A`, when `y ^ n` is an element of `A`
at distance less than `1` from `1`, `‖y‖ ≤ 1` and `σ y = ζ • y`. -/
structure IsKummerGenerator (ζ : K) (n : ℕ) (σ : F →ₐ[K] F) (A : Subalgebra K F) (y : F) :
    Prop where
  /-- The degree `n` is not zero. -/
  ne_zero : n ≠ 0
  /-- `ζ` is a primitive `n`-th root of unity. -/
  isPrimitiveRoot : IsPrimitiveRoot ζ n
  /-- The endomorphism `σ` does not increase norms. -/
  norm_map_le : ∀ f, ‖σ f‖ ≤ ‖f‖
  /-- The endomorphism `σ` fixes `A`. -/
  map_of_mem : ∀ a ∈ A, σ a = a
  /-- The element `y` is an eigenvector of `σ`, with eigenvalue `ζ`. -/
  map_self : σ y = ζ • y
  /-- The `n`-th power of `y` lies in `A`. -/
  pow_mem : y ^ n ∈ A
  /-- The `n`-th power of `y` has distance less than `1` from `1`. -/
  norm_pow_sub_one_lt : ‖y ^ n - 1‖ < 1
  /-- The element `y` lies in the closed unit ball. -/
  norm_le_one : ‖y‖ ≤ 1

namespace IsKummerGenerator

variable {A : Subalgebra K F} {n : ℕ} {ζ : K} {σ : F →ₐ[K] F} {y : F}

/-- **The twisted trace isolates the terms of an expansion in powers of `y`.** -/
private theorem natCast_smul_mul_pow_eq_sum (h : IsKummerGenerator ζ n σ A y) (a : Fin n → A)
    (i : Fin n) : (n : K) • ((a i : F) * y ^ (i : ℕ)) = ∑ k ∈ Finset.range n,
      (ζ ^ (n - i : ℕ)) ^ k • (σ ^ k) (∑ j : Fin n, (a j : F) * y ^ (j : ℕ)) := by
  have hσk (k : ℕ) : (σ ^ k) (∑ j : Fin n, (a j : F) * y ^ (j : ℕ)) =
      ∑ j : Fin n, (ζ ^ (j : ℕ)) ^ k • ((a j : F) * y ^ (j : ℕ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgHom.mul_apply, ih, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_mul, map_pow, h.map_of_mem _ (a j).property, h.map_self, smul_pow,
        mul_smul_comm, smul_smul, pow_succ]
  simp_rw [hσk, Finset.smul_sum, smul_smul, ← mul_pow, ← pow_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h.isPrimitiveRoot.sum_range_pow_pow_eq]
  rw [Finset.sum_eq_single i]
  · rw [Nat.sub_add_cancel i.isLt.le, ite_eq_left dvd_rfl]
  · intro j _ hj
    rw [ite_eq_right, zero_smul]
    intro hdvd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd (by omega)
    exact hj (Fin.ext (by omega))
  · simp

variable [IsUltrametricDist F]

/-- **The coefficients of an expansion in powers of `y` are bounded by its value**: for
`b = ∑ j < n, a_j y ^ j` with `a_j ∈ A`, every coefficient satisfies `‖n‖ ‖a_i‖ ≤ ‖b‖`. -/
theorem norm_natCast_mul_norm_coe_le (h : IsKummerGenerator ζ n σ A y) (a : Fin n → A)
    (i : Fin n) : ‖(n : K)‖ * ‖(a i : F)‖ ≤ ‖∑ j : Fin n, (a j : F) * y ^ (j : ℕ)‖ := by
  have hn : 0 < n := i.pos
  have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one h.isPrimitiveRoot.pow_eq_one hn.ne'
  have hσk (k : ℕ) (f : F) : ‖(σ ^ k) f‖ ≤ ‖f‖ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgHom.mul_apply]; exact (h.norm_map_le _).trans ih
  calc ‖(n : K)‖ * ‖(a i : F)‖
      = ‖(n : K)‖ * ‖((a i : F) * y ^ (i : ℕ)) * y ^ (n - i : ℕ)‖ := by
        -- Multiplication by `y ^ n`, at distance less than `1` from `1`, preserves norms.
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le i.isLt.le, mul_comm (a i : F),
          ← add_sub_cancel 1 (y ^ n), norm_one_add_mul_of_norm_lt_one h.norm_pow_sub_one_lt]
    _ ≤ ‖(n : K)‖ * ‖(a i : F) * y ^ (i : ℕ)‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        exact (norm_pow_le' _ (by omega)).trans (pow_le_one₀ (norm_nonneg _) h.norm_le_one)
    _ ≤ _ := by
        rw [← norm_smul, h.natCast_smul_mul_pow_eq_sum a i]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ ↦ ?_
        rw [norm_smul, norm_pow, norm_pow, hζn, one_pow, one_pow, one_mul]
        exact hσk k _

omit [IsUltrametricDist F] in
private theorem aeval_eq_zero (h : IsKummerGenerator ζ n σ A y) :
    aeval y (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A)) = 0 := by
  simp

omit [IsUltrametricDist F] in
/-- The Kummer algebra `A[Y] / (Y ^ n - y ^ n)` maps to `F` by `Y ↦ y`. -/
private noncomputable def toNormed (h : IsKummerGenerator ζ n σ A y) :
    AdjoinRoot (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A)) →ₐ[A] F :=
  (AdjoinRoot.algHomEquiv F _).symm ⟨y, h.aeval_eq_zero⟩

omit [IsUltrametricDist F] in
private theorem toNormed_eq_sum [NeZero n] [Nontrivial F] (h : IsKummerGenerator ζ n σ A y)
    (b : AdjoinRoot (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A))) :
    h.toNormed b = ∑ j : Fin n,
      ((AdjoinRoot.basisXPowSubC n (⟨y ^ n, h.pow_mem⟩ : A)).repr b j : F) * y ^ (j : ℕ) := by
  conv_lhs => rw [← (AdjoinRoot.basisXPowSubC n (⟨y ^ n, h.pow_mem⟩ : A)).sum_repr b, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, AdjoinRoot.basisXPowSubC_apply, map_pow, toNormed,
    AdjoinRoot.algHomEquiv_symm_apply_root, Subalgebra.smul_def, smul_eq_mul]

omit [IsUltrametricDist F] in
/-- The elements of the extension generated by a Kummer generator `y` are the combinations of
`1, y, …, y ^ (n - 1)`. -/
theorem mem_adjoin_iff (h : IsKummerGenerator ζ n σ A y) {b : F} :
    b ∈ Algebra.adjoin A {y} ↔ ∃ a : Fin n → A, b = ∑ j : Fin n, (a j : F) * y ^ (j : ℕ) := by
  have : NeZero n := ⟨h.ne_zero⟩
  refine ⟨fun hb ↦ ?_, ?_⟩
  · cases subsingleton_or_nontrivial F
    · exact ⟨0, Subsingleton.elim _ _⟩
    rw [← AdjoinRoot.range_algHomEquiv_symm ⟨y, h.aeval_eq_zero⟩] at hb
    obtain ⟨b, rfl⟩ := hb
    exact ⟨_, h.toNormed_eq_sum b⟩
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ ↦ (Algebra.adjoin A {y}).smul_mem
      (_root_.pow_mem (Algebra.subset_adjoin rfl) _) (a j)

private theorem norm_repr_le [NeZero n] [Nontrivial F] (h : IsKummerGenerator ζ n σ A y)
    (b : AdjoinRoot (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A))) (i : Fin n) :
    ‖(n : K)‖ * ‖((AdjoinRoot.basisXPowSubC n (⟨y ^ n, h.pow_mem⟩ : A)).repr b i : F)‖ ≤
      ‖h.toNormed b‖ := by
  rw [toNormed_eq_sum]
  exact h.norm_natCast_mul_norm_coe_le _ i

omit [IsUltrametricDist F] in
private theorem norm_natCast_pos (h : IsKummerGenerator ζ n σ A y) : 0 < ‖(n : K)‖ := by
  have : NeZero n := ⟨h.ne_zero⟩
  exact norm_pos_iff.mpr h.isPrimitiveRoot.neZero'.ne

private theorem toNormed_injective [Nontrivial F] (h : IsKummerGenerator ζ n σ A y) :
    Function.Injective h.toNormed := by
  have : NeZero n := ⟨h.ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro b hb
  refine (AdjoinRoot.basisXPowSubC n (⟨y ^ n, h.pow_mem⟩ : A)).ext_elem fun i ↦ ?_
  have hi := h.norm_repr_le b i
  rw [hb, norm_zero] at hi
  simpa using norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hi h.norm_natCast_pos)

/-- **The extension generated by a Kummer generator is the Kummer algebra**: the isomorphism from
`A[Y] / (Y ^ n - y ^ n)` to `A[y]` sending `Y` to `y`. -/
noncomputable def equivAdjoin [Nontrivial F] (h : IsKummerGenerator ζ n σ A y) :
    AdjoinRoot (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A)) ≃ₐ[A] Algebra.adjoin A {y} :=
  AdjoinRoot.algEquivAdjoinSingleton h.aeval_eq_zero
    ((AdjoinRoot.algHomEquiv_symm_injective_iff ⟨y, h.aeval_eq_zero⟩).mp h.toNormed_injective)

private theorem coe_equivAdjoin [Nontrivial F] (h : IsKummerGenerator ζ n σ A y)
    (b : AdjoinRoot (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A))) :
    (h.equivAdjoin b : F) = h.toNormed b :=
  AdjoinRoot.coe_algEquivAdjoinSingleton _ _ b

/-- The isomorphism from the Kummer algebra to `A[y]` sends the root to `y`. -/
@[simp]
theorem coe_equivAdjoin_root [Nontrivial F] (h : IsKummerGenerator ζ n σ A y) :
    (h.equivAdjoin (AdjoinRoot.root _) : F) = y := by
  rw [coe_equivAdjoin, toNormed, AdjoinRoot.algHomEquiv_symm_apply_root]

omit [IsUltrametricDist F] in
/-- The extension generated by a Kummer generator is separable if the base is. -/
theorem isSeparable_adjoin (h : IsKummerGenerator ζ n σ A y)
    (hA : TopologicalSpace.IsSeparable (A : Set F)) :
    TopologicalSpace.IsSeparable (Algebra.adjoin A {y} : Set F) := by
  have : TopologicalSpace.SeparableSpace A := hA.separableSpace
  refine (TopologicalSpace.isSeparable_range (f := fun a : Fin n → A ↦
    ∑ j : Fin n, (a j : F) * y ^ (j : ℕ)) (by fun_prop)).mono fun b hb ↦ ?_
  obtain ⟨a, rfl⟩ := h.mem_adjoin_iff.mp hb
  exact ⟨a, rfl⟩

/-- **The extension generated by a Kummer generator is closed** if the base is closed. -/
theorem isClosed_adjoin [CompleteSpace F] (h : IsKummerGenerator ζ n σ A y)
    (hA : IsClosed (A : Set F)) : IsClosed (Algebra.adjoin A {y} : Set F) := by
  have : CompleteSpace A := hA.completeSpace_coe
  let f : (Fin n → A) →+ F :=
    { toFun a := ∑ j : Fin n, (a j : F) * y ^ (j : ℕ)
      map_zero' := by simp
      map_add' a b := by simp [add_mul, Finset.sum_add_distrib] }
  have hf : Continuous fun a : Fin n → A ↦ ∑ j : Fin n, (a j : F) * y ^ (j : ℕ) := by fun_prop
  have hbd (a : Fin n → A) : ‖a‖ ≤ (‖(n : K)‖₊⁻¹ : NNReal) * ‖f a‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [NNReal.coe_inv, coe_nnNorm, le_inv_mul_iff₀ h.norm_natCast_pos]
    exact h.norm_natCast_mul_norm_coe_le a i
  have hrange : (Algebra.adjoin A {y} : Set F) = Set.range f := by
    ext b
    exact h.mem_adjoin_iff.trans (exists_congr fun a ↦ eq_comm)
  rw [hrange]
  exact (AddMonoidHomClass.antilipschitz_of_bound f hbd).isClosed_range
    (uniformContinuous_addMonoidHom_of_continuous (f := f) hf)

/-- **A Kummer extension of prime degree of a connected algebra is connected**, unless the root was
already there: if `A` has connected spectrum and `y ^ n` has no `n`-th root in `A`, for `n` prime,
then `A[y]` has connected spectrum. The geometric series in `A` are assumed summable, which holds
when `A` is complete, so that `y ^ n` is a unit of `A`. -/
theorem connectedSpace_primeSpectrum_adjoin [HasSummableGeomSeries A]
    [ConnectedSpace (PrimeSpectrum A)] (h : IsKummerGenerator ζ n σ A y) (hn : n.Prime)
    (hroot : ∀ w ∈ A, w ^ n ≠ y ^ n) : ConnectedSpace (PrimeSpectrum (Algebra.adjoin A {y})) := by
  have : NeZero n := ⟨h.ne_zero⟩
  have : Nontrivial A := (PrimeSpectrum.nonempty_iff_nontrivial).mp inferInstance
  have : Nontrivial F := A.subtype_injective.nontrivial
  let b := (AdjoinRoot.basisXPowSubC n (⟨y ^ n, h.pow_mem⟩ : A)).map h.equivAdjoin.toLinearEquiv
  have : Module.Finite A (Algebra.adjoin A {y}) := .of_basis b
  have : Module.Free A (Algebra.adjoin A {y}) := .of_basis b
  -- The `n`-th power of `y` is a unit of `A`, at distance less than `1` from `1`.
  have hlt : ‖1 - (⟨y ^ n, h.pow_mem⟩ : A)‖ < 1 := by
    rw [norm_sub_rev]
    exact h.norm_pow_sub_one_lt
  have hu : ((Units.oneSub _ hlt : Aˣ) : A) = ⟨y ^ n, h.pow_mem⟩ := by simp
  refine connectedSpace_primeSpectrum_of_pow_eq_of_rankAtStalk_eq_prime (R := A) hn (fun q ↦ ?_)
    (Units.oneSub _ hlt) (fun v hv ↦ hroot v v.property ?_)
    (y := ⟨y, Algebra.subset_adjoin rfl⟩) (Subtype.ext ?_)
  · rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, finrank_eq_card_basis b, Fintype.card_fin,
      Nat.cast_id]
  · simpa using congrArg Subtype.val (hv.trans hu)
  · simp

/-- The homomorphism from the Kummer algebra given by a root `z` of `φ (y ^ n)`. -/
private noncomputable def liftKummer {E : Type*} [NormedCommRing E] [NormedAlgebra K E]
    (h : IsKummerGenerator ζ n σ A y) (φ : A →ₐ[K] E) (z : E)
    (hz : z ^ n = φ ⟨y ^ n, h.pow_mem⟩) :
    AdjoinRoot (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A)) →ₐ[K] E :=
  AdjoinRoot.liftAlgHom _ φ z (by simp [hz])

private theorem norm_liftKummer_le [Nontrivial F] {E : Type*} [NormedCommRing E] [NormOneClass E]
    [NormedAlgebra K E] [IsUltrametricDist E] (h : IsKummerGenerator ζ n σ A y) (φ : A →ₐ[K] E)
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) {z : E} (hz : z ^ n = φ ⟨y ^ n, h.pow_mem⟩) (hz₁ : ‖z‖ ≤ 1)
    (b : AdjoinRoot (X ^ n - C (⟨y ^ n, h.pow_mem⟩ : A))) :
    ‖h.liftKummer φ z hz b‖ ≤ ‖(n : K)‖⁻¹ * ‖h.toNormed b‖ := by
  have : NeZero n := ⟨h.ne_zero⟩
  conv_lhs => rw [← (AdjoinRoot.basisXPowSubC n (⟨y ^ n, h.pow_mem⟩ : A)).sum_repr b, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
  rw [Algebra.smul_def, map_mul, AdjoinRoot.basisXPowSubC_apply, map_pow, liftKummer,
    AdjoinRoot.liftAlgHom_root, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
  rw [le_inv_mul_iff₀ h.norm_natCast_pos]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (h.norm_repr_le b j)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hφ _))
  exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hz₁)

/-- **Extension of homomorphisms to a Kummer extension**: let `φ` be a norm-nonincreasing
homomorphism from `A` to an ultrametric algebra `E` with power-multiplicative norm. If `φ (y ^ n)`
has an `n`-th root in `E`, then `φ` extends to a norm-nonincreasing homomorphism on `A[y]`. -/
theorem exists_algHom_adjoin {E : Type*} [NormedCommRing E] [Nontrivial E] [NormedAlgebra K E]
    [IsUltrametricDist E] (hE : IsPowMul (norm : E → ℝ)) (h : IsKummerGenerator ζ n σ A y)
    (φ : A →ₐ[K] E) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) {z : E} (hz : z ^ n = φ ⟨y ^ n, h.pow_mem⟩) :
    ∃ ψ : (Algebra.adjoin A {y}).restrictScalars K →ₐ[K] E,
      (∀ (a : A) (ha : (a : F) ∈ Algebra.adjoin A {y}), ψ ⟨a, ha⟩ = φ a) ∧
        ∀ b, ‖ψ b‖ ≤ ‖(b : F)‖ := by
  have : NeZero n := ⟨h.ne_zero⟩
  have : NormOneClass E := hE.normOneClass
  have : Nontrivial A := φ.toRingHom.domain_nontrivial
  have : Nontrivial F := A.subtype_injective.nontrivial
  have hz₁ : ‖z‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne n), ← hE z (NeZero.one_le), hz]
    exact (hφ _).trans ((norm_pow_le' y (NeZero.pos n)).trans
      (pow_le_one₀ (norm_nonneg _) h.norm_le_one))
  let ψ := (h.liftKummer φ z hz).comp (h.equivAdjoin.symm.toAlgHom.restrictScalars K)
  have hψ (b) : ψ (h.equivAdjoin b) = h.liftKummer φ z hz b := by simp [ψ]
  refine ⟨ψ, fun a _ ↦ ?_, contraction_of_isPowMul hE (f := ψ.toRingHom)
    ⟨_, inv_pos.mpr h.norm_natCast_pos, fun b ↦ ?_⟩⟩
  · refine (congrArg ψ (h.equivAdjoin.commutes a).symm).trans ?_
    rw [hψ, liftKummer, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
  · obtain ⟨b, rfl⟩ := h.equivAdjoin.surjective b
    rw [AddSubgroupClass.coe_norm, coe_equivAdjoin]
    exact (congrArg norm (hψ b)).trans_le (h.norm_liftKummer_le φ hφ hz hz₁ b)

end IsKummerGenerator

end TauCeti

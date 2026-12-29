/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Precomp
public import TauCeti.GroupTheory.Coxeter.Realization.Demazure
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.NonZeroDivisors

/-!
# The Frobenius extension `R^s ⊂ R` of a realization

Let `P` be a realization of a Coxeter matrix over a commutative ring `k` on a module `X`, let
`R = Sym_k(X)`, and let `R^s` be the invariants of the reflection `s`. The Demazure operator `∂_s`
is an `R^s`-linear map `R → R^s`. For a root `α_s` that is a nonzerodivisor of `R` and `δ ∈ X`
with `α_s^∨(δ) = 1`, for instance under Demazure surjectivity, it makes `R` a Frobenius extension
of `R^s`: the `R^s`-bilinear pairing `(f, g) ↦ ∂_s(f g)` on `R` is perfect, and the basis
`{1, δ}` of `R` over `R^s` has the dual basis `{α_s - δ, 1}`.

Consequently `f ↦ ∂_s(f ·)` is an `R`-linear isomorphism from `R` to `Hom_{R^s}(R, R^s)`, which
lowers degrees by one. The `R`-bimodule `R ⊗_{R^s} R`, the Bott–Samelson bimodule of `s` up to a
shift, is free of rank two over `R` on each side: `{1 ⊗ 1, 1 ⊗ δ}` is a basis for the left action
and `{1 ⊗ 1, δ ⊗ 1}` for the right action.

## Main definitions

* `CoxeterMatrix.Realization.demazureTrace`: the Demazure operator as an `R^s`-linear map from
  `R` to `R^s`.
* `CoxeterMatrix.Realization.demazureDualEquiv`: the `R`-linear isomorphism from `R` to
  `Hom_{R^s}(R, R^s)`, `f ↦ ∂_s(f ·)`.

## Main results

* `CoxeterMatrix.Realization.isPerfPair_demazureTrace`,
  `CoxeterMatrix.Realization.DemazureSurjective.isPerfPair_demazureTrace`: the pairing
  `(f, g) ↦ ∂_s(f g)` is perfect.
* `CoxeterMatrix.Realization.coe_traceDualBasis_invariantsBasis`: the basis dual to `{1, δ}` is
  `{α_s - δ, 1}`.
* `CoxeterMatrix.Realization.mem_homogeneousSubmodule_iff_demazureOperator_mul_mem`: `f` has
  degree `n` exactly when `g ↦ ∂_s(f g)` raises degrees by `n - 1`.
* `CoxeterMatrix.Realization.free_tensorProduct_left`,
  `CoxeterMatrix.Realization.finrank_tensorProduct_left`, and their counterparts for the right
  action: `R ⊗_{R^s} R` is free of rank two over `R` on each side. The versions in the namespace
  `CoxeterMatrix.Realization.DemazureSurjective` assume Demazure surjectivity alone.

## References

* B. Elias and G. Williamson, *Soergel calculus*, Represent. Theory 20 (2016),
  arXiv:1309.0865, cited in the numbering of arXiv v1, which the published version does not
  share: §3.1, Claim 3.9 and Remark 3.10.
-/

public section

noncomputable section

open Module SymmetricAlgebra TensorProduct TauCeti.Algebra

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k X : Type*} [CommRing k] [AddCommGroup X]
  [Module k X] (P : M.Realization k X)

/-! ### The trace -/

/-- The Demazure operator `∂_s` as an `R^s`-linear map from `R = Sym_k(X)` to the invariants
`R^s`. It is the trace of the Frobenius extension `R^s ⊂ R`. -/
def demazureTrace (s : B) (hs : IsLeftRegular (ι k X (P.root s))) :
    SymmetricAlgebra k X →ₗ[P.invariants s] P.invariants s where
  toFun p := ⟨P.demazureOperator s hs p, demazureOperator_mem_invariants p⟩
  map_add' p q := Subtype.ext (map_add _ p q)
  map_smul' a p := Subtype.ext (demazureOperator_mul_of_mem_invariants a.property p)

variable {P} {s : B} {hs : IsLeftRegular (ι k X (P.root s))}

/-- The trace is the Demazure operator. -/
@[simp]
theorem coe_demazureTrace_apply (p : SymmetricAlgebra k X) :
    (P.demazureTrace s hs p : SymmetricAlgebra k X) = P.demazureOperator s hs p :=
  (rfl)

/-- The trace vanishes exactly on the `s`-invariants. -/
@[simp]
theorem demazureTrace_eq_zero_iff {p : SymmetricAlgebra k X} :
    P.demazureTrace s hs p = 0 ↔ p ∈ P.invariants s := by
  rw [← demazureOperator_eq_zero_iff (hs := hs), ← coe_demazureTrace_apply,
    ZeroMemClass.coe_eq_zero]

/-! ### The perfect pairing and the dual bases -/

variable {δ : X}

/-- For a root `α_s` that is a nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`, the
`R^s`-bilinear pairing `(f, g) ↦ ∂_s(f g)` on `R = Sym_k(X)` is perfect: `R` is a Frobenius
extension of `R^s`. -/
theorem isPerfPair_demazureTrace (hδ : P.coroot s δ = 1) :
    ((LinearMap.mul (P.invariants s) (SymmetricAlgebra k X)).compr₂
      (P.demazureTrace s hs)).IsPerfPair := by
  refine (P.invariantsBasis hs hδ).isPerfPair_of_isUnit_det (P.invariantsBasis hs hδ) _ ?_
  -- The Gram matrix of `{1, δ}` is `!![0, 1; 1, ∂_s(δ²)]`, of determinant `-1`.
  have h1 : P.demazureTrace s hs 1 = 0 := demazureTrace_eq_zero_iff.2 (one_mem _)
  have hδ' : P.demazureTrace s hs (ι k X δ) = 1 := Subtype.ext (by simp [hδ])
  refine .of_mul_eq_one (-1) (Subtype.ext ?_)
  simp [Matrix.det_fin_two, LinearMap.toMatrix₂_apply, h1, hδ']

/-- Under Demazure surjectivity, the `R^s`-bilinear pairing `(f, g) ↦ ∂_s(f g)` on `R = Sym_k(X)`
is perfect: `R` is a Frobenius extension of `R^s`. -/
theorem DemazureSurjective.isPerfPair_demazureTrace (h : P.DemazureSurjective) (s : B) :
    ((LinearMap.mul (P.invariants s) (SymmetricAlgebra k X)).compr₂
      (P.demazureTrace s (h.isRegular_ι_root s).left)).IsPerfPair :=
  let ⟨_, hδ⟩ := h.exists_coroot_apply_eq_one s
  Realization.isPerfPair_demazureTrace hδ

/-- For a root `α_s` that is a nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`, the basis `{1, δ}`
of `R = Sym_k(X)` over `R^s` has the dual basis `{α_s - δ, 1}` for the pairing
`(f, g) ↦ ∂_s(f g)`. When `2` is a unit and `δ = α_s / 2`, the two bases agree up to order
(Elias–Williamson, Remark 3.10, arXiv v1 numbering). -/
@[simp]
theorem coe_traceDualBasis_invariantsBasis (hδ : P.coroot s δ = 1) :
    haveI := isPerfPair_demazureTrace (hs := hs) hδ
    ⇑((P.demazureTrace s hs).traceDualBasis (P.invariantsBasis hs hδ)) =
      ![ι k X (P.root s - δ), 1] := by
  have := isPerfPair_demazureTrace (hs := hs) hδ
  let p := (LinearMap.mul (P.invariants s) (SymmetricAlgebra k X)).compr₂ (P.demazureTrace s hs)
  have h1 := demazureOperator_ι_root_sub (hs := hs) hδ
  have hδ' : P.demazureOperator s hs (ι k X δ) = 1 := by simp [hδ]
  have h2 := demazureOperator_eq_zero_iff (hs := hs).2 (ι_mul_ι_root_sub_mem_invariants hδ)
  rw [mul_comm] at h2
  -- Both families satisfy the equations that characterize the left dual basis.
  refine ((p.eq_leftDualBasis_iff (P.invariantsBasis hs hδ)).2 fun i j ↦ ?_).trans
    ((p.eq_leftDualBasis_iff (P.invariantsBasis hs hδ)).2 fun i j ↦ ?_).symm
  · simp [p, Finsupp.single_apply, eq_comm]
  · refine Subtype.ext ?_
    fin_cases i <;> fin_cases j <;> simp [p, h1, h2, hδ', -demazureOperator_ι, -map_sub]

/-- For `α_s^∨(δ) = 1`, every `f` is `∂_s(f) (α_s - δ) + ∂_s(f δ)`. This is the expansion of `f`
over `R^s` in the basis `{α_s - δ, 1}` dual to `{1, δ}`. -/
theorem demazureOperator_mul_ι_root_sub_add (hδ : P.coroot s δ = 1) (p : SymmetricAlgebra k X) :
    P.demazureOperator s hs p * ι k X (P.root s - δ) + P.demazureOperator s hs (p * ι k X δ) =
      p := by
  have := isPerfPair_demazureTrace (hs := hs) hδ
  simpa [Fin.sum_univ_two, Subalgebra.smul_def, -map_sub] using
    (P.demazureTrace s hs).sum_apply_mul_smul_traceDualBasis (P.invariantsBasis hs hδ) p

/-! ### The isomorphism `R ≃ Hom_{R^s}(R, R^s)` -/

variable (P hs) in
/-- For a root `α_s` that is a nonzerodivisor and a coroot `α_s^∨` taking the value `1`, for
instance under Demazure surjectivity, the isomorphism `f ↦ ∂_s(f ·)` from `R = Sym_k(X)` to
`Hom_{R^s}(R, R^s)`. It is linear over `R`, acting on `Hom_{R^s}(R, R^s)` by precomposition, and so
over `R^s`. -/
def demazureDualEquiv (h : ∃ x, P.coroot s x = 1) :
    SymmetricAlgebra k X ≃ₗ[SymmetricAlgebra k X]
      PrecompLinearMap (P.invariants s) (SymmetricAlgebra k X) (P.invariants s) :=
  haveI := h.elim fun _ hδ ↦ isPerfPair_demazureTrace (hs := hs) hδ
  (P.demazureTrace s hs).precompEquivOfIsPerfPair

/-- The isomorphism from `R` to `Hom_{R^s}(R, R^s)` sends `f` to `g ↦ ∂_s(f g)`. -/
@[simp]
theorem demazureDualEquiv_apply_apply (h : ∃ x, P.coroot s x = 1) (p q : SymmetricAlgebra k X) :
    P.demazureDualEquiv hs h p q = P.demazureTrace s hs (p * q) := by
  simp [demazureDualEquiv]

/-- For `α_s^∨(δ) = 1`, a functional `φ : R → R^s` is `∂_s(f ·)` for
`f = φ(1) (α_s - δ) + φ(δ)`. -/
theorem demazureDualEquiv_symm_apply (h : ∃ x, P.coroot s x = 1) (hδ : P.coroot s δ = 1)
    (φ : PrecompLinearMap (P.invariants s) (SymmetricAlgebra k X) (P.invariants s)) :
    (P.demazureDualEquiv hs h).symm φ =
      (φ 1 : SymmetricAlgebra k X) * ι k X (P.root s - δ) + φ (ι k X δ) := by
  obtain ⟨p, rfl⟩ := (P.demazureDualEquiv hs h).surjective φ
  rw [LinearEquiv.symm_apply_apply, demazureDualEquiv_apply_apply, demazureDualEquiv_apply_apply,
    coe_demazureTrace_apply, coe_demazureTrace_apply, mul_one,
    demazureOperator_mul_ι_root_sub_add hδ]

open TauCeti.SymmetricAlgebra in
/-- **The isomorphism `R ≃ Hom_{R^s}(R, R^s)` lowers degrees by one.** For `α_s^∨(δ) = 1`, an
element `f` of `R = Sym_k(X)` is homogeneous of degree `n` exactly when the functional
`g ↦ ∂_s(f g)` is homogeneous of degree `n - 1`: it sends the degree-`i` part to the degree-`j`
part whenever `i + n = j + 1`. -/
theorem mem_homogeneousSubmodule_iff_demazureOperator_mul_mem (hδ : P.coroot s δ = 1) {n : ℕ}
    {p : SymmetricAlgebra k X} :
    p ∈ homogeneousSubmodule k X n ↔
      ∀ i j, i + n = j + 1 → ∀ q ∈ homogeneousSubmodule k X i,
        P.demazureOperator s hs (p * q) ∈ homogeneousSubmodule k X j := by
  refine ⟨fun hp i j hij q hq ↦ demazureOperator_mem_homogeneousSubmodule ?_, fun h ↦ ?_⟩
  · rw [← hij, add_comm]
    exact SetLike.mul_mem_graded hp hq
  have hι (x : X) : ι k X x ∈ homogeneousSubmodule k X 1 := ι_mem_homogeneousSubmodule k X x
  rw [← demazureOperator_mul_ι_root_sub_add (hs := hs) hδ p]
  refine add_mem ?_ (h 1 n (add_comm ..) _ (hι δ))
  cases n with
  | succ n =>
    refine SetLike.mul_mem_graded ?_ (hι _)
    simpa using h 0 n (by omega) 1 SetLike.GradedOne.one_mem
  | zero =>
    -- `q = δ (α_s - δ)` is regular, invariant and of degree two, so `∂_s(f q) = q ∂_s(f)` can only
    -- have degree one if `∂_s(f) = 0`.
    have hq : ι k X δ * ι k X (P.root s - δ) ∈ homogeneousSubmodule k X (1 + 1) :=
      SetLike.mul_mem_graded (hι _) (hι _)
    have hreg : IsRegular (ι k X δ * ι k X (P.root s - δ)) :=
      (isRegular_ι_of_apply_eq_one hδ).mul (isRegular_ι_of_apply_eq_one (f := P.coroot s) (by
        rw [map_sub, P.coroot_root, hδ]; norm_num))
    have h1 := h 2 1 rfl _ hq
    rw [mul_comm, demazureOperator_mul_of_mem_invariants (ι_mul_ι_root_sub_mem_invariants hδ)] at h1
    have h0 := DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule k X)
      (b := P.demazureOperator s hs p) hq (show ¬1 + 1 ≤ 1 by omega)
    rw [DirectSum.decompose_of_mem_same _ h1] at h0
    rw [hreg.left.mul_left_eq_zero_iff.1 h0, zero_mul]
    exact zero_mem _

/-! ### The bimodule `R ⊗_{R^s} R` -/

variable (P) in
/-- For a root `α_s` that is a nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`, `R ⊗_{R^s} R` is
free as a left module over `R = Sym_k(X)`. A basis is `{1 ⊗ 1, 1 ⊗ δ}`, namely
`(P.invariantsBasis hs hδ).baseChange R`. -/
theorem free_tensorProduct_left (hs : IsLeftRegular (ι k X (P.root s))) (hδ : P.coroot s δ = 1) :
    Module.Free (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
  have := P.free_invariants hs hδ
  inferInstance

variable (P) in
/-- For a root `α_s` that is a nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`, `R ⊗_{R^s} R` has
rank two as a left module over `R = Sym_k(X)`. -/
theorem finrank_tensorProduct_left [Nontrivial k] (hs : IsLeftRegular (ι k X (P.root s)))
    (hδ : P.coroot s δ = 1) :
    finrank (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) = 2 := by
  have := P.free_invariants hs hδ
  rw [finrank_baseChange, P.finrank_invariants hs hδ]

variable (P) in
/-- If `R = Sym_k(X)` is free over `R^s`, then `R ⊗_{R^s} R` is free as a right module over `R`,
and of the same rank when `k` is nontrivial: the left inclusion makes it the base change of the
`R^s`-module `R` to `R`. -/
private theorem free_and_finrank_eq_tensorProduct_right (s : B)
    [Module.Free (P.invariants s) (SymmetricAlgebra k X)] :
    letI : Module (SymmetricAlgebra k X)
        (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
      Algebra.TensorProduct.rightAlgebra.toModule
    Module.Free (SymmetricAlgebra k X)
        (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) ∧
      ∀ [Nontrivial k], finrank (SymmetricAlgebra k X)
          (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) =
        finrank (P.invariants s) (SymmetricAlgebra k X) := by
  -- Both actions of `R` on `R ⊗ R` are candidate instances, so fix the ones of the pushout square.
  let : Module (P.invariants s)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) := Algebra.toModule
  let : Module (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
    Algebra.TensorProduct.rightAlgebra.toModule
  have h := (TensorProduct.isPushout' (R := P.invariants s) (S := SymmetricAlgebra k X)
    (T := SymmetricAlgebra k X)).out
  exact ⟨h.free, h.finrank_eq_of_free⟩

variable (P) in
/-- For a root `α_s` that is a nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`, `R ⊗_{R^s} R` is
free as a right module over `R = Sym_k(X)`. A basis is `{1 ⊗ 1, δ ⊗ 1}`, the base change
`IsBaseChange.basis` of `P.invariantsBasis hs hδ` along the left inclusion. -/
theorem free_tensorProduct_right (hs : IsLeftRegular (ι k X (P.root s)))
    (hδ : P.coroot s δ = 1) :
    letI : Module (SymmetricAlgebra k X)
        (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
      Algebra.TensorProduct.rightAlgebra.toModule
    Module.Free (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) := by
  have := P.free_invariants hs hδ
  exact (P.free_and_finrank_eq_tensorProduct_right s).1

variable (P) in
/-- For a root `α_s` that is a nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`, `R ⊗_{R^s} R` has
rank two as a right module over `R = Sym_k(X)`. -/
theorem finrank_tensorProduct_right [Nontrivial k] (hs : IsLeftRegular (ι k X (P.root s)))
    (hδ : P.coroot s δ = 1) :
    letI : Module (SymmetricAlgebra k X)
        (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
      Algebra.TensorProduct.rightAlgebra.toModule
    finrank (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) = 2 := by
  have := P.free_invariants hs hδ
  exact (P.free_and_finrank_eq_tensorProduct_right s).2.trans (P.finrank_invariants hs hδ)

/-- Under Demazure surjectivity, `R ⊗_{R^s} R` is free as a left module over `R = Sym_k(X)`. -/
theorem DemazureSurjective.free_tensorProduct_left (h : P.DemazureSurjective) (s : B) :
    Module.Free (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
  let ⟨_, hδ⟩ := h.exists_coroot_apply_eq_one s
  P.free_tensorProduct_left (h.isRegular_ι_root s).left hδ

/-- Under Demazure surjectivity, `R ⊗_{R^s} R` has rank two as a left module over
`R = Sym_k(X)`. -/
theorem DemazureSurjective.finrank_tensorProduct_left [Nontrivial k] (h : P.DemazureSurjective)
    (s : B) :
    finrank (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) = 2 :=
  let ⟨_, hδ⟩ := h.exists_coroot_apply_eq_one s
  P.finrank_tensorProduct_left (h.isRegular_ι_root s).left hδ

/-- Under Demazure surjectivity, `R ⊗_{R^s} R` is free as a right module over `R = Sym_k(X)`. -/
theorem DemazureSurjective.free_tensorProduct_right (h : P.DemazureSurjective) (s : B) :
    letI : Module (SymmetricAlgebra k X)
        (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
      Algebra.TensorProduct.rightAlgebra.toModule
    Module.Free (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
  let ⟨_, hδ⟩ := h.exists_coroot_apply_eq_one s
  P.free_tensorProduct_right (h.isRegular_ι_root s).left hδ

/-- Under Demazure surjectivity, `R ⊗_{R^s} R` has rank two as a right module over
`R = Sym_k(X)`. -/
theorem DemazureSurjective.finrank_tensorProduct_right [Nontrivial k] (h : P.DemazureSurjective)
    (s : B) :
    letI : Module (SymmetricAlgebra k X)
        (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) :=
      Algebra.TensorProduct.rightAlgebra.toModule
    finrank (SymmetricAlgebra k X)
      (SymmetricAlgebra k X ⊗[P.invariants s] SymmetricAlgebra k X) = 2 :=
  let ⟨_, hδ⟩ := h.exists_coroot_apply_eq_one s
  P.finrank_tensorProduct_right (h.isRegular_ι_root s).left hδ

end CoxeterMatrix.Realization

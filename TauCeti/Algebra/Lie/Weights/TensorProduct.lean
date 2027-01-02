/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.Algebra.Lie.Weights.Linear
public import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Graded

/-!
# Weight spaces of a tensor product of Lie modules

Let `L` be a nilpotent Lie algebra acting on two modules `M` and `N`. Then `L` acts on `M ⊗ N`, and
this file computes the generalized weight spaces of that action: the `χ`-weight space of `M ⊗ N` is
spanned by the pure tensors `m ⊗ₜ n` with `m` of weight `μ`, `n` of weight `ν` and `μ + ν = χ`.
Alongside, it records that exact eigenvalues and exact weights (`LieModule.weightSpace`, the joint
eigenspaces of all of `L`) add on pure tensors, so a tensor product of two modules spanned by their
weight spaces is again one; those results need no nilpotency of `L`.

Two facts meet. Mathlib's `LieModule.weight_vector_multiplication` already says that a pure tensor
of a generalized eigenvector of eigenvalue `φ` and one of eigenvalue `ψ` is a generalized
eigenvector of eigenvalue `φ + ψ`, so the *inclusion* `Mμ ⊗ Nν ≤ (M ⊗ N)_{μ+ν}` needs no hypothesis
beyond nilpotency of `L`, and the tensor product of two triangularizable modules is triangularizable
over any commutative ring. The reverse inclusion is not a computation but a counting argument: over
a field, in finite dimensions and with `M` and `N` triangularizable, the pure tensors of weight
vectors already span `M ⊗ N`, so the coarse family indexed by `χ` refines the independent family of
weight spaces of `M ⊗ N` and must agree with it termwise
(`iSupIndep.eq_iSup_map₂_mk`).

## Main results

* `TauCeti.tmul_mem_maxGenEigenspace_add`: **generalized eigenvalues add on pure tensors**, the
  elementwise form of `LieModule.weight_vector_multiplication`.
* `TauCeti.exists_pow_toEnd_tensorProduct_eq_zero`: if an element acts locally nilpotently on `M`
  and on `N`, it acts locally nilpotently on `M ⊗ N`.
* `TauCeti.tmul_mem_eigenspace_add` and `TauCeti.map₂_mk_eigenspace_le`: **eigenvalues add on
  pure tensors**, for the honest eigenspaces of a single element.
* `TauCeti.tmul_mem_weightSpace_add` and `TauCeti.iSup_weightSpace_tensorProduct_eq_top`: the same
  for the honest weight spaces `LieModule.weightSpace` of all of `L`, and a tensor product of two
  modules that are sums of their weight spaces is again one. Here `L` need not be nilpotent.
* `TauCeti.eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top`: over a field of characteristic
  zero, if the integer eigenspaces of an element span both factors, then its eigenspace on `M ⊗ N`
  at an integer `j` is the sum over `a` of the images of `M_a ⊗ N_(j - a)`.
* `TauCeti.isTriangularizable_tensorProduct`: a tensor product of triangularizable modules is
  triangularizable, over any commutative ring and with no finiteness assumption.
* `TauCeti.tmul_mem_genWeightSpace_add`: **weights add on pure tensors.** If `m` has weight `μ` and
  `n` has weight `ν`, then `m ⊗ₜ n` has weight `μ + ν`, and
  `TauCeti.map₂_mk_genWeightSpace_le` is the submodule form.
* `TauCeti.iSup_map₂_mk_genWeightSpace_eq_top`: the pure tensors of weight vectors span `M ⊗ N`.
* `TauCeti.genWeightSpace_tensorProduct_eq_iSup`: **the weight-space decomposition of a tensor
  product.** The `χ`-weight space of `M ⊗ N` is the supremum, over the pairs `(μ, ν)` with
  `μ + ν = χ`, of the submodules spanned by `Mμ ⊗ Nν`.
* `TauCeti.genWeightSpace_tensorProduct_eq_iSup_weight`: the same decomposition, indexed by the
  pairs of bundled `Weight`s of `M` and `N` summing to `χ`.
* `TauCeti.genWeightSpace_tensorProduct_ne_bot` and `TauCeti.exists_weight_add_eq`: **the weights of
  `M ⊗ N` are exactly the sums of a weight of `M` and a weight of `N`.**
* `TauCeti.exists_mem_weight_tensorProduct`: if the weights of `M` and of `N` lie in an
  additively closed set of linear forms, such as a weight lattice, then so do those of `M ⊗ N`.
* `TauCeti.instLinearWeightsTensorProduct`: tensor products inherit linear weights from their
  finite-dimensional triangularizable factors.

## Implementation notes

The submodule spanned by the pure tensors `m ⊗ₜ n` with `m ∈ Mμ` and `n ∈ Nν` is written as
Mathlib's `Submodule.map₂ (TensorProduct.mk R M N)`, the submodule image of a bilinear map, rather
than through a new definition: the supremum and monotonicity API the proofs need
(`TauCeti.iSup_map₂_mk_eq_top`, `Submodule.map₂_le`) is already stated for it.

The weight-space decomposition uses Mathlib's *generalized* weight spaces
`LieModule.genWeightSpace`, so its statements are read in `Submodule R (M ⊗[R] N)` rather than in
the lattice of Lie submodules; `LieSubmodule.toSubmodule` mediates. Nothing in those results needs
the weight spaces to be honest eigenspaces. The exception is `TauCeti.tmul_mem_weightSpace_add` and
`TauCeti.iSup_weightSpace_tensorProduct_eq_top`, which use the exact weight spaces
`LieModule.weightSpace` and hold for any `L`; the eigenspace results for a single element are
likewise stated separately.

The multiplicity count `dim (M ⊗ N)_χ = ∑_{μ + ν = χ} dim Mμ · dim Nν`, which is what a formal
character consumes, needs in addition that the family indexed by *pairs* `(μ, ν)` is independent,
and is not proved here.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VII, §1.1, Proposition 2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §20.
-/

public section

open LieModule Module TensorProduct

namespace TauCeti

universe u v w w₁

section CommRing

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-! ### Generalized eigenvalues add on pure tensors -/

/-- **Generalized eigenvalues add on pure tensors.** A pure tensor of a generalized eigenvector of
`x` of eigenvalue `φ` in `M` and one of eigenvalue `ψ` in `N` is a generalized eigenvector of `x` of
eigenvalue `φ + ψ` in `M ⊗ N`.

This is the elementwise form of Mathlib's `LieModule.weight_vector_multiplication`, applied to the
identity map of `M ⊗ N`. Neither nilpotency of `L` nor any finiteness is involved. -/
theorem tmul_mem_maxGenEigenspace_add {φ ψ : R} {x : L} {m : M} {n : N}
    (hm : m ∈ (toEnd R L M x).maxGenEigenspace φ)
    (hn : n ∈ (toEnd R L N x).maxGenEigenspace ψ) :
    m ⊗ₜ[R] n ∈ (toEnd R L (M ⊗[R] N) x).maxGenEigenspace (φ + ψ) := by
  refine LieModule.weight_vector_multiplication (R := R) (L := L) M N (M ⊗[R] N)
    (LieModuleHom.id : (M ⊗[R] N) →ₗ⁅R, L⁆ (M ⊗[R] N)) φ ψ x
    ⟨(⟨m, hm⟩ : _) ⊗ₜ[R] (⟨n, hn⟩ : _), ?_⟩
  simp [TensorProduct.mapIncl]

/-- **Local nilpotence passes to tensor products.** If every vector of `M` and every vector of `N`
is killed by some power of the action of `x`, then so is every vector of `M ⊗ N`. The powers may
depend on the vector, and no finiteness is assumed. -/
theorem exists_pow_toEnd_tensorProduct_eq_zero {x : L}
    (hM : ∀ m : M, ∃ k : ℕ, (toEnd R L M x ^ k) m = 0)
    (hN : ∀ n : N, ∃ k : ℕ, (toEnd R L N x ^ k) n = 0) (t : M ⊗[R] N) :
    ∃ k : ℕ, (toEnd R L (M ⊗[R] N) x ^ k) t = 0 :=
  End.exists_pow_apply_eq_zero_of_tmul (fun m n ↦ by
    simpa using tmul_mem_maxGenEigenspace_add (φ := (0 : R)) (ψ := 0) (m := m) (n := n)
      (by simpa using hM m) (by simpa using hN n)) t

/-- **Eigenvalues add on tensor products.** If `m` is an eigenvector of `x` at `μ` and `n` one
at `ν`, then `m ⊗ₜ n` is an eigenvector of `x` at `μ + ν` on `M ⊗[R] N`. -/
theorem tmul_mem_eigenspace_add {μ ν : R} {x : L} {m : M} {n : N}
    (hm : m ∈ (toEnd R L M x).eigenspace μ) (hn : n ∈ (toEnd R L N x).eigenspace ν) :
    m ⊗ₜ[R] n ∈ (toEnd R L (M ⊗[R] N) x).eigenspace (μ + ν) := by
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hm hn ⊢
  rw [LieModule.lie_tmul_right, hm, hn, tmul_smul, ← smul_tmul', add_smul]

/-- The image of `M_μ ⊗ N_ν` in `M ⊗[R] N` lies in the eigenspace of `x` at `μ + ν`. -/
theorem map₂_mk_eigenspace_le {x : L} (μ ν : R) :
    Submodule.map₂ (TensorProduct.mk R M N) ((toEnd R L M x).eigenspace μ)
        ((toEnd R L N x).eigenspace ν) ≤
      (toEnd R L (M ⊗[R] N) x).eigenspace (μ + ν) :=
  Submodule.map₂_le.2 fun _ hm _ hn ↦ tmul_mem_eigenspace_add hm hn

/-- **Weights add on pure tensors**, for the weight spaces `LieModule.weightSpace` of simultaneous
eigenvectors of all of `L`. If `m` has weight `χ` and `n` has weight `ψ`, then `m ⊗ₜ n` has weight
`χ + ψ`. No nilpotency of `L` is needed. -/
theorem tmul_mem_weightSpace_add {χ ψ : L → R} {m : M} {n : N}
    (hm : m ∈ weightSpace M χ) (hn : n ∈ weightSpace N ψ) :
    m ⊗ₜ[R] n ∈ weightSpace (M ⊗[R] N) (χ + ψ) := by
  rw [mem_weightSpace] at hm hn ⊢
  intro x
  rw [LieModule.lie_tmul_right, hm, hn, tmul_smul, ← smul_tmul', Pi.add_apply, add_smul]

/-- **A tensor product of weight modules is a weight module.** If `M` and `N` are the sums of
their weight spaces `LieModule.weightSpace`, then so is `M ⊗ N`. -/
theorem iSup_weightSpace_tensorProduct_eq_top (hM : ⨆ χ : L → R, weightSpace M χ = ⊤)
    (hN : ⨆ ψ : L → R, weightSpace N ψ = ⊤) :
    ⨆ χ : L → R, weightSpace (M ⊗[R] N) χ = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule_eq_top] at hM hN ⊢
  refine top_unique <| (iSup_map₂_mk_eq_top hM hN).ge.trans <| iSup₂_le fun χ ψ ↦ ?_
  exact (Submodule.map₂_le.2 fun _ hm _ hn ↦ tmul_mem_weightSpace_add hm hn).trans
    (le_iSup (fun θ ↦ (weightSpace (M ⊗[R] N) θ).toSubmodule) (χ + ψ))

/-- **A tensor product of triangularizable modules is triangularizable.** If every element of `L`
acts on `M` and on `N` with its generalized eigenspaces spanning, then the same holds on `M ⊗ N`:
the pure tensors of generalized eigenvectors span `M ⊗ N`, and they are generalized eigenvectors by
`TauCeti.tmul_mem_maxGenEigenspace_add`. -/
instance isTriangularizable_tensorProduct [IsTriangularizable R L M] [IsTriangularizable R L N] :
    IsTriangularizable R L (M ⊗[R] N) := by
  refine ⟨fun x ↦ top_unique <| (iSup_map₂_mk_eq_top
    (IsTriangularizable.maxGenEigenspace_eq_top (R := R) (M := M) x)
    (IsTriangularizable.maxGenEigenspace_eq_top (R := R) (M := N) x)).ge.trans <|
      iSup₂_le fun φ ψ ↦ ?_⟩
  exact (Submodule.map₂_le.mpr fun _ hm _ hn ↦ tmul_mem_maxGenEigenspace_add hm hn).trans
    (le_iSup (fun θ : R ↦ (toEnd R L (M ⊗[R] N) x).maxGenEigenspace θ) (φ + ψ))

/-! ### Weights add on pure tensors -/

section IsNilpotent

variable [LieRing.IsNilpotent L]

/-- **Weights add on pure tensors.** A pure tensor of a vector of generalized weight `χ` in `M` and
a vector of generalized weight `ψ` in `N` has generalized weight `χ + ψ` in `M ⊗ N`.

This is `TauCeti.tmul_mem_maxGenEigenspace_add`, applied one element `x : L` at a time. No
finiteness or triangularizability is involved. -/
theorem tmul_mem_genWeightSpace_add {χ ψ : L → R} {m : M} {n : N}
    (hm : m ∈ genWeightSpace M χ) (hn : n ∈ genWeightSpace N ψ) :
    m ⊗ₜ[R] n ∈ genWeightSpace (M ⊗[R] N) (χ + ψ) := by
  simp only [mem_genWeightSpace, ← Module.End.mem_maxGenEigenspace, Pi.add_apply] at hm hn ⊢
  exact fun x ↦ tmul_mem_maxGenEigenspace_add (hm x) (hn x)

variable (M N) in
/-- The submodule of `M ⊗ N` spanned by the pure tensors of a `χ`-weight vector of `M` and a
`ψ`-weight vector of `N` lies in the `(χ + ψ)`-weight space of `M ⊗ N`. This is the submodule form
of `TauCeti.tmul_mem_genWeightSpace_add`. -/
theorem map₂_mk_genWeightSpace_le (χ ψ : L → R) :
    Submodule.map₂ (TensorProduct.mk R M N) (genWeightSpace M χ).toSubmodule
        (genWeightSpace N ψ).toSubmodule ≤ (genWeightSpace (M ⊗[R] N) (χ + ψ)).toSubmodule :=
  Submodule.map₂_le.mpr fun _ hm _ hn ↦
    (LieSubmodule.mem_toSubmodule _).mpr (tmul_mem_genWeightSpace_add
      ((LieSubmodule.mem_toSubmodule _).mp hm) ((LieSubmodule.mem_toSubmodule _).mp hn))

end IsNilpotent

end CommRing

/-! ### Integer eigenspaces of a tensor product over a field -/

section Eigenspace

variable {K L M N : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N] {h : L}

/-- **Eigenspaces of a tensor product.** If the eigenspaces of `h` at the integers span `M` and
`N`, then the eigenspace of `h` on `M ⊗[K] N` at an integer `j` is the sum over `a` of the images
of `M_a ⊗ N_(j - a)`. -/
theorem eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top
    (hM : ⨆ a : ℤ, (toEnd K L M h).eigenspace (a : K) = ⊤)
    (hN : ⨆ b : ℤ, (toEnd K L N h).eigenspace (b : K) = ⊤) (j : ℤ) :
    (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) ((toEnd K L M h).eigenspace (a : K))
        ((toEnd K L N h).eigenspace ((j - a : ℤ) : K)) :=
  -- The eigenspaces at the integers are independent, and eigenvalues add on pure tensors.
  ((toEnd K L (M ⊗[K] N) h).eigenspaces_iSupIndep.comp Int.cast_injective).eq_iSup_map₂_mk hM hN
    (fun a b ↦ (map₂_mk_eigenspace_le _ _).trans_eq (by rw [Function.comp_apply, Int.cast_add])) j

end Eigenspace

/-! ### The weights of a tensor product over a field -/

section Field

variable {K : Type u} {L : Type v} {M : Type w} {N : Type w₁}
  [Field K] [LieRing L] [LieAlgebra K L] [LieRing.IsNilpotent L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]

/-- **A sum of weights is a weight of the tensor product.** If the `μ`-weight space of `M` and the
`ν`-weight space of `N` are both nonzero, then so is the `(μ + ν)`-weight space of `M ⊗ N`: a pure
tensor of two nonzero vectors is nonzero over a field. This is the converse of
`TauCeti.exists_weight_add_eq`. -/
theorem genWeightSpace_tensorProduct_ne_bot {μ ν : L → K} (hμ : genWeightSpace M μ ≠ ⊥)
    (hν : genWeightSpace N ν ≠ ⊥) : genWeightSpace (M ⊗[K] N) (μ + ν) ≠ ⊥ := by
  rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at hμ hν ⊢
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).mp hμ
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).mp hν
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hm0
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero K hn0
  refine (Submodule.ne_bot_iff _).mpr ⟨m ⊗ₜ[K] n, (LieSubmodule.mem_toSubmodule _).mpr
    (tmul_mem_genWeightSpace_add ((LieSubmodule.mem_toSubmodule _).mp hm)
      ((LieSubmodule.mem_toSubmodule _).mp hn)), fun h ↦ mul_ne_zero hf hg ?_⟩
  simpa using congrArg (TensorProduct.lift (LinearMap.smulRight f g)) h

variable [FiniteDimensional K M] [FiniteDimensional K N]
  [IsTriangularizable K L M] [IsTriangularizable K L N]

variable (K L M N)

/-- **The pure tensors of weight vectors span the tensor product.** The weight spaces of `M` and of
`N` exhaust them, so this is `TauCeti.iSup_map₂_mk_eq_top`. -/
theorem iSup_map₂_mk_genWeightSpace_eq_top :
    ⨆ (χ : L → K) (ψ : L → K), Submodule.map₂ (TensorProduct.mk K M N)
        (genWeightSpace M χ).toSubmodule (genWeightSpace N ψ).toSubmodule = ⊤ :=
  iSup_map₂_mk_eq_top (LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top K L M))
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top K L N))

variable {K L M N}

/-- **The weight-space decomposition of a tensor product.** The generalized `χ`-weight space of
`M ⊗ N` is the supremum, over the pairs of weights `(μ, ν)` with `μ + ν = χ`, of the submodules
spanned by the pure tensors `m ⊗ₜ n` with `m` of weight `μ` and `n` of weight `ν`.

This is `iSupIndep.eq_iSup_map₂_mk` for the independent family of weight spaces of `M ⊗ N`: those
of `M` and of `N` have supremum `⊤`, and weights add by `TauCeti.map₂_mk_genWeightSpace_le`. -/
theorem genWeightSpace_tensorProduct_eq_iSup (χ : L → K) :
    (genWeightSpace (M ⊗[K] N) χ).toSubmodule
      = ⨆ (μ : L → K) (ν : L → K) (_ : μ + ν = χ), Submodule.map₂ (TensorProduct.mk K M N)
          (genWeightSpace M μ).toSubmodule (genWeightSpace N ν).toSubmodule := by
  rw [(LieSubmodule.iSupIndep_toSubmodule.mpr
    (iSupIndep_genWeightSpace K L (M ⊗[K] N))).eq_iSup_map₂_mk
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top K L M))
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top K L N))
      (map₂_mk_genWeightSpace_le M N) χ]
  -- For each `μ`, the only `ν` with `μ + ν = χ` is `χ - μ`.
  simp only [← eq_sub_iff_add_eq', iSup_iSup_eq_left]

/-- **The weight-space decomposition of a tensor product, indexed by weights.** The generalized
`χ`-weight space of `M ⊗ N` is the supremum, over the pairs of a weight of `M` and a weight of `N`
summing to `χ`, of the submodules spanned by the pure tensors of their weight vectors.

This is `TauCeti.genWeightSpace_tensorProduct_eq_iSup` with the terms whose factors are not weights
dropped: such a term has a zero factor, so it is zero. -/
theorem genWeightSpace_tensorProduct_eq_iSup_weight (χ : L → K) :
    (genWeightSpace (M ⊗[K] N) χ).toSubmodule =
      ⨆ p : {p : Weight K L M × Weight K L N // (p.1 : L → K) + (p.2 : L → K) = χ},
        Submodule.map₂ (TensorProduct.mk K M N) (genWeightSpace M p.val.1).toSubmodule
          (genWeightSpace N p.val.2).toSubmodule := by
  apply le_antisymm
  · rw [genWeightSpace_tensorProduct_eq_iSup]
    refine iSup₂_le fun μ ν ↦ iSup_le fun hμν ↦ ?_
    by_cases hμ : genWeightSpace M μ = ⊥
    · simp [hμ]
    by_cases hν : genWeightSpace N ν = ⊥
    · simp [hν]
    have hadd : ((⟨μ, hμ⟩ : Weight K L M) : L → K) + ((⟨ν, hν⟩ : Weight K L N) : L → K) = χ := by
      rwa [Weight.coe_weight_mk, Weight.coe_weight_mk]
    exact le_iSup_of_le ⟨(⟨μ, hμ⟩, ⟨ν, hν⟩), hadd⟩ le_rfl
  · refine iSup_le fun p ↦ ?_
    exact (map₂_mk_genWeightSpace_le M N p.val.1 p.val.2).trans_eq
      (congrArg (fun ξ ↦ (genWeightSpace (M ⊗[K] N) ξ).toSubmodule) p.property)

/-- **Every weight of a tensor product is a sum of weights.** If `χ` is a weight of `M ⊗ N`, then
`χ = μ + ν` for a weight `μ` of `M` and a weight `ν` of `N`. This is the converse of
`TauCeti.genWeightSpace_tensorProduct_ne_bot`.

If no such pair existed then every term of the decomposition
`TauCeti.genWeightSpace_tensorProduct_eq_iSup` of the `χ`-weight space would have a zero factor, so
that weight space would be zero. -/
theorem exists_weight_add_eq (χ : Weight K L (M ⊗[K] N)) :
    ∃ (μ : Weight K L M) (ν : Weight K L N), (μ : L → K) + (ν : L → K) = (χ : L → K) := by
  by_contra! hc
  refine Weight.genWeightSpace_ne_bot (M ⊗[K] N) χ ?_
  rw [← LieSubmodule.toSubmodule_eq_bot, genWeightSpace_tensorProduct_eq_iSup]
  simp only [iSup_eq_bot]
  intro μ ν hμν
  by_cases hμ : genWeightSpace M μ = ⊥
  · simp [hμ]
  by_cases hν : genWeightSpace N ν = ⊥
  · simp [hν]
  exact (hc ⟨μ, hμ⟩ ⟨ν, hν⟩ hμν).elim

/-- **Weights in an additively closed set are preserved by tensor products.** If every weight of
`M` and every weight of `N` agrees with a linear form in `s`, a set closed under addition such as a
weight lattice, then so does every weight of `M ⊗ N`: by `TauCeti.exists_weight_add_eq` it is the
sum of a weight of each factor. -/
theorem exists_mem_weight_tensorProduct {S : Type*} [SetLike S (Module.Dual K L)]
    [AddMemClass S (Module.Dual K L)] {s : S}
    (hM : ∀ χ : Weight K L M, ∃ φ ∈ s, ⇑φ = ⇑χ) (hN : ∀ χ : Weight K L N, ∃ φ ∈ s, ⇑φ = ⇑χ)
    (χ : Weight K L (M ⊗[K] N)) : ∃ φ ∈ s, ⇑φ = ⇑χ := by
  obtain ⟨μ, ν, hμν⟩ := exists_weight_add_eq χ
  obtain ⟨φ, hφ, hφμ⟩ := hM μ
  obtain ⟨ψ, hψ, hψν⟩ := hN ν
  exact ⟨φ + ψ, add_mem hφ hψ, by rw [LinearMap.coe_add, hφμ, hψν, hμν]⟩

/-- A tensor product of finite-dimensional triangularizable modules with linear weights again has
linear weights. Every weight of the tensor product is a sum of weights of the two factors. -/
instance instLinearWeightsTensorProduct [LinearWeights K L M] [LinearWeights K L N] :
    LinearWeights K L (M ⊗[K] N) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro χ hχ <;>
    obtain ⟨μ, ν, hμν⟩ := exists_weight_add_eq (⟨χ, hχ⟩ : Weight K L (M ⊗[K] N)) <;>
    simp only [Weight.coe_weight_mk] at hμν <;> subst hμν <;> simp [add_add_add_comm, mul_add]

end Field

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Verma.Free
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
-- Non-public: `Module.Basis.iInf_eigenspace_eq_span_image`, joint eigenspaces in a diagonal basis.
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# The weight multiplicities of a Kac–Moody Verma module

Let `R` be a realization of an integer matrix over a field `K`, with Cartan space `H`, let
`𝔤 = TauCeti.KacMoody.PresentedLieAlgebra R` be the Lie algebra it presents, and let `λ` be a linear
form on `H` vanishing on the kernel of `TauCeti.KacMoody.cartanElement` (for instance any `λ` when
the matrix is a generalized Cartan matrix, by `TauCeti.KacMoody.cartanElement_injective`).

The Verma module `M(λ)` is a free `U(n⁻)`-module of rank one on its canonical generator `v_λ`
(`TauCeti.KacMoody.universalEnvelopingEquivVermaModule`). In particular `M(λ) ≠ 0` exactly when
`λ` vanishes on the kernel of `TauCeti.KacMoody.cartanElement`
(`TauCeti.KacMoody.vermaGenerator_ne_zero_iff`).

An ordered basis of `n⁻` therefore gives a basis of `M(λ)`, the ordered monomials applied to `v_λ`
(`TauCeti.KacMoody.vermaBasis`). If the basis of `n⁻` consists of root vectors, of roots `w i`,
then the basis vector of exponent `n` is a weight vector of weight `λ + ∑ᵢ nᵢ w i`, and the
dimension of the weight space `M(λ)_μ` is the number of exponents of weight `μ`
(`TauCeti.KacMoody.finrank_weightSpace_vermaModule_eq_natCard`). Over a field of characteristic
zero, `n⁻` is the direct sum of the finite-dimensional root spaces `𝔤_{-α}`, `α ∈ Q₊ \ {0}`, so it
has a basis made of root vectors with `dim 𝔤_{-α}` vectors of root `-α`
(`TauCeti.KacMoody.exists_basis_negativeSubalgebra_mem_rootSpace`). The dimension of `M(λ)_μ` is
then the number of root partitions of `λ - μ`: the ways of writing `λ - μ` as `∑ nₐ,ⱼ α` over the
pairs of a nonzero `α ∈ Q₊` and an index `j < dim 𝔤_{-α}`
(`TauCeti.KacMoody.finrank_weightSpace_vermaModule`). Only the positive roots, the `α` with
`𝔤_{-α} ≠ 0`, carry indices, each as many as its root multiplicity; imaginary roots, whose
multiplicities may exceed one, are counted in the same way.

The argument follows the finite-type Verma basis `TauCeti.vermaBasis` of
`TauCeti.Algebra.Lie.HighestWeight.Weight.Verma`: both use the description of the joint
eigenspaces of a diagonal family, `Module.Basis.iInf_eigenspace_eq_span_image`.

## Main definitions

* `TauCeti.KacMoody.vermaBasis`: the basis of `M(λ)` made of the ordered monomials in a basis of
  `n⁻` applied to `v_λ`.

## Main results

* `TauCeti.KacMoody.vermaGenerator_ne_zero_iff`: for any integer matrix, `v_λ ≠ 0` exactly when
  `λ` vanishes on the kernel of `TauCeti.KacMoody.cartanElement`.
* `TauCeti.KacMoody.vermaBasis_mem_weightSpace`,
  `TauCeti.KacMoody.weightSpace_vermaModule_eq_span` and
  `TauCeti.KacMoody.finrank_weightSpace_vermaModule_eq_natCard`: for a basis of `n⁻` made of root
  vectors, the basis of `M(λ)` consists of weight vectors and its vectors of weight `μ` span, and
  count the dimension of, `M(λ)_μ`.
* `TauCeti.KacMoody.finrank_weightSpace_vermaModule`: in characteristic zero, `dim M(λ)_μ` is the
  number of root partitions of `λ - μ`, using the basis of `n⁻` made of root vectors given by
  `TauCeti.KacMoody.exists_basis_negativeSubalgebra_mem_rootSpace`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §20.3.
-/

public section

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra

namespace TauCeti.KacMoody

open TauCeti.UniversalEnvelopingAlgebra

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H} {lam : Module.Dual K H}

local notation "U" => _root_.UniversalEnvelopingAlgebra K (PresentedLieAlgebra R)

/-- **Nonvanishing of Verma modules, for any integer matrix**: the canonical generator of `M(lam)`
is nonzero exactly when `lam` vanishes on the kernel of `TauCeti.KacMoody.cartanElement`. For a
generalized Cartan matrix that kernel is zero (`TauCeti.KacMoody.cartanElement_injective`), so
every Verma module is nonzero, as `TauCeti.KacMoody.vermaGenerator_ne_zero` also shows. -/
theorem vermaGenerator_ne_zero_iff :
    vermaGenerator R lam ≠ 0 ↔ LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam := by
  refine ⟨fun h x hx => LinearMap.mem_ker.mpr ?_, fun hlam => ?_⟩
  · have hx' := lie_cartanElement_vermaGenerator R lam x
    rw [LinearMap.mem_ker.mp hx, zero_lie] at hx'
    exact (smul_eq_zero.mp hx'.symm).resolve_right h
  · rw [← universalEnvelopingEquivVermaModule_one lam hlam, LinearEquiv.map_ne_zero_iff]
    -- `U(n⁻)` is nontrivial: its augmentation maps `1` to `1`.
    have := (UniversalEnvelopingAlgebra.lift K
      (0 : LieCharacter K (negativeSubalgebra R))).toRingHom.domain_nontrivial
    exact one_ne_zero

/-! ## The Poincaré–Birkhoff–Witt basis of a Verma module -/

section VermaBasis

variable (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam)
  {σ : Type*} [LinearOrder σ] (B : Basis σ K (negativeSubalgebra R))
include hlam

/-- **The Poincaré–Birkhoff–Witt basis of the Verma module** attached to an ordered basis `B` of
the negative subalgebra `n⁻`: the vector of exponent `n` is the ordered monomial of
`Module.Basis.pbwBasis` in `B`, with exponent `n`, applied to the canonical generator `v_lam`
(`TauCeti.KacMoody.vermaBasis_apply`). It is a basis because `M(lam)` is a free `U(n⁻)`-module of
rank one on `v_lam`. -/
noncomputable def vermaBasis : Basis (σ →₀ ℕ) K (VermaModule R lam) :=
  B.pbwBasis.map ((universalEnvelopingEquivVermaModule lam hlam).restrictScalars K)

/-- The basis vector of exponent `n` is the ordered monomial of exponent `n` in `B`, applied to the
canonical generator. -/
theorem vermaBasis_apply (n : σ →₀ ℕ) :
    vermaBasis hlam B n =
      UniversalEnvelopingAlgebra.map K (negativeSubalgebra R).incl (B.pbwBasis n) •
        vermaGenerator R lam := by
  rw [vermaBasis, Basis.map_apply, LinearEquiv.restrictScalars_apply,
    universalEnvelopingEquivVermaModule_apply]

omit hlam [LinearOrder σ] in
/-- A product of root vectors, applied to `v_lam`, is a weight vector whose weight is `lam`
shifted by their roots. -/
private theorem prod_smul_vermaGenerator_mem_weightSpace {f : σ → PresentedLieAlgebra R}
    {w : σ → Module.Dual K H} (hf : ∀ i, f i ∈ rootSpace R (w i)) (word : List σ) :
    ((word.map fun i ↦ ι K (f i)).prod : U) • vermaGenerator R lam ∈
      weightSpace R (VermaModule R lam) (lam + (word.map w).sum) := by
  induction word with
  | nil => simpa using vermaGenerator_mem_weightSpace R lam
  | cons i word ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [mul_smul, UniversalEnvelopingAlgebra.cyclicModule_ι_smul]
    convert lie_mem_weightSpace_of_mem_rootSpace (hf i) ih using 2
    abel

/-- **The basis vectors of a Verma module are weight vectors.** If each vector `B i` of the basis
of `n⁻` is a root vector of root `w i`, then the basis vector of exponent `n` has weight
`lam + ∑ᵢ nᵢ w i`. -/
theorem vermaBasis_mem_weightSpace {w : σ → Module.Dual K H}
    (hB : ∀ i, (B i : PresentedLieAlgebra R) ∈ rootSpace R (w i)) (n : σ →₀ ℕ) :
    vermaBasis hlam B n ∈
      weightSpace R (VermaModule R lam) (lam + n.sum fun i k ↦ k • w i) := by
  rw [← Finsupp.sum_map_toMultiset, ← Multiset.sum_map_sort (· ≤ ·), vermaBasis_apply,
    Basis.pbwBasis_apply, UniversalEnvelopingAlgebra.pbwMonomial_def, map_list_prod, List.map_map,
    List.map_map]
  convert prod_smul_vermaGenerator_mem_weightSpace hB (n.toMultiset.sort (· ≤ ·))
  simp [Function.comp_def]

/-- **A weight space of a Verma module is spanned by the basis vectors of that weight.** If each
vector `B i` of the basis of `n⁻` is a root vector of root `w i`, the weight space `M(lam)_mu` is
spanned by the basis vectors whose exponent `n` satisfies `lam + ∑ᵢ nᵢ w i = mu`. -/
theorem weightSpace_vermaModule_eq_span {w : σ → Module.Dual K H}
    (hB : ∀ i, (B i : PresentedLieAlgebra R) ∈ rootSpace R (w i)) (mu : Module.Dual K H) :
    weightSpace R (VermaModule R lam) mu =
      Submodule.span K (vermaBasis hlam B '' {n | lam + (n.sum fun i k ↦ k • w i) = mu}) := by
  -- The Cartan elements act diagonally in the basis, with the weights of its vectors.
  rw [weightSpace_def, (vermaBasis hlam B).iInf_eigenspace_eq_span_image
    (a := fun n ↦ ⇑(lam + n.sum fun i k ↦ k • w i)) (fun n x ↦ ?_) ⇑mu]
  · simp only [DFunLike.coe_fn_eq]
  · rw [toEnd_apply_apply]
    exact mem_weightSpace_iff.mp (vermaBasis_mem_weightSpace hlam B hB n) x

/-- **The weight multiplicities of a Verma module count exponents.** If each vector `B i` of the
basis of `n⁻` is a root vector of root `w i`, then the weight space `M(lam)_mu` has dimension the
number of exponents `n` with `lam + ∑ᵢ nᵢ w i = mu`. When there are infinitely many such exponents
both sides are `0`. -/
theorem finrank_weightSpace_vermaModule_eq_natCard {w : σ → Module.Dual K H}
    (hB : ∀ i, (B i : PresentedLieAlgebra R) ∈ rootSpace R (w i)) (mu : Module.Dual K H) :
    finrank K (weightSpace R (VermaModule R lam) mu) =
      Nat.card {n : σ →₀ ℕ // lam + (n.sum fun i k ↦ k • w i) = mu} := by
  -- The Cartan elements act diagonally in the basis, with the weights of its vectors.
  rw [weightSpace_def, (vermaBasis hlam B).finrank_iInf_eigenspace_eq_natCard
    (a := fun n ↦ ⇑(lam + n.sum fun i k ↦ k • w i)) (fun n x ↦ ?_) ⇑mu]
  · simp only [DFunLike.coe_fn_eq]
  · rw [toEnd_apply_apply]
    exact mem_weightSpace_iff.mp (vermaBasis_mem_weightSpace hlam B hB n) x

end VermaBasis

/-! ## Root partitions -/

section RootPartition

variable [CharZero K]

/-- **The weight multiplicities of a Verma module are counted by root partitions**: over a field
of characteristic zero, `dim M(lam)_mu` is the number of ways of writing `lam - mu` as a sum
`∑ nₐ,ⱼ α`, with natural coefficients, over the pairs of a nonzero element `α` of the positive root
cone `Q₊` and an index `j < dim 𝔤_{-α}`. So each `α` is used with as many independent indices as
its root multiplicity. When there are infinitely many such ways both sides are `0`. -/
theorem finrank_weightSpace_vermaModule
    (hlam : LinearMap.ker (cartanElement R) ≤ LinearMap.ker lam) (mu : Module.Dual K H) :
    finrank K (weightSpace R (VermaModule R lam) mu) =
      Nat.card {n : (Σ α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0},
          Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) →₀ ℕ //
        (n.sum fun i k ↦ k • (i.1 : Module.Dual K H)) = lam - mu} := by
  obtain ⟨B, hB⟩ := exists_basis_negativeSubalgebra_mem_rootSpace R
  let _ : LinearOrder (Σ α : {α : Module.Dual K H // α ∈ R.posRootCone ∧ α ≠ 0},
      Fin (finrank K (rootSpace R (-(α : Module.Dual K H))))) :=
    IsWellOrder.linearOrder WellOrderingRel
  rw [finrank_weightSpace_vermaModule_eq_natCard hlam B
    (w := fun i => -(i.1 : Module.Dual K H)) hB mu]
  -- The weight `lam + ∑ nᵢ (-αᵢ)` is `mu` exactly when `∑ nᵢ αᵢ = lam - mu`.
  refine Nat.card_congr (Equiv.subtypeEquivRight fun n => ?_)
  simp only [Finsupp.sum, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  constructor
  · rintro rfl
    abel
  · intro h
    rw [h]
    abel

end RootPartition

end TauCeti.KacMoody

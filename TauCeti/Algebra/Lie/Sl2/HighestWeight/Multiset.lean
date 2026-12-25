/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Algebra.Lie.Sl2.Centralizer
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Eigenspace.Trace

/-!
# The highest weights of a module over an `sl₂` triple

Let `t : IsSl2Triple h e f` be an `sl₂` triple in a Lie algebra `L` over a field `K` of
characteristic zero, and let `M` be a finite-dimensional `L`-module. The kernel of `e` on `M` is
spanned by eigenvectors of `h`, whose eigenvalues are natural numbers
(`IsSl2Triple.ker_toEnd_e_eq_iSup_inf_eigenspace`). This file collects these eigenvalues, with
multiplicity, into a multiset `t.highestWeights K M` of natural numbers.

In a decomposition of `M` into irreducible modules `V(n)`, the kernel of `e` has one line of weight
`n` for each summand `V(n)`, so `t.highestWeights K M` lists the highest weights of the summands.
The definition and the proofs here use no such decomposition: the multiplicity of `n` is the
dimension of the space of vectors of weight `n` killed by `e`, which is `dim M(n) - dim M(n + 2)`
(`IsSl2Triple.count_highestWeights_add_finrank_eigenspace`).

## Main definitions

* `IsSl2Triple.highestWeights`: the multiset of the weights of `h` on the kernel of `e`.

## Main results

* `IsSl2Triple.exists_basis_ker_toEnd_e`: the kernel of `e` has a basis of eigenvectors of `h`
  whose weights are natural numbers.
* `IsSl2Triple.count_highestWeights` and `IsSl2Triple.count_highestWeights_add_finrank_eigenspace`:
  the multiplicity of a highest weight.
* `IsSl2Triple.map_univ_eq_highestWeights`: the weights of every such basis are
  `t.highestWeights K M`.
* `IsSl2Triple.mem_highestWeights_iff`: `n` is a highest weight exactly when there is a primitive
  vector of weight `n`.
* `IsSl2Triple.card_highestWeights`: there are `dim ker e` highest weights.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7.2.
-/

public section

open LieModule Module

namespace IsSl2Triple

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

variable (K M) in
/-- Only finitely many natural numbers are weights of `h` on the kernel of `e`. -/
private theorem finite_support_finrank_ker_toEnd_e_inf_eigenspace (h e : L) :
    (Function.support fun n : ℕ ↦ finrank K (LinearMap.ker (toEnd K L M e) ⊓
      (toEnd K L M h).eigenspace (n : K) : Submodule K M)).Finite := by
  refine ((toEnd K L M h).finite_hasEigenvalue.preimage
    (Nat.cast_injective (R := K)).injOn).subset fun n hn ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Module.End.hasEigenvalue_iff]
  rintro h0
  simp [h0] at hn

variable (K M) in
/-- **The highest weights of a module over an `sl₂` triple.** The multiset of the weights of `h` on
the kernel of `e`: the multiplicity of `n : ℕ` is the dimension of the space of vectors `m` with
`⁅h, m⁆ = n • m` and `⁅e, m⁆ = 0`. -/
noncomputable def highestWeights (_t : IsSl2Triple h e f) : Multiset ℕ :=
  (Finsupp.ofSupportFinite _
    (finite_support_finrank_ker_toEnd_e_inf_eigenspace K M h e)).toMultiset

/-- The multiplicity of the highest weight `n` is the dimension of the weight-`n` part of the
kernel of `e`. -/
theorem count_highestWeights (t : IsSl2Triple h e f) (n : ℕ) :
    (t.highestWeights K M).count n = finrank K
      (LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) : Submodule K M) := by
  rw [highestWeights, Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe]

/-- **The multiplicity of `n` as a highest weight is `dim M(n) - dim M(n + 2)`**, where `M(j)` is
the `j`-eigenspace of `h`. -/
theorem count_highestWeights_add_finrank_eigenspace (t : IsSl2Triple h e f) (n : ℕ) :
    (t.highestWeights K M).count n + finrank K ((toEnd K L M h).eigenspace ((n + 2 : ℕ) : K)) =
      finrank K ((toEnd K L M h).eigenspace (n : K)) := by
  rw [count_highestWeights, Nat.cast_add, Nat.cast_ofNat]
  refine t.finrank_ker_toEnd_e_inf_eigenspace_add_finrank_eigenspace_add_two fun m hm ↦ ?_
  have : ((n + 2 : ℕ) : ℤ) = -m := by exact_mod_cast hm
  omega

/-- A natural number `n` is a highest weight of `M` exactly when `M` has a primitive vector of
weight `n`. -/
theorem mem_highestWeights_iff (t : IsSl2Triple h e f) {n : ℕ} :
    n ∈ t.highestWeights K M ↔ ∃ m : M, t.HasPrimitiveVectorWith m (n : K) := by
  rw [← Multiset.count_ne_zero, count_highestWeights, Submodule.finrank_eq_zero.ne,
    Submodule.ne_bot_iff]
  refine exists_congr fun m ↦ ⟨fun ⟨⟨he, hh⟩, h0⟩ ↦ ⟨h0, ?_, he⟩,
    fun hm ↦ ⟨⟨hm.lie_e, ?_⟩, hm.ne_zero⟩⟩
  · exact Module.End.mem_eigenspace_iff.1 hh
  · exact Module.End.mem_eigenspace_iff.2 hm.lie_h

omit [CharZero K] [FiniteDimensional K M] in
/-- The neutral element preserves the kernel of the raising operator. -/
private theorem toEnd_h_mem_ker_toEnd_e (t : IsSl2Triple h e f) :
    ∀ m ∈ LinearMap.ker (toEnd K L M e), toEnd K L M h m ∈ LinearMap.ker (toEnd K L M e) := by
  intro m hm
  rw [LinearMap.mem_ker, toEnd_apply_apply] at hm ⊢
  rw [toEnd_apply_apply, leibniz_lie, hm, lie_zero, add_zero, ← lie_skew, t.lie_h_e_nsmul,
    neg_lie, nsmul_lie, hm, smul_zero, neg_zero]

/-- **The weights of every homogeneous basis are the highest weights.** If a basis of the kernel of
`e` consists of eigenvectors of `h` with eigenvalues `n i : ℕ`, then the multiset of the `n i` is
the multiset of highest weights. In particular it does not depend on the basis. -/
theorem map_univ_eq_highestWeights (t : IsSl2Triple h e f) {ι : Type*} [Fintype ι]
    (p : Basis ι K (LinearMap.ker (toEnd K L M e))) {n : ι → ℕ}
    (hp : ∀ i, ⁅h, (p i : M)⁆ = (n i : K) • (p i : M)) :
    Finset.univ.val.map n = t.highestWeights K M := by
  classical
  ext k
  rw [count_highestWeights, ← Module.End.finrank_eigenspace_restrict t.toEnd_h_mem_ker_toEnd_e,
    p.finrank_eigenspace_eq_card (a := fun i ↦ (n i : K)) fun i ↦ Subtype.ext (hp i),
    Multiset.count_map, ← Finset.filter_val, Finset.card_val, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [Nat.cast_inj, eq_comm]

variable (K M) in
/-- **Homogeneous basis of the kernel of the raising operator.** The kernel of `e` has a basis of
eigenvectors of `h`, and their eigenvalues are natural numbers. -/
theorem exists_basis_ker_toEnd_e (t : IsSl2Triple h e f) :
    ∃ (p : Basis (Fin (finrank K (LinearMap.ker (toEnd K L M e)))) K
        (LinearMap.ker (toEnd K L M e)))
      (n : Fin (finrank K (LinearMap.ker (toEnd K L M e))) → ℕ),
      ∀ i, ⁅h, (p i : M)⁆ = (n i : K) • (p i : M) := by
  set V := LinearMap.ker (toEnd K L M e)
  let g : Module.End K V := (toEnd K L M h).restrict t.toEnd_h_mem_ker_toEnd_e
  have htop : ⨆ μ : K, g.eigenspace μ = ⊤ := by
    refine eq_top_iff.2 ((Submodule.map_le_map_iff_of_injective V.injective_subtype _ _).1 ?_)
    rw [Submodule.map_subtype_top, Submodule.map_iSup]
    refine t.ker_toEnd_e_eq_iSup_inf_eigenspace.le.trans (iSup_le fun n ↦ ?_)
    rw [Submodule.inf_genEigenspace _ _ t.toEnd_h_mem_ker_toEnd_e]
    exact le_iSup (fun μ : K ↦ (g.eigenspace μ).map V.subtype) (n : K)
  obtain ⟨p, d, hp⟩ := Module.End.exists_basis_apply_eq_smul htop
  have hp' (i) : ⁅h, (p i : M)⁆ = d i • (p i : M) := congrArg Subtype.val (hp i)
  have hd (i) : ∃ n : ℕ, d i = n :=
    HasPrimitiveVectorWith.exists_nat (t := t) ⟨by simpa using p.ne_zero i, hp' i, (p i).property⟩
  choose n hn using hd
  exact ⟨p, n, fun i ↦ by rw [hp', hn]⟩

/-- There are `dim ker e` highest weights, counted with multiplicity. -/
@[simp]
theorem card_highestWeights (t : IsSl2Triple h e f) :
    (t.highestWeights K M).card = finrank K (LinearMap.ker (toEnd K L M e)) := by
  obtain ⟨p, n, hp⟩ := t.exists_basis_ker_toEnd_e K M
  rw [← t.map_univ_eq_highestWeights p hp, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]

end IsSl2Triple

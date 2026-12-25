/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NonSimplyLaced

/-!
# Folding the odd type-A chain by reversal

Number the nodes of the chain of type `A₂ₙ₊₁` by `0, …, 2n` and let `σ` reverse it. The simple
orbits are the pairs `{i, 2n - i}` for `i < n` and the fixed middle node `n`. Unlike the reversal
of `A₂ₙ`, a node is never adjacent to its mirror image, so every simple orbit is pairwise
orthogonal: these are the hypotheses of J. R. Stembridge's orthogonal fold and of his fixed Weyl
group theorem. In the normalization of the simply laced system the pair sums have squared length
`4` and the middle root has squared length `2`.

On fixed weights each folded simple coroot evaluates as the original simple coroot of either node
of its orbit, with no factor two. Numbering the folded simple roots `αᵢ + α₂ₙ₋ᵢ` for `i < n`,
followed by the middle root `αₙ`, gives the Cartan matrix of type `Bₙ₊₁`, the middle root being the
short one. The only entry that is not an entry of `A₂ₙ₊₁` comes from the two edges joining the
pair `{n - 1, n + 1}` to the middle node: `⟨α_{n-1} + α_{n+1}, αₙ^∨⟩ = -2`, while
`⟨αₙ, (α_{n-1} + α_{n+1})^∨⟩ = ⟨αₙ, α_{n-1}^∨⟩ = -1`. For `A₃` this is the fold to `B₂` with
off-diagonal entries `-2` and `-1`, and in general the fold has `2 (n + 1)²` distinct orbit sums.

The Cartan and counting theorems apply to any realization, in particular the general fold
`RootPairing.orbitSumRealization` over a linearly ordered field. The count uses the pinned type-B
datum via `RootPairing.Base.indexEquivOfCartanMatrixEq`.

## Main results

* `RootPairing.Base.pairing_eq_zero_of_mem_orbitIndices_of_oddTypeA`: the simple orbits are
  orthogonal.
* `RootPairing.OrbitSumRealization.coroot'_oddTypeASupportEquiv`: the folded simple coroots.
* `RootPairing.OrbitSumRealization.cartanMatrix_oddTypeASupportEquiv`,
  `RootPairing.OrbitSumRealization.hasCartanType_B_of_oddTypeA`: the fold has type `Bₙ₊₁`.
* `RootPairing.OrbitSumRealization.natCard_foldedIndices_of_oddTypeA`: there are `2 (n + 1)²`
  distinct orbit sums.

## References

* J. R. Stembridge, *Folding by Automorphisms* (2008), condition (1) and equations (2)–(3), p. 1.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VI, Plates I and II, for the numbering.
-/

public section

open Finset TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  {b : P.Base} {σ : P.Aut} {n : ℕ} {e : Fin (2 * n + 1) ≃ b.support}
  (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev)

section Simple

variable [Finite ι]

include hrev in
private theorem orbitIndices_simple_rev [DecidableEq ι] (i : Fin (2 * n + 1)) :
    P.orbitIndices σ (e i) = {(e i : ι), (e i.rev : ι)} := by
  rw [orbitIndices_eq_pair (by rw [hrev, hrev, Fin.rev_rev]), hrev]

include hrev in
/-- A simple orbit of the reversal of `A₂ₙ₊₁` has two members, except the fixed middle node. -/
theorem Base.card_orbitIndices_of_oddTypeA (i : Fin (2 * n + 1)) :
    #(P.orbitIndices σ (e i)) = if i.val = n then 1 else 2 := by
  classical
  rw [orbitIndices_simple_rev hrev]
  split
  next h =>
    rw [(Fin.rev_eq_self_iff_eq_mid i).mpr (Fin.ext h), pair_eq_singleton, card_singleton]
  next h =>
    refine card_pair fun h' ↦ h ?_
    have := congrArg Fin.val (e.injective (Subtype.ext h'))
    rw [Fin.val_rev] at this
    omega

variable [P.IsCrystallographic]
  (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A (2 * n + 1) i j)

omit [Finite ι] in
include he in
private theorem pairingIn_simple (i j : Fin (2 * n + 1)) :
    P.pairingIn ℤ (e i) (e j) = CartanMatrix.A (2 * n + 1) i j := by
  rw [← he, Base.cartanMatrix, Base.cartanMatrixIn_def]

include hrev he in
/-- Under reversal of the chain of type `A₂ₙ₊₁`, distinct simple roots in one orbit are
orthogonal: a node and its mirror image are never adjacent. This is Stembridge's condition (1),
in the form taken by the orthogonal fold and the fixed Weyl group theorem. -/
theorem Base.pairing_eq_zero_of_mem_orbitIndices_of_oddTypeA :
    ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0 := by
  classical
  intro i hi j hj hij
  obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
  obtain rfl : (e k : ι) = i := congrArg Subtype.val hk
  rw [orbitIndices_simple_rev hrev, mem_insert, mem_singleton] at hj
  obtain rfl : j = e k.rev := hj.resolve_left hij.symm
  have hk : k.val ≠ 2 * n - k.val := fun h ↦ hij (by rw [show k.rev = k from Fin.ext (by
    rw [Fin.val_rev]; omega)])
  rw [← P.algebraMap_pairingIn ℤ, pairingIn_simple he]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | omega | simp

include hrev he in
private theorem pairwise_isOrthogonal_simple (i : Fin (2 * n + 1)) :
    (P.orbitIndices σ (e i) : Set ι).Pairwise P.IsOrthogonal :=
  P.pairwise_isOrthogonal_orbitIndices_of_mem_support b σ
    (Base.pairing_eq_zero_of_mem_orbitIndices_of_oddTypeA hrev he) (e i).property

include hrev he in
/-- In the normalization of the simply laced system, the sum of a pair of mirror nodes has
squared length `4`, and the middle root has squared length `2`. -/
theorem Base.simplyLacedForm_apply_orbitSum_self_of_oddTypeA [IsDomain R] [CharZero R]
    [P.IsReduced] [P.IsRootSystem] (hsl : b.cartanMatrix.IsSimplyLaced) (i : Fin (2 * n + 1)) :
    (b.simplyLacedForm hsl).form (P.orbitSum σ (e i)) (P.orbitSum σ (e i)) =
      if i.val = n then 2 else 4 := by
  rw [P.simplyLacedForm_apply_orbitSum_of_mem_fixedSubmodule b σ hsl
    (P.orbitSum_mem_fixedSubmodule σ _), P.coroot'_orbitSum_self_of_pairwise σ
    (pairwise_isOrthogonal_simple hrev he i), Base.card_orbitIndices_of_oddTypeA hrev]
  split <;> norm_num

end Simple

namespace OrbitSumRealization

variable [Finite ι] (F : P.OrbitSumRealization b σ)

/-- The simple roots of the fold under reversal of the chain of type `A₂ₙ₊₁`, numbered by the
nodes `0, …, n` of the original chain. Node `i < n` stands for the pair consisting of it and its
mirror image, and node `n` for the middle node alone. -/
noncomputable def oddTypeASupportEquiv : Fin (n + 1) ≃ F.base.support :=
  Equiv.ofBijective (fun i : Fin (n + 1) ↦
    ⟨_, F.orbitSum_mem_support_base (e (i.castLE (by omega))).property⟩) (by
    constructor
    · intro i j hij
      classical
      have h := (b.orbitSum_eq_orbitSum_iff_of_mem_support
        (Base.indexEquiv_mem_support_of_rev hrev)
        (e (i.castLE (by omega))).property (e (j.castLE (by omega))).property).mp
        (congrArg Subtype.val (congrArg Subtype.val hij))
      rw [orbitIndices_simple_rev hrev] at h
      simp only [mem_insert, mem_singleton, Subtype.coe_inj, e.injective.eq_iff, Fin.ext_iff,
        Fin.val_rev, Fin.val_castLE] at h
      omega
    · intro u
      obtain ⟨j, hj, hju⟩ := F.mem_support_base_iff.mp u.property
      obtain ⟨k, hk⟩ := e.surjective ⟨j, hj⟩
      have hku : P.orbitSum σ (e k) = (u.val : M) := by rw [hk]; exact hju
      by_cases hkn : k.val ≤ n
      · exact ⟨⟨k, by omega⟩, Subtype.ext (Subtype.ext hku)⟩
      · refine ⟨⟨k.rev, by rw [Fin.val_rev]; omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        rw [← hku, ← orbitSum_indexEquiv (i := (e k : ι)), hrev]
        simp only [Fin.castLE_mk, Fin.eta])

@[simp]
theorem coe_oddTypeASupportEquiv (i : Fin (n + 1)) :
    (F.oddTypeASupportEquiv hrev i : P.foldedIndices σ) =
      ⟨P.orbitSum σ (e (i.castLE (by omega))), P.orbitSum_mem_foldedIndices σ _⟩ := (rfl)

variable [P.IsCrystallographic]
  (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A (2 * n + 1) i j)

variable [IsDomain R] [CharZero R]

include he in
/-- On fixed weights the folded simple coroot at node `i` evaluates as the original simple coroot
at node `i`, or equivalently at its mirror image. Unlike the reversal of `A₂ₙ`, no factor two
occurs, not even at the middle node. -/
theorem coroot'_oddTypeASupportEquiv (i : Fin (n + 1)) (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot' (F.oddTypeASupportEquiv hrev i) x =
      P.coroot' (e (i.castLE (by omega))) (x : M) := by
  rw [coe_oddTypeASupportEquiv]
  exact F.coroot'_orbitSum_of_pairwise (pairwise_isOrthogonal_simple hrev he _) x

include he in
/-- The folded Cartan matrix, numbered from the outside of the chain to the middle node, with root
rows and coroot columns, is the Cartan matrix of type `Bₙ₊₁`. -/
theorem cartanMatrix_oddTypeASupportEquiv (i j : Fin (n + 1)) :
    F.base.cartanMatrix (F.oddTypeASupportEquiv hrev i) (F.oddTypeASupportEquiv hrev j) =
      CartanMatrix.B (n + 1) i j := by
  classical
  rw [Base.cartanMatrix, Base.cartanMatrixIn_def, coe_oddTypeASupportEquiv,
    coe_oddTypeASupportEquiv, F.pairingIn_orbitSum_of_pairwise _
      (pairwise_isOrthogonal_simple hrev he _), orbitIndices_simple_rev hrev]
  set a : Fin (2 * n + 1) := i.castLE (by omega) with ha
  by_cases hmid : a.rev = a
  · rw [hmid, pair_eq_singleton, sum_singleton, pairingIn_simple he]
    have hi : i.val = n := by
      have := congrArg Fin.val hmid
      rw [Fin.val_rev, ha, Fin.val_castLE] at this
      omega
    simp only [CartanMatrix.A, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, ha, Fin.val_castLE]
    split_ifs <;> omega
  · rw [sum_pair fun h ↦ hmid (e.injective (Subtype.ext h)).symm, pairingIn_simple he,
      pairingIn_simple he]
    have hi : i.val ≠ n := fun h ↦ hmid (Fin.ext (by rw [Fin.val_rev, ha, Fin.val_castLE]; omega))
    simp only [CartanMatrix.A, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, ha, Fin.val_castLE,
      Fin.val_rev]
    split_ifs <;> omega

include he hrev in
/-- Reversal of the chain of type `A₂ₙ₊₁` folds to type `Bₙ₊₁` in the distinct-sum normalization.
For `n = 0` this is the trivial fold of `A₁`, whose matrix is that of `B₁` by
`CartanMatrix.B_one`. -/
theorem hasCartanType_B_of_oddTypeA :
    HasCartanType F.pairing F.base (.B (n + 1)) := by
  let f := F.oddTypeASupportEquiv hrev
  refine (hasCartanType_iff _ _).mpr ⟨f.symm, fun i j ↦ ?_⟩
  have h := F.cartanMatrix_oddTypeASupportEquiv hrev he (f.symm i) (f.symm j)
  rw [f.apply_symm_apply, f.apply_symm_apply] at h
  rw [DynkinType.cartanMatrix_B]
  exact h

include F he hrev in
/-- There are `2 (n + 1)²` distinct orbit sums; for `A₃` these are the eight roots of `B₂`. -/
theorem natCard_foldedIndices_of_oddTypeA :
    Nat.card (P.foldedIndices σ) = 2 * (n + 1) ^ 2 := by
  obtain ⟨f, hf⟩ := (F.hasCartanType_B_of_oddTypeA hrev he).exists_supportEquiv_cartanMatrix_eq
    (DynkinType.hasCartanType_typeBSimplyConnectedRootDatum (n + 1))
  rw [Nat.card_congr (F.base.indexEquivOfCartanMatrixEq
    (DynkinType.typeBSimplyConnectedBase (n + 1)) f hf), Nat.card_fin]

end OrbitSumRealization

end RootPairing

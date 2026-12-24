/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic

/-!
# Folding `D₄` by triality

Number the simple roots of a root system of type `D₄` as in `CartanMatrix.D 4`, so that `2` is the
central node and `0`, `1`, `3` are the outer nodes, and let `σ` be an automorphism acting on them
by triality `TauCeti.trialityPermD4`, which fixes the central node and cycles the outer ones. There
are two simple orbits: the central root `α₂`, fixed by `σ`, and the three outer roots, whose
distinct sum is `α₀ + α₁ + α₃`. Both orbits are orthogonal, so each folded simple coroot evaluates
on a fixed weight as the original coroot of any member of its orbit, without the factor two of
the even type-`A` reversal.

The folded Cartan matrix, with root rows and coroot columns, has off-diagonal entries `-1` and
`-3`: the outer sum pairs to `-3` with the central coroot, one `-1` for each outer root, while
the central root pairs to `-1` with the coroot of a single outer root. In the order (central,
outer) this is the Bourbaki-numbered matrix of type `G₂`, with the short root first, so the fold
has Cartan type `G₂` (`RootPairing.OrbitSumRealization.hasCartanType_G2_of_triality`) and twelve
distinct orbit sums (`RootPairing.OrbitSumRealization.natCard_foldedIndices_of_triality`).

All statements apply to any orbit-sum realization, in particular to the general fold
`RootPairing.orbitSumRealization` over a linearly ordered field. The inverse triality is triality
in the numbering obtained by exchanging the outer nodes `0` and `1`, which preserves
`CartanMatrix.D 4`.

## References

* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, equations (2)–(3), p. 1.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plates IV and IX.
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  {b : P.Base} {σ : P.Aut} {e : Fin 4 ≃ b.support}
  (htri : ∀ i, σ.indexEquiv (e i) = e (trialityPermD4 i))

/-! ### The two simple orbits -/

include htri

/-- The root orbit of the central node under triality is the node itself. -/
theorem orbitIndices_center_of_triality : P.orbitIndices σ (e 2) = {(e 2 : ι)} :=
  orbitIndices_eq_singleton_iff.mpr (by rw [htri, trialityPermD4_apply_two])

/-- The central simple root is its own orbit sum under triality. -/
theorem orbitSum_center_of_triality : P.orbitSum σ (e 2) = P.root (e 2) :=
  orbitSum_eq_root_of_indexEquiv_eq (by rw [htri, trialityPermD4_apply_two])

/-- The root orbit of an outer node under triality consists of the three outer nodes. -/
theorem orbitIndices_outer_of_triality [DecidableEq ι] :
    P.orbitIndices σ (e 0) = {(e 0 : ι), (e 3 : ι), (e 1 : ι)} := by
  rw [orbitIndices_eq_triple (by simp [htri]), htri, htri]
  simp

/-- The distinct orbit sum of the outer simple roots under triality. -/
theorem orbitSum_outer_of_triality :
    P.orbitSum σ (e 0) = P.root (e 0) + P.root (e 3) + P.root (e 1) := by
  rw [orbitSum_eq_add_add (by simp [htri]) (by simp [htri]), htri, htri]
  simp

/-- The three outer simple roots have the same orbit sum under triality. -/
theorem orbitSum_eq_orbitSum_outer_of_triality {i : Fin 4} (hi : i ≠ 2) :
    P.orbitSum σ (e i) = P.orbitSum σ (e 0) := by
  have h₃ : P.orbitSum σ (e 3) = P.orbitSum σ (e 0) := by
    rw [← trialityPermD4_apply_zero, ← htri, orbitSum_indexEquiv]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rw [← h₃, ← trialityPermD4_apply_three, ← htri, orbitSum_indexEquiv]
  | 2, h => exact absurd rfl h
  | 3, _ => exact h₃

/-- The central orbit is trivially pairwise orthogonal. -/
private theorem pairwise_isOrthogonal_center :
    (P.orbitIndices σ (e 2) : Set ι).Pairwise P.IsOrthogonal := by
  rw [orbitIndices_center_of_triality htri, Finset.coe_singleton]
  exact Set.pairwise_singleton _ _

section Cartan

variable [P.IsCrystallographic] (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.D 4 i j)

omit [Finite ι] htri in
include he in
private theorem pairing_of_cartanMatrix_D4 (i j : Fin 4) :
    P.pairing (e i) (e j) = algebraMap ℤ R (CartanMatrix.D 4 i j) := by
  rw [← he, Base.cartanMatrix, Base.algebraMap_cartanMatrixIn_apply]

include he in
/-- The outer orbit is pairwise orthogonal. -/
private theorem pairwise_isOrthogonal_outer :
    (P.orbitIndices σ (e 0) : Set ι).Pairwise P.IsOrthogonal := by
  classical
  refine P.pairwise_isOrthogonal_orbitIndices_of_pairing_eq_zero σ fun j hj hne ↦ ?_
  rw [orbitIndices_outer_of_triality htri] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact absurd rfl hne
  all_goals rw [pairing_of_cartanMatrix_D4 he]; simp [CartanMatrix.D]

end Cartan

/-! ### Simple roots of the fold -/

namespace OrbitSumRealization

variable (F : P.OrbitSumRealization b σ)

/-- The simple roots of the fold of `D₄` by triality, numbered as for `G₂` in Bourbaki: `0` is the
fixed central root and `1` is the sum of the three outer roots. -/
noncomputable def trialitySupportEquiv : Fin 2 ≃ F.base.support :=
  Equiv.ofBijective (fun k ↦ ⟨_, F.orbitSum_mem_support_base (![e 2, e 0] k).property⟩) (by
    have hσ := Base.indexEquiv_mem_support_of_apply_eq htri
    constructor
    · intro k l hkl
      classical
      have h := (b.orbitSum_eq_orbitSum_iff_of_mem_support hσ (![e 2, e 0] k).property
        (![e 2, e 0] l).property).mp (congrArg Subtype.val (congrArg Subtype.val hkl))
      fin_cases k <;> fin_cases l
      · rfl
      · simp [orbitIndices_center_of_triality htri] at h
      · simp [orbitIndices_outer_of_triality htri] at h
      · rfl
    · intro u
      obtain ⟨j, hj, hju⟩ := F.mem_support_base_iff.mp u.property
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      have hiu : P.orbitSum σ (e i) = (u.val : M) := by rw [hi]; exact hju
      by_cases h2 : i = 2
      · subst h2
        exact ⟨0, Subtype.ext (Subtype.ext hiu)⟩
      · rw [orbitSum_eq_orbitSum_outer_of_triality htri h2] at hiu
        exact ⟨1, Subtype.ext (Subtype.ext hiu)⟩)

/-- The folded simple root `0` is the orbit sum of the central node. -/
@[simp]
theorem coe_trialitySupportEquiv_zero :
    (F.trialitySupportEquiv htri 0 : P.foldedIndices σ) =
      ⟨P.orbitSum σ (e 2), P.orbitSum_mem_foldedIndices σ _⟩ := (rfl)

/-- The folded simple root `1` is the orbit sum of an outer node. -/
@[simp]
theorem coe_trialitySupportEquiv_one :
    (F.trialitySupportEquiv htri 1 : P.foldedIndices σ) =
      ⟨P.orbitSum σ (e 0), P.orbitSum_mem_foldedIndices σ _⟩ := (rfl)

/-- The central folded simple root is the central original simple root. -/
theorem coe_coe_trialitySupportEquiv_zero :
    ((F.trialitySupportEquiv htri 0 : P.foldedIndices σ) : M) = P.root (e 2) := by
  rw [coe_trialitySupportEquiv_zero]
  exact orbitSum_center_of_triality htri

/-- The outer folded simple root is the sum of the three outer original simple roots. -/
theorem coe_coe_trialitySupportEquiv_one :
    ((F.trialitySupportEquiv htri 1 : P.foldedIndices σ) : M) =
      P.root (e 0) + P.root (e 3) + P.root (e 1) := by
  rw [coe_trialitySupportEquiv_one]
  exact orbitSum_outer_of_triality htri

/-! ### Simple coroots and the Cartan matrix -/

variable [IsDomain R] [CharZero R]

/-- The central folded simple coroot evaluates on a fixed weight as the central original coroot. -/
theorem coroot'_trialitySupportEquiv_zero (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot' (F.trialitySupportEquiv htri 0) x = P.coroot' (e 2) (x : M) :=
  F.coroot'_orbitSum_of_pairwise (pairwise_isOrthogonal_center htri) x

variable [P.IsCrystallographic] (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.D 4 i j)

include he in
/-- The outer folded simple coroot evaluates on a fixed weight as the coroot of any outer node. -/
theorem coroot'_trialitySupportEquiv_one (x : LinearMap.fixedSubmodule σ.weightMap) :
    F.pairing.coroot' (F.trialitySupportEquiv htri 1) x = P.coroot' (e 0) (x : M) :=
  F.coroot'_orbitSum_of_pairwise (pairwise_isOrthogonal_outer htri he) x

include he in
/-- The folded Cartan matrix in the order (central, outer), with root rows and coroot columns, is
the Bourbaki-numbered Cartan matrix `!![2, -1; -3, 2]` of type `G₂`. -/
theorem cartanMatrix_trialitySupportEquiv (k l : Fin 2) :
    F.base.cartanMatrix (F.trialitySupportEquiv htri k) (F.trialitySupportEquiv htri l) =
      DynkinType.G2.cartanMatrix k l := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  rw [Base.cartanMatrix, Base.algebraMap_cartanMatrixIn_apply, ← root_coroot'_eq_pairing,
    DynkinType.cartanMatrix_G2, Matrix.transpose_apply]
  fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, coroot'_trialitySupportEquiv_zero,
      F.coroot'_trialitySupportEquiv_one htri he] <;>
    simp only [F.coe_root, coe_coe_trialitySupportEquiv_zero, coe_coe_trialitySupportEquiv_one,
      map_add, root_coroot'_eq_pairing, pairing_of_cartanMatrix_D4 he] <;>
    (try simp only [← map_add]) <;>
    exact congrArg _ (by decide)

include he in
/-- **Triality on `D₄` folds to `G₂`** in the distinct-sum normalization. -/
theorem hasCartanType_G2_of_triality : HasCartanType F.pairing F.base .G2 := by
  let f := F.trialitySupportEquiv htri
  refine (hasCartanType_iff _ _).mpr ⟨f.symm, fun i j ↦ ?_⟩
  have h := F.cartanMatrix_trialitySupportEquiv htri he (f.symm i) (f.symm j)
  rwa [f.apply_symm_apply, f.apply_symm_apply] at h

include F he in
/-- There are twelve distinct orbit sums under triality on `D₄`, as many as roots of `G₂`. -/
theorem natCard_foldedIndices_of_triality : Nat.card (P.foldedIndices σ) = 12 := by
  obtain ⟨f, hf⟩ := (F.hasCartanType_G2_of_triality htri he).exists_supportEquiv_cartanMatrix_eq
    DynkinType.hasCartanType_g2SimplyConnectedRootDatum
  rw [Nat.card_congr (F.base.indexEquivOfCartanMatrixEq DynkinType.g2SimplyConnectedBase f hf),
    Nat.card_fin]

end OrbitSumRealization

end RootPairing

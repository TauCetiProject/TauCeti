/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Realization

/-!
# Folding a chain by reversal

Number the simple roots of `b` by `d : Fin m ≃ b.support` and let `σ` act on them by `Fin.rev`.
Then the simple orbit of node `i` is the pair `{i, m - 1 - i}`, and the simple roots of an
orbit-sum realization of `σ` are numbered by the first `k` nodes of the chain whenever
`m ≤ 2 * k ≤ m + 1`: by the first half for even `m`, and by the first half and the middle node for
odd `m`. The two type-A folds `Folding/EvenTypeA.lean` and `Folding/OddTypeA.lean` specialize this.

## Main results

* `RootPairing.Base.orbitIndices_eq_pair_of_rev`: the simple orbits are mirror pairs.
* `RootPairing.OrbitSumRealization.revSupportEquiv`: the simple roots of the fold are numbered by
  the first `k` nodes of the chain.
-/

public section

open Finset

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]
  {b : P.Base} {σ : P.Aut} {m : ℕ} {d : Fin m ≃ b.support}
  (hrev : ∀ i, σ.indexEquiv (d i) = d i.rev)

include hrev in
/-- Under reversal of a numbering of the simple roots, the simple orbit of node `i` consists of
`i` and its mirror image. -/
theorem Base.orbitIndices_eq_pair_of_rev [DecidableEq ι] (i : Fin m) :
    P.orbitIndices σ (d i) = {(d i : ι), (d i.rev : ι)} := by
  rw [orbitIndices_eq_pair (by rw [hrev, hrev, Fin.rev_rev]), hrev]

namespace OrbitSumRealization

variable (F : P.OrbitSumRealization b σ)

/-- The simple roots of the fold under reversal of a chain of length `m`, numbered by the first
`k` nodes of the chain, where `m ≤ 2 * k ≤ m + 1`. Node `i` stands for the orbit of `i` and its
mirror image. -/
noncomputable def revSupportEquiv (k : ℕ) (hk : m ≤ 2 * k) (hk' : 2 * k ≤ m + 1) :
    Fin k ≃ F.base.support :=
  Equiv.ofBijective (fun i : Fin k ↦
    ⟨_, F.orbitSum_mem_support_base (d (i.castLE (by omega))).property⟩) (by
    constructor
    · intro i j hij
      classical
      have h := (b.orbitSum_eq_orbitSum_iff_of_mem_support
        (Base.indexEquiv_mem_support_of_rev hrev)
        (d (i.castLE (by omega))).property (d (j.castLE (by omega))).property).mp
        (congrArg Subtype.val (congrArg Subtype.val hij))
      rw [Base.orbitIndices_eq_pair_of_rev hrev] at h
      simp only [mem_insert, mem_singleton, Subtype.coe_inj, d.injective.eq_iff, Fin.ext_iff,
        Fin.val_rev, Fin.val_castLE] at h
      omega
    · intro u
      obtain ⟨j, hj, hju⟩ := F.mem_support_base_iff.mp u.property
      obtain ⟨l, hl⟩ := d.surjective ⟨j, hj⟩
      have hlu : P.orbitSum σ (d l) = (u.val : M) := by rw [hl]; exact hju
      by_cases hlk : l.val < k
      · exact ⟨⟨l, hlk⟩, Subtype.ext (Subtype.ext hlu)⟩
      · refine ⟨⟨l.rev, by rw [Fin.val_rev]; omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        rw [← hlu, ← orbitSum_indexEquiv (i := (d l : ι)), hrev]
        simp only [Fin.castLE_mk, Fin.eta])

@[simp]
theorem coe_revSupportEquiv (k : ℕ) (hk : m ≤ 2 * k) (hk' : 2 * k ≤ m + 1) (i : Fin k) :
    (F.revSupportEquiv hrev k hk hk' i : P.foldedIndices σ) =
      ⟨P.orbitSum σ (d (i.castLE (by omega))), P.orbitSum_mem_foldedIndices σ _⟩ := (rfl)

end OrbitSumRealization

end RootPairing

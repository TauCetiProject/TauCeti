/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Multiplicity
public import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Opposition
public import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Uniqueness
public import TauCeti.Algebra.Lie.Weights.Eigenspace
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Candidate
import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction

/-!
# The characteristic of a zero-inclusive `sl₂` triple

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically
closed field `K` of characteristic zero, let `H` be a Cartan subalgebra and `b` a base of its root
system. Call `x : H` *dominant* when every simple root takes a natural-number value at `x`.

The neutral element `h` of a zero-inclusive `sl₂` triple `(h, e, f)` is `Int(L)`-conjugate to
exactly one dominant element of `H` (`TauCeti.IsSl2TripleOrZero.existsUnique_dominant_mem_orbit`).
For the zero triple it is `0`; otherwise it is the dominant neutral element of
`RootPairing.Base.dominantNeutralElements`. The simple roots take the values `0`, `1` or `2` at it
(`TauCeti.IsSl2TripleOrZero.root_apply_eq_zero_or_eq_one_or_eq_two`), and these values, numbered
by the nodes of the Dynkin type `t` of `b`, form the **characteristic** of the triple.

The characteristic is a candidate characteristic of `t` in the sense of
`TauCeti.DynkinType.candidateCharacteristics`
(`TauCeti.IsSl2TripleOrZero.mem_candidateCharacteristics`). It is fixed by the opposition
involution of `t`, because the dominant element is fixed by the opposition involution of `b`
(`TauCeti.IsSl2TripleOrZero.root_opposition_apply`) and a numbering of the simple roots compatible
with the Cartan matrices carries one involution to the other
(`TauCeti.DynkinType.opposition_apply_of_cartanMatrix_eq`). Its adjoint root profile is the
function of eigenspace dimensions of `ad x`
(`RootPairing.Base.finrank_ad_eigenspace_eq_adjointRootProfile`), which decreases in steps of two
away from degree zero, since the difference of the dimensions in degrees `n` and `n + 2` is the
multiplicity of the standard `sl₂`-module `V(n)` in `L`
(`TauCeti.IsSl2TripleOrZero.isotypicMultiplicity_add_finrank_eigenspace`).

Together, the characteristic of a zero-inclusive triple is the only candidate characteristic read
off an `Int(L)`-conjugate of its neutral element in `H`
(`TauCeti.IsSl2TripleOrZero.existsUnique_mem_candidateCharacteristics`). In the
exceptional types the adjoint root profile is injective on the candidate characteristics (for
instance `TauCeti.DynkinType.adjointRootProfile_E8_injOn_candidateCharacteristics`), so there the
characteristic of a triple is determined by its adjoint root profile.

## Main results

* `TauCeti.IsSl2TripleOrZero.existsUnique_dominant_mem_orbit`: the neutral element of a
  zero-inclusive triple is conjugate under `Int(L)` to exactly one dominant element of `H`.
* `TauCeti.IsSl2TripleOrZero.mem_candidateCharacteristics`: the labels of a dominant neutral
  element form a candidate characteristic.
* `TauCeti.IsSl2TripleOrZero.existsUnique_mem_candidateCharacteristics`: exactly one candidate
  characteristic is read off an `Int(L)`-conjugate in `H` of the neutral element of a
  zero-inclusive triple.

## References

* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  LMS Journal of Computation and Mathematics 11 (2008), §2.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §3.5.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, proof of Lemma 10.9.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieModule Module
open TauCeti.SymmetricAlgebra

namespace TauCeti.IsSl2TripleOrZero

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (rootSystem H).Base)

/-- The simple root values of a dominant neutral element, as labels in `Fin 3`. -/
private theorem exists_fin_three_root_apply_eq {x : H} {e f : L}
    (T : IsSl2TripleOrZero (x : L) e f)
    (hx : ∀ j ∈ b.support, ∃ n : ℕ, (j : Weight K H L) x = n) (i : b.support) :
    ∃ a : Fin 3, ((i : H.root) : Weight K H L) x = ((a : ℕ) : K) := by
  rcases T.root_apply_eq_zero_or_eq_one_or_eq_two hx i.property with h | h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨2, by simpa using h⟩

/-- **The characteristic of a dominant neutral element is a candidate characteristic.** Let `σ`
number the simple roots of `b` so that the Cartan matrix is the Bourbaki-numbered one of the
Dynkin type `t`. If the neutral element `x` of a zero-inclusive triple lies in `H` and the simple
root numbered `i` takes the value `a i ∈ {0, 1, 2}` at `x`, then `a` is fixed by the opposition
involution of `t`, and the adjoint root profile `D` of `a` satisfies `D (m + 2) ≤ D m` for every
`m ≥ 0`. -/
theorem mem_candidateCharacteristics {x : H} {e f : L} (T : IsSl2TripleOrZero (x : L) e f)
    {t : DynkinType} (ht : t.Valid) (σ : b.support ≃ Fin t.rank)
    (hσ : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (σ i) (σ j)) {a : Fin t.rank → Fin 3}
    (ha : ∀ i : b.support, ((i : H.root) : Weight K H L) x = ((a (σ i) : ℕ) : K)) :
    a ∈ t.candidateCharacteristics ht := by
  have hx : ∀ j ∈ b.support, ∃ n : ℕ, (j : Weight K H L) x = n :=
    fun j hj ↦ ⟨_, ha ⟨j, hj⟩⟩
  rw [DynkinType.mem_candidateCharacteristics_iff]
  refine ⟨fun i ↦ ?_, fun m hm ↦ ?_⟩
  · -- opposition: the labels of `x` are constant on the orbits of the opposition of `b`
    obtain ⟨j, rfl⟩ := σ.surjective i
    have hj := T.root_opposition_apply b hx j
    rw [← coe_oppositionPerm, ha, ha, Nat.cast_inj] at hj
    rw [t.opposition_apply_of_cartanMatrix_eq ht b σ hσ, Fin.ext hj]
  · -- the profile is the function of eigenspace dimensions of `ad x`
    have hprof (k : ℤ) : finrank K ((ad K L (x : L)).eigenspace (k : K)) =
        t.adjointRootProfile ht (fun i ↦ (a i : ℤ)) k :=
      b.finrank_ad_eigenspace_eq_adjointRootProfile ht σ hσ x _
        (fun i ↦ by simpa using ha i) k
    lift m to ℕ using hm with n
    rw [← hprof, ← hprof, ad_eq_toEnd]
    -- the difference of the dimensions in degrees `n` and `n + 2` is a multiplicity
    have hmult := T.isotypicMultiplicity_add_finrank_eigenspace (K := K) (M := L) n
    have h2 : (((n : ℤ) + 2 : ℤ) : K) = (n : K) + 2 := by norm_num
    rw [h2, Int.cast_natCast]
    exact le_of_add_le_right hmult.le

variable [LieAlgebra ℚ L]

/-- **The dominant conjugate of a neutral element.** The neutral element of a zero-inclusive
`sl₂` triple is conjugate under `Int(L)` to exactly one element of `H` at which every simple
root of `b` takes a natural-number value. -/
theorem existsUnique_dominant_mem_orbit {h e f : L} (T : IsSl2TripleOrZero h e f) :
    ∃! x : H, (∀ i ∈ b.support, ∃ n : ℕ, (i : Weight K H L) x = n) ∧
      (x : L) ∈ MulAction.orbit (intLieAlgebra K L) h := by
  obtain ⟨x, hx, hxo⟩ : ∃ x : H, (∀ i ∈ b.support, ∃ n : ℕ, (i : Weight K H L) x = n) ∧
      (x : L) ∈ MulAction.orbit (intLieAlgebra K L) h := by
    by_cases h0 : h = 0
    · exact ⟨0, fun _ _ ↦ ⟨0, by simp⟩, ⟨1, by simp [h0]⟩⟩
    · obtain ⟨g, hg, x, hx, hgx, -⟩ :=
        IsSl2Triple.exists_mem_intLieAlgebra_smul_mem_dominantNeutralElements_of_isAlgClosed b
          (T.isSl2Triple h0)
      exact ⟨x, ((b.mem_dominantNeutralElements_iff x).mp hx).2, ⟨⟨g, hg⟩, hgx⟩⟩
  refine ⟨x, ⟨hx, hxo⟩, fun y ⟨hy, hyo⟩ ↦ ?_⟩
  -- two dominant conjugates are conjugate to each other, hence equal
  rw [← MulAction.orbit_eq_iff.mpr hxo] at hyo
  obtain ⟨⟨g, hg⟩, hgy⟩ := hyo
  exact (b.eq_of_forall_mem_lieInvariants_lift_eval_eq_of_dominant hx hy
    fun _ hp ↦ hgy ▸ (lift_eval_smul_of_mem_intLieAlgebra hg hp (x : L)).symm).symm

/-- **The characteristic of a zero-inclusive triple.** Let `σ` number the simple roots of `b` so
that the Cartan matrix is the Bourbaki-numbered one of the Dynkin type `t`. For every
zero-inclusive `sl₂` triple `(h, e, f)` there is exactly one candidate characteristic `a` of `t`,
a labelling of the nodes of `t` by `0`, `1`, `2`, such that some `Int(L)`-conjugate of `h` in `H`
takes the value `a (σ i)` at every simple root `i`. -/
theorem existsUnique_mem_candidateCharacteristics {h e f : L} (T : IsSl2TripleOrZero h e f)
    {t : DynkinType} (ht : t.Valid) (σ : b.support ≃ Fin t.rank)
    (hσ : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (σ i) (σ j)) :
    ∃! a : Fin t.rank → Fin 3, a ∈ t.candidateCharacteristics ht ∧
      ∃ x : H, (x : L) ∈ MulAction.orbit (intLieAlgebra K L) h ∧
        ∀ i : b.support, ((i : H.root) : Weight K H L) x = ((a (σ i) : ℕ) : K) := by
  obtain ⟨x, ⟨hx, hxo⟩, huniq⟩ := T.existsUnique_dominant_mem_orbit b
  -- the conjugate of the triple with neutral element `x`
  obtain ⟨⟨g, hg⟩, hgx⟩ := hxo
  have Tx : IsSl2TripleOrZero (x : L) (g • e) (g • f) := hgx ▸ T.smul_of_mem_intLieAlgebra hg
  choose c hc using Tx.exists_fin_three_root_apply_eq b hx
  have ha (i : b.support) : ((i : H.root) : Weight K H L) x = (((c ∘ σ.symm) (σ i) : ℕ) : K) := by
    simp [hc]
  refine ⟨c ∘ σ.symm, ⟨Tx.mem_candidateCharacteristics b ht σ hσ ha, x, ⟨⟨g, hg⟩, hgx⟩, ha⟩,
    fun a ha' ↦ ?_⟩
  obtain ⟨-, y, hyo, hy⟩ := ha'
  -- a second labelling is read off a dominant conjugate, which is `x`
  obtain rfl := huniq y ⟨fun j hj ↦ ⟨_, hy ⟨j, hj⟩⟩, hyo⟩
  funext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  have hj := (hy j).symm.trans (ha j)
  exact Fin.ext (Nat.cast_injective hj)

end TauCeti.IsSl2TripleOrZero

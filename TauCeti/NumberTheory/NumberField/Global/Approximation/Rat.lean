/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Defs.Basic
public import TauCeti.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak

/-!
# Weak approximation over `ℚ` in `p`-adic and real coordinates

This file specializes `TauCeti.GlobalNumberFields.denseRange_algebraMap_embedding_of_isReal` to
`ℚ`, identifying the completion of `ℚ` at each finite place with `ℚ_[p]` and the real place with
`ℝ`.

## Main results

* `TauCeti.GlobalNumberFields.denseRange_ratCast_padic_and_real`: the diagonal image of `ℚ` is
  dense in `(∀ p : S, ℚ_[p]) × ℝ` for every finite set `S` of rational primes.
* `TauCeti.GlobalNumberFields.exists_rat_mem_padic_and_real`: given nonempty open sets `U p ⊆ ℚ_[p]`
  for `p ∈ S` and a nonempty open set `V ⊆ ℝ`, there exists `s : ℚ` lying in all of them.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

/-- **Weak approximation over `ℚ` in `p`-adic and real coordinates.** For any finite set `S` of
rational primes, the diagonal image of `ℚ` is dense in `(∀ p : S, ℚ_[p.val]) × ℝ`. -/
theorem denseRange_ratCast_padic_and_real (S : Finset Nat.Primes) :
    DenseRange fun s : ℚ ↦ ((fun p : S ↦ (s : ℚ_[p.val])), (s : ℝ)) := by
  let emb : Nat.Primes ↪ HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.toEmbedding
  let Sf : Finset (HeightOneSpectrum (𝓞 ℚ)) := S.map emb
  let w₀ : {w : InfinitePlace ℚ // w.IsReal} := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  let T : Finset {w : InfinitePlace ℚ // w.IsReal} := {w₀}
  let ψ₁ : (∀ v : Sf, v.val.adicCompletion ℚ) ≃ₜ ∀ p : S, ℚ_[p.val] :=
    (Homeomorph.piCongrLeft (Y := fun v : Sf ↦ v.val.adicCompletion ℚ)
        (Finset.equivMap emb S)).symm.trans
      (Homeomorph.piCongrRight fun p : S ↦
        (Homeomorph.ofClass (Padic.adicCompletionEquiv (𝓞 ℚ) p.val)).symm)
  let ψ : (∀ v : Sf, v.val.adicCompletion ℚ) × (T → ℝ) ≃ₜ (∀ p : S, ℚ_[p.val]) × ℝ :=
    ψ₁.prodCongr (Homeomorph.funUnique T ℝ)
  have h := ψ.surjective.denseRange.comp
    (denseRange_algebraMap_embedding_of_isReal Sf T) ψ.continuous
  convert h using 1
  funext s
  refine Prod.ext (funext fun p ↦ ?_) (by simp [ψ, eq_ratCast])
  symm
  calc
    (ψ (fun v : Sf ↦ algebraMap ℚ (v.val.adicCompletion ℚ) s,
          fun w : T ↦ InfinitePlace.embedding_of_isReal w.val.property s)).1 p
        = (ψ₁ (fun v : Sf ↦ algebraMap ℚ (v.val.adicCompletion ℚ) s)) p := by
            dsimp only [ψ]
            rw [Homeomorph.coe_prodCongr, Prod.map_apply]
    _ = (Homeomorph.ofClass (Padic.adicCompletionEquiv (𝓞 ℚ) p.val)).symm
          (algebraMap ℚ
            (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p.val).adicCompletion ℚ) s) := by
          -- `Finset.equivMap emb S p` has underlying place `primesEquiv.symm p.val` by defeq.
          simp only [ψ₁, Homeomorph.trans_apply, Homeomorph.piCongrLeft_symm_apply]
          rfl
    _ = (s : ℚ_[p.val]) :=
          eq_ratCast
            ((RingEquiv.ofClass (Padic.adicCompletionEquiv (𝓞 ℚ) p.val)).symm.toRingHom.comp
              (algebraMap ℚ _)) s

/-- Given finitely many rational primes `S`, nonempty open subsets `U p ⊆ ℚ_[p]` for `p ∈ S`,
and a nonempty open subset `V ⊆ ℝ`, there exists `s : ℚ` lying in every `U p` and in `V`. -/
theorem exists_rat_mem_padic_and_real (S : Finset Nat.Primes)
    (U : ∀ p : S, Set ℚ_[p.val]) (V : Set ℝ)
    (hUopen : ∀ p : S, IsOpen (U p)) (hUne : ∀ p : S, (U p).Nonempty)
    (hVopen : IsOpen V) (hVne : V.Nonempty) :
    ∃ s : ℚ, (∀ p : S, (s : ℚ_[p.val]) ∈ U p) ∧ (s : ℝ) ∈ V := by
  have hWopen : IsOpen ((Set.univ.pi U) ×ˢ V) :=
    (isOpen_set_pi Set.finite_univ fun p _ ↦ hUopen p).prod hVopen
  have hWne : ((Set.univ.pi U) ×ˢ V).Nonempty :=
    (Set.univ_pi_nonempty_iff.mpr hUne).prod hVne
  obtain ⟨-, hs, ⟨s, rfl⟩⟩ :=
    (denseRange_ratCast_padic_and_real S).inter_open_nonempty _ hWopen hWne
  exact ⟨s, fun p ↦ hs.1 p (Set.mem_univ p), hs.2⟩

end TauCeti.GlobalNumberFields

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

-- `Padic.adicCompletionEquiv` is stated for `HeightOneSpectrum.instAlgebraAdicCompletion`,
-- whereas elaboration on `v.adicCompletion ℚ` can find `DivisionRing.toRatAlgebra`; we pin the
-- instance inside this helper so callers never have to do so.
private noncomputable def adicCompletionEquivPadic (p : Nat.Primes) :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ ≃+* ℚ_[p] :=
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ _
  (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv

private theorem continuous_adicCompletionEquivPadic (p : Nat.Primes) :
    Continuous (adicCompletionEquivPadic p) :=
  let _ : Algebra ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ _
  (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.continuous

private theorem adicCompletionEquivPadic_algebraMap (p : Nat.Primes) (s : ℚ) :
    adicCompletionEquivPadic p (algebraMap ℚ _ s) = s :=
  eq_ratCast ((adicCompletionEquivPadic p).toRingHom.comp (algebraMap ℚ _)) s

/-- **Weak approximation over `ℚ` in `p`-adic and real coordinates.** For any finite set `S` of
rational primes, the diagonal image of `ℚ` is dense in `(∀ p : S, ℚ_[p]) × ℝ`. -/
theorem denseRange_ratCast_padic_and_real (S : Finset Nat.Primes) :
    DenseRange fun s : ℚ ↦ ((fun p : S ↦ (s : ℚ_[p.val])), (s : ℝ)) := by
  let emb : Nat.Primes ↪ HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.toEmbedding
  let Sf : Finset (HeightOneSpectrum (𝓞 ℚ)) := S.map emb
  let T : Finset {w : InfinitePlace ℚ // w.IsReal} :=
    {⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩}
  let ψ : (∀ v : Sf, v.val.adicCompletion ℚ) × (T → ℝ) → (∀ p : S, ℚ_[p.val]) × ℝ :=
    fun x ↦
      (fun p ↦ adicCompletionEquivPadic p.val
          (x.1 ⟨emb p.val, Finset.mem_map_of_mem emb p.property⟩),
        x.2 ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Finset.mem_singleton_self _⟩)
  have hψc : Continuous ψ := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun p ↦ ?_
      have h1 : Continuous (adicCompletionEquivPadic p.val) :=
        continuous_adicCompletionEquivPadic p.val
      have h2 : Continuous fun x : (∀ v : Sf, v.val.adicCompletion ℚ) × (T → ℝ) ↦
          x.1 ⟨emb p.val, Finset.mem_map_of_mem emb p.property⟩ :=
        (continuous_apply (⟨emb p.val, Finset.mem_map_of_mem emb p.property⟩ : Sf)).comp
          continuous_fst
      exact h1.comp h2
    · exact (continuous_apply _).comp continuous_snd
  have hψs : Function.Surjective ψ := fun ⟨g, r⟩ ↦ by
    classical
    refine ⟨(fun v ↦ if h : ∃ p : S, emb p.val = v.val then
        h.choose_spec ▸ (adicCompletionEquivPadic h.choose.val).symm (g h.choose)
      else 0, fun _ ↦ r), Prod.ext (funext fun p ↦ ?_) rfl⟩
    have hex : ∃ q : S, emb q.val = emb p.val := ⟨p, rfl⟩
    dsimp only [ψ]
    rw [dite_eq_left hex]
    have heq_rec : ∀ (q : S) (h : emb q.val = emb p.val),
        adicCompletionEquivPadic p.val (h ▸ (adicCompletionEquivPadic q.val).symm (g q)) =
          g p := by
      intro q h
      have : q = p := Subtype.ext (emb.injective h)
      subst this
      exact (adicCompletionEquivPadic q.val).apply_symm_apply (g q)
    exact heq_rec hex.choose hex.choose_spec
  have h := hψs.denseRange.comp (denseRange_algebraMap_embedding_of_isReal Sf T) hψc
  convert h using 1
  funext s
  exact Prod.ext (funext fun p ↦ (adicCompletionEquivPadic_algebraMap p.val s).symm)
    (eq_ratCast _ s).symm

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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Vanishing of the Möbius function below a proper upper bound of the atoms

Let `L` be a locally finite join-semilattice and `s ≤ t` in `L`. The atoms of the interval
`[s, t]` are the `a` with `s ⋖ a ≤ t`. If some `u` with `s ≤ u < t` lies above each of them, then
`μ(s, t) = 0`. Equivalently, if `μ(s, t) ≠ 0`, then each `u ≥ s` above all atoms of `[s, t]` lies
above `t`, so `t` is the join of the atoms of `[s, t]` (or `t = s` when there are none).

This is the interval version of P. Hall's theorem
`TauCeti.exists_finset_isAtom_sup_eq_of_mu_ne_zero`, which is stated for `μ(⊥, x)`: the
interval `[s, t]` is a join-semilattice with bottom element `s`, and its Möbius function is the
restriction of that of `L` (`IncidenceAlgebra.mu_subtype`).

In a linear order the only atom of `[s, t]` is the cover of `s`, so `μ(s, t) = 0` as soon as the
interval has an element strictly between `s` and `t`.

## Main statements

* `IncidenceAlgebra.le_of_mu_ne_zero_of_forall_covBy_le`: if `μ(s, t) ≠ 0`, `s ≤ u` and each `a`
  with `s ⋖ a ≤ t` lies below `u`, then `t ≤ u`.
* `IncidenceAlgebra.mu_eq_zero_of_forall_covBy_le`: if `s ≤ u < t` and each `a` with
  `s ⋖ a ≤ t` lies below `u`, then `μ(s, t) = 0`.
* `IncidenceAlgebra.mu_eq_zero_of_lt_of_lt`: in a linear order, `s < x < t` gives `μ(s, t) = 0`.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge
  University Press, 2012, Cor. 3.9.5.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {𝕜 L : Type*} [AddCommGroup 𝕜] [One 𝕜]

section SemilatticeSup

variable [SemilatticeSup L] [LocallyFiniteOrder L] [DecidableEq L]

/-- If the Möbius value `μ(s, t)` is nonzero, then each `u ≥ s` that lies above every atom of the
interval `[s, t]` (each `a` with `s ⋖ a ≤ t`) also lies above `t`. -/
theorem le_of_mu_ne_zero_of_forall_covBy_le {s u t : L} (h : mu 𝕜 s t ≠ 0) (hsu : s ≤ u)
    (hu : ∀ a, s ⋖ a → a ≤ t → a ≤ u) : t ≤ u := by
  classical
  have hst : s ≤ t := by
    by_contra hst
    exact h (apply_eq_zero_of_not_le hst _)
  have : Fact (s ≤ t) := ⟨hst⟩
  -- Apply P. Hall's theorem to the top element `t` of the interval `[s, t]`, with bottom `s`.
  have h' : mu 𝕜 (⊥ : Set.Icc s t) ⊤ ≠ 0 := by
    rwa [mu_subtype, Set.Icc.coe_bot, Set.Icc.coe_top]
  obtain ⟨A, hA, hAt⟩ := TauCeti.exists_finset_isAtom_sup_eq_of_mu_ne_zero h'
  -- An atom of `[s, t]` covers `s` in `L`, so it lies below `u`.
  have hord : (Set.range (OrderEmbedding.subtype (· ∈ Set.Icc s t))).OrdConnected := by
    simpa only [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      Set.ordConnected_Icc
  have hle : ∀ a ∈ A, ((id a : Set.Icc s t) : L) ≤ u := fun a ha =>
    hu a ((Set.OrdConnected.apply_covBy_apply_iff _ hord).2 (bot_covBy_iff.2 (hA a ha)))
      a.property.2
  have hsup : ((A.sup id : Set.Icc s t) : L) ≤ u :=
    Finset.sup_induction (p := fun x : Set.Icc s t => (x : L) ≤ u)
      (by rwa [Set.Icc.coe_bot]) (fun x hx y hy => by rw [Set.Icc.coe_sup]; exact sup_le hx hy)
      hle
  rwa [hAt, Set.Icc.coe_top] at hsup

/-- *Vanishing of the Möbius function*: if some `u` with `s ≤ u < t` lies above every atom of the
interval `[s, t]` (each `a` with `s ⋖ a ≤ t`), that is, if `t` is not the join of the atoms of
`[s, t]`, then `μ(s, t) = 0`. -/
theorem mu_eq_zero_of_forall_covBy_le {s u t : L} (hsu : s ≤ u) (hut : u < t)
    (hu : ∀ a, s ⋖ a → a ≤ t → a ≤ u) : mu 𝕜 s t = 0 := by
  by_contra h
  exact hut.not_ge (le_of_mu_ne_zero_of_forall_covBy_le h hsu hu)

end SemilatticeSup

/-- In a locally finite linear order, the Möbius value `μ(s, t)` vanishes when some `x` lies
strictly between `s` and `t`. -/
theorem mu_eq_zero_of_lt_of_lt [LinearOrder L] [LocallyFiniteOrder L] {s x t : L} (hsx : s < x)
    (hxt : x < t) : mu 𝕜 s t = 0 :=
  -- The only atom `a` of `[s, t]` lies below `x`, since `x < a` contradicts `s ⋖ a`.
  mu_eq_zero_of_forall_covBy_le hsx.le hxt fun _ hsa _ => not_lt.1 fun hxa => hsa.2 hsx hxa

end IncidenceAlgebra

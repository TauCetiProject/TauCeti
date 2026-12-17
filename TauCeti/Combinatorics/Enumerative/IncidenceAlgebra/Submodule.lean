/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Semimodular
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.Dual.Hyperplane
import TauCeti.Order.Interval.Finset.Basic

/-!
# The Möbius function of the lattice of subspaces

Let `K` be a field with `q` elements. In the lattice of subspaces of a `K`-vector space, an
interval `[W, W']` with `W' / W` of dimension `m` has Möbius value
`μ(W, W') = (-1) ^ m * q ^ (m choose 2)`; this is the `q`-analogue of the Möbius function
`(-1) ^ m` of a boolean algebra.

The interval `[W, W']` is order-isomorphic to the lattice of subspaces of `W' / W`, so it suffices
to compute `μ(0, V)` in `Submodule K V` for `V` of dimension `m`. The lattice of subspaces is
modular, so the coatom recurrence `IncidenceAlgebra.mu_eq_neg_sum_filter_covBy` applies with the
atom `K ∙ v` for a nonzero `v`: `μ(0, V)` is minus the sum of `μ(0, t)` over the hyperplanes `t`
missing `v`. Each such `t` has dimension `m - 1`, and `[0, t]` is the lattice of subspaces of `t`
(`Submodule.mu_bot_eq_mu_bot_top`), which gives an induction on `m`. The hyperplanes missing `v`
are the kernels of the linear forms `f` with `f v = 1`, a coset of a subspace of dimension
`m - 1` of the dual space; there are `q ^ (m - 1)` of them (`Submodule.natCard_isCoatom_notMem`,
in `TauCeti.LinearAlgebra.Dual.Hyperplane`).

The statements only ask for a locally finite order on the lattice in question. Such an order
forces the dimension to be finite, and over an infinite field it exists only in dimension at most
`1`, where the formula holds with `q = Nat.card K = 0`.

## Main results

* `Submodule.mu_bot_eq_mu_bot_top`: `μ(0, t)` in `Submodule R M` is `μ(0, t)` in `Submodule R t`.
* `Submodule.mu_bot_top`: `μ(0, V) = (-1) ^ m * q ^ (m choose 2)` for `V` of dimension `m`.
* `TauCeti.mu_Icc_submodule`: in the interval `[W, W']`, with `m` the dimension of `W' / W`,
  `μ(W, W') = (-1) ^ m * q ^ (m choose 2)`.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, Example 3.10.2.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368.
-/

public section

open Finset IncidenceAlgebra Module

namespace Submodule

section Semiring

variable {𝕜 R M : Type*} [AddCommGroup 𝕜] [One 𝕜] [Semiring R] [AddCommMonoid M] [Module R M]
  [LocallyFiniteOrder (Submodule R M)] [DecidableEq (Submodule R M)]

/-- The interval `[0, t]` of the lattice of submodules of `M` is the lattice of submodules of `t`,
so the Möbius value `μ(0, t)` computed in `Submodule R M` is the Möbius value `μ(0, t)` computed
in `Submodule R t`. -/
theorem mu_bot_eq_mu_bot_top (t : Submodule R M) [LocallyFiniteOrder (Submodule R t)]
    [DecidableEq (Submodule R t)] : mu 𝕜 (⊥ : Submodule R M) t = mu 𝕜 (⊥ : Submodule R t) ⊤ := by
  let f := MapSubtype.orderEmbedding t
  have hrange : Set.range f = Set.Iic t := by
    ext x
    refine ⟨?_, fun hx => ⟨comap t.subtype x, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      exact map_subtype_le t y
    · simpa [f, map_comap_subtype] using hx
  rw [← f.mu_map (hrange ▸ Set.ordConnected_Iic)]
  simp [f]

end Semiring

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Möbius function of the lattice of subspaces of a vector space `V` of finite dimension `m`
over a field with `q` elements: `μ(0, V) = (-1) ^ m * q ^ (m choose 2)`. A locally finite order on
`Submodule K V` exists only when `V` is finite-dimensional, so no such hypothesis is needed. -/
theorem mu_bot_top {𝕜 : Type*} [Ring 𝕜] [LocallyFiniteOrder (Submodule K V)]
    [DecidableEq (Submodule K V)] :
    mu 𝕜 (⊥ : Submodule K V) ⊤ =
      (-1) ^ finrank K V * (Nat.card K : 𝕜) ^ (finrank K V).choose 2 := by
  -- `V` is finite-dimensional, since its subspaces form a finite, hence well-founded, lattice.
  have : Finite (Submodule K V) := Finite.of_locallyFiniteOrder_of_boundedOrder
  have : FiniteDimensional K V := IsNoetherian.iff_fg.1 (isNoetherian_iff.2 inferInstance)
  induction hm : finrank K V generalizing V with
  | zero =>
    have : (⊤ : Submodule K V) = ⊥ := finrank_eq_zero.1 (by rwa [finrank_top])
    simp [this]
  | succ n ih =>
    classical
    have : Nontrivial V := nontrivial_of_finrank_eq_succ hm
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hbot : (⊥ : Submodule K V) ⋖ K ∙ v := by
      simpa using covBy_span_singleton_sup (s := ⊥) (show v ∉ (⊥ : Submodule K V) by simpa)
    rw [mu_eq_neg_sum_filter_covBy hbot le_top]
    -- Each hyperplane `t` missing `v` has dimension `n`, and `[0, t]` is the lattice of
    -- subspaces of `t`, so `μ(0, t)` is given by induction.
    have hterm : ∀ t ∈ {t ∈ Icc (⊥ : Submodule K V) ⊤ | t ⋖ ⊤ ∧ ¬(K ∙ v) ≤ t},
        mu 𝕜 ⊥ t = (-1) ^ n * (Nat.card K : 𝕜) ^ n.choose 2 := by
      intro t ht
      obtain ⟨-, htop, hvt⟩ := by simpa only [mem_filter, mem_Icc] using ht
      rw [span_singleton_le_iff_mem] at hvt
      have hrank : finrank K t = n := by
        have := finrank_add_eq_of_isCompl
          (isCompl_span_singleton_of_isCoatom_of_notMem (covBy_top_iff.1 htop) hvt)
        rw [finrank_span_singleton hv] at this
        omega
      have : Finite (Submodule K t) :=
        Finite.of_injective _ (MapSubtype.orderEmbedding t).injective
      let : LocallyFiniteOrder (Submodule K t) := .ofFiniteIcc fun _ _ => Set.toFinite _
      rw [mu_bot_eq_mu_bot_top, ih ‹_› inferInstance hrank]
    have hcard : #{t ∈ Icc (⊥ : Submodule K V) ⊤ | t ⋖ ⊤ ∧ ¬(K ∙ v) ≤ t} = Nat.card K ^ n := by
      rw [← Nat.card_eq_finsetCard, show n = finrank K V - 1 by omega,
        ← natCard_isCoatom_notMem hv]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun t => by
        simp [covBy_top_iff, span_singleton_le_iff_mem])
    rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul, Nat.choose_succ_succ',
      Nat.choose_one_right]
    -- The remaining identity only involves integers.
    exact_mod_cast congrArg (Int.cast : ℤ → 𝕜) (show -((Nat.card K : ℤ) ^ n * ((-1) ^ n *
      (Nat.card K : ℤ) ^ n.choose 2)) = (-1) ^ (n + 1) * (Nat.card K : ℤ) ^ (n + n.choose 2) by
        ring)

end Submodule

namespace TauCeti

/-- The Möbius function of an interval `[W, W']` of subspaces, with `W' / W` of finite dimension
`m` over a field with `q` elements: `μ(W, W') = (-1) ^ m * q ^ (m choose 2)`. The interval is a
poset in its own right; a locally finite order on it exists only when `W' / W` is
finite-dimensional, so no such hypothesis is needed. -/
theorem mu_Icc_submodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W W' : Submodule K V} (h : W ≤ W')
    [LocallyFiniteOrder (Set.Icc W W')] [DecidableEq (Set.Icc W W')] :
    mu ℤ (⟨W, le_rfl, h⟩ : Set.Icc W W') ⟨W', h, le_rfl⟩ =
      (-1) ^ Module.finrank K (W' ⧸ W.submoduleOf W') *
        (Nat.card K : ℤ) ^ (Module.finrank K (W' ⧸ W.submoduleOf W')).choose 2 := by
  classical
  set p := W.submoduleOf W'
  -- The correspondence `q ↦ mkQ⁻¹(q) ⊆ W'` identifies the subspaces of `W' / p` with `[W, W']`.
  have hW : p.map W'.subtype = W := by
    rw [Submodule.map_subtype_submoduleOf, inf_eq_left.2 h]
  have hmem (q : Submodule K (W' ⧸ p)) : (q.comap p.mkQ).map W'.subtype ∈ Set.Icc W W' :=
    ⟨hW ▸ Submodule.map_mono (Submodule.le_comap_mkQ p q), Submodule.map_subtype_le _ _⟩
  let f : Submodule K (W' ⧸ p) ↪o Set.Icc W W' :=
    OrderEmbedding.ofMapLEIff (fun q => ⟨_, hmem q⟩) fun q q' => by
      rw [Subtype.mk_le_mk, Submodule.map_le_map_iff_of_injective W'.injective_subtype,
        Submodule.comap_le_comap_iff_of_surjective p.mkQ_surjective]
  have hf (q : Submodule K (W' ⧸ p)) : (f q).val = (q.comap p.mkQ).map W'.subtype := by
    simp [f]
  have hsurj : Function.Surjective f := fun X => by
    refine ⟨(X.val.comap W'.subtype).map p.mkQ, Subtype.ext ?_⟩
    have hp : p ≤ X.val.comap W'.subtype := fun x hx =>
      Submodule.mem_comap.2 (X.property.1 (Submodule.mem_submoduleOf.1 hx))
    rw [hf, Submodule.comap_map_mkQ, sup_eq_right.2 hp, Submodule.map_comap_subtype,
      inf_eq_right.2 X.property.2]
  have hbot : f ⊥ = ⟨W, le_rfl, h⟩ := Subtype.ext <| by
    rw [hf, Submodule.comap_bot, Submodule.ker_mkQ, hW]
  have htop : f ⊤ = ⟨W', h, le_rfl⟩ := Subtype.ext <| by
    rw [hf, Submodule.comap_top, Submodule.map_top, Submodule.range_subtype]
  -- The subspaces of `W' / p` form a finite lattice, since `[W, W']` is finite.
  have : Fact (W ≤ W') := ⟨h⟩
  have : Finite (Set.Icc W W') := Finite.of_locallyFiniteOrder_of_boundedOrder
  have : Finite (Submodule K (W' ⧸ p)) := Finite.of_injective f f.injective
  let : LocallyFiniteOrder (Submodule K (W' ⧸ p)) := .ofFiniteIcc fun _ _ => Set.toFinite _
  rw [← hbot, ← htop, f.mu_map (by rw [hsurj.range_eq]; exact Set.ordConnected_univ),
    Submodule.mu_bot_top]

end TauCeti

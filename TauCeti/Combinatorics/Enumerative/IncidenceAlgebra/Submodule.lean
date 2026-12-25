/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Semimodular
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.Order.Interval.Finset.Basic

/-!
# The Möbius function of the lattice of subspaces

Let `K` be a field with `q` elements. In the lattice of subspaces of a `K`-vector space, an
interval `[W, W']` with `W' / W` of dimension `m` has Möbius value
`μ(W, W') = (-1) ^ m * q ^ (m choose 2)`; this is the `q`-analogue of the Möbius function
`(-1) ^ m` of a boolean algebra.

The interval `[W, W']` is order-isomorphic to the lattice of subspaces of `W' / W`
(`Submodule.iccOrderIsoQuotientOfMapEq`), so it suffices to compute `μ(0, V)` in `Submodule K V`
for `V` of dimension `m`. The lattice of subspaces is modular, so the coatom recurrence
`IncidenceAlgebra.mu_eq_neg_sum_filter_covBy` applies with the atom `K ∙ v` for a nonzero `v`:
`μ(0, V)` is minus the sum of `μ(0, t)` over the hyperplanes `t` missing `v`. Each such `t` has
dimension `m - 1`, and `[0, t]` is the lattice of subspaces of `t` (`Submodule.mapIic`, giving
`Submodule.mu_bot_eq_mu_bot_top`), which gives an induction on `m`. The hyperplanes missing `v`
are exactly the complements of the line `K ∙ v`, and there are `q ^ (m - 1)` of them
(`Submodule.natCard_isCompl`).

The statements only ask for a locally finite order on the lattice in question, and for finitely many
subspaces where they sum over all of them. A locally finite order forces the dimension to be
finite, and over an infinite field it exists only in dimension at most `1`, where the formulas hold
with `q = Nat.card K = 0`.

## Main results

* `Submodule.mu_bot_eq_mu_bot_top`: `μ(0, t)` in `Submodule R M` is `μ(0, t)` in `Submodule R t`.
* `Submodule.mu_bot_top`: `μ(0, V) = (-1) ^ m * q ^ (m choose 2)` for `V` of dimension `m`.
* `TauCeti.mu_Icc_submodule`: in the interval `[W, W']`, with `m` the dimension of `W' / W`,
  `μ(W, W') = (-1) ^ m * q ^ (m choose 2)`.
* `Submodule.mu_of_le`: `μ(W, W') = (-1) ^ m * q ^ (m choose 2)` in `Submodule K V`, for `W ≤ W'`
  whose dimensions differ by `m`; `Submodule.mu_bot` and `Submodule.mu_top` are the cases `W = 0`
  and `W' = V`.
* `Submodule.sum_mu_top_mul_apply_finrank`: grouped by dimension, the sum `∑_W μ(W, V) g(dim W)`
  over the subspaces of `V` is `∑_{k ≤ n} [n k]_q (-1) ^ (n - k) q ^ ((n - k) choose 2) g(k)`, with
  `n` the dimension of `V`.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, Examples 3.10.2 and 3.10.3.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368.
-/

public section

open Finset IncidenceAlgebra Module TauCeti

namespace Submodule

section Semiring

variable {𝕜 R M : Type*} [AddCommGroup 𝕜] [One 𝕜] [Semiring R] [AddCommMonoid M] [Module R M]
  [LocallyFiniteOrder (Submodule R M)] [DecidableEq (Submodule R M)]

/-- The interval `[0, t]` of the lattice of submodules of `M` is the lattice of submodules of `t`,
so the Möbius value `μ(0, t)` computed in `Submodule R M` is the Möbius value `μ(0, t)` computed
in `Submodule R t`. -/
theorem mu_bot_eq_mu_bot_top (t : Submodule R M) [LocallyFiniteOrder (Submodule R t)]
    [DecidableEq (Submodule R t)] : mu 𝕜 (⊥ : Submodule R M) t = mu 𝕜 (⊥ : Submodule R t) ⊤ :=
  (OrderIso.mu_eq_mu_of_Icc (𝕜 := 𝕜) ((Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans
    (OrderIso.Set.univ.trans ((mapIic t).trans (Set.orderIsoOfEq _ _ Set.Icc_bot.symm))))).symm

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
      have hcpl := (isCoatom_and_notMem_iff_isCompl_span_singleton hv t).1
        ⟨covBy_top_iff.1 htop, by rwa [← span_singleton_le_iff_mem]⟩
      have hrank : finrank K t = n := by
        have := finrank_add_eq_of_isCompl hcpl
        rw [finrank_span_singleton hv] at this
        omega
      have : Finite (Submodule K t) :=
        Finite.of_injective _ (MapSubtype.orderEmbedding t).injective
      let : LocallyFiniteOrder (Submodule K t) := .ofFiniteIcc fun _ _ => Set.toFinite _
      rw [mu_bot_eq_mu_bot_top, ih ‹_› inferInstance hrank]
    have hcard : #{t ∈ Icc (⊥ : Submodule K V) ⊤ | t ⋖ ⊤ ∧ ¬(K ∙ v) ≤ t} = Nat.card K ^ n := by
      rw [← Nat.card_eq_finsetCard]
      have hcompl : Nat.card {t : Submodule K V //
          t ∈ {t ∈ Icc (⊥ : Submodule K V) ⊤ | t ⋖ ⊤ ∧ ¬(K ∙ v) ≤ t}} =
          Nat.card {t : Submodule K V // IsCompl (K ∙ v) t} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun t => by
          simp only [mem_filter, mem_Icc, bot_le, le_top, and_self, true_and, covBy_top_iff,
            span_singleton_le_iff_mem, isCoatom_and_notMem_iff_isCompl_span_singleton hv])
      rw [hcompl, natCard_isCompl, finrank_span_singleton hv, one_mul,
        show n = finrank K V - 1 by omega]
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
theorem mu_Icc_submodule {K V 𝕜 : Type*} [Field K] [AddCommGroup V] [Module K V] [Ring 𝕜]
    {W W' : Submodule K V} (h : W ≤ W')
    [LocallyFiniteOrder (Set.Icc W W')] [DecidableEq (Set.Icc W W')] :
    mu 𝕜 (⟨W, le_rfl, h⟩ : Set.Icc W W') ⟨W', h, le_rfl⟩ =
      (-1) ^ Module.finrank K (W' ⧸ W.submoduleOf W') *
        (Nat.card K : 𝕜) ^ (Module.finrank K (W' ⧸ W.submoduleOf W')).choose 2 := by
  classical
  -- The correspondence theorem identifies `[W, W']` with the subspaces of `W' / W`.
  let e := Submodule.iccOrderIsoQuotientOfMapEq (W.submoduleOf W')
    (by rw [Submodule.map_subtype_submoduleOf, inf_eq_left.2 h])
  -- The subspaces of `W' / W` form a finite lattice, since `[W, W']` is finite.
  have : Fact (W ≤ W') := ⟨h⟩
  have : Finite (Set.Icc W W') := Finite.of_locallyFiniteOrder_of_boundedOrder
  have : Finite (Submodule K (W' ⧸ W.submoduleOf W')) := Finite.of_equiv _ e.toEquiv
  let : LocallyFiniteOrder (Submodule K (W' ⧸ W.submoduleOf W')) :=
    .ofFiniteIcc fun _ _ => Set.toFinite _
  have hbot : (⊥ : Set.Icc W W') = ⟨W, le_rfl, h⟩ := Subtype.ext (Set.Icc.coe_bot _ _)
  have htop : (⊤ : Set.Icc W W') = ⟨W', h, le_rfl⟩ := Subtype.ext (Set.Icc.coe_top _ _)
  rw [← Submodule.mu_bot_top, ← e.map_bot, ← e.map_top, e.mu_map, hbot, htop]

end TauCeti

namespace Submodule

variable {K V 𝕜 : Type*} [Field K] [AddCommGroup V] [Module K V] [Ring 𝕜]
  [LocallyFiniteOrder (Submodule K V)] [DecidableEq (Submodule K V)]

/-- **The Möbius function of the lattice of subspaces** of a vector space over a field with `q`
elements: for subspaces `W ≤ W'` whose dimensions differ by `m`,
`μ(W, W') = (-1) ^ m * q ^ (m choose 2)`. This is `TauCeti.mu_Icc_submodule` with the Möbius
function of the whole lattice. -/
theorem mu_of_le {W W' : Submodule K V} (h : W ≤ W') :
    mu 𝕜 W W' = (-1) ^ (finrank K W' - finrank K W) *
      (Nat.card K : 𝕜) ^ (finrank K W' - finrank K W).choose 2 := by
  classical
  have : Finite (Submodule K V) := Finite.of_locallyFiniteOrder_of_boundedOrder
  have : FiniteDimensional K V := IsNoetherian.iff_fg.1 (isNoetherian_iff.2 inferInstance)
  have h' := mu_Icc_submodule (𝕜 := 𝕜) h
  rwa [mu_subtype, finrank_quotient, (submoduleOfEquivOfLe h).finrank_eq] at h'

/-- For a subspace `W` of dimension `m`, `μ(0, W) = (-1) ^ m * q ^ (m choose 2)`. -/
theorem mu_bot (W : Submodule K V) :
    mu 𝕜 ⊥ W = (-1) ^ finrank K W * (Nat.card K : 𝕜) ^ (finrank K W).choose 2 := by
  simpa using mu_of_le (𝕜 := 𝕜) (bot_le (a := W))

/-- For a subspace `W` of codimension `m` in `V`, `μ(W, V) = (-1) ^ m * q ^ (m choose 2)`. -/
theorem mu_top (W : Submodule K V) :
    mu 𝕜 W ⊤ = (-1) ^ (finrank K V - finrank K W) *
      (Nat.card K : 𝕜) ^ (finrank K V - finrank K W).choose 2 := by
  simpa using mu_of_le (𝕜 := 𝕜) (le_top (a := W))

/-- For a function `g` of the dimension, the sum of `μ(W, V) g(dim W)` over the subspaces `W` of a
vector space `V` of dimension `n` over a field with `q` elements is
`∑_{k ≤ n} [n k]_q (-1) ^ (n - k) q ^ ((n - k) choose 2) g(k)`. By Möbius inversion this is the
value at `V` of the function on subspaces whose sum over the subspaces of each `W` is
`g(dim W)`. -/
theorem sum_mu_top_mul_apply_finrank [Fintype (Submodule K V)] (g : ℕ → 𝕜) :
    ∑ W : Submodule K V, mu 𝕜 W ⊤ * g (finrank K W) =
      ∑ k ∈ range (finrank K V + 1), gaussianBinomial (Nat.card K : 𝕜) (finrank K V) k *
        (-1) ^ (finrank K V - k) * (Nat.card K : 𝕜) ^ (finrank K V - k).choose 2 * g k := by
  simp_rw [mu_top, mul_assoc]
  exact sum_submodule_apply_finrank_eq_sum_mul fun k ↦ (-1) ^ (finrank K V - k) *
    ((Nat.card K : 𝕜) ^ (finrank K V - k).choose 2 * g k)

end Submodule

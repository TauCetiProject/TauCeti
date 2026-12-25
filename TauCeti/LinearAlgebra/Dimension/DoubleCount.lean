/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.AlgebraTower

/-!
# A double-counting rank identity over a free ring extension

This file records a double-counting identity that divides a rank relation over a base ring `R`
down to the top ring `O` of a free extension `R → O`.

* `TauCeti.card_nsmul_sum_eq_card_nsmul_sum_of_bijective` is the underlying combinatorial fact,
  stated for arbitrary finite index types `Φ_O`, `Φ_E`, a multiplicative carrier `G` and any
  additive commutative monoid `N`: if `u : G → Φ_O` and `v : G → Φ_E` have `φ ↦ u (g * s φ)` and
  `σ ↦ v (r σ * g)` bijective for every `g`, and `K (u g) = J (v g)` for every `g`, then
  `card Φ_E • ∑ φ, K φ = card Φ_O • ∑ σ, J σ`.
* `TauCeti.finrank_eq_add_sum_countP_of_bijective` applies it, with `N := ℕ` through
  `Multiset.countP`, to turn an `R`-rank relation into an `O`-rank relation, dividing out the
  common factor `finrank R O = card Φ_O`.

## Provenance

`TauCeti.finrank_eq_add_sum_countP_of_bijective` is adapted from
`New.Selmer.finrank_crysCocycles_eq_add_neg_jumps` in
`grh/src/New/Congruences/LocalLoss/CrystallineCocycles.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from the extension `ℤ_ℓ → O` and the
crystalline cocycle module to an arbitrary free extension `R → O` of commutative rings and free
`O`-modules, and re-proved against current Mathlib/Tau Ceti APIs.
-/

public section

namespace TauCeti

/-- **Double counting over a shared carrier.** Let `Φ_O`, `Φ_E` be finite index types, `G` a type
with a multiplication, and `N` an additive commutative monoid. Given `u : G → Φ_O`, `v : G → Φ_E`,
`s : Φ_O → G`, `r : Φ_E → G` such that `φ ↦ u (g * s φ)` and `σ ↦ v (r σ * g)` are bijective for
every `g : G`, and families `K : Φ_O → N`, `J : Φ_E → N` with `K (u g) = J (v g)` for every `g`,
the two weighted sums agree after scaling by the opposite cardinalities:
`card Φ_E • ∑ φ, K φ = card Φ_O • ∑ σ, J σ`. -/
theorem card_nsmul_sum_eq_card_nsmul_sum_of_bijective
    {G Φ_O Φ_E N : Type*} [Mul G] [Fintype Φ_O] [Fintype Φ_E] [AddCommMonoid N]
    {u : G → Φ_O} {v : G → Φ_E} {s : Φ_O → G} {r : Φ_E → G}
    (hu : ∀ g : G, Function.Bijective fun φ : Φ_O ↦ u (g * s φ))
    (hv : ∀ g : G, Function.Bijective fun σ : Φ_E ↦ v (r σ * g))
    {K : Φ_O → N} {J : Φ_E → N} (hKJ : ∀ g : G, K (u g) = J (v g)) :
    Fintype.card Φ_E • ∑ φ : Φ_O, K φ = Fintype.card Φ_O • ∑ σ : Φ_E, J σ := by
  have hsum_K (g : G) : ∑ φ : Φ_O, K (u (g * s φ)) = ∑ φ : Φ_O, K φ := (hu g).sum_comp K
  have hsum_J (g : G) : ∑ σ : Φ_E, J (v (r σ * g)) = ∑ σ : Φ_E, J σ := (hv g).sum_comp J
  calc Fintype.card Φ_E • ∑ φ : Φ_O, K φ
      = ∑ σ : Φ_E, ∑ φ : Φ_O, K (u (r σ * s φ)) := by
        simp only [hsum_K, Finset.sum_const, Finset.card_univ]
    _ = ∑ φ : Φ_O, ∑ σ : Φ_E, K (u (r σ * s φ)) := Finset.sum_comm
    _ = ∑ φ : Φ_O, ∑ σ : Φ_E, J (v (r σ * s φ)) := by simp only [hKJ]
    _ = Fintype.card Φ_O • ∑ σ : Φ_E, J σ := by
        simp only [hsum_J, Finset.sum_const, Finset.card_univ]

/-- **Rank division over a free extension `R → O`.** Let `R → O` be an extension of commutative
rings with `R` of strong rank condition and `O` free over `R`, and let `M`, `Z` be free
`O`-modules (the strong rank condition on `O` is derived from `0 < finrank R O`). Suppose maps
`u : G → Φ_O`, `v : G → Φ_E` out of a nonempty multiplicative type `G`
admit `s : Φ_O → G`, `r : Φ_E → G` with `φ ↦ u (g * s φ)` and `σ ↦ v (r σ * g)` bijective for
every `g`, and multiset families `K : Φ_O → Multiset α`, `J : Φ_E → Multiset α` with
`K (u g) = J (v g)` for every `g`. If `Φ_O` has cardinality `finrank R O` and
`finrank R Z = finrank R M + card Φ_E * (∑ φ, K φ).countP p`, then
`finrank O Z = finrank O M + ∑ σ, (J σ).countP p`. -/
theorem finrank_eq_add_sum_countP_of_bijective
    {R O M Z G Φ_O Φ_E α : Type*} [CommRing R] [CommRing O] [Algebra R O]
    [StrongRankCondition R] [Module.Free R O]
    [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower R O M] [Module.Free O M]
    [AddCommGroup Z] [Module R Z] [Module O Z] [IsScalarTower R O Z] [Module.Free O Z]
    [Mul G] [Nonempty G] [Fintype Φ_O] [Fintype Φ_E]
    (hcard_O : Fintype.card Φ_O = Module.finrank R O)
    {u : G → Φ_O} {v : G → Φ_E} {s : Φ_O → G} {r : Φ_E → G}
    (hu : ∀ g : G, Function.Bijective fun φ : Φ_O ↦ u (g * s φ))
    (hv : ∀ g : G, Function.Bijective fun σ : Φ_E ↦ v (r σ * g))
    {K : Φ_O → Multiset α} {J : Φ_E → Multiset α}
    (hKJ : ∀ g : G, K (u g) = J (v g))
    (p : α → Prop) [DecidablePred p]
    (hZ : Module.finrank R Z =
      Module.finrank R M + Fintype.card Φ_E * (∑ φ : Φ_O, K φ).countP p) :
    Module.finrank O Z = Module.finrank O M + ∑ σ : Φ_E, (J σ).countP p := by
  have hO_pos : 0 < Module.finrank R O :=
    hcard_O ▸ Fintype.card_pos_iff.2 ⟨u (Classical.arbitrary G)⟩
  have : Nontrivial O := Module.nontrivial_of_finrank_pos hO_pos
  have hdouble := card_nsmul_sum_eq_card_nsmul_sum_of_bijective hu hv hKJ (K := K) (J := J)
  rw [hcard_O] at hdouble
  have hcount : Fintype.card Φ_E * (∑ φ : Φ_O, K φ).countP p =
      Module.finrank R O * ∑ σ : Φ_E, (J σ).countP p := by
    have h := congrArg (Multiset.countP p) hdouble
    simpa only [← Multiset.coe_countPAddMonoidHom, map_nsmul, map_sum, smul_eq_mul] using h
  refine Nat.mul_left_cancel hO_pos ?_
  rw [mul_add, Module.finrank_mul_finrank R O Z, Module.finrank_mul_finrank R O M, hZ, hcount]

end TauCeti

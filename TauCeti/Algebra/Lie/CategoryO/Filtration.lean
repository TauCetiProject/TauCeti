/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries
public import TauCeti.Algebra.Lie.CategoryO.HighestWeight
-- Non-public: the finite-dimensionality and the weight cone of a highest weight module, the
-- generator of a cyclic submodule, and the transport of weight vectors, used only in the proofs.
import TauCeti.Algebra.Lie.HighestWeight.Multiplicity
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Algebra.Lie.Weights.Basic

/-!
# Highest weight filtrations of the objects of the category `O`

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, `H` a splitting Cartan subalgebra and `b` a base of its root system, with
Borel subalgebra `𝔟 = H + n⁺`. This file shows that every object `M` of the BGG category `O`
relative to `H` and `𝔟` (`TauCeti.IsCategoryO`) is built from finitely many highest weight
modules, and deduces the finiteness properties of its weights.

* **The filtration.** `M` has a finite filtration `0 = M₀ ⊆ M₁ ⊆ ⋯ ⊆ Mₙ = M` by Lie submodules
  in which each `Mᵢ₊₁ = Mᵢ + U(L) vᵢ` is obtained by adjoining a vector `vᵢ` whose image in
  `M ⧸ Mᵢ` is a highest weight vector, so that each subquotient `Mᵢ₊₁ ⧸ Mᵢ` is a highest weight
  module. A nonzero object of `O` contains a highest weight vector
  (`TauCeti.IsCategoryO.exists_isHighestWeightVector_mem`), and so does every proper quotient of
  `M`, which again lies in `O`; adjoining such vectors gives a strictly increasing chain of
  submodules, which ends at `M` because `M` is Noetherian (`TauCeti.IsCategoryO.wellFoundedGT`).
  The induction principle `TauCeti.IsCategoryO.highestWeight_induction` packages this argument.
* **Weight spaces.** A highest weight module has finite-dimensional weight spaces, whose weights
  lie below its highest weight in the order of the positive root cone. Through the filtration,
  every weight space of `M` is finite-dimensional, and every weight of `M` lies below one of the
  finitely many highest weights of the subquotients.

No algebraic closedness of `K` is needed, and the argument does not use central characters.

## Main results

* `TauCeti.IsCategoryO.highestWeight_induction`: a property of Lie submodules of `M` that holds
  for `0` and is preserved by adjoining a vector that is a highest weight vector modulo the
  submodule holds for `M`.
* `TauCeti.IsCategoryO.exists_highestWeight_filtration`: **every object of `O` has a finite
  filtration whose subquotients are highest weight modules** (Humphreys, Corollary 1.2).
* `TauCeti.IsCategoryO.finiteDimensional_weightSpace`: **every weight space of an object of `O`
  is finite-dimensional** (Humphreys, §1.1, Theorem 1.1).
* `TauCeti.IsCategoryO.exists_finset_exists_sub_eq_of_weightSpace_ne_bot`: **the weights of an
  object of `O` lie in finitely many cones `λⱼ - Q⁺`** (Humphreys, §1.1, Theorem 1.1).

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §1.1, Theorem 1.1, and §1.2, Corollary 1.2.
* The `RelSeries` formulation of the filtration and its Noetherian induction follow Mathlib's
  `IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime`
  (`Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness`).
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base}
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-! ### The highest weight filtration -/

namespace IsCategoryO

/-- **Induction along a highest weight filtration.** Let `M` be an object of `O` and `P` a
property of its Lie submodules that holds for `0`, and that passes from `N` to `N + U(L) v`
whenever the image of `v` in `M ⧸ N` is a highest weight vector. Then `P` holds for `M`. -/
theorem highestWeight_induction (hM : IsCategoryO H (borelSubalgebra H b) M)
    {P : LieSubmodule K L M → Prop} (bot : P ⊥)
    (step : ∀ (N : LieSubmodule K L M) (lam : Dual K H) (v : M),
      IsHighestWeightVector b lam (LieSubmodule.Quotient.mk' N v) → P N →
        P (N ⊔ LieSubmodule.lieSpan K L {v})) :
    P ⊤ := by
  have := hM.wellFoundedGT
  refine WellFoundedGT.induction_top ⟨⊥, bot⟩ fun N hNtop hN ↦ ?_
  obtain ⟨lam, v, hv⟩ := hM.exists_isHighestWeightVector_mk' hNtop
  refine ⟨_, lt_of_le_of_ne le_sup_left fun h ↦ hv.ne_zero ?_, step N lam v hv hN⟩
  rw [LieSubmodule.Quotient.mk_eq_zero, h]
  exact Submodule.mem_sup_right (LieSubmodule.subset_lieSpan rfl)

/-- **Every object of `O` has a highest weight filtration** (Humphreys, Corollary 1.2): a chain of
Lie submodules `0 = N₀ ⊆ N₁ ⊆ ⋯ ⊆ Nₙ = M` with `Nᵢ₊₁ = Nᵢ + U(L) v`, where the image of `v` in
`M ⧸ Nᵢ` is a highest weight vector of some weight `lam`. Each subquotient `Nᵢ₊₁ ⧸ Nᵢ` is
therefore a highest weight module. -/
theorem exists_highestWeight_filtration (hM : IsCategoryO H (borelSubalgebra H b) M) :
    ∃ s : RelSeries {(N₁, N₂) : LieSubmodule K L M × LieSubmodule K L M |
        ∃ (lam : Dual K H) (v : M),
          IsHighestWeightVector b lam (LieSubmodule.Quotient.mk' N₁ v) ∧
            N₂ = N₁ ⊔ LieSubmodule.lieSpan K L {v}},
      s.head = ⊥ ∧ s.last = ⊤ := by
  refine hM.highestWeight_induction (P := fun N ↦ ∃ s : RelSeries _, s.head = ⊥ ∧ s.last = N)
    ⟨.singleton _ ⊥, rfl, rfl⟩ ?_
  rintro _ lam v hv ⟨s, hs, rfl⟩
  exact ⟨s.snoc _ ⟨lam, v, hv, rfl⟩, by simpa using hs, by simp⟩

end IsCategoryO

/-! ### Weight spaces -/

namespace IsCategoryO

/-- **The weight spaces of an object of `O` are finite-dimensional** (Humphreys, §1.1,
Theorem 1.1). -/
theorem finiteDimensional_weightSpace (hM : IsCategoryO H (borelSubalgebra H b) M)
    (chi : H → K) : FiniteDimensional K (weightSpace M chi) := by
  suffices h : ∀ chi : H → K,
      FiniteDimensional K ↥((weightSpace M chi).toSubmodule ⊓ (⊤ : LieSubmodule K L M).toSubmodule)
    by
      have := h chi
      rwa [LieSubmodule.top_toSubmodule, inf_top_eq] at this
  refine hM.highestWeight_induction (P := fun N ↦ ∀ chi : H → K,
    FiniteDimensional K ↥((weightSpace M chi).toSubmodule ⊓ N.toSubmodule))
    (fun chi ↦ ?_) fun N lam v hv ih chi ↦ ?_
  · rw [LieSubmodule.bot_toSubmodule, inf_bot_eq]
    infer_instance
  -- along a highest weight filtration, each weight space is an extension of weight spaces of the
  -- subquotients, which are highest weight modules
  set T := LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N v}
  have : FiniteDimensional K (weightSpace T chi).toSubmodule :=
    have := finiteDimensional_genWeightSpace_of_isHighestWeightVector_of_lieSpan_eq_top
      (isHighestWeightVector_generator hv) (lieSpan_singleton_eq_top_of_lieSpan_eq rfl) chi
    Submodule.finiteDimensional_of_le (weightSpace_le_genWeightSpace T chi)
  -- the image in `M ⧸ N` lies in a weight space of `T`, and the kernel in a weight space of `N`
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker
    (LieSubmodule.Quotient.mk' N : M →ₗ[K] M ⧸ N) ?_ ?_)
  · refine Submodule.FG.of_le (Submodule.FG.map (T.incl : T →ₗ[K] M ⧸ N)
      (Module.Finite.iff_fg.1 this)) ?_
    rintro _ ⟨x, ⟨hx, hxN⟩, rfl⟩
    have hxT := LieSubmodule.exists_mem_weightSpace_map_mk' hx hxN
    rwa [LieSubmodule.map_lieSpan, Set.image_singleton] at hxT
  · have := ih chi
    refine Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le
      (S₂ := (weightSpace M chi).toSubmodule ⊓ N.toSubmodule) fun x hx ↦ ?_)
    obtain ⟨⟨hx, -⟩, hxN⟩ := hx
    exact ⟨hx, (LieSubmodule.Quotient.mk_eq_zero N).1 (LinearMap.mem_ker.1 hxN)⟩

/-- **The weights of an object of `O` lie in finitely many cones** `λⱼ - Q⁺` (Humphreys, §1.1,
Theorem 1.1): there is a finite set of linear forms such that every weight of `M` is one of them
minus an element of the positive root cone. In particular every weight of `M` is linear. -/
theorem exists_finset_exists_sub_eq_of_weightSpace_ne_bot
    (hM : IsCategoryO H (borelSubalgebra H b) M) :
    ∃ s : Finset (Dual K H), ∀ chi : H → K, weightSpace M chi ≠ ⊥ →
      ∃ lam ∈ s, ∃ nu ∈ posRootCone (IsKilling.rootSystem H) b,
        ((lam - nu : Dual K H) : H → K) = chi := by
  classical
  -- a finite set of highest weights accounts for the weight vectors lying in any submodule
  refine (fun h ↦ ?_) (hM.highestWeight_induction (P := fun N ↦ ∃ s : Finset (Dual K H),
    ∀ (chi : H → K) (x : M), x ∈ weightSpace M chi → x ∈ N → x ≠ 0 → ∃ lam ∈ s,
      ∃ nu ∈ posRootCone (IsKilling.rootSystem H) b, ((lam - nu : Dual K H) : H → K) = chi)
    ⟨∅, fun _ x _ hx hx0 ↦ (hx0 hx).elim⟩ ?_)
  · obtain ⟨s, hs⟩ := h
    refine ⟨s, fun chi hchi ↦ ?_⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (weightSpace M chi).toSubmodule) (by simpa using hchi)
    exact hs chi x hx trivial hx0
  rintro N lam v hv ⟨s, hs⟩
  refine ⟨insert lam s, fun chi x hx hxN hx0 ↦ ?_⟩
  by_cases hxN' : x ∈ N
  · obtain ⟨mu, hmu, hrest⟩ := hs chi x hx hxN' hx0
    exact ⟨mu, Finset.mem_insert_of_mem hmu, hrest⟩
  -- otherwise `x` gives a nonzero weight vector of weight `chi` in a highest weight module
  set T := LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N v}
  have hxT := LieSubmodule.exists_mem_weightSpace_map_mk' hx hxN
  rw [LieSubmodule.map_lieSpan, Set.image_singleton] at hxT
  obtain ⟨y, hy, hyx⟩ := hxT
  have hne : genWeightSpace T chi ≠ ⊥ := by
    intro h
    have h0 := weightSpace_le_genWeightSpace _ chi hy
    rw [h, LieSubmodule.mem_bot] at h0
    rw [h0, ZeroMemClass.coe_zero] at hyx
    exact hxN' ((LieSubmodule.Quotient.mk_eq_zero N).1 hyx.symm)
  obtain ⟨nu, hnu, heq⟩ :=
    exists_sub_eq_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
      (isHighestWeightVector_generator hv) (lieSpan_singleton_eq_top_of_lieSpan_eq rfl) hne
  exact ⟨lam, Finset.mem_insert_self lam s, nu, hnu, heq⟩

end IsCategoryO

end TauCeti

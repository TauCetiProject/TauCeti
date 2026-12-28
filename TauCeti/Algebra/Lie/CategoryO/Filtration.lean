/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CategoryO.HighestWeight
-- Non-public: the finite-dimensionality and the weight cone of a highest weight module, and the
-- generator of a cyclic submodule, used only in the proofs.
import TauCeti.Algebra.Lie.HighestWeight.Multiplicity
import TauCeti.Algebra.Lie.Submodule.Atom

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
  is finite-dimensional** (Humphreys, Theorem 1.1 (e)).
* `TauCeti.IsCategoryO.exists_finset_exists_sub_eq_of_weightSpace_ne_bot`: **the weights of an
  object of `O` lie in finitely many cones `λⱼ - Q⁺`** (Humphreys, Theorem 1.1 (f)).

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §1.1, Theorem 1.1, and §1.2, Corollary 1.2.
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

/-- Every proper quotient of an object of `O` contains a highest weight vector, the image of a
vector of `M`. -/
private theorem exists_isHighestWeightVector_mk' (hM : IsCategoryO H (borelSubalgebra H b) M)
    {N : LieSubmodule K L M} (hN : N ≠ ⊤) :
    ∃ (lam : Dual K H) (v : M), IsHighestWeightVector b lam (LieSubmodule.Quotient.mk' N v) := by
  have hne : (⊤ : LieSubmodule K L M).map (LieSubmodule.Quotient.mk' N) ≠ ⊥ := by
    rwa [ne_eq, LieSubmodule.Quotient.map_mk'_eq_bot_le, top_le_iff]
  obtain ⟨lam, q, -, hq⟩ := (hM.quotient N).exists_isHighestWeightVector_mem hne
  obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N q
  exact ⟨lam, v, hq⟩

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
  -- every submodule satisfying `P` leads to `⊤`, by induction from the top
  suffices h : ∀ N : LieSubmodule K L M, P N → P ⊤ from h ⊥ bot
  intro N
  induction N using WellFoundedGT.induction with
  | ind N ih =>
  intro hN
  rcases eq_or_ne N ⊤ with rfl | hNtop
  · exact hN
  obtain ⟨lam, v, hv⟩ := hM.exists_isHighestWeightVector_mk' hNtop
  refine ih _ (lt_of_le_of_ne le_sup_left fun h ↦ hv.ne_zero ?_) (step N lam v hv hN)
  rw [LieSubmodule.Quotient.mk_eq_zero, h]
  exact Submodule.mem_sup_right (LieSubmodule.subset_lieSpan rfl)

/-- **Every object of `O` has a highest weight filtration** (Humphreys, Corollary 1.2): a chain of
Lie submodules `0 = F 0 ⊆ F 1 ⊆ ⋯ ⊆ F n = M` with `F (i + 1) = F i + U(L) vᵢ`, where the image of
`vᵢ` in `M ⧸ F i` is a highest weight vector of weight `lam i`. Each subquotient
`F (i + 1) ⧸ F i` is therefore a highest weight module of highest weight `lam i`. -/
theorem exists_highestWeight_filtration (hM : IsCategoryO H (borelSubalgebra H b) M) :
    ∃ (n : ℕ) (F : Fin (n + 1) → LieSubmodule K L M) (lam : Fin n → Dual K H) (v : Fin n → M),
      F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ ∀ i : Fin n,
        IsHighestWeightVector b (lam i) (LieSubmodule.Quotient.mk' (F i.castSucc) (v i)) ∧
          F i.succ = F i.castSucc ⊔ LieSubmodule.lieSpan K L {v i} := by
  -- build the chain from `0` up to an arbitrary submodule, appending one step at a time
  refine hM.highestWeight_induction (P := fun N ↦ ∃ (n : ℕ) (F : Fin (n + 1) → LieSubmodule K L M)
    (lam : Fin n → Dual K H) (v : Fin n → M), F 0 = ⊥ ∧ F (Fin.last n) = N ∧ ∀ i : Fin n,
      IsHighestWeightVector b (lam i) (LieSubmodule.Quotient.mk' (F i.castSucc) (v i)) ∧
        F i.succ = F i.castSucc ⊔ LieSubmodule.lieSpan K L {v i})
    ⟨0, fun _ ↦ ⊥, Fin.elim0, Fin.elim0, rfl, rfl, fun i ↦ i.elim0⟩ ?_
  rintro N lam₀ v₀ hv₀ ⟨n, F, lam, v, h0, hlast, hF⟩
  refine ⟨n + 1, Fin.snoc F (N ⊔ LieSubmodule.lieSpan K L {v₀}), Fin.snoc lam lam₀,
    Fin.snoc v v₀, ?_, Fin.snoc_last _ _, fun i ↦ ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  -- the snoc'd submodules occur in the types of the quotients, so they are rewritten with `rw`
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_castSucc (α := fun _ ↦ LieSubmodule K L M), hlast, Fin.succ_last,
      Fin.snoc_last (α := fun _ ↦ LieSubmodule K L M)]
    simpa using hv₀
  | cast i =>
    rw [Fin.snoc_castSucc (α := fun _ ↦ LieSubmodule K L M), Fin.succ_castSucc,
      Fin.snoc_castSucc (α := fun _ ↦ LieSubmodule K L M)]
    simpa using hF i

end IsCategoryO

/-! ### Weight spaces -/

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- A weight vector of `M` lying in `N + U(L) v` maps into the submodule of `M ⧸ N` generated by
the image of `v`, as a weight vector of the same weight there. -/
private theorem exists_mk'_mem_weightSpace_lieSpan {N : LieSubmodule K L M} {v x : M}
    {chi : H → K} (hx : x ∈ weightSpace M chi) (hxN : x ∈ N ⊔ LieSubmodule.lieSpan K L {v}) :
    ∃ h : LieSubmodule.Quotient.mk' N x ∈
        LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N v},
      (⟨_, h⟩ : LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N v}) ∈
        weightSpace (LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N v}) chi := by
  have hmap : (N ⊔ LieSubmodule.lieSpan K L {v}).map (LieSubmodule.Quotient.mk' N) =
      LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N v} := by
    rw [LieSubmodule.map_sup, LieSubmodule.map_lieSpan, Set.image_singleton,
      (LieSubmodule.Quotient.map_mk'_eq_bot_le N N).2 le_rfl, bot_sup_eq]
  refine ⟨hmap ▸ LieSubmodule.mem_map_of_mem hxN, (mem_weightSpace _ _).2 fun h ↦ ?_⟩
  ext
  simp only [LieSubalgebra.coe_bracket_of_module, LieSubmodule.coe_bracket, LieSubmodule.coe_smul]
  rw [← LieModuleHom.map_lie, ← LieSubalgebra.coe_bracket_of_module,
    (mem_weightSpace chi x).1 hx h, map_smul]

namespace IsCategoryO

/-- **The weight spaces of an object of `O` are finite-dimensional** (Humphreys, Theorem 1.1 (e)).
Along a highest weight filtration, each weight space is an extension of the weight spaces of the
subquotients, which are highest weight modules. -/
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
    obtain ⟨hT, hw⟩ := exists_mk'_mem_weightSpace_lieSpan hx hxN
    exact ⟨⟨_, hT⟩, hw, rfl⟩
  · have := ih chi
    refine Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le
      (S₂ := (weightSpace M chi).toSubmodule ⊓ N.toSubmodule) fun x hx ↦ ?_)
    obtain ⟨⟨hx, -⟩, hxN⟩ := hx
    exact ⟨hx, (LieSubmodule.Quotient.mk_eq_zero N).1 (LinearMap.mem_ker.1 hxN)⟩

/-- **The weights of an object of `O` lie in finitely many cones** `λⱼ - Q⁺` (Humphreys,
Theorem 1.1 (f)): there is a finite set of linear forms such that every weight of `M` is one of
them minus an element of the positive root cone. They may be taken to be the highest weights of
the subquotients of a highest weight filtration. In particular every weight of `M` is linear. -/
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
  obtain ⟨hT, hw⟩ := exists_mk'_mem_weightSpace_lieSpan hx hxN
  have hne : genWeightSpace (LieSubmodule.lieSpan K L {LieSubmodule.Quotient.mk' N v}) chi ≠ ⊥ := by
    intro h
    have h0 := weightSpace_le_genWeightSpace _ chi hw
    rw [h, LieSubmodule.mem_bot] at h0
    exact hxN' ((LieSubmodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val h0))
  obtain ⟨nu, hnu, heq⟩ :=
    exists_sub_eq_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
      (isHighestWeightVector_generator hv) (lieSpan_singleton_eq_top_of_lieSpan_eq rfl) hne
  exact ⟨lam, Finset.mem_insert_self lam s, nu, hnu, heq⟩

end IsCategoryO

end TauCeti

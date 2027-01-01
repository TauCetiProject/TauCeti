/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Quotient

/-!
# Inertia is detected by its action on tame inertia

Let `K` be a nonarchimedean local field with residue characteristic `p`, let
`G_K = Gal(K^{alg}/K)`, let `I_K ≤ G_K` be its inertia subgroup and `G_K^t = G_K / P_K` its tame
quotient, with tame inertia `I_K / P_K ≅ ℤ̂^{(p')}(1)`. Conjugation by `g ∈ G_K` acts on tame
inertia through the action of `g` on the roots of unity of order prime to `p`, and `g` fixes all of
these exactly when it lies in `I_K`. Hence an element of `G_K` acting trivially by conjugation on
tame inertia lies in `I_K`: **tame inertia is its own centralizer in `G_K^t`**, and the
centralizer of `I_K` in `G_K` is contained in `I_K`.

Two consequences, due to Chenevier, follow. A normal subgroup `H` of `G_K` with `H ∩ I_K = 1`
commutes elementwise with `I_K`, so it lies in `I_K` and is trivial. Dually, if `L` is a normal
subextension of `K^{alg}/K` whose compositum with the maximal unramified extension `K^{ur}` is all
of `K^{alg}`, then `L = K^{alg}`. This is how one shows that a Galois extension of a `p`-adic field
is all of `K^{alg}` once its compositum with `K^{ur}` is.

## Main results

* `TauCeti.centralizer_tameInertia`: tame inertia is its own centralizer in the tame quotient.
* `TauCeti.centralizer_inertiaSubgroup_le`: the centralizer of `I_K` in `G_K` lies in `I_K`.
* `TauCeti.eq_bot_of_inf_inertiaSubgroup_eq_bot`: a normal subgroup of `G_K` meeting `I_K`
  trivially is trivial.
* `IntermediateField.eq_top_of_maximalUnramifiedExtension_sup_eq_top`: a normal subextension `L`
  of `K^{alg}/K` with `K^{ur} L = K^{alg}` is `K^{alg}`.

## References

* G. Chenevier, *On number fields with given ramification*, Compos. Math. 143 (2007),
  Lemma 4 (i), (ii).
-/

public section

open ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Tame inertia is its own centralizer** in the tame quotient `G_K^t = G_K / P_K`: an element of
`G_K^t` acting trivially by conjugation on tame inertia lies in tame inertia. -/
@[simp]
theorem centralizer_tameInertia :
    Subgroup.centralizer (tameInertia K : Set (tameQuotient K)) = tameInertia K := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.le_centralizer _)
  obtain ⟨σ, rfl⟩ := toTameQuotient_surjective K g
  rw [toTameQuotient_mem_tameInertia_iff]
  refine mem_inertiaSubgroup_iff_forall_smul_eq.2 fun x ↦ tameInertiaHom_injective K ?_
  have hx : tameInertiaHom K x ∈ tameInertia K := by
    rw [← range_tameInertiaHom]
    exact ⟨x, rfl⟩
  refine (tameInertiaHom_smul σ x).trans ?_
  rw [← Subgroup.mem_centralizer_iff.1 hg _ hx, mul_inv_cancel_right]

/-- **The centralizer of inertia lies in inertia**: an element of `G_K` commuting with every element
of the inertia subgroup `I_K` lies in `I_K`. -/
theorem centralizer_inertiaSubgroup_le :
    Subgroup.centralizer (inertiaSubgroup K : Set (Field.absoluteGaloisGroup K)) ≤
      inertiaSubgroup K := by
  intro σ hσ
  rw [← toTameQuotient_mem_tameInertia_iff, ← centralizer_tameInertia,
    Subgroup.mem_centralizer_iff]
  intro x hx
  obtain ⟨τ, hτ, rfl⟩ := mem_tameInertia_iff.1 hx
  rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 hσ τ hτ]

/-- **A normal subgroup of `G_K` meeting inertia trivially is trivial** (Chenevier, Lemma 4). -/
theorem eq_bot_of_inf_inertiaSubgroup_eq_bot {H : Subgroup (Field.absoluteGaloisGroup K)}
    [hH : H.Normal] (h : H ⊓ inertiaSubgroup K = ⊥) : H = ⊥ := by
  have hle : H ≤ inertiaSubgroup K := fun σ hσ ↦ centralizer_inertiaSubgroup_le <|
    Subgroup.mem_centralizer_iff.2 fun τ hτ ↦
      (Subgroup.commute_of_normal_of_disjoint _ _ hH (inertiaSubgroup_normal K)
        (disjoint_iff.2 h) σ τ hσ hτ).symm.eq
  rwa [inf_eq_left.2 hle] at h

end TauCeti

namespace IntermediateField

open TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Chenevier's lemma** (Lemma 4 (i)): a normal subextension `L` of `K^{alg}/K` whose compositum
with the maximal unramified extension `K^{ur}` is all of `K^{alg}` is itself `K^{alg}`. -/
theorem eq_top_of_maximalUnramifiedExtension_sup_eq_top
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L]
    (h : maximalUnramifiedExtension K (AlgebraicClosure K) ⊔ L = ⊤) : L = ⊤ := by
  -- `Field.absoluteGaloisGroup K` is a type synonym for `Gal(K^{alg}/K)` whose group structure is
  -- not reducibly the same. So normality of `L.fixingSubgroup` and the computation of `⊓` and `⊥`
  -- are stated on `Gal(K^{alg}/K)`, and `exact` identifies the two by definition.
  have hN : L.fixingSubgroup.Normal := L.fixingSubgroup_normal
  have hsup : L.fixingSubgroup ⊓
      (maximalUnramifiedExtension K (AlgebraicClosure K)).fixingSubgroup = ⊥ := by
    rw [inf_comm, ← fixingSubgroup_sup, h, fixingSubgroup_top]
  have hL : L.fixingSubgroup = ⊥ := eq_bot_of_inf_inertiaSubgroup_eq_bot (hH := hN) <| by
    rw [inertiaSubgroup_def]
    exact hsup
  -- `K^{ur}/K` is separable, so `L` contains it as soon as `L.fixingSubgroup` fixes it.
  have hle : maximalUnramifiedExtension K (AlgebraicClosure K) ≤ L :=
    (fixingSubgroup_le_iff_of_le_separableClosure (le_separableClosure K _ _)).1 (hL ▸ bot_le)
  rwa [sup_eq_right.2 hle] at h

end IntermediateField

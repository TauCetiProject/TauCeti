/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.NormInvariants
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Permutation representations inside a representation, on coinvariants

Let an injective intertwining map embed a permutation representation `k[X]` into a representation
`ρ` of a group `G`. If the kernel of `ρ` has finite index, and multiplication by this index is
injective on `k`, then the induced map on coinvariants is still injective. So the classes of
representatives of the `G`-orbits of `X` stay linearly independent in the coinvariants of `ρ`.

## Main results

* `Representation.coinvariantsMap_injective_of_ofMulAction`: the map on coinvariants is injective.
* `Representation.linearIndependent_coinvariantsMk`: the same for a linearly independent family of
  vectors that `G` permutes.
-/

public section

open Finsupp MonoidAlgebra MulAction

namespace Representation

variable {k G V X : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [MulAction G X] {ρ : Representation k G V}

/-- **A permutation representation inside `ρ` injects on coinvariants** if the action of `G`
through `ρ` is finite and the order of this finite group is regular in `k`. -/
theorem coinvariantsMap_injective_of_ofMulAction [ρ.ker.FiniteIndex]
    (hk : IsSMulRegular k ρ.ker.index) (f : (ofMulAction k G X).IntertwiningMap ρ)
    (hf : Function.Injective f) :
    Function.Injective (Coinvariants.map (ofMulAction k G X) ρ f) := by
  obtain _ | _ := subsingleton_or_nontrivial k
  · have := (Coinvariants.mk_surjective (ofMulAction k G X)).subsingleton
    exact Function.injective_of_subsingleton _
  -- The kernel of `ρ` acts trivially on `X`, so both actions factor through the finite quotient.
  have hker : ρ.ker ≤ (toPermHom G X).ker := fun g hg ↦
    MonoidHom.mem_ker.2 <| Equiv.Perm.ext fun x ↦ by
    have h : f (MonoidAlgebra.single (g • x) 1) = f (MonoidAlgebra.single x 1) := by
      rw [← ofMulAction_single, f.isIntertwining, MonoidHom.mem_ker.1 hg, one_apply_eq_self]
    exact MonoidAlgebra.single_left_injective one_ne_zero (hf h)
  let : MulAction (G ⧸ ρ.ker) X := compHom X (QuotientGroup.lift ρ.ker (toPermHom G X) hker)
  let σ : Representation k (G ⧸ ρ.ker) V := QuotientGroup.lift ρ.ker ρ le_rfl
  let q : G →* G ⧸ ρ.ker := QuotientGroup.mk' ρ.ker
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hσ : σ.comp q = ρ := QuotientGroup.lift_comp_mk' ρ.ker ρ le_rfl
  -- The class of `g` acts on `X` as `g`, by definition of the lifted action.
  have hπ : (ofMulAction k (G ⧸ ρ.ker) X).comp q = ofMulAction k G X := rfl
  let f' : (ofMulAction k (G ⧸ ρ.ker) X).IntertwiningMap σ := ⟨f.toLinearMap, fun a ↦ by
    obtain ⟨g, rfl⟩ := hq a
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hσ, hπ]
    exact f.isIntertwining' g⟩
  have := Fintype.ofFinite (G ⧸ ρ.ker)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  obtain ⟨c, rfl⟩ := Coinvariants.mk_surjective _ c
  rw [Coinvariants.map_mk, Coinvariants.mk_eq_zero] at hc
  have hc' : f' c ∈ Coinvariants.ker σ :=
    coinvariantsKer_comp_le σ q ((congrArg Coinvariants.ker hσ).ge hc)
  have hf' : f'.toLinearMap ∘ₗ (ofMulAction k (G ⧸ ρ.ker) X).norm = σ.norm ∘ₗ f'.toLinearMap :=
    IsIntertwiningMap.comp_norm (e := MulEquiv.refl _) ⟨f'.isIntertwining⟩
  have hnorm : (ofMulAction k (G ⧸ ρ.ker) X).norm c = 0 :=
    hf <| ((LinearMap.congr_fun hf' c).trans (Coinvariants.ker_le_ker_norm σ hc')).trans
      (map_zero f).symm
  rw [Coinvariants.mk_eq_zero, ← hπ, coinvariantsKer_comp_of_surjective _ q hq]
  exact ker_norm_ofMulAction_le_coinvariantsKer (by rwa [← Nat.card_eq_fintype_card]) hnorm

/-- **Linear independence in coinvariants.** Let `G` permute a linearly independent family `e` of
vectors of `ρ`. Then members of `e` from distinct `G`-orbits have linearly independent classes in
the coinvariants, if the action of `G` through `ρ` is finite and the order of this finite group is
regular in `k`. -/
theorem linearIndependent_coinvariantsMk [ρ.ker.FiniteIndex]
    (hk : IsSMulRegular k ρ.ker.index) {e : X → V} (he : LinearIndependent k e)
    (hρ : ∀ g x, ρ g (e x) = e (g • x)) {κ : Type*} {s : κ → X}
    (hs : Function.Injective fun i ↦ Quotient.mk (orbitRel G X) (s i)) :
    LinearIndependent k fun i ↦ Coinvariants.mk ρ (e (s i)) := by
  let f : (ofMulAction k G X).IntertwiningMap ρ :=
    ⟨linearCombination k e ∘ₗ (coeffLinearEquiv k).toLinearMap,
      fun g ↦ lhom_ext' fun x ↦ LinearMap.ext_ring <| by simp [ofMulAction_single, hρ]⟩
  have hf := coinvariantsMap_injective_of_ofMulAction hk f
    ((linearIndependent_iff_injective_finsuppLinearCombination.1 he).comp
      (coeffLinearEquiv k).injective)
  have hf_apply (l : X →₀ k) : f ((coeffLinearEquiv k).symm l) = linearCombination k e l :=
    congrArg (linearCombination k e) ((coeffLinearEquiv k).apply_symm_apply l)
  refine linearIndependent_iff.2 fun l hl ↦ ?_
  have h0 : Coinvariants.mk (ofMulAction k G X)
      ((coeffLinearEquiv k).symm (mapDomain s l)) = 0 := hf <| by
    rw [Coinvariants.map_mk, map_zero, ← hl]
    refine (congrArg (Coinvariants.mk ρ)
      ((hf_apply _).trans (linearCombination_mapDomain k s l))).trans ?_
    exact apply_linearCombination k (Coinvariants.mk ρ) (e ∘ s) l
  rw [Coinvariants.mk_eq_zero, coinvariantsKer_ofMulAction_eq_ker, LinearMap.mem_ker] at h0
  have h1 := congrArg MonoidAlgebra.coeff h0
  rw [coeff_mapDomainLinearMap, coeffLinearEquiv_symm_apply, MonoidAlgebra.coeff_ofCoeff,
    ← mapDomain_comp, MonoidAlgebra.coeff_zero] at h1
  exact mapDomain_injective hs (h1.trans mapDomain_zero.symm)

end Representation

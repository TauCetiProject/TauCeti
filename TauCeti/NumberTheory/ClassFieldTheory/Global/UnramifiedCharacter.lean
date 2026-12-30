/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InfiniteLocal
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup

/-!
# Triviality of characters unramified outside `S` and trivial at `S` and at infinity

Let `K` be a number field, `Ω` an algebraic closure of `K` and `S` a set of finite places of `K`
such that the principal finite ideles and the finite ideles that are units outside `S`
(`IsDedekindDomain.FiniteAdeleRing.sIntegralUnits`) generate the finite ideles. A continuous
homomorphism `χ` from `Gal(Ω/K)` to a commutative `T1` group (for instance a locally constant
homomorphism to an abelian group) is trivial as soon as it is trivial on the complex conjugations,
on the decomposition groups at the places of `Ω` above the places of `S`
(`TauCeti.GaloisRep.decompositionAbove`) and on the inertia groups at the places of `Ω` above the
finite places outside `S` (`TauCeti.GaloisRep.inertiaAbove`).

Through the global Artin map on the finite ideles
(`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`) such a `χ` becomes a continuous character `θ` of
the finite ideles. It is trivial on the principal finite ideles by reciprocity, since the Artin
symbol of `-1` at a real place is a complex conjugation
(`TauCeti.ClassFieldTheory.lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one`). It is
trivial on the finite ideles that are units outside `S`, since all of their local factors vanish
(`TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver`). Hence
`θ` is trivial, and so is `χ`, as the global Artin map is onto.

## Main results

* `TauCeti.ClassFieldTheory.eq_one_of_sup_sIntegralUnits_eq_top`: the triviality of `χ`.

## Provenance

This is the statement of `New.QZChar.eq_zero_of_unramified_off` in
`src/Lib/ClassField/Global/ExistenceTheorem.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), there for continuous homomorphisms to discrete abelian
groups. There the vanishing is asked only at one chosen place above each place of `K`; here it is
asked on the decomposition and inertia groups at all the places above, which is equivalent since
these groups are conjugate and the target is abelian. Here it is stated for continuous
homomorphisms to commutative `T1` groups, and proved from Tau Ceti's global Artin map on the finite
ideles.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1 and 6: the finite ideles modulo
  principal ideles and units, and the reciprocity map.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped ComplexConjugate Pointwise

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] {G : Type*} [CommGroup G] [TopologicalSpace G] [T1Space G]

/-- **Characters unramified outside `S` and trivial at `S` and at infinity.** Let `S` be a set of
finite places of `K` such that the principal finite ideles and the finite ideles that are units
outside `S` generate the finite ideles. A continuous homomorphism `χ` from `Gal(Ω/K)` to a
commutative `T1` group is trivial if it is trivial on every element acting as complex conjugation
for an embedding `Ω → ℂ`, on the decomposition groups of the places of `Ω` above the places of `S`,
and on the inertia groups of the places of `Ω` above the finite places outside `S`. -/
theorem eq_one_of_sup_sIntegralUnits_eq_top (χ : (Ω ≃ₐ[K] Ω) →ₜ* G)
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : sIntegralUnits (𝓞 K) K S ⊔ (unitEmbedding (𝓞 K) K).range = ⊤)
    (hconj : ∀ g : Ω ≃ₐ[K] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ g = 1)
    (hD : ∀ g ∈ GaloisRep.decompositionAbove K Ω S, χ g = 1)
    (hI : ∀ g ∈ GaloisRep.inertiaAbove K Ω Sᶜ, χ g = 1) : χ = 1 := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  let ψ : Ω ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K Ω (AlgebraicClosure K)
  let e := ψ.symm.autCongrContinuousMulEquiv
  let χ' : Field.absoluteGaloisGroup K →ₜ* G := χ.comp e.toContinuousMonoidHom
  -- `θ` reads the global Artin symbol of a finite idele by `χ`
  let θ : (FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* G :=
    (TopologicalAbelianization.lift χ').comp
      ⟨finiteIdeleArtinMap K, continuous_finiteIdeleArtinMap K⟩
  have hθ (x) : θ x = TopologicalAbelianization.lift χ' (finiteIdeleArtinMap K x) := rfl
  -- by reciprocity, `θ` is trivial on the principal finite ideles
  have hP (x : Kˣ) : θ (unitEmbedding (𝓞 K) K x) = 1 :=
    map_finiteIdeleArtinMap_unitEmbedding_eq_one (TopologicalAbelianization.lift χ').toMonoidHom
      (fun _ hw ↦ lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one χ ψ hw
        fun g σ _ hσ ↦ hconj g σ hσ) x
  -- `θ` is trivial on the units outside `S`, as all of its local factors vanish
  have hU (y) (hy : y ∈ sIntegralUnits (𝓞 K) K S) : θ y = 1 := by
    refine (map_eq_prod_unitsOfAdicCompletion_unitsProj θ y ∅ fun v _ ↦ ?_).trans
      Finset.prod_empty
    obtain ⟨B, hB⟩ := HeightOneSpectrum.exists_liesOver Ω v
    by_cases hv : v ∈ S
    · refine PadicAlgCl.lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver K χ ψ _
        hB (Or.inl fun g hg ↦ hD g (GaloisRep.mem_decompositionAbove_iff.mpr ⟨v, hv, B, hB, ?_⟩))
      -- both decomposition groups are the stabilizer of `B`
      rwa [MulAction.mem_stabilizer_iff, ← ValuationSubring.mem_decompositionGroup_iff]
    refine PadicAlgCl.lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver K χ ψ _ hB
      (Or.inr ⟨fun g hg ↦ hI g (GaloisRep.mem_inertiaAbove_iff.mpr ⟨v, hv, B, hB, ?_⟩), ?_⟩)
    · rwa [← ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup]
    · rw [coe_unitsProj_apply]
      exact mem_sIntegralUnits_iff.mp hy v hv
  -- membership in `ker θ` unfolds to `θ y = 1`
  have hle : sIntegralUnits (𝓞 K) K S ⊔ (unitEmbedding (𝓞 K) K).range ≤ θ.toMonoidHom.ker :=
    sup_le hU (Set.forall_mem_range.mpr hP)
  -- `Art_K` is onto, so `χ` is determined by `θ`, which is trivial
  refine ContinuousMonoidHom.ext fun g ↦ ?_
  let g' : Field.absoluteGaloisGroup K := e.symm g
  obtain ⟨b, hb⟩ :=
    surjective_finiteIdeleArtinMap K (g' : Field.absoluteGaloisGroupAbelianization K)
  have h : θ b = 1 := hle (hS ▸ Subgroup.mem_top b)
  rw [hθ, hb, TopologicalAbelianization.lift_mk] at h
  rw [_root_.one_apply, ← e.apply_symm_apply g, ← h]
  -- closes up to unfolding the `let`s `χ'` and `g'`
  exact ContinuousMonoidHom.comp_toFun χ e.toContinuousMonoidHom g'

end TauCeti.ClassFieldTheory

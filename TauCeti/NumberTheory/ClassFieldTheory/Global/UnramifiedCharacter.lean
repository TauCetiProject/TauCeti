/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InfiniteLocal
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Characters unramified everywhere are trivial when `Kˣ · U^S` is everything

Let `K` be a number field, `Ω` an algebraic closure of `K` and `S` a set of finite places of `K`
such that the principal finite ideles and the finite ideles that are units outside `S`
(`IsDedekindDomain.FiniteAdeleRing.sIntegralUnits`) generate the finite ideles. A continuous
homomorphism `χ` from `Gal(Ω/K)` to a commutative `T1` group (for instance a locally constant
homomorphism to an abelian group) is trivial as soon as it is trivial on the complex conjugations,
on the decomposition groups at the places of `Ω` above the places of `S` and on the inertia
groups at the places of `Ω` above the finite places outside `S`.

Through the global Artin map on the finite ideles
(`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`) such a `χ` becomes a continuous character `θ` of
the finite ideles. It is trivial on the principal finite ideles by reciprocity, since the Artin
symbol of `-1` at a real place is a complex conjugation
(`TauCeti.ClassFieldTheory.lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one`). It is
trivial on the finite ideles that are units outside `S`, since all of their local factors vanish
(`TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver`). Hence
`θ` is trivial, and so is `χ`, as the global Artin map is onto.

## Main results

* `TauCeti.ClassFieldTheory.eq_one_of_unramified`: the triviality of `χ`.

## Provenance

This is the statement of `New.QZChar.eq_zero_of_unramified_off` in
`src/Lib/ClassField/Global/ExistenceTheorem.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), there for continuous homomorphisms to discrete abelian
groups. Here it is stated for continuous homomorphisms to commutative `T1` groups, and proved from
Tau Ceti's global Artin map on the finite ideles.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1 and 6: the finite ideles modulo
  principal ideles and units, and the reciprocity map.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped ComplexConjugate

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] {G : Type*} [CommGroup G] [TopologicalSpace G] [T1Space G]

/-- **Unramified characters.** Let `S` be a set of finite places of `K` such that the principal
finite ideles and the finite ideles that are units outside `S` generate the finite ideles. A
continuous homomorphism `χ` from `Gal(Ω/K)` to a commutative `T1` group is trivial if it is
trivial on every element acting as complex conjugation for an embedding `Ω → ℂ`, on the
decomposition groups of the places of `Ω` above the places of `S`, and on the inertia groups of
the places of `Ω` above the finite places outside `S`. -/
theorem eq_one_of_unramified (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : sIntegralUnits (𝓞 K) K S ⊔ (unitEmbedding (𝓞 K) K).range = ⊤)
    (hconj : ∀ g : Ω ≃ₐ[K] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ g = 1)
    (hD : ∀ v ∈ S, ∀ B : ValuationSubring Ω, B.LiesOver v →
      ∀ g ∈ B.decompositionGroup (Ω ≃ₐ[K] Ω), χ g = 1)
    (hI : ∀ v ∉ S, ∀ B : ValuationSubring Ω, B.LiesOver v →
      ∀ g ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω), χ g = 1)
    (g : Ω ≃ₐ[K] Ω) : χ g = 1 := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  let ψ : Ω ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K Ω (AlgebraicClosure K)
  set e := ψ.symm.autCongrContinuousMulEquiv
  set χ' : Field.absoluteGaloisGroup K →ₜ* G := χ.comp e.toContinuousMonoidHom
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
    refine PadicAlgCl.lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver K χ ψ _ hB
      ?_
    by_cases hv : v ∈ S
    · exact Or.inl (hD v hv B hB)
    · refine Or.inr ⟨hI v hv B hB, ?_⟩
      rw [coe_unitsProj_apply]
      exact mem_sIntegralUnits_iff.mp hy v hv
  have hle : sIntegralUnits (𝓞 K) K S ⊔ (unitEmbedding (𝓞 K) K).range ≤ θ.toMonoidHom.ker :=
    sup_le (fun y hy ↦ hU y hy) (by rintro _ ⟨x, rfl⟩; exact hP x)
  -- `Art_K` is onto, so `χ` is determined by `θ`, which is trivial
  let g' : Field.absoluteGaloisGroup K := e.symm g
  obtain ⟨b, hb⟩ :=
    surjective_finiteIdeleArtinMap K (g' : Field.absoluteGaloisGroupAbelianization K)
  have h : θ b = 1 := hle (hS ▸ Subgroup.mem_top b)
  rw [hθ, hb, TopologicalAbelianization.lift_mk] at h
  rw [← e.apply_symm_apply g, ← h]
  exact ContinuousMonoidHom.comp_toFun χ e.toContinuousMonoidHom g'

end TauCeti.ClassFieldTheory

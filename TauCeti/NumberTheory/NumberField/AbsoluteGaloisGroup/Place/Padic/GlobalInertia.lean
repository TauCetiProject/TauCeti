/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding

/-!
# Inertia and decomposition groups through the global Artin map

Let `E` be a number field, `v` a finite place of `E` and `Q` a prime of the integral closure of
`𝓞 E` in `Eᵃˡᵍ` above `v`. Consider the global Artin map `Art_E` on the finite ideles concentrated
at `v`. A character of `G_E` that is trivial at the Artin symbols of the local units at `v` is
trivial on the inertia group of `Q`, and every Artin symbol of such an idele is the class of an
element of the decomposition group of `Q`.

## Main statements

* `TauCeti.GaloisRep.inertiaGroup_le_ker_of_finiteIdeleArtinMap`: a character of `G_E` that is
  trivial at the Artin symbols of the local units at `v` is trivial on the inertia group of `Q`.
* `TauCeti.GaloisRep.exists_mem_decompositionGroup_mk_eq_finiteIdeleArtinMap`: the Artin symbol of a
  finite idele concentrated at `v` is the class of an element of the decomposition group of `Q`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory FiniteAdeleRing
open scoped Pointwise

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E]

/-- `ValuationSubring.exists_padicEmbedding_of_liesOver` with the residue characteristic `p`
abstracted, so that `v` can be substituted by the place that the embedding induces. -/
private theorem exists_padicEmbedding_padicPrime_eq (v : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure E →+* PadicAlgCl p),
      (PadicAlgCl.integerValuationSubring p).comap e =
        Q.valuationSubringAtPrime (AlgebraicClosure E) ∧
        (e.comp (algebraMap E (AlgebraicClosure E))).padicPrime p = v :=
  ⟨_, ⟨CharP.prime_ringChar _⟩, ValuationSubring.exists_padicEmbedding_of_liesOver v Q⟩

/-- **Inertia from local units.** Let `χ` be a character of `G_E` that is trivial at every
representative of the global Artin symbol of a finite idele concentrated at the finite place `v`
with component a unit of the valuation ring of `E_v`. Then `χ` is trivial on the inertia group of
every prime of the integral closure of `𝓞 E` in `Eᵃˡᵍ` above `v`. -/
theorem inertiaGroup_le_ker_of_finiteIdeleArtinMap {M : Type*} [Monoid M]
    (χ : Field.absoluteGaloisGroup E →* M) {v : HeightOneSpectrum (𝓞 E)}
    (h : ∀ x : (v.adicCompletion E)ˣ, Valued.v (x : v.adicCompletion E) = 1 →
      ∀ g : Field.absoluteGaloisGroup E, (g : Field.absoluteGaloisGroupAbelianization E) =
        finiteIdeleArtinMap E (unitsOfAdicCompletion E v x) → χ g = 1)
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    inertiaGroup E Q ≤ χ.ker := by
  -- a `p`-adic embedding `e` inducing `Q`, with `v` replaced by the place induced by `e`
  obtain ⟨p, _, e, he, rfl⟩ := exists_padicEmbedding_padicPrime_eq v Q
  intro τ hτ
  -- `I_Q` is the image of the inertia subgroup of the place of `Eᵃˡᵍ` given by `e`
  rw [inertiaGroup_eq_map_inertiaSubgroup, ← he] at hτ
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hτ
  -- `g` is the local Artin symbol of a unit, which is the global symbol of its idele
  obtain ⟨u, hu, hArt⟩ := PadicAlgCl.exists_valuation_eq_one_and_geometricArtinMapAt_eq E e hg
  refine h u ((ValuativeRel.isEquiv (ValuativeRel.valuation _) Valued.v).eq_one_iff_eq_one.mp hu)
    _ ?_
  rw [PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq E e
    AlgEquiv.refl hArt, AlgEquiv.autCongr_refl, MulEquiv.refl_apply]
  -- both sides are the class of `g`: the inclusion of the decomposition subgroup is the coercion
  rfl

/-- **Artin symbols at a place lie in the decomposition group.** For a prime `Q` of the integral
closure of `𝓞 E` in `Eᵃˡᵍ` above the finite place `v`, the global Artin symbol of a finite idele
concentrated at `v` is the class of an element of the decomposition group of `Q`. -/
theorem exists_mem_decompositionGroup_mk_eq_finiteIdeleArtinMap {v : HeightOneSpectrum (𝓞 E)}
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] (x : (v.adicCompletion E)ˣ) :
    ∃ g ∈ decompositionGroup E Q, (g : Field.absoluteGaloisGroupAbelianization E) =
      finiteIdeleArtinMap E (unitsOfAdicCompletion E v x) := by
  obtain ⟨p, _, e, he, rfl⟩ := exists_padicEmbedding_padicPrime_eq v Q
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (PadicAlgCl.geometricArtinMapAt E e x)
  refine ⟨(g : Gal(AlgebraicClosure E/E)), ?_, ?_⟩
  · rw [decompositionGroup_eq_decompositionSubgroup, ← he]
    exact g.property
  · rw [PadicAlgCl.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_geometricArtinMapAt_eq E e
      AlgEquiv.refl hg.symm, AlgEquiv.autCongr_refl, MulEquiv.refl_apply]

end TauCeti.GaloisRep

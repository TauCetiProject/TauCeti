/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility

/-!
# The product of local Artin symbols

For a finite Galois extension `L/K` of number fields, the local Artin symbols of an idele
multiply to its global Artin symbol in the abelianization of `Gal(L/K)`. This is the group-valued
form of `TauCeti.ClassFieldTheory.apply_globalArtinMap_eq_finsum`. The finite-place factors
have finite multiplicative support because units have trivial symbol at unramified places.

For a principal idele the product is one. Evaluating this identity on radicals gives Hilbert's
product formula without choosing coordinates on the roots of unity.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Example 5.4.
-/

public section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField

variable (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The finite local Artin symbols of an idele are trivial at all but finitely many places. -/
theorem hasFiniteMulSupport_localArtinAt (x : IdeleGroup (𝓞 K) K) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      localArtinAt K L v (v.ideleFiniteCoord x) := by
  refine hasFiniteMulSupport_iff_eventually_eq_one.mpr ?_
  have hx := FiniteAdeleRing.eventually_valued_coe_units_apply_eq_one
    (IdeleGroup.toFiniteIdele (𝓞 K) K x)
  filter_upwards [hx,
    (NumberField.ramifiedSupport K L).finite_toSet.compl_mem_cofinite] with v hv hur
  obtain ⟨w, hw, hw'⟩ := NumberField.exists_liesOver_isUnramifiedAt_of_notMem_finset
    (NumberField.ramifiedSupport K L) (Finset.Subset.refl _) v hur
  refine localArtinAt_eq_one_of_normalizedValuation_eq_one v w <|
    (normalizedValuation_eq_one_iff _).2 <| (mem_unitFiltration_zero _).1 <|
      v.mem_unitFiltration_zero_adicCompletion_iff.mpr ?_
  simpa only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_toFiniteIdele] using hv

/-- The global Artin symbol of an idele is the product of its finite and infinite local symbols
in the abelianization of the Galois group. -/
theorem globalArtinMap_eq_ofMul_finprod_mul_prod (ι : L →ₐ[K] SeparableClosure K)
    (x : IdeleGroup (𝓞 K) K) :
    globalArtinMap K L ι (.ofMul (x : IdeleClassGroup (𝓞 K) K)) =
      .ofMul ((∏ᶠ v, localArtinAt K L v (v.ideleFiniteCoord x)) *
        ∏ w, infiniteLocalArtinAt K L w (w.ideleInfiniteCoord x)) := by
  refine sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_)
  let ψ : Additive (Group.Abelianization Gal(L/K)) →+ AddCircle (1 : ℚ) := χ
  have hf := hasFiniteMulSupport_localArtinAt K L x
  have h := apply_globalArtinMap_eq_finsum K L ι ψ x
  -- Evaluate both finite-place expressions on the support before applying the character.
  have hs := Function.support_comp_subset (map_zero ψ) fun v : HeightOneSpectrum (𝓞 K) ↦
    Additive.ofMul (localArtinAt K L v (v.ideleFiniteCoord x))
  rw [Function.comp_def] at hs
  rw [finsum_eq_sum_of_support_subset_of_finite _ hs hf] at h
  rw [map_sub, sub_eq_zero, finprod_eq_prod _ hf]
  simp only [ofMul_mul, ofMul_prod, map_add, map_sum]
  exact h

/-- **Artin reciprocity for principal ideles.** The product of the local Artin symbols of a
nonzero element of `K` is trivial in the abelianization of `Gal(L/K)`. -/
theorem finprod_localArtinAt_mul_prod_infiniteLocalArtinAt_eq_one (a : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), localArtinAt K L v
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)) *
    (∏ w : InfinitePlace K, infiniteLocalArtinAt K L w
      (Units.map (algebraMap K w.Completion).toMonoidHom a)) = 1 := by
  have h := globalArtinMap_eq_ofMul_finprod_mul_prod K L IsSepClosed.lift
    (IdeleGroup.unitEmbedding (𝓞 K) K a)
  rw [globalArtinMap_principal, eq_comm, ofMul_eq_zero] at h
  simpa only [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
    InfinitePlace.ideleInfiniteCoord_unitEmbedding] using h

end TauCeti.ClassFieldTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# The global Artin map on finite ideles

For a number field `K`, `TauCeti.ClassFieldTheory.finiteIdeleArtinMap K` is the global Artin map
`Art_K : 𝔸_{K,f}^× → G_K^ab` on the finite ideles: the absolute global Artin map
`absoluteGlobalArtinMap K` evaluated on the idele with the given finite components and all
archimedean components `1`, composed with inversion (the geometric normalisation). It is
continuous (`continuous_finiteIdeleArtinMap`), and its restriction to a finite Galois extension
`L/K` is the inverse of the finite global Artin symbol
(`decompositionRestrict_finiteIdeleArtinMap`).

On the finite idele of `x ∈ Kˣ` it is the product of the Artin symbols `c_w` of `-1` at the real
places `w` where `x` is negative (`finiteIdeleArtinMap_unitEmbedding`): the absolute Artin map is
trivial on `Kˣ` and on the identity component of the idele class group, which contains the ideles
concentrated at a complex place and the positive ones concentrated at a real place. This is the
reciprocity law on finite ideles:

* `finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive`: `Art_K` kills totally positive
  elements;
* `map_finiteIdeleArtinMap_unitEmbedding_eq_one`: a homomorphism killing every `c_w` kills
  `Art_K(x)` for every `x ∈ Kˣ`;
* `map_finiteIdeleArtinMap_unitEmbedding_eq_one_iff`: a homomorphism taking the same nontrivial
  value on every `c_w` kills `Art_K(x)` if and only if `N_{K/ℚ}(x) > 0`.

The last uses the sign of the norm, `NumberField.norm_pos_iff_even_card_negativeRealPlaces`:
`N_{K/ℚ}(x)` is positive exactly when `x` is negative at an even number of real places.

## Provenance

The statements follow `New.continuous_artinMap` in `src/Lib/ClassField/Global/ArtinMap.lean` and
`New.artinMap_principalIdele_eq_one_of_isTotallyPositive`,
`New.abelianLift_artinMap_principalIdele_eq_one` and
`New.abelianLift_artinMap_principalIdele_eq_one_iff` in
`src/Lib/ClassField/Global/ArtinReciprocity.lean` of the community Riemann hypothesis project,
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0,
descended from `lsernau/grh-lean`). The proofs there run through that project's own Artin map;
the proofs here are new, on Tau Ceti's global class formation.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-- The global Artin map `Art_K : 𝔸_{K,f}^× → G_K^ab` on the finite ideles of a number field, in
the geometric normalisation: the inverse of the absolute global Artin symbol of the idele with the
given finite components and all archimedean components `1`. -/
def finiteIdeleArtinMap :
    (FiniteAdeleRing (𝓞 K) K)ˣ →* Field.absoluteGaloisGroupAbelianization K :=
  ((absoluteGlobalArtinMap K).comp
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      (IdeleGroup.ofFiniteIdele (𝓞 K) K)))⁻¹

/-- The global Artin symbol of a finite idele `a` is the inverse of the absolute global Artin
symbol of the idele class of `a` with archimedean components `1`. -/
theorem finiteIdeleArtinMap_apply (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdeleArtinMap K a =
      (absoluteGlobalArtinMap K (IdeleGroup.ofFiniteIdele (𝓞 K) K a : IdeleClassGroup (𝓞 K) K))⁻¹ :=
  -- Both sides unfold to the pointwise inverse of the composite defining `finiteIdeleArtinMap`.
  (rfl)

/-- The global Artin map on finite ideles is continuous. -/
theorem continuous_finiteIdeleArtinMap : Continuous (finiteIdeleArtinMap K) :=
  ((continuous_absoluteGlobalArtinMap K).comp
    (QuotientGroup.continuous_mk.comp (IdeleGroup.continuous_ofFiniteIdele (𝓞 K) K))).inv

open scoped IsMulCommutative in
/-- Restricted to a finite Galois extension `L/K`, the global Artin symbol of a finite idele `a`
is the inverse of the finite global Artin symbol, for the canonical embedding `IsSepClosed.lift`,
of the idele class of `a` with archimedean components `1`. -/
@[simp]
theorem decompositionRestrict_finiteIdeleArtinMap (L : Type*) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    decompositionRestrict K K L (finiteIdeleArtinMap K a) =
      (globalArtinMap K L IsSepClosed.lift
        (.ofMul (IdeleGroup.ofFiniteIdele (𝓞 K) K a : IdeleClassGroup (𝓞 K) K))).toMul⁻¹ := by
  rw [finiteIdeleArtinMap_apply, map_inv, decompositionRestrict_absoluteGlobalArtinMap_apply]

variable {K}

/-- **Reciprocity on finite ideles.** The global Artin map takes the finite idele of `x ∈ Kˣ` to
the product of the absolute global Artin symbols of `-1` at the real places where `x` is
negative. -/
theorem finiteIdeleArtinMap_unitEmbedding (x : Kˣ) :
    finiteIdeleArtinMap K (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) =
      ∏ w ∈ negativeRealPlaces (x : K),
        absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1)) := by
  classical
  -- The class of the principal idele of `x` is trivial, and that idele is its archimedean
  -- components times its finite part.
  have hprincipal :
      (IdeleGroup.unitEmbedding (𝓞 K) K x : IdeleClassGroup (𝓞 K) K) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  have hsplit := congrArg (fun z : IdeleGroup (𝓞 K) K ↦ absoluteGlobalArtinMap K z)
    (IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele (IdeleGroup.unitEmbedding (𝓞 K) K x))
  simp only [hprincipal, map_one, QuotientGroup.mk_mul, QuotientGroup.mk_prod, map_mul,
    map_prod, IdeleGroup.toFiniteIdele_unitEmbedding,
    InfinitePlace.ideleInfiniteCoord_unitEmbedding] at hsplit
  -- At a real place, the coordinate of the principal idele has the real embedding of `x`.
  have hcoord (w : InfinitePlace K) (hw : w.IsReal) :
      Completion.extensionEmbeddingOfIsReal hw
          (Units.map (algebraMap K w.Completion : K →* w.Completion) x : w.Completion) =
        embedding_of_isReal hw (x : K) := by
    simp [Units.coe_map]
  rw [finiteIdeleArtinMap_apply, ← eq_inv_of_mul_eq_one_left hsplit]
  -- Off the negative real places the symbols are trivial, and on them they are those of `-1`.
  refine (Finset.prod_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm.trans
    (Finset.prod_congr rfl fun w hw ↦ ?_)
  · refine absoluteGlobalArtinMap_ofCompletion_eq_one w
      (Units.map (algebraMap K w.Completion : K →* w.Completion) x) fun hwr ↦ ?_
    rw [hcoord w hwr]
    exact lt_of_le_of_ne (not_lt.mp fun h ↦ hw (mem_negativeRealPlaces.mpr ⟨hwr, h⟩))
      ((map_ne_zero _).mpr x.ne_zero).symm
  · obtain ⟨hw, hneg⟩ := mem_negativeRealPlaces.mp hw
    exact absoluteGlobalArtinMap_ofCompletion_eq_ofCompletion_neg_one hw
      (Units.map (algebraMap K w.Completion : K →* w.Completion) x) (hcoord w hw ▸ hneg)

/-- **Reciprocity for totally positive elements.** The global Artin map kills the finite idele of
a totally positive `x ∈ Kˣ`. -/
theorem finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive {x : Kˣ}
    (hx : IsTotallyPositive (x : K)) :
    finiteIdeleArtinMap K (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1 := by
  rw [finiteIdeleArtinMap_unitEmbedding, hx.negativeRealPlaces_eq_empty, Finset.prod_empty]

/-- **Reciprocity, character form.** A homomorphism on `G_K^ab` that kills the absolute global
Artin symbol of `-1` at every real place kills the global Artin symbol of the finite idele of
every `x ∈ Kˣ`. -/
theorem map_finiteIdeleArtinMap_unitEmbedding_eq_one {M : Type*} [Monoid M]
    (χ : Field.absoluteGaloisGroupAbelianization K →* M)
    (hχ : ∀ w : InfinitePlace K, w.IsReal →
      χ (absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1))) = 1)
    (x : Kˣ) :
    χ (finiteIdeleArtinMap K (FiniteAdeleRing.unitEmbedding (𝓞 K) K x)) = 1 := by
  rw [finiteIdeleArtinMap_unitEmbedding]
  -- The values of `χ` need not commute in `M`, so argue factor by factor in the source.
  exact Finset.prod_induction _ (fun g ↦ χ g = 1)
    (fun a b ha hb ↦ by rw [map_mul, ha, hb, one_mul]) (map_one χ)
    fun w hw ↦ hχ w (mem_negativeRealPlaces.mp hw).1

/-- **The sign law.** Let a homomorphism on `G_K^ab` take the same nontrivial value on the
absolute global Artin symbol of `-1` at every real place. It kills the global Artin symbol of the
finite idele of `x ∈ Kˣ` if and only if `N_{K/ℚ}(x) > 0`. -/
theorem map_finiteIdeleArtinMap_unitEmbedding_eq_one_iff {M : Type*} [Monoid M]
    (χ : Field.absoluteGaloisGroupAbelianization K →* M) {ε : M} (hε : ε ≠ 1)
    (hχ : ∀ w : InfinitePlace K, w.IsReal →
      χ (absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1))) = ε)
    (x : Kˣ) :
    χ (finiteIdeleArtinMap K (FiniteAdeleRing.unitEmbedding (𝓞 K) K x)) = 1 ↔
      0 < Algebra.norm ℚ (x : K) := by
  classical
  -- Each Artin symbol of `-1` at a negative real place contributes a factor `ε`.
  have hpow (s : Finset (InfinitePlace K)) (hs : ∀ w ∈ s, w.IsReal) :
      χ (∏ w ∈ s, absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1))) =
        ε ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert w s hws ih =>
      rw [Finset.prod_insert hws, map_mul, hχ w (hs w (Finset.mem_insert_self w s)),
        ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv), Finset.card_insert_of_notMem hws,
        pow_succ']
  rw [norm_pos_iff_even_card_negativeRealPlaces x.ne_zero, finiteIdeleArtinMap_unitEmbedding,
    hpow _ fun w hw ↦ (mem_negativeRealPlaces.mp hw).1]
  -- Without negative real places both sides hold; otherwise `ε` has order two, as the image of
  -- an element of order dividing two.
  obtain ⟨w, hw⟩ | h0 := (negativeRealPlaces (x : K)).eq_empty_or_nonempty.symm
  · have hε2 : ε ^ 2 = 1 := by
      rw [← hχ w (mem_negativeRealPlaces.mp hw).1, ← map_pow,
        absoluteGlobalArtinMap_ofCompletion_neg_one_sq, map_one]
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_eq_prime hε2 hε, even_iff_two_dvd]
  · simp [h0]

end TauCeti.ClassFieldTheory

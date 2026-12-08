/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.Topology.Algebra.Group.Connected

/-!
# The global Artin map on finite ideles

For a number field `K`, `TauCeti.ClassFieldTheory.finiteIdeleArtinMap K` is the global Artin map
`Art_K : 𝔸_{K,f}^× → G_K^ab` on the finite ideles: the absolute global Artin map
`absoluteGlobalArtinMap K` evaluated on the idele with the given finite components and all
archimedean components `1`, composed with inversion (the geometric normalisation). It is
continuous (`continuous_finiteIdeleArtinMap`).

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

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- The real places at which an element of a number field is negative. -/
def negativeRealPlaces (x : K) : Finset (InfinitePlace K) :=
  Finset.univ.filter fun w ↦ ∃ hw : w.IsReal, embedding_of_isReal hw x < 0

/-- A place is a negative real place of `x` when it is real and its real embedding takes `x` to a
negative number. -/
theorem mem_negativeRealPlaces {x : K} {w : InfinitePlace K} :
    w ∈ negativeRealPlaces x ↔ ∃ hw : w.IsReal, embedding_of_isReal hw x < 0 := by
  classical
  simp [negativeRealPlaces]

/-- **The sign of the norm.** The norm `N_{K/ℚ}(x)` of a nonzero element is positive exactly when
`x` is negative at an even number of real places. -/
theorem norm_pos_iff_even_card_negativeRealPlaces {x : K} (hx : x ≠ 0) :
    0 < Algebra.norm ℚ x ↔ Even (negativeRealPlaces x).card := by
  classical
  -- The contribution of a place: the real embedding at a real place, `w x ^ 2` at a complex one.
  let f : InfinitePlace K → ℝ := fun w ↦ if hw : w.IsReal then embedding_of_isReal hw x else w x ^ 2
  have hfr {w : InfinitePlace K} (hw : w.IsReal) : f w = embedding_of_isReal hw x := by
    simp [f, hw]
  have hfc {w : InfinitePlace K} (hw : ¬ w.IsReal) : f w = w x ^ 2 := by simp [f, hw]
  have hnorm : ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ w, f w := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ),
      TauCeti.NumberField.algebraMap_norm_eq_prod_embeddings,
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ ↦ φ x),
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    by_cases hw : w.IsReal
    · -- A real place has the single embedding `embedding w` above it.
      have hcard : (Finset.univ.filter fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by
        rw [InfinitePlace.card_filter_mk_eq, hw.mult_eq_one]
      obtain ⟨φ, hφ⟩ := Finset.card_eq_one.mp hcard
      have hφw : φ = embedding w := by
        have hmem : embedding w ∈ Finset.univ.filter fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = w := by
          simp
        rw [hφ, Finset.mem_singleton] at hmem
        exact hmem.symm
      rw [hφ, Finset.prod_singleton, hφw, hfr hw, embedding_of_isReal_apply hw]
    · -- A complex place has the conjugate pair `embedding w`, `conj (embedding w)` above it.
      have hne : embedding w ≠ ComplexEmbedding.conjugate (embedding w) := fun h ↦
        hw (isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h.symm))
      have hsub : ({embedding w, ComplexEmbedding.conjugate (embedding w)} : Finset (K →+* ℂ)) ⊆
          Finset.univ.filter fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = w := by
        intro φ hφ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hφ
        rcases hφ with rfl | rfl <;> simp
      have hcard : (Finset.univ.filter fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = w).card = 2 := by
        rw [InfinitePlace.card_filter_mk_eq, (not_isReal_iff_isComplex.mp hw).mult_eq_two]
      rw [(Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm,
        Finset.prod_pair hne, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_embedding_eq, hfc hw, Complex.ofReal_pow]
  -- Each contribution is `±|f w|`, with the sign `-` exactly at the negative real places.
  have hsplit : ∏ w, f w = (-1) ^ (negativeRealPlaces x).card * ∏ w, |f w| := by
    have hf (w : InfinitePlace K) :
        f w = (if w ∈ negativeRealPlaces x then -1 else 1) * |f w| := by
      split_ifs with h
      · obtain ⟨hw, hneg⟩ := mem_negativeRealPlaces.mp h
        rw [hfr hw, abs_of_neg hneg, neg_one_mul, neg_neg]
      · rw [one_mul, eq_comm, abs_eq_self]
        by_cases hw : w.IsReal
        · exact hfr hw ▸ not_lt.mp fun hneg ↦ h (mem_negativeRealPlaces.mpr ⟨hw, hneg⟩)
        · exact hfc hw ▸ sq_nonneg _
    rw [Finset.prod_congr rfl fun w _ ↦ hf w, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const]
  have habs : 0 < ∏ w, |f w| := Finset.prod_pos fun w _ ↦ abs_pos.mpr <| by
    by_cases hw : w.IsReal
    · simpa [hfr hw] using hx
    · simpa [hfc hw] using hx
  rw [← Rat.cast_pos (K := ℝ), hnorm, hsplit, mul_pos_iff_of_pos_right habs]
  rcases Nat.even_or_odd (negativeRealPlaces x).card with h | h
  · simp [h.neg_one_pow, h]
  · simp [h.neg_one_pow, Nat.not_even_iff_odd.mpr h]

end NumberField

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

variable {K}

/-- The absolute global Artin map kills the class of an idele concentrated at an infinite place
whose component is positive if the place is real. -/
theorem absoluteGlobalArtinMap_ofCompletion_eq_one (w : InfinitePlace K) (u : w.Completionˣ)
    (hu : ∀ hw : w.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hw u) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w u) = 1 :=
  absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent K <|
    Subgroup.map_connectedComponentOfOne_le (f := QuotientGroup.mk' _) QuotientGroup.continuous_mk
      ⟨_, TauCeti.GlobalNumberFields.ofCompletion_mem_connectedComponentOfOne w u hu, rfl⟩

/-- The absolute global Artin symbol of `-1` at an infinite place has order dividing two. -/
theorem absoluteGlobalArtinMap_ofCompletion_neg_one_sq (w : InfinitePlace K) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1)) ^ 2 = 1 := by
  rw [← map_pow, ← map_pow, neg_one_sq, map_one, map_one]

/-- At a real place, the absolute global Artin symbol of a negative idele concentrated there is
the symbol of `-1`. -/
theorem absoluteGlobalArtinMap_ofCompletion_eq_neg_one {w : InfinitePlace K} (hw : w.IsReal)
    (u : w.Completionˣ) (hu : Completion.extensionEmbeddingOfIsReal hw u < 0) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w u) =
      absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1)) := by
  have h := absoluteGlobalArtinMap_ofCompletion_eq_one w (-u) fun hw' ↦ by
    rw [Units.val_neg, map_neg]
    exact neg_pos.mpr hu
  rw [← neg_one_mul, map_mul, map_mul] at h
  -- The symbol of `-1` is its own inverse.
  exact (eq_inv_of_mul_eq_one_right h).trans
    (inv_eq_of_mul_eq_one_right
      ((sq _).symm.trans (absoluteGlobalArtinMap_ofCompletion_neg_one_sq w)))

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
  rw [finiteIdeleArtinMap_apply, ← eq_inv_of_mul_eq_one_left hsplit,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ negativeRealPlaces (x : K)),
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Off the negative real places the symbols are trivial, and on them they are those of `-1`.
  refine (congrArg₂ (· * ·) (Finset.prod_congr rfl fun w hw ↦ ?_)
    (Finset.prod_eq_one fun w hw ↦ ?_)).trans (mul_one _)
  · obtain ⟨hw, hneg⟩ := mem_negativeRealPlaces.mp hw
    refine absoluteGlobalArtinMap_ofCompletion_eq_neg_one hw _ ?_
    simpa [Units.coe_map] using hneg
  · refine absoluteGlobalArtinMap_ofCompletion_eq_one w _ fun hwr ↦ ?_
    have hnot : ¬ embedding_of_isReal hwr (x : K) < 0 := fun h ↦
      (Finset.mem_filter.mp hw).2 (mem_negativeRealPlaces.mpr ⟨hwr, h⟩)
    have hx : embedding_of_isReal hwr (x : K) ≠ 0 := by simp
    simpa [Units.coe_map] using lt_of_le_of_ne (not_lt.mp hnot) hx.symm

/-- **Reciprocity for totally positive elements.** The global Artin map kills the finite idele of
a totally positive `x ∈ Kˣ`. -/
theorem finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive {x : Kˣ}
    (hx : IsTotallyPositive (x : K)) :
    finiteIdeleArtinMap K (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1 := by
  rw [finiteIdeleArtinMap_unitEmbedding, Finset.prod_eq_one fun w hw ↦ ?_]
  obtain ⟨hw, hneg⟩ := mem_negativeRealPlaces.mp hw
  exact ((isTotallyPositive_iff.mp hx w hw).not_gt hneg).elim

/-- **Reciprocity, character form.** A homomorphism on `G_K^ab` that kills the absolute global
Artin symbol of `-1` at every real place kills the global Artin symbol of the finite idele of
every `x ∈ Kˣ`. -/
theorem map_finiteIdeleArtinMap_unitEmbedding_eq_one {M : Type*} [CommMonoid M]
    (χ : Field.absoluteGaloisGroupAbelianization K →* M)
    (hχ : ∀ w : InfinitePlace K, w.IsReal →
      χ (absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1))) = 1)
    (x : Kˣ) :
    χ (finiteIdeleArtinMap K (FiniteAdeleRing.unitEmbedding (𝓞 K) K x)) = 1 := by
  rw [finiteIdeleArtinMap_unitEmbedding, map_prod]
  exact Finset.prod_eq_one fun w hw ↦ hχ w (mem_negativeRealPlaces.mp hw).1

/-- **The sign law.** Let a homomorphism on `G_K^ab` take the same nontrivial value on the
absolute global Artin symbol of `-1` at every real place. It kills the global Artin symbol of the
finite idele of `x ∈ Kˣ` if and only if `N_{K/ℚ}(x) > 0`. -/
theorem map_finiteIdeleArtinMap_unitEmbedding_eq_one_iff {M : Type*} [CommMonoid M]
    (χ : Field.absoluteGaloisGroupAbelianization K →* M) {ε : M} (hε : ε ≠ 1)
    (hχ : ∀ w : InfinitePlace K, w.IsReal →
      χ (absoluteGlobalArtinMap K (IdeleClassGroup.ofCompletion (𝓞 K) K w (-1))) = ε)
    (x : Kˣ) :
    χ (finiteIdeleArtinMap K (FiniteAdeleRing.unitEmbedding (𝓞 K) K x)) = 1 ↔
      0 < Algebra.norm ℚ (x : K) := by
  rw [norm_pos_iff_even_card_negativeRealPlaces x.ne_zero, finiteIdeleArtinMap_unitEmbedding,
    map_prod, Finset.prod_congr rfl fun w hw ↦ hχ w (mem_negativeRealPlaces.mp hw).1,
    Finset.prod_const]
  -- Without negative real places both sides hold; otherwise `ε` has order two, as the image of
  -- an element of order dividing two.
  obtain ⟨w, hw⟩ | h0 := (negativeRealPlaces (x : K)).eq_empty_or_nonempty.symm
  · have hε2 : ε ^ 2 = 1 := by
      rw [← hχ w (mem_negativeRealPlaces.mp hw).1, ← map_pow,
        absoluteGlobalArtinMap_ofCompletion_neg_one_sq, map_one]
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_eq_prime hε2 hε, even_iff_two_dvd]
  · simp [h0]

end TauCeti.ClassFieldTheory

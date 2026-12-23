/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ArtinMap
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdentityComponent.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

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

Since every idele is a principal idele, times an element of the identity component, times an
idele with trivial infinite components, `Art_K` has the same image on finite ideles as the
absolute global Artin map on `C_K` (`range_finiteIdeleArtinMap`), hence has dense image in
`G_K^ab` (`denseRange_finiteIdeleArtinMap`). Moreover, since `Ô^× · K_+^×` has finite index in
`𝔸_{K,f}^×` and `Art_K` kills `K_+^×`, `Art_K` already maps a compact subset of `𝔸_{K,f}^×` onto
`G_K^ab` (`exists_isCompact_surjOn_finiteIdeleArtinMap`) and is in particular surjective
(`surjective_finiteIdeleArtinMap`). So every open subgroup of `G_K^ab` is the kernel of the
restriction to a finite abelian extension of `K`
(`OpenSubgroup.exists_ker_decompositionRestrict_eq`). The restriction of `Art_K` to a finite
normal extension `L/K` is onto `Gal(L/K)^ab`
(`surjective_decompositionRestrict_comp_finiteIdeleArtinMap`) and continuous for any topology on
`Gal(L/K)^ab` (`continuous_decompositionRestrict_comp_finiteIdeleArtinMap`).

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
  rw [finiteIdeleArtinMap_apply, ← eq_inv_of_mul_eq_one_left hsplit,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ negativeRealPlaces (x : K)),
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- Off the negative real places the symbols are trivial, and on them they are those of `-1`.
  refine (congrArg₂ (· * ·) (Finset.prod_congr rfl fun w hw ↦ ?_)
    (Finset.prod_eq_one fun w hw ↦ ?_)).trans (mul_one _)
  · obtain ⟨hw, hneg⟩ := mem_negativeRealPlaces.mp hw
    refine absoluteGlobalArtinMap_ofCompletion_eq_ofCompletion_neg_one hw _ ?_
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

variable (K) in
/-- **The global Artin map has the same image on finite ideles as on `C_K`.** Modulo `Kˣ` and
the identity component of the ideles, which the absolute global Artin map does not see, every
idele has trivial infinite components
(`IdeleGroup.exists_mem_connectedComponentOfOne_and_unitEmbedding_mul_mul_ofFiniteIdele_eq`). -/
theorem range_finiteIdeleArtinMap :
    (finiteIdeleArtinMap K).range = (absoluteGlobalArtinMap K).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (map_inv _ _).trans (finiteIdeleArtinMap_apply K a).symm⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨z, d, a, hd, -, rfl⟩ :=
      IdeleGroup.exists_mem_connectedComponentOfOne_and_unitEmbedding_mul_mul_ofFiniteIdele_eq y
    -- The principal factor and the identity-component factor have trivial Artin symbol.
    have hd' : absoluteGlobalArtinMap K (d : IdeleClassGroup (𝓞 K) K) = 1 :=
      absoluteGlobalArtinMap_eq_one_of_mem_connectedComponent K <|
        Subgroup.map_connectedComponentOfOne_le (f := QuotientGroup.mk' _)
          QuotientGroup.continuous_mk ⟨d, hd, rfl⟩
    have hz : (IdeleGroup.unitEmbedding (𝓞 K) K z : IdeleClassGroup (𝓞 K) K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
    exact ⟨a⁻¹, by simp [finiteIdeleArtinMap_apply, hz, hd']⟩

variable (K) in
/-- **The finite-idele Artin map has dense image in `G_K^ab`.** -/
theorem denseRange_finiteIdeleArtinMap : DenseRange (finiteIdeleArtinMap K) := by
  rw [DenseRange, ← MonoidHom.coe_range, range_finiteIdeleArtinMap, MonoidHom.coe_range]
  exact denseRange_absoluteGlobalArtinMap K

variable (K) in
/-- **Compact surjectivity of the finite-idele Artin map.** There is a compact subset
`S ⊆ 𝔸_{K,f}^×` that `finiteIdeleArtinMap K` maps onto `G_K^ab`. -/
theorem exists_isCompact_surjOn_finiteIdeleArtinMap :
    ∃ S : Set (FiniteAdeleRing (𝓞 K) K)ˣ,
      IsCompact S ∧ Set.SurjOn (finiteIdeleArtinMap K) S Set.univ := by
  set U := FiniteAdeleRing.integralUnits (𝓞 K) K
  set Ppos := totallyPositiveUnits.map (FiniteAdeleRing.unitEmbedding (𝓞 K) K)
  set H₀ : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ := U ⊔ Ppos
  have hH₀_open : IsOpen (H₀ : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Subgroup.isOpen_mono le_sup_left (TauCeti.isOpen_integralUnits (𝓞 K) K)
  have hH₀_fin : H₀.FiniteIndex :=
    finiteIndex_of_isOpen_of_totallyPositiveUnits_le hH₀_open fun x hx ↦
      Subgroup.mem_sup_right ⟨x, hx, rfl⟩
  have : Finite ((FiniteAdeleRing (𝓞 K) K)ˣ ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
  let S : Set (FiniteAdeleRing (𝓞 K) K)ˣ :=
    ⋃ q : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ H₀, (q.out * ·) '' (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
  have hS_compact : IsCompact S :=
    isCompact_iUnion fun q ↦
      (TauCeti.isCompact_integralUnits (𝓞 K) K).image (continuous_const_mul q.out)
  have hS_range : finiteIdeleArtinMap K '' S = Set.range (finiteIdeleArtinMap K) := by
    refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨a, rfl⟩
    let q : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ H₀ := a
    have hq : q.out⁻¹ * a ∈ H₀ := (QuotientGroup.eq).mp (QuotientGroup.out_eq' q)
    obtain ⟨u, hu, p, hp, hup⟩ := Subgroup.mem_sup.mp hq
    obtain ⟨x, hx_pos, rfl⟩ := hp
    have ha_eq : a = q.out * u * FiniteAdeleRing.unitEmbedding (𝓞 K) K x := by
      rw [mul_assoc, hup, mul_inv_cancel_left]
    refine ⟨q.out * u, Set.mem_iUnion.mpr ⟨q, u, hu, rfl⟩, ?_⟩
    rw [ha_eq, map_mul (finiteIdeleArtinMap K) (q.out * u),
      finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive (mem_totallyPositiveUnits.mp hx_pos),
      mul_one]
  have hclosed : IsClosed (finiteIdeleArtinMap K '' S) :=
    (hS_compact.image (continuous_finiteIdeleArtinMap K)).isClosed
  have huniv : finiteIdeleArtinMap K '' S = Set.univ := by
    rw [← hclosed.closure_eq, hS_range, (denseRange_finiteIdeleArtinMap K).closure_eq]
  exact ⟨S, hS_compact, huniv.ge⟩

variable (K) in
/-- **Surjectivity of the finite-idele Artin map.** For any number field `K`, the global Artin
map `finiteIdeleArtinMap K : 𝔸_{K,f}^× → G_K^ab` is surjective. -/
theorem surjective_finiteIdeleArtinMap : Function.Surjective (finiteIdeleArtinMap K) := by
  obtain ⟨_, _, hS_surj⟩ := exists_isCompact_surjOn_finiteIdeleArtinMap K
  exact hS_surj.surjective

/-- **Open subgroups of `G_K^ab` are kernels of restrictions.** An open subgroup of `G_K^ab` is the
kernel of the restriction to a finite abelian extension of `K`, namely to its class field. -/
theorem _root_.OpenSubgroup.exists_ker_decompositionRestrict_eq
    (U : OpenSubgroup (Field.absoluteGaloisGroupAbelianization K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsAbelianGalois K L),
      (decompositionRestrict K K L).ker = U.toSubgroup := by
  obtain ⟨V, hab, hV⟩ := U.exists_absoluteGlobalArtinMap_mem_iff
  have : IsAbelianGalois K (classField K V) := isAbelianGalois_classField_iff.2 hab
  refine ⟨classField K V, inferInstance, inferInstance, inferInstance, this,
    Subgroup.ext fun g ↦ ?_⟩
  obtain ⟨a, rfl⟩ := surjective_finiteIdeleArtinMap K g
  rw [finiteIdeleArtinMap_apply, inv_mem_iff, inv_mem_iff, MonoidHom.mem_ker,
    decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff,
    ← globalNormSubgroup_eq_range_classField]
  exact (hV _).symm

variable (K) in
/-- **The Artin symbol of `L/K` on finite ideles is surjective.** For a finite normal extension
`L/K` of number fields, every element of `Gal(L/K)^ab` is the restriction to `L` of the global
Artin symbol of a finite idele. -/
theorem surjective_decompositionRestrict_comp_finiteIdeleArtinMap (L : Type*) [Field L]
    [NumberField L] [Algebra K L] [Normal K L] :
    Function.Surjective ((decompositionRestrict K K L).comp (finiteIdeleArtinMap K)) := by
  -- In characteristic zero a normal extension is separable.
  have : IsGalois K L := ⟨⟩
  intro σ
  obtain ⟨c, hc⟩ := surjective_globalArtinMap K L IsSepClosed.lift (.ofMul σ)
  obtain ⟨a, ha⟩ := (range_finiteIdeleArtinMap K).ge ⟨c.toMul, rfl⟩
  refine ⟨a, ?_⟩
  rw [MonoidHom.comp_apply, ha, decompositionRestrict_absoluteGlobalArtinMap_apply, ofMul_toMul,
    hc, toMul_ofMul]

variable (K) in
/-- **Continuity of the Artin symbol of `L/K` on finite ideles.** For any finite normal extension
`L/K` and any topology on `Gal(L/K)^ab`, the composite
`decompositionRestrict K K L ∘ finiteIdeleArtinMap K` is continuous. -/
theorem continuous_decompositionRestrict_comp_finiteIdeleArtinMap (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [TopologicalSpace (Group.Abelianization Gal(L/K))] :
    Continuous ((decompositionRestrict K K L).comp (finiteIdeleArtinMap K)) :=
  ((decompositionRestrict K K L).continuous_of_isOpen_ker
    (isOpen_ker_decompositionRestrict (K := K) (F := K) (L := L))).comp
    (continuous_finiteIdeleArtinMap K)

end TauCeti.ClassFieldTheory

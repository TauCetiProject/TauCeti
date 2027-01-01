/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Adic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.OpenEmbedding
import Mathlib.FieldTheory.PurelyInseparable.Tower
import TauCeti.RingTheory.Norm.CharP

/-!
# Corestriction on `H¹(G, ℤ_ℓ(1))` and the norm of adic Kummer classes

Let `L / K` be a finite extension of fields, separable or not, and `ℓ` a natural number. This file
constructs the corestriction

`cor : H¹(G_L, ℤ_ℓ(1)) → H¹(G_K, ℤ_ℓ(1))`

and proves that, for `ℓ` invertible in `K`, it maps the adic Kummer class of `b ∈ Lˣ` to the adic
Kummer class of the norm of `b`.

An embedding `τ : Kˢ → Lˢ` over `K` identifies `G_L` with an open subgroup of `G_K`, of index the
separable degree of `L / K`, and it identifies the coefficient modules `ℤ_ℓ(1)`. The map `cor` is
the corestriction of this subgroup, multiplied by the inseparable degree `[L : K]_i`. The factor is
needed because the norm of `b` from `L` to the separable closure of `K` in `L` is `b ^ [L : K]_i`.

## Main definitions

* `TauCeti.tateTwistCor ℓ K L`: the map `H¹(G_L, ℤ_ℓ(1)) → H¹(G_K, ℤ_ℓ(1))`.

## Main results

* `TauCeti.tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1`: every embedding `Kˢ → Lˢ`
  computes it.
* `TauCeti.tateTwistCor_explicitMap1`: after the pullback from `G_K` to `G_L` it is multiplication
  by `[L : K]`.
* `TauCeti.tateTwistCor_tateTwistCor`: it is transitive in towers.
* `TauCeti.tateTwistCor_padicTateTwistKummerMap`: the corestriction of an adic Kummer class is the
  adic Kummer class of the norm.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5, for
  corestriction and `cor ∘ res`.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable {ℓ : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

variable (ℓ) in
/-- Corestriction `H¹(G_L, ℤ_ℓ(1)) → H¹(G_K, ℤ_ℓ(1))` of the open subgroup `G_L` of `G_K`, along an
embedding `τ : Kˢ → Lˢ`, without the inseparable degree. -/
private def tateTwistCorAlong (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    H1 (AbsoluteGaloisGroup L) (PadicTateTwist ℓ (SeparableClosure L)) →+
      H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K)) :=
  explicitCorMap1 (absoluteGaloisGroupMap τ) τ.isOpenEmbedding_absoluteGaloisGroupMap
    (tateTwistCoeffEquiv ℓ τ).symm (tateTwistCoeffEquiv ℓ τ).symm.continuous
    (tateTwistCoeffEquiv_symm_smul τ)

/-- The corestriction along an embedding `Kˢ → Lˢ` does not depend on the embedding. -/
private theorem tateTwistCorAlong_eq (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    tateTwistCorAlong ℓ τ' = tateTwistCorAlong ℓ τ := by
  obtain ⟨h, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  refine explicitCorMap1_eq_of_conj _ _ _ _ _ _ _ _ _ _ h⁻¹ (fun g ↦ ?_) fun z ↦ ?_
  · rw [absoluteGaloisGroupMap_comp, inv_inv]
  · refine (ContinuousAddEquiv.symm_apply_eq _).2 ?_
    rw [tateTwistCoeffEquiv_apply, tateModuleMap_unitsCoeffBaseChange_comp,
      AddMonoidHom.coe_ofClass, smul_inv_smul, map_tateTwistCoeffEquiv_symm]

variable (ℓ K L) in
/-- **Corestriction** `H¹(G_L, ℤ_ℓ(1)) → H¹(G_K, ℤ_ℓ(1))` for a finite extension `L / K`, separable
or not: `[L : K]_i` times the corestriction of `G_L`, as an open subgroup of `G_K` along an
embedding `Kˢ → Lˢ`. It does not depend on the embedding
(`TauCeti.tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1`). -/
def tateTwistCor :
    H1 (AbsoluteGaloisGroup L) (PadicTateTwist ℓ (SeparableClosure L)) →+
      H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K)) :=
  Field.finInsepDegree K L •
    tateTwistCorAlong ℓ (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- **Every embedding of separable closures computes the corestriction.** -/
theorem tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    tateTwistCor ℓ K L = Field.finInsepDegree K L •
      explicitCorMap1 (absoluteGaloisGroupMap τ) τ.isOpenEmbedding_absoluteGaloisGroupMap
        ((tateTwistCoeffEquiv ℓ τ).symm : PadicTateTwist ℓ (SeparableClosure L) →+
          PadicTateTwist ℓ (SeparableClosure K)) (tateTwistCoeffEquiv ℓ τ).symm.continuous
        (tateTwistCoeffEquiv_symm_smul τ) := by
  rw [tateTwistCor, tateTwistCorAlong_eq τ, tateTwistCorAlong]

/-- **Corestriction after the pullback from `G_K` to `G_L` is multiplication by `[L : K]`.** -/
theorem tateTwistCor_explicitMap1 (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (x : H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))) :
    tateTwistCor ℓ K L (explicitMap1 (AbsoluteGaloisGroup K)
        (PadicTateTwist ℓ (SeparableClosure K)) (AbsoluteGaloisGroup L)
        (PadicTateTwist ℓ (SeparableClosure L)) (absoluteGaloisGroupMap τ)
        (TateModule.map (unitsCoeffBaseChange τ)) (TateModule.continuous_map _)
        (fun g x ↦ TateModule.map_smul_of_equivariant (unitsCoeffBaseChange_smul τ g) x) x) =
      Module.finrank K L • x := by
  rw [tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1 τ, smul_apply,
    explicitCorMap1_explicitMap1 _ _ _ _ _ _ _ _ (tateTwistCoeffEquiv_symm_map τ),
    τ.index_range_absoluteGaloisGroupMap, smul_smul, mul_comm,
    Field.finSepDegree_mul_finInsepDegree]

/-- The corestriction of the trivial extension `K / K` is the identity. -/
@[simp]
theorem tateTwistCor_self : tateTwistCor ℓ K K = .id _ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  have h := tateTwistCor_explicitMap1 (AlgHom.id K (SeparableClosure K)) x
  rw [Module.finrank_self, one_smul] at h
  refine (congrArg _ ?_).trans h
  refine (DFunLike.congr_fun ((explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_).trans
    (explicitMap1_id _ _)) x).symm
  · exact ContinuousMonoidHom.ext fun _ ↦ (absoluteGaloisGroupMap_eq_iff _).2 fun _ ↦ by simp
  · rw [unitsCoeffBaseChange_id, TateModule.map_id]

/-- **Corestriction is transitive** in a tower `K → L → E`. -/
@[simp]
theorem tateTwistCor_tateTwistCor (E : Type*) [Field E] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [FiniteDimensional L E] [FiniteDimensional K E]
    (x : H1 (AbsoluteGaloisGroup E) (PadicTateTwist ℓ (SeparableClosure E))) :
    tateTwistCor ℓ K L (tateTwistCor ℓ L E x) = tateTwistCor ℓ K E x := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let τ' : SeparableClosure L →ₐ[L] SeparableClosure E := IsSepClosed.lift
  rw [tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1 τ,
    tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1 τ',
    tateTwistCor_eq_finInsepDegree_nsmul_explicitCorMap1 (compSeparableClosure τ τ'),
    smul_apply, smul_apply, smul_apply, map_nsmul,
    smul_smul, Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic]
  congr 1
  refine explicitCorMap1_explicitCorMap1 _ _ _ _ _ _ _ _ _ _ _ _
    (absoluteGaloisGroupMap_compSeparableClosure τ τ') _ _ _ (fun z ↦ ?_) x
  refine (ContinuousAddEquiv.symm_apply_eq _).2 ?_
  simp [tateModuleMap_unitsCoeffBaseChange_compSeparableClosure]

/-- If `c` is a unit of the separable closure `L₀` of `K` in `L`, the corestriction of the adic
Kummer class of `c` over `L` is the adic Kummer class of the norm of `c` from `L₀` to `K`. -/
private theorem tateTwistCorAlong_kummer_separableClosure
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (hℓ : IsUnit (ℓ : K))
    (hL : IsUnit (ℓ : L)) (c : (separableClosure K L)ˣ) :
    tateTwistCorAlong ℓ τ (padicTateTwistKummerMap ℓ L hL
        (Units.map (algebraMap (separableClosure K L) L) c)).toAdd =
      (padicTateTwistKummerMap ℓ K hℓ (Algebra.normUnits K c)).toAdd := by
  obtain ⟨σ, hσ⟩ := τ.exists_algHom_separableClosure
  have hrange := τ.range_absoluteGaloisGroupMap_eq_fixingSubgroup_separableClosure hσ
  let U := σ.fieldRange.fixingSubgroup
  have hU : IsOpen (U : Set (AbsoluteGaloisGroup K)) := isOpen_fixingSubgroup_fieldRange K _ σ
  have hmem (g : AbsoluteGaloisGroup L) : absoluteGaloisGroupMap τ g ∈ U := hrange.le ⟨g, rfl⟩
  let φ : AbsoluteGaloisGroup L →ₜ* U :=
    ⟨(absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* _).codRestrict U hmem,
      (absoluteGaloisGroupMap τ).continuous.subtype_mk _⟩
  have hφ (g : AbsoluteGaloisGroup L) :
      (φ g : AbsoluteGaloisGroup K) = absoluteGaloisGroupMap τ g := rfl
  have hequiv (g : AbsoluteGaloisGroup L) (x : UnitsCoeff K) :
      unitsCoeffBaseChange τ (φ g • x) = g • unitsCoeffBaseChange τ x := by
    rw [Subgroup.smul_def, hφ, unitsCoeffBaseChange_smul]
  -- the class of `c` over `L` is pulled back from the image of `G_L` in `G_K`
  have hpull := explicitMap1_tateKummerMap (G := U) (nsmul_unitsCoeff_surjective hℓ)
    (nsmul_unitsCoeff_surjective hL) φ (unitsCoeffBaseChange τ) hequiv
    (embeddedUnitsInvariants K _ σ c)
  have hinv : explicitMap0 U (UnitsCoeff K) (φ : AbsoluteGaloisGroup L →* U)
      (unitsCoeffBaseChange τ) hequiv (embeddedUnitsInvariants K _ σ c) =
      baseUnitsEquivInvariants L (.ofMul (Units.map (algebraMap (separableClosure K L) L) c)) :=
    Subtype.ext <| Additive.toMul.injective <| Units.ext <| by simp [hσ]
  rw [hinv, ← toAdd_padicTateTwistKummerMap hL] at hpull
  rw [← hpull, toAdd_padicTateTwistKummerMap, ← explicitCor0_embeddedUnitsInvariants K _ σ c,
    ← explicitCor1_tateKummerMap _ _ hU]
  exact explicitCorMap1_explicitMap1_of_range _ _ _ _ _ U hU hrange φ hφ _ _ _
    (tateTwistCoeffEquiv_symm_map τ) _

-- Not a `simp` lemma: on the left `hℓ` occurs only inside a proof, so `simp` cannot find it, and
-- the `simpNF` linter rejects `IsUnit (ℓ : K)` as a side condition.
/-- **The corestriction of an adic Kummer class is the adic Kummer class of the norm**, for a finite
extension `L / K`, separable or not. -/
theorem tateTwistCor_padicTateTwistKummerMap (hℓ : IsUnit (ℓ : K)) (b : Lˣ) :
    tateTwistCor ℓ K L (padicTateTwistKummerMap ℓ L (by simpa using hℓ.map (algebraMap K L))
        b).toAdd =
      (padicTateTwistKummerMap ℓ K hℓ (Algebra.normUnits K b)).toAdd := by
  -- by definition, `[L : K]_i` is the degree of `L` over the separable closure of `K` in `L`
  have hdeg : Field.finInsepDegree K L = Module.finrank (separableClosure K L) L := rfl
  have hpow : b ^ Field.finInsepDegree K L = Units.map (algebraMap (separableClosure K L) L)
      (Algebra.normUnits (separableClosure K L) b) := Units.ext <| by
    simp [hdeg, Algebra.algebraMap_norm_of_isPurelyInseparable]
  rw [tateTwistCor, smul_apply, ← map_nsmul, ← toAdd_pow, ← map_pow, hpow,
    tateTwistCorAlong_kummer_separableClosure _ hℓ]
  exact congrArg (fun c ↦ (padicTateTwistKummerMap ℓ K hℓ c).toAdd)
    (DFunLike.congr_fun (Algebra.normUnits_comp_normUnits K) b)

end TauCeti

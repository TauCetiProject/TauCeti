/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Normal
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Complement
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# Haar measures and the modular character of a semidirect product over the adeles

Let `K` be a number field and `P` an affine group of finite type over `K` which is the semidirect
product `N ⋊ M` of a normal closed subgroup `N` and a closed subgroup `M`. The main case is a
parabolic subgroup `P` of a reductive group, with unipotent radical `N` and a Levi subgroup `M`.
Every adelic point of `P` is a product `n m` for unique `n ∈ N(𝔸_K)` and `m ∈ M(𝔸_K)`. This file
describes the Haar measures of `P(𝔸_K)` and its modular character `Δ_P` in the coordinates `(n, m)`.

Let `δ(m) = ‖det(Ad(m) | Lie N)‖` be the modulus on `N`
(`TauCeti.HopfIdeal.IsNormal.adelicModulus`), and let `dn` and `dm` be Haar measures of `N(𝔸_K)` and
`M(𝔸_K)`.

* Conjugation by `m` scales `dn` by `δ(m)`.
* `δ(m)⁻¹ dn dm` is a left Haar measure of `P(𝔸_K)`.
* `Δ_P(n m) = Δ_N(n) Δ_M(m) δ(m)`.
* If `N` is unipotent and `M` is reductive, then `N(𝔸_K)` and `M(𝔸_K)` are unimodular. Hence
  `Δ_P(n m) = δ(m)`, and `dn dm` is a right Haar measure of `P(𝔸_K)`.

The modular character here is Mathlib's, for which right translation by `p` sends a left Haar
measure `μ` to `Δ_P(p) μ`. So a right Haar measure is sent to `Δ_P(p)⁻¹` times itself by left
translation by `p`.

The hypotheses are stated for an arbitrary normal subgroup and complement. For the unipotent radical
of a connected group `P` they hold for every complement: the radical is unipotent by
`TauCeti.FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal`, and
the complement is reductive by
`TauCeti.FiniteTypeCommHopfAlgCat.reductive_quotient_of_isComplement`.

## Main results

* `TauCeti.HopfIdeal.IsComplement.conjHaarChar_quotientPointsSubgroup`: the modulus `δ(m)` is the
  factor by which conjugation by `m` scales Haar measures of `N(𝔸_K)`.
* `TauCeti.HopfIdeal.IsComplement.isHaarMeasure_map_mul_prod_withDensity`: the left Haar measure
  `δ(m)⁻¹ dn dm`.
* `TauCeti.HopfIdeal.IsComplement.modularCharacter_mul`,
  `TauCeti.HopfIdeal.IsComplement.modularCharacter_mul_of_unipotent_of_reductive`: the modular
  character in the coordinates `(n, m)`.
* `TauCeti.HopfIdeal.IsComplement.isMulRightInvariant_map_mul_of_unipotent_of_reductive`,
  `TauCeti.HopfIdeal.IsComplement.isFiniteMeasureOnCompacts_map_mul`,
  `TauCeti.HopfIdeal.IsComplement.isOpenPosMeasure_map_mul`: the right Haar measure `dn dm`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 21.
-/

public section

open CategoryTheory MeasureTheory NumberField TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open MeasureTheory.Measure (modularCharacter)
open scoped ENNReal NNReal TauCeti.PointTopology

universe u

namespace TauCeti

variable {K : Type u} [Field K] [NumberField K] {P : _root_.CommHopfAlgCat.{u} K}
  {I J : HopfIdeal K P}

local notation "𝔸" => CommAlgCat.of K (AdeleRing (𝓞 K) K)

namespace AdelicPoints

variable [Algebra.FiniteType K P]

/-- The modular character of the adelic points of a closed subgroup `M` of an affine group of finite
type is the modulus `x ↦ ‖det Ad(x)‖` of the affine group `M`. -/
theorem modularCharacter_quotientPointsSubgroup (x : quotientPointsSubgroup P J 𝔸) :
    modularCharacter x = (adjointModulus K (CommHopfAlgCat.quotient P J)
      ((PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) P J).symm x) :
        ℝ≥0) := by
  rw [← modularCharacter_eq_adjointModulus, ContinuousMulEquiv.modularCharacter_apply]

/-- The adelic points of a connected reductive closed subgroup form a unimodular group. -/
theorem modularCharacter_quotientPointsSubgroup_eq_one_of_reductive
    (hJ : reductiveCommHopfAlgProperty K (.of K (P ⧸ J.toIdeal))) :
    (modularCharacter : quotientPointsSubgroup P J 𝔸 →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_quotientPointsSubgroup, adjointModulus_eq_one_of_reductive hJ, one_apply,
    one_apply, Units.val_one]

/-- The adelic points of a unipotent closed subgroup form a unimodular group. -/
theorem modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent
    (hI : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient P I)) :
    (modularCharacter : quotientPointsSubgroup P I 𝔸 →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_quotientPointsSubgroup, adjointModulus_eq_one_of_unipotent hI, one_apply,
    one_apply, Units.val_one]

end AdelicPoints

namespace HopfIdeal.IsComplement

-- This is `HopfIdeal.IsComplement.isComplement'_quotientPointsSubgroup` for the adele ring, with
-- the ambient group written as `AdelicPoints`, which carries the adelic topology.
private theorem isComplement'_adelicPoints (hIJ : I.IsComplement J) (hI : I.IsNormal) :
    Subgroup.IsComplement' (G := AdelicPoints (𝓞 K) K P)
      (quotientPointsSubgroup P I 𝔸) (quotientPointsSubgroup P J 𝔸) :=
  (hIJ.isComplement'_quotientPointsSubgroup hI.toIdeal_eq_span_coinvariants_counit_eq_zero
    _).symm

-- `M(𝔸)` normalizes `N(𝔸)`, in the form used by the results on complements in topological groups.
private theorem quotientPointsSubgroup_le_normalizer (hI : I.IsNormal) :
    quotientPointsSubgroup P J 𝔸 ≤
      Subgroup.normalizer (quotientPointsSubgroup P I 𝔸 : Set (AdelicPoints (𝓞 K) K P)) :=
  have := quotientPointsSubgroup_normal P I hI 𝔸
  Subgroup.le_normalizer_of_normal

variable [Algebra.FiniteType K P]

/-- Let `P = N ⋊ M`. The modulus `‖det Ad(x)‖` of `P` at `x = n m` is the modulus on `N` at `x`
times the modular character of `M(𝔸_K)` at `m`. -/
theorem adjointModulus_mul (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (n : quotientPointsSubgroup P I 𝔸) (m : quotientPointsSubgroup P J 𝔸) :
    (AdelicPoints.adjointModulus K P (n * m : AdelicPoints (𝓞 K) K P) : ℝ≥0) =
      hI.adelicModulus (n * m : AdelicPoints (𝓞 K) K P) * modularCharacter m := by
  obtain ⟨L, f, hf, hker⟩ := hI.exists_injective_kernelHopfIdeal_eq
  let e := PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) P J
  let q := f ≫ CommHopfAlgCat.mkQuotient P J
  have hq : Function.Bijective q.hom :=
    (CommHopfAlgCat.Hom.isComplement_kernelHopfIdeal_iff_bijective f hf J).1 (hker ▸ hIJ)
  have hq' : Function.Bijective (derivationComp (B := AdeleRing (𝓞 K) K) q.hom) :=
    ⟨derivationComp_injective_of_surjective _ hq.surjective,
      funext (derivationCompLieHom_apply (B := AdeleRing (𝓞 K) K) q.hom) ▸
        _root_.CommHopfAlgCat.Hom.derivationCompLieHom_surjective_of_injective q hq.injective _⟩
  have hn : BialgHom.mapDomain f.hom (n * m : AdelicPoints (𝓞 K) K P) =
      BialgHom.mapDomain f.hom (m : AdelicPoints (𝓞 K) K P) := by
    refine (mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff f).1 ?_
    rw [mul_inv_cancel_right, hker]
    exact n.property
  have hm : BialgHom.mapDomain f.hom (m : AdelicPoints (𝓞 K) K P) =
      BialgHom.mapDomain q.hom (e.symm m) := by
    have hem := PointTopology.coe_quotientPointsSubgroupContinuousMulEquiv_apply _ P J (e.symm m)
    rw [ContinuousMulEquiv.apply_symm_apply, coe_quotientPointsHom] at hem
    rw [hem, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  rw [hI.adjointModulus_eq_mul f hf hker, hn, hm, AdelicPoints.adjointModulus_mapDomain _ hq',
    AdelicPoints.modularCharacter_quotientPointsSubgroup, Units.val_mul]

/-- **The modulus is the Haar character of conjugation.** Let `P = N ⋊ M`. Conjugation by an adelic
point `m` of `M` scales the Haar measures of `N(𝔸_K)` by `‖det(Ad(m) | Lie N)‖`. -/
theorem conjHaarChar_quotientPointsSubgroup (hIJ : I.IsComplement J) (hI : I.IsNormal)
    [MeasurableSpace (quotientPointsSubgroup P I 𝔸)] [BorelSpace (quotientPointsSubgroup P I 𝔸)]
    (hJI : quotientPointsSubgroup P J 𝔸 ≤
      Subgroup.normalizer (quotientPointsSubgroup P I 𝔸 : Set (AdelicPoints (𝓞 K) K P)))
    (m : quotientPointsSubgroup P J 𝔸) :
    Subgroup.conjHaarChar (G := AdelicPoints (𝓞 K) K P) (quotientPointsSubgroup P I 𝔸)
        (Subgroup.inclusion hJI m) =
      (hI.adelicModulus m : ℝ≥0) := by
  borelize ↥(quotientPointsSubgroup P J 𝔸)
  rw [(hIJ.isComplement'_adelicPoints hI).conjHaarChar_inclusion_eq_div,
    AdelicPoints.modularCharacter_eq_adjointModulus]
  have h := hIJ.adjointModulus_mul hI 1 m
  rw [OneMemClass.coe_one, one_mul] at h
  rw [h]
  exact mul_div_cancel_right₀ _ (Measure.modularCharacterFun_pos m).ne'

/-- **The modular character of a semidirect product over the adeles.** Let `P = N ⋊ M`. Then
`Δ_P(n m) = Δ_N(n) Δ_M(m) ‖det(Ad(m) | Lie N)‖` for adelic points `n` of `N` and `m` of `M`. -/
theorem modularCharacter_mul (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (n : quotientPointsSubgroup P I 𝔸) (m : quotientPointsSubgroup P J 𝔸) :
    modularCharacter ((n : AdelicPoints (𝓞 K) K P) * m) =
      modularCharacter n * modularCharacter m * hI.adelicModulus m := by
  borelize ↥(quotientPointsSubgroup P I 𝔸) ↥(quotientPointsSubgroup P J 𝔸)
  have hJI := quotientPointsSubgroup_le_normalizer (J := J) hI
  rw [(hIJ.isComplement'_adelicPoints hI).modularCharacter_mul hJI,
    hIJ.conjHaarChar_quotientPointsSubgroup hI]

section Measure

variable [MeasurableSpace (AdelicPoints (𝓞 K) K P)] [BorelSpace (AdelicPoints (𝓞 K) K P)]

/-- **The left Haar measure of a semidirect product over the adeles.** Let `P = N ⋊ M`, and let `ν`
and `μ` be Haar measures of `N(𝔸_K)` and `M(𝔸_K)`. In the coordinates `(n, m) ↦ n m`, the measure
`‖det(Ad(m) | Lie N)‖⁻¹ dν(n) dμ(m)` is a left Haar measure of `P(𝔸_K)`. -/
theorem isHaarMeasure_map_mul_prod_withDensity (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (ν : Measure (quotientPointsSubgroup P I 𝔸)) (μ : Measure (quotientPointsSubgroup P J 𝔸))
    [ν.IsHaarMeasure] [μ.IsHaarMeasure] :
    ((ν.prod (μ.withDensity fun m ↦ ((hI.adelicModulus m : ℝ≥0) : ℝ≥0∞)⁻¹)).map
      fun x ↦ (x.1 : AdelicPoints (𝓞 K) K P) * x.2).IsHaarMeasure := by
  have hJI := quotientPointsSubgroup_le_normalizer (J := J) hI
  simp_rw [← hIJ.conjHaarChar_quotientPointsSubgroup hI hJI]
  exact (hIJ.isComplement'_adelicPoints hI).isHaarMeasure_map_mul_prod_withDensity hJI ν μ

/-- Let `P = N ⋊ M`. The product of right invariant measures of `N(𝔸_K)` and `M(𝔸_K)` is right
invariant on `P(𝔸_K)`, in the coordinates `(n, m) ↦ n m`. -/
theorem isMulRightInvariant_map_mul (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (ν : Measure (quotientPointsSubgroup P I 𝔸)) (μ : Measure (quotientPointsSubgroup P J 𝔸))
    [SFinite ν] [SFinite μ] [ν.IsMulRightInvariant] [μ.IsMulRightInvariant] :
    ((ν.prod μ).map fun x ↦ (x.1 : AdelicPoints (𝓞 K) K P) * x.2).IsMulRightInvariant :=
  (hIJ.isComplement'_adelicPoints hI).isMulRightInvariant_map_mul
    (quotientPointsSubgroup_le_normalizer hI) ν μ

/-- Let `P = N ⋊ M`. The product of measures of `N(𝔸_K)` and `M(𝔸_K)` that are finite on compact
sets is finite on compact sets of `P(𝔸_K)`, in the coordinates `(n, m) ↦ n m`. -/
theorem isFiniteMeasureOnCompacts_map_mul (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (ν : Measure (quotientPointsSubgroup P I 𝔸)) (μ : Measure (quotientPointsSubgroup P J 𝔸))
    [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts
      ((ν.prod μ).map fun x ↦ (x.1 : AdelicPoints (𝓞 K) K P) * x.2) :=
  (hIJ.isComplement'_adelicPoints hI).isFiniteMeasureOnCompacts_map_mul ν μ

/-- Let `P = N ⋊ M`. The product of measures of `N(𝔸_K)` and `M(𝔸_K)` that are positive on nonempty
open sets is positive on nonempty open sets of `P(𝔸_K)`, in the coordinates `(n, m) ↦ n m`. -/
theorem isOpenPosMeasure_map_mul (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (ν : Measure (quotientPointsSubgroup P I 𝔸)) (μ : Measure (quotientPointsSubgroup P J 𝔸))
    [SFinite μ] [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] :
    ((ν.prod μ).map fun x ↦ (x.1 : AdelicPoints (𝓞 K) K P) * x.2).IsOpenPosMeasure :=
  (hIJ.isComplement'_adelicPoints hI).isOpenPosMeasure_map_mul ν μ

end Measure

/-! ### Levi decompositions -/

/-- If `P = N ⋊ M` with `M` connected reductive, then the modular character of `P(𝔸_K)` is
`p ↦ ‖det(Ad(p) | Lie N)‖`. -/
theorem modularCharacter_eq_adelicModulus_of_reductive (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hM : reductiveCommHopfAlgProperty K (.of K (P ⧸ J.toIdeal))) (p : AdelicPoints (𝓞 K) K P) :
    modularCharacter p = hI.adelicModulus p := by
  obtain ⟨⟨n, m⟩, rfl⟩ := (hIJ.isComplement'_adelicPoints hI).surjective p
  rw [AdelicPoints.modularCharacter_eq_adjointModulus, hIJ.adjointModulus_mul hI,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive hM, one_apply, mul_one]

/-- **The modular character of a parabolic subgroup over the adeles.** Let `P = N ⋊ M` with `N`
unipotent and `M` connected reductive. Then `Δ_P(n m) = ‖det(Ad(m) | Lie N)‖` for adelic points `n`
of `N` and `m` of `M`. -/
theorem modularCharacter_mul_of_unipotent_of_reductive (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient P I))
    (hM : reductiveCommHopfAlgProperty K (.of K (P ⧸ J.toIdeal)))
    (n : quotientPointsSubgroup P I 𝔸) (m : quotientPointsSubgroup P J 𝔸) :
    modularCharacter ((n : AdelicPoints (𝓞 K) K P) * m) = hI.adelicModulus m := by
  rw [hIJ.modularCharacter_mul hI,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent hN,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive hM, one_apply,
    one_apply, one_mul, one_mul]

/-- **The right Haar measure of a parabolic subgroup over the adeles.** Let `P = N ⋊ M` with `N`
unipotent and `M` connected reductive, and let `ν` and `μ` be Haar measures of `N(𝔸_K)` and
`M(𝔸_K)`. In the coordinates `(n, m) ↦ n m`, the measure `dν(n) dμ(m)` of `P(𝔸_K)` is right
invariant. It is finite on compact sets and positive on nonempty open sets by
`TauCeti.HopfIdeal.IsComplement.isFiniteMeasureOnCompacts_map_mul` and
`TauCeti.HopfIdeal.IsComplement.isOpenPosMeasure_map_mul`, so it is a right Haar measure. -/
theorem isMulRightInvariant_map_mul_of_unipotent_of_reductive
    [MeasurableSpace (AdelicPoints (𝓞 K) K P)] [BorelSpace (AdelicPoints (𝓞 K) K P)]
    (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient P I))
    (hM : reductiveCommHopfAlgProperty K (.of K (P ⧸ J.toIdeal)))
    (ν : Measure (quotientPointsSubgroup P I 𝔸)) (μ : Measure (quotientPointsSubgroup P J 𝔸))
    [ν.IsHaarMeasure] [μ.IsHaarMeasure] :
    ((ν.prod μ).map fun x ↦ (x.1 : AdelicPoints (𝓞 K) K P) * x.2).IsMulRightInvariant := by
  have := Measure.isMulRightInvariant_of_modularCharacter_eq_one ν
    (DFunLike.congr_fun
      (AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent hN))
  have := Measure.isMulRightInvariant_of_modularCharacter_eq_one μ
    (DFunLike.congr_fun
      (AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive hM))
  exact hIJ.isMulRightInvariant_map_mul hI ν μ

end HopfIdeal.IsComplement

end TauCeti

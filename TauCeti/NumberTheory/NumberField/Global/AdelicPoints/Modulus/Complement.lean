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
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HopfIdeal
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# Haar measures and the modular character of a semidirect product over the adeles

Let `K` be a number field and `P` an affine group of finite type over `K` which is the semidirect
product `N ⋊ M` of a normal closed subgroup `N` and a closed subgroup `M`. The main case is a
parabolic subgroup `P` of a reductive group, with unipotent radical `N` and a Levi subgroup `M`.
Every adelic point of `P` is a product `n m` for unique `n ∈ N(𝔸_K)` and `m ∈ M(𝔸_K)`. This file
describes the Haar measures of `P(𝔸_K)` and its modular character `Δ_P` in the coordinates `(n, m)`.

Let `δ(m) = ‖det(Ad(m) | Lie N)‖` be the modulus on `N`
(`TauCeti.HopfIdeal.IsNormal.adjointModulus`), and let `dn` and `dm` be Haar measures of `N(𝔸_K)`
and `M(𝔸_K)`.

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
`TauCeti.FiniteTypeCommHopfAlgCat.reductive_quotient_of_isComplement_unipotentRadical`.

## Main results

* `TauCeti.HopfIdeal.IsComplement.conjHaarChar_quotientPointsSubgroup_eq_adjointModulus`: the
  modulus `δ(g)` is the factor by which conjugation by `g ∈ P(𝔸_K)` scales Haar measures of
  `N(𝔸_K)`.
* `TauCeti.HopfIdeal.IsComplement.isHaarMeasure_map_mul_prod_withDensity`: the left Haar measure
  `δ(m)⁻¹ dn dm`.
* `TauCeti.HopfIdeal.IsComplement.modularCharacter_mul`,
  `TauCeti.HopfIdeal.IsComplement.modularCharacter_mul_of_unipotent_of_reductive`: the modular
  character in the coordinates `(n, m)`.
* `TauCeti.HopfIdeal.IsComplement.adjointModulus_eq_of_unipotent_of_reductive`: for `N` unipotent
  and `M` reductive, the modulus on `N` is the modulus of `P`.
* `TauCeti.HopfIdeal.IsComplement.isMulRightInvariant_map_mul_of_unipotent_of_reductive`,
  with `Subgroup.IsComplement'.isFiniteMeasureOnCompacts_map_mul` and
  `Subgroup.IsComplement'.isOpenPosMeasure_map_mul`: the right Haar measure `dn dm`.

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

namespace HopfIdeal.IsComplement

variable [Algebra.FiniteType K P]

/-- Let `P = N ⋊ M`. The modulus `‖det Ad(x)‖` of `P` at `x = n m` is the modulus on `N` at `x`
times the modular character of `M(𝔸_K)` at `m`. -/
private theorem adelicPoints_adjointModulus_mul_eq_mul_modularCharacter (hIJ : I.IsComplement J)
    (hI : I.IsNormal) (n : quotientPointsSubgroup P I 𝔸) (m : quotientPointsSubgroup P J 𝔸) :
    (AdelicPoints.adjointModulus K P (n * m : AdelicPoints (𝓞 K) K P) : ℝ≥0) =
      hI.adjointModulus (n * m : AdelicPoints (𝓞 K) K P) * modularCharacter m := by
  let e := PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) P J
  let _ := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  let f := coinvariantsι hI
  let q := f ≫ CommHopfAlgCat.mkQuotient P J
  have hf : Function.Injective f.hom :=
    hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants
  have hker : kernelHopfIdeal f = I := kernelHopfIdeal_coinvariantsι hI
  have hq : Function.Bijective q.hom := (ConcreteCategory.isIso_iff_bijective q).1
    ((isComplement_iff_isIso_coinvariantsι_comp_mkQuotient hI).1 hIJ)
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
  rw [hI.adelicPoints_adjointModulus_eq_mul f hf hker, hn, hm,
    AdelicPoints.adjointModulus_mapDomain _ hq',
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_adjointModulus, Units.val_mul]

/-- **The modulus is the Haar character of conjugation.** Let `P = N ⋊ M`. Conjugation by an adelic
point `g` of `P` scales the Haar measures of `N(𝔸_K)` by `‖det(Ad(g) | Lie N)‖`. As `N` is normal,
every adelic point of `P` lies in the normalizer of `N(𝔸_K)`. -/
theorem conjHaarChar_quotientPointsSubgroup_eq_adjointModulus (hIJ : I.IsComplement J)
    (hI : I.IsNormal)
    (g : Subgroup.normalizer (quotientPointsSubgroup P I 𝔸 : Set (AdelicPoints (𝓞 K) K P))) :
    Subgroup.conjHaarChar (G := AdelicPoints (𝓞 K) K P) (quotientPointsSubgroup P I 𝔸) g =
      (hI.adjointModulus g : ℝ≥0) := by
  have := quotientPointsSubgroup_normal P I hI 𝔸
  have hP := hIJ.isComplement'_adelicPoints (𝓞 K) hI
  obtain ⟨⟨(n : quotientPointsSubgroup P I 𝔸), (m : quotientPointsSubgroup P J 𝔸)⟩, hnm⟩ :=
    hP.surjective g
  dsimp only at hnm
  have hg : g = Subgroup.inclusion Subgroup.le_normalizer n *
      Subgroup.inclusion Subgroup.le_normalizer_of_normal m := Subtype.ext hnm.symm
  -- Compare the two formulas for the modular character of `P(𝔸)` at `n m`.
  have h := hP.modularCharacter_mul Subgroup.le_normalizer_of_normal n m
  rw [AdelicPoints.modularCharacter_eq_adjointModulus,
    hIJ.adelicPoints_adjointModulus_mul_eq_mul_modularCharacter hI, hnm, mul_right_comm] at h
  rw [hg, map_mul, Subgroup.conjHaarChar_inclusion_eq_modularCharacter, ← hg]
  exact (mul_right_cancel₀ (Measure.modularCharacterFun_pos m).ne' h).symm

/-- **The modular character of a semidirect product over the adeles.** Let `P = N ⋊ M`. Then
`Δ_P(n m) = Δ_N(n) Δ_M(m) ‖det(Ad(m) | Lie N)‖` for adelic points `n` of `N` and `m` of `M`. -/
theorem modularCharacter_mul (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (n : quotientPointsSubgroup P I 𝔸) (m : quotientPointsSubgroup P J 𝔸) :
    modularCharacter ((n : AdelicPoints (𝓞 K) K P) * m) =
      modularCharacter n * modularCharacter m * hI.adjointModulus m := by
  have := quotientPointsSubgroup_normal P I hI 𝔸
  rw [(hIJ.isComplement'_adelicPoints (𝓞 K) hI).modularCharacter_mul
      Subgroup.le_normalizer_of_normal,
    hIJ.conjHaarChar_quotientPointsSubgroup_eq_adjointModulus hI, Subgroup.coe_inclusion]

section Measure

variable [MeasurableSpace (AdelicPoints (𝓞 K) K P)] [BorelSpace (AdelicPoints (𝓞 K) K P)]

/-- **The left Haar measure of a semidirect product over the adeles.** Let `P = N ⋊ M`, and let `ν`
and `μ` be Haar measures of `N(𝔸_K)` and `M(𝔸_K)`. In the coordinates `(n, m) ↦ n m`, the measure
`‖det(Ad(m) | Lie N)‖⁻¹ dν(n) dμ(m)` is a left Haar measure of `P(𝔸_K)`. -/
theorem isHaarMeasure_map_mul_prod_withDensity (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (ν : Measure (quotientPointsSubgroup P I 𝔸)) (μ : Measure (quotientPointsSubgroup P J 𝔸))
    [ν.IsHaarMeasure] [μ.IsHaarMeasure] :
    ((ν.prod (μ.withDensity fun m ↦ ((hI.adjointModulus m : ℝ≥0) : ℝ≥0∞)⁻¹)).map
      fun x ↦ (x.1 : AdelicPoints (𝓞 K) K P) * x.2).IsHaarMeasure := by
  have := quotientPointsSubgroup_normal P I hI 𝔸
  have h := (hIJ.isComplement'_adelicPoints (𝓞 K) hI).isHaarMeasure_map_mul_prod_withDensity
    Subgroup.le_normalizer_of_normal ν μ
  simp_rw [fun m : quotientPointsSubgroup P J 𝔸 ↦
    hIJ.conjHaarChar_quotientPointsSubgroup_eq_adjointModulus hI
      (Subgroup.inclusion Subgroup.le_normalizer_of_normal m),
    Subgroup.coe_inclusion] at h
  exact h

end Measure

/-! ### Levi decompositions -/

/-- **The modular character of a parabolic subgroup over the adeles.** Let `P = N ⋊ M` with `N`
unipotent and `M` connected reductive. Then `Δ_P(n m) = ‖det(Ad(m) | Lie N)‖` for adelic points `n`
of `N` and `m` of `M`. -/
theorem modularCharacter_mul_of_unipotent_of_reductive (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient P I))
    (hM : reductiveCommHopfAlgProperty K (.of K (P ⧸ J.toIdeal)))
    (n : quotientPointsSubgroup P I 𝔸) (m : quotientPointsSubgroup P J 𝔸) :
    modularCharacter ((n : AdelicPoints (𝓞 K) K P) * m) = hI.adjointModulus m := by
  rw [hIJ.modularCharacter_mul hI,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent hN,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive hM, one_apply,
    one_apply, one_mul, one_mul]

/-- **The modulus of a parabolic subgroup is the modulus on its unipotent radical.** Let `P = N ⋊ M`
with `N` unipotent and `M` connected reductive. Then
`‖det(Ad(x) | Lie N)‖ = ‖det(Ad(x) | Lie P)‖` for every adelic point `x` of `P`. -/
theorem adjointModulus_eq_of_unipotent_of_reductive (hIJ : I.IsComplement J) (hI : I.IsNormal)
    (hN : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient P I))
    (hM : reductiveCommHopfAlgProperty K (.of K (P ⧸ J.toIdeal))) :
    hI.adjointModulus = AdelicPoints.adjointModulus K P := by
  ext1 x
  obtain ⟨⟨n, m⟩, rfl⟩ := (hIJ.isComplement'_adelicPoints (𝓞 K) hI).surjective x
  ext1
  -- The modulus on `N` is trivial at `n`, because `N(𝔸_K)` is unimodular.
  have hn := hIJ.conjHaarChar_quotientPointsSubgroup_eq_adjointModulus hI
    (Subgroup.inclusion Subgroup.le_normalizer n)
  rw [Subgroup.conjHaarChar_inclusion_eq_modularCharacter,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent hN, one_apply,
    Subgroup.coe_inclusion] at hn
  rw [← AdelicPoints.modularCharacter_eq_adjointModulus,
    hIJ.modularCharacter_mul_of_unipotent_of_reductive hI hN hM, map_mul, Units.val_mul, ← hn,
    one_mul]

/-- **The right Haar measure of a parabolic subgroup over the adeles.** Let `P = N ⋊ M` with `N`
unipotent and `M` connected reductive, and let `ν` and `μ` be Haar measures of `N(𝔸_K)` and
`M(𝔸_K)`. In the coordinates `(n, m) ↦ n m`, the measure `dν(n) dμ(m)` of `P(𝔸_K)` is right
invariant. It is finite on compact sets and positive on nonempty open sets by
`Subgroup.IsComplement'.isFiniteMeasureOnCompacts_map_mul` and
`Subgroup.IsComplement'.isOpenPosMeasure_map_mul`, applied to
`TauCeti.HopfIdeal.IsComplement.isComplement'_adelicPoints`, so it is a right Haar measure. -/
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
  have := quotientPointsSubgroup_normal P I hI 𝔸
  exact (hIJ.isComplement'_adelicPoints (𝓞 K) hI).isMulRightInvariant_map_mul
    Subgroup.le_normalizer_of_normal ν μ

end HopfIdeal.IsComplement

end TauCeti

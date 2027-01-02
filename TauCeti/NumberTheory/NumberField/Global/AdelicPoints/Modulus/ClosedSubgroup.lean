/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Basic
public import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Normal
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Complement
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HopfIdeal
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Complement
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# The modulus of a closed subgroup on its adelic points

Let `G` be an affine group over a number field `K` and `P` a closed subgroup, for instance a
parabolic subgroup of a reductive group. The modulus of `P` is the homomorphism
`δ_P(p) = ‖det(Ad(p) | Lie P)‖` from `P(𝔸_K)` to the positive reals. Here `P(𝔸_K)` is a subgroup of
`G(𝔸_K)`, as needed for integration over `G(𝔸_K)`; the modulus of `P` as an affine group in its own
right is `TauCeti.AdelicPoints.adjointModulus`.

The modulus is the modular character of `P(𝔸_K)`, so it is continuous, and it is trivial on rational
points and on compact subgroups. Let `P = N ⋊ M` be a Levi decomposition. Then `δ_P` is trivial on
`N(𝔸_K)`, it is the factor by which conjugation scales the Haar measures of `N(𝔸_K)`, and it equals
`‖det(Ad(p) | Lie N)‖`.

## Main definitions

* `TauCeti.HopfIdeal.adjointModulus`: the modulus of a closed subgroup.

## Main results

* `TauCeti.HopfIdeal.coe_adjointModulus`: the modulus is the modular character.
* `TauCeti.HopfIdeal.adjointModulus_eq_one_of_mem_range_diagonal`,
  `TauCeti.HopfIdeal.adjointModulus_eq_one_of_mem_of_isCompact`: it is trivial on rational points
  and on compact subgroups.
* `TauCeti.HopfIdeal.IsLeviDecomposition.conjHaarChar_eq_adjointModulus`: it is the factor by which
  conjugation scales the Haar measures of `N(𝔸_K)`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.adjointModulus_inclusion_left`: it is trivial on
  `N(𝔸_K)`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.adjointModulus_isNormal_map_mkQuotient_eq`: it is
  the modulus `‖det(Ad(p) | Lie N)‖` on `N`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 21.
-/

public section

open CategoryTheory MeasureTheory NumberField TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open MeasureTheory.Measure (modularCharacter)
open scoped NNReal TauCeti.PointTopology

universe u

namespace TauCeti.HopfIdeal

variable {K : Type u} [Field K] [NumberField K]

local notation "𝔸" => CommAlgCat.of K (AdeleRing (𝓞 K) K)

section Def

variable {G : _root_.CommHopfAlgCat.{u} K}

/-- **The modulus of a closed subgroup** `P` of an affine group `G` over a number field: the
homomorphism `p ↦ ‖det(Ad(p) | Lie P)‖` on `P(𝔸_K)`, as a subgroup of `G(𝔸_K)`. -/
noncomputable def adjointModulus (P : HopfIdeal K G) : quotientPointsSubgroup G P 𝔸 →* ℝ≥0ˣ :=
  (AdelicPoints.adjointModulus K (CommHopfAlgCat.quotient G P)).comp
    (PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) G P).symm

/-- The modulus of a closed subgroup `P` is the modulus of `P` as an affine group. -/
theorem adjointModulus_apply (P : HopfIdeal K G) (p : quotientPointsSubgroup G P 𝔸) :
    P.adjointModulus p = AdelicPoints.adjointModulus K (CommHopfAlgCat.quotient G P)
      ((PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) G P).symm p) :=
  (rfl)

/-- The modulus of a closed subgroup is continuous. -/
theorem continuous_adjointModulus (P : HopfIdeal K G) : Continuous P.adjointModulus :=
  (AdelicPoints.continuous_adjointModulus K (CommHopfAlgCat.quotient G P)).comp
    (PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) G P).symm.continuous

/-- The modulus of a closed subgroup is trivial on its rational points. -/
theorem adjointModulus_eq_one_of_mem_range_diagonal (P : HopfIdeal K G)
    {p : quotientPointsSubgroup G P 𝔸} (hp : (p : AdelicPoints (𝓞 K) K G) ∈
      (AdelicPoints.diagonal (𝓞 K) K G).range) : P.adjointModulus p = 1 := by
  obtain ⟨γ, hγ⟩ := hp
  have hγP : γ ∈ quotientPointsSubgroup G P (CommAlgCat.of K K) :=
    (AdelicPoints.diagonal_mem_quotientPointsSubgroup_iff P γ).1 (hγ ▸ p.property)
  -- `γ` is the image of a rational point `γ'` of the affine group `P`.
  let γ' := liftQuotientPoint G P (CommAlgCat.of K K) γ
    ((mem_quotientPointsSubgroup_iff G P (CommAlgCat.of K K) γ).1 hγP)
  have hγ' : BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G P).hom γ' = γ :=
    quotientPointsHom_liftQuotientPoint G P (CommAlgCat.of K K) γ _
  have hp' : (PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) G P).symm
      p = AdelicPoints.diagonal (𝓞 K) K (CommHopfAlgCat.quotient G P) γ' := by
    rw [ContinuousMulEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [PointTopology.coe_quotientPointsSubgroupContinuousMulEquiv_apply, coe_quotientPointsHom,
      AdelicPoints.mapDomain_diagonal, hγ', hγ]
  rw [adjointModulus_apply, hp', AdelicPoints.adjointModulus_diagonal]

end Def

variable {G : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K G]

/-- **The modulus of a closed subgroup is its modular character**: right translation by
`p ∈ P(𝔸_K)` multiplies the left Haar measures of `P(𝔸_K)` by `δ_P(p)`. -/
theorem coe_adjointModulus (P : HopfIdeal K G) (p : quotientPointsSubgroup G P 𝔸) :
    (P.adjointModulus p : ℝ≥0) = modularCharacter p :=
  (AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_adjointModulus p).symm

/-- The modulus of a closed subgroup `P` is trivial on the compact subgroups of `G(𝔸_K)`. -/
theorem adjointModulus_eq_one_of_mem_of_isCompact (P : HopfIdeal K G)
    {C : Subgroup (AdelicPoints (𝓞 K) K G)} (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K G)))
    {p : quotientPointsSubgroup G P 𝔸} (hp : (p : AdelicPoints (𝓞 K) K G) ∈ C) :
    P.adjointModulus p = 1 := by
  have hP := PointTopology.isClosed_quotientPointsSubgroup (AdeleRing (𝓞 K) K) G P
  ext1
  rw [coe_adjointModulus, Units.val_one]
  exact modularCharacter_eq_one_of_mem_of_isCompact (K := C.subgroupOf _)
    (hP.isClosedEmbedding_subtypeVal.isCompact_preimage hC) hp

/-- The modulus of a connected reductive closed subgroup is trivial. -/
theorem adjointModulus_eq_one_of_reductive {P : HopfIdeal K G}
    (hP : reductiveCommHopfAlgProperty K (.of K (G ⧸ P.toIdeal))) : P.adjointModulus = 1 := by
  rw [adjointModulus, AdelicPoints.adjointModulus_eq_one_of_reductive hP, MonoidHom.one_comp]

namespace IsLeviDecomposition

variable {G : FiniteTypeCommHopfAlgCat.{u, u} K} {P N M : HopfIdeal K G}

/-- **The modulus of a parabolic subgroup is the Haar character of conjugation on the unipotent
radical.** Let `P = N ⋊ M` be a Levi decomposition. Conjugation by `p ∈ P(𝔸_K)` scales the Haar
measures of `N(𝔸_K)` by `δ_P(p)`. -/
theorem conjHaarChar_eq_adjointModulus (h : P.IsLeviDecomposition N M)
    (p : quotientPointsSubgroup G.obj P 𝔸) :
    Subgroup.conjHaarChar (G := AdelicPoints (𝓞 K) K G) (quotientPointsSubgroup G.obj N 𝔸)
        (Subgroup.inclusion (h.quotientPointsSubgroup_le_normalizer 𝔸) p) =
      (P.adjointModulus p : ℝ≥0) := by
  have hc := h.isLocalComplement_quotientPointsSubgroup 𝔸
  have hPN := h.quotientPointsSubgroup_le_normalizer 𝔸
  obtain ⟨⟨n, m⟩, ⟨hn, hm, hnm⟩, -⟩ := h.existsUnique_mul_eq 𝔸 p p.property
  lift n to quotientPointsSubgroup G.obj N 𝔸 using hn
  lift m to quotientPointsSubgroup G.obj M 𝔸 using hm
  have hp : p = Subgroup.inclusion hc.left_le n * Subgroup.inclusion hc.right_le m :=
    Subtype.ext hnm.symm
  have hN := AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent
    (P := G.obj) (J := N)
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).1 h.smoothUnipotent).2
  have hM := AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive
    (R := 𝓞 K) (P := G.obj) (J := M) h.reductive
  have hχn := Subgroup.conjHaarChar_inclusion_eq_modularCharacter
    (G := AdelicPoints (𝓞 K) K G) n
  have hδ := hc.modularCharacter_mul (G := AdelicPoints (𝓞 K) K G) (hc.right_le.trans hPN) n m
  rw [hN, hM, one_apply, one_apply, one_mul, one_mul] at hδ
  rw [coe_adjointModulus, hp, hδ, map_mul, map_mul]
  exact (congrArg (· * _) (hχn.trans (DFunLike.congr_fun hN n))).trans (one_mul _)

/-- For a Levi decomposition `P = N ⋊ M`, the modulus of `P` is trivial on `N(𝔸_K)`. So
`δ_P(n m) = δ_P(m)` for `n ∈ N(𝔸_K)` and `m ∈ M(𝔸_K)`. -/
theorem adjointModulus_inclusion_left (h : P.IsLeviDecomposition N M)
    (n : quotientPointsSubgroup G.obj N 𝔸) :
    P.adjointModulus
      (Subgroup.inclusion (quotientPointsSubgroup_le_of_le G.obj h.le_left 𝔸) n) = 1 := by
  ext1
  rw [← h.conjHaarChar_eq_adjointModulus, Units.val_one]
  exact (Subgroup.conjHaarChar_inclusion_eq_modularCharacter (G := AdelicPoints (𝓞 K) K G) n).trans
    (DFunLike.congr_fun (AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent
      ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).1 h.smoothUnipotent).2) n)

/-- **The modulus of a parabolic subgroup is the modulus on its unipotent radical.** Let `P = N ⋊ M`
be a Levi decomposition. Then `δ_P(p) = ‖det(Ad(p) | Lie N)‖`, because `Lie P / Lie N` is the Lie
algebra of the reductive group `M`, on which the adjoint action has determinant one. -/
theorem adjointModulus_isNormal_map_mkQuotient_eq (h : P.IsLeviDecomposition N M)
    (p : quotientPointsSubgroup G.obj P 𝔸) :
    h.isNormal_map_mkQuotient.adjointModulus
        ((PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) G.obj P).symm
          p) = P.adjointModulus p := by
  have : Algebra.FiniteType K (CommHopfAlgCat.quotient G.obj P) :=
    (FiniteTypeCommHopfAlgCat.quotient G P).property
  let r := CommHopfAlgCat.mkQuotient G.obj P
  -- As subgroups of the affine group `P`, `N` is unipotent and `M` is reductive.
  have hN : smoothUnipotentCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.quotient G P) (N.map r.hom)) :=
    (smoothUnipotentCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk _ (r.quotientIsoQuotientQuotient rfl h.le_left)) h.smoothUnipotent
  have hM : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.quotient G P) (M.map r.hom)) :=
    (reductiveCommHopfAlgProperty K).prop_of_iso
      (ObjectProperty.isoMk _ (r.quotientIsoQuotientQuotient rfl h.le_right)) h.reductive
  have hN' := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).1 hN).2
  rw [adjointModulus_apply,
    h.isComplement_map_mkQuotient.adjointModulus_eq_of_unipotent_of_reductive
      h.isNormal_map_mkQuotient hN' hM]

end IsLeviDecomposition

end TauCeti.HopfIdeal

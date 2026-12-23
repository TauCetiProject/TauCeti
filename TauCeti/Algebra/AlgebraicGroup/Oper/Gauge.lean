/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer

/-!
# Gauge transformations of opers on the trivial torsor

Let `G = Spec H` be an affine group scheme with a homomorphism `T → G` from the split torus of a
root datum `P` with a base `b`, as in `TauCeti.Algebra.AlgebraicGroup.Oper.Basic`. The points of `T`
and of the dynamic unipotent subgroup `N = U_G(2ρ^∨)` generate the group `T(B) N(B)` of gauge
transformations of opers. In the split reductive situation `T N` is the Borel subgroup containing
`T` whose roots are positive.

This file computes the effect of such a gauge transformation on the symbol `ψ` of a connection
`D + A`, that is on the coefficients of the negative simple root vectors `fᵢ`:

* the image of `t ∈ T(B)` replaces `ψᵢ` by `αᵢ(t)⁻¹ ψᵢ`;
* a point of `N(B)` leaves `ψ` unchanged, when no adjoint weight of `T` pairs to `-1` with `2ρ^∨`.

The last condition holds when every nontrivial adjoint weight is a root, and also when the roots
span the character lattice of `T`, because then `2ρ^∨` pairs evenly with all adjoint weights or with
all characters respectively. Without it `N` can move the `fᵢ`, of weight `-2`, into weight `-1`, which
does not belong to `𝔟`.

The logarithmic derivative occurring in the gauge action does not contribute, because it lies in
`𝔟 ⊗ B`. So the oper condition is invariant under `T(B) N(B)`. Neither the base ring nor the
coefficient algebra needs to be reduced, and the torus need not be a closed subgroup of `G`.

## Main declarations

* `TauCeti.operGaugeGroup`: the group `T(B) N(B)` of gauge transformations.
* `TauCeti.HasOperSymbol.pointGauge_of_mem_parabolic`: the symbol of a gauge transform by a point of
  `P_G(2ρ^∨)` is that of the adjoint transform of `∑ᵢ ψᵢ fᵢ`.
* `TauCeti.HasOperSymbol.pointGauge_mapDomain`: the action of the torus on symbols.
* `TauCeti.HasOperSymbol.pointGauge_of_mem_unipotent`: the unipotent part acts trivially on symbols.
* `TauCeti.adjointWeightSpace_eq_bot_of_nontrivialAdjointWeights_subset` and
  `TauCeti.adjointWeightSpace_eq_bot_of_rootSpan_eq_top`: two situations without weight `-1`.
* `TauCeti.isOper_pointGauge_iff_of_mem`: the oper condition is gauge invariant.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.1.
-/

public section

namespace TauCeti

open RootPairing WithConv TensorProduct

attribute [local instance] Derivation.adjointComodule

universe u v w x

section GaugeGroup

variable {R : Type u} {H : Type v} {ι M N : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [AddCommGroup M] [AddCommGroup N] {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base} {B : Type*} [CommRing B] [Algebra R B]

variable (π b B) in
/-- **The gauge group of opers on the trivial torsor**: the subgroup `T(B) N(B)` of `G(B)` generated
by the image of the points of the torus `T` and by the points of the dynamic unipotent subgroup
`N = U_G(2ρ^∨)`. -/
noncomputable def operGaugeGroup : Subgroup (WithConv (H →ₐ[R] B)) :=
  MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B))
      (BialgHom.mapDomain (A := B) π) ⊔
    Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b))

/-- The elements of the gauge group are the products of a point of `T` and a point of `N`. -/
theorem mem_operGaugeGroup_iff {g : WithConv (H →ₐ[R] B)} :
    g ∈ operGaugeGroup π b B ↔
      ∃ t, ∃ u ∈ Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)),
        BialgHom.mapDomain π t * u = g :=
  π.mem_range_mapDomain_sup_unipotent_cocharacter_iff

variable (b) in
/-- The gauge group contains the points of the torus. -/
theorem mapDomain_mem_operGaugeGroup
    (t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B)) :
    BialgHom.mapDomain π t ∈ operGaugeGroup π b B :=
  mem_operGaugeGroup_iff.mpr ⟨t, 1, one_mem _, mul_one _⟩

/-- The gauge group contains the points of `U_G(2ρ^∨)`. -/
theorem unipotent_le_operGaugeGroup :
    Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)) ≤ operGaugeGroup π b B :=
  fun u hu ↦ mem_operGaugeGroup_iff.mpr ⟨1, u, hu, by rw [map_one, one_mul]⟩

/-- The gauge group is contained in the points of the dynamic parabolic subgroup `P_G(2ρ^∨)`. -/
theorem operGaugeGroup_le_parabolic :
    operGaugeGroup π b B ≤
      Cocharacter.parabolic B (π.cocharacter (P.twoWeylCocharacter b)) := by
  intro g hg
  obtain ⟨t, u, hu, rfl⟩ := mem_operGaugeGroup_iff.mp hg
  exact mul_mem (Cocharacter.levi_le_parabolic (π.mapDomain_mem_levi_cocharacter _ t))
    (Cocharacter.unipotent_le_parabolic hu)

/-- The gauge group is preserved by change of the coefficient algebra. -/
theorem operGaugeGroup_le_comap {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C) :
    operGaugeGroup π b B ≤ (operGaugeGroup π b C).comap (AlgHom.mapValue φ) := by
  intro g hg
  obtain ⟨t, u, hu, rfl⟩ := mem_operGaugeGroup_iff.mp hg
  refine mem_operGaugeGroup_iff.mpr ⟨AlgHom.mapValue φ t, AlgHom.mapValue φ u,
    Cocharacter.unipotent_le_comap φ hu, ?_⟩
  rw [map_mul]
  exact congrArg (· * _) (ofConv_injective (AlgHom.ext fun x ↦ by simp))

end GaugeGroup

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra R B] (D : Derivation R B B)
  {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- The adjoint action of a point of `G(B)` on tangent vectors, read in `B ⊗[R] 𝔤`. -/
private theorem adDerivation_symm_tangentScalarExtensionEquiv (g : WithConv (H →ₐ[R] B))
    (x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
        (Derivation.tangentScalarExtensionEquiv x) =
      Derivation.tangentScalarExtensionEquiv (Comodule.endOfPoint
        (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv x) := by
  rw [← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm]
  exact (Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint (.of R B) g x).symm

variable (e) in
/-- **The adjoint action of the torus on `∑ᵢ ψᵢ fᵢ`** multiplies `ψᵢ` by `αᵢ(t)⁻¹`, as `fᵢ` has
weight `-αᵢ`. -/
theorem adDerivation_mapDomain_negSimpleTangent
    (t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B)) (ψ : b.support → B) :
    Derivation.adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm
        (BialgHom.mapDomain π t)) (negSimpleTangent e ψ) =
      negSimpleTangent e fun i ↦
        ((DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd (P.root i)))⁻¹ : Bˣ) *
          ψ i := by
  rw [negSimpleTangent_apply, negSimpleTangent_apply,
    adDerivation_symm_tangentScalarExtensionEquiv, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [BialgHom.mapDomain_apply, ofConv_toConv,
    Derivation.endOfPoint_tmul_of_mem_adjointWeightSpace π _ _ (e i 1).property, mul_comm,
    ← DiagonalizableGroup.charOfPoint_apply_coe, ← map_inv, ← ofAdd_neg]

variable [Finite ι]

/-- Let `g` be a point of the dynamic parabolic subgroup `P_G(2ρ^∨)`. If `A` has symbol `ψ` and
`Ad g (∑ᵢ ψᵢ fᵢ)` has symbol `ψ'`, then the gauge transform of `A` by `g` has symbol `ψ'`. -/
theorem HasOperSymbol.pointGauge_of_mem_parabolic {ψ ψ' : b.support → B}
    (h : HasOperSymbol e A ψ) {g : WithConv (H →ₐ[R] B)}
    (hg : g ∈ Cocharacter.parabolic B (π.cocharacter (P.twoWeylCocharacter b)))
    (hψ : HasOperSymbol e (Derivation.adDerivation B
      ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) (negSimpleTangent e ψ)) ψ') :
    HasOperSymbol e (D.pointGauge g A) ψ' := by
  rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg
  rw [hasOperSymbol_iff] at h hψ ⊢
  have hA := add_mem (D.pointGauge_mem_lieSubalgebra hg h) hψ
  rwa [← add_sub_assoc, ← Derivation.pointGauge_add, sub_add_cancel] at hA

/-- **A gauge transformation by a point `t` of the torus multiplies the entry `ψᵢ` of the symbol by
`αᵢ(t)⁻¹`.** -/
theorem HasOperSymbol.pointGauge_mapDomain {ψ : b.support → B} (h : HasOperSymbol e A ψ)
    (t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B)) :
    HasOperSymbol e (D.pointGauge (BialgHom.mapDomain π t) A) fun i ↦
      ((DiagonalizableGroup.charOfPoint t.ofConv (Multiplicative.ofAdd (P.root i)))⁻¹ : Bˣ) *
        ψ i := by
  refine h.pointGauge_of_mem_parabolic D
    (Cocharacter.levi_le_parabolic (π.mapDomain_mem_levi_cocharacter _ t)) ?_
  rw [adDerivation_mapDomain_negSimpleTangent]
  exact hasOperSymbol_negSimpleTangent _

section Unipotent

variable [P.IsReduced]

/-- If every nontrivial adjoint weight is a root, then no adjoint weight pairs to `-1` with
`2ρ^∨`. -/
theorem adjointWeightSpace_eq_bot_of_nontrivialAdjointWeights_subset
    (hroots : Derivation.nontrivialAdjointWeights π ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    {χ : Multiplicative M}
    (hχ : DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1) :
    Derivation.adjointWeightSpace π χ = ⊥ := by
  refine Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights ?_ fun h ↦ ?_
  · rintro rfl
    simp at hχ
  · obtain ⟨i, rfl⟩ := hroots h
    rw [P.pairing_ofAdd_root_twoWeylCocharacter] at hχ
    omega

variable (π) in
/-- If the roots span the character lattice, then no adjoint weight pairs to `-1` with `2ρ^∨`. -/
theorem adjointWeightSpace_eq_bot_of_rootSpan_eq_top (hspan : P.rootSpan ℤ = ⊤)
    {χ : Multiplicative M}
    (hχ : DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1) :
    Derivation.adjointWeightSpace π χ = ⊥ := by
  have h := P.even_pairing_ofAdd_twoWeylCocharacter_of_mem_rootSpan b
    (hspan ▸ Submodule.mem_top (x := χ.toAdd))
  rw [ofAdd_toAdd, hχ] at h
  exact absurd h (by decide)

variable (hodd : ∀ χ : Multiplicative M,
  DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
    Derivation.adjointWeightSpace π χ = ⊥)
include hodd

/-- **A gauge transformation by a point of the unipotent subgroup `U_G(2ρ^∨)` does not change the
symbol**, when no adjoint weight pairs to `-1` with `2ρ^∨`. For that hypothesis see
`TauCeti.adjointWeightSpace_eq_bot_of_nontrivialAdjointWeights_subset` and
`TauCeti.adjointWeightSpace_eq_bot_of_rootSpan_eq_top`. -/
theorem HasOperSymbol.pointGauge_of_mem_unipotent {ψ : b.support → B} (h : HasOperSymbol e A ψ)
    {g : WithConv (H →ₐ[R] B)}
    (hg : g ∈ Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b))) :
    HasOperSymbol e (D.pointGauge g A) ψ := by
  refine h.pointGauge_of_mem_parabolic D (Cocharacter.unipotent_le_parabolic hg) ?_
  let l := π.cocharacter (P.twoWeylCocharacter b)
  let V := Module.Dual R (Bialgebra.CotangentSpace R H)
  -- The tangent vector `∑ ψᵢ fᵢ` has weight `-2`.
  set x : B ⊗[R] V := ∑ i, ψ i ⊗ₜ[R] (e i 1 : V)
  have hx : x ∈ (l.weightFiltration V (-2)).baseChange B := by
    refine sum_mem fun i _ ↦ Submodule.tmul_mem_baseChange_of_mem _ ?_
    refine l.cocharacterWeightSpace_le_weightFiltration V le_rfl ?_
    have h := π.weightSpace_le_cocharacterWeightSpace_cocharacter V (P.twoWeylCocharacter b)
      (Multiplicative.ofAdd (-(P.root i)))
      ((Derivation.adjointWeightSpace_eq_weightSpace π _).le (e i 1).property)
    rwa [P.pairing_ofAdd_neg_root_twoWeylCocharacter_of_mem_support b i.property] at h
  have hproj : l.cocharacterWeightProj V (-1) = 0 := by
    refine LinearMap.ext fun v ↦
      (Submodule.eq_bot_iff _).mp ?_ _ (l.cocharacterWeightProj_mem (-1) v)
    rw [BialgHom.cocharacterWeightSpace_cocharacter]
    exact iSup₂_eq_bot.mpr fun χ hχ ↦
      (Derivation.adjointWeightSpace_eq_weightSpace π χ).symm.trans (hodd χ hχ)
  rw [hasOperSymbol_iff, negSimpleTangent_apply, adDerivation_symm_tangentScalarExtensionEquiv,
    ← map_sub, BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff,
    BialgHom.mem_baseChange_weightFiltration_iff]
  intro n hn
  rw [map_sub, sub_eq_zero]
  rcases lt_trichotomy n (-2) with hlt | rfl | hgt
  · have h1 := l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V
      (Cocharacter.unipotent_le_parabolic hg) (-2) hx
    rw [l.mem_baseChange_weightFiltration_iff.mp h1 n hlt,
      l.mem_baseChange_weightFiltration_iff.mp hx n hlt]
  · exact l.baseChange_cocharacterWeightProj_endOfPoint_of_mem_unipotent hg hx
  · obtain rfl : n = -1 := by omega
    rw [hproj, LinearMap.baseChange_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The gauge group `T(B) N(B)` preserves the oper condition, when no adjoint weight pairs to `-1`
with `2ρ^∨`. -/
theorem IsOper.pointGauge_of_mem (h : IsOper e A) {g : WithConv (H →ₐ[R] B)}
    (hg : g ∈ operGaugeGroup π b B) :
    IsOper e (D.pointGauge g A) := by
  obtain ⟨t, u, hu, rfl⟩ := mem_operGaugeGroup_iff.mp hg
  obtain ⟨ψ, hψ⟩ := (isOper_iff e).mp h
  rw [D.pointGauge_mul]
  refine (isOper_iff e).mpr ⟨fun i ↦ (DiagonalizableGroup.charOfPoint t.ofConv
    (Multiplicative.ofAdd (P.root i)))⁻¹ * ψ i, ?_⟩
  simpa using (hψ.pointGauge_of_mem_unipotent D hodd hu).pointGauge_mapDomain D t

/-- **The oper condition is invariant under the gauge group `T(B) N(B)`**, when no adjoint weight
pairs to `-1` with `2ρ^∨`. -/
theorem isOper_pointGauge_iff_of_mem {g : WithConv (H →ₐ[R] B)}
    (hg : g ∈ operGaugeGroup π b B) :
    IsOper e (D.pointGauge g A) ↔ IsOper e A :=
  ⟨fun h ↦ by simpa using h.pointGauge_of_mem D hodd (inv_mem hg),
    fun h ↦ h.pointGauge_of_mem D hodd hg⟩

end Unipotent

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Adic
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist.Two
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.Steinberg
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.NumberTheory.Padics.PadicInt.ModuleTopology
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist.Quotient

/-!
# The adic Tate symbol `K₂(K) → H²(G_K, ℤ_ℓ(2))`

Let `K` be a field with absolute Galois group `G_K`, and `ℓ` a prime invertible in `K`. The adic
Kummer map sends a unit `a` of `K` to a class `(a) ∈ H¹(G_K, ℤ_ℓ(1))`, and the ordered cup product
along `ℤ_ℓ(1) × ℤ_ℓ(1) → ℤ_ℓ(2)` gives classes `(a) ⌣ (b) ∈ H²(G_K, ℤ_ℓ(2))`. They satisfy the
Steinberg relation `(a) ⌣ (1 - a) = 0`, so there is a homomorphism, the **adic Tate symbol**,

`h_K : K₂(K) → H²(G_K, ℤ_ℓ(2))`, `{a, b} ↦ (a) ⌣ (b)`,

on Matsumoto's presentation `TauCeti.SymbolGroup K` of `K₂(K)` by symbols.

The target is the continuous cohomology of the compact module `ℤ_ℓ(2)`, not the inverse limit of the
groups `H²(G_K, μ_{ℓʳ}^{⊗2})`. In general the map from the first to the second is not injective, so
the Steinberg relation does not follow from the relations at finite level; it is proved by Tate's
transfer argument,
`TauCeti.ContCohomology.explicitCup11_tateKummerMap_eq_zero_of_hasTransferDivision`. The reduction
of `h_K` to level `ℓʳ` is the Galois symbol modulo `ℓʳ`. No finiteness condition is put on `K`.

## Main definitions

* `TauCeti.adicKummerCup`: the ordered cup product `(a) ⌣ (b)` of adic Kummer classes.
* `TauCeti.adicTateSymbol`: the adic Tate symbol.
* `TauCeti.tateTwistTwoProj`: the equivariant reduction `ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2}`.

## Main results

* `TauCeti.adicKummerCup_eq_zero_of_add_eq_one`: the **Steinberg relation** in `H²(G_K, ℤ_ℓ(2))`.
* `TauCeti.adicTateSymbol_symbol`: `h_K {a, b} = (a) ⌣ (b)`.
* `TauCeti.tateTwistTwoProj_surjective`, `TauCeti.tateTwistTwoProj_eq_zero_iff`: the reduction
  `ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2}` is surjective with kernel `ℓʳ ℤ_ℓ(2)`.
* `TauCeti.explicitCoeff2_kummerCoeffPow_explicitCoeff2_tateTwistTwoProj`: the reductions of a class
  in `H²(G_K, ℤ_ℓ(2))` are compatible with the change of level.
* `TauCeti.explicitCoeff2_tateTwistTwoProj_explicitCup11`: the reduction of the cup product along
  `ℤ_ℓ(1) × ℤ_ℓ(1) → ℤ_ℓ(2)` to level `ℓʳ`.
* `TauCeti.explicitH2AddEquivContinuousCohomology_explicitCoeff2_adicTateSymbol`: the reduction of
  `h_K` to level `ℓʳ` is the Galois symbol `TauCeti.galoisSymbol` in degree two.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274,
  Theorem 3.1, pp. 262–263.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology DiagonalTensorPower

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K]

/-- **The ordered cup product of two adic Kummer classes** `(a) ⌣ (b) ∈ H²(G_K, ℤ_ℓ(2))`, along
`ℤ_ℓ(1) × ℤ_ℓ(1) → ℤ_ℓ(2)`, `(x, y) ↦ x ⊗ y`. -/
def adicKummerCup (hℓ : IsUnit (ℓ : K)) (a b : Kˣ) :
    H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K)) :=
  explicitCup11 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))
    (PadicTateTwist ℓ (SeparableClosure K)) (PadicTateTwistTwo ℓ (SeparableClosure K))
    (PadicTateTwistTwo.tmul ℓ (SeparableClosure K)) PadicTateTwistTwo.continuous_tmul
    (fun σ x y ↦ (PadicTateTwistTwo.galois_smul_tmul σ x y).symm)
    (padicTateTwistKummerMap ℓ K hℓ a).toAdd (padicTateTwistKummerMap ℓ K hℓ b).toAdd

variable {ℓ K}

/-- The defining equation of `TauCeti.adicKummerCup`. -/
theorem adicKummerCup_def (hℓ : IsUnit (ℓ : K)) (a b : Kˣ) :
    adicKummerCup ℓ K hℓ a b =
      explicitCup11 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))
        (PadicTateTwist ℓ (SeparableClosure K)) (PadicTateTwistTwo ℓ (SeparableClosure K))
        (PadicTateTwistTwo.tmul ℓ (SeparableClosure K)) PadicTateTwistTwo.continuous_tmul
        (fun σ x y ↦ (PadicTateTwistTwo.galois_smul_tmul σ x y).symm)
        (padicTateTwistKummerMap ℓ K hℓ a).toAdd (padicTateTwistKummerMap ℓ K hℓ b).toAdd :=
  (rfl)

/-- **The Steinberg relation for adic Kummer classes**: `(a) ⌣ (b) = 0` in `H²(G_K, ℤ_ℓ(2))` if
`a + b = 1`. -/
theorem adicKummerCup_eq_zero_of_add_eq_one (hℓ : IsUnit (ℓ : K)) {a b : Kˣ}
    (hab : (a : K) + b = 1) : adicKummerCup ℓ K hℓ a b = 0 := by
  have hn : (ℓ : SeparableClosure K) ≠ 0 := hℓ.natCast_ne_zero_of_algebra
  rw [adicKummerCup, toAdd_padicTateTwistKummerMap, toAdd_padicTateTwistKummerMap]
  refine explicitCup11_tateKummerMap_eq_zero_of_hasTransferDivision _ _ _ _
    (fun U _ _ ↦ hasTransferDivision_add_eq_one hn fun g x ↦ by
      rw [Subgroup.smul_def, Subgroup.smul_def, AlgEquiv.coe_toMul_smul, AlgEquiv.smul_def]) ?_
  rw [Set.mem_ofPred_eq, toMul_coe_baseUnitsEquivInvariants, toMul_coe_baseUnitsEquivInvariants]
  simpa using congrArg (algebraMap K (SeparableClosure K)) hab

/-- The cup product of adic Kummer classes is a Steinberg pairing. -/
theorem isSteinbergPairing_adicKummerCup (hℓ : IsUnit (ℓ : K)) :
    IsSteinbergPairing (adicKummerCup ℓ K hℓ) where
  map_mul_left a₁ a₂ b := by simp [adicKummerCup]
  map_mul_right a b₁ b₂ := by simp [adicKummerCup]
  map_one_left b := by simp [adicKummerCup]
  map_one_right a := by simp [adicKummerCup]
  map_add_eq_one _ _ := adicKummerCup_eq_zero_of_add_eq_one hℓ

variable (ℓ K) in
/-- **The adic Tate symbol** `h_K : K₂(K) → H²(G_K, ℤ_ℓ(2))`, for a prime `ℓ` invertible in `K`,
on the Matsumoto presentation `SymbolGroup K` of `K₂(K)`: the homomorphism with
`h_K {a, b} = (a) ⌣ (b)`. -/
def adicTateSymbol (hℓ : IsUnit (ℓ : K)) :
    SymbolGroup K →+ H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K)) :=
  (SymbolGroup.lift _ (isSteinbergPairing_adicKummerCup hℓ)).toAddMonoidHom

/-- **On a symbol, the adic Tate symbol is the ordered cup product** of adic Kummer classes. -/
@[simp]
theorem adicTateSymbol_symbol (hℓ : IsUnit (ℓ : K)) (a b : Kˣ) :
    adicTateSymbol ℓ K hℓ (SymbolGroup.symbol a b) = adicKummerCup ℓ K hℓ a b :=
  -- by definition `adicTateSymbol` is the additive map underlying `SymbolGroup.lift`
  SymbolGroup.lift_symbol _ _ a b

/-! ### Reduction to finite level -/

/-- The pairing `(x, y) ↦ xᵣ ⊗ yᵣ` from `ℤ_ℓ(1) × ℤ_ℓ(1)` to `μ_{ℓʳ}^{⊗2}` is balanced over `ℤ_ℓ`,
since `ℤ_ℓ` acts on `μ_{ℓʳ}` through natural numbers. -/
private theorem tmulPairing_proj_smul (r : ℕ) (a : ℤ_[ℓ])
    (x y : PadicTateTwist ℓ (SeparableClosure K)) :
    tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) (PadicTateTwist.proj r (a • x))
        (PadicTateTwist.proj r y) =
      tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) (PadicTateTwist.proj r x)
        (PadicTateTwist.proj r (a • y)) := by
  rw [PadicTateTwist.proj_smul, PadicTateTwist.proj_smul, map_nsmul, map_nsmul, smul_apply]

variable (ℓ K) in
/-- The `G_K`-equivariant reduction `ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2}`, `x ⊗ y ↦ xᵣ ⊗ yᵣ`. -/
def tateTwistTwoProj (r : ℕ) : PadicTateTwistTwo ℓ (SeparableClosure K) →+[AbsoluteGaloisGroup K]
    DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) 2 where
  __ := PadicTateTwistTwo.lift
    (((tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r))).comp
      (PadicTateTwist.proj r)).compl₂ (PadicTateTwist.proj r)) fun a x y ↦ by
        simpa only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply] using
          tmulPairing_proj_smul r a x y
  map_smul' g z := by
    -- the structure projection is the additive map `lift`
    change PadicTateTwistTwo.lift _ _ (g • z) = g • PadicTateTwistTwo.lift _ _ z
    induction z using PadicTateTwistTwo.induction_on with
    | tmul x y =>
      rw [PadicTateTwistTwo.galois_smul_tmul, PadicTateTwistTwo.lift_tmul,
        PadicTateTwistTwo.lift_tmul]
      simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
        PadicTateTwist.proj_galois_smul, smul_tmulPairing]
    | add z w hz hw => rw [smul_add, map_add, map_add, smul_add, hz, hw]

@[simp]
theorem tateTwistTwoProj_tmul (r : ℕ) (x y : PadicTateTwist ℓ (SeparableClosure K)) :
    tateTwistTwoProj ℓ K r (PadicTateTwistTwo.tmul ℓ _ x y) =
      tmulPairing _ _ (PadicTateTwist.proj r x) (PadicTateTwist.proj r y) :=
  -- the underlying additive map of `tateTwistTwoProj` is `lift`
  (PadicTateTwistTwo.lift_tmul _ _ x y).trans <| by
    simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply]

/-- The reductions `ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2}` are compatible with the tensor squares of the power maps
`μ_{ℓˢ} → μ_{ℓʳ}`, `ζ ↦ ζ ^ (ℓˢ / ℓʳ)`, for `r ≤ s`. -/
@[simp]
theorem map_kummerCoeffPow_tateTwistTwoProj {r s : ℕ} (h : r ≤ s)
    (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    DiagonalTensorPower.map (AbsoluteGaloisGroup K) (AbsoluteGaloisGroup K) 2
        (kummerCoeffPow K (pow_dvd_pow ℓ h) :
          KummerCoeff K (ℓ ^ s) →+ KummerCoeff K (ℓ ^ r)) (tateTwistTwoProj ℓ K s z) =
      tateTwistTwoProj ℓ K r z := by
  induction z using PadicTateTwistTwo.induction_on with
  | tmul x y =>
    rw [tateTwistTwoProj_tmul, tateTwistTwoProj_tmul, map_tmulPairing,
      DistribMulActionHom.coe_fn_coe,
      kummerCoeffPow_padicTateTwistProj h, kummerCoeffPow_padicTateTwistProj h]
  | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]

/-- The reduction `ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2}` is continuous. -/
theorem continuous_tateTwistTwoProj (r : ℕ) : Continuous (tateTwistTwoProj ℓ K r) :=
  (PadicInt.isLocallyConstant_of_pow_nsmul_eq_zero (r := r)
    (DiagonalTensorPower.nsmul_eq_zero (nsmul_additive_rootsOfUnity_eq_zero _) two_ne_zero)
    (tateTwistTwoProj ℓ K r).toAddMonoidHom).continuous

/-- **The reductions of a class in `H²(G_K, ℤ_ℓ(2))` are compatible with the change of level**: for
`r ≤ s`, the tensor square of the power map `μ_{ℓˢ} → μ_{ℓʳ}` sends its image in
`H²(G_K, μ_{ℓˢ}^{⊗2})` to its image in `H²(G_K, μ_{ℓʳ}^{⊗2})`. -/
@[simp]
theorem explicitCoeff2_kummerCoeffPow_explicitCoeff2_tateTwistTwoProj {r s : ℕ} (h : r ≤ s)
    (x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) :
    explicitCoeff2 _ _ (mapDistribMulActionHom 2 (kummerCoeffPow K (pow_dvd_pow ℓ h)))
        continuous_of_discreteTopology
        (explicitCoeff2 _ _ (tateTwistTwoProj ℓ K s) (continuous_tateTwistTwoProj s) x) =
      explicitCoeff2 _ _ (tateTwistTwoProj ℓ K r) (continuous_tateTwistTwoProj r) x := by
  have hc : (mapDistribMulActionHom 2 (kummerCoeffPow K (pow_dvd_pow ℓ h))).comp
      (tateTwistTwoProj ℓ K s) = tateTwistTwoProj ℓ K r :=
    DistribMulActionHom.ext fun z ↦ (mapDistribMulActionHom_apply _ _).trans
      (map_kummerCoeffPow_tateTwistTwoProj h z)
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff2_comp]
  simp only [hc]

/-- **The reduction `ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2}` is surjective.** If `ℓ = 0` in `K`, both sides vanish. -/
theorem tateTwistTwoProj_surjective (r : ℕ) :
    Function.Surjective (tateTwistTwoProj ℓ K r) := fun t ↦ by
  rcases eq_or_ne (ℓ : K) 0 with h | h
  · have : CharP K ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 h
    have := expChar_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective ℓ
    have := subsingleton_rootsOfUnity_prime_pow (R := SeparableClosure K) ℓ r
    refine ⟨0, ?_⟩
    rw [map_zero, ← one_nsmul t]
    exact (DiagonalTensorPower.nsmul_eq_zero (fun _ ↦ Subsingleton.elim _ _) two_ne_zero t).symm
  have : NeZero (ℓ : K) := ⟨h⟩
  obtain ⟨x, hx⟩ := PadicTateTwist.exists_span_singleton_eq_top ℓ (SeparableClosure K)
  obtain ⟨y, rfl⟩ := (tmulPairing_bijective (PadicTateTwist.mem_zmultiples_proj hx r)).surjective t
  obtain ⟨y, rfl⟩ := PadicTateTwist.proj_surjective r y
  exact ⟨_, tateTwistTwoProj_tmul r x y⟩

/-- **The kernel of the reduction `ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2}` is `ℓʳ ℤ_ℓ(2)`.** -/
theorem tateTwistTwoProj_eq_zero_iff {r : ℕ} {z : PadicTateTwistTwo ℓ (SeparableClosure K)} :
    tateTwistTwoProj ℓ K r z = 0 ↔ ∃ w, ℓ ^ r • w = z := by
  rcases eq_or_ne (ℓ : K) 0 with h | h
  · have : CharP K ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 h
    have := expChar_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective ℓ
    have := PadicTateTwist.subsingleton_of_expChar ℓ (SeparableClosure K)
    have := (PadicTateTwistTwo.equivTensorProduct ℓ (SeparableClosure K)).toEquiv.subsingleton
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ by rw [Subsingleton.elim z 0, map_zero]⟩
  have : NeZero (ℓ : K) := ⟨h⟩
  constructor
  · obtain ⟨x, hx⟩ := PadicTateTwist.exists_span_singleton_eq_top ℓ (SeparableClosure K)
    -- every element of `ℤ_ℓ(2)` is of the form `x ⊗ y`, for the generator `x` of `ℤ_ℓ(1)`
    obtain ⟨y, hy⟩ := TensorProduct.exists_eq_tmul_of_span_singleton_eq_top_left hx
      (PadicTateTwistTwo.equivTensorProduct ℓ _ z)
    obtain rfl : PadicTateTwistTwo.tmul ℓ _ x y = z :=
      (PadicTateTwistTwo.equivTensorProduct ℓ _).injective (by simp [hy])
    rw [tateTwistTwoProj_tmul,
      map_eq_zero_iff _ (tmulPairing_bijective (PadicTateTwist.mem_zmultiples_proj hx r)).injective,
      PadicTateTwist.proj_eq_zero_iff]
    rintro ⟨w, rfl⟩
    exact ⟨_, (map_nsmul _ _ _).symm⟩
  · rintro ⟨w, rfl⟩
    rw [map_nsmul]
    exact DiagonalTensorPower.nsmul_eq_zero (nsmul_additive_rootsOfUnity_eq_zero _) two_ne_zero _

/-- **The cup product along `ℤ_ℓ(1) × ℤ_ℓ(1) → ℤ_ℓ(2)` reduces to the cup product along
`μ_{ℓʳ} × μ_{ℓʳ} → μ_{ℓʳ}^{⊗2}`** at every level `ℓʳ`. -/
theorem explicitCoeff2_tateTwistTwoProj_explicitCup11 (r : ℕ)
    (x y : H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))) :
    explicitCoeff2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
        (tateTwistTwoProj ℓ K r) (continuous_tateTwistTwoProj r)
        (explicitCup11 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))
          (PadicTateTwist ℓ (SeparableClosure K)) (PadicTateTwistTwo ℓ (SeparableClosure K))
          (PadicTateTwistTwo.tmul ℓ (SeparableClosure K)) PadicTateTwistTwo.continuous_tmul
          (fun σ x y ↦ (PadicTateTwistTwo.galois_smul_tmul σ x y).symm) x y) =
      explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) (KummerCoeff K (ℓ ^ r))
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) 2)
        (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r))) continuous_of_discreteTopology
        smul_tmulPairing
        (explicitCoeff1 _ _ (tateTwistProj ℓ K r) (continuous_tateTwistProj r) x)
        (explicitCoeff1 _ _ (tateTwistProj ℓ K r) (continuous_tateTwistProj r) y) :=
  explicitCoeff2_explicitCup11 _ _ _ _ _ _ _ (PadicTateTwistTwo.tmul ℓ (SeparableClosure K))
    PadicTateTwistTwo.continuous_tmul (fun σ x y ↦ (PadicTateTwistTwo.galois_smul_tmul σ x y).symm)
    (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r))) continuous_of_discreteTopology
    smul_tmulPairing (tateTwistProj ℓ K r)
    (tateTwistProj ℓ K r) (tateTwistTwoProj ℓ K r) (continuous_tateTwistProj r)
    (continuous_tateTwistProj r) (continuous_tateTwistTwoProj r)
    (fun x y ↦ by simp only [tateTwistTwoProj_tmul, tateTwistProj_apply]) x y

/-- **The adic cup product reduces to the cup product of finite Kummer classes** of every level
`ℓʳ`. -/
theorem explicitCoeff2_tateTwistTwoProj_adicKummerCup (hℓ : IsUnit (ℓ : K)) (r : ℕ) (a b : Kˣ) :
    explicitCoeff2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
        (tateTwistTwoProj ℓ K r) (continuous_tateTwistTwoProj r) (adicKummerCup ℓ K hℓ a b) =
      explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) (KummerCoeff K (ℓ ^ r))
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) 2)
        (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r))) continuous_of_discreteTopology
        smul_tmulPairing (kummerMap K (ℓ ^ r) (hℓ.natCast_pow r) a).toAdd
        (kummerMap K (ℓ ^ r) (hℓ.natCast_pow r) b).toAdd := by
  rw [adicKummerCup_def, explicitCoeff2_tateTwistTwoProj_explicitCup11,
    explicitCoeff1_tateTwistProj_padicTateTwistKummerMap,
    explicitCoeff1_tateTwistProj_padicTateTwistKummerMap]

/-- **The adic Tate symbol reduces to the Galois symbol** of every level `ℓʳ`: the reduction
`H²(G_K, ℤ_ℓ(2)) → H²(G_K, μ_{ℓʳ}^{⊗2})` carries `h_K` to the degree-two Galois symbol modulo
`ℓʳ`. -/
theorem explicitH2AddEquivContinuousCohomology_explicitCoeff2_adicTateSymbol
    (hℓ : IsUnit (ℓ : K)) (r : ℕ) (x : SymbolGroup K) :
    explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) 2)
        (explicitCoeff2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
          (tateTwistTwoProj ℓ K r) (continuous_tateTwistTwoProj r) (adicTateSymbol ℓ K hℓ x)) =
      galoisSymbol (hℓ.natCast_pow r) 2 ((MilnorK.degreeTwoEquiv K).symm x) := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    rw [adicTateSymbol_symbol, explicitCoeff2_tateTwistTwoProj_adicKummerCup,
      galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti

end

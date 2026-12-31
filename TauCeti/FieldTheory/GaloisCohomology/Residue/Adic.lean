/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Residue.Basic
public import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.Basic

/-!
# The adic residue map and the adic Tate symbol

Let `O` be a discrete valuation ring with fraction field `K` and residue field `k`, and let `ℓ` be a
prime invertible in `O`. This file constructs the residue map

```text
∂ : H²(K, ℤ_ℓ(2)) → H¹(k, ℤ_ℓ(1))
```

on continuous cohomology with compact coefficients, and proves that it carries the adic Tate symbol
`h_K : K₂(K) → H²(K, ℤ_ℓ(2))` to minus the adic Kummer class of the tame symbol.

The residue maps `H²(K, μ_{ℓʳ} ⊗ μ_{ℓʳ}) → H¹(k, μ_{ℓʳ})` commute with the change of level, and
`H¹(k, ℤ_ℓ(1))` is the inverse limit of the groups `H¹(k, μ_{ℓʳ})`. So there is exactly one map `∂`
whose reduction to every level `ℓʳ` is the residue map of that level. The group `H²(K, ℤ_ℓ(2))` need
not be the limit of the groups `H²(K, μ_{ℓʳ} ⊗ μ_{ℓʳ})`, and this is not used.

The sign convention is that of the finite levels: `∂((π) ⌣ (u)) = (ū)` for a uniformizer `π` and a
unit `u` with residue `ū`.

## Main definitions

* `ValuationSubring.SepPlace.adicResidueH2`: the adic residue map `∂`.

## Main results

* `ValuationSubring.SepPlace.explicitCoeff1_tateTwistProj_adicResidueH2`: the reduction of `∂` to
  level `ℓʳ` is the residue map `ValuationSubring.SepPlace.residueH2`, and
  `ValuationSubring.SepPlace.adicResidueH2_eq_iff`: this determines `∂`.
* `ValuationSubring.SepPlace.adicResidueH2_adicKummerCup_coe_of_irreducible`,
  `ValuationSubring.SepPlace.adicResidueH2_adicKummerCup_coe_left_of_irreducible`,
  `ValuationSubring.SepPlace.adicResidueH2_adicKummerCup_coe_coe` and
  `ValuationSubring.SepPlace.adicResidueH2_adicKummerCup_self_of_irreducible`: the residues of
  the cup products of the adic Kummer classes of uniformizers and units.
* `ValuationSubring.SepPlace.adicResidueH2_surjective`: `∂` is surjective.
* `ValuationSubring.SepPlace.adicResidueH2_adicTateSymbol`: `∂ (h_K x)` is minus the adic Kummer
  class of the tame symbol of `x ∈ K₂(K)`.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
-/

public section

open IsLocalRing TauCeti TauCeti.ContCohomology TauCeti.DiagonalTensorPower

namespace ValuationSubring.SepPlace

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  (w : SepPlace O) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : O))

/-- The residues of the reductions of a class in `H²(K, ℤ_ℓ(2))` are compatible with the change of
level. -/
private theorem explicitCoeff1_kummerCoeffPow_residueH2 (r : ℕ)
    (x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) :
    explicitCoeff1 _ _ (kummerCoeffPow (ResidueField O) (pow_dvd_pow ℓ r.le_succ))
      continuous_of_discreteTopology (w.residueH2 (hℓ.natCast_pow (r + 1))
        (explicitCoeff2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
          (tateTwistTwoProj ℓ K (r + 1)) (continuous_tateTwistTwoProj (r + 1)) x)) =
      w.residueH2 (hℓ.natCast_pow r) (explicitCoeff2 (AbsoluteGaloisGroup K)
        (PadicTateTwistTwo ℓ (SeparableClosure K)) (tateTwistTwoProj ℓ K r)
        (continuous_tateTwistTwoProj r) x) := by
  have h : (mapDistribMulActionHom 2 (kummerCoeffPow K (pow_dvd_pow ℓ r.le_succ))).comp
      (tateTwistTwoProj ℓ K (r + 1)) = tateTwistTwoProj ℓ K r :=
    DistribMulActionHom.ext fun z ↦ (mapDistribMulActionHom_apply _ _).trans
      (map_kummerCoeffPow_tateTwistTwoProj r.le_succ z)
  rw [← w.residueH2_explicitCoeff2_kummerCoeffPow (hℓ.natCast_pow (r + 1))
    (pow_dvd_pow ℓ r.le_succ)]
  refine congrArg _ ((DFunLike.congr_fun (explicitCoeff2_comp _ _ _ _ _ _) x).symm.trans ?_)
  simp only [h]

/-- The residues of the reductions of a class in `H²(K, ℤ_ℓ(2))` come from `H¹(k, ℤ_ℓ(1))`. -/
private theorem exists_forall_explicitCoeff1_eq_residueH2
    (x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) :
    ∃ y, ∀ r, explicitCoeff1 (AbsoluteGaloisGroup (ResidueField O))
        (PadicTateTwist ℓ (SeparableClosure (ResidueField O))) (tateTwistProj ℓ (ResidueField O) r)
        (continuous_tateTwistProj r) y =
      w.residueH2 (hℓ.natCast_pow r) (explicitCoeff2 (AbsoluteGaloisGroup K)
        (PadicTateTwistTwo ℓ (SeparableClosure K)) (tateTwistTwoProj ℓ K r)
        (continuous_tateTwistTwoProj r) x) :=
  exists_forall_explicitCoeff1_tateTwistProj_eq
    (fun r ↦ w.residueH2 (hℓ.natCast_pow r) (explicitCoeff2 (AbsoluteGaloisGroup K)
      (PadicTateTwistTwo ℓ (SeparableClosure K)) (tateTwistTwoProj ℓ K r)
      (continuous_tateTwistTwoProj r) x))
    fun r ↦ w.explicitCoeff1_kummerCoeffPow_residueH2 hℓ r x

/-- **The adic residue map** `∂ : H²(K, ℤ_ℓ(2)) → H¹(k, ℤ_ℓ(1))` of a discrete valuation ring `O`
with fraction field `K` and residue field `k`, for a prime `ℓ` invertible in `O`, read at a
separably closed place `w` over `O`. It is the unique map whose reduction to every level `ℓʳ` is the
residue map `residueH2` of that level (`explicitCoeff1_tateTwistProj_adicResidueH2`). -/
noncomputable def adicResidueH2 :
    H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K)) →+
      H1 (AbsoluteGaloisGroup (ResidueField O))
        (PadicTateTwist ℓ (SeparableClosure (ResidueField O))) :=
  have h := w.exists_forall_explicitCoeff1_eq_residueH2 hℓ
  AddMonoidHom.mk' (fun x ↦ (h x).choose) fun x y ↦ H1_padicTateTwist_ext fun r ↦ by
    rw [map_add, (h (x + y)).choose_spec, (h x).choose_spec, (h y).choose_spec, map_add, map_add]

/-- **The adic residue reduces to the residue of every level** `ℓʳ`. -/
@[simp]
theorem explicitCoeff1_tateTwistProj_adicResidueH2 (r : ℕ)
    (x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) :
    explicitCoeff1 (AbsoluteGaloisGroup (ResidueField O))
        (PadicTateTwist ℓ (SeparableClosure (ResidueField O))) (tateTwistProj ℓ (ResidueField O) r)
        (continuous_tateTwistProj r) (w.adicResidueH2 hℓ x) =
      w.residueH2 (hℓ.natCast_pow r) (explicitCoeff2 (AbsoluteGaloisGroup K)
        (PadicTateTwistTwo ℓ (SeparableClosure K)) (tateTwistTwoProj ℓ K r)
        (continuous_tateTwistTwoProj r) x) :=
  (w.exists_forall_explicitCoeff1_eq_residueH2 hℓ x).choose_spec r

/-- **The adic residue is determined by the residues at finite level**. -/
theorem adicResidueH2_eq_iff
    {x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))}
    {y : H1 (AbsoluteGaloisGroup (ResidueField O))
      (PadicTateTwist ℓ (SeparableClosure (ResidueField O)))} :
    w.adicResidueH2 hℓ x = y ↔ ∀ r, w.residueH2 (hℓ.natCast_pow r)
      (explicitCoeff2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
        (tateTwistTwoProj ℓ K r) (continuous_tateTwistTwoProj r) x) =
      explicitCoeff1 (AbsoluteGaloisGroup (ResidueField O))
        (PadicTateTwist ℓ (SeparableClosure (ResidueField O))) (tateTwistProj ℓ (ResidueField O) r)
        (continuous_tateTwistProj r) y := by
  refine ⟨fun h r ↦ ?_, fun h ↦ H1_padicTateTwist_ext fun r ↦ ?_⟩
  · rw [← h, explicitCoeff1_tateTwistProj_adicResidueH2]
  · rw [explicitCoeff1_tateTwistProj_adicResidueH2, h]

/-! ### Cup products of adic Kummer classes -/

/-- **The adic residue of `(π) ⌣ (u)`** is the adic Kummer class of the residue of `u`, for a
uniformizer `π` and a unit `u` of `O`. -/
theorem adicResidueH2_adicKummerCup_coe_of_irreducible {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) (u : O.unitGroup) :
    w.adicResidueH2 hℓ (adicKummerCup ℓ K hℓ.natCast_of_algebra a u) =
      (padicTateTwistKummerMap ℓ (ResidueField O) hℓ.natCast_of_algebra
        (O.unitGroupToResidueFieldUnits u)).toAdd := by
  refine (w.adicResidueH2_eq_iff hℓ).2 fun r ↦ ?_
  rw [explicitCoeff2_tateTwistTwoProj_adicKummerCup,
    explicitCoeff1_tateTwistProj_padicTateTwistKummerMap]
  exact w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible (hℓ.natCast_pow r) hϖ ha u

/-- **The adic residue of `(u) ⌣ (π)`** is minus the adic Kummer class of the residue of `u`, for a
unit `u` and a uniformizer `π` of `O`. -/
theorem adicResidueH2_adicKummerCup_coe_left_of_irreducible {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) (u : O.unitGroup) :
    w.adicResidueH2 hℓ (adicKummerCup ℓ K hℓ.natCast_of_algebra u a) =
      -(padicTateTwistKummerMap ℓ (ResidueField O) hℓ.natCast_of_algebra
        (O.unitGroupToResidueFieldUnits u)).toAdd := by
  refine (w.adicResidueH2_eq_iff hℓ).2 fun r ↦ ?_
  rw [explicitCoeff2_tateTwistTwoProj_adicKummerCup, map_neg,
    explicitCoeff1_tateTwistProj_padicTateTwistKummerMap]
  exact w.residueH2_explicitCup11_kummerMap_coe_kummerMap_of_irreducible (hℓ.natCast_pow r) hϖ ha u

/-- **The adic residue vanishes on products of two units.** -/
theorem adicResidueH2_adicKummerCup_coe_coe (u v : O.unitGroup) :
    w.adicResidueH2 hℓ (adicKummerCup ℓ K hℓ.natCast_of_algebra u v) = 0 := by
  refine (w.adicResidueH2_eq_iff hℓ).2 fun r ↦ ?_
  rw [explicitCoeff2_tateTwistTwoProj_adicKummerCup, map_zero]
  exact w.residueH2_explicitCup11_kummerMap_coe_kummerMap_coe (hℓ.natCast_pow r) u v

/-- **The adic residue of `(π) ⌣ (π)`** is the adic Kummer class of `-1`, for a uniformizer `π` of
`O`. -/
theorem adicResidueH2_adicKummerCup_self_of_irreducible {ϖ : O} (hϖ : Irreducible ϖ) {a : Kˣ}
    (ha : (a : K) = ϖ) :
    w.adicResidueH2 hℓ (adicKummerCup ℓ K hℓ.natCast_of_algebra a a) =
      (padicTateTwistKummerMap ℓ (ResidueField O) hℓ.natCast_of_algebra (-1)).toAdd := by
  refine (w.adicResidueH2_eq_iff hℓ).2 fun r ↦ ?_
  rw [explicitCoeff2_tateTwistTwoProj_adicKummerCup,
    explicitCoeff1_tateTwistProj_padicTateTwistKummerMap]
  exact w.residueH2_explicitCup11_kummerMap_self_of_irreducible (hℓ.natCast_pow r) hϖ ha

omit [IsDiscreteValuationRing O] [Fact ℓ.Prime] in
/-- Every class in `H¹(k, ℤ_ℓ(1))` has reductions the Kummer classes of the residues of a sequence
of units `uᵣ` of `O` with `uᵣ₊₁ = uᵣ cᵣ ^ ℓʳ`. -/
private theorem exists_unitGroup_kummerMap_eq
    (y : H1 (AbsoluteGaloisGroup (ResidueField O))
      (PadicTateTwist ℓ (SeparableClosure (ResidueField O)))) :
    ∃ u : ℕ → O.unitGroup, ∀ r, (kummerMap (ResidueField O) (ℓ ^ r)
        (hℓ.natCast_pow r).natCast_of_algebra (O.unitGroupToResidueFieldUnits (u r))).toAdd =
      explicitCoeff1 (AbsoluteGaloisGroup (ResidueField O))
        (PadicTateTwist ℓ (SeparableClosure (ResidueField O))) (tateTwistProj ℓ (ResidueField O) r)
        (continuous_tateTwistProj r) y ∧ ∃ c : O.unitGroup, u (r + 1) = u r * c ^ ℓ ^ r := by
  have hk (r : ℕ) : IsUnit ((ℓ ^ r : ℕ) : ResidueField O) := (hℓ.natCast_pow r).natCast_of_algebra
  let P (r : ℕ) (u : O.unitGroup) : Prop :=
    (kummerMap (ResidueField O) (ℓ ^ r) (hk r) (O.unitGroupToResidueFieldUnits u)).toAdd =
      explicitCoeff1 (AbsoluteGaloisGroup (ResidueField O))
        (PadicTateTwist ℓ (SeparableClosure (ResidueField O))) (tateTwistProj ℓ (ResidueField O) r)
        (continuous_tateTwistProj r) y
  have hP (r : ℕ) : ∃ u, P r u := by
    obtain ⟨b, hb⟩ := kummerMap_surjective (hk r) (.ofAdd (explicitCoeff1
      (AbsoluteGaloisGroup (ResidueField O)) (PadicTateTwist ℓ (SeparableClosure (ResidueField O)))
      (tateTwistProj ℓ (ResidueField O) r) (continuous_tateTwistProj r) y))
    obtain ⟨u, rfl⟩ := O.surjective_unitGroupToResidueFieldUnits b
    exact ⟨u, (congrArg Multiplicative.toAdd hb).trans (toAdd_ofAdd _)⟩
  -- a unit for level `r` can be changed by an `ℓʳ`-th power into one for level `r + 1`
  have step (r : ℕ) (u : {u // P r u}) :
      ∃ u' : {u // P (r + 1) u}, ∃ c : O.unitGroup, u'.val = u.val * c ^ ℓ ^ r := by
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := hP (r + 1)
    have hvu : kummerMap (ResidueField O) (ℓ ^ r) (hk r) (O.unitGroupToResidueFieldUnits (v / u)) =
        1 := by
      rw [map_div, map_div, div_eq_one]
      refine Multiplicative.toAdd.injective (.trans ?_ hu.symm)
      rw [← explicitCoeff1_kummerCoeffPow_kummerMap (hk (r + 1)) (pow_dvd_pow ℓ r.le_succ), hv]
      exact explicitCoeff1_explicitCoeff1 _ _ _ _ _ _ _ _
        (fun z ↦ by
          simpa only [tateTwistProj_apply] using kummerCoeffPow_padicTateTwist_proj r.le_succ z) y
    obtain ⟨c, hc⟩ := (kummerMap_eq_one_iff (hk r) _).1 hvu
    obtain ⟨c, rfl⟩ := O.surjective_unitGroupToResidueFieldUnits c
    refine ⟨⟨u * c ^ ℓ ^ r, ?_⟩, c, rfl⟩
    have : O.unitGroupToResidueFieldUnits (u * c ^ ℓ ^ r) = O.unitGroupToResidueFieldUnits v := by
      rw [map_mul, map_pow, hc, ← map_mul, mul_div_cancel]
    exact (congrArg (fun b ↦ (kummerMap (ResidueField O) _ (hk (r + 1)) b).toAdd) this).trans hv
  choose next c hc using step
  let u (r : ℕ) : {u // P r u} := Nat.rec ⟨_, (hP 0).choose_spec⟩ next r
  exact ⟨fun r ↦ (u r).val, fun r ↦ ⟨(u r).property, c r (u r), hc r (u r)⟩⟩

/-- **The adic residue map is surjective.** -/
theorem adicResidueH2_surjective : Function.Surjective (w.adicResidueH2 hℓ) := by
  intro y
  obtain ⟨u, hu⟩ := exists_unitGroup_kummerMap_eq hℓ y
  -- the Kummer classes of the units `u r` form a class `z` in `H¹(K, ℤ_ℓ(1))`
  obtain ⟨z, hz⟩ := exists_forall_explicitCoeff1_tateTwistProj_eq (ℓ := ℓ)
    (fun r ↦ (kummerMap K (ℓ ^ r) (hℓ.natCast_pow r).natCast_of_algebra (u r : Kˣ)).toAdd)
    fun r ↦ by
      obtain ⟨c, hc⟩ := (hu r).2
      rw [explicitCoeff1_kummerCoeffPow_kummerMap, hc, Subgroup.coe_mul, map_mul, Subgroup.coe_pow,
        (kummerMap_eq_one_iff _ _).2 ⟨_, rfl⟩, mul_one]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let a : Kˣ := Units.mk0 (ϖ : K) (by simpa using hϖ.ne_zero)
  refine ⟨explicitCup11 _ _ _ _ (PadicTateTwistTwo.tmul ℓ (SeparableClosure K))
    PadicTateTwistTwo.continuous_tmul (fun σ x y ↦ (PadicTateTwistTwo.galois_smul_tmul σ x y).symm)
    (padicTateTwistKummerMap ℓ K hℓ.natCast_of_algebra a).toAdd z,
    (w.adicResidueH2_eq_iff hℓ).2 fun r ↦ ?_⟩
  rw [explicitCoeff2_tateTwistTwoProj_explicitCup11, hz,
    explicitCoeff1_tateTwistProj_padicTateTwistKummerMap, ← (hu r).1]
  exact w.residueH2_explicitCup11_kummerMap_kummerMap_coe_of_irreducible (hℓ.natCast_pow r) hϖ rfl
    (u r)

/-! ### Comparison with the tame symbol -/

/-- **The adic Tate symbol and the tame symbol.** For a surjective discrete valuation `v` of `K` and
a prime `ℓ` invertible in its valuation ring, the adic residue of the Tate symbol
`h_K x ∈ H²(K, ℤ_ℓ(2))` of `x ∈ K₂(K)` is minus the adic Kummer class of the tame symbol of `x`. -/
theorem adicResidueH2_adicTateSymbol {v : Valuation K (WithZero (Multiplicative ℤ))}
    [IsDiscreteValuationRing v.valuationSubring] (hv : Function.Surjective v)
    (w : SepPlace v.valuationSubring) (hℓ : IsUnit (ℓ : v.valuationSubring)) (x : SymbolGroup K) :
    w.adicResidueH2 hℓ (adicTateSymbol ℓ K hℓ.natCast_of_algebra x) =
      -(padicTateTwistKummerMap ℓ (ResidueField v.valuationSubring) hℓ.natCast_of_algebra
        (v.tameSymbolHom x).toMul).toAdd := by
  refine (w.adicResidueH2_eq_iff hℓ).2 fun r ↦ ?_
  rw [map_neg, explicitCoeff1_tateTwistProj_padicTateTwistKummerMap,
    ← w.residueH2_galoisSymbol hv (hℓ.natCast_pow r) x,
    ← explicitH2AddEquivContinuousCohomology_explicitCoeff2_adicTateSymbol,
    AddEquiv.symm_apply_apply]

end ValuationSubring.SepPlace

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Bockstein.CharacterCarry
public import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# `H²(G_K, ℤ/n)` and the Brauer group of a field with a primitive `n`-th root of unity

Let `K` be a field, `n ≥ 1`, and `ζ ∈ K` a primitive `n`-th root of unity; then `n` is invertible
in `K`. Let `G_K` act trivially on `ℤ/n`. The equivariant map `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k`,
identifies `H²(G_K, ℤ/n)` with the `n`-torsion of the cohomological Brauer group
`H²(G_K, (Kˢ)ˣ)`.

Under this identification the connecting class `δχ ∈ H²(G_K, ℤ/n)` of a character
`χ : G_K → ℚ/ℤ`, for the sequence `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0`, is the class of the carry cocycle
`(g, h) ↦ ζ ^ (χ'(g) + χ'(h) - χ'(gh))`, with sign `+1`. This is the Brauer class `ζ ∪ δχ` whose
local invariants class field theory computes. So a Brauer class killed by `n` can be compared with
the connecting classes of characters by means of local invariants.

## Main definitions

* `TauCeti.zmodCoeffToUnits`: the equivariant map `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k`.
* `TauCeti.h2ZModEquivTorsionBy`: the isomorphism of `H²(G_K, ℤ/n)` with the `n`-torsion of
  `H²(G_K, (Kˢ)ˣ)`.

## Main results

* `TauCeti.explicitCoeff2_zmodCoeffToUnits_injective` and
  `TauCeti.mem_range_explicitCoeff2_zmodCoeffToUnits_iff`: injectivity and the image.
* `TauCeti.explicitCoeff2_zmodCoeffToUnits_explicitDelta1_characterCocycle`: the image of `δχ` is
  the carry class of `χ` and `ζ`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, §1 and §2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1).
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

universe u v

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n)

include hζ in
/-- A field with a primitive `n`-th root of unity, `n ≠ 0`, has `n` invertible. -/
private theorem isUnit_natCast_of_root : IsUnit (n : K) :=
  IsUnit.mk0 _ (IsPrimitiveRoot.coe_units_iff.2 hζ).neZero'.out

include hζ in
omit [NeZero n] in
/-- The image of `ζ` in the separable closure is a primitive `n`-th root of unity. -/
private theorem isPrimitiveRoot_map :
    IsPrimitiveRoot (Units.map (algebraMap K (SeparableClosure K)).toMonoidHom ζ) n :=
  hζ.map_of_injective (Units.map_injective (algebraMap K (SeparableClosure K)).injective)

variable [DistribMulAction (AbsoluteGaloisGroup K) (ZMod n)]
  (hZ : ∀ (g : AbsoluteGaloisGroup K) (x : ZMod n), g • x = x)

/-- The equivariant isomorphism `ℤ/n → μₙ`, `k ↦ ζ ^ k`, for a primitive `n`-th root of unity `ζ`
of `K`, as an equivariant homomorphism. -/
private def zmodToKummerCoeff : ZMod n →+[AbsoluteGaloisGroup K] KummerCoeff K n :=
  { (isPrimitiveRoot_map hζ).zmodEquivRootsOfUnity.toAddMonoidHom with
    map_smul' := fun g x ↦ by
      rw [hZ]
      exact (smul_kummerCoeff_eq_self (IsPrimitiveRoot.coe_units_iff.2 hζ) g _).symm }

private theorem zmodToKummerCoeff_bijective : Function.Bijective (zmodToKummerCoeff hζ hZ) :=
  (isPrimitiveRoot_map hζ).zmodEquivRootsOfUnity.bijective

/-- The equivariant map `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k`, for a primitive `n`-th root of unity `ζ` of
`K` and the trivial action on `ℤ/n`. -/
def zmodCoeffToUnits : ZMod n →+[AbsoluteGaloisGroup K] UnitsCoeff K :=
  (kummerCoeffInclHom K n).comp (zmodToKummerCoeff hζ hZ)

private theorem zmodCoeffToUnits_apply (x : ZMod n) :
    zmodCoeffToUnits hζ hZ x = kummerCoeffIncl K n (zmodToKummerCoeff hζ hZ x) := by
  rw [zmodCoeffToUnits, DistribMulActionHom.comp_apply, kummerCoeffInclHom_apply]

/-- The map `ℤ/n → (Kˢ)ˣ` sends the class of an integer `k` to `ζ ^ k`. -/
@[simp]
theorem toMul_zmodCoeffToUnits_intCast (k : ℤ) :
    (zmodCoeffToUnits hζ hZ (k : ZMod n)).toMul =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom ζ ^ k :=
  (congrArg Additive.toMul (zmodCoeffToUnits_apply hζ hZ k)).trans
    ((toMul_kummerCoeffIncl K n _).trans
      ((isPrimitiveRoot_map hζ).coe_zmodEquivRootsOfUnity_apply_intCast k))

/-- The map `ℤ/n → (Kˢ)ˣ` sends `1` to `ζ`. -/
@[simp]
theorem toMul_zmodCoeffToUnits_one :
    (zmodCoeffToUnits hζ hZ 1).toMul =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom ζ := by
  have h := toMul_zmodCoeffToUnits_intCast hζ hZ 1
  rwa [Int.cast_one, zpow_one] at h

/-- The map `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k`, is injective. -/
theorem zmodCoeffToUnits_injective : Function.Injective (zmodCoeffToUnits hζ hZ) :=
  fun _ _ h ↦ (zmodToKummerCoeff_bijective hζ hZ).injective <| kummerCoeffIncl_injective K n <|
    (zmodCoeffToUnits_apply hζ hZ _).symm.trans (h.trans (zmodCoeffToUnits_apply hζ hZ _))

variable [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n)]

/-- The map on `H²` factors through `H²(G_K, μₙ)`. -/
private theorem explicitCoeff2_zmodCoeffToUnits :
    explicitCoeff2 _ _ (zmodCoeffToUnits hζ hZ) continuous_of_discreteTopology =
      (explicitCoeff2 _ _ (kummerShortExact K n (isUnit_natCast_of_root hζ)).inclDistribMulActionHom
        continuous_of_discreteTopology).comp
      (explicitCoeff2 _ _ (zmodToKummerCoeff hζ hZ) continuous_of_discreteTopology) := by
  simp only [kummerShortExact_inclDistribMulActionHom]
  exact explicitCoeff2_comp _ _ (zmodToKummerCoeff hζ hZ) (kummerCoeffInclHom K n)
    continuous_of_discreteTopology continuous_of_discreteTopology

/-- **`H²(G_K, ℤ/n) → H²(G_K, (Kˢ)ˣ)` is injective**, for the map `k ↦ ζ ^ k` of a primitive
`n`-th root of unity `ζ ∈ K`. -/
theorem explicitCoeff2_zmodCoeffToUnits_injective :
    Function.Injective (explicitCoeff2 _ _ (zmodCoeffToUnits hζ hZ)
      continuous_of_discreteTopology) := by
  rw [explicitCoeff2_zmodCoeffToUnits]
  exact (explicitCoeff2_kummerShortExact_incl_injective K (isUnit_natCast_of_root hζ)).comp
    (explicitCoeff2_bijective _ _ (zmodToKummerCoeff_bijective hζ hZ)).injective

/-- **The image of `H²(G_K, ℤ/n)` in `H²(G_K, (Kˢ)ˣ)` is the `n`-torsion**, for the map
`k ↦ ζ ^ k` of a primitive `n`-th root of unity `ζ ∈ K`. -/
theorem mem_range_explicitCoeff2_zmodCoeffToUnits_iff
    (x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :
    x ∈ (explicitCoeff2 _ _ (zmodCoeffToUnits hζ hZ) continuous_of_discreteTopology).range ↔
      n • x = 0 := by
  rw [← mem_range_explicitCoeff2_kummerShortExact_incl_iff K (isUnit_natCast_of_root hζ),
    explicitCoeff2_zmodCoeffToUnits]
  refine ⟨fun ⟨y, hy⟩ ↦ AddMonoidHom.mem_range.2 ⟨explicitCoeff2 _ _ (zmodToKummerCoeff hζ hZ)
    continuous_of_discreteTopology y, hy⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ :=
    (explicitCoeff2_bijective _ _ (zmodToKummerCoeff_bijective hζ hZ)).surjective y
  exact AddMonoidHom.mem_range.2 ⟨z, hy⟩

/-- The elements of `H²(G_K, (Kˢ)ˣ)` killed by `m` form the `m`-torsion subgroup. -/
private theorem nsmul_eq_zero_iff_mem_torsionBy (m : ℕ)
    (x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :
    m • x = 0 ↔ x ∈ AddSubgroup.torsionBy (H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) (m : ℤ) := by
  rw [← natCast_zsmul]
  exact Iff.rfl

/-- An injective homomorphism with range `T` is an isomorphism onto `T`. -/
private def equivOfRange {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    (hf : Function.Injective f) (T : AddSubgroup A) (h : ∀ x, x ∈ f.range ↔ x ∈ T) : B ≃+ T :=
  (AddMonoidHom.ofInjective hf).trans (AddEquiv.addSubgroupCongr (AddSubgroup.ext h))

private theorem coe_equivOfRange_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)
    (hf : Function.Injective f) (T : AddSubgroup A) (h : ∀ x, x ∈ f.range ↔ x ∈ T) (x : B) :
    (equivOfRange f hf T h x : A) = f x :=
  rfl

/-- **`H²(G_K, ℤ/n)` is the `n`-torsion of the cohomological Brauer group** of a field `K` with a
primitive `n`-th root of unity `ζ`, by the coefficient map `k ↦ ζ ^ k`. -/
def h2ZModEquivTorsionBy :
    H2 (AbsoluteGaloisGroup K) (ZMod n) ≃+
      AddSubgroup.torsionBy (H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) (n : ℤ) :=
  equivOfRange _ (explicitCoeff2_zmodCoeffToUnits_injective hζ hZ) _ fun x ↦
    (mem_range_explicitCoeff2_zmodCoeffToUnits_iff hζ hZ x).trans
      (nsmul_eq_zero_iff_mem_torsionBy n x)

/-- The isomorphism with the `n`-torsion is the coefficient map of `k ↦ ζ ^ k`. -/
theorem coe_h2ZModEquivTorsionBy_apply (x : H2 (AbsoluteGaloisGroup K) (ZMod n)) :
    (h2ZModEquivTorsionBy hζ hZ x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) =
      explicitCoeff2 _ _ (zmodCoeffToUnits hζ hZ) continuous_of_discreteTopology x :=
  coe_equivOfRange_apply _ _ _ _ x

variable {C : Type v} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction (AbsoluteGaloisGroup K) C] [ContinuousSMul (AbsoluteGaloisGroup K) C]
  (e : C ≃+ AddCircle (1 : ℚ)) (hC : ∀ (g : AbsoluteGaloisGroup K) (x : C), g • x = x)

/-- **The Brauer class of the connecting class of a character.** Let `ζ ∈ K` be a primitive `n`-th
root of unity and `χ : G_K → ℚ/ℤ` a character with open kernel. The coefficient map `k ↦ ζ ^ k`
sends the image of `χ` under the connecting map `H¹(G_K, ℚ/ℤ) → H²(G_K, ℤ/n)` of
`0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0` to the class of the carry cocycle of `χ` and `ζ`. -/
theorem explicitCoeff2_zmodCoeffToUnits_explicitDelta1_characterCocycle
    (χ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) :
    explicitCoeff2 _ _ (zmodCoeffToUnits hζ hZ) continuous_of_discreteTopology
        ((zmodRatCircleShortExact (AbsoluteGaloisGroup K) C e n hZ hC).explicitDelta1
          (characterCocycle e hC χ hχ : H1 (AbsoluteGaloisGroup K) C)) =
      (characterCarryCocycle χ hχ (baseUnitsEquivInvariants K (.ofMul ζ)) :
        H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) := by
  -- the coefficient map sends the invariant `1` to the invariant `ζ`
  have h : explicitCoeff0 (AbsoluteGaloisGroup K) (ZMod n) (zmodCoeffToUnits hζ hZ)
      ⟨1, (FixedPoints.mem_addSubgroup (AbsoluteGaloisGroup K) (ZMod n) 1).2 fun g ↦ hZ g 1⟩ =
        baseUnitsEquivInvariants K (.ofMul ζ) :=
    Subtype.ext <| (coe_explicitCoeff0 _ _ _ _).trans <| Additive.toMul.injective <|
      (toMul_zmodCoeffToUnits_one hζ hZ).trans
        (toMul_coe_baseUnitsEquivInvariants K (.ofMul ζ)).symm
  exact (congrArg (explicitCoeff2 _ _ (zmodCoeffToUnits hζ hZ) continuous_of_discreteTopology)
    (explicitDelta1_zmodRatCircleShortExact_characterCocycle e hZ hC χ hχ)).trans <|
    (explicitCoeff2_characterCarryCocycle _ _ χ hχ _).trans <|
      congrArg (fun a : H0 (AbsoluteGaloisGroup K) (UnitsCoeff K) ↦
        (characterCarryCocycle χ hχ a : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))) h

end TauCeti

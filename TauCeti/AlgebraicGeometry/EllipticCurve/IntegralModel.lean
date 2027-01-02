/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Field
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Changes of variables between integral models

A change of variables `D : VariableChange K` carrying one integral Weierstrass model to another
need not be integral itself: its scaling factor `D.u` is a unit of `K`, and `D.r`, `D.s`, `D.t` are
elements of `K`. This file shows that when `R` is integrally closed in `K`, as soon as `D.u` lies
in `R` so do `D.r`, `D.s` and `D.t`, and hence that when `D.u` comes from a unit of `R`, `D` is the
base change of a `VariableChange R`. Further facts about integral models sit beside it: over a
domain with fraction field `K` every equation has an integral model, obtained by clearing a common
denominator of the coefficients; a change of variables whose `u⁻¹`, `r`, `s` and `t` lie in `R`
preserves integrality, and one defined over `R` acts on the integral model; integrality is
inherited by a larger ring of a tower, and by a smaller one along a surjection; and when `R → K`
is injective the integral model is unique, and it commutes with base change along a map `R → S`
compatible with `K → L`.

## Main results

* `WeierstrassCurve.VariableChange.isInteger_r_s_t_of_smul_eq`: for `R` integrally closed in `K`,
  if `D • W₁ = W₂` with `W₁` and `W₂` integral over `R` and `D.u ∈ R`, then `D.r`, `D.s` and
  `D.t` lie in `R` (Silverman VII.1.3(d)).
* `WeierstrassCurve.VariableChange.exists_baseChange_eq_of_smul_eq`: for `R` integrally closed in
  `K` (`IsIntegrallyClosedIn R K`), if `D • W₁ = W₂` with `W₁` and `W₂` integral over `R` and `D.u`
  the image of a unit of `R`, then `D = C₀.baseChange K` for some `C₀ : VariableChange R`.
* `WeierstrassCurve.exists_smul_isIntegral`: every equation over `K` has an integral model over a
  ring `R` with fraction field `K`.
* `WeierstrassCurve.isIntegral_smul_of_exists_lift`: a change of variables whose `u⁻¹`, `r`, `s`
  and `t` lie in `R` preserves integrality.
* `WeierstrassCurve.isIntegral_baseChange_smul`, `WeierstrassCurve.isIntegral_baseChange_smul_iff`
  and `WeierstrassCurve.integralModel_baseChange_smul`: a change of variables defined over `R`
  preserves integrality in both directions, and acts on the integral model.
* `WeierstrassCurve.IsIntegral.of_isScalarTower`: integrality passes to a larger ring of the
  tower.
* `WeierstrassCurve.isIntegral_iff_of_surjective`: along a surjective map of the tower,
  integrality passes back down.
* `WeierstrassCurve.integralModel_eq_of_baseChange_eq`: the integral model is the equation over
  `R` with the given base change.
* `WeierstrassCurve.integralModel_j_eq`: the j-invariant of an elliptic integral model maps to the
  j-invariant of the equation.
* `WeierstrassCurve.isIntegral_baseChange_of_isScalarTower` and
  `WeierstrassCurve.integralModel_baseChange_eq_map`: an equation over the bottom ring of a tower
  is integral over the intermediate ring, where its integral model is the mapped equation.
* `WeierstrassCurve.integralModel_baseChange_self`: the integral model of the base change of an
  equation over `R` is that equation.
* `WeierstrassCurve.IsIntegral.baseChange` and `WeierstrassCurve.integralModel_baseChange`:
  integrality is preserved by base change along a map `R → S` compatible with `K → L`, and the
  integral model of the base change is the image of the integral model.
* `WeierstrassCurve.exists_isElliptic_integralModel_baseChange_and_map_residue_eq`: good reduction
  is preserved by base change to a local ring `S`.
* `WeierstrassCurve.IsIntegral.map_ringEquiv`: integrality is likewise preserved along an
  isomorphism `e : R ≃+* R'` extended by an isomorphism `σ : K ≃+* K'`.

The integral-closedness hypothesis is what the proof actually consumes. A discrete valuation ring
with its fraction field is the intended application and satisfies it through
`isIntegrallyClosed_iff_isIntegrallyClosedIn`, but no valuation is used anywhere below.

## How it is proved

Each of `r`, `s`, `t` is exhibited as a root of an explicit **monic** polynomial over `R`, built
from the change-of-variables formulas for the invariants, and `R` is integrally closed:

* `r` from the `b₆`- and `b₈`-relations, as a root of a quartic. The two are combined as
  `b₈-relation − r · b₆-relation`: that cancels the `r³ · b₂` terms and turns `3r⁴ − 4r⁴` into
  `−r⁴`, leaving `b₈ + 2r · b₆ + r² · b₄ − r⁴`. The `r⁴` term does not cancel and must not — it is
  the quartic's leading term;
* `s` from the `a₂`-relation, as a root of a quadratic, once `r` is known to lie in `R`;
* `t` from the `a₆`-relation, likewise a quadratic, once `r` is known.

## Provenance

The descent is ported from FLT, https://github.com/ImperialCollegeLondon/FLT
@ `bc2fe8ff7396469a16c2a6d51d6117f5825d93a0` (Apache-2.0), file
`FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean`, declaration
`WeierstrassCurve.exists_variableChange_baseChange_eq_of_smul_eq`, by Kevin Buzzard;
`exists_smul_isIntegral`, `isIntegral_smul_of_exists_lift`, `IsIntegral.of_isScalarTower` and the
base-change lemmas are not from that source. The source
commit is FLT PR #1088, "Quadratic twist to split multiplicative reduction". The mathematics is
unchanged: the same three polynomials, the same `linear_combination` certificates. Three
hypotheses are weakened relative to the source, which
states the descent for a discrete valuation ring and a unit scaling factor: the integrality
certificates need only `Algebra R K` and a scaling factor in `R`, and the assembly needs only
`IsIntegrallyClosedIn R K`.
-/

public section

namespace WeierstrassCurve

namespace VariableChange

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-! ### The three integrality certificates

These need nothing of `R` beyond its algebra structure on `K`: each exhibits a monic polynomial
over `R` killing the coordinate. Integral closedness enters only in the assembly below, which is
where the roots are pulled back into `R`. -/

/-- **`r` is integral**: it is a root of the monic quartic obtained from the `b₆`- and
`b₈`-relations as `b₈-relation − r · b₆-relation`. -/
private theorem isIntegral_r_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) : _root_.IsIntegral R D.r := by
  have hb₆ : (↑D.u : K) ^ 6 * W₂.b₆
      = W₁.b₆ + 2 * D.r * W₁.b₄ + D.r ^ 2 * W₁.b₂ + 4 * D.r ^ 3 := by
    rw [← hD, variableChange_b₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  have hb₈ : (↑D.u : K) ^ 8 * W₂.b₈
      = W₁.b₈ + 3 * D.r * W₁.b₆ + 3 * D.r ^ 2 * W₁.b₄ + D.r ^ 3 * W₁.b₂ + 3 * D.r ^ 4 := by
    rw [← hD, variableChange_b₈]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine ⟨.X ^ 4 + (.C (-(W₁.integralModel R).b₄) * .X ^ 2
      + .C (-(2 * (W₁.integralModel R).b₆) - u₀ ^ 6 * (W₂.integralModel R).b₆) * .X
      + .C (u₀ ^ 8 * (W₂.integralModel R).b₈ - (W₁.integralModel R).b₈)),
    Polynomial.monic_X_pow_add (by compute_degree!), ?_⟩
  rw [← Polynomial.aeval_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C]
  rw [integralModel_b₄_eq R W₁, integralModel_b₆_eq R W₁, integralModel_b₈_eq R W₁,
    integralModel_b₆_eq R W₂, integralModel_b₈_eq R W₂, hau]
  linear_combination hb₈ - D.r * hb₆

/-- **`s` is integral**, given an integral representative `rR` of `r`: it is a root of the monic
quadratic coming from the `a₂`-relation. -/
private theorem isIntegral_s_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    _root_.IsIntegral R D.s := by
  have ha₂ : (↑D.u : K) ^ 2 * W₂.a₂ = W₁.a₂ - D.s * W₁.a₁ + 3 * D.r - D.s ^ 2 := by
    rw [← hD, variableChange_a₂]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine IsIntegral.of_sq_add_mul_add_eq_zero (b := algebraMap R K (W₁.integralModel R).a₁)
    (c := algebraMap R K (u₀ ^ 2 * (W₂.integralModel R).a₂
      - (W₁.integralModel R).a₂ - 3 * rR)) isIntegral_algebraMap isIntegral_algebraMap (.all _ _) ?_
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₂_eq R W₂, hau, hrR]
  linear_combination ha₂

/-- **`t` is integral**, given an integral representative `rR` of `r`: it is a root of the monic
quadratic coming from the `a₆`-relation. -/
private theorem isIntegral_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    _root_.IsIntegral R D.t := by
  have ha₆ : (↑D.u : K) ^ 6 * W₂.a₆ = W₁.a₆ + D.r * W₁.a₄ + D.r ^ 2 * W₁.a₂ + D.r ^ 3
      - D.t * W₁.a₃ - D.t ^ 2 - D.r * D.t * W₁.a₁ := by
    rw [← hD, variableChange_a₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  -- The constant term is `u₀⁶ · a₆(W₂)` MINUS the bracketed `r`-polynomial in `W₁`'s invariants;
  -- written as a subtraction so the sign of the `a₆(W₂)` term cannot be misread across the wrap.
  refine IsIntegral.of_sq_add_mul_add_eq_zero
    (b := algebraMap R K ((W₁.integralModel R).a₃ + rR * (W₁.integralModel R).a₁))
    (c := algebraMap R K (u₀ ^ 6 * (W₂.integralModel R).a₆
      - ((W₁.integralModel R).a₆ + rR * (W₁.integralModel R).a₄
        + rR ^ 2 * (W₁.integralModel R).a₂ + rR ^ 3)))
    isIntegral_algebraMap isIntegral_algebraMap (.all _ _) ?_
  simp only [map_add, map_sub, map_mul, map_pow]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₃_eq R W₁,
    integralModel_a₄_eq R W₁, integralModel_a₆_eq R W₁, integralModel_a₆_eq R W₂, hau, hrR]
  linear_combination ha₆

/-! ### Assembly

Pulling the three roots back into `R` is exactly `IsIntegrallyClosedIn R K`, and that is the only
hypothesis this section adds. A discrete valuation ring together with its fraction field is the
intended way to obtain it — see `isIntegrallyClosed_iff_isIntegrallyClosedIn` — but nothing here
requires a valuation, and `K` need not be a fraction field. -/

section Descent

variable [IsIntegrallyClosedIn R K]

/-- **A change of variables between two integral models has integral translation parameters as soon
as its scaling factor lies in `R`** (Silverman, *AEC*, Proposition VII.1.3(d)). `R` is assumed
integrally closed in `K`, `W₁` and `W₂` integral over `R`, and `D.u` the image of `u₀ : R`, which
need not be a unit: this is the case of a change of variables carrying an integral model to a
minimal one, whose scaling factor has the valuation of the obstruction to minimality. -/
theorem isInteger_r_s_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) :
    IsLocalization.IsInteger R D.r ∧ IsLocalization.IsInteger R D.s ∧
      IsLocalization.IsInteger R D.t := by
  obtain ⟨rR, hrR⟩ :=
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_r_of_smul_eq R D hD u₀ hau)
  exact ⟨⟨rR, hrR⟩,
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_s_of_smul_eq R D hD u₀ hau rR hrR),
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_t_of_smul_eq R D hD u₀ hau rR hrR)⟩

/-- **A change of variables between two integral models whose scaling factor is a unit of `R` is
the base change of a change of variables over `R`.** `R` is assumed integrally closed in `K`; `W₁`
and `W₂` integral over `R`; and `D.u` the image of `u₀ : Rˣ`. The witness has that same `u₀` as its
scaling factor. -/
theorem exists_baseChange_eq_of_smul_eq {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : Rˣ)
    (hau : algebraMap R K ↑u₀ = ↑D.u) : ∃ C₀ : VariableChange R, C₀.baseChange K = D := by
  obtain ⟨⟨rR, hrR⟩, ⟨sR, hsR⟩, ⟨tR, htR⟩⟩ := isInteger_r_s_t_of_smul_eq R D hD (↑u₀) hau
  exact ⟨⟨u₀, rR, sR, tR⟩, VariableChange.ext (Units.ext hau) hrR hsR htR⟩

end Descent

end VariableChange

/-- **Every Weierstrass equation over the fraction field of a ring `R` has an integral model
over `R`.** This supplies an integral equation for arguments that compare field-valued curve
invariants with ideals of the base ring. -/
theorem exists_smul_isIntegral (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, IsIntegral R (C • W) := by
  let _ := (IsFractionRing.injective R K).isDomain
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hb₀ : algebraMap R K (b : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  -- One denominator suffices for every power: `bⁿ⁺¹ aᵢ = bⁿ · (b aᵢ)`.
  have key : ∀ (i : Fin 5) (n : ℕ), IsLocalization.IsInteger R
      (algebraMap R K (b : R) ^ (n + 1) * ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆] i) := by
    intro i n
    have hi := hb i
    rw [Algebra.smul_def] at hi
    rw [pow_succ, mul_assoc]
    exact IsLocalization.isInteger_mul ⟨(b : R) ^ n, by rw [map_pow]⟩ hi
  refine ⟨⟨(Units.mk0 _ hb₀)⁻¹, 0, 0, 0⟩, isIntegral_of_exists_lift R ?_ ?_ ?_ ?_ ?_⟩
  · simpa [IsLocalization.IsInteger, variableChange_a₁] using key 0 0
  · simpa [IsLocalization.IsInteger, variableChange_a₂] using key 1 1
  · simpa [IsLocalization.IsInteger, variableChange_a₃] using key 2 2
  · simpa [IsLocalization.IsInteger, variableChange_a₄] using key 3 3
  · simpa [IsLocalization.IsInteger, variableChange_a₆] using key 4 5

/-- **A change of variables whose `u⁻¹`, `r`, `s` and `t` lie in `R` preserves integrality.**
The scaling factor `C.u` itself need not lie in `R`, so `C` need not be the base change of a
`VariableChange R`: scaling by the inverse of a nonunit `π` of `R` multiplies `aᵢ` by `πⁱ` and the
discriminant by `π ^ 12`, keeping an integral equation integral but not minimal. -/
theorem isIntegral_smul_of_exists_lift {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] {W : WeierstrassCurve K} [IsIntegral R W] {C : VariableChange K}
    (hu : ∃ u : R, algebraMap R K u = ↑C.u⁻¹) (hr : ∃ r : R, algebraMap R K r = C.r)
    (hs : ∃ s : R, algebraMap R K s = C.s) (ht : ∃ t : R, algebraMap R K t = C.t) :
    IsIntegral R (C • W) := by
  obtain ⟨V, rfl⟩ := ‹IsIntegral R W›.integral
  obtain ⟨u, hu⟩ := hu
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  refine isIntegral_of_exists_lift R ⟨u * (V.a₁ + 2 * s), ?_⟩
    ⟨u ^ 2 * (V.a₂ - s * V.a₁ + 3 * r - s ^ 2), ?_⟩ ⟨u ^ 3 * (V.a₃ + r * V.a₁ + 2 * t), ?_⟩
    ⟨u ^ 4 * (V.a₄ - s * V.a₃ + 2 * r * V.a₂ - (t + r * s) * V.a₁ + 3 * r ^ 2 - 2 * s * t), ?_⟩
    ⟨u ^ 6 * (V.a₆ + r * V.a₄ + r ^ 2 * V.a₂ + r ^ 3 - t * V.a₃ - t ^ 2 - r * t * V.a₁), ?_⟩ <;>
  simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, baseChange, map_ofNat, hu, hr, hs, ht]

/-- Base change to `K` carries `C` applied to an integral model of `W` to `C • W`. -/
private theorem baseChange_smul_integralModel (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    (C • W.integralModel R)⁄K = C.baseChange K • W := by
  conv_rhs => rw [← baseChange_integralModel_eq R W]
  rw [baseChange, baseChange, VariableChange.baseChange, map_variableChange]

/-- **A change of variables defined over `R` preserves integrality**: an integral model of
`C • W` is `C` applied to an integral model of `W`. -/
instance isIntegral_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) [IsIntegral R W] (C : VariableChange R) :
    IsIntegral R (C.baseChange K • W) :=
  ⟨⟨C • W.integralModel R, (baseChange_smul_integralModel R W C).symm⟩⟩

/-- **Integrality is invariant under a change of variables defined over `R`**: such a change is
invertible over `R`, so `C • W` is integral exactly when `W` is. -/
@[simp]
theorem isIntegral_baseChange_smul_iff (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (W : WeierstrassCurve K) (C : VariableChange R) :
    IsIntegral R (C.baseChange K • W) ↔ IsIntegral R W :=
  ⟨fun _ ↦ by
    -- `mapHom φ C` is `C.map φ` by definition, so Mathlib's `map_inv` for the bundled `mapHom`
    -- states the inverse of the base change in the `baseChange` spelling used here
    have hinv : C⁻¹.baseChange K = (C.baseChange K)⁻¹ :=
      map_inv (VariableChange.mapHom (algebraMap R K)) C
    have := isIntegral_baseChange_smul R (C.baseChange K • W) C⁻¹
    rwa [hinv, inv_smul_smul] at this,
   fun _ ↦ inferInstance⟩

/-- **The integral model of `C • W`, for a change of variables `C` defined over `R`, is `C`
applied to the integral model of `W`.** When `R → K` is injective an integral model is unique,
since base change to `K` is then injective on Weierstrass curves. -/
theorem integralModel_baseChange_smul (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] (W : WeierstrassCurve K) [IsIntegral R W]
    (C : VariableChange R) : (C.baseChange K • W).integralModel R = C • W.integralModel R :=
  map_injective (FaithfulSMul.algebraMap_injective R K) <|
    (baseChange_integralModel_eq R _).trans (baseChange_smul_integralModel R W C).symm

/-- **An integral model stays integral over a larger ring of the tower.** If `W` has coefficients
in `R` and `R` maps to `S` compatibly with their maps to `K`, then `W` has coefficients in `S`.
In particular, global integrality over a Dedekind domain gives integrality at each localisation. -/
theorem IsIntegral.of_isScalarTower {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R K] [Algebra R S] [Algebra S K] [IsScalarTower R S K] (W : WeierstrassCurve K)
    [IsIntegral R W] : IsIntegral S W :=
  ⟨(integralModel R W).map (algebraMap R S),
    (((integralModel R W).map_baseChange (Algebra.ofId S K)).trans
      (baseChange_integralModel_eq R W)).symm⟩

/-- **Integrality along a surjective map of the tower.** If `R → S` is surjective and compatible
with the maps to `K`, an equation has coefficients in `R` exactly when it has coefficients in `S`.
For instance `ℤ → 𝓞 ℚ` is bijective, so integrality over `ℤ` and over `𝓞 ℚ` agree. -/
theorem isIntegral_iff_of_surjective {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R K] [Algebra R S] [Algebra S K] [IsScalarTower R S K]
    (h : Function.Surjective (algebraMap R S)) (W : WeierstrassCurve K) :
    IsIntegral R W ↔ IsIntegral S W := by
  refine ⟨fun _ ↦ IsIntegral.of_isScalarTower (R := R) W, fun _ ↦ ?_⟩
  -- Every element of `K` coming from `S` comes from `R`, by surjectivity of `R → S`.
  have lift {a : K} (ha : ∃ s : S, algebraMap S K s = a) : ∃ r : R, algebraMap R K r = a := by
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := h s
    exact ⟨r, IsScalarTower.algebraMap_apply R S K r⟩
  exact isIntegral_of_exists_lift R (lift ⟨_, integralModel_a₁_eq S W⟩)
    (lift ⟨_, integralModel_a₂_eq S W⟩) (lift ⟨_, integralModel_a₃_eq S W⟩)
    (lift ⟨_, integralModel_a₄_eq S W⟩) (lift ⟨_, integralModel_a₆_eq S W⟩)

/-- **The integral model is determined by its base change.** When `R → K` is injective, an
equation over `R` whose base change to `K` is `W` is the integral model of `W`. -/
theorem integralModel_eq_of_baseChange_eq {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] {W : WeierstrassCurve K} [IsIntegral R W]
    {W₀ : WeierstrassCurve R} (h : W₀.baseChange K = W) : integralModel R W = W₀ :=
  map_injective (FaithfulSMul.algebraMap_injective R K)
    ((baseChange_integralModel_eq R W).trans h.symm)

/-- **The j-invariant of an integral model.** If the integral model over `R` of an elliptic curve
`W` over `K` is itself elliptic, its j-invariant maps to that of `W`. -/
theorem integralModel_j_eq (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]
    (W : WeierstrassCurve K) [W.IsElliptic] [IsIntegral R W] [(integralModel R W).IsElliptic] :
    algebraMap R K (integralModel R W).j = W.j := by
  have h := baseChange_integralModel_eq R W
  rw [baseChange] at h
  simp only [← map_j, h]

/-- An equation over `R` has integral coefficients in every intermediate ring `S` of a tower
`R → S → K`. -/
instance isIntegral_baseChange_of_isScalarTower {R S K : Type*} [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    (W : WeierstrassCurve R) : IsIntegral S (W.baseChange K) :=
  ⟨W.map (algebraMap R S), (W.map_baseChange (Algebra.ofId S K)).symm⟩

/-- The integral model over `S` of an equation base changed from `R` is its image under `R → S`.
The map `S → K` is assumed injective, so the integral model is unique. -/
@[simp 900]
theorem integralModel_baseChange_eq_map {R S K : Type*} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K] [FaithfulSMul S K]
    (W : WeierstrassCurve R) :
    integralModel S (W.baseChange K) = W.map (algebraMap R S) :=
  integralModel_eq_of_baseChange_eq (W.map_baseChange (Algebra.ofId S K))

/-- **The integral model of the base change of an equation over `R` is that equation.** -/
@[simp]
theorem integralModel_baseChange_self {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
    [FaithfulSMul R K] (W : WeierstrassCurve R) :
    (W.baseChange K).integralModel R = W :=
  integralModel_eq_of_baseChange_eq rfl

section BaseChange

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Algebra R K] [Algebra R S]

/-- **Base change of an integral model.** If `R → S` is compatible with `K → L`, then mapping the
integral model of `W` to `S` and base changing to `L` gives the base change of `W` to `L`. -/
theorem baseChange_map_integralModel [CommRing L] [Algebra S L] [Algebra K L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] :
    ((integralModel R W).map (algebraMap R S)).baseChange L = W.baseChange L := by
  conv_rhs => rw [← baseChange_integralModel_eq R W]
  rw [baseChange, baseChange, baseChange, map_map, map_map, hRS]

/-- **Integrality is preserved by base change.** If `W` has coefficients in `R` and `R → S` is
compatible with `K → L`, then the base change of `W` to `L` has coefficients in `S`. -/
theorem IsIntegral.baseChange [Field L] [Algebra S L] [Algebra K L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.baseChange L) :=
  ⟨(integralModel R W).map (algebraMap R S), (baseChange_map_integralModel hRS W).symm⟩

/-- **The integral model of a base change is the image of the integral model.** -/
theorem integralModel_baseChange [Field L] [Algebra S L] [Algebra K L] [FaithfulSMul S L]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (W : WeierstrassCurve K) [IsIntegral R W] [IsIntegral S (W.baseChange L)] :
    integralModel S (W.baseChange L) = (integralModel R W).map (algebraMap R S) :=
  integralModel_eq_of_baseChange_eq (baseChange_map_integralModel hRS W)

open IsLocalRing in
/-- **Good reduction is preserved by base change.** Let `W` over `K` be integral over `R`, with
image `W_k` under a ring map `π : R → k`. Let `S` be a local ring with `R → S` compatible with
`K → L`, whose residue field `κ` is a `k`-algebra such that the residue in `κ` of the image of
`r : R` is `π r`, and suppose that `W_k` is elliptic over `κ`. Then the base change of `W` to `L`
is integral over `S`, its integral model is elliptic, and the reduction of that model is the base
change of `W_k` to `κ`. -/
theorem exists_isElliptic_integralModel_baseChange_and_map_residue_eq {k : Type*} [CommRing k]
    [IsLocalRing S] [Field L] [Algebra S L] [Algebra K L] [Algebra k (ResidueField S)]
    (hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    {π : R →+* k} (hres : ∀ r, residue S (algebraMap R S r) = algebraMap k (ResidueField S) (π r))
    (W : WeierstrassCurve K) [IsIntegral R W]
    [(((integralModel R W).map π).baseChange (ResidueField S)).IsElliptic] :
    ∃ _ : IsIntegral S (W.baseChange L), (integralModel S (W.baseChange L)).IsElliptic ∧
      (integralModel S (W.baseChange L)).map (residue S) =
        ((integralModel R W).map π).baseChange (ResidueField S) := by
  have := IsIntegral.baseChange hRS W
  -- the kernel of `S → L` is a proper ideal of the local ring `S`, so residues factor through `L`
  have hS (a b : S) (h : algebraMap S L a = algebraMap S L b) : residue S a = residue S b := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ (hu.map (algebraMap S L)).ne_zero (by rw [map_sub, h, sub_self])
  have hL := (baseChange_integralModel_eq S (W.baseChange L)).trans
    (baseChange_map_integralModel hRS W).symm
  have hres' : (integralModel S (W.baseChange L)).map (residue S) =
      ((integralModel R W).map (algebraMap R S)).map (residue S) := by
    rw [WeierstrassCurve.ext_iff] at hL ⊢
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at hL ⊢
    exact ⟨hS _ _ hL.1, hS _ _ hL.2.1, hS _ _ hL.2.2.1, hS _ _ hL.2.2.2.1, hS _ _ hL.2.2.2.2⟩
  have hmodel : (integralModel S (W.baseChange L)).map (residue S) =
      ((integralModel R W).map π).baseChange (ResidueField S) := by
    rw [hres', baseChange, map_map, map_map]
    exact congrArg _ (RingHom.ext fun r ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, hres])
  exact ⟨this, (isElliptic_map_iff (residue S)).mp (by rw [hmodel]; infer_instance), hmodel⟩

end BaseChange

section RingEquiv

variable {R R' K K' : Type*} [CommRing R] [CommRing R'] [Field K] [Field K'] [Algebra R K]
  [Algebra R' K'] (e : R ≃+* R') {σ : K ≃+* K'}
  (hσ : ∀ r, σ (algebraMap R K r) = algebraMap R' K' (e r))

include hσ

/-- **Integrality transports along ring isomorphisms.** If `σ : K ≃+* K'` extends `e : R ≃+* R'`,
then the image under `σ` of an equation integral over `R` is integral over `R'`. This is
`WeierstrassCurve.IsIntegral.baseChange` for the algebra structures given by `e` and `σ`. -/
theorem IsIntegral.map_ringEquiv (W : WeierstrassCurve K) [IsIntegral R W] :
    IsIntegral R' (W.map (σ : K →+* K')) :=
  let := e.toRingHom.toAlgebra
  let := σ.toRingHom.toAlgebra
  IsIntegral.baseChange (RingHom.ext fun r ↦ (hσ r).symm) W

end RingEquiv

end WeierstrassCurve

end

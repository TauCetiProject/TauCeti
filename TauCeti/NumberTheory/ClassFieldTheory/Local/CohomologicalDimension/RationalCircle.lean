/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.CohomologicalDimension.Strict
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Bockstein.Rational
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion

/-!
# Second cohomology of a local field with coefficients in `ℚ/ℤ`

Let `K` be a nonarchimedean local field of characteristic zero, that is a finite extension of some
`ℚ_p`, and let `G_K` be its absolute Galois group. All coefficients carry the trivial action. This
file proves

```text
H²(G_K, ℚ/ℤ) = 0,
```

and the finite-level form of this statement: the coefficient map `ℤ/n → ℤ/m`, `a ↦ (m/n) a`,
is zero on `H²(G_K, -)` for a suitable multiple `m` of `n`. This is the contribution of the
nonarchimedean places to Tate's theorem that `H²(G_F, ℚ/ℤ) = 0` for a number field `F`.

* **Vanishing.** `scd_ℓ G_K = 2` for every prime `ℓ`, so `Hⁱ(G_K, M) = 0` for every `i > 2` and
  every discrete module `M`. In particular `H³(G_K, ℤ) = 0`, and the connecting map of
  `0 → ℤ → ℚ → ℚ/ℤ → 0` identifies `H²(G_K, ℚ/ℤ)` with this group.
* **Finite level.** By local Tate duality `H²(G_K, ℤ/m)` is dual to `μ_m(K)`, and the coefficient
  map `ℤ/n → ℤ/m`, `a ↦ k a` for `m = n k`, corresponds to `μ_m(K) → μ_n(K)`, `ζ ↦ ζᵏ`. If the
  latter is trivial, then `k` kills `H²(G_K, ℤ/m)`
  (`TauCeti.ClassFieldTheory.nsmul_H2_zmod_eq_zero`). As `H³(G_K, ℤ) = 0`, every class of
  `H²(G_K, ℤ/n)` is the reduction of an integral class, so the coefficient map is zero
  (`TauCeti.coeffMap_mulCastHom_eq_zero`). The group `μ(K)` is finite, and its order is a possible
  `k` for every `n`.

## Main results

* `TauCeti.ClassFieldTheory.subsingleton_continuousCohomology_of_two_lt`: `Hⁱ(G_K, M) = 0` for
  every `i > 2` and every discrete `G_K`-module `M`.
* `TauCeti.ClassFieldTheory.coeffMap_mulCastHom_two_eq_zero`: the map
  `H²(G_K, ℤ/n) → H²(G_K, ℤ/nk)` is zero if `ζ ↦ ζᵏ` is trivial on `μ_{nk}(K)`.
* `TauCeti.ClassFieldTheory.exists_forall_coeffMap_mulCastHom_two_eq_zero`: one `k ≠ 0` has this
  property for every `n`.
* `TauCeti.ClassFieldTheory.subsingleton_continuousCohomology_two_ratCircle`:
  **`H²(G_K, ℚ/ℤ) = 0`**.

## References

* S. Patrikis, *Variations on a theorem of Tate*, Theorem 2.1.1 and its proof.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.5) and its
  proof.
-/

public section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology

attribute [local instance] trivialZModAction integralAction integralContinuousSMul
  cyclicContinuousSMul

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable {K} in
/-- **`H²(G_K, ℤ/n)` is killed by the exponent of `μₙ(K)`**, on Mathlib's continuous cohomology of
Mathlib's absolute Galois group: `nsmul_H2_zmod_eq_zero` read through the comparison with the
explicit model and the restriction isomorphism `absoluteGaloisGroupRestrictEquiv`. -/
theorem nsmul_continuousCohomology_two_zmod_eq_zero {n e : ℕ} (hn : IsUnit (n : K))
    (he : ∀ ζ : Kˣ, ζ ^ n = 1 → ζ ^ e = 1)
    (y : continuousCohomology 2
      (ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (ULift.{0} (ZMod n)))) :
    e • y = 0 := by
  have : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n) := ⟨continuous_snd⟩
  have χ : H2 (AbsoluteGaloisGroup K) (ZMod n) ≃+ continuousCohomology 2
      (ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (ULift.{0} (ZMod n))) :=
    (explicitMap2Equiv _ _ (Field.absoluteGaloisGroup K) (ULift.{0} (ZMod n))
      (absoluteGaloisGroupRestrictEquiv K) AddEquiv.ulift.symm continuous_of_discreteTopology
      continuous_of_discreteTopology fun _ _ ↦ rfl).trans
      (explicitH2AddEquivContinuousCohomology (Field.absoluteGaloisGroup K) _)
  obtain ⟨z, rfl⟩ := χ.surjective y
  exact (map_nsmul χ e z).symm.trans
    ((congrArg χ (nsmul_H2_zmod_eq_zero (fun _ _ ↦ rfl) hn he z)).trans (map_zero χ))

variable [CharZero K]

/-- **Vanishing above degree two.** For a nonarchimedean local field `K` of characteristic zero,
`Hⁱ(G_K, M) = 0` for every `i > 2` and every discrete `G_K`-module `M` with continuous action,
torsion or not. This is `scd_ℓ G_K = 2` for all primes `ℓ` together. -/
theorem subsingleton_continuousCohomology_of_two_lt (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
    [ContinuousSMul (Field.absoluteGaloisGroup K) M] {i : ℕ} (hi : 2 < i) :
    Subsingleton (continuousCohomology i (ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) M)) :=
  subsingleton_continuousCohomology_of_forall_strictCohomologicalDimensionLE
    (fun ℓ hℓ ↦ have := Fact.mk hℓ; (strictCohomologicalDimensionAt_le_iff ℓ _ 2).1
      (strictCohomologicalDimensionAt_absoluteGaloisGroup_eq_two ℓ).le) M hi

/-- **The coefficient map `H²(G_K, ℤ/n) → H²(G_K, ℤ/m)` is zero if `ζ ↦ ζᵏ` is trivial on
`μ_m(K)`**, for `m = n * k`, the coefficient map being `a ↦ k a`. Here `K` is a nonarchimedean
local field of characteristic zero, and `G_K` acts trivially on the coefficients. Under local
duality this map is dual to `μ_m(K) → μ_n(K)`, `ζ ↦ ζᵏ`. -/
theorem coeffMap_mulCastHom_two_eq_zero (n k : ℕ) {m : ℕ} [NeZero n] [NeZero m] (h : n * k = m)
    (hk : ∀ ζ : Kˣ, ζ ^ m = 1 → ζ ^ k = 1) :
    (continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup K) 2).map
      (ofDiscreteModuleMap (((AddEquiv.ulift.symm.toAddMonoidHom.comp (ZMod.mulCastHom k h)).comp
        AddEquiv.ulift.toAddMonoidHom).toIntLinearMap) (fun _ _ ↦ rfl) :
        ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (ULift.{0} (ZMod n)) ⟶
          ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (ULift.{0} (ZMod m))) = 0 :=
  have := subsingleton_continuousCohomology_of_two_lt K (ULift.{0} ℤ) (i := 2 + 1) (by norm_num)
  coeffMap_mulCastHom_eq_zero _ n k h 2
    (nsmul_continuousCohomology_two_zmod_eq_zero (Nat.cast_ne_zero.2 (NeZero.ne m)).isUnit hk)

/-- **One multiplier for all levels.** For a nonarchimedean local field `K` of characteristic zero
there is `k ≠ 0`, for example the order of `μ(K)`, such that for every `n ≠ 0` the coefficient map
`ℤ/n → ℤ/nk`, `a ↦ k a`, is zero on `H²(G_K, -)`, the actions being trivial. -/
theorem exists_forall_coeffMap_mulCastHom_two_eq_zero :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ (n : ℕ) [NeZero n],
      (continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup K) 2).map
        (ofDiscreteModuleMap (((AddEquiv.ulift.symm.toAddMonoidHom.comp
          (ZMod.mulCastHom k (Eq.refl (n * k)))).comp
          AddEquiv.ulift.toAddMonoidHom).toIntLinearMap) (fun _ _ ↦ rfl) :
          ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (ULift.{0} (ZMod n)) ⟶
            ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (ULift.{0} (ZMod (n * k)))) = 0 := by
  have hk : Nat.card (CommGroup.torsion Kˣ) ≠ 0 := Nat.card_pos.ne'
  refine ⟨_, hk, fun n _ ↦ ?_⟩
  have hnk : n * Nat.card (CommGroup.torsion Kˣ) ≠ 0 := mul_ne_zero (NeZero.ne n) hk
  have : NeZero (n * Nat.card (CommGroup.torsion Kˣ)) := ⟨hnk⟩
  refine coeffMap_mulCastHom_two_eq_zero K n _ rfl fun ζ hζ ↦ ?_
  have hmem : ζ ∈ CommGroup.torsion Kˣ :=
    (CommGroup.mem_torsion ζ).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero hnk, hζ⟩)
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨ζ, hmem⟩ : CommGroup.torsion Kˣ)))

/-- **`H²(G_K, ℚ/ℤ) = 0`** for a nonarchimedean local field `K` of characteristic zero, that is a
finite extension of some `ℚ_p`. Here `C` is any discrete model of `ℚ/ℤ` with trivial action of
`G_K`, given by an additive equivalence with `AddCircle (1 : ℚ)`. -/
theorem subsingleton_continuousCohomology_two_ratCircle (C : Type) [AddCommGroup C]
    [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction (Field.absoluteGaloisGroup K) C]
    (e : C ≃+ AddCircle (1 : ℚ)) (hC : ∀ (g : Field.absoluteGaloisGroup K) (c : C), g • c = c) :
    Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) C)) :=
  (subsingleton_continuousCohomology_ratCircle_iff _ C e (fun _ _ ↦ rfl) hC 1).2
    (subsingleton_continuousCohomology_of_two_lt K (ULift.{0} ℤ) (by norm_num))

end TauCeti.ClassFieldTheory

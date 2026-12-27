/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.TensorPower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Cup products of roots of unity with Kummer classes

Let `K` be a field in which `n` is invertible, with absolute Galois group `G_K`. A root of unity
`ζ ∈ μₙ(K)` is a `G_K`-invariant element of `μₙ`, and a unit `a` of `K` has a Kummer class
`(a) ∈ H¹(G_K, μₙ)`. Their cup products along `μₙ × μₙ → μₙ^{⊗2}` give a homomorphism

`μₙ(K) ⊗ Kˣ → H¹(G_K, μₙ^{⊗2})`, `ζ ⊗ a ↦ ζ ⌣ (a)`.

If `K` contains a primitive `n`-th root of unity, then it is an isomorphism
(`IsPrimitiveRoot.rootKummerCup_bijective`): `G_K` acts trivially on `μₙ`, tensoring with a
generator identifies `μₙ` with `μₙ^{⊗2}`, and `H¹(G_K, μₙ) = Kˣ/n` by Hilbert 90.

## Main definitions

* `TauCeti.rootKummerCup`: the homomorphism `ζ ⊗ a ↦ ζ ⌣ (a)`.

## Main results

* `IsPrimitiveRoot.rootKummerCup_bijective`: it is bijective in the presence of a primitive `n`-th
  root of unity.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §3,
  Diagram 3.3, where this is the identification `μ_ℓ ⊗ Kˣ ≅ H¹(K, μ_ℓ^{⊗2})`.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology DiagonalTensorPower

open scoped TensorProduct

variable (K : Type*) [Field K] (n : ℕ)

/-- **The cup products of roots of unity with Kummer classes**: the homomorphism
`μₙ(K) ⊗ Kˣ → H¹(G_K, μₙ^{⊗2})`, `ζ ⊗ a ↦ ζ ⌣ (a)`. -/
def rootKummerCup (hn : IsUnit (n : K)) :
    Additive (rootsOfUnity n K) ⊗[ℤ] Additive Kˣ →+
      H1 (AbsoluteGaloisGroup K)
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) :=
  TensorProduct.liftAddHom
    (((explicitCup01 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) _
        (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)) continuous_of_discreteTopology
        smul_tmulPairing).comp (baseRootsOfUnityEquivInvariants K n).toAddMonoidHom).compl₂
      (kummerMap K n hn).toAdditiveLeft)
    fun k ζ a ↦ by rw [map_zsmul, map_zsmul, smul_apply]

variable {K n}

@[simp]
theorem rootKummerCup_tmul (hn : IsUnit (n : K)) (ζ : Additive (rootsOfUnity n K))
    (a : Additive Kˣ) :
    rootKummerCup K n hn (ζ ⊗ₜ a) =
      explicitCup01 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) _
        (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)) continuous_of_discreteTopology
        smul_tmulPairing (baseRootsOfUnityEquivInvariants K n ζ) (kummerMap K n hn a.toMul).toAdd :=
  -- by definition `rootKummerCup` is the additive map underlying `TensorProduct.liftAddHom`
  TensorProduct.liftAddHom_tmul _ _ ζ a

/-- **`μₙ(K) ⊗ Kˣ ≅ H¹(G_K, μₙ^{⊗2})`** if `K` contains a primitive `n`-th root of unity. -/
theorem _root_.IsPrimitiveRoot.rootKummerCup_bijective {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : IsUnit (n : K)) : Function.Bijective (rootKummerCup K n hn) := by
  have : NeZero n := ⟨fun h ↦ hn.ne_zero (by rw [h, Nat.cast_zero])⟩
  set ξ := hζ.toRootsOfUnity with hξ
  -- the image of `ζ` in the separable closure generates `μₙ`
  have hgen (x : KummerCoeff K n) : x ∈ AddSubgroup.zmultiples
      (baseRootsOfUnityEquivInvariants K n (.ofMul ξ) : KummerCoeff K n) := by
    have hζ' := hζ.map_of_injective (algebraMap K (SeparableClosure K)).injective
    obtain ⟨k, hk⟩ := hζ'.toRootsOfUnity_zpow_surjective x.toMul
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
    rw [coe_baseRootsOfUnityEquivInvariants, ← ofMul_zpow, ← ofMul_toMul x, ← hk]
    refine congrArg (fun z ↦ Additive.ofMul (z ^ k)) (Subtype.ext (Units.ext ?_))
    simp [hξ]
  -- the cup product with `ζ` is the coefficient map of the isomorphism `x ↦ ζ ⊗ x`
  let φ := pairingLeft (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)) smul_tmulPairing
    (baseRootsOfUnityEquivInvariants K n (.ofMul ξ))
  have hφ' : ⇑φ = tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)
      (baseRootsOfUnityEquivInvariants K n (.ofMul ξ) : KummerCoeff K n) :=
    funext fun _ ↦ pairingLeft_apply ..
  have hφ : Function.Bijective φ := hφ' ▸ tmulPairing_bijective hgen
  have hcoeff := explicitCoeff1_bijective (AbsoluteGaloisGroup K) (KummerCoeff K n) hφ
  have hcup (a : Kˣ) : rootKummerCup K n hn (.ofMul ξ ⊗ₜ .ofMul a) =
      explicitCoeff1 _ _ φ continuous_of_discreteTopology (kummerMap K n hn a).toAdd := by
    rw [rootKummerCup_tmul, explicitCup01_apply, toMul_ofMul]
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hζ.exists_toRootsOfUnity_tmul_eq t
    rw [hcup, map_eq_zero_iff _ hcoeff.injective, toAdd_eq_zero, kummerMap_eq_one_iff] at ht
    obtain ⟨b, rfl⟩ := ht
    have hξn : ξ ^ n = 1 := rootsOfUnity.pow_eq_one ξ
    rw [ofMul_pow, ← TensorProduct.smul_tmul, ← ofMul_pow, hξn, ofMul_one,
      TensorProduct.zero_tmul]
  · obtain ⟨x, rfl⟩ := hcoeff.surjective y
    obtain ⟨a, ha⟩ := kummerMap_surjective hn (.ofAdd x)
    exact ⟨_, (hcup a).trans (by rw [ha, toAdd_ofAdd])⟩

end TauCeti

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.Galois.NormCharSum
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import TauCeti.NumberTheory.NumberField.Units.Tensor

/-!
# The character sums of cyclotomic numbers are units

Let `F ⊆ L ⊆ M` be fields with `L/F` finite and both `L/F` and `M/F` normal, let `O` be a domain
and `χ : Gal(L/F) →* Oˣ` a nontrivial linear character. For a unit `z` of `M`, the character sum
of its relative norm is `ξ_χ(z) = S_χ(1 ⊗ N_{M/L} z) ∈ O ⊗ Lˣ` (`TauCeti.charSumNorm`).

If every Galois conjugate `σ z` with `σ ∈ Gal(M/F)` is `z` times a unit of the ring of integers
`𝓞 M`, then `ξ_χ(z)` comes from a unique element of `O ⊗ (𝓞 L)ˣ`, and that element lies in the
`χ`-eigensubmodule `(O ⊗ (𝓞 L)ˣ)^χ`. Indeed, every conjugate of `N_{M/L} z` by `Gal(L/F)` is then
`N_{M/L} z` times an integral unit, a character sum of a nontrivial character only sees these
ratios, and `O ⊗ (𝓞 L)ˣ → O ⊗ Lˣ` is injective
(`NumberField.RingOfIntegers.baseChange_unitsMap_injective`).

This applies to `z = 1 - ζ` for a primitive `g`-th root of unity `ζ`: a conjugate of `1 - ζ` is
`1 - ζ ^ a` with `a` prime to `g`, and `(1 - ζ ^ a) / (1 - ζ) = 1 + ζ + ⋯ + ζ ^ (a - 1)` is an
integral unit. So the cyclotomic generators `ξ_χ(1 - ζ)` lie in the `χ`-part `E^χ` of the
integral units, although `N_{M/L}(1 - ζ)` is not a unit when `g` is a prime power. With `F = ℚ`,
`L` the field cut out by an even Dirichlet character `χ` of conductor `f` and `M = ℚ(μ_f)`, this
is Rubin's statement that `ξ_{L,χ}` lies in `E_L^χ`; over the layers `F = ℚ_n` of the cyclotomic
`ℤ_p`-extension, with `L = L_n` and `M = ℚ(μ_{f p^{n+1}})`, it gives `ξ_{n,χ} ∈ E_n^χ`.

The Galois action on `(𝓞 L)ˣ` is the action of `Gal(L/F)` on `𝓞 L` restricted to its units
(`Units.mulDistribMulActionRight`).

## Main results

* `IsPrimitiveRoot.exists_unit_mul_one_sub_eq`: the conjugates of `1 - ζ` differ from it by
  units of the ring of integers.
* `TauCeti.exists_mem_charEigenspace_baseChange_unitsMap_eq_charSumNorm`: if the conjugates of
  `z` differ from `z` by integral units, then `ξ_χ(z)` is the image of an element of
  `(O ⊗ (𝓞 L)ˣ)^χ`.
* `TauCeti.exists_mem_charEigenspace_baseChange_unitsMap_eq_charSumNorm_one_sub`: the cyclotomic
  generator `ξ_χ(1 - ζ)` is the image of an element of `(O ⊗ (𝓞 L)ˣ)^χ`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147 (2000), Chapter III, §2.4,
  Definition 2.2.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer (1997),
  Lemma 8.1.
-/

public section

open TensorProduct Representation NumberField

namespace IsPrimitiveRoot

variable {M : Type*} [Field M]

/-- **The conjugates of `1 - ζ` differ from it by integral units.** For a primitive `g`-th root of
unity `ζ` with `g ≠ 0` and a ring endomorphism `σ`, there is a unit `u` of `𝓞 M` with
`u (1 - ζ) = σ (1 - ζ)`: indeed `σ ζ = ζ ^ a` with `a` prime to `g`. -/
theorem exists_unit_mul_one_sub_eq {E : Type*} [FunLike E M M] [RingHomClass E M M] (σ : E)
    {g : ℕ} [NeZero g] {ζ : M} (hζ : IsPrimitiveRoot ζ g) :
    ∃ u : (𝓞 M)ˣ, ((u : 𝓞 M) : M) * (1 - ζ) = σ (1 - ζ) := by
  -- `σ ζ` is another primitive `g`-th root of unity, so `σ ζ = ζ ^ a` with `a` prime to `g`
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) <| by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have hcop : a.Coprime g := (hζ.pow_iff_coprime (NeZero.pos g) a).1 <|
    ha ▸ hζ.map_of_injective (RingHom.injective (σ : M →+* M))
  -- in `𝓞 M`, the elements `ζ - 1` and `ζ ^ a - 1` are associated
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : 𝓞 M, (ζ' : M) = ζ := ⟨⟨ζ, hζ.isIntegral (NeZero.pos g)⟩, rfl⟩
  have hprim : IsPrimitiveRoot ζ' g :=
    .of_map_of_injective (f := algebraMap (𝓞 M) M) (by rwa [← RingOfIntegers.coe_eq_algebraMap,
      hζ']) RingOfIntegers.coe_injective
  obtain ⟨u, hu⟩ := hprim.associated_sub_one_pow_sub_one_of_coprime hcop
  refine ⟨u, ?_⟩
  have := congr((($hu : 𝓞 M) : M))
  simp only [map_mul, map_sub, map_pow, map_one, ← RingOfIntegers.coe_eq_algebraMap, hζ'] at this
  rw [map_sub, map_one, ← ha]
  linear_combination -this

end IsPrimitiveRoot

namespace TauCeti

variable {O F L M : Type*} [CommRing O] [IsDomain O] [Field F] [Field L] [Field M] [Algebra F L]
  [FiniteDimensional F L] [Algebra L M] [Algebra F M] [IsScalarTower F L M]
  [Normal F M] (χ : (L ≃ₐ[F] L) →* Oˣ)

attribute [local instance] Units.mulDistribMulActionRight

/-- **`ξ_χ(z)` lies in the `χ`-part of the integral units** when every conjugate of `z` differs
from `z` by a unit of the ring of integers: for a nontrivial character `χ` with values in a
domain, `ξ_χ(z) = S_χ(1 ⊗ N_{M/L} z)` is the image of an element of `(O ⊗ (𝓞 L)ˣ)^χ` under the
map `O ⊗ (𝓞 L)ˣ → O ⊗ Lˣ`. This element is unique, since that map is injective
(`NumberField.RingOfIntegers.baseChange_unitsMap_injective`). -/
theorem exists_mem_charEigenspace_baseChange_unitsMap_eq_charSumNorm (hχ : χ ≠ 1) {z : Mˣ}
    (hz : ∀ σ : M ≃ₐ[F] M, ∃ u : (𝓞 M)ˣ, ((u : 𝓞 M) : M) * z = σ z) :
    ∃ e ∈ ((ofMulDistribMulAction (L ≃ₐ[F] L) (𝓞 L)ˣ).baseChange O).charEigenspace χ,
      (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L)).toAdditive.toIntLinearMap.baseChange O e =
        charSumNorm χ z := by
  set j := (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L)).toAdditive.toIntLinearMap
  -- the ratio of a conjugate of `N_{M/L} z` to `N_{M/L} z` is the norm of an integral unit
  obtain ⟨e, he⟩ := charSumNorm_mem_range_baseChange χ hχ
      (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L)) (z := z) fun τ ↦ by
    obtain ⟨u, hu⟩ := hz (τ.liftNormal M)
    refine ⟨Units.map (NumberField.RingOfIntegers.norm L : 𝓞 M →* 𝓞 L) u, ?_⟩
    rw [eq_div_iff_mul_eq']
    ext
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, AlgEquiv.smul_units_def,
      ← RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_norm]
    -- `τ` extends to the automorphism `τ.liftNormal M` of `M`, and the norm intertwines them
    have h : τ (Algebra.norm L (z : M)) = Algebra.norm L (τ.liftNormal M z) := by
      rw [Algebra.norm_eq_of_equiv_equiv τ.toRingEquiv (τ.liftNormal M).toRingEquiv
        (RingHom.ext fun x ↦ (τ.liftNormal_commutes M x).symm) (z : M)]
      simp
    rw [h, ← hu, map_mul]
  -- the inclusion of integral units is Galois-equivariant, and so is its base change
  obtain ⟨f, hf⟩ : ∃ f : IntertwiningMap (ofMulDistribMulAction (L ≃ₐ[F] L) (𝓞 L)ˣ)
      (ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ), f.toLinearMap = j :=
    ⟨j.intertwiningMap_of_isIntertwiningMap _ _ fun τ v ↦ by
      apply Additive.toMul.injective
      ext
      simp [j, ← RingOfIntegers.coe_eq_algebraMap, AlgEquiv.smul_units_def], rfl⟩
  have hfO : ⇑(f.baseChange O) = ⇑(j.baseChange O) := by
    rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.toLinearMap_baseChange, hf]
  have hinj : Function.Injective (f.baseChange O) :=
    hfO ▸ RingOfIntegers.baseChange_unitsMap_injective O
  refine ⟨e, (IntertwiningMap.apply_mem_charEigenspace_iff χ hinj).1 ?_, he⟩
  rw [hfO, he]
  exact charSumNorm_mem_charEigenspace χ z

/-- **The cyclotomic generators lie in the `χ`-part of the integral units.** For a primitive
`g`-th root of unity `ζ ∈ M` with `g ≠ 0` and a nontrivial character `χ` with values in a domain,
`ξ_χ(1 - ζ) = S_χ(1 ⊗ N_{M/L}(1 - ζ))` is the image of an element of `(O ⊗ (𝓞 L)ˣ)^χ`, although
`N_{M/L}(1 - ζ)` itself need not be a unit. Here `z` is `1 - ζ` as a unit of `M`. -/
theorem exists_mem_charEigenspace_baseChange_unitsMap_eq_charSumNorm_one_sub (hχ : χ ≠ 1)
    {g : ℕ} [NeZero g] {ζ : M} (hζ : IsPrimitiveRoot ζ g) {z : Mˣ} (hz : (z : M) = 1 - ζ) :
    ∃ e ∈ ((ofMulDistribMulAction (L ≃ₐ[F] L) (𝓞 L)ˣ).baseChange O).charEigenspace χ,
      (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L)).toAdditive.toIntLinearMap.baseChange O e =
        charSumNorm χ z :=
  exists_mem_charEigenspace_baseChange_unitsMap_eq_charSumNorm χ hχ fun σ ↦ hz ▸
    hζ.exists_unit_mul_one_sub_eq σ

end TauCeti

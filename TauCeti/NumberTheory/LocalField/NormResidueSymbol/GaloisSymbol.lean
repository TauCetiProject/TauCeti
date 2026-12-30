/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.GaloisSymbol
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.Algebra.AddCircle
import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Descent
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Invariant
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# The local Tate isomorphism

Let `K` be a nonarchimedean local field and `n` a natural number invertible in `K`. This file proves
**Tate's local isomorphism**: the Galois symbol

```text
h : K₂(K)/n → H²(G_K, μₙ^{⊗2}),   {a, b} ↦ (a) ⌣ (b)
```

is bijective (`TauCeti.galoisSymbolMod_two_bijective_of_isNonarchimedeanLocalField`). No root of
unity is assumed to lie in `K`, and `n` need not be prime to the residue characteristic: the
statement covers, for instance, `n = 2` and `n = 9` over `ℚ₂` and `n = 3` over `ℚ₃`.

Suppose first that `K` contains the `n`-th roots of unity. Then for a primitive `n`-th root of
unity `ζ ∈ K`, the statement says that the Brauer symbol `β_ζ : K₂(K)/n → Br K` is injective
with image the `n`-torsion `Br(K)[n]` (`TauCeti.ClassFieldTheory.brauerSymbolMod_injective`,
`TauCeti.ClassFieldTheory.brauerSymbolMod_range`).

By Tate's argument, the kernel of the norm-residue map `N : K₂(K) → μₙ` is `n K₂(K)`
(`TauCeti.SymbolGroup.normResidueHom_eq_zero_iff`). The signed invariant formula identifies
`-inv_K ∘ β_ζ` with the logarithm of `N` to the base `ζ`
(`TauCeti.SymbolGroup.rootsOfUnityToRatAddCircle_normResidueHom`), so `β_ζ` and `N` have the same
kernel. Since `N` is onto `μₙ` and `inv_K : Br K ≃ ℚ/ℤ`, the image of `β_ζ` is `Br(K)[n]`. Finally
`β_ζ` is the Galois symbol followed by the injection `H²(G_K, μₙ^{⊗2}) → Br K` with image
`Br(K)[n]` (`TauCeti.ClassFieldTheory.brauerSymbolMod_eq_h2MuTensorToBr_galoisSymbolMod`).

In general, the Galois symbol modulo a prime `p ∣ n` is bijective over the local field `K(ζ_p)` by
the first case. The degree of `K(ζ_p)/K` is prime to `p`, so it is bijective over `K` by transfer,
and bijectivity at all primes dividing `n` implies bijectivity at `n`
(`TauCeti.galoisSymbolMod_two_bijective_of_forall_cyclotomicField`).

## Main results

* `TauCeti.ClassFieldTheory.brauerSymbol_eq_zero_iff_normResidueHom_eq_zero`,
  `TauCeti.ClassFieldTheory.brauerSymbol_eq_zero_iff_exists_nsmul_eq`: the Brauer symbol `β_ζ` has
  the kernel of `N`, namely `n K₂(K)`.
* `TauCeti.ClassFieldTheory.brauerSymbolMod_injective`,
  `TauCeti.ClassFieldTheory.brauerSymbolMod_range`: `β_ζ : K₂(K)/n → Br K` is injective with image
  `Br(K)[n]`.
* `TauCeti.galoisSymbolMod_two_bijective_of_isNonarchimedeanLocalField`: the Galois symbol
  `K₂(K)/n → H²(G_K, μₙ^{⊗2})` is bijective, for every `n` invertible in `K`.
* `TauCeti.galoisSymbol_two_eq_zero_iff_exists_nsmul_eq_of_isNonarchimedeanLocalField`: the kernel
  of the Galois symbol on `K₂ᴹ(K)` is `n K₂ᴹ(K)`, for every `n` invertible in `K`.

## References

* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274,
  Proposition 4.5 and its corollary, pp. 267–268.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971), Appendix.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, 6.10.
-/

public section

namespace TauCeti

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

namespace ClassFieldTheory

variable {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- **The Brauer symbol has the kernel of the norm-residue map.** For a primitive `n`-th root of
unity `ζ ∈ K`, the Brauer symbol `β_ζ(x)` vanishes exactly when the norm-residue symbol `N(x)`
does. -/
theorem brauerSymbol_eq_zero_iff_normResidueHom_eq_zero {x : SymbolGroup K} :
    brauerSymbol ζ hζ x = 0 ↔ SymbolGroup.normResidueHom K n x = 0 := by
  obtain ⟨u, rfl⟩ := hζ.isUnit (NeZero.ne n)
  have hu := IsPrimitiveRoot.coe_units_iff.1 hζ
  rw [← map_eq_zero_iff _ (invMap K).injective, ← neg_eq_zero,
    ← SymbolGroup.rootsOfUnityToRatAddCircle_normResidueHom hu,
    map_eq_zero_iff _ hu.rootsOfUnityToRatAddCircle_injective]

omit [HasEnoughRootsOfUnity K n] in
/-- **The kernel of the Brauer symbol is `n K₂(K)`.** For a primitive `n`-th root of unity
`ζ ∈ K`, the Brauer symbol `β_ζ(x)` vanishes exactly when `x` is `n` times a class in `K₂(K)`. -/
theorem brauerSymbol_eq_zero_iff_exists_nsmul_eq {x : SymbolGroup K} :
    brauerSymbol ζ hζ x = 0 ↔ ∃ y : SymbolGroup K, n • y = x :=
  have : HasEnoughRootsOfUnity K n := ⟨⟨ζ, hζ⟩, inferInstance⟩
  (brauerSymbol_eq_zero_iff_normResidueHom_eq_zero hζ).trans SymbolGroup.normResidueHom_eq_zero_iff

omit [HasEnoughRootsOfUnity K n] in
/-- **The Brauer symbol on `K₂(K)/n` is injective**, for a primitive `n`-th root of unity
`ζ ∈ K`. -/
theorem brauerSymbolMod_injective : Function.Injective (brauerSymbolMod ζ hζ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [brauerSymbolMod_mk] at hx
  obtain ⟨y, rfl⟩ := (brauerSymbol_eq_zero_iff_exists_nsmul_eq hζ).1 hx
  rw [Submodule.Quotient.mk_eq_zero, ← natCast_zsmul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

omit [HasEnoughRootsOfUnity K n] in
/-- **The image of the Brauer symbol is `Br(K)[n]`.** For a primitive `n`-th root of unity
`ζ ∈ K`, a Brauer class is a value of `β_ζ : K₂(K)/n → Br K` if and only if it is killed by
`n`. -/
theorem brauerSymbolMod_range (z : Br K) : (∃ x, brauerSymbolMod ζ hζ x = z) ↔ n • z = 0 := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ nsmul_brauerSymbolMod_eq_zero ζ hζ x, fun hz ↦ ?_⟩
  have : HasEnoughRootsOfUnity K n := ⟨⟨ζ, hζ⟩, inferInstance⟩
  obtain ⟨u, rfl⟩ := hζ.isUnit (NeZero.ne n)
  have hu := IsPrimitiveRoot.coe_units_iff.1 hζ
  -- `-inv_K(z)` is the logarithm of a root of unity, and that root is a value of `N`
  obtain ⟨c, hc⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero (n := n) (v := -invMap K z)
    (by rw [smul_neg, ← map_nsmul, hz, map_zero, neg_zero])
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective c
  rw [ZMod.toRatAddCircle_intCast] at hc
  obtain ⟨x, hx⟩ := SymbolGroup.normResidueHom_surjective (K := K) (hu.zmodEquivRootsOfUnity j)
  refine ⟨Submodule.Quotient.mk x, (invMap K).injective (neg_injective ?_)⟩
  rw [brauerSymbolMod_mk, ← SymbolGroup.rootsOfUnityToRatAddCircle_normResidueHom hu, hx,
    (hu.rootsOfUnityToRatAddCircle_eq_iff _ j).2 (hu.coe_zmodEquivRootsOfUnity_apply_intCast j), hc]

end ClassFieldTheory

omit [NeZero n] in
open ClassFieldTheory in
/-- **Tate's local isomorphism in the presence of roots of unity**: if the nonarchimedean local
field `K` contains the `n`-th roots of unity, the Galois symbol `K₂(K)/n → H²(G_K, μₙ^{⊗2})` is
bijective. -/
private theorem galoisSymbolMod_two_bijective_of_hasEnoughRootsOfUnity (hn : IsUnit (n : K)) :
    Function.Bijective (galoisSymbolMod hn two_ne_zero) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  -- the Brauer symbol factors through the surjection `K₂(K)/n → K₂ᴹ(K)/n` and the Galois symbol
  have he := brauerSymbolMod_eq_h2MuTensorToBr_galoisSymbolMod ζ hζ
  have hq := QuotSMulTop.map_surjective (n : ℤ) (MilnorK.degreeTwoEquiv K).symm.surjective
  refine ⟨Function.Injective.of_comp_right (fun x y hxy ↦ ?_) hq, fun c ↦ ?_⟩
  · exact brauerSymbolMod_injective hζ (by rw [he, he]; exact congrArg _ hxy)
  · obtain ⟨x, hx⟩ := (brauerSymbolMod_range hζ (h2MuTensorToBr ζ hζ c)).2
      ((h2MuTensorToBr_range ζ hζ _).1 ⟨c, rfl⟩)
    exact ⟨_, h2MuTensorToBr_injective ζ hζ ((he x).symm.trans hx)⟩

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
/-- **Tate's local isomorphism.** For every nonarchimedean local field `K` and every `n` invertible
in `K`, the Galois symbol `K₂(K)/n → H²(G_K, μₙ^{⊗2})`, `{a, b} ↦ (a) ⌣ (b)`, is bijective. No root
of unity is required in `K`, and `n` may be divisible by the residue characteristic. -/
theorem galoisSymbolMod_two_bijective_of_isNonarchimedeanLocalField (hn : IsUnit (n : K)) :
    Function.Bijective (galoisSymbolMod hn two_ne_zero) := by
  refine galoisSymbolMod_two_bijective_of_forall_cyclotomicField hn fun p hp hp' _ ↦ ?_
  have : NeZero p := ⟨hp'.ne_zero⟩
  have : NeZero (p : K) := ⟨fun h ↦ hp.ne_zero <| by
    rw [← map_natCast (algebraMap K (CyclotomicField p K)), h, map_zero]⟩
  -- `K(ζ_p)` is again a local field, and it contains the `p`-th roots of unity
  let L := CyclotomicField p K
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {p} K L
  let := algebraicExtensionValuativeRel K L
  let := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have : HasEnoughRootsOfUnity L p :=
    ⟨⟨_, IsCyclotomicExtension.zeta_spec p K L⟩, inferInstance⟩
  exact galoisSymbolMod_two_bijective_of_hasEnoughRootsOfUnity (K := L) hp

omit [NeZero n] [HasEnoughRootsOfUnity K n] in
/-- **The kernel of the Galois symbol is `n K₂ᴹ(K)`.** For every nonarchimedean local field `K` and
every `n` invertible in `K`, the Galois symbol `K₂ᴹ(K) → H²(G_K, μₙ^{⊗2})` kills `x` exactly when
`x` is `n` times a class in `K₂ᴹ(K)`. -/
theorem galoisSymbol_two_eq_zero_iff_exists_nsmul_eq_of_isNonarchimedeanLocalField
    (hn : IsUnit (n : K)) {x : MilnorK.degree K 2} :
    galoisSymbol hn 2 x = 0 ↔ ∃ y : MilnorK.degree K 2, n • y = x := by
  refine ⟨(galoisSymbolMod_injective_iff hn two_ne_zero).1
    (galoisSymbolMod_two_bijective_of_isNonarchimedeanLocalField hn).1 x, ?_⟩
  rintro ⟨y, rfl⟩
  rw [map_nsmul, nsmul_galoisSymbol_eq_zero hn two_ne_zero]

end TauCeti

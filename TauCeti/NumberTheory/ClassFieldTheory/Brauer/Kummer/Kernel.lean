/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.GaloisSymbol
import TauCeti.Algebra.CrossedProduct.Cyclic.Norm
import TauCeti.Algebra.SymbolAlgebra.CrossedProduct
import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Functoriality
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.SymbolAlgebra

/-!
# Classes split by a radical extension are symbols

Let `K` be a field that contains a primitive `n`-th root of unity `ζ`, and let `L = K(s)` with
`s ^ n = a` and `a ∈ Kˣ`. This file determines the kernel of the change of field from `K` to `L` on
Brauer groups and on `H²(G_K, μₙ^{⊗2})`: it consists of the symbols with first entry `a`.

* A class of `Br(K)` vanishes in `Br(L)` exactly when it is the class of a cyclic algebra
  `(a, b)_ζ`, that is, the class of a cup product `(a) ∪ (b)` of Kummer classes.
* A class of `H²(G_K, μₙ^{⊗2})` vanishes over `L` exactly when it is the Galois symbol of `{a, b}`
  for some `b ∈ Kˣ`. In particular it comes from `K₂(K)`.

The first statement is that the relative Brauer group of a cyclic extension consists of cyclic
algebras, and the second follows, because `H²(G_K, μₙ^{⊗2})` embeds in `Br(K)`. The degree of `L/K`
may be a proper divisor of `n`.

## Main results

* `IsPrimitiveRoot.brBaseChange_eq_zero_iff_exists_kummerBrauerClass_eq`: the kernel of
  `Br(K) → Br(L)`.
* `IsPrimitiveRoot.kummerTensorBaseChange_two_eq_zero_iff_exists_galoisSymbol_eq`: the kernel of
  `H²(G_K, μₙ^{⊗2}) → H²(G_L, μₙ^{⊗2})`.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), §4.7.
-/

public section

open IntermediateField TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

universe u

namespace IsPrimitiveRoot

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n] {ζ : K}
  (hζ : IsPrimitiveRoot ζ n) {a : Kˣ} {s : L}

/-- **The Brauer classes split by `K(ⁿ√a)` are those of the cyclic algebras `(a, b)_ζ`.** Here `K`
contains a primitive `n`-th root of unity `ζ`, and `L = K(s)` with `s ^ n = a`. -/
theorem brBaseChange_eq_zero_iff_exists_kummerBrauerClass_eq (hs : s ^ n = algebraMap K L a)
    (hgen : K⟮s⟯ = ⊤) {x : Br K} :
    brBaseChange K L x = 0 ↔ ∃ b : Kˣ, kummerBrauerClass ζ hζ a b = x := by
  have := isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ hs hgen
  have : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L
    (Polynomial.X ^ n - Polynomial.C (a : K))
  have := isGalois_of_pow_eq_of_adjoin_eq_top hζ hs hgen
  obtain ⟨g, hg, -, hgs⟩ := exists_forall_mem_zpowers_apply_eq hζ hs hgen
  obtain ⟨x, rfl⟩ := (brauerGroupEquivBr K).surjective x
  obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
  rw [brBaseChange_eq_brRes K L IsSepClosed.lift, ← brauerGroupEquivBr_baseChange,
    map_eq_zero_iff _ (brauerGroupEquivBr L).injective, ofMul_eq_zero,
    BrauerGroup.baseChange_eq_one_iff_exists_crossedProductClass_cyclic_eq hg]
  simp only [← brauerGroupEquivBr_brauerClass, EmbeddingLike.apply_eq_iff_eq,
    hζ.brauerClass_eq_crossedProductClass_cyclic a.ne_zero hs hgen hg hgs]

omit [NeZero n] in
include hζ in
/-- **The classes of `H²(G_K, μₙ^{⊗2})` split by `K(ⁿ√a)` are the Galois symbols of the `{a, b}`.**
Here `K` contains a primitive `n`-th root of unity, and `L = K(s)` with `s ^ n = a`. -/
theorem kummerTensorBaseChange_two_eq_zero_iff_exists_galoisSymbol_eq (hn : IsUnit (n : K))
    (hs : s ^ n = algebraMap K L a) (hgen : K⟮s⟯ = ⊤)
    {x : continuousCohomology.{0, u, u} 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2))} :
    kummerTensorBaseChange K L n 2 2 x = 0 ↔ ∃ b : Kˣ,
      galoisSymbol hn 2 ((MilnorK.degreeTwoEquiv K).symm (SymbolGroup.symbol a b)) = x := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have hζL := hζ.map_of_injective (algebraMap K L).injective
  rw [← map_eq_zero_iff (h2MuTensorToBr (algebraMap K L ζ) hζL) (h2MuTensorToBr_injective _ hζL),
    ← brBaseChange_h2MuTensorToBr ζ hζ,
    hζ.brBaseChange_eq_zero_iff_exists_kummerBrauerClass_eq hs hgen]
  refine exists_congr fun b ↦ ?_
  rw [← (h2MuTensorToBr_injective ζ hζ).eq_iff, ← brauerSymbol_eq_h2MuTensorToBr_galoisSymbol ζ hζ,
    brauerSymbol_symbol]

end IsPrimitiveRoot

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.TensorPower

/-!
# Functoriality of the Galois symbol in the field and in the level

Let `K` be a field and `n` a natural number invertible in `K`. The Galois symbol

```text
h_K : K_hᴹ(K) → Hʰ(G_K, μₙ^{⊗h}),   {a₀, …, a_{h-1}} ↦ (a₀) ⌣ ⋯ ⌣ (a_{h-1})
```

(`TauCeti.galoisSymbol`) is natural in both `K` and `n`. For an extension `L/K` of fields, algebraic
or not, and for a divisor `m` of `n`, the squares

```text
K_hᴹ(K) --h_K--> Hʰ(G_K, μₙ^{⊗h})          K_hᴹ(K) --h_K--> Hʰ(G_K, μₙ^{⊗h})
   |                  |                       ‖                  |
   v                  v                       ‖                  v
K_hᴹ(L) --h_L--> Hʰ(G_L, μₙ^{⊗h})          K_hᴹ(K) --h_K--> Hʰ(G_K, μₘ^{⊗h})
```

commute, whose right-hand maps are the change of field `TauCeti.kummerTensorBaseChange` and the
change of level `TauCeti.kummerTensorPow`, the latter induced by `ζ ↦ ζ ^ (n / m)`. The same holds
for the symbols on `K_hᴹ(K)/n`. For a number field `K` and `L = K_v` the first square says that the
Galois symbol commutes with localization at `v`.

Both squares are cases of one statement about a continuous homomorphism `φ : G_L → G_K` and a
compatible map of coefficients `f : μₙ(Kˢ) → μₘ(Lˢ)` (`TauCeti.resMap_galoisSymbol`). The induced
maps are multiplicative for cup products, so if they carry the Kummer class of each `a ∈ Kˣ` to the
Kummer class of its image in `Lˣ`, then they carry `(a₀) ⌣ ⋯ ⌣ (a_{h-1})` to the ordered cup product
of the images (`TauCeti.resMap_kummerCupProduct`), and symbols generate `K_hᴹ(K)`.

## Main results

* `TauCeti.resMap_kummerCupProduct`, `TauCeti.resMap_galoisSymbol`: naturality of ordered cup
  products of Kummer classes, and of the Galois symbol, in compatible pairs.
* `TauCeti.kummerTensorBaseChange_galoisSymbol`, `TauCeti.kummerTensorBaseChange_galoisSymbolMod`:
  **the Galois symbol commutes with extension of the field**, on `K_hᴹ` and on `K_hᴹ/n`;
  `TauCeti.kummerTensorBaseChange_galoisSymbol_degreeTwoEquiv_symm` is the case of `K₂` in its
  presentation by symbols.
* `TauCeti.galoisSymbol_degreeMap_of_comp_algebraMap_eq`: a class whose Galois symbol comes from `K`
  keeps this property under homomorphisms of extensions of `K`.
* `TauCeti.kummerTensorPow_galoisSymbol`, `TauCeti.kummerTensorPow_galoisSymbolMod`: **the Galois
  symbol commutes with change of level**.

## References

* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Cambridge University Press (2006), §4.6 (Galois symbols).
-/

public section

namespace TauCeti

open ContCohomology DiagonalTensorPower

universe u

/-! ### Naturality of the Galois symbol in compatible pairs -/

section CompatiblePair

variable {K L : Type u} [Field K] [Field L] {n m : ℕ} (hn : IsUnit (n : K)) (hm : IsUnit (m : L))
  (φ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K) (f : KummerCoeff K n →+ KummerCoeff L m)
  (hf : ∀ g x, f (φ g • x) = g • f x)

/-- **Naturality of ordered cup products of Kummer classes**: suppose that the compatible pair of
`φ : G_L → G_K` and `f : μₙ(Kˢ) → μₘ(Lˢ)` carries the Kummer class of every `a ∈ Kˣ` to the Kummer
class of `u a ∈ Lˣ`. Then it carries `(a₀) ⌣ ⋯ ⌣ (a_{h-1})` to `(u a₀) ⌣ ⋯ ⌣ (u a_{h-1})`. -/
theorem resMap_kummerCupProduct (u : Kˣ → Lˣ)
    (hu : ∀ a, _root_.ContinuousCohomology.resMap φ
        (ofDiscreteModulePair (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K)
          f.toIntLinearMap hf) 1 (kummerMapCanonical K n hn a).toAdd =
        (kummerMapCanonical L m hm (u a)).toAdd)
    {h : ℕ} (a : Fin h → Kˣ) :
    resMap φ f hf h h (kummerCupProduct K n hn a) = kummerCupProduct L m hm (u ∘ a) := by
  induction h with
  | zero =>
    rw [kummerCupProduct_zero, kummerCupProduct_zero]
    exact resMap_degreeZeroClass_tprod_elim0 φ f hf
  | succ h ih =>
    rw [kummerCupProduct_succ, kummerCupProduct_succ, resMap_cup_snocTopPairing, hu, ih,
      Fin.comp_init, Function.comp_apply]

/-- **Naturality of the Galois symbol in compatible pairs**: suppose that the compatible pair of
`φ : G_L → G_K` and `f : μₙ(Kˢ) → μₘ(Lˢ)` carries the Kummer class of every `a ∈ Kˣ` to the Kummer
class of `i a`, for a homomorphism of fields `i : K → L`. Then it carries `h_K x` to `h_L (i x)`
for every `x ∈ K_hᴹ(K)`. -/
theorem resMap_galoisSymbol (i : K →+* L)
    (hi : ∀ a, _root_.ContinuousCohomology.resMap φ
        (ofDiscreteModulePair (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K)
          f.toIntLinearMap hf) 1 (kummerMapCanonical K n hn a).toAdd =
        (kummerMapCanonical L m hm (Units.map (i : K →* L) a)).toAdd)
    {h : ℕ} (x : MilnorK.degree K h) :
    resMap φ f hf h h (galoisSymbol hn h x) = galoisSymbol hm h (MilnorK.degreeMap i h x) := by
  have H : (resMap φ f hf h h).hom.toLinearMap.toAddMonoidHom.comp (galoisSymbol hn h) =
      (galoisSymbol hm h).comp (MilnorK.degreeMap i h).toAddMonoidHom :=
    AddMonoidHom.toIntLinearMap_injective <| MilnorK.degree_linearMap_ext fun a ↦ by
      have hs : MilnorK.degreeMap i h
          ⟨MilnorK.symbol (List.ofFn a), MilnorK.symbol_ofFn_mem_degree a⟩ =
          ⟨MilnorK.symbol (List.ofFn (Units.map (i : K →* L) ∘ a)),
            MilnorK.symbol_ofFn_mem_degree _⟩ :=
        Subtype.ext (by simp [List.map_ofFn])
      -- both sides are evaluated on the symbol `{a₀, …, a_{h-1}}`
      exact (congrArg (resMap φ f hf h h) (galoisSymbol_symbol hn a)).trans <|
        (resMap_kummerCupProduct hn hm φ f hf _ hi a).trans <|
          (galoisSymbol_symbol hm _).symm.trans (congrArg (galoisSymbol hm h) hs).symm
  exact DFunLike.congr_fun H x

end CompatiblePair

/-! ### The Galois symbol and change of field -/

section Symbol

variable {K : Type u} [Field K] {n : ℕ} (hn : IsUnit (n : K)) {h : ℕ}

section BaseChange

variable (L : Type u) [Field L] [Algebra K L]

/-- **Ordered cup products of Kummer classes commute with extension of the field**: the change of
field carries `(a₀) ⌣ ⋯ ⌣ (a_{h-1})` to the cup product of the Kummer classes of the images of the
`aᵢ` in `Lˣ`. -/
@[simp]
theorem kummerTensorBaseChange_kummerCupProduct (a : Fin h → Kˣ) :
    kummerTensorBaseChange K L n h h (kummerCupProduct K n hn a) =
      kummerCupProduct L n (by simpa using hn.map (algebraMap K L))
        (Units.map (algebraMap K L : K →* L) ∘ a) := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  rw [kummerTensorBaseChange_eq_resMap n h h τ]
  exact resMap_kummerCupProduct hn _ (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
    (kummerCoeffBaseChange_smul n τ) _ (resMap_kummerCoeffBaseChange_kummerMapCanonical τ hn) a

/-- **The Galois symbol commutes with extension of the field**: for an extension `L/K` and
`x ∈ K_hᴹ(K)`, the change of field `Hʰ(G_K, μₙ^{⊗h}) → Hʰ(G_L, μₙ^{⊗h})` carries `h_K x` to the
Galois symbol of the image of `x` in `K_hᴹ(L)`. -/
@[simp]
theorem kummerTensorBaseChange_galoisSymbol (x : MilnorK.degree K h) :
    kummerTensorBaseChange K L n h h (galoisSymbol hn h x) =
      galoisSymbol (by simpa using hn.map (algebraMap K L)) h
        (MilnorK.degreeMap (algebraMap K L) h x) := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  rw [kummerTensorBaseChange_eq_resMap n h h τ]
  exact resMap_galoisSymbol hn _ (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
    (kummerCoeffBaseChange_smul n τ) _ (resMap_kummerCoeffBaseChange_kummerMapCanonical τ hn) x

variable {L} in
/-- If the Galois symbol of `z ∈ K_hᴹ(L)` is the image of a class `y` over `K`, then the Galois
symbol of the image of `z` under any homomorphism `L → M` of extensions of `K` is the image of `y`
over `M`. -/
theorem galoisSymbol_degreeMap_of_comp_algebraMap_eq {M : Type u} [Field M] [Algebra K M]
    {y : continuousCohomology.{0, u, u} h (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))}
    {z : MilnorK.degree L h} (f : L →+* M) (hf : f.comp (algebraMap K L) = algebraMap K M)
    (hz : galoisSymbol (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) h z =
      kummerTensorBaseChange K L n h h y) :
    galoisSymbol (K := M) (n := n) (by simpa using hn.map (algebraMap K M)) h
        (MilnorK.degreeMap f h z) =
      kummerTensorBaseChange K M n h h y := by
  let := f.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq' hf.symm
  rw [← kummerTensorBaseChange_comp_apply K L M, ← hz, kummerTensorBaseChange_galoisSymbol,
    RingHom.algebraMap_toAlgebra]

/-- **The Galois symbol on `K_hᴹ/n` commutes with extension of the field.** -/
@[simp]
theorem kummerTensorBaseChange_galoisSymbolMod (hh : h ≠ 0)
    (x : QuotSMulTop (n : ℤ) (MilnorK.degree K h)) :
    kummerTensorBaseChange K L n h h (galoisSymbolMod hn hh x) =
      galoisSymbolMod (by simpa using hn.map (algebraMap K L)) hh
        (QuotSMulTop.map (n : ℤ) (MilnorK.degreeMap (algebraMap K L) h) x) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [QuotSMulTop.map_apply_mk, galoisSymbolMod_mk, galoisSymbolMod_mk,
    kummerTensorBaseChange_galoisSymbol hn L x]

/-- **The Galois symbol on `K₂` commutes with extension of the field**, read on the presentation
`SymbolGroup K` of `K₂(K)` by symbols. -/
theorem kummerTensorBaseChange_galoisSymbol_degreeTwoEquiv_symm (x : SymbolGroup K) :
    kummerTensorBaseChange K L n 2 2 (galoisSymbol hn 2 ((MilnorK.degreeTwoEquiv K).symm x)) =
      galoisSymbol (by simpa using hn.map (algebraMap K L)) 2
        ((MilnorK.degreeTwoEquiv L).symm (SymbolGroup.map (algebraMap K L) x)) := by
  rw [kummerTensorBaseChange_galoisSymbol hn L]
  congr 1
  rw [LinearEquiv.eq_symm_apply, MilnorK.degreeTwoEquiv_map, LinearEquiv.apply_symm_apply]

end BaseChange

/-! ### The Galois symbol and change of level -/

section Level

variable {m : ℕ} (hmn : m ∣ n)

/-- **Ordered cup products of Kummer classes commute with change of level**: for `m ∣ n`, the change
of level carries the cup product `(a₀) ⌣ ⋯ ⌣ (a_{h-1})` at level `n` to the one at level `m`. -/
@[simp]
theorem kummerTensorPow_kummerCupProduct (a : Fin h → Kˣ) :
    kummerTensorPow K hmn h h (kummerCupProduct K n hn a) =
      kummerCupProduct K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast hmn) hn) a := by
  rw [kummerTensorPow_def]
  exact resMap_kummerCupProduct hn _ _ _ _ id (resMap_kummerCoeffPow_kummerMapCanonical hn hmn) a

/-- **The Galois symbol commutes with change of level**: for `m ∣ n` and `x ∈ K_hᴹ(K)`, the change
of level `Hʰ(G_K, μₙ^{⊗h}) → Hʰ(G_K, μₘ^{⊗h})` carries the Galois symbol of `x` at level `n` to the
one at level `m`. -/
@[simp]
theorem kummerTensorPow_galoisSymbol (x : MilnorK.degree K h) :
    kummerTensorPow K hmn h h (galoisSymbol hn h x) =
      galoisSymbol (isUnit_of_dvd_unit (Nat.cast_dvd_cast hmn) hn) h x := by
  rw [kummerTensorPow_def]
  refine (resMap_galoisSymbol hn _ _ _ _ (RingHom.id K)
    (resMap_kummerCoeffPow_kummerMapCanonical hn hmn) x).trans ?_
  rw [MilnorK.degreeMap_id, LinearMap.id_apply]

/-- **The Galois symbols on `K_hᴹ/n` and `K_hᴹ/m` are compatible** for `m ∣ n`, along the projection
`K_hᴹ(K)/n → K_hᴹ(K)/m`. -/
@[simp]
theorem kummerTensorPow_galoisSymbolMod (hh : h ≠ 0)
    (x : QuotSMulTop (n : ℤ) (MilnorK.degree K h)) :
    kummerTensorPow K hmn h h (galoisSymbolMod hn hh x) =
      galoisSymbolMod (isUnit_of_dvd_unit (Nat.cast_dvd_cast hmn) hn) hh
        (Submodule.factor
          (Submodule.smul_top_le_smul_top_of_dvd (Int.natCast_dvd_natCast.2 hmn)) x) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [galoisSymbolMod_mk, kummerTensorPow_galoisSymbol, ← Submodule.mkQ_apply,
    Submodule.factor_mk, Submodule.mkQ_apply, galoisSymbolMod_mk]

end Level

end Symbol

end TauCeti

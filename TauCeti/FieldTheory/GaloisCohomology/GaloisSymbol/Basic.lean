/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.TensorPower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit
public import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.FieldTheory.GaloisCohomology.Kummer.TensorPower
import TauCeti.RepresentationTheory.Homological.ContCohomology.Averaging
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RingTheory.MilnorK.Divisible

/-!
# The Galois symbol on Milnor `K`-theory

Let `K` be a field, `n` a natural number invertible in `K`, and `μₙ` the `n`-th roots of unity in
a separable closure of `K`, a discrete module over `G_K = Gal(Kˢ/K)`. Cupping the Kummer classes
`(a) ∈ H¹(G_K, μₙ)` of units `a₀, …, a_{h-1}` of `K`, in this order, along the concatenation of
tensors gives a class

```text
(a₀) ⌣ (a₁) ⌣ ⋯ ⌣ (a_{h-1}) ∈ Hʰ(G_K, μₙ^{⊗h})
```

(`TauCeti.kummerCupProduct`), where `μₙ^{⊗h}` is the tensor power with the diagonal Galois action
`TauCeti.DiagonalTensorPower`; for `h ≥ 1` this is the Tate twist `ℤ/n(h)`. The cup product is
additive in each entry, because the Kummer map is a homomorphism and the cup product is bilinear,
and it satisfies the **Steinberg relation**: it vanishes as soon as two neighbouring entries add up
to one. For the last two entries this is Tate's Steinberg relation `(a) ⌣ (1 - a) = 0` in degree
two (`TauCeti.cup_kummerMapCanonical_eq_zero_of_add_eq_one`), carried to higher degree by
associativity of the cup product; for earlier entries it is the same statement for a shorter
tuple.

By the presentation of the degree-`h` Milnor `K`-group `K_hᴹ(K)` by symbols
(`TauCeti.MilnorK.degreeLift`), these two properties are exactly what is needed to obtain the
**Galois symbol** (norm-residue homomorphism)

```text
h_K : K_hᴹ(K) → Hʰ(G_K, μₙ^{⊗h}),   {a₀, …, a_{h-1}} ↦ (a₀) ⌣ ⋯ ⌣ (a_{h-1})
```

(`TauCeti.galoisSymbol`). In positive degree its values are `n`-torsion, since `n` kills
`Hʰ(G_K, μₙ^{⊗h})`, so it factors through `K_hᴹ(K)/n` (`TauCeti.galoisSymbolMod`). In degree one
it is the Kummer map, carried along `μₙ ≅ μₙ^{⊗1}` (`TauCeti.galoisSymbol_one`), and in degree two
it is the cup product of the two Kummer classes along `μₙ × μₙ → μₙ^{⊗2}`
(`TauCeti.kummerCupProduct_two`).

All cohomology here is Mathlib's continuous cohomology of `G_K`, on which the cup product is
`TauCeti.TopPairing.cup`; the Kummer classes are `TauCeti.kummerMapCanonical`.

## Main definitions

* `TauCeti.kummerCupProduct`: the ordered cup product `(a₀) ⌣ ⋯ ⌣ (a_{h-1})` of Kummer classes.
* `TauCeti.galoisSymbol`: the Galois symbol `K_hᴹ(K) → Hʰ(G_K, μₙ^{⊗h})`.
* `TauCeti.galoisSymbolMod`: its factorization through `K_hᴹ(K)/n` in positive degree.

## Main results

* `TauCeti.kummerCupProduct_update_mul`: the cup product is additive in each entry.
* `TauCeti.kummerCupProduct_eq_zero_of_add_eq_one`: the Steinberg relation.
* `TauCeti.nsmul_kummerCupProduct_eq_zero`: in positive degree the cup product is `n`-torsion.
* `TauCeti.kummerCupProduct_one`: in degree one it is the Kummer class along `μₙ ≅ μₙ^{⊗1}`.
* `TauCeti.kummerCupProduct_two`: in degree two it is `(a) ⌣ (b)` along `(x, y) ↦ x ⊗ y`.
* `TauCeti.galoisSymbol_symbol`: `h_K {a₀, …, a_{h-1}} = (a₀) ⌣ ⋯ ⌣ (a_{h-1})`.
* `TauCeti.galoisSymbol_one`: in degree one the Galois symbol is the Kummer map.
* `TauCeti.nsmul_galoisSymbol_eq_zero`, `TauCeti.galoisSymbolMod_mk`: the factorization through
  `K_hᴹ(K)/n`.
* `TauCeti.galoisSymbolMod_injective_iff`, `TauCeti.galoisSymbolMod_surjective_iff`: injectivity and
  surjectivity on `K_hᴹ(K)/n`, read on `K_hᴹ(K)`.
* `TauCeti.galoisSymbolMod_bijective_of_isSepClosed`: over a separably closed field the Galois
  symbol on `K_hᴹ(K)/n` is bijective in positive degree, because both sides vanish.
* `TauCeti.galoisSymbol_degreeTwoEquiv_symm_symbol`,
  `TauCeti.galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11`: on the Matsumoto presentation
  of `K₂(K)`, `h_K {a, b} = (a) ⌣ (b)`, in canonical and in explicit continuous cohomology.

## References

* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101, Cambridge University Press (2006), §4.6 (Galois symbols).
-/

public section

namespace TauCeti

open ContCohomology DiagonalTensorPower

universe u

variable (K : Type u) [Field K] (n : ℕ)

/-- The coefficient object `μₙ^{⊗h}`, the `h`-th tensor power of the roots of unity with the
diagonal action of `G_K`. -/
local notation "μ⊗" h =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)

/-- **The ordered cup product of Kummer classes** `(a₀) ⌣ (a₁) ⌣ ⋯ ⌣ (a_{h-1}) ∈ Hʰ(G_K, μₙ^{⊗h})`
of an `h`-tuple of units of `K`, parenthesized from the left: the empty product is the class of
`1 ∈ μₙ^{⊗0} = ℤ`, and the product of `h + 1` units is the product of the first `h` cupped, along
the pairing `μₙ^{⊗h} × μₙ → μₙ^{⊗(h + 1)}` appending a factor, with the Kummer class of the last
one. -/
noncomputable def kummerCupProduct (hn : IsUnit (n : K)) :
    {h : ℕ} → (Fin h → Kˣ) → continuousCohomology h (μ⊗ h)
  | 0, _ => ContinuousCohomology.degreeZeroClass (μ⊗ 0) (DiagonalTensorPower.tprod Fin.elim0)
    fun g ↦ by rw [ofDiscreteModule_ρ_apply_apply, smul_tprod_elim0]
  | h + 1, a => (snocTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) h).cup h 1
      (kummerCupProduct hn (Fin.init a)) (kummerMapCanonical K n hn (a (Fin.last h))).toAdd

variable {K n} (hn : IsUnit (n : K))

/-- The empty cup product of Kummer classes is the class of `1 ∈ μₙ^{⊗0} = ℤ`. -/
theorem kummerCupProduct_zero (a : Fin 0 → Kˣ) :
    kummerCupProduct K n hn a =
      ContinuousCohomology.degreeZeroClass (μ⊗ 0)
        (DiagonalTensorPower.tprod (G := AbsoluteGaloisGroup K) Fin.elim0)
    fun g ↦ by rw [ofDiscreteModule_ρ_apply_apply, smul_tprod_elim0] :=
  (rfl)

/-- The cup product of `h + 1` Kummer classes is the cup product of the first `h` cupped with the
Kummer class of the last unit. -/
theorem kummerCupProduct_succ {h : ℕ} (a : Fin (h + 1) → Kˣ) :
    kummerCupProduct K n hn a =
      (snocTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) h).cup h 1
        (kummerCupProduct K n hn (Fin.init a)) (kummerMapCanonical K n hn (a (Fin.last h))).toAdd :=
  (rfl)

/-- **The cup product of Kummer classes is additive in each entry.** -/
theorem kummerCupProduct_update_mul : ∀ {h : ℕ} (a : Fin h → Kˣ) (i : Fin h) (b c : Kˣ),
    kummerCupProduct K n hn (Function.update a i (b * c)) =
      kummerCupProduct K n hn (Function.update a i b) +
        kummerCupProduct K n hn (Function.update a i c)
  | 0, _, i, _, _ => i.elim0
  | h + 1, a, i, b, c => by
    induction i using Fin.lastCases with
    | last =>
      simp only [kummerCupProduct_succ, Fin.init_update_last, Function.update_self, map_mul,
        toAdd_mul, map_add]
    | cast j =>
      simp only [kummerCupProduct_succ, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last j).symm,
        kummerCupProduct_update_mul (Fin.init a) j b c, map_add, LinearMap.add_apply]

/-- **The Steinberg relation**: the cup product `(a₀) ⌣ ⋯ ⌣ (a_{h-1})` of Kummer classes vanishes
as soon as two neighbouring entries `aᵢ`, `aᵢ₊₁` add up to one. -/
theorem kummerCupProduct_eq_zero_of_add_eq_one : ∀ {h : ℕ} (a : Fin h → Kˣ) (i : ℕ)
    (hi : i + 1 < h), (a ⟨i, Nat.lt_of_succ_lt hi⟩ : K) + a ⟨i + 1, hi⟩ = 1 →
      kummerCupProduct K n hn a = 0
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | h + 1, a, i, hi, hai => by
    rw [kummerCupProduct_succ]
    rcases Nat.lt_or_ge (i + 1) h with hlt | hge
    · -- the two entries lie among the first `h`
      -- `Fin.init a ⟨k, _⟩` is `a ⟨k, _⟩` by definition of `Fin.init` and `Fin.castSucc`
      have hai' : (Fin.init a ⟨i, Nat.lt_of_succ_lt hlt⟩ : K) + Fin.init a ⟨i + 1, hlt⟩ = 1 :=
        hai
      rw [kummerCupProduct_eq_zero_of_add_eq_one (Fin.init a) i hlt hai', map_zero,
        LinearMap.zero_apply]
    · -- the two entries are the last two: reassociate and use the degree-two relation
      obtain rfl : h = i + 1 := by omega
      -- `Fin.init a (Fin.last i)` and `Fin.last (i + 1)` are `a ⟨i, _⟩` and `⟨i + 1, _⟩` by
      -- definition of `Fin.init`, `Fin.castSucc` and `Fin.last`
      have hai' : (Fin.init a (Fin.last i) : K) + a (Fin.last (i + 1)) = 1 := hai
      rw [kummerCupProduct_succ, cup_snocTopPairing_snocTopPairing, tmulTopPairing_def,
        cup_kummerMapCanonical_eq_zero_of_add_eq_one _ _ hn hai', map_zero, map_zero]

/-- **In positive degree the cup product of Kummer classes is `n`-torsion**, because `n` kills
`Hʰ(G_K, μₙ^{⊗h})`. -/
theorem nsmul_kummerCupProduct_eq_zero {h : ℕ} (a : Fin (h + 1) → Kˣ) :
    n • kummerCupProduct K n hn a = 0 :=
  nsmul_kummerTensor_eq_zero h.succ_ne_zero _ _

open CategoryTheory in
/-- **In degree one the cup product of Kummer classes is the Kummer class** `(a₀) ∈ H¹(G_K, μₙ)`,
carried along the identification `μₙ ≅ μₙ^{⊗1}`. -/
theorem kummerCupProduct_one (a : Fin 1 → Kˣ) :
    kummerCupProduct K n hn a =
      (continuousCohomologyFunctor _ _ 1).map (oneIso (AbsoluteGaloisGroup K) (KummerCoeff K n)).hom
        (kummerMapCanonical K n hn (a 0)).toAdd := by
  -- concatenation with the empty tensor is the identity of `μₙ^{⊗1}`
  have hunit : mulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 0 1
      (DiagonalTensorPower.tprod Fin.elim0) = AddMonoidHom.id _ := by
    ext y
    rw [AddMonoidHom.id_apply, mulPairing_tprod_tprod, Fin.elim0_append]
    -- `Fin.cast` along `0 + 1 = 1` is the identity on the literal type `Fin 1`
    rfl
  -- appending a factor is concatenation with a tensor of length one, so the cup product along
  -- `snocTopPairing` is the cup product along `mulTopPairing` after `μₙ ≅ μₙ^{⊗1}`
  have hcompat (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 0)
      (y : KummerCoeff K n) :
      (snocTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 0).bil t y =
        (mulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 0 1).bil t
          ((oneIso (AbsoluteGaloisGroup K) (KummerCoeff K n)).hom y) :=
    -- a chain of equalities rather than `rw`: the carriers of the coefficient objects only agree
    -- with `DiagonalTensorPower` up to unfolding `ofDiscreteModule`
    (snocTopPairing_bil t y).trans <| (mulPairing_oneEquiv t y).symm.trans <|
      (mulTopPairing_bil t _).symm.trans (congrArg _ (oneIso_hom_apply y).symm)
  have hcup := (snocTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 0).cup_coeffMap_left_id
    (mulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 0 1)
    (oneIso (AbsoluteGaloisGroup K) (KummerCoeff K n)).hom (𝟙 _) hcompat 0 1
    (kummerCupProduct K n hn (Fin.init a)) (kummerMapCanonical K n hn (a 0)).toAdd
  rw [CategoryTheory.Functor.map_id, id_apply] at hcup
  rw [kummerCupProduct_succ]
  refine hcup.trans ?_
  rw [kummerCupProduct_zero]
  -- `erw`: the empty tensor has type `DiagonalTensorPower _ _ 0`, while the unit argument of
  -- `TopPairing.cup_one_left` is typed by the carrier of `ofDiscreteModule`, so the pattern only
  -- matches up to unfolding that carrier
  erw [TopPairing.cup_one_left _ _
    fun (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 1) ↦
    (mulTopPairing_bil (DiagonalTensorPower.tprod Fin.elim0) t).trans (DFunLike.congr_fun hunit t)]
  -- the transport is along an equality of the literal degree `1`
  exact eq_of_heq (ContinuousCohomology.degreeCast_hom_apply_heq _ _)

open CategoryTheory in
/-- **In degree two the cup product of Kummer classes is `(a) ⌣ (b)`** along the pairing
`μₙ × μₙ → μₙ^{⊗2}`, `(x, y) ↦ x ⊗ y`. -/
theorem kummerCupProduct_two (a : Fin 2 → Kˣ) :
    kummerCupProduct K n hn a =
      (tmulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)).cup 1 1
        (kummerMapCanonical K n hn (a 0)).toAdd (kummerMapCanonical K n hn (a 1)).toAdd := by
  -- the tensor product of two factors is appending a factor after `μₙ ≅ μₙ^{⊗1}`
  have htmul (x y : KummerCoeff K n) :
      tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) x y =
        snocPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 1 (oneEquiv _ _ x) y := by
    rw [tmulPairing_apply, oneEquiv_apply, snocPairing_tprod]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hcup := (tmulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)).cup_coeffMap
    (snocTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 1)
    (oneIso (AbsoluteGaloisGroup K) (KummerCoeff K n)).hom (𝟙 _) (𝟙 _)
    -- a chain of equalities rather than `rw`: the carriers of the coefficient objects only agree
    -- with `KummerCoeff K n` and `DiagonalTensorPower` up to unfolding `ofDiscreteModule`
    (fun (x y : KummerCoeff K n) ↦ (tmulTopPairing_bil x y).trans <| (htmul x y).trans <|
      (snocTopPairing_bil _ y).symm.trans
        (congrArg (fun t ↦ (snocTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) 1).bil t y)
          (oneIso_hom_apply x).symm)) 1 1
    (kummerMapCanonical K n hn (a 0)).toAdd (kummerMapCanonical K n hn (a 1)).toAdd
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_apply,
    id_apply] at hcup
  rw [hcup, kummerCupProduct_succ, kummerCupProduct_one]
  -- `Fin.init a 0` and `Fin.last 1` are `a 0` and `1` by definition
  rfl

/-! ### The Galois symbol -/

/-- **The Galois symbol** `h_K : K_hᴹ(K) → Hʰ(G_K, μₙ^{⊗h})` (the norm-residue homomorphism): the
additive map sending the Milnor symbol `{a₀, …, a_{h-1}}` to the ordered cup product
`(a₀) ⌣ ⋯ ⌣ (a_{h-1})` of the Kummer classes (`TauCeti.galoisSymbol_symbol`). -/
noncomputable def galoisSymbol (h : ℕ) :
    -- the universe of the coefficients is fixed, so that the instance search for the additive
    -- structure of the cohomology group does not run while it is still a metavariable
    MilnorK.degree K h →+ continuousCohomology.{0, u, u} h (μ⊗ h) :=
  (MilnorK.degreeLift (kummerCupProduct K n hn) (kummerCupProduct_update_mul hn)
    (kummerCupProduct_eq_zero_of_add_eq_one hn)).toAddMonoidHom

/-- **The Galois symbol on symbols**: `h_K {a₀, …, a_{h-1}} = (a₀) ⌣ ⋯ ⌣ (a_{h-1})`. -/
@[simp]
theorem galoisSymbol_symbol {h : ℕ} (a : Fin h → Kˣ) :
    galoisSymbol hn h ⟨MilnorK.symbol (List.ofFn a), MilnorK.symbol_ofFn_mem_degree a⟩ =
      kummerCupProduct K n hn a :=
  MilnorK.degreeLift_symbol _ _ _ a

/-- **The Galois symbol in degree one is the Kummer map**: `h_K {a} = (a)`, carried along the
identification `μₙ ≅ μₙ^{⊗1}`. -/
theorem galoisSymbol_one (a : Fin 1 → Kˣ) :
    galoisSymbol hn 1 ⟨MilnorK.symbol (List.ofFn a), MilnorK.symbol_ofFn_mem_degree a⟩ =
      (continuousCohomologyFunctor _ _ 1).map (oneIso (AbsoluteGaloisGroup K) (KummerCoeff K n)).hom
        (kummerMapCanonical K n hn (a 0)).toAdd := by
  rw [galoisSymbol_symbol, kummerCupProduct_one]

/-- **In positive degree the Galois symbol is `n`-torsion**: `n` kills `Hʰ(G_K, μₙ^{⊗h})`. -/
theorem nsmul_galoisSymbol_eq_zero {h : ℕ} (hh : h ≠ 0) (x : MilnorK.degree K h) :
    n • galoisSymbol hn h x = 0 :=
  nsmul_kummerTensor_eq_zero hh _ _

/-- **The Galois symbol on `K_hᴹ(K)/n`** in positive degree `h`: the factorization of
`TauCeti.galoisSymbol`, which vanishes on `n • K_hᴹ(K)`, through the reduction
`K_hᴹ(K) → K_hᴹ(K)/n`. -/
noncomputable def galoisSymbolMod {h : ℕ} (hh : h ≠ 0) :
    QuotSMulTop (n : ℤ) (MilnorK.degree K h) →+ continuousCohomology.{0, u, u} h (μ⊗ h) :=
  -- continuous cohomology carries the `ℤ`-module structure of `TopModuleCat ℤ`, while
  -- `AddMonoidHom.toIntLinearMap` is linear for the `ℤ`-module structure of the additive group
  letI : Module ℤ (continuousCohomology.{0, u, u} h (μ⊗ h)) := AddCommGroup.toIntModule _
  (Submodule.liftQ _ (galoisSymbol hn h).toIntLinearMap (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    rw [LinearMap.mem_ker, LinearMap.map_smul, natCast_zsmul]
    exact nsmul_galoisSymbol_eq_zero hn hh y)).toAddMonoidHom

/-- The Galois symbol on `K_hᴹ(K)/n` evaluated on the reduction of `x` is the Galois symbol of
`x`. -/
@[simp]
theorem galoisSymbolMod_mk {h : ℕ} (hh : h ≠ 0) (x : MilnorK.degree K h) :
    galoisSymbolMod hn hh (Submodule.Quotient.mk x) = galoisSymbol hn h x :=
  (rfl)

/-- The Galois symbol on `K_hᴹ(K)/n` is injective exactly when every class of `K_hᴹ(K)` with
vanishing Galois symbol is divisible by `n`. -/
theorem galoisSymbolMod_injective_iff {h : ℕ} (hh : h ≠ 0) :
    Function.Injective (galoisSymbolMod hn hh) ↔
      ∀ x, galoisSymbol hn h x = 0 → ∃ y : MilnorK.degree K h, n • y = x := by
  have hmk (x : MilnorK.degree K h) :
      (Submodule.Quotient.mk x : QuotSMulTop (n : ℤ) (MilnorK.degree K h)) = 0 ↔
        ∃ y, n • y = x := by
    simp [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  rw [injective_iff_map_eq_zero, (Submodule.Quotient.mk_surjective _).forall]
  simp only [galoisSymbolMod_mk, hmk]

/-- The Galois symbol on `K_hᴹ(K)/n` is surjective exactly when the one on `K_hᴹ(K)` is. -/
theorem galoisSymbolMod_surjective_iff {h : ℕ} (hh : h ≠ 0) :
    Function.Surjective (galoisSymbolMod hn hh) ↔ Function.Surjective (galoisSymbol hn h) := by
  simp only [Function.Surjective, (Submodule.Quotient.mk_surjective _).exists, galoisSymbolMod_mk]

/-! ### Separably closed fields -/

/-- **The Galois symbol of a separably closed field.** If `K` is separably closed and `n` is
invertible in `K`, then `K_hᴹ(K)/n → Hʰ(G_K, μₙ^{⊗h})` is bijective for every `h ≥ 1`: both sides
vanish. -/
theorem galoisSymbolMod_bijective_of_isSepClosed [IsSepClosed K] {h : ℕ} (hh : h ≠ 0) :
    Function.Bijective (galoisSymbolMod hn hh) := by
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  have : NeZero n := .of_neZero_natCast K
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
  -- `G_K` is trivial, so its cohomology vanishes in positive degree
  have := TopRep.subsingleton_continuousCohomology_of_isUnit_natCard
    (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) (h + 1)))
    (by rw [Nat.card_unique, Nat.cast_one]; exact isUnit_one) h
  refine ⟨(galoisSymbolMod_injective_iff hn hh).2 fun x _ ↦ ?_,
    fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- every unit is an `n`-th power, so `K_hᴹ(K)` is divisible by `n`
  refine MilnorK.surjective_nsmul_degree_of_forall_symbol (k := 1) (fun l hl ↦ ?_)
    (Nat.le_add_left 1 h) x
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨b, hb⟩ := Units.exists_pow_eq_of_splits (NeZero.ne n)
    (IsSepClosed.splits_of_separable _ (Polynomial.separable_X_pow_sub_C (a : K) hn.ne_zero
      a.ne_zero))
  exact ⟨MilnorK.ofUnit b, MilnorK.ofUnit_mem_degree_one b, by
    rw [← MilnorK.ofUnit_pow, hb, MilnorK.symbol_singleton]⟩

/-! ### The Galois symbol on `K₂` -/

/-- **The Galois symbol on `K₂` is the ordered cup product**: read on the Matsumoto presentation
`SymbolGroup K` of `K₂(K)`, the degree-two Galois symbol sends `{a, b}` to `(a) ⌣ (b)`, the cup
product of the Kummer classes along `μₙ × μₙ → μₙ^{⊗2}`, `(x, y) ↦ x ⊗ y`. -/
@[simp]
theorem galoisSymbol_degreeTwoEquiv_symm_symbol (a b : Kˣ) :
    galoisSymbol hn 2 ((MilnorK.degreeTwoEquiv K).symm (SymbolGroup.symbol a b)) =
      (tmulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)).cup 1 1
        (kummerMapCanonical K n hn a).toAdd (kummerMapCanonical K n hn b).toAdd := by
  have h : (MilnorK.degreeTwoEquiv K).symm (SymbolGroup.symbol a b) =
      ⟨MilnorK.symbol (List.ofFn ![a, b]), MilnorK.symbol_ofFn_mem_degree ![a, b]⟩ :=
    Subtype.ext (by simp)
  rw [h, galoisSymbol_symbol, kummerCupProduct_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **The Galois symbol on `K₂` by explicit cocycles**: the degree-two Galois symbol sends `{a, b}`
to the class of the explicit cup product `(g, h) ↦ κ(a)(g) ⊗ g κ(b)(h)` of the Kummer classes of
`a` and `b`, in this order. -/
theorem galoisSymbol_degreeTwoEquiv_symm_symbol_eq_explicitCup11 (a b : Kˣ) :
    galoisSymbol hn 2 ((MilnorK.degreeTwoEquiv K).symm (SymbolGroup.symbol a b)) =
      explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
        (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)
        (explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n)
          (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)
          (tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)) continuous_of_discreteTopology
          smul_tmulPairing (kummerMap K n hn a).toAdd (kummerMap K n hn b).toAdd) := by
  rw [galoisSymbol_degreeTwoEquiv_symm_symbol, explicitIso_kummerMap, explicitIso_kummerMap,
    tmulTopPairing_def, explicitAddEquiv_cup11]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Boundary
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Extension
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Divisibility
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.MaxDivisible
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Moore
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Kernel

/-!
# The norm-residue map at a place, on `K₂`

Let `R` be a Dedekind domain with fraction field `K` and let `v` be a height-one prime of `R` with
finite residue ring, so that the completion `K_v` is a nonarchimedean local field. Write `c_v` for
the map `K₂(K) → K₂(K_v)` induced by `K → K_v` and `h` for the full norm-residue map
`K₂(K_v) → μ(K_v)`, whose degree is the number `w_v` of roots of unity of `K_v`. This file studies
the composite

`h_v = h ∘ c_v : K₂(K) → μ(K_v)`,   `{a, b} ↦ (a, b)_v`,

and compares it with the tame symbol `∂_v : K₂(K) → k(v)ˣ`.

Completion does not change the residue field, and the tame boundary of `c_v(x)` is `∂_v x`
(`tameBoundary_map_algebraMap`). So the tame formula for a norm-residue map of the local field `K_v`
becomes a formula in `∂_v`: for `n ∉ v`, if `K_v` contains the `n`-th roots of unity, the
norm-residue map of degree `n` takes the value `ω(∂_v x) ^ (-(q - 1) / n)` on `c_v(x)`, where
`q = #(R ⧸ v)` and `ω` is the Teichmüller lift. The exponent is negative because `∂_v{u, π}` is the
residue of `u`, for a unit `u` and an element `π` of order one.

The kernel of `h_v` consists of the classes that become divisible in `K₂(K_v)`. On classes of finite
order prime to the residue characteristic, `c_v(x) = 0`, `h_v(x) = 1` and `∂_v x = 1` are
equivalent. If `K` has characteristic `p`, then `c_v(x) = 0` and `h_v(x) = 1` are equivalent on all
classes of finite order. In general, a class of finite order with `∂_v x = 1` has an image in
`K₂(K_v)` whose order is a power of the residue characteristic.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.normResidueHomAdicCompletion K v`: the homomorphism `h_v`.

## Main results

All names are in the namespace `IsDedekindDomain.HeightOneSpectrum`.

* `tameBoundary_map_algebraMap`: the tame boundary of `c_v(x)` is `∂_v x`.
* `normResidueHomAdicCompletion_symbol`: the value of `h_v` on a symbol.
* `normResidueHomAdicCompletion_eq_zero_iff`: `h_v(x) = 1` exactly when `c_v(x)` is divisible.
* `coe_normResidueHom_map_algebraMap_eq_zpow_neg`, `normResidueHom_map_algebraMap_eq_zero_iff`: the
  tame formula and the resulting triviality criterion.
* `map_algebraMap_eq_zero_iff_tameSymbolHom_eq_zero`,
  `map_algebraMap_eq_zero_iff_normResidueHomAdicCompletion_eq_zero`: `∂_v` and `h_v` detect whether
  a class killed by some `m ∉ v` vanishes in `K₂(K_v)`.
* `map_algebraMap_eq_zero_iff_normResidueHomAdicCompletion_eq_zero_of_charP`: in characteristic `p`,
  `h_v` detects whether a class of finite order vanishes in `K₂(K_v)`.
* `exists_ringChar_pow_nsmul_map_algebraMap_eq_zero`: the kernel of `∂_v` on classes of finite
  order.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Theorem 6.2.4 and Lemma 6.3,
  and Chapter V, 6.8.2. The tame symbol of Lemma III.6.3 is the inverse of the one used here.
-/

public section

noncomputable section

open IsLocalRing TauCeti TauCeti.SymbolGroup ValuativeRel

open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

section Tame

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- **The tame symbol at `v` factors through the completion**: a class of `K₂(K)` which vanishes in
`K₂(K_v)` has trivial tame symbol at `v`. -/
theorem tameSymbolHom_eq_zero_of_map_algebraMap_eq_zero {x : SymbolGroup K}
    (hx : SymbolGroup.map (algebraMap K (v.adicCompletion K)) x = 0) :
    (v.valuation K).tameSymbolHom x = 0 := by
  have h := (v.valuation K).tameSymbolHom_map_algebraMap_of_ord_eq
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
    (fun r ↦ by rw [Valuation.ord_def, Valuation.ord_def, valuedAdicCompletion_algebraMap]) x
  rwa [hx, map_zero, MonoidHom.toAdditive_apply_apply, eq_comm, ofMul_eq_zero,
    (Units.map_injective (RingHom.injective _)).eq_iff' (map_one _), toMul_eq_one] at h

variable [Finite (R ⧸ v.asIdeal)]

variable (K) in
/-- The normalized valuation of the local field `K_v` is its adic valuation. -/
theorem discreteNormalization_valuation_adicCompletion :
    (ValuativeRel.valuation (v.adicCompletion K)).discreteNormalization = Valued.v :=
  Valuation.eq_of_isEquiv_of_surjective (Valuation.discreteNormalization_surjective _)
    (v.valuedAdicCompletion_surjective K)
    ((Valuation.isEquiv_discreteNormalization _).trans (ValuativeRel.isEquiv _ _))

/-- **The tame boundary after completion.** The tame boundary in `K_v` of the image of `x ∈ K₂(K)`
is the tame symbol of `x` at `v`, read in the residue field of `K_v`. -/
@[simp]
theorem tameBoundary_map_algebraMap (x : SymbolGroup K) :
    tameBoundary (v.adicCompletion K) (SymbolGroup.map (algebraMap K (v.adicCompletion K)) x) =
      (Units.map (v.residueFieldValuationEquivAdicCompletion K : _ →* _)).toAdditive
        ((v.valuation K).tameSymbolHom x) := by
  have h (r : K) : (ValuativeRel.valuation (v.adicCompletion K)).discreteNormalization
      (algebraMap K (v.adicCompletion K) r) = v.valuation K r := by
    rw [discreteNormalization_valuation_adicCompletion, valuedAdicCompletion_algebraMap]
  have : (v.valuation K).HasExtension
      (ValuativeRel.valuation (v.adicCompletion K)).discreteNormalization :=
    ⟨.of_eq (Valuation.ext fun r ↦ (h r).symm)⟩
  rw [tameBoundary_def, AddMonoidHom.comp_apply,
    (v.valuation K).tameSymbolHom_map_algebraMap_of_ord_eq _
      (fun r ↦ by rw [Valuation.ord_def, Valuation.ord_def, h])]
  generalize (v.valuation K).tameSymbolHom x = y
  refine congrArg Additive.ofMul (Units.ext ?_)
  obtain ⟨a, ha⟩ := residue_surjective y.toMul.val
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Units.coe_map, MonoidHom.coe_ofClass,
    ← ha, ResidueField.algebraMap_residue, Valuation.residueFieldDiscreteNormalizationEquiv_residue,
    residueFieldValuationEquivAdicCompletion_residue]
  refine congrArg _ (Subtype.ext ?_)
  rw [Valuation.coe_integerEquivDiscreteNormalization_symm]
  exact Valuation.HasExtension.val_algebraMap a

/-- A class of `K₂(K)` has trivial tame boundary in `K_v` exactly when its tame symbol at `v` is
trivial. -/
theorem map_algebraMap_mem_tameKernel_iff {x : SymbolGroup K} :
    SymbolGroup.map (algebraMap K (v.adicCompletion K)) x ∈ tameKernel (v.adicCompletion K) ↔
      (v.valuation K).tameSymbolHom x = 0 := by
  rw [mem_tameKernel_iff, tameBoundary_map_algebraMap, MonoidHom.toAdditive_apply_apply,
    ofMul_eq_zero, map_eq_one_iff _ (Units.map_injective (RingEquiv.injective _)), toMul_eq_one]

/-- **Completion and torsion prime to the residue characteristic, by the tame symbol.** If `m ∉ v`
and `m • x = 0`, then `x ∈ K₂(K)` vanishes in `K₂(K_v)` exactly when its tame symbol at `v` is
trivial. -/
theorem map_algebraMap_eq_zero_iff_tameSymbolHom_eq_zero {m : ℕ} (hm : (m : R) ∉ v.asIdeal)
    {x : SymbolGroup K} (hmx : m • x = 0) :
    SymbolGroup.map (algebraMap K (v.adicCompletion K)) x = 0 ↔
      (v.valuation K).tameSymbolHom x = 0 := by
  rw [← map_algebraMap_mem_tameKernel_iff, mem_tameKernel_iff,
    tameBoundary_eq_zero_iff_of_nsmul_eq_zero (m := m)
      (by rwa [Ne, natCast_residueField_adicCompletion_eq_zero_iff])
      (by rw [← map_nsmul, hmx, map_zero])]

/-- If `2 ∉ v` and `u` is a unit at `v`, the class `{u, -1}` of `K₂(K)` vanishes in `K₂(K_v)`. -/
theorem map_algebraMap_symbol_neg_one_eq_zero (h2 : (2 : R) ∉ v.asIdeal) {u : Kˣ}
    (hu : v.valuation K (u : K) = 1) :
    SymbolGroup.map (algebraMap K (v.adicCompletion K)) (symbol u (-1)) = 0 := by
  refine (v.map_algebraMap_eq_zero_iff_tameSymbolHom_eq_zero (m := 2) (by exact_mod_cast h2)
    (two_nsmul_symbol_neg_one u)).2 ?_
  exact (v.valuation K).tameSymbolHom_symbol_coe_coe
    ⟨u, (Valuation.mem_unitGroup_iff ..).2 hu⟩ ⟨-1, ValuationSubring.neg_one_mem_unitGroup _⟩

/-- If `x ∈ K₂(K)` has finite order and trivial tame symbol at `v`, its image in `K₂(K_v)` is killed
by a power of the residue characteristic. -/
theorem exists_ringChar_pow_nsmul_map_algebraMap_eq_zero {x : SymbolGroup K}
    (hx : IsOfFinAddOrder x) (hv : (v.valuation K).tameSymbolHom x = 0) :
    ∃ k : ℕ, ringChar (R ⧸ v.asIdeal) ^ k •
      SymbolGroup.map (algebraMap K (v.adicCompletion K)) x = 0 := by
  have : CharP 𝓀[v.adicCompletion K] (ringChar (R ⧸ v.asIdeal)) :=
    charP_of_injective_ringHom (f := (v.residueFieldEquivAdicCompletion (K := K)).toRingHom)
      (RingEquiv.injective _) _
  rw [← ringChar.eq 𝓀[v.adicCompletion K] (ringChar (R ⧸ v.asIdeal))]
  exact exists_ringChar_pow_nsmul_eq_zero_of_mem_tameKernel
    (v.map_algebraMap_mem_tameKernel_iff.2 hv)
    ((SymbolGroup.map (algebraMap K (v.adicCompletion K))).toAddMonoidHom.isOfFinAddOrder hx)

end Tame

section NormResidue

variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
  [Finite (R ⧸ v.asIdeal)]

variable (K) in
/-- **The norm-residue map at `v`**: the homomorphism `h_v : K₂(K) → μ(K_v)` which sends a class to
the image of its completion in `K₂(K_v)` under the full norm-residue map of the local field
`K_v`. -/
def normResidueHomAdicCompletion : SymbolGroup K →+
    Additive (rootsOfUnity (Nat.card (CommGroup.torsion (v.adicCompletion K)ˣ))
      (v.adicCompletion K)) :=
  (normResidueHom (v.adicCompletion K) _).comp
    (SymbolGroup.map (algebraMap K (v.adicCompletion K))).toAddMonoidHom

/-- The norm-residue map at `v` is completion followed by the full norm-residue map of `K_v`. -/
theorem normResidueHomAdicCompletion_apply (x : SymbolGroup K) :
    v.normResidueHomAdicCompletion K x =
      normResidueHom (v.adicCompletion K) _
        (SymbolGroup.map (algebraMap K (v.adicCompletion K)) x) :=
  (rfl)

/-- The norm-residue map at `v` sends `{a, b}` to the norm-residue symbol of `a` and `b` in `K_v`
whose degree is the number of roots of unity of `K_v`. -/
@[simp]
theorem normResidueHomAdicCompletion_symbol (a b : Kˣ) :
    v.normResidueHomAdicCompletion K (symbol a b) =
      .ofMul (normResidueSymbol (v.adicCompletion K) _
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a)
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) b)) := by
  rw [normResidueHomAdicCompletion_apply, map_symbol, normResidueHom_symbol,
    RingHom.toMonoidHom_eq_coe]

/-- The norm-residue map at `v` is trivial on exactly the classes that become divisible in
`K₂(K_v)`. -/
theorem normResidueHomAdicCompletion_eq_zero_iff {x : SymbolGroup K} :
    v.normResidueHomAdicCompletion K x = 0 ↔
      SymbolGroup.map (algebraMap K (v.adicCompletion K)) x ∈
        AddCommGroup.maxDivisible (SymbolGroup (v.adicCompletion K)) := by
  rw [maxDivisible_eq_normResidueKernel, mem_normResidueKernel_iff,
    normResidueHomAdicCompletion_apply]

/-- **The norm-residue map at `v` determines the tame symbol at `v`.** Let `p` be the residue
characteristic of `K_v`, let `p ^ a` be the number of roots of unity of `p`-power order in `K_v` and
let `ω` be the Teichmüller lift. Then `h_v(x) ^ (p ^ a) = ω(∂_v x)⁻¹`. -/
theorem coe_normResidueHomAdicCompletion_pow_natCard_pPowerRootsOfUnity (x : SymbolGroup K) :
    ((v.normResidueHomAdicCompletion K x).toMul : (v.adicCompletion K)ˣ) ^
        Nat.card (pPowerRootsOfUnity (ringChar 𝓀[v.adicCompletion K]) (v.adicCompletion K)) =
      (Units.map (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K) : _ →* _)
        (teichmuller 𝒪[v.adicCompletion K]
          (Units.map (v.residueFieldValuationEquivAdicCompletion K : _ →* _)
            ((v.valuation K).tameSymbolHom x).toMul)))⁻¹ := by
  rw [normResidueHomAdicCompletion_apply, coe_normResidueHom_pow_natCard_pPowerRootsOfUnity,
    tameBoundary_map_algebraMap, MonoidHom.toAdditive_apply_apply, toMul_ofMul]

/-- A class with trivial norm-residue symbol at `v` has trivial tame symbol at `v`. -/
theorem tameSymbolHom_eq_zero_of_normResidueHomAdicCompletion_eq_zero {x : SymbolGroup K}
    (hx : v.normResidueHomAdicCompletion K x = 0) : (v.valuation K).tameSymbolHom x = 0 :=
  v.map_algebraMap_mem_tameKernel_iff.1
    (normResidueKernel_le_tameKernel _ (mem_normResidueKernel_iff.2 hx))

/-- **The tame formula after completion.** Let `n ∉ v` and let `K_v` contain the `n`-th roots of
unity. With `q = #(R ⧸ v)` and `ω` the Teichmüller lift, the norm-residue map of degree `n` of `K_v`
takes the value `ω(∂_v x) ^ (-(q - 1) / n)` on the completion of `x ∈ K₂(K)`. -/
theorem coe_normResidueHom_map_algebraMap_eq_zpow_neg {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity (v.adicCompletion K) n] (hn : (n : R) ∉ v.asIdeal)
    (x : SymbolGroup K) :
    ((normResidueHom (v.adicCompletion K) n
        (SymbolGroup.map (algebraMap K (v.adicCompletion K)) x)).toMul : (v.adicCompletion K)ˣ) =
      Units.map (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K) : _ →* _)
        (teichmuller 𝒪[v.adicCompletion K]
          (Units.map (v.residueFieldValuationEquivAdicCompletion K : _ →* _)
            ((v.valuation K).tameSymbolHom x).toMul)) ^
        (-(((Ideal.absNorm v.asIdeal - 1) / n : ℕ) : ℤ)) := by
  rw [coe_normResidueHom_eq_zpow_neg (mt v.ringChar_residueField_adicCompletion_dvd_iff.1 hn),
    tameBoundary_map_algebraMap, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    natCard_residueField_adicCompletion_eq_absNorm]

/-- For `n ∉ v`, the norm-residue map of degree `n` of `K_v` is trivial on the completion of
`x ∈ K₂(K)` exactly when the `(q - 1) / n`-th power of the tame symbol of `x` at `v` is trivial,
where `q = #(R ⧸ v)`. -/
theorem normResidueHom_map_algebraMap_eq_zero_iff {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity (v.adicCompletion K) n] (hn : (n : R) ∉ v.asIdeal)
    {x : SymbolGroup K} :
    normResidueHom (v.adicCompletion K) n
        (SymbolGroup.map (algebraMap K (v.adicCompletion K)) x) = 0 ↔
      ((Ideal.absNorm v.asIdeal - 1) / n) • (v.valuation K).tameSymbolHom x = 0 := by
  rw [normResidueHom_eq_zero_iff_nsmul_tameBoundary_eq_zero
      (mt v.ringChar_residueField_adicCompletion_dvd_iff.1 hn),
    natCard_residueField_adicCompletion_eq_absNorm, ← map_nsmul, ← map_nsmul, ← mem_tameKernel_iff,
    map_algebraMap_mem_tameKernel_iff, map_nsmul]

/-- **Completion and torsion prime to the residue characteristic.** If `m ∉ v` and `m • x = 0`, then
`x ∈ K₂(K)` vanishes in `K₂(K_v)` exactly when its norm-residue symbol at `v` is trivial. -/
theorem map_algebraMap_eq_zero_iff_normResidueHomAdicCompletion_eq_zero {m : ℕ}
    (hm : (m : R) ∉ v.asIdeal) {x : SymbolGroup K} (hmx : m • x = 0) :
    SymbolGroup.map (algebraMap K (v.adicCompletion K)) x = 0 ↔
      v.normResidueHomAdicCompletion K x = 0 :=
  (normResidueHom_eq_zero_iff_of_nsmul_eq_zero (m := m)
    (by rwa [Ne, natCast_residueField_adicCompletion_eq_zero_iff])
    (by rw [← map_nsmul, hmx, map_zero])).symm

/-- **Completion and torsion in characteristic `p`.** If `K` has characteristic `p`, a class of
finite order in `K₂(K)` vanishes in `K₂(K_v)` exactly when its norm-residue symbol at `v` is
trivial. -/
theorem map_algebraMap_eq_zero_iff_normResidueHomAdicCompletion_eq_zero_of_charP (p : ℕ)
    [Fact p.Prime] [CharP K p] {x : SymbolGroup K} (hx : IsOfFinAddOrder x) :
    SymbolGroup.map (algebraMap K (v.adicCompletion K)) x = 0 ↔
      v.normResidueHomAdicCompletion K x = 0 :=
  have : CharP (v.adicCompletion K) p :=
    charP_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective p
  (normResidueHom_eq_zero_iff_of_isOfFinAddOrder_of_charP _ p
    ((SymbolGroup.map (algebraMap K (v.adicCompletion K))).toAddMonoidHom.isOfFinAddOrder hx)).symm

end NormResidue

end IsDedekindDomain.HeightOneSpectrum

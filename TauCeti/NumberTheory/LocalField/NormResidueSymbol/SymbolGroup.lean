/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Basic
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
public import TauCeti.RingTheory.MilnorK.SteinbergPairing
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.RootsOfUnity.Torsion
import TauCeti.FieldTheory.MilnorK.AlgebraicIndependent
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Functoriality
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Nondegeneracy
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.MilnorK.Grading

/-!
# The norm-residue map on `K₂` of a local field

Let `K` be a nonarchimedean local field containing the `n`-th roots of unity. The degree-`n`
norm-residue symbol `(a, b)_{K, n} = normResidueSymbol K n a b` is bimultiplicative and satisfies
the Steinberg relation, so it descends along the Matsumoto presentation `SymbolGroup K` of `K₂(K)`
to the **norm-residue map**

`SymbolGroup.normResidueHom K n : K₂(K) → μ_n(K)`, `{a, b} ↦ (a, b)_{K, n}`,

written additively on `K₂(K)` and multiplicatively on roots of unity. No primitive root of unity
is chosen. For `n ∣ m`, the degree-`n` map is the degree-`m` map followed by `μ_m(K) → μ_n(K)`,
`η ↦ η ^ (m / n)`.

Every degree-`n` map is onto, because for a generator `ζ` of the finite group `μ(K)` of all roots
of unity of `K` the symbol `b ↦ (ζ, b)_{K, n}` already is
(`IsPrimitiveRoot.normResidueSymbol_surjective`).

For the order `w = #μ(K)` of `μ(K) = μ_w(K)`, the map `h_K = normResidueHom K w` is the full
norm-residue map `K₂(K) → μ(K)`, through which every degree-`n` map factors. Its kernel is the
**norm-residue kernel** `U(K)`, which contains `w • K₂(K)`. The exact sequence
`0 → U(K) → K₂(K) → μ(K) → 0` splits: for a generator `ζ` of `μ(K)` and `x` with
`(ζ, x)_{K, w} = ζ`, the map `η ↦ {η, x}` is a section of `h_K`. As `K` is uncountable, so is
`K₂(K)` (`TauCeti.MilnorK.uncountable_degree`), and hence so is its finite-index subgroup `U(K)`.

## Main definitions

* `TauCeti.SymbolGroup.normResidueHom K n`: the norm-residue map `K₂(K) → μ_n(K)`.
* `TauCeti.SymbolGroup.normResidueKernel K`: the kernel `U(K)` of the full norm-residue map.

## Main results

* `TauCeti.isSteinbergPairing_normResidueSymbol`: the norm-residue symbol is a Steinberg pairing.
* `TauCeti.SymbolGroup.normResidueHom_symbol`: `normResidueHom K n {a, b} = (a, b)_{K, n}`.
* `TauCeti.SymbolGroup.rootsOfUnityPowOfDvd_normResidueHom`: the exponent change for `n ∣ m`.
* `TauCeti.SymbolGroup.normResidueHom_surjective`: the norm-residue map is onto `μ_n(K)`.
* `TauCeti.SymbolGroup.exact_subtype_normResidueHom`: the sequence
  `0 → U(K) → K₂(K) → μ(K) → 0` is exact at `K₂(K)`.
* `TauCeti.SymbolGroup.nsmul_mem_normResidueKernel`,
  `TauCeti.SymbolGroup.normResidueKernel_le_ker_normResidueHom`,
  `TauCeti.SymbolGroup.normResidueKernel_eq_top_iff`: `w • K₂(K) ≤ U(K)`, `U(K)` lies in the
  kernel of the norm-residue map of every degree, and `U(K) = K₂(K)` exactly when `w = 1`.
* `TauCeti.SymbolGroup.exists_normResidueHom_comp_eq_id`: the section `η ↦ {η, x}` of the full
  norm-residue map.
* `TauCeti.SymbolGroup.uncountable_normResidueKernel`: `U(K)` is uncountable, being of finite index
  in the uncountable group `K₂(K)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Example 6.2.3 and
  Theorem 6.2.4 with its proof, pp. 233–234.
* I. B. Fesenko and S. V. Vostokov, *Local Fields and Their Extensions*, 2nd ed., AMS Translations
  of Mathematical Monographs 121 (2002), Chapter IV, §5.
-/

public section

noncomputable section

namespace TauCeti

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- The degree-`n` norm-residue symbol, written additively in `μ_n(K)`, is a Steinberg pairing: it
is bimultiplicative and `(a, b)_{K, n} = 1` when `a + b = 1`. -/
theorem isSteinbergPairing_normResidueSymbol :
    IsSteinbergPairing fun a b : Kˣ ↦ Additive.ofMul (normResidueSymbol K n a b) where
  map_mul_left a₁ a₂ b := by rw [normResidueSymbol_mul_left, ofMul_mul]
  map_mul_right a b₁ b₂ := by rw [normResidueSymbol_mul_right, ofMul_mul]
  map_one_left b := by rw [normResidueSymbol_one_left, ofMul_one]
  map_one_right a := by rw [normResidueSymbol_one_right, ofMul_one]
  map_add_eq_one _ _ h := by rw [normResidueSymbol_eq_one_of_add_eq_one h, ofMul_one]

namespace SymbolGroup

variable (K n) in
/-- The **norm-residue map** `K₂(K) → μ_n(K)` of a nonarchimedean local field `K` containing the
`n`-th roots of unity: the descent `{a, b} ↦ (a, b)_{K, n}` of the norm-residue symbol along the
Matsumoto presentation `SymbolGroup K` of `K₂(K)`. -/
def normResidueHom : SymbolGroup K →+ Additive (rootsOfUnity n K) :=
  (lift _ isSteinbergPairing_normResidueSymbol).toAddMonoidHom

/-- The norm-residue map sends the symbol `{a, b}` to the norm-residue symbol `(a, b)_{K, n}`. -/
@[simp]
theorem normResidueHom_symbol (a b : Kˣ) :
    normResidueHom K n (symbol a b) = .ofMul (normResidueSymbol K n a b) := by
  rw [normResidueHom, LinearMap.toAddMonoidHom_coe, lift_symbol]

/-- **Exponent change.** For `n ∣ m`, the degree-`n` norm-residue map is the degree-`m` one
followed by the power map `μ_m(K) → μ_n(K)`, `η ↦ η ^ (m / n)`. -/
theorem rootsOfUnityPowOfDvd_normResidueHom {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity K m]
    (h : n ∣ m) (x : SymbolGroup K) :
    rootsOfUnityPowOfDvd h (normResidueHom K m x).toMul = (normResidueHom K n x).toMul := by
  induction x using SymbolGroup.induction_on with
  | symbol a b => simp [rootsOfUnityPowOfDvd_normResidueSymbol]
  | add x y hx hy => simp [hx, hy]

/-- **The norm-residue map is onto** `μ_n(K)`. -/
theorem normResidueHom_surjective : Function.Surjective (normResidueHom K n) := by
  obtain ⟨ζ, hζ⟩ :=
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Nat.card (CommGroup.torsion Kˣ))
  intro η
  obtain ⟨b, hb⟩ := (hζ.isUnit_unit (NeZero.ne _)).normResidueSymbol_surjective η.toMul
  exact ⟨symbol _ b, by rw [normResidueHom_symbol, hb, ofMul_toMul]⟩

variable (K) in
/-- The **norm-residue kernel** `U(K)`: the kernel of the full norm-residue map `K₂(K) → μ(K)`,
whose degree is the number `w = #μ(K)` of roots of unity of `K`. -/
def normResidueKernel : AddSubgroup (SymbolGroup K) :=
  (normResidueHom K (Nat.card (CommGroup.torsion Kˣ))).ker

/-- A class lies in the norm-residue kernel exactly when the full norm-residue map kills it. -/
@[simp]
theorem mem_normResidueKernel_iff {x : SymbolGroup K} :
    x ∈ normResidueKernel K ↔ normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) x = 0 :=
  AddMonoidHom.mem_ker

/-- The norm-residue kernel is the kernel of the full norm-residue map `K₂(K) → μ(K)`. -/
theorem normResidueKernel_def :
    normResidueKernel K = (normResidueHom K (Nat.card (CommGroup.torsion Kˣ))).ker :=
  (rfl)

/-- **The norm-residue sequence** `0 → U(K) → K₂(K) → μ(K) → 0` is exact at `K₂(K)`. It is exact at
`U(K)` since the inclusion is injective, and at `μ(K)` by `normResidueHom_surjective`. -/
theorem exact_subtype_normResidueHom :
    Function.Exact (normResidueKernel K).subtype
      (normResidueHom K (Nat.card (CommGroup.torsion Kˣ))) :=
  AddMonoidHom.exact_iff.2 (AddSubgroup.range_subtype _).symm

/-- The norm-residue kernel contains `w • K₂(K)`, for the number `w = #μ(K)` of roots of unity. -/
theorem nsmul_mem_normResidueKernel (x : SymbolGroup K) :
    Nat.card (CommGroup.torsion Kˣ) • x ∈ normResidueKernel K := by
  rw [mem_normResidueKernel_iff, map_nsmul, ← toMul_eq_one, toMul_nsmul]
  exact rootsOfUnity.pow_eq_one _

/-- The norm-residue kernel lies in the kernel of the norm-residue map of every degree `n`, since
that map factors through the full one. -/
theorem normResidueKernel_le_ker_normResidueHom :
    normResidueKernel K ≤ (normResidueHom K n).ker := fun x hx ↦ by
  rw [mem_normResidueKernel_iff] at hx
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have h := rootsOfUnityPowOfDvd_normResidueHom hζ.dvd_natCard_torsion_units x
  rw [hx, toMul_zero, map_one, eq_comm, toMul_eq_one] at h
  exact h

/-- The norm-residue kernel is all of `K₂(K)` exactly when `K` has no roots of unity besides `1`. -/
theorem normResidueKernel_eq_top_iff :
    normResidueKernel K = ⊤ ↔ Nat.card (CommGroup.torsion Kˣ) = 1 := by
  rw [← HasEnoughRootsOfUnity.natCard_rootsOfUnity K (Nat.card (CommGroup.torsion Kˣ)),
    Nat.card_eq_one_iff_unique, eq_top_iff]
  refine ⟨fun h ↦ ⟨⟨fun η η' ↦ ?_⟩, inferInstance⟩, fun h x _ ↦ ?_⟩
  · -- Every root of unity is the image of a class in `U(K) = K₂(K)`, hence trivial.
    suffices h1 : ∀ η : rootsOfUnity (Nat.card (CommGroup.torsion Kˣ)) K, η = 1 by
      rw [h1 η, h1 η']
    intro η
    obtain ⟨x, hx⟩ := normResidueHom_surjective (.ofMul η)
    rw [← ofMul_eq_zero, ← hx, ← mem_normResidueKernel_iff]
    exact h (AddSubgroup.mem_top x)
  · exact mem_normResidueKernel_iff.2 (Additive.toMul.injective (h.1.elim _ _))

/-- **The full norm-residue map splits.** There is `x ∈ Kˣ` with `(η, x)_{K, w} = η` for every root
of unity `η` of `K`, so that `η ↦ {η, x}` is a section of the norm-residue map `K₂(K) → μ(K)`. -/
theorem exists_normResidueHom_comp_eq_id :
    ∃ (x : Kˣ) (s : Additive (rootsOfUnity (Nat.card (CommGroup.torsion Kˣ)) K) →+ SymbolGroup K),
      (normResidueHom K _).comp s = .id _ ∧ ∀ η, s (.ofMul η) = symbol (η : Kˣ) x := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Kˣ, IsPrimitiveRoot ζ (Nat.card (CommGroup.torsion Kˣ)) :=
    have ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Nat.card (CommGroup.torsion Kˣ))
    ⟨_, hζ.isUnit_unit (NeZero.ne _)⟩
  -- Choose `x` with `(ζ, x) = ζ`; since `ζ` generates `μ(K)`, then `(η, x) = η` for all `η`.
  obtain ⟨x, hx⟩ := hζ.normResidueSymbol_surjective ⟨_, (mem_rootsOfUnity _ _).2 hζ.pow_eq_one⟩
  have hxη (η : rootsOfUnity (Nat.card (CommGroup.torsion Kˣ)) K) :
      normResidueSymbol K _ (η : Kˣ) x = η := by
    have hη : (η : Kˣ) ∈ Subgroup.zpowers ζ := by
      rw [hζ.zpowers_eq]
      exact η.property
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hη
    rw [← hj, normResidueSymbol_zpow_left, hx]
    exact Subtype.ext (by simpa using hj)
  refine ⟨x, .mk' (fun η ↦ symbol (η.toMul : Kˣ) x) fun η η' ↦ ?_, ?_, fun η ↦ by simp⟩
  · rw [toMul_add, Subgroup.coe_mul, symbol_mul_left]
  · ext η
    simp [hxη]

/-- **The norm-residue kernel is uncountable.** The group `K₂(K)` is uncountable, because `K` is
(`TauCeti.MilnorK.uncountable_degree`), and `U(K)` has finite index in it, the quotient embedding
into the finite group `μ(K)`. -/
theorem uncountable_normResidueKernel : Uncountable (normResidueKernel K) := by
  have : Uncountable (SymbolGroup K) :=
    (MilnorK.degreeTwoEquiv K).toEquiv.uncountable_iff.1 (MilnorK.uncountable_degree two_ne_zero)
  have : Finite (SymbolGroup K ⧸ normResidueKernel K) :=
    .of_injective _ (QuotientAddGroup.kerLift_injective
      (normResidueHom K (Nat.card (CommGroup.torsion Kˣ))))
  by_contra h
  have : Countable (normResidueKernel K) := not_uncountable_iff.1 h
  exact not_countable (α := SymbolGroup K)
    (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
      (s := normResidueKernel K)).injective.countable

end SymbolGroup

end TauCeti

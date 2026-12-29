/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.Lie.Chevalley.Basic
public import TauCeti.Algebra.Module.Rat
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.BaseEquiv
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne
public import TauCeti.RingTheory.DividedPowers.Associative

import TauCeti.Algebra.Lie.Chevalley.Lift
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ClassicalRelations
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators

/-!
# The classical enveloping algebra maps onto the integral form at `v = 1`

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of the quantized enveloping algebra of a
Cartan datum `D` with lattices `X` and `Y`, and let `R` be a commutative `A`-algebra in which
`v = 1`. The target of the maps in this file is `IntegralFormAtOne D R`, the quotient of
`U_R = R ⊗_A U_A` by the relations `K_y = 1` for all `y ∈ Y`. In `U_R` itself the `K_y` are central
with `K_y² = 1`, but they need not be `1`. Write `Eᵢ^(n)`, `Fᵢ^(n)` and `[K_y; c choose n]` for the
images in the quotient of these elements of `U_A`, and `H_y = [K_y; 0 choose 1]`.

Suppose that `R` contains `ℚ`, that `Y` is finitely generated, and that `D` is identified with a
finite root datum `P` with base `b`; a datum of finite type has such an identification. Let `𝔤` be
the Chevalley Lie algebra of `P` over `ℚ`, for any table of Chevalley constants. Its Cartan
subalgebra is `ℚ ⊗ Y`, so it is reductive, and in general not semisimple. This file constructs the
homomorphism `𝔤 → IntegralFormAtOne D R` which sends the Cartan vector of `y` to `H_y` and the root
vectors of `αᵢ` and `-αᵢ` to `Eᵢ` and `Fᵢ`, and extends it to the enveloping algebra. The divided
powers of these root vectors go to `Eᵢ^(n)` and `Fᵢ^(n)`, and the binomial coefficients of the
Cartan vectors to the `[K_y; 0 choose n]`. The `R`-linear extension
`R ⊗ U(𝔤) → IntegralFormAtOne D R` is surjective.

It is not proved here that this extension is injective. The usual proof compares the
Poincaré--Birkhoff--Witt basis of `U(𝔤)` with bases of the positive and negative parts of `U_A` of
Poincaré--Birkhoff--Witt type.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne.chevalleyHom`: the homomorphism from `𝔤`.
* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne.envelopingHom`: its extension to `U(𝔤)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne.envelopingBaseChangeHom`: the `R`-linear
  extension to `R ⊗ U(𝔤)`.

## Main results

* `IntegralFormAtOne.mk_specializedToralBinomial_eq_ringChoose`: `[K_y; c choose n]` is the
  binomial coefficient `binom(H_y + c, n)`.
* `IntegralFormAtOne.adjoin_eq_top`: the `Eᵢ`, `Fᵢ` and `H_y` generate the quotient.
* `IntegralFormAtOne.envelopingHom_dividedPower_root`,
  `IntegralFormAtOne.envelopingHom_dividedPower_root_reflectionPerm`,
  `IntegralFormAtOne.envelopingHom_ringChoose_cartan`: the values on divided powers and binomials.
* `IntegralFormAtOne.map_envelopingHom`: the homomorphisms are compatible with a change of `R`.
* `IntegralFormAtOne.envelopingBaseChangeHom_surjective`: surjectivity.

## References

* G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*, J. Amer. Math. Soc. 3 (1990), 257--296, §6.7, for the simply laced, simply connected
  case.
-/

public section

open LaurentPolynomial RootPairing TauCeti.Associative
open scoped Matrix TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] [Algebra ℚ R]

/-! ### The quotient over a ring containing `ℚ` -/

/-- `Eᵢ^(n) = Eᵢⁿ / n!`, when `v = 1` in `R` and `R` contains `ℚ`. -/
theorem dividedE_eq_dividedPower (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (n : ℕ) :
    dividedE D R i n = dividedPower n (dividedE D R i 1) := by
  rw [dividedPower_def, ← factorial_smul_dividedE hR, inv_natCast_smul_nsmul n.factorial_ne_zero]

/-- `Fᵢ^(n) = Fᵢⁿ / n!`, when `v = 1` in `R` and `R` contains `ℚ`. -/
theorem dividedF_eq_dividedPower (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) (n : ℕ) :
    dividedF D R i n = dividedPower n (dividedF D R i 1) := by
  rw [dividedPower_def, ← factorial_smul_dividedF hR, inv_natCast_smul_nsmul n.factorial_ne_zero]

/-- `[K_y; c choose n] = binom(H_y + c, n)`, when `v = 1` in `R` and `R` contains `ℚ`. -/
theorem mk_specializedToralBinomial_eq_ringChoose (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (y : Y)
    (c : ℤ) (n : ℕ) :
    mk D R (specializedToralBinomial D R y c n) = Ring.choose (toralH D R y + c) n := by
  rw [← inv_natCast_smul_nsmul n.factorial_ne_zero (mk D R _),
    ← inv_natCast_smul_nsmul n.factorial_ne_zero (Ring.choose _ n),
    factorial_smul_mk_specializedToralBinomial hR, Polynomial.aeval_eq_smeval]
  congr 1
  exact Ring.descPochhammer_eq_factorial_smul_choose (toralH D R y + c) n

variable (D) in
/-- **Generators at `v = 1`.** If `v = 1` in `R` and `R` contains `ℚ`, then the `Eᵢ`, the `Fᵢ` and
the `H_y`, `y ∈ Y`, generate the quotient of `U_R` by the relations `K_y = 1`. -/
theorem adjoin_eq_top (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) :
    Algebra.adjoin R (Set.range (fun i => dividedE D R i 1) ∪
      Set.range (fun i => dividedF D R i 1) ∪ Set.range (toralH D R)) = ⊤ := by
  set S := Algebra.adjoin R (Set.range (fun i => dividedE D R i 1) ∪
    Set.range (fun i => dividedF D R i 1) ∪ Set.range (toralH D R))
  -- `S` is closed under division by nonzero integers.
  have hS {n : ℕ} (hn : n ≠ 0) {x : IntegralFormAtOne D R} (hx : n • x ∈ S) : x ∈ S := by
    simpa only [algebraMap_smul, inv_natCast_smul_nsmul hn] using
      S.smul_mem hx (algebraMap ℚ R (n : ℚ)⁻¹)
  have hE (i : ι) : dividedE D R i 1 ∈ S := Algebra.subset_adjoin (.inl (.inl ⟨i, rfl⟩))
  have hF (i : ι) : dividedF D R i 1 ∈ S := Algebra.subset_adjoin (.inl (.inr ⟨i, rfl⟩))
  have hH (y : Y) : toralH D R y ∈ S := Algebra.subset_adjoin (.inr ⟨y, rfl⟩)
  have h : specializedGenerators D R ⊆ S.comap (mk D R) := by
    refine (specializedGenerators_subset_iff D R).2 ⟨fun i n => ?_, fun i n => ?_, fun y c n => ?_⟩
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, ← dividedE_def]
      refine hS n.factorial_ne_zero ?_
      rw [factorial_smul_dividedE hR]
      exact S.pow_mem (hE i) n
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, ← dividedF_def]
      refine hS n.factorial_ne_zero ?_
      rw [factorial_smul_dividedF hR]
      exact S.pow_mem (hF i) n
    · rw [SetLike.mem_coe, Subalgebra.mem_comap]
      refine hS n.factorial_ne_zero ?_
      rw [factorial_smul_mk_specializedToralBinomial hR]
      have hy : toralH D R y + c ∈ S.restrictScalars ℤ :=
        S.add_mem (hH y) (by simpa using S.algebraMap_mem (c : R))
      rw [← Polynomial.aeval_subalgebra_coe (descPochhammer ℤ n) _ ⟨_, hy⟩]
      exact Subtype.property _
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨x, rfl⟩ := mk_surjective D R x
  have hx := adjoin_specializedGenerators_eq_top D R ▸ Algebra.mem_top (R := R) (x := x)
  exact Algebra.adjoin_le h hx

/-! ### The homomorphism from the classical Lie algebra -/

section Classical

variable [Module.Finite ℤ Y] {κ : Type*} [Finite κ] {P : RootDatum κ X Y} {b : P.Base}
  (σ : D.BaseEquiv b) (c : P.ChevalleyConstants) (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)

local notation "𝔤" => ℚ ⊗[ℤ] ChevalleyLieAlgebra c
local notation "ιU" => _root_.UniversalEnvelopingAlgebra.ι ℚ

omit [Module.Finite ℤ Y] [Finite κ] in
include hR in
private theorem isSerreSystem_toralHHom :
    IsSerreSystem ℚ b.cartanMatrixᵀ (fun i => (toralHHom D R).toIntLinearMap (P.coroot i))
      (fun i => dividedE D R (σ.toEquiv.symm i) 1)
      (fun i => dividedF D R (σ.toEquiv.symm i) 1) := by
  have h := ((isSerreSystem D hR).changeScalars (S := ℚ)).submatrix σ.toEquiv.symm.injective
  convert h using 1
  · ext i j
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    simp
  · ext i
    simp [simpleH_eq_toralH_coroot hR, σ.coroot_toEquiv_symm_apply]
  · simp only [Function.comp_def]
  · simp only [Function.comp_def]

/-- **The homomorphism from the classical Lie algebra to the integral form at `v = 1`**, for a
commutative ring `R` which contains `ℚ` and in which `v = 1`. The source is the Chevalley Lie
algebra over `ℚ` of a finite root datum with base identified with the Cartan datum `D`, whose
Cartan subalgebra is `ℚ ⊗ Y`; the lattice `Y` is assumed to be finitely generated and the table of
Chevalley constants is arbitrary. The target is the quotient of `U_R` by the relations `K_y = 1`,
`y ∈ Y`. The Cartan vector of `y` goes to `H_y`, and the root vectors of `αᵢ` and `-αᵢ` to `Eᵢ` and
`Fᵢ`. -/
noncomputable def chevalleyHom : 𝔤 →ₗ⁅ℚ⁆ IntegralFormAtOne D R :=
  let : DecidableEq b.support := Classical.decEq _
  b.chevalleyLift c (θ := (toralHHom D R).toIntLinearMap)
    (fun y z => by simpa using (commute_toralH_toralH (D := D) (R := R) y z).lie_eq)
    (isSerreSystem_toralHHom σ hR)
    (fun y i => by
      obtain ⟨i, rfl⟩ := σ.surjective i
      simpa [σ.toLinearMap_eq] using lie_toralH_dividedE hR y i 1)
    (fun y i => by
      obtain ⟨i, rfl⟩ := σ.surjective i
      simpa [σ.toLinearMap_eq] using lie_toralH_dividedF hR y i 1)

/-- The Cartan vector of `y` goes to `H_y`. -/
@[simp]
theorem chevalleyHom_cartan (y : Y) :
    chevalleyHom σ c hR (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) = toralH D R y := by
  let : DecidableEq b.support := Classical.decEq _
  exact (b.chevalleyLift_cartan ..).trans (by simp)

/-- The root vector of `αᵢ` goes to `Eᵢ`. -/
@[simp]
theorem chevalleyHom_root (i : ι) :
    chevalleyHom σ c hR (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)) = dividedE D R i 1 := by
  let : DecidableEq b.support := Classical.decEq _
  exact (b.chevalleyLift_root ..).trans (by simp)

/-- The root vector of `-αᵢ` goes to `Fᵢ`. -/
@[simp]
theorem chevalleyHom_root_reflectionPerm (i : ι) :
    chevalleyHom σ c hR (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) =
      dividedF D R i 1 := by
  let : DecidableEq b.support := Classical.decEq _
  exact (b.chevalleyLift_root_reflectionPerm ..).trans (by simp)

/-- **The homomorphism from the classical enveloping algebra to the integral form at `v = 1`**: the
extension of `chevalleyHom` to the enveloping algebra over `ℚ`. -/
noncomputable def envelopingHom :
    _root_.UniversalEnvelopingAlgebra ℚ 𝔤 →ₐ[ℚ] IntegralFormAtOne D R :=
  _root_.UniversalEnvelopingAlgebra.lift ℚ (chevalleyHom σ c hR)

/-- The value on the image of `x : 𝔤` in `U(𝔤)`. This is not a simp lemma, because
Mathlib's simp lemma `UniversalEnvelopingAlgebra.ι_apply` rewrites its left side. -/
theorem envelopingHom_ι (x : 𝔤) : envelopingHom σ c hR (ιU x) = chevalleyHom σ c hR x :=
  _root_.UniversalEnvelopingAlgebra.lift_ι_apply ..

/-- The `n`-th divided power of the root vector of `αᵢ` goes to `Eᵢ^(n)`. -/
theorem envelopingHom_dividedPower_root (i : ι) (n : ℕ) :
    envelopingHom σ c hR (dividedPower n (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)))) =
      dividedE D R i n := by
  rw [map_dividedPower, envelopingHom_ι, chevalleyHom_root, dividedE_eq_dividedPower hR i n]

/-- The `n`-th divided power of the root vector of `-αᵢ` goes to `Fᵢ^(n)`. -/
theorem envelopingHom_dividedPower_root_reflectionPerm (i : ι) (n : ℕ) :
    envelopingHom σ c hR (dividedPower n
      (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))))) =
        dividedF D R i n := by
  rw [map_dividedPower, envelopingHom_ι, chevalleyHom_root_reflectionPerm,
    dividedF_eq_dividedPower hR i n]

/-- The binomial coefficient `binom(H_y, n)` goes to `[K_y; 0 choose n]`. -/
theorem envelopingHom_ringChoose_cartan (y : Y) (n : ℕ) :
    envelopingHom σ c hR (Ring.choose (ιU (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y)) n) =
      mk D R (specializedToralBinomial D R y 0 n) := by
  rw [Ring.map_choose, envelopingHom_ι, chevalleyHom_cartan,
    mk_specializedToralBinomial_eq_ringChoose hR, Int.cast_zero, add_zero]

/-- **Change of the coefficient ring**: for an `R`-algebra `S`, the homomorphism to the integral
form at `v = 1` over `S` is the one over `R` followed by the map from `R` to `S`. -/
theorem map_envelopingHom (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra ℚ S] [Algebra R S]
    [IsScalarTower ℤ[T;T⁻¹] R S] (hS : algebraMap ℤ[T;T⁻¹] S (T 1) = 1)
    (x : _root_.UniversalEnvelopingAlgebra ℚ 𝔤) :
    map D R S (envelopingHom σ c hR x) = envelopingHom σ c hS x := by
  let g : IntegralFormAtOne D R →ₐ[ℚ] IntegralFormAtOne D S :=
    (map D R S).restrictScalars ℚ
  have hg (z : IntegralFormAtOne D R) : g z = map D R S z := by simp [g]
  suffices h : (g : IntegralFormAtOne D R →ₗ⁅ℚ⁆ _).comp (chevalleyHom σ c hR) =
      chevalleyHom σ c hS by
    have hU : g.comp (envelopingHom σ c hR) = envelopingHom σ c hS := by
      apply _root_.UniversalEnvelopingAlgebra.hom_ext ℚ (A := IntegralFormAtOne D S)
      refine LieHom.ext fun z => ?_
      simpa only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, envelopingHom_ι]
        using DFunLike.congr_fun h z
    simpa only [AlgHom.comp_apply, hg] using DFunLike.congr_fun hU x
  refine b.chevalley_hom_ext c (fun y => ?_) (fun i => ?_) fun i => ?_
  · simp [hg]
  · obtain ⟨i, rfl⟩ := σ.surjective i
    simp [hg]
  · obtain ⟨i, rfl⟩ := σ.surjective i
    simp [hg]

/-- The `R`-linear extension of `envelopingHom`. -/
noncomputable def envelopingBaseChangeHom :
    R ⊗[ℚ] _root_.UniversalEnvelopingAlgebra ℚ 𝔤 →ₐ[R] IntegralFormAtOne D R :=
  Algebra.TensorProduct.lift (Algebra.ofId R _) (envelopingHom σ c hR)
    fun r _ => Algebra.commute_algebraMap_left r _

@[simp]
theorem envelopingBaseChangeHom_tmul (r : R) (x : _root_.UniversalEnvelopingAlgebra ℚ 𝔤) :
    envelopingBaseChangeHom σ c hR (r ⊗ₜ x) = r • envelopingHom σ c hR x :=
  (Algebra.TensorProduct.lift_tmul ..).trans (Algebra.smul_def ..).symm

/-- **The classical enveloping algebra maps onto the integral form at `v = 1`**: if `R` contains `ℚ`
and `v = 1` in `R`, then `R ⊗ U(𝔤)` maps onto the quotient of `U_R` by the relations `K_y = 1`. -/
theorem envelopingBaseChangeHom_surjective :
    Function.Surjective (envelopingBaseChangeHom σ c hR) := by
  have h (x : 𝔤) : chevalleyHom σ c hR x ∈ (envelopingBaseChangeHom σ c hR).range :=
    ⟨1 ⊗ₜ ιU x, (envelopingBaseChangeHom_tmul ..).trans <| by rw [one_smul, envelopingHom_ι]⟩
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_eq_top D hR, Algebra.adjoin_le_iff]
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩)
  · simpa using h (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i))
  · simpa using h (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i)))
  · simpa using h (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y)

end Classical

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

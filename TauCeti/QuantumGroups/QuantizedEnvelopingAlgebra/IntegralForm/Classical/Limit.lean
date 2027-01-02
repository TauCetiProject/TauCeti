/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Presentation
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne.ClassicalMap

import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Rational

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
subalgebra is `ℚ ⊗ Y`, so it is reductive, and in general not semisimple. It is the Lie algebra
presented by the Chevalley and Serre relations on the rational realization of `D`
(`TauCeti.CartanDatum.BaseEquiv.presentedLieEquiv`). This file transports the homomorphism
`classicalHom` from the presented Lie algebra along this isomorphism. The result is the homomorphism
`𝔤 → IntegralFormAtOne D R` which sends the Cartan vector of `y` to `H_y` and the root vectors of
`αᵢ` and `-αᵢ` to `Eᵢ` and `Fᵢ`, and it extends to the enveloping algebra. No basis of `Y` enters
its statement. The divided powers of these root vectors go to `Eᵢ^(n)` and `Fᵢ^(n)`, and the
binomial coefficients of the Cartan vectors to the `[K_y; 0 choose n]`. The `R`-linear extension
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

* `IntegralFormAtOne.chevalleyHom_comp_presentedLieEquiv` and
  `IntegralFormAtOne.envelopingHom_comp_map_presentedLieEquiv`: for every basis of `Y`, the
  homomorphisms from the presented Lie algebra and from its enveloping algebra are the ones for `𝔤`
  after the isomorphism.
  `IntegralFormAtOne.envelopingBaseChangeHom_comp_map_presentedLieEquiv` is the same for the
  `R`-linear extensions.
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

open LaurentPolynomial Module RootPairing TauCeti.Associative
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] [Algebra ℚ R]

variable [Module.Finite ℤ Y] {κ : Type*} [Finite κ] {P : RootDatum κ X Y} {b : P.Base}
  (σ : D.BaseEquiv b) (c : P.ChevalleyConstants) (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)

local notation "𝔤" => ℚ ⊗[ℤ] ChevalleyLieAlgebra c
local notation "ιU" => _root_.UniversalEnvelopingAlgebra.ι ℚ

variable (P) in
/-- A basis of the coweight lattice, used to define the homomorphism. -/
private noncomputable def coweightBasis : Basis (Fin (finrank ℤ Y)) ℤ Y :=
  have : IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  finBasis ℤ Y

/-- **The homomorphism from the classical Lie algebra to the integral form at `v = 1`**, for a
commutative ring `R` which contains `ℚ` and in which `v = 1`. The source is the Chevalley Lie
algebra over `ℚ` of a finite root datum with base identified with the Cartan datum `D`, whose
Cartan subalgebra is `ℚ ⊗ Y`; the lattice `Y` is assumed to be finitely generated and the table of
Chevalley constants is arbitrary. The target is the quotient of `U_R` by the relations `K_y = 1`,
`y ∈ Y`. The Cartan vector of `y` goes to `H_y`, and the root vectors of `αᵢ` and `-αᵢ` to `Eᵢ` and
`Fᵢ`. By `chevalleyHom_comp_presentedLieEquiv` it does not depend on the basis of `Y` chosen in the
definition. -/
noncomputable def chevalleyHom : 𝔤 →ₗ⁅ℚ⁆ IntegralFormAtOne D R :=
  (classicalHom D (coweightBasis P) hR).comp
    (σ.presentedLieEquiv c (coweightBasis P)).symm.toLieHom

/-- The Cartan vector of `y` goes to `H_y`. -/
@[simp]
theorem chevalleyHom_cartan (y : Y) :
    chevalleyHom σ c hR (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y) = toralH D R y := by
  rw [chevalleyHom, LieHom.comp_apply, LieEquiv.coe_coe, σ.presentedLieEquiv_symm_cartan,
    classicalHom_coweightElement]

/-- The root vector of `αᵢ` goes to `Eᵢ`. -/
@[simp]
theorem chevalleyHom_root (i : ι) :
    chevalleyHom σ c hR (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)) = dividedE D R i 1 := by
  rw [chevalleyHom, LieHom.comp_apply, LieEquiv.coe_coe, σ.presentedLieEquiv_symm_root,
    classicalHom_positiveGenerator]

/-- The root vector of `-αᵢ` goes to `Fᵢ`. -/
@[simp]
theorem chevalleyHom_root_reflectionPerm (i : ι) :
    chevalleyHom σ c hR (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))) =
      dividedF D R i 1 := by
  rw [chevalleyHom, LieHom.comp_apply, LieEquiv.coe_coe,
    σ.presentedLieEquiv_symm_root_reflectionPerm, classicalHom_negativeGenerator]

/-- **The homomorphisms from the presented and from the Chevalley Lie algebra agree**: for every
basis of `Y`, the first is the second after the isomorphism of the two Lie algebras. -/
theorem chevalleyHom_comp_presentedLieEquiv {κ' : Type*} [Finite κ'] (bY : Basis κ' ℤ Y) :
    (chevalleyHom σ c hR).comp (σ.presentedLieEquiv c bY).toLieHom = classicalHom D bY hR :=
  D.presented_hom_ext bY (L := IntegralFormAtOne D R) (fun y => by simp)
    (fun i => by simp) fun i => by simp

/-- **The homomorphism from the classical enveloping algebra to the integral form at `v = 1`**: the
extension of `chevalleyHom` to the enveloping algebra over `ℚ`. -/
noncomputable def envelopingHom :
    _root_.UniversalEnvelopingAlgebra ℚ 𝔤 →ₐ[ℚ] IntegralFormAtOne D R :=
  _root_.UniversalEnvelopingAlgebra.lift ℚ (chevalleyHom σ c hR)

/-- The value on the image of `x : 𝔤` in `U(𝔤)`. The simp lemma is
`envelopingHom_mkAlgHom_ι`, because Mathlib's simp lemma `UniversalEnvelopingAlgebra.ι_apply`
rewrites the left side here. -/
theorem envelopingHom_ι (x : 𝔤) : envelopingHom σ c hR (ιU x) = chevalleyHom σ c hR x := by
  rw [envelopingHom, _root_.UniversalEnvelopingAlgebra.lift_ι_apply ℚ (A := IntegralFormAtOne D R)]

/-- `envelopingHom_ι` with the left side in the form to which `simp` brings it. -/
@[simp]
theorem envelopingHom_mkAlgHom_ι (x : 𝔤) :
    envelopingHom σ c hR (_root_.UniversalEnvelopingAlgebra.mkAlgHom ℚ 𝔤 (TensorAlgebra.ι ℚ x)) =
      chevalleyHom σ c hR x := by
  rw [← _root_.UniversalEnvelopingAlgebra.ι_apply, envelopingHom_ι]

/-- The maps from the enveloping algebras of the presented and of the Chevalley Lie algebra agree,
for every basis of `Y`. -/
theorem envelopingHom_comp_map_presentedLieEquiv {κ' : Type*} [Finite κ'] (bY : Basis κ' ℤ Y) :
    (envelopingHom σ c hR).comp
        (UniversalEnvelopingAlgebra.map ℚ (σ.presentedLieEquiv c bY).toLieHom) =
      classicalEnvelopingHom D bY hR := by
  rw [envelopingHom, UniversalEnvelopingAlgebra.lift_comp_map ℚ (A := IntegralFormAtOne D R),
    chevalleyHom_comp_presentedLieEquiv, classicalEnvelopingHom_eq_lift]

/-- The `n`-th divided power of the root vector of `αᵢ` goes to `Eᵢ^(n)`. -/
-- A pre-simplification rule, since `UniversalEnvelopingAlgebra.ι_apply` rewrites the subterm `ι x`.
@[simp↓]
theorem envelopingHom_dividedPower_root (i : ι) (n : ℕ) :
    envelopingHom σ c hR (dividedPower n (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c (σ i)))) =
      dividedE D R i n := by
  rw [map_dividedPower, envelopingHom_ι, chevalleyHom_root,
    dividedE_eq_dividedPower i (algebraMap_T_eq_one hR _) n]

/-- The `n`-th divided power of the root vector of `-αᵢ` goes to `Fᵢ^(n)`. -/
-- A pre-simplification rule, since `UniversalEnvelopingAlgebra.ι_apply` rewrites the subterm `ι x`.
@[simp↓]
theorem envelopingHom_dividedPower_root_reflectionPerm (i : ι) (n : ℕ) :
    envelopingHom σ c hR (dividedPower n
      (ιU (1 ⊗ₜ ChevalleyLieAlgebra.root c (P.reflectionPerm (σ i) (σ i))))) =
        dividedF D R i n := by
  rw [map_dividedPower, envelopingHom_ι, chevalleyHom_root_reflectionPerm,
    dividedF_eq_dividedPower i (algebraMap_T_eq_one hR _) n]

/-- The binomial coefficient `binom(H_y + a, n)` goes to `[K_y; a choose n]`, for `a ∈ ℤ`. -/
-- A pre-simplification rule, since `UniversalEnvelopingAlgebra.ι_apply` rewrites the subterm `ι x`.
@[simp↓]
theorem envelopingHom_ringChoose_cartan_add_intCast (y : Y) (a : ℤ) (n : ℕ) :
    envelopingHom σ c hR (Ring.choose (ιU (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y : 𝔤) + a) n) =
      mk D R (specializedToralBinomial D R y a n) := by
  rw [Ring.map_choose, map_add, map_intCast, envelopingHom_ι, chevalleyHom_cartan,
    mk_specializedToralBinomial_eq_ringChoose hR]

/-- The binomial coefficient `binom(H_y, n)` goes to `[K_y; 0 choose n]`. -/
-- A pre-simplification rule, since `UniversalEnvelopingAlgebra.ι_apply` rewrites the subterm `ι x`.
@[simp↓]
theorem envelopingHom_ringChoose_cartan (y : Y) (n : ℕ) :
    envelopingHom σ c hR (Ring.choose (ιU (1 ⊗ₜ ChevalleyLieAlgebra.cartan c y)) n) =
      mk D R (specializedToralBinomial D R y 0 n) := by
  simpa only [Int.cast_zero, add_zero] using
    envelopingHom_ringChoose_cartan_add_intCast σ c hR y 0 n

section Map

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra ℚ S] [Algebra R S]
  [IsScalarTower ℤ[T;T⁻¹] R S]

/-- **Change of the coefficient ring**: for an `R`-algebra `S`, the homomorphism to the integral
form at `v = 1` over `S` is the one over `R` followed by the map from `R` to `S`. -/
@[simp]
theorem map_chevalleyHom (x : 𝔤) :
    map D R S (chevalleyHom σ c hR x) = chevalleyHom σ c
      (by rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R S, hR, map_one]) x := by
  rw [chevalleyHom, chevalleyHom, LieHom.comp_apply, LieHom.comp_apply, map_classicalHom]

/-- The homomorphism from the enveloping algebra is compatible with a change of `R`. -/
@[simp]
theorem map_envelopingHom (x : _root_.UniversalEnvelopingAlgebra ℚ 𝔤) :
    map D R S (envelopingHom σ c hR x) = envelopingHom σ c
      (by rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R S, hR, map_one]) x := by
  obtain ⟨z, rfl⟩ := UniversalEnvelopingAlgebra.map_surjective_of_surjective ℚ
    (σ.presentedLieEquiv c (coweightBasis P)).toLieHom
    (σ.presentedLieEquiv c (coweightBasis P)).surjective x
  rw [← AlgHom.comp_apply (envelopingHom σ c hR), envelopingHom_comp_map_presentedLieEquiv,
    map_classicalEnvelopingHom, ← envelopingHom_comp_map_presentedLieEquiv σ c,
    AlgHom.comp_apply]

end Map

/-- The `R`-linear extension of `envelopingHom`. -/
noncomputable def envelopingBaseChangeHom :
    R ⊗[ℚ] _root_.UniversalEnvelopingAlgebra ℚ 𝔤 →ₐ[R] IntegralFormAtOne D R :=
  AlgHom.liftEquiv ℚ R _ _ (envelopingHom σ c hR)

@[simp]
theorem envelopingBaseChangeHom_tmul (r : R) (x : _root_.UniversalEnvelopingAlgebra ℚ 𝔤) :
    envelopingBaseChangeHom σ c hR (r ⊗ₜ x) = r • envelopingHom σ c hR x := by
  rw [envelopingBaseChangeHom, AlgHom.liftEquiv_tmul]

/-- The `R`-linear extensions of the maps from the enveloping algebras of the presented and of the
Chevalley Lie algebra agree, for every basis of `Y`. -/
theorem envelopingBaseChangeHom_comp_map_presentedLieEquiv {κ' : Type*} [Finite κ']
    (bY : Basis κ' ℤ Y) :
    (envelopingBaseChangeHom σ c hR).comp (Algebra.TensorProduct.map (AlgHom.id R R)
        (UniversalEnvelopingAlgebra.map ℚ (σ.presentedLieEquiv c bY).toLieHom)) =
      classicalEnvelopingBaseChangeHom D bY hR := by
  refine Algebra.TensorProduct.ext' fun r x ↦ ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    envelopingBaseChangeHom_tmul, classicalEnvelopingBaseChangeHom_tmul,
    ← envelopingHom_comp_map_presentedLieEquiv σ c hR bY, AlgHom.comp_apply]

/-- **The classical enveloping algebra maps onto the integral form at `v = 1`**: if `R` contains `ℚ`
and `v = 1` in `R`, then `R ⊗ U(𝔤)` maps onto the quotient of `U_R` by the relations `K_y = 1`. -/
theorem envelopingBaseChangeHom_surjective :
    Function.Surjective (envelopingBaseChangeHom σ c hR) := by
  have h := classicalEnvelopingBaseChangeHom_surjective D (coweightBasis P) hR
  rw [← envelopingBaseChangeHom_comp_map_presentedLieEquiv σ c hR, AlgHom.coe_comp] at h
  exact h.of_comp

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

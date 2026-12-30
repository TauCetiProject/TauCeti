/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.Algebra.Lie.KacMoody.Basic
public import TauCeti.Algebra.Module.Rat
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Realization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ClassicalRelations
public import TauCeti.RingTheory.DividedPowers.Associative

/-!
# The classical enveloping algebra map at `v = 1`

The Chevalley–Serre relations give a map from the enveloping algebra of the rational realization
of a Cartan datum to the specialization of Lusztig's integral form at `v = 1` with every
`K_y = 1`. The Cartan map uses the entire coweight lattice, including central directions.

The map `classicalEnvelopingHom` carries the classical divided powers and Cartan binomials
to their specialized counterparts. These formulas give surjectivity over `ℚ`.

See Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
algebras*, J. Amer. Math. Soc. 3 (1990), §6.7, for the simply laced, simply connected comparison.
-/

public section

open LaurentPolynomial Finset Module TensorProduct

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

/-- The Laurent polynomial algebra structure on `ℚ` given by evaluation at `v = 1`.
Open the `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne` scope to activate it. -/
noncomputable scoped instance ratAlgebraAtOne : Algebra ℤ[T;T⁻¹] ℚ :=
  (laurentEval (R := ℤ) (1 : ℚˣ)).toRingHom.toAlgebra

/-- The Laurent parameter evaluates to one in the rational specialization. -/
@[simp]
theorem rat_laurentParameter_eq_one : laurentParameter ℚ = 1 := by
  rw [laurentParameter_def, ratAlgebraAtOne, RingHom.algebraMap_toAlgebra]
  simp

variable {ι X Y κ : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Finite κ]
  (D : CartanDatum ι X Y) (b : Basis κ ℤ Y)

private noncomputable def rationalCartanMap : (κ → ℚ) →ₗ[ℚ] IntegralFormAtOne D ℚ :=
  (Pi.basisFun ℚ κ).constr ℚ fun k ↦ toralH D ℚ (b k)

private theorem rationalCartanMap_apply [Fintype κ] (x : κ → ℚ) :
    rationalCartanMap D b x = ∑ k, x k • toralH D ℚ (b k) := by
  simp [rationalCartanMap, Basis.constr_apply_fintype]

private theorem rationalCartanMap_repr (y : Y) :
    rationalCartanMap D b (fun k ↦ (b.repr y k : ℚ)) = toralH D ℚ y := by
  classical
  let := Fintype.ofFinite κ
  rw [rationalCartanMap_apply]
  simp only [Int.cast_smul_eq_zsmul ℚ (M := IntegralFormAtOne D ℚ)]
  simpa only [map_sum, map_zsmul, toralHHom_apply] using
    congrArg (toralHHom D ℚ) (b.sum_repr y)

variable {D b}

private theorem satisfiesRelations_rationalCartanMap :
    KacMoody.SatisfiesRelations (D.realization b) (rationalCartanMap D b)
      (fun i ↦ dividedE D ℚ i 1) (fun i ↦ dividedF D ℚ i 1) := by
  classical
  let := Fintype.ofFinite κ
  have hs := isSerreSystem D (R := ℚ) (by simp)
  have hcomm (y z : Y) : ⁅toralH D ℚ y, toralH D ℚ z⁆ = 0 :=
    Commute.lie_eq (R := IntegralFormAtOne D ℚ) (commute_toralH_toralH y z)
  refine
    { lie_cartan_cartan := ?_
      lie_cartan_positive := ?_
      lie_cartan_negative := ?_
      lie_positive_negative_self := ?_
      lie_positive_negative_of_ne := hs.lie_E_F_of_ne
      serre_positive := hs.ad_pow_lie_E_E
      serre_negative := hs.ad_pow_lie_F_F }
  · intro x y
    rw [rationalCartanMap_apply, rationalCartanMap_apply,
      sum_lie_sum (L := IntegralFormAtOne D ℚ) (M := IntegralFormAtOne D ℚ)]
    simp [smul_lie (R := ℚ) (L := IntegralFormAtOne D ℚ) (M := IntegralFormAtOne D ℚ),
      lie_smul (R := ℚ) (L := IntegralFormAtOne D ℚ) (M := IntegralFormAtOne D ℚ), hcomm]
  · intro x j
    rw [rationalCartanMap_apply,
      sum_lie (L := IntegralFormAtOne D ℚ) (M := IntegralFormAtOne D ℚ)]
    simp [D.realization_root_apply,
      smul_lie (R := ℚ) (L := IntegralFormAtOne D ℚ) (M := IntegralFormAtOne D ℚ),
      lie_toralH_dividedE (R := ℚ) (by simp),
      ← Int.cast_smul_eq_zsmul ℚ (M := IntegralFormAtOne D ℚ), sum_smul, mul_smul]
  · intro x j
    rw [rationalCartanMap_apply,
      sum_lie (L := IntegralFormAtOne D ℚ) (M := IntegralFormAtOne D ℚ)]
    simp [D.realization_root_apply,
      smul_lie (R := ℚ) (L := IntegralFormAtOne D ℚ) (M := IntegralFormAtOne D ℚ),
      lie_toralH_dividedF (R := ℚ) (by simp),
      ← Int.cast_smul_eq_zsmul ℚ (M := IntegralFormAtOne D ℚ), sum_smul, mul_smul,
      smul_neg (M := ℚ) (A := IntegralFormAtOne D ℚ),
      sum_neg_distrib (G := IntegralFormAtOne D ℚ) (s := (Finset.univ : Finset κ))]
  · intro i
    rw [hs.lie_E_F_self, D.realization_coroot, rationalCartanMap_repr,
      simpleH_eq_toralH_coroot (R := ℚ) (by simp)]

variable (D b)

/-- The algebra map from the enveloping algebra of the full rational realization to the
specialization of Lusztig's integral form with `v = 1` and `K_y = 1` for every coweight.
It sends the Chevalley generators and all coweight directions to their namesakes. -/
noncomputable def classicalEnvelopingHom :
    UniversalEnvelopingAlgebra ℚ (KacMoody.PresentedLieAlgebra (D.realization b)) →ₐ[ℚ]
      IntegralFormAtOne D ℚ :=
  UniversalEnvelopingAlgebra.lift ℚ (A := IntegralFormAtOne D ℚ)
    (KacMoody.lift (satisfiesRelations_rationalCartanMap (D := D) (b := b)))

variable {D b}

/-- A simple raising generator maps to the specialization of `Eᵢ`. -/
theorem classicalEnvelopingHom_positiveGenerator (i : ι) :
    classicalEnvelopingHom D b
      (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.positiveGenerator (D.realization b) i)) =
      dividedE D ℚ i 1 := by
  rw [classicalEnvelopingHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  simp

/-- A simple lowering generator maps to the specialization of `Fᵢ`. -/
theorem classicalEnvelopingHom_negativeGenerator (i : ι) :
    classicalEnvelopingHom D b
      (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.negativeGenerator (D.realization b) i)) =
      dividedF D ℚ i 1 := by
  rw [classicalEnvelopingHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  simp

/-- An integral coweight maps to the corresponding degree-one toral binomial. -/
theorem classicalEnvelopingHom_cartanElement (y : Y) :
    classicalEnvelopingHom D b
      (UniversalEnvelopingAlgebra.ι ℚ
        (KacMoody.cartanElement (D.realization b) (fun k ↦ (b.repr y k : ℚ)))) =
      toralH D ℚ y := by
  rw [classicalEnvelopingHom, UniversalEnvelopingAlgebra.lift_ι_apply,
    KacMoody.lift_cartanElement, rationalCartanMap_repr]

open Associative

/-- The classical divided powers of a simple raising generator map to the specialized ones. -/
theorem classicalEnvelopingHom_dividedPower_positiveGenerator (i : ι) (n : ℕ) :
    classicalEnvelopingHom D b
      (dividedPower n
        (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.positiveGenerator (D.realization b) i))) =
      dividedE D ℚ i n := by
  rw [map_dividedPower, classicalEnvelopingHom_positiveGenerator, dividedPower_def,
    inv_smul_eq_iff₀ (by exact_mod_cast Nat.factorial_ne_zero n),
    Nat.cast_smul_eq_nsmul ℚ (M := IntegralFormAtOne D ℚ),
    factorial_smul_dividedE (R := ℚ) (by simp)]

/-- The classical divided powers of a simple lowering generator map to the specialized ones. -/
theorem classicalEnvelopingHom_dividedPower_negativeGenerator (i : ι) (n : ℕ) :
    classicalEnvelopingHom D b
      (dividedPower n
        (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.negativeGenerator (D.realization b) i))) =
      dividedF D ℚ i n := by
  rw [map_dividedPower, classicalEnvelopingHom_negativeGenerator, dividedPower_def,
    inv_smul_eq_iff₀ (by exact_mod_cast Nat.factorial_ne_zero n),
    Nat.cast_smul_eq_nsmul ℚ (M := IntegralFormAtOne D ℚ),
    factorial_smul_dividedF (R := ℚ) (by simp)]

/-- The classical map sends the binomial in the Cartan element attached to `y`, with integer
shift `c`, to the corresponding specialized toral binomial. -/
theorem classicalEnvelopingHom_choose_cartanElement (y : Y) (c : ℤ) (n : ℕ) :
    classicalEnvelopingHom D b (Ring.choose
      (UniversalEnvelopingAlgebra.ι ℚ
        (KacMoody.cartanElement (D.realization b) (fun k ↦ (b.repr y k : ℚ))) + c) n) =
      mk D ℚ (specializedToralBinomial D ℚ y c n) := by
  rw [Ring.map_choose, map_add, map_intCast, classicalEnvelopingHom_cartanElement]
  have h : n.factorial • Ring.choose (toralH D ℚ y + c) n =
      n.factorial • mk D ℚ (specializedToralBinomial D ℚ y c n) := by
    rw [← Ring.descPochhammer_eq_factorial_smul_choose,
      factorial_smul_mk_specializedToralBinomial (R := ℚ) (by simp)]
    exact (Polynomial.aeval_eq_smeval (toralH D ℚ y + c) _).symm
  simpa only [inv_natCast_smul_nsmul (Nat.factorial_ne_zero n)] using
    congrArg ((n.factorial : ℚ)⁻¹ • ·) h

variable (D b)

private theorem mk_specialized_mem_classicalEnvelopingHom_range
    (x : integralForm D 𝕂) (hx : x.val ∈ integralFormGenerators D 𝕂) :
    mk D ℚ (1 ⊗ₜ[ℤ[T;T⁻¹]] x) ∈ (classicalEnvelopingHom D b).range := by
  let S := (classicalEnvelopingHom D b).range
  suffices h : integralFormGenerators D 𝕂 ⊆
      {a | ∀ z : integralForm D 𝕂, z.val = a → mk D ℚ (1 ⊗ₜ[ℤ[T;T⁻¹]] z) ∈ S} from
    h hx x rfl
  refine (integralFormGenerators_subset_iff D 𝕂).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i n z hz
    have hz' : z = ⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := 𝕂) i n⟩ :=
      Subtype.ext hz
    rw [hz', ← specializedDividedE_def, ← dividedE_def]
    exact ⟨_, classicalEnvelopingHom_dividedPower_positiveGenerator i n⟩
  · intro i n z hz
    have hz' : z = ⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := 𝕂) i n⟩ :=
      Subtype.ext hz
    rw [hz', ← specializedDividedF_def, ← dividedF_def]
    exact ⟨_, classicalEnvelopingHom_dividedPower_negativeGenerator i n⟩
  · intro y z hz
    rw [show z = ⟨_, k_mem_integralForm (D := D) (K := 𝕂) y⟩ from Subtype.ext hz,
      ← specializedK_def, mk_specializedK]
    exact S.one_mem
  · intro i n z hz
    have hz' : z = ⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := 𝕂) i n⟩ :=
      Subtype.ext hz
    rw [hz', ← specializedSimpleToralBinomial_def,
      mk_specializedSimpleToralBinomial (R := ℚ) (by simp)]
    exact ⟨_, classicalEnvelopingHom_choose_cartanElement (D.coroot i) 0 n⟩
  · intro y c n z hz
    rw [show z = ⟨_, toralBinomial_mem_integralForm (D := D) (K := 𝕂) y c n⟩ from Subtype.ext hz,
      ← specializedToralBinomial_def]
    exact ⟨_, classicalEnvelopingHom_choose_cartanElement y c n⟩

/-- The classical map is onto over `ℚ`: simple divided powers and toral binomials are
polynomials in the images of the classical generators. -/
theorem classicalEnvelopingHom_surjective :
    Function.Surjective (classicalEnvelopingHom D b) := by
  rw [← AlgHom.range_eq_top]
  have htop : (⊤ : Subalgebra ℚ (IntegralFormBaseChange D ℚ)).map (mk D ℚ) = ⊤ := by
    rw [Algebra.map_top, AlgHom.range_eq_top]
    exact mk_surjective D ℚ
  apply le_antisymm le_top
  rw [← htop, ← adjoin_one_tmul_image_integralFormGenerators D ℚ, AlgHom.map_adjoin,
    Algebra.adjoin_le_iff]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact mk_specialized_mem_classicalEnvelopingHom_range D b x hx

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

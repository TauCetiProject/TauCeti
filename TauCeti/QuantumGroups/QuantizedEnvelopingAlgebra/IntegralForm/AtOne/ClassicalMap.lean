/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.CoweightLattice
public import TauCeti.Algebra.Module.Rat
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Relations
public import TauCeti.RingTheory.DividedPowers.Associative

import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Rational

/-!
# The classical enveloping algebra map at `v = 1`

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra which contains `ℚ` and in which `v = 1`. The
Chevalley–Serre relations give a map from the enveloping algebra of the rational realization
of a Cartan datum to the specialization over `R` of Lusztig's integral form at `v = 1` with every
`K_y = 1`. The Cartan map uses the entire coweight lattice, including central directions.

The homomorphism `classicalHom` is defined on the Lie algebra, and `classicalEnvelopingHom` is its
extension to the enveloping algebra. The latter carries the classical divided powers and Cartan
binomials to their specialized counterparts. Its `R`-linear extension
`classicalEnvelopingBaseChangeHom` is surjective, and so is the map itself for `R = ℚ`. The maps are
compatible with a change of `R` (`map_classicalHom`, `map_classicalEnvelopingHom`). For a datum of
finite type, the file
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Limit` transports these
maps to the Chevalley Lie algebra.

See Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
algebras*, J. Amer. Math. Soc. 3 (1990), §6.7, for the simply laced, simply connected comparison.
-/

public section

open LaurentPolynomial Module
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

variable {ι X Y κ : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Finite κ]
  (D : CartanDatum ι X Y) (b : Basis κ ℤ Y)
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] [Algebra ℚ R]
  (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)

include hR in
private theorem satisfiesRelations_toralHHom :
    KacMoody.SatisfiesRelations (D.realization b)
      ((b.isBaseChange_coordinateMap ℚ).lift (toralHHom D R).toIntLinearMap)
      (fun i ↦ dividedE D R i 1) (fun i ↦ dividedF D R i 1) := by
  refine D.satisfiesRelations_lift b (L := IntegralFormAtOne D R)
    (fun y z ↦ by simpa using (commute_toralH_toralH (D := D) (R := R) y z).lie_eq) ?_
    (fun y i ↦ by simpa using lie_toralH_dividedE hR y i 1)
    fun y i ↦ by simpa using lie_toralH_dividedF hR y i 1
  convert (isSerreSystem D hR).changeScalars (S := ℚ) using 1
  ext i
  rw [AddMonoidHom.coe_toIntLinearMap, toralHHom_apply, simpleH_eq_toralH_coroot hR]

/-- The homomorphism from the Lie algebra presented by the rational realization of a Cartan datum
to the specialization over `R` of Lusztig's integral form with `v = 1` and `K_y = 1` for every
coweight, where `R` contains `ℚ`. It sends the Chevalley generators and all coweight directions to
their namesakes. -/
noncomputable def classicalHom :
    KacMoody.PresentedLieAlgebra (D.realization b) →ₗ⁅ℚ⁆ IntegralFormAtOne D R :=
  KacMoody.lift (satisfiesRelations_toralHHom D b hR)

/-- The algebra map from the enveloping algebra of the full rational realization to the
specialization over `R` of Lusztig's integral form with `v = 1` and `K_y = 1` for every coweight:
the extension of `classicalHom`. -/
noncomputable def classicalEnvelopingHom :
    UniversalEnvelopingAlgebra ℚ (KacMoody.PresentedLieAlgebra (D.realization b)) →ₐ[ℚ]
      IntegralFormAtOne D R :=
  UniversalEnvelopingAlgebra.lift ℚ (A := IntegralFormAtOne D R) (classicalHom D b hR)

/-- `classicalEnvelopingHom` is the lift of `classicalHom`, for use where its definition is not
visible. -/
theorem classicalEnvelopingHom_eq_lift : classicalEnvelopingHom D b hR =
    UniversalEnvelopingAlgebra.lift ℚ (A := IntegralFormAtOne D R) (classicalHom D b hR) := (rfl)

variable {D b}

/-- A simple raising generator maps to the specialization of `Eᵢ`. -/
@[simp]
theorem classicalHom_positiveGenerator (i : ι) :
    classicalHom D b hR (KacMoody.positiveGenerator (D.realization b) i) = dividedE D R i 1 := by
  rw [classicalHom, KacMoody.lift_positiveGenerator]

/-- A simple lowering generator maps to the specialization of `Fᵢ`. -/
@[simp]
theorem classicalHom_negativeGenerator (i : ι) :
    classicalHom D b hR (KacMoody.negativeGenerator (D.realization b) i) = dividedF D R i 1 := by
  rw [classicalHom, KacMoody.lift_negativeGenerator]

/-- On the Cartan space the map is the `ℚ`-linear extension of `y ↦ H_y`. -/
@[simp]
theorem classicalHom_cartanElement (x : κ → ℚ) :
    classicalHom D b hR (KacMoody.cartanElement (D.realization b) x) =
      (b.isBaseChange_coordinateMap ℚ).lift (toralHHom D R).toIntLinearMap x := by
  rw [classicalHom, KacMoody.lift_cartanElement]

/-- An integral coweight maps to the corresponding degree-one toral binomial. -/
@[simp]
theorem classicalHom_coweightElement (y : Y) :
    classicalHom D b hR (D.coweightElement b y) = toralH D R y := by
  rw [← CartanDatum.cartanElement_coordinateMap, classicalHom_cartanElement, IsBaseChange.lift_eq,
    AddMonoidHom.coe_toIntLinearMap, toralHHom_apply]

/-- The value on the image of `x` in the enveloping algebra. The simp lemma is
`classicalEnvelopingHom_mkAlgHom_ι`, because Mathlib's simp lemma
`UniversalEnvelopingAlgebra.ι_apply` rewrites the left side here. -/
theorem classicalEnvelopingHom_ι (x : KacMoody.PresentedLieAlgebra (D.realization b)) :
    classicalEnvelopingHom D b hR (UniversalEnvelopingAlgebra.ι ℚ x) = classicalHom D b hR x := by
  rw [classicalEnvelopingHom,
    UniversalEnvelopingAlgebra.lift_ι_apply ℚ (A := IntegralFormAtOne D R)]

/-- `classicalEnvelopingHom_ι` with the left side in the form to which `simp` brings it. -/
@[simp]
theorem classicalEnvelopingHom_mkAlgHom_ι (x : KacMoody.PresentedLieAlgebra (D.realization b)) :
    classicalEnvelopingHom D b hR
      (UniversalEnvelopingAlgebra.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ x)) = classicalHom D b hR x := by
  rw [← UniversalEnvelopingAlgebra.ι_apply, classicalEnvelopingHom_ι]

/-- A simple raising generator maps to the specialization of `Eᵢ`. -/
theorem classicalEnvelopingHom_positiveGenerator (i : ι) :
    classicalEnvelopingHom D b hR
      (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.positiveGenerator (D.realization b) i)) =
      dividedE D R i 1 := by
  rw [classicalEnvelopingHom_ι, classicalHom_positiveGenerator]

/-- A simple lowering generator maps to the specialization of `Fᵢ`. -/
theorem classicalEnvelopingHom_negativeGenerator (i : ι) :
    classicalEnvelopingHom D b hR
      (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.negativeGenerator (D.realization b) i)) =
      dividedF D R i 1 := by
  rw [classicalEnvelopingHom_ι, classicalHom_negativeGenerator]

/-- A rational Cartan vector maps to the corresponding linear combination of toral elements. -/
theorem classicalEnvelopingHom_cartanElement_apply [Fintype κ] (x : κ → ℚ) :
    classicalEnvelopingHom D b hR
      (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.cartanElement (D.realization b) x)) =
      ∑ k, x k • toralH D R (b k) := by
  rw [classicalEnvelopingHom_ι, classicalHom_cartanElement, b.isBaseChange_coordinateMap_lift_apply]
  simp only [AddMonoidHom.coe_toIntLinearMap, toralHHom_apply]

/-- An integral coweight maps to the corresponding degree-one toral binomial. -/
theorem classicalEnvelopingHom_coweightElement (y : Y) :
    classicalEnvelopingHom D b hR (UniversalEnvelopingAlgebra.ι ℚ (D.coweightElement b y)) =
      toralH D R y := by
  rw [classicalEnvelopingHom_ι, classicalHom_coweightElement]

open Associative

/-- The classical divided powers of a simple raising generator map to the specialized ones. -/
-- A pre-simplification rule, since `UniversalEnvelopingAlgebra.ι_apply` rewrites the subterm `ι x`.
@[simp↓]
theorem classicalEnvelopingHom_dividedPower_positiveGenerator (i : ι) (n : ℕ) :
    classicalEnvelopingHom D b hR
      (dividedPower n
        (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.positiveGenerator (D.realization b) i))) =
      dividedE D R i n := by
  rw [map_dividedPower, classicalEnvelopingHom_positiveGenerator,
    dividedE_eq_dividedPower i (algebraMap_T_eq_one hR _) n]

/-- The classical divided powers of a simple lowering generator map to the specialized ones. -/
-- A pre-simplification rule, since `UniversalEnvelopingAlgebra.ι_apply` rewrites the subterm `ι x`.
@[simp↓]
theorem classicalEnvelopingHom_dividedPower_negativeGenerator (i : ι) (n : ℕ) :
    classicalEnvelopingHom D b hR
      (dividedPower n
        (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.negativeGenerator (D.realization b) i))) =
      dividedF D R i n := by
  rw [map_dividedPower, classicalEnvelopingHom_negativeGenerator,
    dividedF_eq_dividedPower i (algebraMap_T_eq_one hR _) n]

/-- The classical map sends the binomial in the Cartan element attached to `y`, with integer
shift `c`, to the corresponding specialized toral binomial. -/
theorem classicalEnvelopingHom_ringChoose_coweightElement_add_intCast (y : Y) (c : ℤ) (n : ℕ) :
    classicalEnvelopingHom D b hR
      (Ring.choose (UniversalEnvelopingAlgebra.ι ℚ (D.coweightElement b y) + c) n) =
      mk D R (specializedToralBinomial D R y c n) := by
  rw [Ring.map_choose, map_add, map_intCast, classicalEnvelopingHom_coweightElement,
    mk_specializedToralBinomial_eq_ringChoose hR]

/-- The classical map sends the unshifted Cartan binomial to the unshifted toral binomial. -/
theorem classicalEnvelopingHom_ringChoose_coweightElement (y : Y) (n : ℕ) :
    classicalEnvelopingHom D b hR
      (Ring.choose (UniversalEnvelopingAlgebra.ι ℚ (D.coweightElement b y)) n) =
      mk D R (specializedToralBinomial D R y 0 n) := by
  simpa only [Int.cast_zero, add_zero] using
    classicalEnvelopingHom_ringChoose_coweightElement_add_intCast (D := D) (b := b) hR y 0 n

/-- `classicalEnvelopingHom_ringChoose_coweightElement_add_intCast` with the left side in the form
to which `simp` brings it. -/
@[simp]
theorem classicalEnvelopingHom_ringChoose_mkAlgHom_ι_coweightElement_add_intCast (y : Y) (c : ℤ)
    (n : ℕ) :
    classicalEnvelopingHom D b hR (Ring.choose (UniversalEnvelopingAlgebra.mkAlgHom ℚ _
      (TensorAlgebra.ι ℚ (D.coweightElement b y)) + c) n) =
      mk D R (specializedToralBinomial D R y c n) := by
  rw [← UniversalEnvelopingAlgebra.ι_apply,
    classicalEnvelopingHom_ringChoose_coweightElement_add_intCast]

/-- `classicalEnvelopingHom_ringChoose_coweightElement` with the left side in the form to which
`simp` brings it. -/
@[simp]
theorem classicalEnvelopingHom_ringChoose_mkAlgHom_ι_coweightElement (y : Y) (n : ℕ) :
    classicalEnvelopingHom D b hR (Ring.choose (UniversalEnvelopingAlgebra.mkAlgHom ℚ _
      (TensorAlgebra.ι ℚ (D.coweightElement b y))) n) =
      mk D R (specializedToralBinomial D R y 0 n) := by
  rw [← UniversalEnvelopingAlgebra.ι_apply, classicalEnvelopingHom_ringChoose_coweightElement]

section Map

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra ℚ S] [Algebra R S]
  [IsScalarTower ℤ[T;T⁻¹] R S]

/-- **Change of the coefficient ring**: for an `R`-algebra `S`, the homomorphism over `S` is the one
over `R` followed by the map of specializations from `R` to `S`. -/
@[simp]
theorem map_classicalHom (x : KacMoody.PresentedLieAlgebra (D.realization b)) :
    map D R S (classicalHom D b hR x) = classicalHom D b
      (by rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R S, hR, map_one]) x := by
  have hS : algebraMap ℤ[T;T⁻¹] S (T 1) = 1 := by
    rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R S, hR, map_one]
  let g : IntegralFormAtOne D R →ₐ[ℚ] IntegralFormAtOne D S := (map D R S).restrictScalars ℚ
  have hg (z : IntegralFormAtOne D R) : g z = map D R S z := by simp [g]
  suffices h : (g : IntegralFormAtOne D R →ₗ⁅ℚ⁆ _).comp (classicalHom D b hR) =
      classicalHom D b hS by
    simpa only [LieHom.comp_apply, AlgHom.coe_toLieHom, hg] using DFunLike.congr_fun h x
  refine D.presented_hom_ext b (L := IntegralFormAtOne D S) (fun y ↦ ?_) (fun i ↦ ?_)
    fun i ↦ ?_ <;>
    simp [hg]

/-- The map from the enveloping algebra is compatible with a change of `R`. -/
@[simp]
theorem map_classicalEnvelopingHom
    (x : UniversalEnvelopingAlgebra ℚ (KacMoody.PresentedLieAlgebra (D.realization b))) :
    map D R S (classicalEnvelopingHom D b hR x) = classicalEnvelopingHom D b
      (by rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R S, hR, map_one]) x := by
  have hS : algebraMap ℤ[T;T⁻¹] S (T 1) = 1 := by
    rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R S, hR, map_one]
  have h := (UniversalEnvelopingAlgebra.lift_unique ℚ (A := IntegralFormAtOne D S)
    (classicalHom D b hS)
    (((map D R S).restrictScalars ℚ).comp (classicalEnvelopingHom D b hR))).1 <| funext fun z ↦ by
      rw [Function.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        classicalEnvelopingHom_ι, map_classicalHom]
  rw [classicalEnvelopingHom_eq_lift D b hS, ← h, AlgHom.comp_apply, AlgHom.restrictScalars_apply]

end Map

variable (D b)

/-- The `R`-linear extension of `classicalEnvelopingHom`. -/
noncomputable def classicalEnvelopingBaseChangeHom :
    R ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (KacMoody.PresentedLieAlgebra (D.realization b)) →ₐ[R]
      IntegralFormAtOne D R :=
  AlgHom.liftEquiv ℚ R _ _ (classicalEnvelopingHom D b hR)

variable {D b} in
@[simp]
theorem classicalEnvelopingBaseChangeHom_tmul (r : R)
    (x : UniversalEnvelopingAlgebra ℚ (KacMoody.PresentedLieAlgebra (D.realization b))) :
    classicalEnvelopingBaseChangeHom D b hR (r ⊗ₜ x) = r • classicalEnvelopingHom D b hR x := by
  rw [classicalEnvelopingBaseChangeHom, AlgHom.liftEquiv_tmul]

/-- **The classical map is onto after extension of scalars to `R`**: the generators `Eᵢ`, `Fᵢ` and
`H_y` of the quotient are images of elements of the classical Lie algebra. -/
theorem classicalEnvelopingBaseChangeHom_surjective :
    Function.Surjective (classicalEnvelopingBaseChangeHom D b hR) := by
  have h (x : KacMoody.PresentedLieAlgebra (D.realization b)) :
      classicalHom D b hR x ∈ (classicalEnvelopingBaseChangeHom D b hR).range :=
    (AlgHom.mem_range _).2 ⟨1 ⊗ₜ UniversalEnvelopingAlgebra.ι ℚ x, by
      rw [classicalEnvelopingBaseChangeHom_tmul, one_smul, classicalEnvelopingHom_ι]⟩
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_eq_top D hR, Algebra.adjoin_le_iff]
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨y, rfl⟩)
  · simpa using h (KacMoody.positiveGenerator (D.realization b) i)
  · simpa using h (KacMoody.negativeGenerator (D.realization b) i)
  · simpa using h (D.coweightElement b y)

/-- The classical map is onto over `ℚ`: simple divided powers and toral binomials are
polynomials in the images of the classical generators. -/
theorem classicalEnvelopingHom_surjective :
    Function.Surjective (classicalEnvelopingHom D b (R := ℚ) (by simp)) := by
  intro x
  obtain ⟨z, rfl⟩ := classicalEnvelopingBaseChangeHom_surjective D b (R := ℚ) (by simp) x
  obtain ⟨u, rfl⟩ := (TensorProduct.lid ℚ _).symm.surjective z
  exact ⟨u, by rw [TensorProduct.lid_symm_apply, classicalEnvelopingBaseChangeHom_tmul, one_smul]⟩

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.Algebra.Lie.KacMoody.CoweightLattice
public import TauCeti.Algebra.Module.Rat
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Realization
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
    KacMoody.SatisfiesRelations (D.realization b) (b.ratExtend (toralHHom D R))
      (fun i ↦ dividedE D R i 1) (fun i ↦ dividedF D R i 1) := by
  refine CartanDatum.satisfiesRelations_ratExtend b (L := IntegralFormAtOne D R)
    (fun y z ↦ by simpa using (commute_toralH_toralH (D := D) (R := R) y z).lie_eq) ?_
    (fun y i ↦ by simpa using lie_toralH_dividedE hR y i 1)
    fun y i ↦ by simpa using lie_toralH_dividedF hR y i 1
  convert (isSerreSystem D hR).changeScalars (S := ℚ) using 1
  ext i
  rw [toralHHom_apply, simpleH_eq_toralH_coroot hR]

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

/-- An integral coweight maps to the corresponding degree-one toral binomial. -/
@[simp]
theorem classicalHom_coweightElement (y : Y) :
    classicalHom D b hR (D.coweightElement b y) = toralH D R y := by
  rw [classicalHom, CartanDatum.coweightElement_apply, KacMoody.lift_cartanElement,
    b.ratExtend_repr, toralHHom_apply]

/-- The value on the image of `x` in the enveloping algebra. -/
theorem classicalEnvelopingHom_ι (x : KacMoody.PresentedLieAlgebra (D.realization b)) :
    classicalEnvelopingHom D b hR (UniversalEnvelopingAlgebra.ι ℚ x) = classicalHom D b hR x :=
  UniversalEnvelopingAlgebra.lift_ι_apply ..

/-- A simple raising generator maps to the specialization of `Eᵢ`. -/
@[simp↓]
theorem classicalEnvelopingHom_positiveGenerator (i : ι) :
    classicalEnvelopingHom D b hR
      (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.positiveGenerator (D.realization b) i)) =
      dividedE D R i 1 := by
  rw [classicalEnvelopingHom_ι, classicalHom_positiveGenerator]

/-- A simple lowering generator maps to the specialization of `Fᵢ`. -/
@[simp↓]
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
  rw [classicalEnvelopingHom_ι, classicalHom, KacMoody.lift_cartanElement, b.ratExtend_apply]
  simp only [toralHHom_apply]

/-- An integral coweight maps to the corresponding degree-one toral binomial. -/
@[simp↓]
theorem classicalEnvelopingHom_cartanElement (y : Y) :
    classicalEnvelopingHom D b hR
      (UniversalEnvelopingAlgebra.ι ℚ
        (KacMoody.cartanElement (D.realization b) (fun k ↦ (b.repr y k : ℚ)))) =
      toralH D R y := by
  rw [classicalEnvelopingHom_ι, ← CartanDatum.coweightElement_apply, classicalHom_coweightElement]

open Associative

/-- The classical divided powers of a simple raising generator map to the specialized ones. -/
@[simp↓]
theorem classicalEnvelopingHom_dividedPower_positiveGenerator (i : ι) (n : ℕ) :
    classicalEnvelopingHom D b hR
      (dividedPower n
        (UniversalEnvelopingAlgebra.ι ℚ (KacMoody.positiveGenerator (D.realization b) i))) =
      dividedE D R i n := by
  rw [map_dividedPower, classicalEnvelopingHom_positiveGenerator,
    dividedE_eq_dividedPower i (algebraMap_T_eq_one hR _) n]

/-- The classical divided powers of a simple lowering generator map to the specialized ones. -/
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
@[simp↓]
theorem classicalEnvelopingHom_choose_cartanElement (y : Y) (c : ℤ) (n : ℕ) :
    classicalEnvelopingHom D b hR (Ring.choose
      (UniversalEnvelopingAlgebra.ι ℚ
        (KacMoody.cartanElement (D.realization b) (fun k ↦ (b.repr y k : ℚ))) + c) n) =
      mk D R (specializedToralBinomial D R y c n) := by
  rw [Ring.map_choose, map_add, map_intCast, classicalEnvelopingHom_cartanElement,
    mk_specializedToralBinomial_eq_ringChoose hR]

/-- The classical map sends the unshifted Cartan binomial to the unshifted toral binomial. -/
@[simp↓]
theorem classicalEnvelopingHom_choose_cartanElement_zero_shift (y : Y) (n : ℕ) :
    classicalEnvelopingHom D b hR (Ring.choose
      (UniversalEnvelopingAlgebra.ι ℚ
        (KacMoody.cartanElement (D.realization b) (fun k ↦ (b.repr y k : ℚ)))) n) =
      mk D R (specializedToralBinomial D R y 0 n) := by
  simpa only [Int.cast_zero, add_zero] using
    classicalEnvelopingHom_choose_cartanElement (D := D) (b := b) hR y 0 n

/-- Let `S` be an `R`-algebra. If two homomorphisms of Lie algebras to the specializations over `R`
and `S` are compatible with the map from `R` to `S`, then so are their extensions to the enveloping
algebra. -/
theorem map_universalEnvelopingAlgebra_lift {S : Type*} [CommRing S] [Algebra ℤ[T;T⁻¹] S]
    [Algebra ℚ S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S] {L : Type*} [LieRing L]
    [LieAlgebra ℚ L] {φ : L →ₗ⁅ℚ⁆ IntegralFormAtOne D R} {ψ : L →ₗ⁅ℚ⁆ IntegralFormAtOne D S}
    (h : ∀ x, map D R S (φ x) = ψ x) (x : UniversalEnvelopingAlgebra ℚ L) :
    map D R S (UniversalEnvelopingAlgebra.lift ℚ φ x) = UniversalEnvelopingAlgebra.lift ℚ ψ x := by
  let g : IntegralFormAtOne D R →ₐ[ℚ] IntegralFormAtOne D S := (map D R S).restrictScalars ℚ
  have hg (z : IntegralFormAtOne D R) : g z = map D R S z := by simp [g]
  suffices hU : g.comp (UniversalEnvelopingAlgebra.lift ℚ φ) =
      UniversalEnvelopingAlgebra.lift ℚ ψ by
    simpa only [AlgHom.comp_apply, hg] using DFunLike.congr_fun hU x
  apply UniversalEnvelopingAlgebra.hom_ext ℚ (A := IntegralFormAtOne D S)
  refine LieHom.ext fun z ↦ ?_
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, hg, h]

section Map

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra ℚ S] [Algebra R S]
  [IsScalarTower ℤ[T;T⁻¹] R S]

/-- **Change of the coefficient ring**: for an `R`-algebra `S`, the homomorphism over `S` is the one
over `R` followed by the map of specializations from `R` to `S`. -/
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
  refine CartanDatum.presented_hom_ext b (L := IntegralFormAtOne D S) (fun y ↦ ?_) (fun i ↦ ?_)
    fun i ↦ ?_ <;>
    simp [hg]

/-- The map from the enveloping algebra is compatible with a change of `R`. -/
theorem map_classicalEnvelopingHom
    (x : UniversalEnvelopingAlgebra ℚ (KacMoody.PresentedLieAlgebra (D.realization b))) :
    map D R S (classicalEnvelopingHom D b hR x) = classicalEnvelopingHom D b
      (by rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R S, hR, map_one]) x :=
  map_universalEnvelopingAlgebra_lift (map_classicalHom hR S) x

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
    classicalEnvelopingBaseChangeHom D b hR (r ⊗ₜ x) = r • classicalEnvelopingHom D b hR x :=
  AlgHom.liftEquiv_tmul ..

/-- **The classical map is onto after extension of scalars to `R`**: the generators `Eᵢ`, `Fᵢ` and
`H_y` of the quotient are images of elements of the classical Lie algebra. -/
theorem classicalEnvelopingBaseChangeHom_surjective :
    Function.Surjective (classicalEnvelopingBaseChangeHom D b hR) := by
  have h (x : KacMoody.PresentedLieAlgebra (D.realization b)) :
      classicalHom D b hR x ∈ (classicalEnvelopingBaseChangeHom D b hR).range :=
    ⟨1 ⊗ₜ UniversalEnvelopingAlgebra.ι ℚ x, (classicalEnvelopingBaseChangeHom_tmul ..).trans <| by
      rw [one_smul, classicalEnvelopingHom_ι]⟩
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
  induction z using TensorProduct.inductionOn with
  | tmul r u => exact ⟨r • u, by rw [map_smul, classicalEnvelopingBaseChangeHom_tmul]⟩
  | add s t hs ht =>
    obtain ⟨u, hu⟩ := hs
    obtain ⟨w, hw⟩ := ht
    exact ⟨u + w, by rw [map_add, map_add, hu, hw]⟩

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

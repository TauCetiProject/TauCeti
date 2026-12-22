/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# The negative half of the specialized integral form

For a commutative `ℤ[v, v⁻¹]`-algebra `R` this file studies the algebra `R ⊗ U_A⁻`, its generators
`Fᵢ^(n)`, its map to the specialized integral form, and its base change maps. In particular it
gives three ways to construct homomorphisms from `R ⊗ U_A⁻` with given values on the `Fᵢ^(n)`: from
the relations between the `Fᵢ^(n)`, from a homomorphism over a larger ring, and by base change.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.NegativeBaseChange`: the algebra `R ⊗ U_A⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeDividedF`: the element `1 ⊗ Fᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeToForm`: the map `R ⊗ U_A⁻ → S ⊗ U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeMap`: the map `R ⊗ U_A⁻ → S ⊗ U_A⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeWord`: the words in the `Fᵢ^(n)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.negative_algHom_ext`: homomorphisms from `R ⊗ U_A⁻` are
  determined by the images of the `Fᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_negative_algHom_iff`: elements `bᵢₙ` of an
  algebra are the images of the `Fᵢ^(n)` when they satisfy the relations of the `Fᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_negative_algHom_of_map`: a homomorphism over a
  larger ring whose values on the `Fᵢ^(n)` come from `R` descends to `R`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeBaseChangeMap`: the base change of a homomorphism.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §§31.1, 35.1.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]

variable (D : CartanDatum ι X Y) (R S : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] [CommRing S]
  [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S]

/-- The negative half `R ⊗ U_A⁻` of the specialized integral form. -/
abbrev NegativeBaseChange : Type _ :=
  R ⊗[ℤ[T;T⁻¹]] integralFormNegative D (FractionRing ℤ[T;T⁻¹])

/-- The element `1 ⊗ Fᵢ^(n)` of `R ⊗ U_A⁻`. -/
noncomputable def negativeDividedF (i : ι) (n : ℕ) : NegativeBaseChange D R :=
  1 ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralFormNegative (K := FractionRing ℤ[T;T⁻¹]) i n⟩

theorem negativeDividedF_def (i : ι) (n : ℕ) :
    negativeDividedF D R i n = 1 ⊗ₜ
      ⟨_, quantumDividedPower_f_mem_integralFormNegative (K := FractionRing ℤ[T;T⁻¹]) i n⟩ := (rfl)

/-- The map `R ⊗ U_A⁻ → S ⊗ U_A`. -/
noncomputable def negativeToForm : NegativeBaseChange D R →ₐ[R] IntegralFormBaseChange D S :=
  Algebra.TensorProduct.map (Algebra.ofId R S)
    (Subalgebra.inclusion (integralFormNegative_le_integralForm D (FractionRing ℤ[T;T⁻¹])))

theorem negativeToForm_tmul (r : R) (x : integralFormNegative D (FractionRing ℤ[T;T⁻¹])) :
    negativeToForm D R S (r ⊗ₜ x) = algebraMap R S r ⊗ₜ
      Subalgebra.inclusion (integralFormNegative_le_integralForm D (FractionRing ℤ[T;T⁻¹])) x := by
  simp [negativeToForm, Algebra.ofId_apply]

@[simp]
theorem negativeToForm_negativeDividedF (i : ι) (n : ℕ) :
    negativeToForm D R S (negativeDividedF D R i n) = specializedDividedF D S i n := by
  rw [negativeToForm, negativeDividedF, Algebra.TensorProduct.map_tmul, map_one,
    specializedDividedF_def]
  rfl

/-- The base change map `R ⊗ U_A⁻ → S ⊗ U_A⁻`. -/
noncomputable def negativeMap : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D S :=
  Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id _ _)

@[simp]
theorem negativeMap_tmul (r : R) (x : integralFormNegative D (FractionRing ℤ[T;T⁻¹])) :
    negativeMap D R S (r ⊗ₜ x) = algebraMap R S r ⊗ₜ x := by
  simp [negativeMap, Algebra.ofId_apply]

@[simp]
theorem negativeMap_negativeDividedF (i : ι) (n : ℕ) :
    negativeMap D R S (negativeDividedF D R i n) = negativeDividedF D S i n := by
  rw [negativeDividedF_def, negativeMap_tmul, map_one, negativeDividedF_def]

/-- The map `R ⊗ U_A⁻ → S ⊗ U_A` factors through `S ⊗ U_A⁻`. -/
theorem negativeToForm_negativeMap (u : NegativeBaseChange D R) :
    negativeToForm D S S (negativeMap D R S u) = negativeToForm D R S u := by
  induction u using TensorProduct.inductionOn with
  | tmul r x => simp [negativeToForm, negativeMap]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- If `U_A⁻` is flat over `ℤ[v, v⁻¹]`, the map `R ⊗ U_A⁻ → S ⊗ U_A⁻` is injective for every
`R`-algebra `S` containing `R`. -/
theorem negativeMap_injective [FaithfulSMul R S]
    [Module.Flat ℤ[T;T⁻¹] (integralFormNegative D (FractionRing ℤ[T;T⁻¹]))] :
    Function.Injective (negativeMap D R S) :=
  Module.Flat.rTensor_preserves_injective_linearMap
    ((Algebra.ofId R S).restrictScalars ℤ[T;T⁻¹]).toLinearMap
    (FaithfulSMul.algebraMap_injective R S)

/-- The words in the divided powers `Fᵢ^(n)`, as a map from a free algebra. -/
noncomputable def negativeWord : FreeAlgebra R (ι × ℕ) →ₐ[R] NegativeBaseChange D R :=
  FreeAlgebra.lift R fun p => negativeDividedF D R p.1 p.2

@[simp]
theorem negativeWord_ι (i : ι) (n : ℕ) :
    negativeWord D R (FreeAlgebra.ι R (i, n)) = negativeDividedF D R i n := by
  simp [negativeWord]

/-- The words in the `Fᵢ^(n)` span `R ⊗ U_A⁻`. -/
theorem negativeWord_surjective : Function.Surjective (negativeWord D R) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  rintro u -
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul r x =>
    have h1 : r ⊗ₜ[ℤ[T;T⁻¹]] x = r • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) := by simp [TensorProduct.smul_tmul']
    rw [h1]
    refine Subalgebra.smul_mem _ ?_ r
    let g : integralFormNegative D (FractionRing ℤ[T;T⁻¹]) →ₐ[ℤ[T;T⁻¹]] NegativeBaseChange D R :=
      Algebra.TensorProduct.includeRight
    have h2 := integralFormNegative_induction (D := D) (K := FractionRing ℤ[T;T⁻¹])
      (P := fun x => ∃ hx : x ∈ integralFormNegative D (FractionRing ℤ[T;T⁻¹]),
        g ⟨x, hx⟩ ∈ (negativeWord D R).range)
      (fun i n => ⟨quantumDividedPower_f_mem_integralFormNegative i n,
        FreeAlgebra.ι R (i, n), by simp [negativeWord, g, negativeDividedF]⟩)
      (fun a => ⟨algebraMap_mem _ a, algebraMap R _ (algebraMap ℤ[T;T⁻¹] R a),
        ((negativeWord D R).commutes _).trans
          ((IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] R (NegativeBaseChange D R) a).symm.trans
            (g.commutes a).symm)⟩)
      (fun x y ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨add_mem hx hy, by
        have h := add_mem hx' hy'
        rw [← map_add] at h
        exact h⟩)
      (fun x y ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨mul_mem hx hy, by
        have h := mul_mem hx' hy'
        rw [← map_mul] at h
        exact h⟩) x.property
    exact h2.2

/-- Algebra homomorphisms from `R ⊗ U_A⁻` are determined by the images of the `Fᵢ^(n)`. -/
theorem negative_algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : NegativeBaseChange D R →ₐ[R] B}
    (h : ∀ i n, f (negativeDividedF D R i n) = g (negativeDividedF D R i n)) : f = g := by
  refine (AlgHom.cancel_right (negativeWord_surjective D R)).1 (FreeAlgebra.hom_ext ?_)
  ext ⟨i, n⟩
  simpa using h i n

/-! ### Homomorphisms with given values on the divided powers -/

variable {D R S}

/-- There is a homomorphism from `R ⊗ U_A⁻` to an `R`-algebra `B` with values `bᵢₙ` on the `Fᵢ^(n)`
exactly when the `bᵢₙ` satisfy every relation of the `Fᵢ^(n)`; it is then unique. -/
theorem existsUnique_negative_algHom_iff {B : Type*} [Ring B] [Algebra R B] {b : ι → ℕ → B} :
    (∃! f : NegativeBaseChange D R →ₐ[R] B, ∀ i n, f (negativeDividedF D R i n) = b i n) ↔
      ∀ p, negativeWord D R p = 0 → FreeAlgebra.lift R (fun q : ι × ℕ => b q.1 q.2) p = 0 := by
  refine ⟨fun ⟨f, hf, _⟩ p hp => ?_, fun h => ?_⟩
  · have h1 : FreeAlgebra.lift R (fun q : ι × ℕ => b q.1 q.2) = f.comp (negativeWord D R) := by
      ext ⟨i, n⟩
      simp [hf]
    rw [h1, AlgHom.comp_apply, hp, map_zero]
  · let F := RingHom.liftOfSurjective (negativeWord D R).toRingHom (negativeWord_surjective D R)
      ⟨(FreeAlgebra.lift R fun q : ι × ℕ => b q.1 q.2).toRingHom, h⟩
    have hF (p) : F (negativeWord D R p) = FreeAlgebra.lift R (fun q : ι × ℕ => b q.1 q.2) p :=
      RingHom.liftOfSurjective_comp_apply _ (negativeWord_surjective D R) ⟨_, h⟩ p
    let f : NegativeBaseChange D R →ₐ[R] B :=
      { F with commutes' := fun r => by simpa using hF (algebraMap R _ r) }
    have hf (i : ι) (n : ℕ) : f (negativeDividedF D R i n) = b i n := by
      have h1 : f (negativeDividedF D R i n) = F (negativeDividedF D R i n) := rfl
      rw [h1, ← negativeWord_ι, hF, FreeAlgebra.lift_ι_apply]
    exact ⟨f, hf, fun g hg => negative_algHom_ext D R fun i n => (hg i n).trans (hf i n).symm⟩

section TwoData

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [DecidableEq ι']
  {D' : CartanDatum ι' X' Y'}

/-- **Descent.** Let `R` be contained in `S` and `U_A⁻(D')` be flat over `ℤ[v, v⁻¹]`. If a
homomorphism `S ⊗ U_A⁻(D) → S ⊗ U_A⁻(D')` sends each `Fᵢ^(n)` to the image of an element `bᵢₙ` of
`R ⊗ U_A⁻(D')`, there is a unique homomorphism `R ⊗ U_A⁻(D) → R ⊗ U_A⁻(D')` that sends `Fᵢ^(n)` to
`bᵢₙ`. -/
theorem existsUnique_negative_algHom_of_map [FaithfulSMul R S]
    [Module.Flat ℤ[T;T⁻¹] (integralFormNegative D' (FractionRing ℤ[T;T⁻¹]))]
    {b : ι → ℕ → NegativeBaseChange D' R} (f : NegativeBaseChange D S →ₐ[S] NegativeBaseChange D' S)
    (hf : ∀ i n, f (negativeDividedF D S i n) = negativeMap D' R S (b i n)) :
    ∃! g : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R,
      ∀ i n, g (negativeDividedF D R i n) = b i n := by
  refine existsUnique_negative_algHom_iff.2 fun p hp => negativeMap_injective D' R S ?_
  have h : (negativeMap D' R S).comp (FreeAlgebra.lift R fun q : ι × ℕ => b q.1 q.2) =
      ((f.restrictScalars R).comp (negativeMap D R S)).comp (negativeWord D R) := by
    ext ⟨i, n⟩
    simp [hf]
  have h1 := DFunLike.congr_fun h p
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hp, map_zero] at h1
  rw [h1, map_zero]

variable (S) in
/-- The base change to `S` of a homomorphism `R ⊗ U_A⁻(D) → R ⊗ U_A⁻(D')`. -/
noncomputable def negativeBaseChangeMap
    (f : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R) :
    NegativeBaseChange D S →ₐ[S] NegativeBaseChange D' S :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    ((((negativeMap D' R S).comp f).restrictScalars ℤ[T;T⁻¹]).comp
      Algebra.TensorProduct.includeRight) fun s _ => by
        rw [Algebra.ofId_apply]
        exact Algebra.commute_algebraMap_left s _

/-- The base change of `f` has the images of the values of `f` as values on the `Fᵢ^(n)`. -/
theorem negativeBaseChangeMap_negativeDividedF
    (f : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R) (i : ι) (n : ℕ) :
    negativeBaseChangeMap S f (negativeDividedF D S i n) =
      negativeMap D' R S (f (negativeDividedF D R i n)) := by
  rw [negativeBaseChangeMap, negativeDividedF_def, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul, negativeDividedF_def]
  rfl

/-- The base change of `f` agrees with `f` on the image of `R ⊗ U_A⁻(D)`. -/
@[simp]
theorem negativeBaseChangeMap_negativeMap
    (f : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R) (u : NegativeBaseChange D R) :
    negativeBaseChangeMap S f (negativeMap D R S u) = negativeMap D' R S (f u) := by
  have h : ((negativeBaseChangeMap S f).restrictScalars R).comp (negativeMap D R S) =
      (negativeMap D' R S).comp f :=
    negative_algHom_ext D R fun i n => by simp [negativeBaseChangeMap_negativeDividedF]
  exact DFunLike.congr_fun h u

end TwoData

end TauCeti.QuantizedEnvelopingAlgebra

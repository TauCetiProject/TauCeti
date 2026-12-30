/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The negative half of the specialized integral form

For a commutative `ℤ[v, v⁻¹]`-algebra `R` this file studies the algebra `R ⊗ U_A⁻`, its generators
`Fᵢ^(n)`, and the maps from `R ⊗ U_A⁻` to `S ⊗ U_A` and `S ⊗ U_A⁻` for `R`-algebras `S`. The file
gives three ways to construct homomorphisms from `R ⊗ U_A⁻` with given values on the `Fᵢ^(n)`: from
the relations between the `Fᵢ^(n)`, from a homomorphism over an `R`-algebra, and by base change.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.NegativeBaseChange`: the algebra `R ⊗ U_A⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeDividedF`: the element `1 ⊗ Fᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeToForm`: the map `R ⊗ U_A⁻ → S ⊗ U_A`, for an
  `R`-algebra `S`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeMap`: the map `R ⊗ U_A⁻ → S ⊗ U_A⁻`, for an
  `R`-algebra `S`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeWord`: the words in the `Fᵢ^(n)`, as a map from
  a free algebra to `R ⊗ U_A⁻`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.negativeMap_injective`: if `R` is contained in `S` and
  `U_A⁻` is flat over `ℤ[v, v⁻¹]`, the map `R ⊗ U_A⁻ → S ⊗ U_A⁻` is injective.
* `TauCeti.QuantizedEnvelopingAlgebra.adjoin_range_negativeDividedF`: the `Fᵢ^(n)` generate
  `R ⊗ U_A⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.negative_algHom_ext`: homomorphisms from `R ⊗ U_A⁻` are
  determined by the images of the `Fᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_negative_algHom_iff`: elements `bᵢₙ` of an
  algebra are the images of the `Fᵢ^(n)` when they satisfy the relations of the `Fᵢ^(n)`.
* `AlgHom.existsUnique_negative_algHom_of_map_of_injective`: let `R ⊗ U_A⁻(D') → S ⊗ U_A⁻(D')` be
  injective. If a homomorphism of `R`-algebras `S ⊗ U_A⁻(D) → S ⊗ U_A⁻(D')` sends each `Fᵢ^(n)` to
  the image of an element `bᵢₙ` of `R ⊗ U_A⁻(D')`, then there is a unique homomorphism
  `R ⊗ U_A⁻(D) → R ⊗ U_A⁻(D')` that sends `Fᵢ^(n)` to `bᵢₙ`.
  `AlgHom.existsUnique_negative_algHom_of_map` is the case where `R` is contained in `S` and
  `U_A⁻(D')` is flat over `ℤ[v, v⁻¹]`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeBaseChangeMap`: the base change to `S` of a
  homomorphism `R ⊗ U_A⁻(D) → R ⊗ U_A⁻(D')`. `AlgHom.negativeBaseChangeMap_tmul` gives the values of
  the base change on pure tensors.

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

@[simp]
theorem negativeDividedF_zero (i : ι) : negativeDividedF D R i 0 = 1 := by
  rw [negativeDividedF_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (quantumDividedPower_zero _ _))

/-- The map `R ⊗ U_A⁻ → S ⊗ U_A`. -/
noncomputable def negativeToForm : NegativeBaseChange D R →ₐ[R] IntegralFormBaseChange D S :=
  Algebra.TensorProduct.map (Algebra.ofId R S)
    (Subalgebra.inclusion (integralFormNegative_le_integralForm D (FractionRing ℤ[T;T⁻¹])))

@[simp]
theorem negativeToForm_tmul (r : R) (x : integralFormNegative D (FractionRing ℤ[T;T⁻¹])) :
    negativeToForm D R S (r ⊗ₜ x) = algebraMap R S r ⊗ₜ
      Subalgebra.inclusion (integralFormNegative_le_integralForm D (FractionRing ℤ[T;T⁻¹])) x := by
  simp [negativeToForm, Algebra.ofId_apply]

/-- For `S = R`, the map `R ⊗ U_A⁻ → R ⊗ U_A` is the base change of the inclusion
`U_A⁻ → U_A`. -/
theorem negativeToForm_self : negativeToForm D R R = Algebra.TensorProduct.map (.id R R)
    (Subalgebra.inclusion (integralFormNegative_le_integralForm D (FractionRing ℤ[T;T⁻¹]))) :=
  Algebra.TensorProduct.ext' fun r x => by simp

@[simp]
theorem negativeToForm_negativeDividedF (i : ι) (n : ℕ) :
    negativeToForm D R S (negativeDividedF D R i n) = specializedDividedF D S i n := by
  rw [negativeDividedF_def, negativeToForm_tmul, map_one, specializedDividedF_def,
    Subalgebra.inclusion_mk]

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
@[simp]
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

/-- The `Fᵢ^(n)` generate `R ⊗ U_A⁻`. -/
theorem adjoin_range_negativeDividedF :
    Algebra.adjoin R (Set.range fun p : ι × ℕ => negativeDividedF D R p.1 p.2) = ⊤ := by
  have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R) _
    (Algebra.adjoin_range_eq_top_of_adjoin_range_coe_eq
      (fun p : ι × ℕ => ⟨_, quantumDividedPower_f_mem_integralFormNegative p.1 p.2⟩)
      (integralFormNegative_def D (FractionRing ℤ[T;T⁻¹])).symm)
  rw [← Set.range_comp] at h
  simpa only [negativeDividedF_def, Function.comp_def] using h

/-- The words in the divided powers `Fᵢ^(n)`, as a map from a free algebra. -/
noncomputable def negativeWord : FreeAlgebra R (ι × ℕ) →ₐ[R] NegativeBaseChange D R :=
  FreeAlgebra.lift R fun p => negativeDividedF D R p.1 p.2

@[simp]
theorem negativeWord_ι (i : ι) (n : ℕ) :
    negativeWord D R (FreeAlgebra.ι R (i, n)) = negativeDividedF D R i n := by
  simp [negativeWord]

/-- The words in the `Fᵢ^(n)` span `R ⊗ U_A⁻`. -/
theorem negativeWord_surjective : Function.Surjective (negativeWord D R) := by
  rw [← AlgHom.range_eq_top, negativeWord, ← Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  exact adjoin_range_negativeDividedF D R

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
theorem existsUnique_negative_algHom_iff {B : Type*} [Semiring B] [Algebra R B] {b : ι → ℕ → B} :
    (∃! f : NegativeBaseChange D R →ₐ[R] B, ∀ i n, f (negativeDividedF D R i n) = b i n) ↔
      ∀ p, negativeWord D R p = 0 → FreeAlgebra.lift R (fun q : ι × ℕ => b q.1 q.2) p = 0 := by
  -- `AlgHom.range_comp_right_of_surjective` needs a ring; an `R`-algebra is one.
  let : Ring B := Algebra.semiringToRing R
  have hb (f : NegativeBaseChange D R →ₐ[R] B) :
      f.comp (negativeWord D R) = FreeAlgebra.lift R (fun q : ι × ℕ => b q.1 q.2) ↔
        ∀ i n, f (negativeDividedF D R i n) = b i n :=
    ⟨fun h i n => by simpa using DFunLike.congr_fun h (FreeAlgebra.ι R (i, n)),
      fun h => FreeAlgebra.hom_ext (by ext ⟨i, n⟩; simp [h])⟩
  have h := Set.ext_iff.1 (AlgHom.range_comp_right_of_surjective (R := B) (negativeWord D R)
    (negativeWord_surjective D R)) (FreeAlgebra.lift R fun q : ι × ℕ => b q.1 q.2)
  simp only [Set.mem_range, hb] at h
  exact ⟨fun hf p hp => h.1 hf.exists p (RingHom.mem_ker.2 hp), fun hp =>
    existsUnique_of_exists_of_unique (h.2 fun p hp' => hp p (RingHom.mem_ker.1 hp'))
      fun f g hf hg => negative_algHom_ext D R fun i n => (hf i n).trans (hg i n).symm⟩

section TwoData

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [DecidableEq ι']
  {D' : CartanDatum ι' X' Y'}

/-- **Descent.** Let the map `R ⊗ U_A⁻(D') → S ⊗ U_A⁻(D')` be injective. If a homomorphism of
`R`-algebras `S ⊗ U_A⁻(D) → S ⊗ U_A⁻(D')` sends each `Fᵢ^(n)` to the image of an element `bᵢₙ` of
`R ⊗ U_A⁻(D')`, there is a unique homomorphism `R ⊗ U_A⁻(D) → R ⊗ U_A⁻(D')` that sends `Fᵢ^(n)` to
`bᵢₙ`. -/
theorem _root_.AlgHom.existsUnique_negative_algHom_of_map_of_injective
    {b : ι → ℕ → NegativeBaseChange D' R} (f : NegativeBaseChange D S →ₐ[R] NegativeBaseChange D' S)
    (hinj : Function.Injective (negativeMap D' R S))
    (hf : ∀ i n, f (negativeDividedF D S i n) = negativeMap D' R S (b i n)) :
    ∃! g : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R,
      ∀ i n, g (negativeDividedF D R i n) = b i n := by
  refine existsUnique_negative_algHom_iff.2 fun p hp => hinj ?_
  have h : (negativeMap D' R S).comp (FreeAlgebra.lift R fun q : ι × ℕ => b q.1 q.2) =
      (f.comp (negativeMap D R S)).comp (negativeWord D R) := by
    ext ⟨i, n⟩
    simp [hf]
  have h1 := DFunLike.congr_fun h p
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hp, map_zero] at h1
  rw [h1, map_zero]

/-- **Descent in the flat case.** Let `R` be contained in `S` and `U_A⁻(D')` be flat over
`ℤ[v, v⁻¹]`. If a homomorphism of `R`-algebras `S ⊗ U_A⁻(D) → S ⊗ U_A⁻(D')` sends each `Fᵢ^(n)` to
the image of an element `bᵢₙ` of `R ⊗ U_A⁻(D')`, there is a unique homomorphism
`R ⊗ U_A⁻(D) → R ⊗ U_A⁻(D')` that sends `Fᵢ^(n)` to `bᵢₙ`. -/
theorem _root_.AlgHom.existsUnique_negative_algHom_of_map [FaithfulSMul R S]
    [Module.Flat ℤ[T;T⁻¹] (integralFormNegative D' (FractionRing ℤ[T;T⁻¹]))]
    {b : ι → ℕ → NegativeBaseChange D' R} (f : NegativeBaseChange D S →ₐ[R] NegativeBaseChange D' S)
    (hf : ∀ i n, f (negativeDividedF D S i n) = negativeMap D' R S (b i n)) :
    ∃! g : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R,
      ∀ i n, g (negativeDividedF D R i n) = b i n :=
  f.existsUnique_negative_algHom_of_map_of_injective (negativeMap_injective D' R S) hf

variable (S) in
/-- The base change to `S` of a homomorphism `R ⊗ U_A⁻(D) → R ⊗ U_A⁻(D')`. -/
noncomputable def negativeBaseChangeMap
    (f : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R) :
    NegativeBaseChange D S →ₐ[S] NegativeBaseChange D' S :=
  AlgHom.liftEquiv ℤ[T;T⁻¹] S _ _
    ((((negativeMap D' R S).comp f).restrictScalars ℤ[T;T⁻¹]).comp
      Algebra.TensorProduct.includeRight)

/-- The base change of `f` sends `s ⊗ x` to `s` times the image of `f (1 ⊗ x)`. -/
@[simp]
theorem _root_.AlgHom.negativeBaseChangeMap_tmul
    (f : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R) (s : S)
    (x : integralFormNegative D (FractionRing ℤ[T;T⁻¹])) :
    negativeBaseChangeMap S f (s ⊗ₜ x) = s • negativeMap D' R S (f (1 ⊗ₜ x)) :=
  AlgHom.liftEquiv_tmul _ s x

/-- The base change of `f` has the images of the values of `f` as values on the `Fᵢ^(n)`. -/
@[simp]
theorem _root_.AlgHom.negativeBaseChangeMap_negativeDividedF
    (f : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R) (i : ι) (n : ℕ) :
    negativeBaseChangeMap S f (negativeDividedF D S i n) =
      negativeMap D' R S (f (negativeDividedF D R i n)) := by
  rw [negativeDividedF_def, f.negativeBaseChangeMap_tmul, one_smul, negativeDividedF_def]

/-- The base change of `f` agrees with `f` on the image of `R ⊗ U_A⁻(D)`. -/
@[simp]
theorem _root_.AlgHom.negativeBaseChangeMap_negativeMap
    (f : NegativeBaseChange D R →ₐ[R] NegativeBaseChange D' R) (u : NegativeBaseChange D R) :
    negativeBaseChangeMap S f (negativeMap D R S u) = negativeMap D' R S (f u) := by
  have h : ((negativeBaseChangeMap S f).restrictScalars R).comp (negativeMap D R S) =
      (negativeMap D' R S).comp f :=
    negative_algHom_ext D R fun i n => by simp
  exact DFunLike.congr_fun h u

end TwoData

end TauCeti.QuantizedEnvelopingAlgebra

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.LowArity
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
public import TauCeti.RingTheory.Idempotents.Corner.Peirce
import TauCeti.Algebra.BigOperators.Fin.Cut
import TauCeti.Data.Fin.Tuple.Update
import TauCeti.Data.Fintype.BigOperators

/-!
# Type `DA` bimodules with at most two algebra inputs

Type `DA` bimodules computed by hand, such as those of the Dehn twists of the torus, often have only
operations `δ¹₁`, `δ¹₂`, `δ¹₃`, with at most two algebra inputs. Their structure relations with five
or more inputs are then trivial, and the others are five explicit identities between matrices. This
file records this reduction, for families of the form `TauCeti.lowArityFamily c₀ c₁ c₂`, for each of
the relations of the theory:

* the structure relations of a type `DA` bimodule (`TauCeti.TypeDAStructure.ofLowArity`);
* compatibility with right idempotents, strict unitality and balancing;
* the differential of a morphism, hence the relations of homomorphisms and homotopies
  (`TauCeti.TypeDAStructure.morphismDifferential_lowArityFamily`, `TauCeti.TypeDAHom.ofLowArity`,
  `TauCeti.TypeDAHom.Homotopy.ofLowArity`);
* composites of homomorphisms (`TauCeti.TypeDAHom.comp_coeff_eq_lowArityFamily`), and homotopies
  from a composite to the identity
  (`TauCeti.TypeDAHom.morphismDifferential_lowArityFamily_eq_comp_add_id`);
* box tensor products over the idempotents
  (`TauCeti.TypeDAStructure.boxTensorTypeDA_coeff_eq_lowArityFamily`).

For the box tensor products, if `P` has operations with at most two algebra inputs, the sum over
cuts and paths defining the operations of `P ⊠ Q` has terms with no block, one block or two blocks
(`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_add_of_coeff_eq_zero`).

## Main definitions

* `TauCeti.TypeDAStructure.ofLowArity`, `TauCeti.TypeDAHom.ofLowArity`,
  `TauCeti.TypeDAHom.Homotopy.ofLowArity`: the type `DA` bimodule, homomorphism and homotopy with
  given components with at most two algebra inputs.

## Main results

* `TauCeti.isRightIdemCompatibleFamily_lowArityFamily`,
  `TauCeti.TypeDAStructure.isStrictlyUnital_of_coeff_eq_lowArityFamily`,
  `TauCeti.TypeDAStructure.isIdemBalanced_of_coeff_eq_lowArityFamily`: the behaviour of the
  idempotents.
* `TauCeti.TypeDAStructure.morphismDifferential_lowArityFamily`,
  `TauCeti.TypeDAStructure.morphismDifferential_lowArityFamily_eq_zero`: the differential of a
  morphism.
* `TauCeti.TypeDAStructure.identity_coeff_eq_lowArityFamily`: the identity bimodule.
* `TauCeti.TypeDAHom.comp_coeff_eq_lowArityFamily`,
  `TauCeti.TypeDAHom.comp_eq_id_of_coeff_eq_lowArityFamily`: composites.
* `TauCeti.TypeDAHom.morphismDifferential_lowArityFamily_eq_comp_add_id`,
  `TauCeti.TypeDAHom.Homotopy.isRightIdemCompatibleFamily_and_coeff_eq_zero_of_two_le`: homotopy
  equivalences.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_eq_add_of_coeff_eq_zero`,
  `TauCeti.TypeDAStructure.boxTensorTypeDA_coeff_eq_lowArityFamily`: box tensor products.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type `DA` bimodules, their morphisms and homotopies) and §2.3 (their box tensor products).
-/

public section

open Finset

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-! ### The terms of the relations of a family with at most two inputs -/

section Terms

variable {V : Type*} [AddCommGroup V] [Module R V] (c₀ : V) (c₁ : A →ₗ[R] V)
  (c₂ : A →ₗ[R] A →ₗ[R] V) (d : A →ₗ[R] A)

private theorem ungradedStasheffDiff_lowArityFamily_one (a : Fin 1 → A) :
    ungradedStasheffDiff (lowArityFamily c₀ c₁ c₂) d 1 a = c₁ (d (a 0)) := by
  simp [ungradedStasheffDiff_def]

private theorem ungradedStasheffDiff_lowArityFamily_two (a : Fin 2 → A) :
    ungradedStasheffDiff (lowArityFamily c₀ c₁ c₂) d 2 a =
      c₂ (d (a 0)) (a 1) + c₂ (a 0) (d (a 1)) := by
  simp [ungradedStasheffDiff_def, Fin.sum_univ_two]

private theorem ungradedStasheffDiff_lowArityFamily_eq_zero {n : ℕ} (hn : 3 ≤ n) (a : Fin n → A) :
    ungradedStasheffDiff (lowArityFamily c₀ c₁ c₂) d n a = 0 := by
  simp [ungradedStasheffDiff_def, lowArityFamily_eq_zero c₀ c₁ c₂ hn]

private theorem ungradedStasheffMul_lowArityFamily_two (a : Fin 2 → A) :
    ungradedStasheffMul (lowArityFamily c₀ c₁ c₂) 2 a = c₁ (a 0 * a 1) := by
  simp [ungradedStasheffMul_succ, Fin.contractNth]

private theorem ungradedStasheffMul_lowArityFamily_three (a : Fin 3 → A) :
    ungradedStasheffMul (lowArityFamily c₀ c₁ c₂) 3 a =
      c₂ (a 0 * a 1) (a 2) + c₂ (a 0) (a 1 * a 2) := by
  simp [ungradedStasheffMul_succ, Fin.sum_univ_two, Fin.contractNth]

private theorem ungradedStasheffMul_lowArityFamily_eq_zero {n : ℕ} (hn : 4 ≤ n) (a : Fin n → A) :
    ungradedStasheffMul (lowArityFamily c₀ c₁ c₂) n a = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [ungradedStasheffMul_succ]

end Terms

/-! ### Idempotents -/

section Idem

variable {Y Y' T : Type*} {ιA : T → A}

private theorem mul_lowArityFamily {c₀ : Matrix Y Y' B} {c₁ : A →ₗ[R] Matrix Y Y' B}
    {c₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B} {x : Y → B} (h₀ : ∀ y y', x y * c₀ y y' = c₀ y y')
    (h₁ : ∀ a y y', x y * c₁ a y y' = c₁ a y y') (h₂ : ∀ a b y y', x y * c₂ a b y y' = c₂ a b y y')
    (n : ℕ) (a : Fin n → A) (y : Y) (y' : Y') :
    x y * lowArityFamily c₀ c₁ c₂ n a y y' = lowArityFamily c₀ c₁ c₂ n a y y' := by
  match n with
  | 0 => simpa using h₀ y y'
  | 1 => simpa using h₁ _ y y'
  | 2 => simpa using h₂ _ _ y y'
  | n + 3 => simp

private theorem lowArityFamily_mul {c₀ : Matrix Y Y' B} {c₁ : A →ₗ[R] Matrix Y Y' B}
    {c₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B} {x : Y' → B} (h₀ : ∀ y y', c₀ y y' * x y' = c₀ y y')
    (h₁ : ∀ a y y', c₁ a y y' * x y' = c₁ a y y')
    (h₂ : ∀ a b y y', c₂ a b y y' * x y' = c₂ a b y y')
    (n : ℕ) (a : Fin n → A) (y : Y) (y' : Y') :
    lowArityFamily c₀ c₁ c₂ n a y y' * x y' = lowArityFamily c₀ c₁ c₂ n a y y' := by
  match n with
  | 0 => simpa using h₀ y y'
  | 1 => simpa using h₁ _ y y'
  | 2 => simpa using h₂ _ _ y y'
  | n + 3 => simp

/-- A family with at most two algebra inputs is compatible with right idempotents if the
constant preserves the right idempotents, and the linear and the bilinear member only see the
summand of their last input at the right idempotent of the target. -/
theorem isRightIdemCompatibleFamily_lowArityFamily {c₀ : Matrix Y Y' B}
    {c₁ : A →ₗ[R] Matrix Y Y' B} {c₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B} {idemA : Y → T}
    {idemA' : Y' → T} (h₀ : ∀ y y', idemA y ≠ idemA' y' → c₀ y y' = 0)
    (h₁ : ∀ a y y', c₁ (a * ιA (idemA' y')) y y' = c₁ a y y')
    (h₂ : ∀ a b y y', c₂ a (b * ιA (idemA' y')) y y' = c₂ a b y y') :
    IsRightIdemCompatibleFamily (lowArityFamily c₀ c₁ c₂) ιA idemA idemA' where
  coeff_zero_eq_zero a y y' h := by simpa using h₀ y y' h
  coeff_update_last_mul n a y y' := by
    match n with
    | 0 => simpa using h₁ (a 0) y y'
    | 1 => simpa [Fin.last] using h₂ (a 0) (a 1) y y'
    | n + 2 => simp

variable {S : Type*} {ιB : S → B} [Fintype Y] {P : TypeDAStructure dA dB ιB Y}
  {c₀ : Matrix Y Y B} {c₁ : A →ₗ[R] Matrix Y Y B} {c₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B}
  {idemA : Y → T}

/-- A type `DA` bimodule with at most two algebra inputs is strictly unital if the idempotents act
through `δ¹₂` as units, and `δ¹₃` vanishes when one of its inputs is an idempotent. -/
theorem TypeDAStructure.isStrictlyUnital_of_coeff_eq_lowArityFamily [DecidableEq Y] [DecidableEq T]
    (hP : P.coeff = lowArityFamily c₀ c₁ c₂)
    (h₁ : ∀ s y y', c₁ (ιA s) y y' = if y = y' ∧ idemA y = s then ιB (P.idem y) else 0)
    (h₂ : ∀ a s, c₂ a (ιA s) = 0) (h₂' : ∀ s b, c₂ (ιA s) b = 0) :
    P.IsStrictlyUnital ιA idemA where
  coeff_one_apply s y y' := by simpa [hP] using h₁ s y y'
  coeff_eq_zero {n} hn a i s hi := by
    match n, hn with
    | 2, _ =>
      rw [hP, lowArityFamily_two]
      fin_cases i
      · exact (congrArg (c₂ · (a 1)) hi).trans (h₂' s _)
      · exact (congrArg (c₂ (a 0)) hi).trans (h₂ _ s)
    | n + 3, _ => simp [hP]

/-- A type `DA` bimodule with at most two algebra inputs is balanced over the idempotents if `δ¹₂`
and `δ¹₃` only see the summand of their first input at the right idempotent of the source, and an
idempotent passes from the first input of `δ¹₃` to the second. -/
theorem TypeDAStructure.isIdemBalanced_of_coeff_eq_lowArityFamily
    (hP : P.coeff = lowArityFamily c₀ c₁ c₂)
    (h₁ : ∀ a y y', c₁ (ιA (idemA y) * a) y y' = c₁ a y y')
    (h₂ : ∀ a b y y', c₂ (ιA (idemA y) * a) b y y' = c₂ a b y y')
    (h₂' : ∀ a b s, c₂ (a * ιA s) b = c₂ a (ιA s * b)) : P.IsIdemBalanced ιA idemA where
  coeff_update_zero_idem_mul n a y y' := by
    match n with
    | 0 => simpa [hP] using h₁ (a 0) y y'
    | 1 => simpa [hP] using h₂ (a 0) (a 1) y y'
    | n + 2 => simp [hP]
  coeff_update_mul_idem n a i s := by
    match n with
    | 0 => exact i.elim0
    | 1 =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simpa [hP] using h₂' (a 0) (a 1) s
    | n + 2 => simp [hP]

end Idem

/-! ### Type `DA` bimodules and the differential of their morphisms -/

namespace TypeDAStructure

variable {S Y Y' : Type*} {ιB : S → B} [Fintype Y]

/-- The type `DA` bimodule with generators `Y` and operations `δ¹₁ = c₀`, `δ¹₂ = c₁` and
`δ¹₃ = c₂`, and no operations with more algebra inputs. Its structure relations are the five
relations `rel₀`, …, `rel₄` with at most four algebra inputs; the others hold trivially. -/
def ofLowArity (idem : Y → S) (c₀ : Matrix Y Y B) (c₁ : A →ₗ[R] Matrix Y Y B)
    (c₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B)
    (idem_mul₀ : ∀ y y', ιB (idem y) * c₀ y y' = c₀ y y')
    (idem_mul₁ : ∀ a y y', ιB (idem y) * c₁ a y y' = c₁ a y y')
    (idem_mul₂ : ∀ a b y y', ιB (idem y) * c₂ a b y y' = c₂ a b y y')
    (mul_idem₀ : ∀ y y', c₀ y y' * ιB (idem y') = c₀ y y')
    (mul_idem₁ : ∀ a y y', c₁ a y y' * ιB (idem y') = c₁ a y y')
    (mul_idem₂ : ∀ a b y y', c₂ a b y y' * ιB (idem y') = c₂ a b y y')
    (rel₀ : c₀ * c₀ + c₀.map dB = 0)
    (rel₁ : ∀ a, c₀ * c₁ a + c₁ a * c₀ + (c₁ a).map dB + c₁ (dA a) = 0)
    (rel₂ : ∀ a b, c₀ * c₂ a b + c₁ a * c₁ b + c₂ a b * c₀ + (c₂ a b).map dB +
      (c₂ (dA a) b + c₂ a (dA b)) + c₁ (a * b) = 0)
    (rel₃ : ∀ a b c, c₁ a * c₂ b c + c₂ a b * c₁ c + (c₂ (a * b) c + c₂ a (b * c)) = 0)
    (rel₄ : ∀ a b c d, c₂ a b * c₂ c d = 0) : TypeDAStructure dA dB ιB Y where
  idem := idem
  coeff := lowArityFamily c₀ c₁ c₂
  idem_mul_coeff := mul_lowArityFamily (x := fun y => ιB (idem y)) idem_mul₀ idem_mul₁ idem_mul₂
  coeff_mul_idem := lowArityFamily_mul (x := fun y => ιB (idem y)) mul_idem₀ mul_idem₁ mul_idem₂
  stasheff n a := by
    rw [typeDAComp_def]
    match n with
    | 0 =>
      rw [sum_cut_zero fun i j b b' => lowArityFamily c₀ c₁ c₂ i b * lowArityFamily c₀ c₁ c₂ j b']
      simpa [ungradedStasheffDiff_def] using rel₀
    | 1 =>
      rw [sum_cut_one fun i j b b' => lowArityFamily c₀ c₁ c₂ i b * lowArityFamily c₀ c₁ c₂ j b',
        ungradedStasheffDiff_lowArityFamily_one]
      simpa [ungradedStasheffMul_succ] using rel₁ (a 0)
    | 2 =>
      rw [sum_cut_two fun i j b b' => lowArityFamily c₀ c₁ c₂ i b * lowArityFamily c₀ c₁ c₂ j b',
        ungradedStasheffDiff_lowArityFamily_two, ungradedStasheffMul_lowArityFamily_two]
      simpa using rel₂ (a 0) (a 1)
    | 3 =>
      rw [sum_cut_three fun i j b b' => lowArityFamily c₀ c₁ c₂ i b * lowArityFamily c₀ c₁ c₂ j b',
        ungradedStasheffDiff_lowArityFamily_eq_zero _ _ _ _ le_rfl,
        ungradedStasheffMul_lowArityFamily_three]
      simpa using rel₃ (a 0) (a 1) (a 2)
    | 4 =>
      rw [sum_cut_four fun i j b b' => lowArityFamily c₀ c₁ c₂ i b * lowArityFamily c₀ c₁ c₂ j b',
        ungradedStasheffDiff_lowArityFamily_eq_zero _ _ _ _ (by omega),
        ungradedStasheffMul_lowArityFamily_eq_zero _ _ _ le_rfl]
      simpa using rel₄ (a 0) (a 1) (a 2) (a 3)
    | n + 5 =>
      rw [sum_cut_eq_zero
          (fun i j b b' => lowArityFamily c₀ c₁ c₂ i b * lowArityFamily c₀ c₁ c₂ j b')
          (fun i j b b' hi => by simp [lowArityFamily_eq_zero c₀ c₁ c₂ hi])
          (fun i j b b' hj => by simp [lowArityFamily_eq_zero c₀ c₁ c₂ hj]) (by omega),
        ungradedStasheffDiff_lowArityFamily_eq_zero _ _ _ _ (by omega),
        ungradedStasheffMul_lowArityFamily_eq_zero _ _ _ (by omega)]
      simp

section OfLowArity

variable {idem : Y → S} {c₀ : Matrix Y Y B} {c₁ : A →ₗ[R] Matrix Y Y B}
    {c₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B}
    {idem_mul₀ : ∀ y y', ιB (idem y) * c₀ y y' = c₀ y y'}
    {idem_mul₁ : ∀ a y y', ιB (idem y) * c₁ a y y' = c₁ a y y'}
    {idem_mul₂ : ∀ a b y y', ιB (idem y) * c₂ a b y y' = c₂ a b y y'}
    {mul_idem₀ : ∀ y y', c₀ y y' * ιB (idem y') = c₀ y y'}
    {mul_idem₁ : ∀ a y y', c₁ a y y' * ιB (idem y') = c₁ a y y'}
    {mul_idem₂ : ∀ a b y y', c₂ a b y y' * ιB (idem y') = c₂ a b y y'}
    {rel₀ : c₀ * c₀ + c₀.map dB = 0}
    {rel₁ : ∀ a, c₀ * c₁ a + c₁ a * c₀ + (c₁ a).map dB + c₁ (dA a) = 0}
    {rel₂ : ∀ a b, c₀ * c₂ a b + c₁ a * c₁ b + c₂ a b * c₀ + (c₂ a b).map dB +
      (c₂ (dA a) b + c₂ a (dA b)) + c₁ (a * b) = 0}
    {rel₃ : ∀ a b c, c₁ a * c₂ b c + c₂ a b * c₁ c + (c₂ (a * b) c + c₂ a (b * c)) = 0}
    {rel₄ : ∀ a b c d, c₂ a b * c₂ c d = 0}

@[simp]
theorem ofLowArity_idem (y : Y) :
    (ofLowArity idem c₀ c₁ c₂ idem_mul₀ idem_mul₁ idem_mul₂ mul_idem₀ mul_idem₁ mul_idem₂ rel₀ rel₁
      rel₂ rel₃ rel₄ : TypeDAStructure dA dB ιB Y).idem y = idem y :=
  (rfl)

@[simp]
theorem ofLowArity_coeff :
    (ofLowArity idem c₀ c₁ c₂ idem_mul₀ idem_mul₁ idem_mul₂ mul_idem₀ mul_idem₁ mul_idem₂ rel₀ rel₁
      rel₂ rel₃ rel₄ : TypeDAStructure dA dB ιB Y).coeff = lowArityFamily c₀ c₁ c₂ :=
  (rfl)

end OfLowArity

/-- **The identity bimodule**, as a family with at most two algebra inputs: its only operation is
`δ¹₂`, the matrix of blocks. -/
theorem identity_coeff_eq_lowArityFamily [CharP R 2] {ι : Y → A} (hd : IsUngradedDGAlgebra dA)
    (hι : ∀ s, dA (ι s) = 0) (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1) :
    (identity ι hd hι hιι hsum).coeff = lowArityFamily 0 (blockLinear ι) 0 := by
  refine funext fun n => MultilinearMap.ext fun a => ?_
  match n with
  | 0 | 2 | n + 3 => simp [identity_coeff_eq_zero]
  | 1 => exact Matrix.ext fun s t => by simp

section MorphismDifferential

variable [Fintype Y'] {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  {p₀ : Matrix Y Y B} {p₁ : A →ₗ[R] Matrix Y Y B} {p₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B}
  {p'₀ : Matrix Y' Y' B} {p'₁ : A →ₗ[R] Matrix Y' Y' B} {p'₂ : A →ₗ[R] A →ₗ[R] Matrix Y' Y' B}
  {f₀ : Matrix Y Y' B} {f₁ : A →ₗ[R] Matrix Y Y' B} {f₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B}
  {e₀ : Matrix Y Y' B} {e₁ : A →ₗ[R] Matrix Y Y' B} {e₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B}

/-- **The differential of a morphism with at most two algebra inputs.** If the operations of `P`
and `P'` and the components of `f` have at most two algebra inputs, then the differential of `f` is
the family `e` with at most two algebra inputs as soon as this holds for at most four inputs, which
are the five relations `h₀`, …, `h₄`. For `e = g + g'` this says that `f` is a homotopy from `g` to
`g'`. -/
theorem morphismDifferential_lowArityFamily (hP : P.coeff = lowArityFamily p₀ p₁ p₂)
    (hP' : P'.coeff = lowArityFamily p'₀ p'₁ p'₂)
    (h₀ : p₀ * f₀ + f₀ * p'₀ + f₀.map dB = e₀)
    (h₁ : ∀ a, p₀ * f₁ a + f₀ * p'₁ a + (p₁ a * f₀ + f₁ a * p'₀) + (f₁ a).map dB +
      f₁ (dA a) = e₁ a)
    (h₂ : ∀ a b, p₀ * f₂ a b + f₀ * p'₂ a b + (p₁ a * f₁ b + f₁ a * p'₁ b) +
      (p₂ a b * f₀ + f₂ a b * p'₀) + (f₂ a b).map dB + (f₂ (dA a) b + f₂ a (dA b)) +
      f₁ (a * b) = e₂ a b)
    (h₃ : ∀ a b c, p₁ a * f₂ b c + f₁ a * p'₂ b c + (p₂ a b * f₁ c + f₂ a b * p'₁ c) +
      (f₂ (a * b) c + f₂ a (b * c)) = 0)
    (h₄ : ∀ a b c d, p₂ a b * f₂ c d + f₂ a b * p'₂ c d = 0) (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential P' (lowArityFamily f₀ f₁ f₂) n a = lowArityFamily e₀ e₁ e₂ n a := by
  let F (i j : ℕ) (b : Fin i → A) (b' : Fin j → A) : Matrix Y Y' B :=
    lowArityFamily p₀ p₁ p₂ i b * lowArityFamily f₀ f₁ f₂ j b' +
      lowArityFamily f₀ f₁ f₂ i b * lowArityFamily p'₀ p'₁ p'₂ j b'
  rw [morphismDifferential_def, hP, hP']
  match n with
  | 0 =>
    rw [sum_cut_zero F]
    simpa [F, ungradedStasheffDiff_def] using h₀
  | 1 =>
    rw [sum_cut_one F, ungradedStasheffDiff_lowArityFamily_one]
    simpa [F, ungradedStasheffMul_succ] using h₁ (a 0)
  | 2 =>
    rw [sum_cut_two F, ungradedStasheffDiff_lowArityFamily_two,
      ungradedStasheffMul_lowArityFamily_two]
    simpa [F] using h₂ (a 0) (a 1)
  | 3 =>
    rw [sum_cut_three F, ungradedStasheffDiff_lowArityFamily_eq_zero _ _ _ _ le_rfl,
      ungradedStasheffMul_lowArityFamily_three]
    simpa [F] using h₃ (a 0) (a 1) (a 2)
  | 4 =>
    rw [sum_cut_four F, ungradedStasheffDiff_lowArityFamily_eq_zero _ _ _ _ (by omega),
      ungradedStasheffMul_lowArityFamily_eq_zero _ _ _ le_rfl]
    simpa [F] using h₄ (a 0) (a 1) (a 2) (a 3)
  | n + 5 =>
    rw [sum_cut_eq_zero F
        (fun i j b b' hi => by simp [F, lowArityFamily_eq_zero _ _ _ hi])
        (fun i j b b' hj => by simp [F, lowArityFamily_eq_zero _ _ _ hj]) (by omega),
      ungradedStasheffDiff_lowArityFamily_eq_zero _ _ _ _ (by omega),
      ungradedStasheffMul_lowArityFamily_eq_zero _ _ _ (by omega)]
    simp

/-- **The relations of a homomorphism with at most two algebra inputs.** If the operations of `P`
and `P'` and the components of `f` have at most two algebra inputs, then the differential of `f`
vanishes as soon as it does on at most four inputs, which are the five relations `h₀`, …, `h₄`. -/
theorem morphismDifferential_lowArityFamily_eq_zero (hP : P.coeff = lowArityFamily p₀ p₁ p₂)
    (hP' : P'.coeff = lowArityFamily p'₀ p'₁ p'₂)
    (h₀ : p₀ * f₀ + f₀ * p'₀ + f₀.map dB = 0)
    (h₁ : ∀ a, p₀ * f₁ a + f₀ * p'₁ a + (p₁ a * f₀ + f₁ a * p'₀) + (f₁ a).map dB +
      f₁ (dA a) = 0)
    (h₂ : ∀ a b, p₀ * f₂ a b + f₀ * p'₂ a b + (p₁ a * f₁ b + f₁ a * p'₁ b) +
      (p₂ a b * f₀ + f₂ a b * p'₀) + (f₂ a b).map dB + (f₂ (dA a) b + f₂ a (dA b)) +
      f₁ (a * b) = 0)
    (h₃ : ∀ a b c, p₁ a * f₂ b c + f₁ a * p'₂ b c + (p₂ a b * f₁ c + f₂ a b * p'₁ c) +
      (f₂ (a * b) c + f₂ a (b * c)) = 0)
    (h₄ : ∀ a b c d, p₂ a b * f₂ c d + f₂ a b * p'₂ c d = 0) (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential P' (lowArityFamily f₀ f₁ f₂) n a = 0 := by
  rw [morphismDifferential_lowArityFamily hP hP' (e₀ := 0) (e₁ := 0) (e₂ := 0) h₀ h₁ h₂ h₃ h₄,
    lowArityFamily_zero_zero_zero, zero_apply]

end MorphismDifferential

end TypeDAStructure

/-! ### Homomorphisms and homotopies -/

namespace TypeDAHom

variable {S Y Y' Y'' : Type*} {ιB : S → B} [Fintype Y] [Fintype Y'] [Fintype Y'']
  {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  {P'' : TypeDAStructure dA dB ιB Y''}

/-- The homomorphism of type `DA` bimodules with components `f¹₁ = f₀`, `f¹₂ = f₁` and `f¹₃ = f₂`,
and no components with more algebra inputs. The relations are those of its differential
(`TauCeti.TypeDAStructure.morphismDifferential_lowArityFamily_eq_zero`). -/
def ofLowArity (f₀ : Matrix Y Y' B) (f₁ : A →ₗ[R] Matrix Y Y' B)
    (f₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B)
    (idem_mul₀ : ∀ y y', ιB (P.idem y) * f₀ y y' = f₀ y y')
    (idem_mul₁ : ∀ a y y', ιB (P.idem y) * f₁ a y y' = f₁ a y y')
    (idem_mul₂ : ∀ a b y y', ιB (P.idem y) * f₂ a b y y' = f₂ a b y y')
    (mul_idem₀ : ∀ y y', f₀ y y' * ιB (P'.idem y') = f₀ y y')
    (mul_idem₁ : ∀ a y y', f₁ a y y' * ιB (P'.idem y') = f₁ a y y')
    (mul_idem₂ : ∀ a b y y', f₂ a b y y' * ιB (P'.idem y') = f₂ a b y y')
    (rel : ∀ n a, P.morphismDifferential P' (lowArityFamily f₀ f₁ f₂) n a =
      0) : TypeDAHom P P' where
  coeff := lowArityFamily f₀ f₁ f₂
  idem_mul_coeff := mul_lowArityFamily (x := fun y => ιB (P.idem y)) idem_mul₀ idem_mul₁ idem_mul₂
  coeff_mul_idem := lowArityFamily_mul (x := fun y => ιB (P'.idem y)) mul_idem₀ mul_idem₁ mul_idem₂
  morphismDifferential_eq_zero := rel

@[simp]
theorem ofLowArity_coeff {f₀ : Matrix Y Y' B} {f₁ : A →ₗ[R] Matrix Y Y' B}
    {f₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B}
    {idem_mul₀ : ∀ y y', ιB (P.idem y) * f₀ y y' = f₀ y y'}
    {idem_mul₁ : ∀ a y y', ιB (P.idem y) * f₁ a y y' = f₁ a y y'}
    {idem_mul₂ : ∀ a b y y', ιB (P.idem y) * f₂ a b y y' = f₂ a b y y'}
    {mul_idem₀ : ∀ y y', f₀ y y' * ιB (P'.idem y') = f₀ y y'}
    {mul_idem₁ : ∀ a y y', f₁ a y y' * ιB (P'.idem y') = f₁ a y y'}
    {mul_idem₂ : ∀ a b y y', f₂ a b y y' * ιB (P'.idem y') = f₂ a b y y'}
    {rel : ∀ n a, P.morphismDifferential P' (lowArityFamily f₀ f₁ f₂) n a =
      0} :
    (ofLowArity f₀ f₁ f₂ idem_mul₀ idem_mul₁ idem_mul₂ mul_idem₀ mul_idem₁ mul_idem₂ rel).coeff =
      lowArityFamily f₀ f₁ f₂ :=
  (rfl)

/-- **Composites of homomorphisms with at most two algebra inputs.** The composite `g ∘ f` is the
family `e` with at most two algebra inputs as soon as this holds for at most four inputs. -/
theorem comp_coeff_eq_lowArityFamily [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
    {g : TypeDAHom P' P''} {f : TypeDAHom P P'}
    {f₀ : Matrix Y Y' B} {f₁ : A →ₗ[R] Matrix Y Y' B} {f₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B}
    {g₀ : Matrix Y' Y'' B} {g₁ : A →ₗ[R] Matrix Y' Y'' B} {g₂ : A →ₗ[R] A →ₗ[R] Matrix Y' Y'' B}
    {e₀ : Matrix Y Y'' B} {e₁ : A →ₗ[R] Matrix Y Y'' B} {e₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y'' B}
    (hf : f.coeff = lowArityFamily f₀ f₁ f₂) (hg : g.coeff = lowArityFamily g₀ g₁ g₂)
    (h₀ : f₀ * g₀ = e₀) (h₁ : ∀ a, f₀ * g₁ a + f₁ a * g₀ = e₁ a)
    (h₂ : ∀ a b, f₀ * g₂ a b + f₁ a * g₁ b + f₂ a b * g₀ = e₂ a b)
    (h₃ : ∀ a b c, f₁ a * g₂ b c + f₂ a b * g₁ c = 0)
    (h₄ : ∀ a b c d, f₂ a b * g₂ c d = 0) :
    (g.comp f hdB).coeff = lowArityFamily e₀ e₁ e₂ := by
  refine funext fun n => MultilinearMap.ext fun a => ?_
  let F (i j : ℕ) (b : Fin i → A) (b' : Fin j → A) : Matrix Y Y'' B :=
    lowArityFamily f₀ f₁ f₂ i b * lowArityFamily g₀ g₁ g₂ j b'
  rw [comp_coeff_apply, hf, hg]
  match n with
  | 0 =>
    rw [sum_cut_zero F]
    simpa [F] using h₀
  | 1 =>
    rw [sum_cut_one F]
    simpa [F] using h₁ (a 0)
  | 2 =>
    rw [sum_cut_two F]
    simpa [F] using h₂ (a 0) (a 1)
  | 3 =>
    rw [sum_cut_three F]
    simpa [F] using h₃ (a 0) (a 1) (a 2)
  | 4 =>
    rw [sum_cut_four F]
    simpa [F] using h₄ (a 0) (a 1) (a 2) (a 3)
  | n + 5 =>
    rw [sum_cut_eq_zero F
      (fun i j b b' hi => by simp [F, lowArityFamily_eq_zero _ _ _ hi])
      (fun i j b b' hj => by simp [F, lowArityFamily_eq_zero _ _ _ hj]) (by omega),
      lowArityFamily_add_three, zero_apply]

/-- The identity homomorphism, as a family with at most two algebra inputs. -/
theorem id_coeff_eq_lowArityFamily [DecidableEq Y] [CharP R 2]
    (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0) :
    (id P hι hdι).coeff = lowArityFamily (Matrix.diagonal fun y => ιB (P.idem y)) 0 0 := by
  refine funext fun n => MultilinearMap.ext fun a => ?_
  rw [id_coeff_apply]
  match n with
  | 0 | 1 | 2 | n + 3 => simp

/-- The homotopy between homomorphisms of type `DA` bimodules with components `h₀`, `h₁` and `h₂`,
and no components with more algebra inputs. -/
def Homotopy.ofLowArity {f g : TypeDAHom P P'} (h₀ : Matrix Y Y' B) (h₁ : A →ₗ[R] Matrix Y Y' B)
    (h₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B)
    (idem_mul₀ : ∀ y y', ιB (P.idem y) * h₀ y y' = h₀ y y')
    (idem_mul₁ : ∀ a y y', ιB (P.idem y) * h₁ a y y' = h₁ a y y')
    (idem_mul₂ : ∀ a b y y', ιB (P.idem y) * h₂ a b y y' = h₂ a b y y')
    (mul_idem₀ : ∀ y y', h₀ y y' * ιB (P'.idem y') = h₀ y y')
    (mul_idem₁ : ∀ a y y', h₁ a y y' * ιB (P'.idem y') = h₁ a y y')
    (mul_idem₂ : ∀ a b y y', h₂ a b y y' * ιB (P'.idem y') = h₂ a b y y')
    (rel : ∀ n a, P.morphismDifferential P' (lowArityFamily h₀ h₁ h₂) n a =
      f.coeff n a + g.coeff n a) : f.Homotopy g where
  coeff := lowArityFamily h₀ h₁ h₂
  idem_mul_coeff := mul_lowArityFamily (x := fun y => ιB (P.idem y)) idem_mul₀ idem_mul₁ idem_mul₂
  coeff_mul_idem := lowArityFamily_mul (x := fun y => ιB (P'.idem y)) mul_idem₀ mul_idem₁ mul_idem₂
  morphismDifferential_eq := rel

@[simp]
theorem Homotopy.ofLowArity_coeff {f g : TypeDAHom P P'} {h₀ : Matrix Y Y' B}
    {h₁ : A →ₗ[R] Matrix Y Y' B} {h₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B}
    {idem_mul₀ : ∀ y y', ιB (P.idem y) * h₀ y y' = h₀ y y'}
    {idem_mul₁ : ∀ a y y', ιB (P.idem y) * h₁ a y y' = h₁ a y y'}
    {idem_mul₂ : ∀ a b y y', ιB (P.idem y) * h₂ a b y y' = h₂ a b y y'}
    {mul_idem₀ : ∀ y y', h₀ y y' * ιB (P'.idem y') = h₀ y y'}
    {mul_idem₁ : ∀ a y y', h₁ a y y' * ιB (P'.idem y') = h₁ a y y'}
    {mul_idem₂ : ∀ a b y y', h₂ a b y y' * ιB (P'.idem y') = h₂ a b y y'}
    {rel : ∀ n a, P.morphismDifferential P' (lowArityFamily h₀ h₁ h₂) n a =
      f.coeff n a + g.coeff n a} :
    (ofLowArity h₀ h₁ h₂ idem_mul₀ idem_mul₁ idem_mul₂ mul_idem₀ mul_idem₁ mul_idem₂
      rel).coeff = lowArityFamily h₀ h₁ h₂ :=
  (rfl)

section Equivalence

variable [CharP R 2] {hdB : IsUngradedDGAlgebra dB} {hι : ∀ s, IsIdempotentElem (ιB s)}
  {hdι : ∀ s, dB (ιB s) = 0} {f : TypeDAHom P P'} {g : TypeDAHom P' P}
  {f₀ : Matrix Y Y' B} {f₁ : A →ₗ[R] Matrix Y Y' B} {f₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y' B}
  {g₀ : Matrix Y' Y B} {g₁ : A →ₗ[R] Matrix Y' Y B} {g₂ : A →ₗ[R] A →ₗ[R] Matrix Y' Y B}

/-- **A composite of homomorphisms with at most two algebra inputs is the identity** as soon as this
holds for at most four inputs. -/
theorem comp_eq_id_of_coeff_eq_lowArityFamily [DecidableEq Y]
    (hf : f.coeff = lowArityFamily f₀ f₁ f₂) (hg : g.coeff = lowArityFamily g₀ g₁ g₂)
    (h₀ : f₀ * g₀ = .diagonal fun y => ιB (P.idem y)) (h₁ : ∀ a, f₀ * g₁ a + f₁ a * g₀ = 0)
    (h₂ : ∀ a b, f₀ * g₂ a b + f₁ a * g₁ b + f₂ a b * g₀ = 0)
    (h₃ : ∀ a b c, f₁ a * g₂ b c + f₂ a b * g₁ c = 0) (h₄ : ∀ a b c d, f₂ a b * g₂ c d = 0) :
    g.comp f hdB = id P hι hdι :=
  TypeDAHom.ext <| by
    rw [id_coeff_eq_lowArityFamily, comp_coeff_eq_lowArityFamily hdB hf hg (e₁ := 0) (e₂ := 0) h₀
      h₁ h₂ h₃ h₄]

/-- **The relations of a homotopy from a composite to the identity**, when the operations of `P` and
the components of `f`, `g` and of the homotopy `h` have at most two algebra inputs, and so do those
of `g ∘ f` (`hc₃` and `hc₄`): they are the five relations `h₀`, …, `h₄`. -/
theorem morphismDifferential_lowArityFamily_eq_comp_add_id [DecidableEq Y]
    {p₀ : Matrix Y Y B} {p₁ : A →ₗ[R] Matrix Y Y B} {p₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B}
    {k₀ : Matrix Y Y B} {k₁ : A →ₗ[R] Matrix Y Y B} {k₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B}
    (hP : P.coeff = lowArityFamily p₀ p₁ p₂)
    (hf : f.coeff = lowArityFamily f₀ f₁ f₂) (hg : g.coeff = lowArityFamily g₀ g₁ g₂)
    (hc₃ : ∀ a b c, f₁ a * g₂ b c + f₂ a b * g₁ c = 0) (hc₄ : ∀ a b c d, f₂ a b * g₂ c d = 0)
    (h₀ : p₀ * k₀ + k₀ * p₀ + k₀.map dB = f₀ * g₀ + .diagonal fun y => ιB (P.idem y))
    (h₁ : ∀ a, p₀ * k₁ a + k₀ * p₁ a + (p₁ a * k₀ + k₁ a * p₀) + (k₁ a).map dB + k₁ (dA a) =
      f₀ * g₁ a + f₁ a * g₀)
    (h₂ : ∀ a b, p₀ * k₂ a b + k₀ * p₂ a b + (p₁ a * k₁ b + k₁ a * p₁ b) +
      (p₂ a b * k₀ + k₂ a b * p₀) + (k₂ a b).map dB + (k₂ (dA a) b + k₂ a (dA b)) +
      k₁ (a * b) = f₀ * g₂ a b + f₁ a * g₁ b + f₂ a b * g₀)
    (h₃ : ∀ a b c, p₁ a * k₂ b c + k₁ a * p₂ b c + (p₂ a b * k₁ c + k₂ a b * p₁ c) +
      (k₂ (a * b) c + k₂ a (b * c)) = 0)
    (h₄ : ∀ a b c d, p₂ a b * k₂ c d + k₂ a b * p₂ c d = 0) (n : ℕ) (a : Fin n → A) :
    P.morphismDifferential P (lowArityFamily k₀ k₁ k₂) n a =
      (g.comp f hdB).coeff n a + (id P hι hdι).coeff n a := by
  -- The linear and the bilinear member of the composite `g ∘ f`.
  let e₁ : A →ₗ[R] Matrix Y Y B :=
    { toFun a := f₀ * g₁ a + f₁ a * g₀
      map_add' a b := by simp only [map_add, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' r a := by simp [smul_add] }
  let e₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B :=
    LinearMap.mk₂ R (fun a b => f₀ * g₂ a b + f₁ a * g₁ b + f₂ a b * g₀)
      (fun a a' b => by
        simp only [map_add, LinearMap.add_apply, Matrix.mul_add, Matrix.add_mul]; abel)
      (fun r a b => by simp [smul_add])
      (fun a b b' => by simp only [map_add, Matrix.mul_add, Matrix.add_mul]; abel)
      (fun r a b => by simp [smul_add])
  rw [id_coeff_eq_lowArityFamily, comp_coeff_eq_lowArityFamily hdB hf hg (e₁ := e₁) (e₂ := e₂) rfl
    (fun _ => rfl) (fun _ _ => rfl) hc₃ hc₄, ← add_apply, ← lowArityFamily_add, add_zero, add_zero]
  exact TypeDAStructure.morphismDifferential_lowArityFamily hP hP (e₁ := e₁) (e₂ := e₂) h₀ h₁ h₂ h₃
    h₄ n a

/-- **Homotopy equivalences with at most one algebra input.** If the components of `f`, `g` and of a
homotopy `H` from `g ∘ f` to the identity have at most one algebra input, then `f`, `g` and `H` are
compatible with right idempotents as soon as their constant and linear members are, and their
components with at least two algebra inputs vanish. These are the hypotheses on `f`, `g` and `H` of
`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTensorMorphism_eq_mul_add_idMorphism`. -/
theorem Homotopy.isRightIdemCompatibleFamily_and_coeff_eq_zero_of_two_le [DecidableEq Y]
    {T : Type*} {ιA : T → A} {idemA : Y → T} {idemA' : Y' → T}
    {k₀ : Matrix Y Y B} {k₁ : A →ₗ[R] Matrix Y Y B} {H : (g.comp f hdB).Homotopy (id P hι hdι)}
    (hf : f.coeff = lowArityFamily f₀ f₁ 0) (hg : g.coeff = lowArityFamily g₀ g₁ 0)
    (hH : H.coeff = lowArityFamily k₀ k₁ 0)
    (hf₀ : ∀ y y', idemA y ≠ idemA' y' → f₀ y y' = 0)
    (hf₁ : ∀ a y y', f₁ (a * ιA (idemA' y')) y y' = f₁ a y y')
    (hg₀ : ∀ y y', idemA' y ≠ idemA y' → g₀ y y' = 0)
    (hg₁ : ∀ a y y', g₁ (a * ιA (idemA y')) y y' = g₁ a y y')
    (hk₀ : ∀ y y', idemA y ≠ idemA y' → k₀ y y' = 0)
    (hk₁ : ∀ a y y', k₁ (a * ιA (idemA y')) y y' = k₁ a y y') :
    IsRightIdemCompatibleFamily f.coeff ιA idemA idemA' ∧
      IsRightIdemCompatibleFamily g.coeff ιA idemA' idemA ∧
      IsRightIdemCompatibleFamily H.coeff ιA idemA idemA ∧
      ∀ n, 2 ≤ n → f.coeff n = 0 ∧ g.coeff n = 0 ∧ H.coeff n = 0 := by
  rw [hf, hg, hH]
  exact ⟨isRightIdemCompatibleFamily_lowArityFamily hf₀ hf₁ (by simp),
    isRightIdemCompatibleFamily_lowArityFamily hg₀ hg₁ (by simp),
    isRightIdemCompatibleFamily_lowArityFamily hk₀ hk₁ (by simp),
    fun n hn => by simp [lowArityFamily_zero_right_eq_zero_of_two_le _ _ hn]⟩

end Equivalence

end TypeDAHom

namespace TypeDAStructure

/-! ### Box tensor products -/

section Box

variable {S Y C T Z : Type*} {ιB : S → B} [Fintype Y] [Ring C] [Algebra R C] {dC : C →ₗ[R] C}
    {ιA : T → A} [DecidableEq Y] [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
/-- The entry of the block matrix from `0` to `x` is the coefficient matrix of the first `x`
inputs. -/
private theorem blockMatrix_zero_apply (Q : TypeDAStructure dC dA ιA Z) {n : ℕ} (c : Fin n → C)
    (x : Fin (n + 1)) :
    Q.blockMatrix c 0 x = Q.coeff x fun l => c ⟨l, l.isLt.trans_le x.is_le⟩ :=
  (Q.blockMatrix_apply_of_le c (Nat.zero_le _)).trans
    (Q.coeff_congr (Nat.sub_zero _) fun _ => congrArg c (Fin.ext (Nat.zero_add _)))

/-- **The operations of `P ⊠ Q` when those of `P` have at most two algebra inputs.** The operation
of `P ⊠ Q` on `c₁, …, cₙ` is the sum of `δ¹₁` of `P`, when `n = 0`, of `δ¹₂` of `P` on the operation
of `Q` on `c₁, …, cₙ`, and, over the cuts of `c₁, …, cₙ` in two blocks and the intermediate
generators `w` of `Q`, of `δ¹₃` of `P` on the operations of `Q` on the two blocks. -/
theorem boxTypeDACoeff_eq_add_of_coeff_eq_zero [CharP R 2] (P : TypeDAStructure dA dB ιB Y)
    (Q : TypeDAStructure dC dA ιA Z) (hdB : IsUngradedDGAlgebra dB)
    (hP : ∀ k, 3 ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C) (p q : Y × Z) :
    P.boxTypeDACoeff Q hdB n c p q =
      (if n = 0 ∧ p.2 = q.2 then P.coeff 0 ![] p.1 q.1 else 0) +
        P.coeff 1 ![Q.coeff n c p.2 q.2] p.1 q.1 +
        ∑ k : Fin (n + 1), ∑ w, P.coeff 2
          ![Q.coeff k (fun l => c ⟨l, l.isLt.trans_le k.is_le⟩) p.2 w,
            Q.coeff (n - k) (fun l => c ⟨k + l, lt_tsub_iff_left.mp l.isLt⟩) w q.2] p.1 q.1 := by
  rw [P.boxTypeDACoeff_eq_sum Q hdB hP, sum_range_succ, sum_range_succ, sum_range_one]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [← (Equiv.funUnique (Fin 1) (Fin (n + 1))).symm.sum_comp,
      Fintype.sum_eq_single 0 fun x hx => by simp [hx],
      ← (Equiv.funUnique (Fin 1) Z).symm.sum_comp, Fintype.sum_eq_single p.2 fun w hw => by
        simp [hw]]
    have hn : (0 = Fin.last n) ↔ n = 0 := by
      rw [Fin.ext_iff, Fin.val_zero, Fin.val_last, eq_comm]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const, hn, true_and]
    exact if_congr Iff.rfl (congrArg (P.coeff 0 · p.1 q.1) (Subsingleton.elim _ _)) rfl
  · rw [← (finTwoArrowEquiv (Fin (n + 1))).symm.sum_comp,
      Fintype.sum_eq_single (0, Fin.last n) fun x hx => Finset.sum_eq_zero fun w _ =>
        ite_eq_right fun h => hx (by simp_all [Prod.ext_iff]),
      ← (finTwoArrowEquiv Z).symm.sum_comp,
      Fintype.sum_eq_single (p.2, q.2) fun w hw =>
        ite_eq_right fun h => hw (by simp_all [Prod.ext_iff]),
      ite_eq_left (by simp)]
    refine congrArg (P.coeff 1 · p.1 q.1) (funext fun t => ?_)
    fin_cases t
    exact congrFun (congrFun (Q.blockMatrix_zero_apply c _) _) _
  · -- The paths of length two with fixed ends are the updates at `1` of a fixed path.
    simp_rw [show ∀ (x : Fin 3 → Fin (n + 1)) (w : Fin 3 → Z), (x 0 = 0 ∧
        x (Fin.last 2) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last 2) = q.2) ↔
        (x = Function.update ![0, 0, Fin.last n] 1 (x 1) ∧
          w = Function.update ![p.2, p.2, q.2] 1 (w 1)) from
        fun x w => by simp [Matrix.eq_update_vec3_one_iff, and_assoc],
      ite_and, ← ite_sum_zero, Fintype.sum_ite_eq_update]
    refine Fintype.sum_congr _ _ fun k => Fintype.sum_congr _ _ fun w =>
      congrArg (P.coeff 2 · p.1 q.1) (funext fun t => ?_)
    fin_cases t
    · exact congrFun (congrFun (Q.blockMatrix_zero_apply c k) _) _
    · exact congrFun (congrFun (Q.blockMatrix_apply_of_le c k.is_le) _) _

/-- **Box tensor products of type `DA` bimodules with at most two algebra inputs.** If the
operations of `P` and `Q` have at most two algebra inputs, then the operations of `P ⊠_I Q` are
the family `e` with at most two algebra inputs as soon as this holds for at most four inputs, which
are the five equations `h₀`, …, `h₄`. -/
theorem boxTensorTypeDA_coeff_eq_lowArityFamily [CharP R 2] [DecidableEq T] {idemA : Y → T}
    {P : TypeDAStructure dA dB ιB Y} {Q : TypeDAStructure dC dA ιA Z}
    {p₀ : Matrix Y Y B} {p₁ : A →ₗ[R] Matrix Y Y B} {p₂ : A →ₗ[R] A →ₗ[R] Matrix Y Y B}
    {q₀ : Matrix Z Z A} {q₁ : C →ₗ[R] Matrix Z Z A} {q₂ : C →ₗ[R] C →ₗ[R] Matrix Z Z A}
    {e₀ : Matrix {p : Y × Z // idemA p.1 = Q.idem p.2} {p : Y × Z // idemA p.1 = Q.idem p.2} B}
    {e₁ : C →ₗ[R] Matrix {p : Y × Z // idemA p.1 = Q.idem p.2}
      {p : Y × Z // idemA p.1 = Q.idem p.2} B}
    {e₂ : C →ₗ[R] C →ₗ[R] Matrix {p : Y × Z // idemA p.1 = Q.idem p.2}
      {p : Y × Z // idemA p.1 = Q.idem p.2} B}
    (hP : P.coeff = lowArityFamily p₀ p₁ p₂) (hQ : Q.coeff = lowArityFamily q₀ q₁ q₂)
    (hPA : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) (hK : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (h₀ : ∀ p q : {p : Y × Z // idemA p.1 = Q.idem p.2},
      (if p.val.2 = q.val.2 then p₀ p.val.1 q.val.1 else 0) +
      p₁ (q₀ p.val.2 q.val.2) p.val.1 q.val.1 +
      ∑ w, p₂ (q₀ p.val.2 w) (q₀ w q.val.2) p.val.1 q.val.1 = e₀ p q)
    (h₁ : ∀ (a : C) (p q : {p : Y × Z // idemA p.1 = Q.idem p.2}),
      p₁ (q₁ a p.val.2 q.val.2) p.val.1 q.val.1 +
      (∑ w, p₂ (q₀ p.val.2 w) (q₁ a w q.val.2) p.val.1 q.val.1 +
        ∑ w, p₂ (q₁ a p.val.2 w) (q₀ w q.val.2) p.val.1 q.val.1) = e₁ a p q)
    (h₂ : ∀ (a b : C) (p q : {p : Y × Z // idemA p.1 = Q.idem p.2}),
      p₁ (q₂ a b p.val.2 q.val.2) p.val.1 q.val.1 +
      (∑ w, p₂ (q₀ p.val.2 w) (q₂ a b w q.val.2) p.val.1 q.val.1 +
        ∑ w, p₂ (q₁ a p.val.2 w) (q₁ b w q.val.2) p.val.1 q.val.1 +
        ∑ w, p₂ (q₂ a b p.val.2 w) (q₀ w q.val.2) p.val.1 q.val.1) = e₂ a b p q)
    (h₃ : ∀ (a b c : C) (p q : {p : Y × Z // idemA p.1 = Q.idem p.2}),
      ∑ w, p₂ (q₁ a p.val.2 w) (q₂ b c w q.val.2) p.val.1 q.val.1 +
        ∑ w, p₂ (q₂ a b p.val.2 w) (q₁ c w q.val.2) p.val.1 q.val.1 = 0)
    (h₄ : ∀ (a b c d : C) (p q : {p : Y × Z // idemA p.1 = Q.idem p.2}),
      ∑ w, p₂ (q₂ a b p.val.2 w) (q₂ c d w q.val.2) p.val.1 q.val.1 = 0) :
    (P.boxTensorTypeDA Q hPA hιA hdB hK).coeff = lowArityFamily e₀ e₁ e₂ := by
  refine funext fun n => MultilinearMap.ext fun c => Matrix.ext fun p q => ?_
  let F (i j : ℕ) (b : Fin i → C) (b' : Fin j → C) : B := ∑ w, lowArityFamily p₀ p₁ p₂ 2
    ![lowArityFamily q₀ q₁ q₂ i b p.val.2 w, lowArityFamily q₀ q₁ q₂ j b' w q.val.2] p.val.1 q.val.1
  rw [boxTensorTypeDA_coeff, P.boxTypeDACoeff_eq_add_of_coeff_eq_zero Q hdB (fun k hk => by
    rw [hP, lowArityFamily_eq_zero _ _ _ hk]), hP, hQ]
  match n with
  | 0 =>
    rw [sum_cut_zero F]
    simpa [F] using h₀ p q
  | 1 =>
    rw [sum_cut_one F]
    simpa [F] using h₁ (c 0) p q
  | 2 =>
    rw [sum_cut_two F]
    simpa [F] using h₂ (c 0) (c 1) p q
  | 3 =>
    rw [sum_cut_three F]
    simpa [F] using h₃ (c 0) (c 1) (c 2) p q
  | 4 =>
    rw [sum_cut_four F]
    simpa [F] using h₄ (c 0) (c 1) (c 2) (c 3) p q
  | n + 5 =>
    rw [sum_cut_eq_zero F
      (fun i j b b' hi => by simp [F, lowArityFamily_eq_zero _ _ _ hi])
      (fun i j b b' hj => by simp [F, lowArityFamily_eq_zero _ _ _ hj]) (by omega)]
    simp

end Box

end TypeDAStructure

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.Algebra.TemperleyLieb.Basic
public import TauCeti.CategoryTheory.Monoidal.Scalar
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The Temperley–Lieb generators on the tensor powers of a self-dual object

Let `V` be an object of a monoidal category with a self-duality `ExactPairing V V`, that is, with a
cup `𝟙_ ⟶ V ⊗ V` and a cap `V ⊗ V ⟶ 𝟙_` satisfying the two zigzag equations. The composite
cap-then-cup at two neighbouring factors is an endomorphism `tlGen V n i` of `tensorPow V n`. These
endomorphisms satisfy the Temperley–Lieb relations, where the loop value is the scalar given by the
closed circle. The adjacent and distant relations hold for every self-duality; the quadratic
relation needs that the closed circle can be moved past `V`.

In a linear category in which the closed circle is `δ • 𝟙`, this is an algebra map
`tensorPowTLHom` from the Temperley–Lieb algebra `TemperleyLieb R δ n` to the endomorphisms of
`tensorPow V n`.

## Main definitions

* `TauCeti.tensorPowCap`, `TauCeti.tensorPowCup`: the cap and the cup at the first two factors.
* `TauCeti.tlGen`: the endomorphism cap-then-cup at the factors `i` and `i + 1`.
* `TauCeti.tensorPowTLHom`: the action of the Temperley–Lieb algebra on a tensor power.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [ExactPairing V V]

/-- The cap at the first two factors of a tensor power of a self-dual object. -/
def tensorPowCap (n : ℕ) : tensorPow V (n + 2) ⟶ tensorPow V n :=
  (α_ V V (tensorPow V n)).inv ≫ ε_ V V ▷ tensorPow V n ≫ (λ_ (tensorPow V n)).hom

/-- The cup at the first two factors of a tensor power of a self-dual object. -/
def tensorPowCup (n : ℕ) : tensorPow V n ⟶ tensorPow V (n + 2) :=
  (λ_ (tensorPow V n)).inv ≫ η_ V V ▷ tensorPow V n ≫ (α_ V V (tensorPow V n)).hom

theorem tensorPowCap_def (n : ℕ) : tensorPowCap V n =
    (α_ V V (tensorPow V n)).inv ≫ ε_ V V ▷ tensorPow V n ≫ (λ_ (tensorPow V n)).hom :=
  (rfl)

theorem tensorPowCup_def (n : ℕ) : tensorPowCup V n =
    (λ_ (tensorPow V n)).inv ≫ η_ V V ▷ tensorPow V n ≫ (α_ V V (tensorPow V n)).hom :=
  (rfl)

variable {V} in
/-- A morphism between tensor powers can be moved past the cap at the first two factors. -/
@[reassoc]
theorem tensorPowCap_naturality {m n : ℕ} (f : tensorPow V m ⟶ tensorPow V n) :
    V ◁ V ◁ f ≫ tensorPowCap V n = tensorPowCap V m ≫ f := by
  rw [tensorPowCap_def, tensorPowCap_def, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc]

variable {V} in
/-- A morphism between tensor powers can be moved past the cup at the first two factors. -/
@[reassoc]
theorem tensorPowCup_naturality {m n : ℕ} (f : tensorPow V m ⟶ tensorPow V n) :
    f ≫ tensorPowCup V n = tensorPowCup V m ≫ V ◁ V ◁ f := by
  simp only [tensorPowCup_def, Category.assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]
  simp

/-- The cup followed by the cap is the closed circle acting on the left. -/
theorem tensorPowCup_comp_tensorPowCap (n : ℕ) :
    tensorPowCup V n ≫ tensorPowCap V n =
      (λ_ (tensorPow V n)).inv ≫ (η_ V V ≫ ε_ V V) ▷ tensorPow V n ≫ (λ_ (tensorPow V n)).hom := by
  simp [tensorPowCup_def, tensorPowCap_def]

/-- A cup at the first two factors followed by a cap at the second and third is the identity. -/
@[reassoc (attr := simp)]
theorem tensorPowCup_comp_whiskerLeft_tensorPowCap (n : ℕ) :
    tensorPowCup V (n + 1) ≫ V ◁ tensorPowCap V n = 𝟙 (tensorPow V (n + 1)) := by
  calc _ = (λ_ (V ⊗ tensorPow V n)).inv ≫ (α_ (𝟙_ C) V (tensorPow V n)).inv ≫
        (η_ V V ▷ V ≫ (α_ V V V).hom ≫ V ◁ ε_ V V) ▷ tensorPow V n ≫
          (α_ V (𝟙_ C) (tensorPow V n)).hom ≫ V ◁ (λ_ (tensorPow V n)).hom := by
        rw [tensorPowCup_def, tensorPowCap_def]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal

/-- A cup at the second and third factors followed by a cap at the first two is the identity. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_tensorPowCup_comp_tensorPowCap (n : ℕ) :
    V ◁ tensorPowCup V n ≫ tensorPowCap V (n + 1) = 𝟙 (tensorPow V (n + 1)) := by
  calc _ = V ◁ (λ_ (tensorPow V n)).inv ≫ (α_ V (𝟙_ C) (tensorPow V n)).inv ≫
        (V ◁ η_ V V ≫ (α_ V V V).inv ≫ ε_ V V ▷ V) ▷ tensorPow V n ≫
          (α_ (𝟙_ C) V (tensorPow V n)).hom ≫ (λ_ (V ⊗ tensorPow V n)).hom := by
        rw [tensorPowCup_def, tensorPowCap_def]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation]
        monoidal

/-- The endomorphism cap-then-cup at the factors `i` and `i + 1` of the `n`-th tensor power of a
self-dual object. It is the identity when `n ≤ i + 1`, so that there are no such factors. -/
def tlGen : (n i : ℕ) → (tensorPow V n ⟶ tensorPow V n)
  | n + 2, 0 => tensorPowCap V n ≫ tensorPowCup V n
  | n + 1, i + 1 => V ◁ tlGen n i
  | 0, _ => 𝟙 _
  | 1, 0 => 𝟙 _

/-- The first generator is the cap at the first two factors followed by the cup there. -/
theorem tlGen_zero (n : ℕ) : tlGen V (n + 2) 0 = tensorPowCap V n ≫ tensorPowCup V n :=
  (rfl)

/-- Adding a factor on the left shifts the generators. -/
@[simp]
theorem tlGen_succ_succ (n i : ℕ) : tlGen V (n + 1) (i + 1) = V ◁ tlGen V n i := by
  cases n <;> rfl

/-- A generator at a position with no second factor is the identity. -/
theorem tlGen_eq_id {n i : ℕ} (h : n ≤ i + 1) : tlGen V n i = 𝟙 _ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero =>
      obtain rfl : n = 0 := by omega
      rfl
    | succ i => rw [tlGen_succ_succ, ih (by omega), MonoidalCategory.whiskerLeft_id]

/-- **The quadratic relation**: the square of a generator is the generator times the closed
circle. -/
theorem tlGen_comp_self (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) {n i : ℕ} (h : i + 1 < n) :
    tlGen V n i ≫ tlGen V n i = tlGen V n i ≫
      (λ_ (tensorPow V n)).inv ≫ (η_ V V ≫ ε_ V V) ▷ tensorPow V n ≫ (λ_ (tensorPow V n)).hom := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd := tensorPowCup_comp_tensorPowCap V n
      have e : ((λ_ (tensorPow V n)).inv ≫ (η_ V V ≫ ε_ V V) ▷ tensorPow V n ≫
          (λ_ (tensorPow V n)).hom) ≫ tensorPowCup V n = tensorPowCup V n ≫
            (λ_ (tensorPow V (n + 2))).inv ≫ (η_ V V ≫ ε_ V V) ▷ tensorPow V (n + 2) ≫
              (λ_ (tensorPow V (n + 2))).hom := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
        simp only [Category.assoc]
      rw [← hd] at e
      rw [tlGen_zero, Category.assoc, Category.assoc, ← e]
      simp only [Category.assoc]
    | succ i =>
      rw [tlGen_succ_succ, ← MonoidalCategory.whiskerLeft_comp, ih (by omega),
        MonoidalCategory.whiskerLeft_comp]
      congr 1
      rw [circlesCommuteAt_iff] at hc
      calc _ = ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ ε_ V V) ≫ (ρ_ V).hom) ▷ tensorPow V n := by monoidal
        _ = _ := by
          rw [hc]
          monoidal

/-- **The adjacent relation**, with the outer generator on the left. -/
theorem tlGen_comp_tlGen_succ_comp_tlGen {n i : ℕ} (h : i + 2 < n) :
    tlGen V n i ≫ tlGen V n (i + 1) ≫ tlGen V n i = tlGen V n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [tlGen_zero]
    | succ i =>
      simp only [tlGen_succ_succ _ n, ← MonoidalCategory.whiskerLeft_comp,
        ih (by omega : i + 2 < n)]

/-- **The adjacent relation**, with the outer generator on the right. -/
theorem tlGen_succ_comp_tlGen_comp_tlGen_succ {n i : ℕ} (h : i + 2 < n) :
    tlGen V n (i + 1) ≫ tlGen V n i ≫ tlGen V n (i + 1) = tlGen V n (i + 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [tlGen_zero]
    | succ i =>
      simp only [tlGen_succ_succ _ n, ← MonoidalCategory.whiskerLeft_comp,
        ih (by omega : i + 2 < n)]

/-- **The distant relation**: generators at distance at least two commute. -/
theorem tlGen_comp_tlGen_comm {n i j : ℕ} (h : i + 2 ≤ j) :
    tlGen V n i ≫ tlGen V n j = tlGen V n j ≫ tlGen V n i := by
  induction n generalizing i j with
  | zero => simp [tlGen]
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      cases n with
      | zero => simp [tlGen]
      | succ n =>
        simp only [tlGen_zero, tlGen_succ_succ, Category.assoc, ← tensorPowCup_naturality,
          tensorPowCap_naturality_assoc]
    | succ i =>
      simp only [tlGen_succ_succ, ← MonoidalCategory.whiskerLeft_comp, ih (by omega : i + 2 ≤ j)]

section Linear

variable {R : Type w} [CommRing R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C] {δ : R}

/-- **The Temperley–Lieb algebra acts on the tensor powers of a self-dual object** whose closed
circle is `δ • 𝟙`: the generator `e δ i` acts by the cap followed by the cup at the factors `i` and
`i + 1`. -/
def tensorPowTLHom (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (n : ℕ) :
    TemperleyLieb R δ n →ₐ[R] End (tensorPow V n) :=
  TemperleyLieb.lift (fun i ↦ End.of (tlGen V n i))
    (fun i ↦ by
      rw [← End.of_comp, tlGen_comp_self V (hδ ▸ circlesCommuteAt_smul_id δ V) (by omega), hδ,
        ← End.of_smul]
      simp)
    (fun {i j} h ↦ by
      rw [← End.of_comp, ← End.of_comp]
      rcases h with h | h
      · rw [← h, tlGen_comp_tlGen_succ_comp_tlGen V (by omega)]
      · rw [← h, tlGen_succ_comp_tlGen_comp_tlGen_succ V (by omega)])
    (fun {i j} h ↦ by
      rw [← End.of_comp, ← End.of_comp]
      rcases h with h | h
      · rw [tlGen_comp_tlGen_comm V h]
      · rw [tlGen_comp_tlGen_comm V h])

/-- The generator `e δ i` acts by the cap followed by the cup at the factors `i` and `i + 1`. -/
@[simp]
theorem tensorPowTLHom_e (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) {n : ℕ} (i : Fin (n - 1)) :
    tensorPowTLHom V hδ n (TemperleyLieb.e δ i) = End.of (tlGen V n i) :=
  TemperleyLieb.lift_e _ _ _ _ i

end Linear

end TauCeti

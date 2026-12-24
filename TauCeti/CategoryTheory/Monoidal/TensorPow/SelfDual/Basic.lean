/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Scalar
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# The Temperley–Lieb generators on the tensor powers of a self-dual object

Let `V` be an object of a monoidal category with a self-duality `ExactPairing V V`, that is, with a
cup `𝟙_ ⟶ V ⊗ V` and a cap `V ⊗ V ⟶ 𝟙_` satisfying the two zigzag equations. The composite
cap-then-cup at two neighbouring factors is an endomorphism `tlGen V n i` of `tensorPow V n`. These
endomorphisms satisfy the Temperley–Lieb relations, where the loop value is the scalar given by the
closed circle. The adjacent and distant relations hold for every self-duality; the quadratic
relation needs that the closed circle can be moved past `V`.

Let `R` be a commutative semiring. In an `R`-linear monoidal category with `R`-bilinear tensor
product, in which the closed circle is `δ • 𝟙`, this is an algebra map `tensorPowTLHom` from the
Temperley–Lieb algebra `TemperleyLieb R δ n` to the endomorphisms of `tensorPow V n`.

## Main definitions

* `TauCeti.tensorPowCap`, `TauCeti.tensorPowCup`: the cap and the cup at the first two factors.
* `TauCeti.tlGen`: the endomorphism cap-then-cup at the factors `i` and `i + 1`.
* `TauCeti.tensorPowTLHom`: the action of the Temperley–Lieb algebra on a tensor power.

## Main results

* `TauCeti.epi_tensorPowCap`: the caps are epimorphisms if the evaluation of the self-duality is.
* `TauCeti.tlGen_comp_tensorPowTLHom`: a generator followed by the action of `x` is the action of
  `x * e δ i`.
* `TauCeti.tensorPowTLHom_comp_eq_aug_smul`: on a morphism out of a tensor power which kills the
  generators, the Temperley–Lieb algebra acts through its augmentation.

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

/-- The cap at the first two factors is the counit of the adjunction given by the self-duality. -/
private theorem tensorPowCap_eq_counit (n : ℕ) :
    tensorPowCap V n = (tensorLeftAdjunction V V).counit.app (tensorPow V n) :=
  (tensorLeftAdjunction_counit_app V V _).symm

/-- The cup at the first two factors is the unit of the adjunction given by the self-duality. -/
private theorem tensorPowCup_eq_unit (n : ℕ) :
    tensorPowCup V n = (tensorLeftAdjunction V V).unit.app (tensorPow V n) :=
  (tensorLeftAdjunction_unit_app V V _).symm

variable {V} in
/-- A morphism between tensor powers can be moved past the cap at the first two factors. -/
@[reassoc]
theorem tensorPowCap_naturality {m n : ℕ} (f : tensorPow V m ⟶ tensorPow V n) :
    V ◁ V ◁ f ≫ tensorPowCap V n = tensorPowCap V m ≫ f := by
  rw [tensorPowCap_eq_counit, tensorPowCap_eq_counit]
  exact (tensorLeftAdjunction V V).counit.naturality f

variable {V} in
/-- A morphism between tensor powers can be moved past the cup at the first two factors. -/
@[reassoc]
theorem tensorPowCup_naturality {m n : ℕ} (f : tensorPow V m ⟶ tensorPow V n) :
    f ≫ tensorPowCup V n = tensorPowCup V m ≫ V ◁ V ◁ f := by
  rw [tensorPowCup_eq_unit, tensorPowCup_eq_unit]
  exact (tensorLeftAdjunction V V).unit.naturality f

/-- The cup followed by the cap is the closed circle acting on the left. -/
theorem tensorPowCup_comp_tensorPowCap (n : ℕ) :
    tensorPowCup V n ≫ tensorPowCap V n =
      (λ_ (tensorPow V n)).inv ≫ (η_ V V ≫ ε_ V V) ▷ tensorPow V n ≫ (λ_ (tensorPow V n)).hom := by
  simp [tensorPowCup_def, tensorPowCap_def]

/-- A cup at the first two factors followed by a cap at the second and third is the identity. -/
@[reassoc (attr := simp)]
theorem tensorPowCup_comp_whiskerLeft_tensorPowCap (n : ℕ) :
    tensorPowCup V (n + 1) ≫ V ◁ tensorPowCap V n = 𝟙 (tensorPow V (n + 1)) := by
  rw [tensorPowCup_eq_unit, tensorPowCap_eq_counit]
  exact (tensorLeftAdjunction V V).right_triangle_components (tensorPow V n)

/-- A cup at the second and third factors followed by a cap at the first two is the identity. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_tensorPowCup_comp_tensorPowCap (n : ℕ) :
    V ◁ tensorPowCup V n ≫ tensorPowCap V (n + 1) = 𝟙 (tensorPow V (n + 1)) := by
  rw [tensorPowCup_eq_unit, tensorPowCap_eq_counit]
  exact (tensorLeftAdjunction V V).left_triangle_components (tensorPow V n)

/-- The cap at the first two factors of each tensor power is an epimorphism if the evaluation of the
self-duality is. -/
theorem epi_tensorPowCap [Epi (ε_ V V)] : ∀ n, Epi (tensorPowCap V n)
  | 0 => by
    -- The cap on two factors is the evaluation up to unitors and an associator.
    have : Epi (ε_ V V ▷ 𝟙_ C) := by rw [MonoidalCategory.whiskerRight_id]; infer_instance
    rw [tensorPowCap_def]
    -- The tensor power with exponent zero is the unit object.
    exact inferInstanceAs (Epi ((α_ V V (𝟙_ C)).inv ≫ ε_ V V ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom))
  | n + 1 => epi_of_epi_fac (whiskerLeft_tensorPowCup_comp_tensorPowCap V n)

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
@[simp]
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
      rw [tlGen_zero, ← tensorPowCup_comp_tensorPowCap]
      simp only [Category.assoc]
      rw [tensorPowCup_naturality_assoc (tensorPowCup V n), tensorPowCap_naturality]
    | succ i =>
      rw [tlGen_succ_succ, ← MonoidalCategory.whiskerLeft_comp, ih (by omega),
        MonoidalCategory.whiskerLeft_comp]
      congr 1
      rw [circlesCommuteAt_iff] at hc
      calc _ = ((ρ_ V).inv ≫ V ◁ (η_ V V ≫ ε_ V V) ≫ (ρ_ V).hom) ▷ tensorPow V n := by monoidal
        _ = _ := by
          rw [hc]
          monoidal

/-- The two adjacent relations, by one induction. -/
private theorem tlGen_adjacent {n i : ℕ} (h : i + 2 < n) :
    tlGen V n i ≫ tlGen V n (i + 1) ≫ tlGen V n i = tlGen V n i ∧
      tlGen V n (i + 1) ≫ tlGen V n i ≫ tlGen V n (i + 1) = tlGen V n (i + 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [tlGen_zero]
    | succ i =>
      obtain ⟨h1, h2⟩ := ih (by omega : i + 2 < n)
      simp only [tlGen_succ_succ _ n, ← MonoidalCategory.whiskerLeft_comp, h1, h2, and_self]

/-- **The adjacent relation**, with the outer generator on the left. -/
theorem tlGen_comp_tlGen_succ_comp_tlGen {n i : ℕ} (h : i + 2 < n) :
    tlGen V n i ≫ tlGen V n (i + 1) ≫ tlGen V n i = tlGen V n i :=
  (tlGen_adjacent V h).1

/-- **The adjacent relation**, with the outer generator on the right. -/
theorem tlGen_succ_comp_tlGen_comp_tlGen_succ {n i : ℕ} (h : i + 2 < n) :
    tlGen V n (i + 1) ≫ tlGen V n i ≫ tlGen V n (i + 1) = tlGen V n (i + 1) :=
  (tlGen_adjacent V h).2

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

variable {R : Type w} [CommSemiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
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

variable {V}

/-- A generator followed by the action of `x` is the action of `x * e δ i`. In particular it is zero
if `x * e δ i = 0`. -/
theorem tlGen_comp_tensorPowTLHom (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) {n : ℕ}
    (x : TemperleyLieb R δ n) (i : Fin (n - 1)) :
    tlGen V n i ≫ (tensorPowTLHom V hδ n x).asHom =
      (tensorPowTLHom V hδ n (x * TemperleyLieb.e δ i)).asHom := by
  rw [map_mul, tensorPowTLHom_e, End.mul_asHom]

/-- On a morphism out of a tensor power which kills the generators, the Temperley–Lieb algebra acts
through its augmentation. -/
theorem tensorPowTLHom_comp_eq_aug_smul (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) {n : ℕ} {W : C}
    {r : tensorPow V n ⟶ W} (hr : ∀ i, i + 1 < n → tlGen V n i ≫ r = 0)
    (x : TemperleyLieb R δ n) :
    (tensorPowTLHom V hδ n x).asHom ≫ r = TemperleyLieb.aug x • r := by
  induction x using TemperleyLieb.induction with
  | e i => rw [tensorPowTLHom_e, TemperleyLieb.aug_e, zero_smul]; exact hr i (by omega)
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, End.algebraMap_asHom, Linear.smul_comp, Category.id_comp,
      Algebra.algebraMap_self_apply]
  | add x y hx hy =>
    rw [map_add, map_add, add_smul, ← hx, ← hy, End.add_asHom, Preadditive.add_comp]
  | mul x y hx hy =>
    rw [map_mul, map_mul, End.mul_asHom, Category.assoc, hx, Linear.comp_smul, hy, smul_smul]

end Linear

end TauCeti

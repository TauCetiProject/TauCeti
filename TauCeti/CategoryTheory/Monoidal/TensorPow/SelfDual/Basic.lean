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
import TauCeti.Algebra.TemperleyLieb.EndomorphismAction

/-!
# The Temperley–Lieb generators on the tensor powers of a self-dual object

Let `V` be an object of a monoidal category with a self-duality `ExactPairing V V`, that is, with a
cup `𝟙_ ⟶ V ⊗ V` and a cap `V ⊗ V ⟶ 𝟙_` satisfying the two zigzag equations. The composite
cap-then-cup at two neighbouring factors is an endomorphism `tlGen V n i` of `tensorPow V n`. These
endomorphisms satisfy the Temperley–Lieb relations, where the loop value is the scalar given by the
closed circle. The adjacent and distant relations hold for every self-duality; the quadratic
relation needs that the closed circle can be moved past `V`.

Let `R` be a commutative semiring. When the closed circle can be moved past `V`, a monoid
homomorphism from the endomorphisms of `tensorPow V n` to an `R`-algebra sending the closed circle
to `δ` gives an algebra map `tensorPowTLLift` out of the Temperley–Lieb algebra
`TemperleyLieb R δ n`. In an `R`-linear monoidal category with `R`-bilinear tensor
product, in which the closed circle is `δ • 𝟙`, this is an algebra map `tensorPowTLHom` from the
Temperley–Lieb algebra `TemperleyLieb R δ n` to the endomorphisms of `tensorPow V n`.

## Main definitions

* `TauCeti.tensorPowCap`, `TauCeti.tensorPowCup`: the cap and the cup at the first two factors.
* `TauCeti.tlGen`: the endomorphism cap-then-cup at the factors `i` and `i + 1`.
* `TauCeti.tensorPowTLLift`: the action of the Temperley–Lieb algebra through the endomorphisms of
  a tensor power.
* `TauCeti.tensorPowTLHom`: the action of the Temperley–Lieb algebra on a tensor power.

## Main results

* `TauCeti.tensorPowCup_comp_tensorPowCap_comp`,
  `TauCeti.CirclesCommuteAt.whiskerLeft_tensorPowCup_comp_tensorPowCap`: closed circles move past
  morphisms between tensor powers, and past the first factor when the circle is central at `V`.
* `TauCeti.tensorPowCap_comp_cancel`: a cap can be cancelled in front of morphisms to a positive
  tensor power.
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

variable {V} in
/-- A closed circle on the left of a tensor power can be moved past every morphism. -/
@[reassoc]
theorem tensorPowCup_comp_tensorPowCap_comp {m n : ℕ} (f : tensorPow V m ⟶ tensorPow V n) :
    (tensorPowCup V m ≫ tensorPowCap V m) ≫ f = f ≫ tensorPowCup V n ≫ tensorPowCap V n := by
  rw [tensorPowCup_naturality_assoc, tensorPowCap_naturality, Category.assoc]

/-- If the closed circle can be moved past `V`, then a closed circle on the right of the first
factor of a tensor power is a closed circle on the left of all factors. -/
theorem CirclesCommuteAt.whiskerLeft_tensorPowCup_comp_tensorPowCap {V : C} [ExactPairing V V]
    (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) (n : ℕ) :
    V ◁ (tensorPowCup V n ≫ tensorPowCap V n) =
      tensorPowCup V (n + 1) ≫ tensorPowCap V (n + 1) := by
  rw [tensorPowCup_comp_tensorPowCap, tensorPowCup_comp_tensorPowCap]
  exact hc.whiskerLeft_leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom (tensorPow V n)

variable {V} in
/-- A cap at the first two factors can be cancelled in front of morphisms to a positive tensor
power, including the cap `tensorPow V 2 ⟶ 𝟙_`. -/
theorem tensorPowCap_comp_cancel {m n : ℕ} {f g : tensorPow V m ⟶ tensorPow V (n + 1)}
    (h : tensorPowCap V m ≫ f = tensorPowCap V m ≫ g) : f = g := by
  have h₁ : V ◁ f = V ◁ g := by
    simpa using congrArg (fun k ↦ tensorPowCup V (m + 1) ≫ V ◁ k) h
  have h₂ : f ≫ tensorPowCup V (n + 1) = g ≫ tensorPowCup V (n + 1) := by
    rw [tensorPowCup_naturality, tensorPowCup_naturality, h₁]
  simpa using congrArg (· ≫ V ◁ tensorPowCap V n) h₂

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
      simpa only [Category.assoc] using
        congrArg (tensorPowCap V n ≫ ·) (tensorPowCup_comp_tensorPowCap_comp (tensorPowCup V n))
    | succ i =>
      rw [tlGen_succ_succ, ← MonoidalCategory.whiskerLeft_comp, ih (by omega),
        MonoidalCategory.whiskerLeft_comp, ← tensorPowCup_comp_tensorPowCap,
        ← tensorPowCup_comp_tensorPowCap, hc.whiskerLeft_tensorPowCup_comp_tensorPowCap]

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

section Lift

variable {R : Type w} [CommSemiring R] {δ : R} {A : Type*} [Semiring A] [Algebra R A]

/-- **The Temperley–Lieb algebra acts through the endomorphisms of a tensor power of a self-dual
object.** Suppose that the closed circle can be moved past `V`, and let `φ` be a monoid
homomorphism from the endomorphisms of `tensorPow V n` to an `R`-algebra sending the closed circle
to `δ`. Then the generator `e δ i` acts by the image of `tlGen V n i`. -/
def tensorPowTLLift (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) (n : ℕ)
    (φ : End (tensorPow V n) →* A)
    (hφ : φ (End.of (tensorPowCup V n ≫ tensorPowCap V n)) = algebraMap R A δ) :
    TemperleyLieb R δ n →ₐ[R] A :=
  TemperleyLieb.lift (fun i ↦ φ (End.of (tlGen V n i)))
    (fun i ↦ by
      rw [← map_mul, ← End.of_comp, tlGen_comp_self V hc (by omega),
        ← tensorPowCup_comp_tensorPowCap, End.of_comp, map_mul, hφ, Algebra.smul_def])
    (fun {i j} h ↦ by
      rw [← map_mul, ← map_mul, ← End.of_comp, ← End.of_comp]
      rcases h with h | h
      · rw [← h, tlGen_comp_tlGen_succ_comp_tlGen V (by omega)]
      · rw [← h, tlGen_succ_comp_tlGen_comp_tlGen_succ V (by omega)])
    (fun {i j} h ↦ by
      rw [← map_mul, ← map_mul, ← End.of_comp, ← End.of_comp]
      rcases h with h | h
      · rw [tlGen_comp_tlGen_comm V h]
      · rw [tlGen_comp_tlGen_comm V h])

/-- The generator `e δ i` acts by the image of the cap followed by the cup at the factors `i` and
`i + 1`. -/
@[simp]
theorem tensorPowTLLift_e (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) {n : ℕ}
    (φ : End (tensorPow V n) →* A)
    (hφ : φ (End.of (tensorPowCup V n ≫ tensorPowCap V n)) = algebraMap R A δ)
    (i : Fin (n - 1)) :
    tensorPowTLLift V hc n φ hφ (TemperleyLieb.e δ i) = φ (End.of (tlGen V n i)) :=
  TemperleyLieb.lift_e _ _ _ _ i

end Lift

section Linear

variable {R : Type w} [CommSemiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C] {δ : R}

/-- **The Temperley–Lieb algebra acts on the tensor powers of a self-dual object** whose closed
circle is `δ • 𝟙`: the generator `e δ i` acts by the cap followed by the cup at the factors `i` and
`i + 1`. -/
def tensorPowTLHom (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (n : ℕ) :
    TemperleyLieb R δ n →ₐ[R] End (tensorPow V n) :=
  tensorPowTLLift V (hδ ▸ circlesCommuteAt_smul_id δ V) n (MonoidHom.id _) (by
    rw [MonoidHom.id_apply, tensorPowCup_comp_tensorPowCap, hδ, Algebra.algebraMap_eq_smul_one,
      ← End.of_id, ← End.of_smul]
    simp)

/-- The generator `e δ i` acts by the cap followed by the cup at the factors `i` and `i + 1`. -/
@[simp]
theorem tensorPowTLHom_e (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) {n : ℕ} (i : Fin (n - 1)) :
    tensorPowTLHom V hδ n (TemperleyLieb.e δ i) = End.of (tlGen V n i) := by
  rw [tensorPowTLHom, tensorPowTLLift_e, MonoidHom.id_apply]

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
    (tensorPowTLHom V hδ n x).asHom ≫ r = TemperleyLieb.aug x • r :=
  TemperleyLieb.asHom_comp_eq_aug_smul (tensorPowTLHom V hδ n)
    (fun i ↦ (congrArg (End.asHom · ≫ r) (tensorPowTLHom_e V hδ i)).trans (hr i (by omega))) x

end Linear

end TauCeti

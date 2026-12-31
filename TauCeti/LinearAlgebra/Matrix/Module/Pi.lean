/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Module
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Finrank

/-!
# Modules over a product of matrix algebras

Let `m i` be a finite family of finite types and `R` a ring. A module `X` over the
product `∏ i, M_{m i}(R)` of matrix algebras is a product `∏ i, W i ^ m i`, on which the `i`th
matrix algebra acts on the `i`th factor by its action on columns. This is Morita equivalence for a
product of matrix algebras; for one matrix algebra see `TauCeti.RingTheory.Morita.Matrix`.

The *multiplicity space* `W i` consists here of the families `w : m i → X` which the matrix units
`E_{a b}` of the `i`th factor permute like the standard basis of `R ^ m i`. This needs no choice of
an index in `m i`, and allows `m i` to be empty.

Over a division ring `L`, a finite module has coordinates `∏ i, (L ^ r i) ^ m i`. If a family of
elements of the product acts by scalars on each factor, and these scalars separate the factors,
then the number `m i * r i` is the dimension of a simultaneous eigenspace.

## Main definitions

* `Matrix.Module.multiplicitySpace`: the multiplicity space of the `i`th factor.
* `Matrix.Module.piCoordinates`: the isomorphism of `X` with `∀ i, m i → W i`.

## Main results

* `Matrix.Module.exists_linearEquiv_pi_fin`: coordinates on a finite module over a
  division ring.
* `Matrix.Module.exists_linearEquiv_pi_of_algEquiv`: coordinates on a finite representation of an
  algebra isomorphic to a product of matrix algebras, with the dimensions of its factors.

## References

* R. S. Pierce, *Associative Algebras*, GTM 88, for modules over semisimple algebras.
-/

public section

open scoped Matrix.Module

namespace Matrix.Module

variable {R ι : Type*} [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

section Semiring

variable [Semiring R]

/-- The matrix unit `E_{a c}` of the `i`th factor times an element `y` of a product of matrix
algebras is the combination of the matrix units `E_{a b}` with coefficients the row `c` of `y i`. -/
theorem piSingle_single_mul_eq_sum (y : ∀ i, Matrix (m i) (m i) R) (i : ι) (a c : m i) :
    (Pi.single i (single a c (1 : R)) : ∀ i, Matrix (m i) (m i) R) * y =
      ∑ b, y i c b • Pi.single i (single a b (1 : R)) := by
  ext j p q
  rcases eq_or_ne j i with rfl | hj
  · by_cases hp : a = p <;>
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, hp]
  · simp [Finset.sum_apply, Matrix.sum_apply, hj]

/-- The diagonal matrix units of all the factors sum to one. -/
theorem sum_piSingle_single_eq_one [Fintype ι] :
    ∑ i, ∑ a, (Pi.single i (single a a (1 : R)) : ∀ i, Matrix (m i) (m i) R) = 1 := by
  calc _ = ∑ i, Pi.single i (∑ a, single a a (1 : R)) :=
        Finset.sum_congr rfl fun i _ ↦
          (map_sum (AddMonoidHom.single (fun i ↦ Matrix (m i) (m i) R) i) _ _).symm
    _ = 1 := by
        simp_rw [Matrix.sum_single_one]
        exact Finset.univ_sum_single (1 : ∀ i, Matrix (m i) (m i) R)

end Semiring

section MultiplicitySpace

variable [Ring R]

/-- The matrix units commute with the scalars of the base ring. -/
theorem piSingle_single_smul_smul {X : Type*} [AddCommGroup X] [Module R X]
    [Module (∀ i, Matrix (m i) (m i) R) X] [IsScalarTower R (∀ i, Matrix (m i) (m i) R) X] (i : ι)
    (a b : m i) (r : R) (x : X) :
    (Pi.single i (single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) • r • x =
      r • (Pi.single i (single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) • x := by
  have h : (Pi.single i (single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) * (r • 1) =
      r • Pi.single i (single a b (1 : R)) := by
    ext j p q
    rcases eq_or_ne j i with rfl | hj
    · simp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
    · simp [hj]
  rw [← smul_assoc r, ← h, mul_smul, smul_assoc r, one_smul]

variable (R m) (X : Type*) [AddCommGroup X] [Module R X] [Module (∀ i, Matrix (m i) (m i) R) X]
  [IsScalarTower R (∀ i, Matrix (m i) (m i) R) X]

/-- The multiplicity space of the `i`th factor in a module `X` over a product of matrix algebras:
the families `w : m i → X` with `E_{a b} • w c = w a` if `b = c`, and `E_{a b} • w c = 0`
otherwise, for all matrix units `E_{a b}` of the `i`th factor. -/
def multiplicitySpace (i : ι) : Submodule R (m i → X) where
  carrier := {w | ∀ a b c, (Pi.single i (single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) • w c =
    if b = c then w a else 0}
  add_mem' hv hw a b c := by
    rw [Pi.add_apply, smul_add, hv a b c, hw a b c]
    split_ifs <;> simp
  zero_mem' := by simp
  smul_mem' r w hw a b c := by
    rw [Pi.smul_apply, piSingle_single_smul_smul, hw a b c]
    split_ifs <;> simp

variable {R m X}

/-- A family lies in the multiplicity space when the matrix units permute it like the standard basis
of `R ^ m i`. -/
theorem mem_multiplicitySpace_iff {i : ι} {w : m i → X} : w ∈ multiplicitySpace R m X i ↔
    ∀ a b c, (Pi.single i (single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) • w c =
      if b = c then w a else 0 :=
  Iff.rfl

/-- For every `x : X`, the column `b ↦ E_{b a} • x` lies in the multiplicity space. -/
theorem piSingle_single_smul_mem_multiplicitySpace (i : ι) (a : m i) (x : X) :
    (fun b ↦ (Pi.single i (single b a (1 : R)) : ∀ i, Matrix (m i) (m i) R) • x) ∈
      multiplicitySpace R m X i := by
  intro b c d
  rcases eq_or_ne c d with rfl | h <;> simp [smul_smul, ← Pi.single_mul, *]

/-- The matrix units of one factor kill the vectors of the multiplicity space of another. -/
theorem piSingle_single_smul_eq_zero {i j : ι} (hij : i ≠ j) (a b : m i)
    (w : multiplicitySpace R m X j) (c : m j) :
    (Pi.single i (single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) • (w : m j → X) c = 0 := by
  have hc := w.property c c c
  rw [ite_eq_left rfl] at hc
  have h : (Pi.single i (single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) *
      Pi.single j (single c c 1) = 0 := by
    ext k : 1
    rcases eq_or_ne k i with rfl | hk <;> simp [*]
  rw [← hc, smul_smul, h, zero_smul]

variable [Fintype ι]
variable (R m X)

/-- **Coordinates on a module over a product of matrix algebras.** Such a module is the product
over `i` of `m i` copies of its `i`th multiplicity space. The coordinate of `x` at `a : m i` is the
family `b ↦ E_{b a} • x`. -/
def piCoordinates : X ≃ₗ[∀ i, Matrix (m i) (m i) R] ∀ i, m i → multiplicitySpace R m X i where
  toFun x i a := ⟨_, piSingle_single_smul_mem_multiplicitySpace i a x⟩
  map_add' x y := by ext; simp
  map_smul' y x := by
    ext i a b
    simp [smul_smul, Matrix.Module.smul_apply, piSingle_single_mul_eq_sum, Finset.sum_smul]
  invFun y := ∑ i, ∑ a, (y i a : m i → X) a
  left_inv x := by
    simp [← Finset.sum_smul, sum_piSingle_single_eq_one]
  right_inv y := by
    ext i a b
    simp only [Finset.smul_sum]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
    · simpa using (y i a).property b a a
    · exact fun c _ hc ↦ by simpa [hc.symm] using (y i c).property b a c
    · simp
    · exact fun j _ hj ↦ Finset.sum_eq_zero fun c _ ↦ piSingle_single_smul_eq_zero hj.symm b a _ c
    · simp

variable {R m X}

/-- The coordinates of `x` are the families `b ↦ E_{b a} • x`. -/
@[simp]
theorem coe_piCoordinates_apply (x : X) (i : ι) (a b : m i) :
    (piCoordinates R m X x i a : m i → X) b =
      (Pi.single i (single b a (1 : R)) : ∀ i, Matrix (m i) (m i) R) • x :=
  (rfl)

/-- The element with coordinates `y` is the sum of the diagonal entries of `y`. -/
theorem piCoordinates_symm_apply (y : ∀ i, m i → multiplicitySpace R m X i) :
    (piCoordinates R m X).symm y = ∑ i, ∑ a, (y i a : m i → X) a :=
  (rfl)

end MultiplicitySpace

omit [DecidableEq ι] in
/-- **Finite modules over a product of matrix algebras over a division ring.** Such a module is
isomorphic to a product over `i` of `m i` copies of a coordinate space `L ^ r i`. -/
theorem exists_linearEquiv_pi_fin {L : Type*} [DivisionRing L] [Finite ι] (X : Type*)
    [AddCommGroup X] [Module L X] [Module (∀ i, Matrix (m i) (m i) L) X]
    [IsScalarTower L (∀ i, Matrix (m i) (m i) L) X] [Module.Finite L X] :
    ∃ r : ι → ℕ, Nonempty (X ≃ₗ[∀ i, Matrix (m i) (m i) L] ∀ i, m i → Fin (r i) → L) := by
  classical
  have := Fintype.ofFinite ι
  let e (i : ι) := (Module.finBasis L (multiplicitySpace L m X i)).equivFun
  refine ⟨_, ⟨(piCoordinates L m X).trans
    { toFun y i a := e i (y i a)
      invFun y i a := (e i).symm (y i a)
      map_add' y z := by ext; simp
      map_smul' y z := funext fun i ↦ funext fun a ↦ by
        simp [Matrix.Module.smul_apply]
      left_inv y := by simp
      right_inv y := by simp }⟩⟩

/-- **Representations of an algebra isomorphic to a product of matrix algebras.** Let `Φ` be an
isomorphism of the `L`-algebra `A` with `∏ i, M_{m i}(L)`. A finite-dimensional representation `θ`
of `A` has coordinates `∏ i, (L ^ r i) ^ m i` in which `a` acts as the matrices `Φ a`.

Let `z` be a family of elements of `A` whose `i`th matrices are the scalars `χ i`, and suppose that
the families `χ i` are pairwise distinct. Then `m i * r i` is the dimension of the simultaneous
eigenspace of `z` for `χ i`. -/
theorem exists_linearEquiv_pi_of_algEquiv {L A X S ι : Type*} [Field L] [Ring A] [Algebra L A]
    [AddCommGroup X] [Module L X] [Module.Finite L X] [Finite ι] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (Φ : A ≃ₐ[L] ∀ i, Matrix (m i) (m i) L) (θ : A →ₐ[L] Module.End L X)
    {z : S → A} {χ : ι → S → L} (hχ : Function.Injective χ) (hz : ∀ s i, Φ (z s) i = χ i s • 1) :
    ∃ (r : ι → ℕ) (E : X ≃ₗ[L] ∀ i, m i → Fin (r i) → L), (∀ a x, E (θ a x) = Φ a • E x) ∧
      ∀ i, Fintype.card (m i) * r i =
        Module.finrank L ↥(⨅ s, (θ (z s)).eigenspace (χ i s)) := by
  classical
  let ψ : (∀ i, Matrix (m i) (m i) L) →ₐ[L] Module.End L X := θ.comp Φ.symm.toAlgHom
  let _ : Module (∀ i, Matrix (m i) (m i) L) X := Module.compHom X ψ.toRingHom
  -- The action of the product is by definition the one through `ψ`.
  have hψ (y : ∀ i, Matrix (m i) (m i) L) (x : X) : y • x = ψ y x := rfl
  have : IsScalarTower L (∀ i, Matrix (m i) (m i) L) X := ⟨fun c y x ↦ by simp [hψ]⟩
  obtain ⟨r, ⟨E⟩⟩ := exists_linearEquiv_pi_fin (m := m) (L := L) X
  have hE (a : A) (x : X) : E (θ a x) = Φ a • E x := by
    rw [← map_smul, hψ]
    simp [ψ]
  refine ⟨r, E.restrictScalars L, hE, fun i ↦ ?_⟩
  rw [Module.End.finrank_iInf_eigenspace_of_pi (E.restrictScalars L) hχ fun s x i ↦ ?_]
  · simp [Module.finrank_pi_fintype]
  · simp [hE, hz]

end Matrix.Module

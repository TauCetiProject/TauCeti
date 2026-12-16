/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Polynomial tests with a degree bound

A polynomial test is a scalar function on `G` obtained by evaluating a polynomial
in the coordinates `c`. For example, one can test whether the determinant of a
projected linear map vanishes. The submodule `TauCeti.polynomialsDegLEOn c d`
collects tests of degree at most `d`. The coordinates need not separate points.
Substitution of coordinates of degree at most `e` gives a bound of `d * e`.
For `[Finite I]` the tests in coordinates indexed by `I` form a finitely generated
module over a commutative semiring. Over a commutative ring with `[IsNoetherianRing K]`,
every submodule of these tests is also finitely generated.
A matrix of size `n` with entries of degree at most `d`
has determinant of degree at most `n * d`.
-/

public section

open MvPolynomial

namespace TauCeti

variable {G H I J 𝕜 : Type*} [CommSemiring 𝕜]

/-- The image of formal polynomials of total degree at most `d` under evaluation
at the coordinates `c`. -/
noncomputable def polynomialsDegLEOn (c : G → I → 𝕜) (d : ℕ) :
    Submodule 𝕜 (G → 𝕜) :=
  (restrictTotalDegree I 𝕜 d).map ((LinearMap.funLeft 𝕜 𝕜 c).comp (evalₗ 𝕜 I))

/-- The submodule is the image of evaluation on polynomials of degree at most `d`. -/
theorem polynomialsDegLEOn_def (c : G → I → 𝕜) (d : ℕ) :
    polynomialsDegLEOn c d =
      (restrictTotalDegree I 𝕜 d).map ((LinearMap.funLeft 𝕜 𝕜 c).comp (evalₗ 𝕜 I)) := (rfl)

/-- Increasing the degree bound enlarges the submodule of polynomial functions. -/
theorem polynomialsDegLEOn_mono (c : G → I → 𝕜) : Monotone (polynomialsDegLEOn c) :=
  fun _ _ h ↦ Submodule.map_mono (restrictTotalDegree_mono I 𝕜 h)

/-- A function represented in the coordinates `c` by a polynomial of degree at most `d`. -/
def IsPolynomialDegLE (c : G → I → 𝕜) (d : ℕ) (f : G → 𝕜) : Prop :=
  f ∈ polynomialsDegLEOn c d

variable {c : G → I → 𝕜} {d e : ℕ} {f : G → 𝕜}

/-- A polynomial function has a representative of the specified degree bound. -/
theorem mem_polynomialsDegLEOn_iff : f ∈ polynomialsDegLEOn c d ↔
    ∃ p : MvPolynomial I 𝕜, p.totalDegree ≤ d ∧ ∀ g, eval (c g) p = f g := by
  simp only [polynomialsDegLEOn_def, Submodule.mem_map, mem_restrictTotalDegree,
    _root_.funext_iff, LinearMap.comp_apply, LinearMap.funLeft_apply, evalₗ_apply]

/-- The degree predicate is membership in the submodule of polynomial functions. -/
theorem isPolynomialDegLE_iff_mem : IsPolynomialDegLE c d f ↔ f ∈ polynomialsDegLEOn c d :=
  Iff.rfl

/-- The degree predicate supplies a representative of degree at most `d`. -/
theorem isPolynomialDegLE_iff : IsPolynomialDegLE c d f ↔
    ∃ p : MvPolynomial I 𝕜, p.totalDegree ≤ d ∧ ∀ g, eval (c g) p = f g :=
  isPolynomialDegLE_iff_mem.trans mem_polynomialsDegLEOn_iff

/-- Evaluation of a polynomial always satisfies its own total degree bound. -/
theorem _root_.MvPolynomial.isPolynomialDegLE_eval (p : MvPolynomial I 𝕜) (c : G → I → 𝕜) :
    IsPolynomialDegLE c p.totalDegree (fun g ↦ eval (c g) p) :=
  isPolynomialDegLE_iff.mpr ⟨p, le_rfl, fun _ ↦ rfl⟩

namespace IsPolynomialDegLE

theorem const (r : 𝕜) : IsPolynomialDegLE c 0 (fun _ ↦ r) :=
  isPolynomialDegLE_iff.mpr ⟨C r, (totalDegree_C _).le, fun _ ↦ eval_C _⟩

theorem coord (i : I) : IsPolynomialDegLE c 1 (fun g ↦ c g i) :=
  isPolynomialDegLE_iff.mpr ⟨X i, totalDegree_X_le _, fun _ ↦ eval_X _⟩

theorem mono (hf : IsPolynomialDegLE c d f) (hle : d ≤ e) : IsPolynomialDegLE c e f :=
  polynomialsDegLEOn_mono c hle hf

theorem zero : IsPolynomialDegLE c d 0 :=
  (polynomialsDegLEOn c d).zero_mem

theorem add {g : G → 𝕜} (hf : IsPolynomialDegLE c d f) (hg : IsPolynomialDegLE c d g) :
    IsPolynomialDegLE c d (f + g) :=
  (polynomialsDegLEOn c d).add_mem hf hg

theorem neg {K : Type*} [CommRing K] {b : G → I → K} {p : G → K}
    (hp : IsPolynomialDegLE b d p) : IsPolynomialDegLE b d (-p) :=
  (polynomialsDegLEOn b d).neg_mem hp

theorem sub {K : Type*} [CommRing K] {b : G → I → K} {p q : G → K}
    (hp : IsPolynomialDegLE b d p) (hq : IsPolynomialDegLE b d q) :
    IsPolynomialDegLE b d (p - q) :=
  (polynomialsDegLEOn b d).sub_mem hp hq

theorem mul {h : G → 𝕜} (hf : IsPolynomialDegLE c d f) (hh : IsPolynomialDegLE c e h) :
    IsPolynomialDegLE c (d + e) (fun g ↦ f g * h g) := by
  obtain ⟨p, hp, he⟩ := isPolynomialDegLE_iff.mp hf
  obtain ⟨q, hq, he'⟩ := isPolynomialDegLE_iff.mp hh
  have hm := mul_mem_restrictTotalDegree ((mem_restrictTotalDegree _ _ _).mpr hp)
    ((mem_restrictTotalDegree _ _ _).mpr hq)
  exact isPolynomialDegLE_iff.mpr ⟨p * q, (mem_restrictTotalDegree _ _ _).mp hm,
    fun g ↦ by rw [map_mul, he, he']⟩

/-- The sum of the individual degree bounds bounds the degree of a finite product. -/
theorem prod {a : J → G → 𝕜} {b : J → ℕ} (s : Finset J)
    (h : ∀ i ∈ s, IsPolynomialDegLE c (b i) (a i)) :
    IsPolynomialDegLE c (∑ i ∈ s, b i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact const 1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem pow (hf : IsPolynomialDegLE c d f) (n : ℕ) : IsPolynomialDegLE c (n * d) (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    exact const 1
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul hf

/-- Substitution multiplies the degree bounds of the test and of its coordinates. -/
theorem comp {b : H → J → 𝕜} (hf : IsPolynomialDegLE c d f)
    (a : H → G) (ha : ∀ i, IsPolynomialDegLE b e (fun x ↦ c (a x) i)) :
    IsPolynomialDegLE b (d * e) (fun x ↦ f (a x)) := by
  obtain ⟨p, hp, he⟩ := isPolynomialDegLE_iff.mp hf
  choose q hq hv using fun i ↦ isPolynomialDegLE_iff.mp (ha i)
  refine isPolynomialDegLE_iff.mpr ⟨aeval q p,
    (totalDegree_aeval_le p fun i _ ↦ hq i).trans (Nat.mul_le_mul_right e hp), ?_⟩
  intro x
  rw [← aeval_eq_eval, comp_aeval_apply]
  simp only [aeval_eq_eval, hv, he]

/-- A change of coordinates of degree at most one preserves the degree bound. -/
theorem comp_one {b : H → J → 𝕜} (hf : IsPolynomialDegLE c d f)
    (a : H → G) (ha : ∀ i, IsPolynomialDegLE b 1 (fun x ↦ c (a x) i)) :
    IsPolynomialDegLE b d (fun x ↦ f (a x)) := by
  simpa only [mul_one] using hf.comp a ha

theorem const_mul (hf : IsPolynomialDegLE c d f) (r : 𝕜) :
    IsPolynomialDegLE c d (fun g ↦ r * f g) :=
  (polynomialsDegLEOn c d).smul_mem r hf

theorem mul_const (hf : IsPolynomialDegLE c d f) (r : 𝕜) :
    IsPolynomialDegLE c d (fun g ↦ f g * r) := by
  simpa only [mul_comm] using hf.const_mul r

theorem sum {a : J → G → 𝕜} (s : Finset J)
    (h : ∀ i ∈ s, IsPolynomialDegLE c d (a i)) :
    IsPolynomialDegLE c d (fun g ↦ ∑ i ∈ s, a i g) := by
  apply isPolynomialDegLE_iff_mem.mpr
  simpa only [Finset.sum_fn] using (polynomialsDegLEOn c d).sum_mem h

/-- If each matrix entry has a representative of degree at most `d`,
the determinant has a representative of degree at most the matrix size times `d`. -/
theorem det {K : Type*} [CommRing K] {c : G → I → K}
    [Fintype J] [DecidableEq J] {A : G → Matrix J J K}
    (h : ∀ i j, IsPolynomialDegLE c d (fun g ↦ A g i j)) :
    IsPolynomialDegLE c (Fintype.card J * d) (fun g ↦ (A g).det) := by
  choose p hp he using fun i j ↦ isPolynomialDegLE_iff.mp (h i j)
  refine isPolynomialDegLE_iff.mpr ⟨(Matrix.of p).det, totalDegree_det_le hp, ?_⟩
  intro g
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact he i j g

end IsPolynomialDegLE

instance {K : Type*} [CommSemiring K] [Finite I]
    (c : G → I → K) (d : ℕ) : Module.Finite K (polynomialsDegLEOn c d) := by
  rw [polynomialsDegLEOn_def]
  infer_instance

/-- Every submodule of tests of bounded degree in finitely many coordinates
is finitely generated over a Noetherian ring. -/
theorem module_finite_of_forall_isPolynomialDegLE {K : Type*}
    [CommRing K] [IsNoetherianRing K] [Finite I]
    {c : G → I → K} {V : Submodule K (G → K)}
    (hv : ∀ f ∈ V, IsPolynomialDegLE c d f) : Module.Finite K V := by
  have hle : V ≤ polynomialsDegLEOn c d :=
    fun {f} hf ↦ isPolynomialDegLE_iff_mem.mp (hv f hf)
  exact Module.Finite.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.StandardBivector
import Mathlib.Basic.Complex.BigOperators
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Quadratic Majorana Hamiltonians

For a real `m × m` matrix `A`, the quadratic Hamiltonian in the Majorana generators
`c_0, …, c_{m-1}` of `CliffordAlgebra (cliffordForm m)` is

`H_A = (i / 4) ∑ l k, A l k • c_l c_k`

[Kit, (3)]. With `m = 2 N` it is the general Hamiltonian of `N` fermionic modes that is quadratic
in the annihilation and creation operators, pairing terms included, up to a scalar. Only the skew
part of `A` matters up to a scalar, since `c_l c_k + c_k c_l = 2 δ_lk`, so the main results take
`Aᵀ = -A`. For such `A` the commutator with `H_A` acts on the real span of the generators,
`c(v) = ∑ l, v l • c_l`, as the matrix `i A`, and `A ↦ -i H_A` preserves commutators. This is what
reduces the spectral theory of `H_A` to the linear algebra of `A`.

## Main definitions

* `TauCeti.TemperleyLieb.majoranaVector`: the real combination `c(v) = ∑ l, v l • c_l`.
* `TauCeti.TemperleyLieb.quadraticHamiltonian`: the quadratic Hamiltonian `H_A`.

## Main results

* `TauCeti.TemperleyLieb.quadraticHamiltonian_eq_bivectorExterior`: for skew-symmetric `A`,
  `H_A = i • bivectorExterior (cliffordForm m) ((bivectorEquivSo m ℂ).symm A)`, with `A` read in
  `LieAlgebra.Orthogonal.so (Fin m) ℂ`.
* `TauCeti.TemperleyLieb.quadraticHamiltonian_lie_majoranaVector`: for skew-symmetric `A`,
  `[H_A, c(v)] = i c(A v)`.
* `TauCeti.TemperleyLieb.quadraticHamiltonian_lie`: for skew-symmetric `A` and any real `B`,
  `[H_A, H_B] = i H_{AB - BA}`.
* `TauCeti.TemperleyLieb.quadraticHamiltonian_mem_even`: `H_A` is even.
* `TauCeti.TemperleyLieb.cliffordAdjoint_quadraticHamiltonian`: `H_A† = H_{-Aᵀ}`, so `H_A` is
  self-adjoint for skew-symmetric `A`
  (`TauCeti.TemperleyLieb.cliffordAdjoint_quadraticHamiltonian_of_transpose_eq_neg`).
* `TauCeti.TemperleyLieb.quadraticHamiltonian_injOn`: `A ↦ H_A` is injective on skew-symmetric
  matrices.

## Implementation notes

Commutators are written out as `x * y - y * x`: the Clifford algebra carries no global Lie ring
structure. For skew-symmetric `A`, `H_A` is `i` times the Clifford bivector of the exterior
bivector `CliffordAlgebra.bivectorEquivSo` assigns to `A`, so the commutator with a generator is
`CliffordAlgebra.ι_bivectorEquivSo_mulVec_of_polar`. Since `[H_A, -]` is a derivation, this
determines the commutator with the complex quadratic element `∑ l k, M l k • c_l c_k` of any
complex matrix `M`; `H_B` is `i / 4` times the one of the complexification of `B`, which gives
`[H_A, H_B]` for every real `B`, not only the skew-symmetric `B` covered by the Lie equivalence
`bivectorEquivSo`.

## References

* [Kit] A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*, Physics-Uspekhi 44 (2001),
  suppl., 131–136, arXiv:cond-mat/0010440.
-/

public section

open scoped ComplexConjugate Matrix

namespace TauCeti.TemperleyLieb

/-! ### Quadratic elements with complex coefficients -/

/-- The quadratic element `∑ l k, M l k • (c_l * c_k)` for a complex matrix `M`. -/
private noncomputable def quadraticElement {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    CliffordAlgebra (cliffordForm m) :=
  ∑ l, ∑ k, M l k • (majorana m l * majorana m k)

/-- The quadratic element is additive in its matrix. -/
private theorem quadraticElement_add {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℂ) :
    quadraticElement (M + N) = quadraticElement M + quadraticElement N := by
  simp [quadraticElement, add_smul, Finset.sum_add_distrib]

/-- The quadratic element is homogeneous in its matrix. -/
private theorem quadraticElement_smul {m : ℕ} (z : ℂ) (M : Matrix (Fin m) (Fin m) ℂ) :
    quadraticElement (z • M) = z • quadraticElement M := by
  simp [quadraticElement, Finset.smul_sum, smul_smul]

/-- The commutator `x * y - y * x`, as a linear function of `y`. -/
private theorem mul_sub_mul_eq_mulLeft_sub_mulRight {m : ℕ}
    (x y : CliffordAlgebra (cliffordForm m)) :
    x * y - y * x = (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) y :=
  (rfl)

/-- Multiplying generators on the left by a matrix, as a quadratic element. -/
private theorem sum_smul_sum_smul_majorana_mul {m : ℕ} (S N : Matrix (Fin m) (Fin m) ℂ) :
    ∑ l, ∑ k, N l k • ((∑ a, S a l • majorana m a) * majorana m k) =
      quadraticElement (S * N) := by
  simp only [quadraticElement, Matrix.mul_apply, Finset.sum_mul, Finset.smul_sum, Finset.sum_smul,
    smul_mul_assoc, smul_smul]
  rw [Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  simp [mul_comm]

/-- Multiplying generators on the right by a matrix, as a quadratic element. -/
private theorem sum_smul_majorana_mul_sum_smul {m : ℕ} (T N : Matrix (Fin m) (Fin m) ℂ) :
    ∑ l, ∑ k, N l k • (majorana m l * ∑ b, T b k • majorana m b) =
      quadraticElement (N * Tᵀ) := by
  simp only [quadraticElement, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.smul_sum, Finset.sum_smul, mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]

/-- An element whose commutator with each generator `c_l` is `∑ a, S a l • c_a` has commutator
`q(S N) + q(N Sᵀ)` with the quadratic element `q(N)`. -/
private theorem lie_quadraticElement_of_lie_majorana {m : ℕ} {x : CliffordAlgebra (cliffordForm m)}
    {S : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ l, x * majorana m l - majorana m l * x = ∑ a, S a l • majorana m a)
    (N : Matrix (Fin m) (Fin m) ℂ) :
    x * quadraticElement N - quadraticElement N * x =
      quadraticElement (S * N) + quadraticElement (N * Sᵀ) := by
  have hder (a b : CliffordAlgebra (cliffordForm m)) :
      x * (a * b) - a * b * x = (x * a - a * x) * b + a * (x * b - b * x) := by
    noncomm_ring
  rw [mul_sub_mul_eq_mulLeft_sub_mulRight, quadraticElement, ← sum_smul_sum_smul_majorana_mul,
    ← sum_smul_majorana_mul_sum_smul, ← Finset.sum_add_distrib]
  simp only [map_sum, map_smul, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, ← Finset.sum_add_distrib, ← smul_add, hder, h]

/-! ### Real combinations of generators -/

/-- The real combination `c(v) = ∑ l, v l • c_l` of the Majorana generators. -/
noncomputable def majoranaVector {m : ℕ} (v : Fin m → ℝ) : CliffordAlgebra (cliffordForm m) :=
  ∑ l, (v l : ℂ) • majorana m l

/-- Unfolding `majoranaVector` as a sum over the generators. -/
theorem majoranaVector_def {m : ℕ} (v : Fin m → ℝ) :
    majoranaVector v = ∑ l, (v l : ℂ) • majorana m l :=
  (rfl)

/-- `c(v)` is the Clifford embedding of the complexification of `v`. -/
theorem majoranaVector_eq_ι {m : ℕ} (v : Fin m → ℝ) :
    majoranaVector v = CliffordAlgebra.ι (cliffordForm m) (fun l ↦ (v l : ℂ)) := by
  rw [ι_cliffordForm_eq_sum_majorana, majoranaVector_def]

/-- The real combination of the `l`-th standard basis vector is the generator `c_l`. -/
@[simp]
theorem majoranaVector_single {m : ℕ} (l : Fin m) :
    majoranaVector (Pi.single l 1) = majorana m l := by
  simp [majoranaVector_def, Pi.single_apply]

/-- `c(0) = 0`. -/
@[simp]
theorem majoranaVector_zero {m : ℕ} : majoranaVector (0 : Fin m → ℝ) = 0 := by
  simp [majoranaVector_def]

/-- `c(v + w) = c(v) + c(w)`. -/
@[simp]
theorem majoranaVector_add {m : ℕ} (v w : Fin m → ℝ) :
    majoranaVector (v + w) = majoranaVector v + majoranaVector w := by
  simp [majoranaVector_def, add_smul, Finset.sum_add_distrib]

/-- `c(r v) = r c(v)`. -/
@[simp]
theorem majoranaVector_smul {m : ℕ} (r : ℝ) (v : Fin m → ℝ) :
    majoranaVector (r • v) = (r : ℂ) • majoranaVector v := by
  simp only [majoranaVector_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum,
    smul_smul]

/-- `c(-v) = -c(v)`. -/
@[simp]
theorem majoranaVector_neg {m : ℕ} (v : Fin m → ℝ) :
    majoranaVector (-v) = -majoranaVector v := by
  simp [majoranaVector_def, neg_smul]

/-- `c(v - w) = c(v) - c(w)`. -/
@[simp]
theorem majoranaVector_sub {m : ℕ} (v w : Fin m → ℝ) :
    majoranaVector (v - w) = majoranaVector v - majoranaVector w := by
  simp [sub_eq_add_neg]

/-- Distinct real vectors give distinct combinations of generators. -/
theorem majoranaVector_injective {m : ℕ} :
    Function.Injective (majoranaVector : (Fin m → ℝ) → CliffordAlgebra (cliffordForm m)) := by
  intro v w h
  rw [majoranaVector_eq_ι, majoranaVector_eq_ι] at h
  funext l
  exact_mod_cast congrFun (CliffordAlgebra.ι_injective_of_free _ h) l

/-- `c(v) = c(w)` exactly when `v = w`. -/
@[simp]
theorem majoranaVector_inj {m : ℕ} {v w : Fin m → ℝ} :
    majoranaVector v = majoranaVector w ↔ v = w :=
  majoranaVector_injective.eq_iff

/-- A real combination of generators is self-adjoint. -/
@[simp]
theorem cliffordAdjoint_majoranaVector {m : ℕ} (v : Fin m → ℝ) :
    cliffordAdjoint m (majoranaVector v) = majoranaVector v := by
  simp [majoranaVector_def]

/-! ### The quadratic Hamiltonian -/

/-- The quadratic Hamiltonian `H_A = (i / 4) ∑ l k, A l k • c_l c_k` of a real matrix `A`
[Kit, (3)]. -/
noncomputable def quadraticHamiltonian {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    CliffordAlgebra (cliffordForm m) :=
  (Complex.I / 4) • ∑ l, ∑ k, (A l k : ℂ) • (majorana m l * majorana m k)

/-- Unfolding `quadraticHamiltonian` as a double sum over the generators. -/
theorem quadraticHamiltonian_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian A =
      (Complex.I / 4) • ∑ l, ∑ k, (A l k : ℂ) • (majorana m l * majorana m k) :=
  (rfl)

/-- `H_A` is `i / 4` times the quadratic element of the complexification of `A`. -/
private theorem quadraticHamiltonian_eq_quadraticElement {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian A = (Complex.I / 4) • quadraticElement (A.map (↑)) :=
  (rfl)

/-- `H_0 = 0`. -/
@[simp]
theorem quadraticHamiltonian_zero {m : ℕ} :
    quadraticHamiltonian (0 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
  simp [quadraticHamiltonian_def]

/-- `H_{A + B} = H_A + H_B`. -/
@[simp]
theorem quadraticHamiltonian_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian (A + B) = quadraticHamiltonian A + quadraticHamiltonian B := by
  simp [quadraticHamiltonian_def, add_smul, Finset.sum_add_distrib, smul_add]

/-- `H_{r A} = r H_A`. -/
@[simp]
theorem quadraticHamiltonian_smul {m : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian (r • A) = (r : ℂ) • quadraticHamiltonian A := by
  simp only [quadraticHamiltonian_def, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Finset.smul_sum, smul_smul, mul_left_comm]

/-- `H_{-A} = -H_A`. -/
@[simp]
theorem quadraticHamiltonian_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian (-A) = -quadraticHamiltonian A := by
  simp [quadraticHamiltonian_def, neg_smul]

/-- `H_{A - B} = H_A - H_B`. -/
@[simp]
theorem quadraticHamiltonian_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian (A - B) = quadraticHamiltonian A - quadraticHamiltonian B := by
  simp [sub_eq_add_neg]

/-- `H_A` lies in the even Clifford subalgebra. -/
theorem quadraticHamiltonian_mem_even {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian A ∈ EvenClifford m :=
  Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun l _ ↦ Subalgebra.sum_mem _ fun k _ ↦
    Subalgebra.smul_mem _ (majorana_mul_majorana_mem_even m l k) _) _

/-- The adjoint of `H_A` is `H_{-Aᵀ}`. -/
@[simp]
theorem cliffordAdjoint_quadraticHamiltonian {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    cliffordAdjoint m (quadraticHamiltonian A) = quadraticHamiltonian (-Aᵀ) := by
  simp only [quadraticHamiltonian_def, map_smulₛₗ, map_sum, cliffordAdjoint_mul,
    cliffordAdjoint_majorana, Complex.conj_ofReal, map_div₀, Complex.conj_I, map_ofNat,
    Matrix.neg_apply, Matrix.transpose_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp [neg_div, smul_neg]

/-- For skew-symmetric `A`, the quadratic Hamiltonian `H_A` is self-adjoint. -/
theorem cliffordAdjoint_quadraticHamiltonian_of_transpose_eq_neg {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = -A) :
    cliffordAdjoint m (quadraticHamiltonian A) = quadraticHamiltonian A := by
  rw [cliffordAdjoint_quadraticHamiltonian, hA, neg_neg]

/-! ### The bivector form -/

/-- The inverse of `CliffordAlgebra.bivectorEquivSo` on a skew-symmetric matrix `X` is
`∑ l k, (X l k / 4) • (e_l ∧ e_k)`. -/
private theorem bivectorEquivSo_symm_eq_sum {m : ℕ} (X : LieAlgebra.Orthogonal.so (Fin m) ℂ) :
    let Q := QuadraticMap.weightedSumSquares ℂ (1 : Fin m → ℂ)
    letI := CliffordAlgebra.bivectorLieRing Q
    letI := CliffordAlgebra.bivectorLieAlgebra Q
    (CliffordAlgebra.bivectorEquivSo m ℂ).symm X =
      ∑ l, ∑ k, ((X : Matrix (Fin m) (Fin m) ℂ) l k / 4) •
        exteriorPower.ιMulti ℂ 2 ![(Pi.single l 1 : Fin m → ℂ), Pi.single k 1] := by
  intro Q
  let _ := CliffordAlgebra.bivectorLieRing Q
  let _ := CliffordAlgebra.bivectorLieAlgebra Q
  have hX : (X : Matrix (Fin m) (Fin m) ℂ)ᵀ = -X :=
    (LieAlgebra.Orthogonal.mem_so _ _ _).1 X.property
  rw [LieEquiv.symm_apply_eq]
  ext i j
  have hji : (X : Matrix (Fin m) (Fin m) ℂ) j i = -(X : Matrix (Fin m) (Fin m) ℂ) i j := by
    simpa using congrFun (congrFun hX i) j
  simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Matrix.sum_apply, Matrix.smul_apply]
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, hji]
  ring

/-- **The quadratic Hamiltonian as a Clifford bivector**: if the skew-symmetric complex matrix
`X` is the complexification of `A`, then `H_A` is `i` times the Clifford bivector of the exterior
bivector that `CliffordAlgebra.bivectorEquivSo` assigns to `X`. -/
theorem quadraticHamiltonian_eq_bivectorExterior {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (X : LieAlgebra.Orthogonal.so (Fin m) ℂ) (hX : (X : Matrix (Fin m) (Fin m) ℂ) = A.map (↑)) :
    let Q := QuadraticMap.weightedSumSquares ℂ (1 : Fin m → ℂ)
    letI := CliffordAlgebra.bivectorLieRing Q
    letI := CliffordAlgebra.bivectorLieAlgebra Q
    quadraticHamiltonian A = Complex.I •
      CliffordAlgebra.bivectorExterior (cliffordForm m)
        ((CliffordAlgebra.bivectorEquivSo m ℂ).symm X) := by
  intro Q
  let _ := CliffordAlgebra.bivectorLieRing Q
  let _ := CliffordAlgebra.bivectorLieAlgebra Q
  have hskew (l k : Fin m) : (A k l : ℂ) = -A l k := by
    have hXT := (LieAlgebra.Orthogonal.mem_so _ _ _).1 X.property
    simpa [hX] using congrFun (congrFun hXT l) k
  rw [bivectorEquivSo_symm_eq_sum, hX, quadraticHamiltonian_def]
  simp only [map_sum, map_smul, CliffordAlgebra.bivectorExterior_apply_ιMulti,
    CliffordAlgebra.bivector_def, ← majorana_def, Matrix.map_apply, smul_sub,
    Finset.sum_sub_distrib]
  have hswap : ∑ l, ∑ k, ((A l k : ℂ) / 4) • ⅟(2 : ℂ) • (majorana m k * majorana m l) =
      -∑ l, ∑ k, ((A l k : ℂ) / 4) • ⅟(2 : ℂ) • (majorana m l * majorana m k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hskew, neg_div, neg_smul]
  rw [hswap, smul_neg, sub_neg_eq_add, ← two_smul ℂ]
  simp only [Finset.smul_sum, smul_smul, invOf_eq_inv]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ring

/-- For skew-symmetric `A`, the commutator of `H_A` with the Clifford generator of a complex
vector `y` is `i` times the generator of `A y`. -/
private theorem quadraticHamiltonian_lie_ι {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : Aᵀ = -A) (y : Fin m → ℂ) :
    quadraticHamiltonian A * CliffordAlgebra.ι (cliffordForm m) y -
        CliffordAlgebra.ι (cliffordForm m) y * quadraticHamiltonian A =
      Complex.I • CliffordAlgebra.ι (cliffordForm m) (A.map (↑) *ᵥ y) := by
  let Q := QuadraticMap.weightedSumSquares ℂ (1 : Fin m → ℂ)
  let _ := CliffordAlgebra.bivectorLieRing Q
  let _ := CliffordAlgebra.bivectorLieAlgebra Q
  let X : LieAlgebra.Orthogonal.so (Fin m) ℂ :=
    ⟨A.map (↑), (LieAlgebra.Orthogonal.mem_so _ _ _).2 (by
      rw [← Matrix.transpose_map, hA, Matrix.map_neg _ Complex.ofReal_neg])⟩
  have hpolar (a b : Fin m → ℂ) :
      QuadraticMap.polar (cliffordForm m) a b = 2 * ∑ i, a i * b i := by
    rw [QuadraticMap.polar, cliffordForm_apply, cliffordForm_apply, cliffordForm_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  have h := CliffordAlgebra.ι_bivectorEquivSo_mulVec_of_polar m ℂ (cliffordForm m) hpolar
    ((CliffordAlgebra.bivectorEquivSo m ℂ).symm X) y
  rw [LieEquiv.apply_symm_apply,
    CliffordAlgebra.coe_bivectorExteriorEquivQuadraticLieSubalgebra_apply, Ring.lie_def] at h
  rw [quadraticHamiltonian_eq_bivectorExterior X rfl, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    h]

/-- For skew-symmetric `A`, the commutator of `H_A` with a generator `c_l` is `i c(A e_l)`. -/
private theorem quadraticHamiltonian_lie_majorana {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : Aᵀ = -A) (l : Fin m) :
    quadraticHamiltonian A * majorana m l - majorana m l * quadraticHamiltonian A =
      Complex.I • ∑ a, (A a l : ℂ) • majorana m a := by
  rw [majorana_def, quadraticHamiltonian_lie_ι hA, Matrix.mulVec_single_one,
    ι_cliffordForm_eq_sum_majorana]
  simp

/-- **The commutator of a quadratic Hamiltonian with a generator**: for skew-symmetric `A`,
`[H_A, c(v)] = i c(A v)`. -/
theorem quadraticHamiltonian_lie_majoranaVector {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : Aᵀ = -A) (v : Fin m → ℝ) :
    quadraticHamiltonian A * majoranaVector v - majoranaVector v * quadraticHamiltonian A =
      Complex.I • majoranaVector (A *ᵥ v) := by
  rw [majoranaVector_eq_ι, majoranaVector_eq_ι, quadraticHamiltonian_lie_ι hA]
  congr 2
  funext l
  exact (RingHom.map_mulVec Complex.ofRealHom A v l).symm

/-- **The commutator of two quadratic Hamiltonians**: for skew-symmetric `A` and any real `B`,
`[H_A, H_B] = i H_{AB - BA}`. -/
theorem quadraticHamiltonian_lie {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = -A)
    (B : Matrix (Fin m) (Fin m) ℝ) :
    quadraticHamiltonian A * quadraticHamiltonian B -
        quadraticHamiltonian B * quadraticHamiltonian A =
      Complex.I • quadraticHamiltonian (A * B - B * A) := by
  have hS (l : Fin m) :
      quadraticHamiltonian A * majorana m l - majorana m l * quadraticHamiltonian A =
        ∑ a, (Complex.I • A.map ((↑) : ℝ → ℂ)) a l • majorana m a := by
    simp only [quadraticHamiltonian_lie_majorana hA, Finset.smul_sum, smul_smul, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
  have hM : Complex.I • A.map ((↑) : ℝ → ℂ) * B.map (↑) +
      B.map (↑) * (Complex.I • A.map ((↑) : ℝ → ℂ))ᵀ =
        Complex.I • (A * B - B * A).map (↑) := by
    rw [Matrix.transpose_smul, ← Matrix.transpose_map, hA, Matrix.map_neg _ Complex.ofReal_neg]
    ext a b
    simp [Matrix.mul_apply, Finset.mul_sum, sub_eq_add_neg, mul_add]
  rw [quadraticHamiltonian_eq_quadraticElement B, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    lie_quadraticElement_of_lie_majorana hS, ← quadraticElement_add, hM, quadraticElement_smul,
    quadraticHamiltonian_eq_quadraticElement, smul_comm]

/-- `A ↦ H_A` is injective on skew-symmetric matrices. -/
theorem quadraticHamiltonian_injOn {m : ℕ} :
    Set.InjOn (quadraticHamiltonian : Matrix (Fin m) (Fin m) ℝ → _) {A | Aᵀ = -A} := by
  intro A hA B hB h
  refine Matrix.ext_iff_mulVec.mpr fun v ↦ majoranaVector_injective ?_
  have hv := quadraticHamiltonian_lie_majoranaVector hA v
  rw [h, quadraticHamiltonian_lie_majoranaVector hB v] at hv
  exact smul_right_injective _ Complex.I_ne_zero hv.symm

end TauCeti.TemperleyLieb

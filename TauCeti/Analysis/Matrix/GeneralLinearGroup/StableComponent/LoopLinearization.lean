/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
import TauCeti.Analysis.Fourier.VectorValued
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.CompanionPencil

/-!
# Linearization of invertible loops

Let `A` be a unital complex Banach algebra and let `C(AddCircle T, A)` be the Banach algebra of
continuous loops in `A`, with the central invertible loop `z = fourier 1`. This file reduces
invertible matrices of loops to loops of degree one in `z`, up to homotopy and stabilization. It
is the first half of the proof that the Bott map is onto; the spectral separation of the
linear loops `a + z b` into the parts inside and outside the unit circle is the other half.

* **Reduction to polynomials.** Every invertible matrix `u` over `C(AddCircle T, A)` is joined by a
  path of invertible matrices to a Laurent polynomial in `z` with coefficients matrices over `A`.
  Indeed Laurent polynomials are dense and the path component of `u` is open. So for some `N`
  the matrix `zᴺ u` is joined to a polynomial `a₀ + a₁ z + ⋯ + a_{2N} z^{2N}`
  (`TauCeti.exists_joined_scalar_fourierUnit_mul_eq_sum`).
* **Reduction to degree one.** An invertible polynomial `p` is joined, after stabilization to
  `diag(p, 1, …, 1)`, to its companion pencil, whose entries have degree at most one in `z`
  (`TauCeti.exists_joined_stabilizeGL_companionPencil`).

On the stable component group `GL_∞ / (GL_∞)₀`, this says that every class `x` over
`C(AddCircle T, A)` becomes the class of an invertible linear loop `a + z b`, with `a` and `b`
square matrices over `A`, after multiplication by the class of a scalar loop `zᴺ`
(`TauCeti.StableComponentGroup.exists_mk_scalar_fourierUnit_mul_eq_mk_linear`).

The Banach algebra `A` is arbitrary. In particular it may be the algebra of continuous functions
from `[0, 1]` to another Banach algebra, and then the statements are about homotopies of loops.

## Main definitions

* `AddCircle.fourierUnit`: the invertible loop `zⁿ`, with values in the scalars of `A`.

## Main statements

* `TauCeti.exists_joined_scalar_fourierUnit_mul_eq_sum`: reduction to polynomial loops.
* `TauCeti.StableComponentGroup.exists_mk_scalar_fourierUnit_mul_eq_mk_linear`: reduction to
  linear loops.
-/

public section

noncomputable section

open Matrix Finset

variable {T : ℝ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

namespace AddCircle

variable (A) in
/-- The invertible loop `zⁿ = fourier n`, as a loop in the scalars of the algebra `A`. -/
def fourierUnit (n : ℤ) : C(AddCircle T, A)ˣ where
  val := fourier n • 1
  inv := fourier (-n) • 1
  val_inv := ContinuousMap.ext fun x ↦ by
    rw [mul_apply, ContinuousMap.smul_apply', ContinuousMap.smul_apply', one_apply,
      smul_mul_smul_comm, ← fourier_add]
    simp
  inv_val := ContinuousMap.ext fun x ↦ by
    rw [mul_apply, ContinuousMap.smul_apply', ContinuousMap.smul_apply', one_apply,
      smul_mul_smul_comm, ← fourier_add]
    simp

@[simp]
theorem fourierUnit_apply (n : ℤ) (x : AddCircle T) :
    (fourierUnit A n : C(AddCircle T, A)ˣ).val x = fourier n x • 1 :=
  (rfl)

@[simp]
theorem fourierUnit_zero : fourierUnit A (T := T) 0 = 1 :=
  Units.ext <| ContinuousMap.ext fun x ↦ by simp

theorem fourierUnit_add (m n : ℤ) :
    fourierUnit A (T := T) (m + n) = fourierUnit A m * fourierUnit A n :=
  Units.ext <| ContinuousMap.ext fun x ↦ by
    rw [Units.val_mul, mul_apply, fourierUnit_apply, fourierUnit_apply,
      fourierUnit_apply, fourier_add, smul_mul_smul_comm, one_mul]

theorem fourierUnit_one_pow (k : ℕ) : fourierUnit A (T := T) 1 ^ k = fourierUnit A k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourierUnit_add]

end AddCircle

namespace TauCeti

variable [CompleteSpace A] [Fact (0 < T)]

/-- **Reduction of invertible loops to polynomial loops**: for an invertible matrix `u` of loops in
the complex Banach algebra `A`, some `zᴺ u`, with `z = fourier 1`, is joined by a path of invertible
matrices to a polynomial `a₀ + a₁ z + ⋯ + a_{2N} z^{2N}` with coefficients square matrices over
`A`. -/
theorem exists_joined_scalar_fourierUnit_mul_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (u : GL n C(AddCircle T, A)) :
    ∃ (N : ℕ) (a : ℕ → Matrix n n A) (p : GL n C(AddCircle T, A)),
      (∀ i j x, (p : Matrix n n C(AddCircle T, A)) i j x =
        ∑ k ∈ range (2 * N + 1), AddCircle.fourier (k : ℤ) x • a k i j) ∧
      Joined (GeneralLinearGroup.scalar n (AddCircle.fourierUnit A N) * u) p := by
  -- A loop of matrices is a matrix of loops.
  let Φ (F : C(AddCircle T, n → n → A)) : Matrix n n C(AddCircle T, A) :=
    of fun i j ↦ ⟨fun x ↦ F x i j, by fun_prop⟩
  have hΦ : Continuous Φ := continuous_matrix fun i j ↦
    ContinuousMap.continuous_postcomp (⟨fun M ↦ M i j, by fun_prop⟩ : C(n → n → A, A))
  -- The matrices joined to `u` form an open set.
  have hO : IsOpen ((↑) '' pathComponent u : Set (Matrix n n C(AddCircle T, A))) := by
    open scoped Matrix.Norms.Operator in
    exact Units.isOpenEmbedding_val.isOpenMap _ (IsOpen.pathComponent u)
  obtain ⟨F, ⟨v, hv, hvF⟩, N, a, ha⟩ :=
    AddCircle.dense_setOf_fourier_smul_eq_sum.inter_open_nonempty _ (hO.preimage hΦ)
      ⟨⟨fun x i j ↦ (u : Matrix n n C(AddCircle T, A)) i j x, by fun_prop⟩,
      u, mem_pathComponent_self u, by ext; rfl⟩
  refine ⟨N, a, GeneralLinearGroup.scalar n (AddCircle.fourierUnit A N) * v, fun i j x ↦ ?_,
    (Joined.refl _).mul hv⟩
  have hvij : (v : Matrix n n C(AddCircle T, A)) i j x = F x i j := by rw [hvF]; rfl
  have := congr_fun₂ (ha x) i j
  simp only [Pi.smul_apply, Finset.sum_apply] at this
  rw [Units.val_mul, GeneralLinearGroup.scalar, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, scalar_apply, diagonal_mul, mul_apply, AddCircle.fourierUnit_apply, hvij,
    smul_mul_assoc, one_mul, this]

/-- Flattening of invertible block matrices is continuous. -/
private theorem continuous_flattenGL {R ι : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Fintype ι] [DecidableEq ι] (k : ℕ) : Continuous (flattenGL ι R k) := by
  have h : Continuous fun u : GL (Fin k) (Matrix ι ι R) ↦
      (flattenGL ι R k u : Matrix (Fin (k * Fintype.card ι)) (Fin (k * Fintype.card ι)) R) := by
    refine continuous_matrix fun p q ↦ ?_
    obtain ⟨⟨i, a⟩, rfl⟩ :=
      (((Equiv.refl (Fin k)).prodCongr (Fintype.equivFin ι)).trans finProdFinEquiv).surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ :=
      (((Equiv.refl (Fin k)).prodCongr (Fintype.equivFin ι)).trans finProdFinEquiv).surjective q
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      flattenGL_apply_finProdFinEquiv]
    exact Units.continuous_val.matrix_elem i j |>.matrix_elem a b
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  simpa [Function.comp_def, ← map_inv] using h.comp continuous_inv

/-- Matrices joined by a path of invertible matrices have the same class. -/
private theorem mk_eq_mk_of_joined {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    {n : ℕ} {u v : GL (Fin n) R} (h : Joined u v) :
    StableComponentGroup.mk R n u = StableComponentGroup.mk R n v := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact StableComponentGroup.mk_eq_one_of_mem_connectedComponentOfOne
    h.inv_mul_mem_connectedComponentOfOne

/-- The flattening of the invertible block matrix `diag(p, 1, …, 1)` has the class of `p`. -/
private theorem mk_flattenGL_stabilizeGL_scalar {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [PreconnectedSpace R] {m d : ℕ} (p : GL (Fin m) R) :
    StableComponentGroup.mk R _ (flattenGL (Fin m) R (d + 1) (stabilizeGL _ (Nat.le_add_left 1 d)
      (GeneralLinearGroup.scalar (Fin 1) p))) = StableComponentGroup.mk R m p := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have (k : ℕ) (hk : k = 0) (w : GL (Fin k) R) : StableComponentGroup.mk R k w = 1 := by
      subst hk
      rw [Subsingleton.elim w 1, map_one]
    have hm0 : m = 0 := Fin.isEmpty_iff.1 hm
    rw [this m hm0, this _ (by simp [hm0])]
  · rw [← AlgebraicK1.toStableComponentGroup_mk, ← AlgebraicK1.toStableComponentGroup_mk,
      ← AlgebraicK1.matrixEquiv_mk, AlgebraicK1.mk_stabilizeGL, ← AlgebraicK1.ofUnits_apply,
      AlgebraicK1.matrixEquiv_ofUnits, AlgebraicK1.mkOfFintype_fin]

/-- **Linearization of invertible loops**: let `A` be a complex Banach algebra and `z = fourier 1`.
Every class in the stable component group of the loop algebra `C(AddCircle T, A)` becomes, after
multiplication by the class of a scalar matrix `zᴺ`, the class of an invertible loop `a + z b` of
degree one, with `a` and `b` square matrices over `A`. -/
theorem StableComponentGroup.exists_mk_scalar_fourierUnit_mul_eq_mk_linear
    (x : StableComponentGroup C(AddCircle T, A)) :
    ∃ (m N n : ℕ) (a b : Matrix (Fin n) (Fin n) A) (P : GL (Fin n) C(AddCircle T, A)),
      (∀ i j t, (P : Matrix (Fin n) (Fin n) C(AddCircle T, A)) i j t =
        a i j + AddCircle.fourier 1 t • b i j) ∧
      mk _ m (GeneralLinearGroup.scalar (Fin m) (AddCircle.fourierUnit A N)) * x = mk _ n P := by
  obtain ⟨m, u, rfl⟩ := exists_mk x
  obtain ⟨N, a, p, hp, hup⟩ := exists_joined_scalar_fourierUnit_mul_eq_sum u
  -- The polynomial is one over the ring of matrices of loops, in the scalar matrix `z`.
  let z : GL (Fin m) C(AddCircle T, A) :=
    GeneralLinearGroup.scalar (Fin m) (AddCircle.fourierUnit A 1)
  have hz (k : ℕ) (i j : Fin m) (t : AddCircle T) :
      ((z : Matrix (Fin m) (Fin m) C(AddCircle T, A)) ^ k) i j t =
        AddCircle.fourier (k : ℤ) t • (1 : Matrix (Fin m) (Fin m) A) i j := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, AddCircle.fourierUnit_one_pow]
    by_cases hij : i = j <;> simp [GeneralLinearGroup.scalar, Matrix.one_apply, hij]
  have hpz : (p : Matrix (Fin m) (Fin m) C(AddCircle T, A)) = ∑ k ∈ range (2 * N + 1),
      (a k).map (ContinuousMap.const (AddCircle T)) *
        (z : Matrix (Fin m) (Fin m) C(AddCircle T, A)) ^ k := by
    ext i j t
    rw [hp, Matrix.sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mul_apply, hz, Matrix.one_apply]
  obtain ⟨P, hP, hpP⟩ := exists_joined_stabilizeGL_companionPencil p hpz
  let e := ((Equiv.refl (Fin (2 * N + 1))).prodCongr (Fintype.equivFin (Fin m))).trans
    finProdFinEquiv
  refine ⟨m, N, _,
    of fun i j ↦ companionPencil a 0 (2 * N) (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2,
    of fun i j ↦ (companionPencil a 1 (2 * N) - companionPencil a 0 (2 * N))
      (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2,
    flattenGL (Fin m) _ _ P, fun i j t ↦ ?_, ?_⟩
  · obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨j, s'⟩, rfl⟩ := e.surjective j
    have hflat := flattenGL_apply_finProdFinEquiv P i j s s'
    have he (q : Fin (2 * N + 1) × Fin m) :
        e q = finProdFinEquiv (q.1, Fintype.equivFin (Fin m) q.2) := rfl
    have hz1 := hz 1 s s' t
    rw [pow_one] at hz1
    rw [of_apply, of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, he, he, hflat, hP,
      Matrix.sub_apply, companionPencil_apply, companionPencil_apply, companionPencil_apply]
    split_ifs
    · simp
    · by_cases h : s = s' <;> simp [Matrix.one_apply, h]
    · simp [hz1]
    · simp
  · rw [← map_mul, mk_eq_mk_of_joined hup, ← mk_flattenGL_stabilizeGL_scalar (d := 2 * N) p]
    exact mk_eq_mk_of_joined (hpP.map (continuous_flattenGL _))

end TauCeti

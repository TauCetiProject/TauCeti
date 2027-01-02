/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.PuncturedNeighborhoods
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Mod-two matrices of counts with two inputs and one output

Let `H_0`, `H_1` and `H_∞` be Hamiltonians of period one on a symplectic vector space, and let `B`
be a set. The operations on Floer chains which are defined by the pair of pants, such as the
pair-of-pants product and the homotopies between the products of different data, all have the same
form: numbers `N(x, y, z)` of solutions, for one-periodic orbits `x`, `y` and `z` in `B` of `H_0`,
`H_1` and `H_∞`, are organised into a matrix modulo two, whose entry at `(z, (x, y))` is
`N(x, y, z)` if `deg x + deg y = deg z + d`, and zero otherwise. Here `d` is an integer determined
by the index of the solutions which are counted. This file contains the algebra which does not
depend on what is counted.

* `TauCeti.SymplecticForm.productCountMatrix` is the matrix of the counts `N`.
* `TauCeti.SymplecticForm.onceBrokenCount` is the number of once-broken solutions: the pairs of a
  solution counted by `N` and a connecting trajectory modulo translation, at one of the three ends,
  between different orbits.
* Suppose that trajectories between different orbits raise the degree, and that `N(x, y, z) ≠ 0`
  only if `deg z + d ≤ deg x + deg y`, as holds for regular data. If
  `deg x + deg y = deg z + d + 1`, the entry at `(z, (x, y))` of `M_∞ A + A (M_0 ⊗ 1 + 1 ⊗ M_1)`,
  for the matrices `M_r` of the Floer differentials and the matrix `A` of the counts, is the number
  of once-broken solutions modulo two
  (`TauCeti.SymplecticForm.floerMatrix_mul_productCountMatrix_add_apply`). In all other degrees it
  vanishes (`TauCeti.SymplecticForm.floerMatrix_mul_productCountMatrix_add_apply_of_ne`), and so do
  its two terms
  (`TauCeti.SymplecticForm.floerMatrix_mul_apply_eq_zero_and_mul_kronecker_apply_eq_zero`). So
  equations between operations on chains, such as the Leibniz rule and the homotopy equation, are
  equivalent to parities of counts
  (`TauCeti.SymplecticForm.floerMatrix_mul_productCountMatrix_add_eq_iff`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the operations defined by surfaces and their compatibility with the
  differential.
-/

public section

noncomputable section

open Function Matrix TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Kronecker

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : Puncture → ℝ → V → ℝ} {B : Set V}

/-- **The mod-two matrix of counts with two inputs and one output.** For numbers `N x y z`, indexed
by one-periodic orbits `x`, `y` and `z` in `B` of `H_0`, `H_1` and `H_∞`, and an integer `d`, the
entry at `(z, (x, y))` is `N x y z` modulo two if `deg x + deg y = deg z + d`, and zero
otherwise. -/
def productCountMatrix (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) (d : ℤ)
    (N : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ) :
    Matrix (ω.periodicOrbitsIn (H inf) B)
      (ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B) (ZMod 2) :=
  Matrix.of fun z p ↦ if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
      floerDegree (hH inf) z + d then (N p.1 p.2 z : ZMod 2) else 0

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))} {d : ℤ}
  {N : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
    ω.periodicOrbitsIn (H inf) B → ℕ}
  {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- The entry of the matrix of counts at `(z, (x, y))`, for orbits of any degrees. -/
theorem productCountMatrix_apply
    {p : ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B} :
    productCountMatrix hH d N z p =
      if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 = floerDegree (hH inf) z + d then
        (N p.1 p.2 z : ZMod 2) else 0 :=
  (rfl)

/-- If the entry of the matrix of counts at `(z, (x, y))` is nonzero, then
`deg x + deg y = deg z + d`. -/
theorem floerDegree_add_floerDegree_eq_of_productCountMatrix_ne_zero
    (h : productCountMatrix hH d N z (x, y) ≠ 0) :
    floerDegree (hH zero) x + floerDegree (hH one) y = floerDegree (hH inf) z + d :=
  not_imp_comm.1 (fun h' ↦ by rw [productCountMatrix_apply, ite_eq_right h']) h

/-- A nonzero entry of the matrix of counts comes from a nonzero count. -/
theorem ne_zero_of_productCountMatrix_ne_zero (h : productCountMatrix hH d N z (x, y) ≠ 0) :
    N x y z ≠ 0 := by
  rintro h0
  rw [productCountMatrix_apply, h0, Nat.cast_zero, ite_self] at h
  exact h rfl

/-- The matrix of counts which are all zero is zero. -/
@[simp]
theorem productCountMatrix_zero :
    productCountMatrix hH d (0 : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ) = 0 :=
  Matrix.ext fun _ _ ↦ by simp [productCountMatrix_apply]

/-- The matrix of counts is additive in the counts. -/
theorem productCountMatrix_add {N' : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ} :
    productCountMatrix hH d (N + N') =
      productCountMatrix hH d N + productCountMatrix hH d N' :=
  Matrix.ext fun _ _ ↦ by
    simp only [Matrix.add_apply, productCountMatrix_apply, Pi.add_apply, Nat.cast_add]
    split_ifs <;> simp

/-- **Counts which respect the action define an operation which respects the action filtrations.**
Suppose that `N x y z ≠ 0` only if the action of `z` is at most the sum of the actions of `x` and
`y` plus a constant `C`. If the chains `a` and `b` are supported on orbits of action at most `α`
and `β`, then their image under the bilinear map with the matrix of the counts is supported on
orbits of action at most `α + β + C`. -/
theorem mulVecLin₂_productCountMatrix_apply_eq_zero [Fintype (ω.periodicOrbitsIn (H zero) B)]
    [Fintype (ω.periodicOrbitsIn (H one) B)] {C : ℝ}
    (hN : ∀ x y z, N x y z ≠ 0 → ω.hamiltonianAction (H inf) z ≤
      ω.hamiltonianAction (H zero) x + ω.hamiltonianAction (H one) y + C)
    {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
    {α β : ℝ} (ha : ∀ x : ω.periodicOrbitsIn (H zero) B, α < ω.hamiltonianAction (H zero) x →
      a x = 0)
    (hb : ∀ y : ω.periodicOrbitsIn (H one) B, β < ω.hamiltonianAction (H one) y → b y = 0)
    (hz : α + β + C < ω.hamiltonianAction (H inf) z) :
    (productCountMatrix hH d N).mulVecLin₂ a b z = 0 := by
  rw [mulVecLin₂_apply, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ _ ↦ by_contra fun hne ↦ hz.not_ge ?_
  have h := hN x y z (ne_zero_of_productCountMatrix_ne_zero (left_ne_zero_of_mul hne))
  have hx := not_lt.1 (mt (ha x) (left_ne_zero_of_mul (right_ne_zero_of_mul hne)))
  have hy := not_lt.1 (mt (hb y) (right_ne_zero_of_mul (right_ne_zero_of_mul hne)))
  linarith

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
  [Fintype (ω.periodicOrbitsIn (H inf) B)] [DecidableEq (ω.periodicOrbitsIn (H zero) B)]
  [DecidableEq (ω.periodicOrbitsIn (H one) B)] [DecidableEq (ω.periodicOrbitsIn (H inf) B)]

variable (ω Je) in
/-- **The once-broken count of a family of counts.** Let `c x y z` be numbers attached to orbits `x`
and `y` of the input Hamiltonians and `z` of the output Hamiltonian, such as numbers of Floer pairs
of pants with these ends. This is the sum of the products of a number `c` and a number of connecting
trajectories modulo translation, at one of the three ends, between different orbits:

* at the output, `c x y z'` and the trajectories of `H_∞` from `z` to `z'`;
* at the first input, `c x' y z` and the trajectories of `H_0` from `x'` to `x`;
* at the second input, `c x y' z` and the trajectories of `H_1` from `y'` to `y`.

Trajectories go from the orbit at `s = -∞` to the orbit at `s = +∞`. Trajectories from an orbit to
itself are excluded, since the stationary cylinder is one. The numbers of trajectories are
`Nat.card`, which is zero for an infinite moduli space, as in
`TauCeti.SymplecticForm.floerMatrix`. -/
def onceBrokenCount (c : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ) (x : ω.periodicOrbitsIn (H zero) B)
    (y : ω.periodicOrbitsIn (H one) B) (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  ∑ z' with z ≠ z', Nat.card (ω.ConnectingModuliSpace (H inf) (Je inf) B z z') * c x y z' +
    (∑ x' with x' ≠ x, c x' y z *
      Nat.card (ω.ConnectingModuliSpace (H zero) (Je zero) B x' x) +
    ∑ y' with y' ≠ y, c x y' z *
      Nat.card (ω.ConnectingModuliSpace (H one) (Je one) B y' y))

/-- The once-broken count, as a sum over the orbits at which the configurations break. -/
theorem onceBrokenCount_def {c : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ} : ω.onceBrokenCount Je c x y z =
    ∑ z' with z ≠ z', Nat.card (ω.ConnectingModuliSpace (H inf) (Je inf) B z z') * c x y z' +
      (∑ x' with x' ≠ x, c x' y z *
        Nat.card (ω.ConnectingModuliSpace (H zero) (Je zero) B x' x) +
      ∑ y' with y' ≠ y, c x y' z *
        Nat.card (ω.ConnectingModuliSpace (H one) (Je one) B y' y)) :=
  (rfl)

/-- If there are no solutions, there are no once-broken solutions. -/
@[simp]
theorem onceBrokenCount_zero : ω.onceBrokenCount Je (0 : ω.periodicOrbitsIn (H zero) B →
    ω.periodicOrbitsIn (H one) B → ω.periodicOrbitsIn (H inf) B → ℕ) x y z = 0 := by
  simp [onceBrokenCount_def]

/-- **The failure to commute with the differentials counts once-broken solutions.** Let `M_r` be the
matrix of the Floer differential of `(H_r, J_r)` and `A` the matrix of the counts `N`. Suppose that
there are connecting trajectories between different orbits only if the degree increases (`hM`), and
that `N x y z ≠ 0` only if `deg z + d ≤ deg x + deg y` (`hN`). If
`deg x + deg y = deg z + d + 1`, the entry at `(z, (x, y))` of `M_∞ A + A (M_0 ⊗ 1 + 1 ⊗ M_1)` is
the number modulo two of once-broken solutions with inputs `x` and `y` and output `z`. -/
theorem floerMatrix_mul_productCountMatrix_add_apply
    (hM : ∀ r (x y : ω.periodicOrbitsIn (H r) B), x ≠ y →
      Nat.card (ω.ConnectingModuliSpace (H r) (Je r) B x y) ≠ 0 →
        floerDegree (hH r) x + 1 ≤ floerDegree (hH r) y)
    (hN : ∀ x y z, N x y z ≠ 0 → floerDegree (hH inf) z + d ≤
      floerDegree (hH zero) x + floerDegree (hH one) y)
    (h : floerDegree (hH zero) x + floerDegree (hH one) y = floerDegree (hH inf) z + d + 1) :
    (ω.floerMatrix (Je inf) B (hH inf) * productCountMatrix hH d N +
      productCountMatrix hH d N * (ω.floerMatrix (Je zero) B (hH zero) ⊗ₖ 1 +
        1 ⊗ₖ ω.floerMatrix (Je one) B (hH one)) : Matrix _ _ (ZMod 2)) z (x, y) =
      (ω.onceBrokenCount Je N x y z : ZMod 2) := by
  have hc {m : ℕ} (hm : (m : ZMod 2) ≠ 0) : m ≠ 0 := by
    rintro rfl
    exact hm Nat.cast_zero
  rw [Matrix.add_apply, Matrix.mul_apply, mul_kronecker_one_add_one_kronecker_apply,
    onceBrokenCount]
  simp only [Nat.cast_add, Nat.cast_sum, Finset.sum_filter]
  refine congr_arg₂ _ (Finset.sum_congr rfl fun z' _ ↦ ?_) (congr_arg₂ _
    (Finset.sum_congr rfl fun x' _ ↦ ?_) (Finset.sum_congr rfl fun y' _ ↦ ?_))
  all_goals
    split_ifs with hne
    · rw [Nat.cast_mul, floerMatrix_apply, productCountMatrix_apply]
      refine ite_zero_mul_ite_zero_eq_mul fun h₀ ↦ ?_
      have h₁ := left_ne_zero_of_mul h₀
      have h₂ := right_ne_zero_of_mul h₀
      -- The factor order differs between the ends; the types pick the right nonvanishing fact.
      have h₃ := hM _ _ _ hne (hc ‹_›)
      have h₄ := hN _ _ _ (hc ‹_›)
      dsimp only at h₄ ⊢
      omega
    · obtain rfl := not_not.1 hne
      simp

omit [DecidableEq (ω.periodicOrbitsIn (H inf) B)] in
/-- **The boundary of a matrix of degree `-m` has degree `-m - 1`.** If the entry at `(z, (x, y))`
of `N` vanishes unless `deg x + deg y = deg z + m`, then the entries of `M_∞ N` and
`N (M_0 ⊗ 1 + 1 ⊗ M_1)` vanish unless `deg x + deg y = deg z + m + 1`. -/
theorem floerMatrix_mul_apply_eq_zero_and_mul_kronecker_apply_eq_zero {m : ℤ}
    {N : Matrix (ω.periodicOrbitsIn (H inf) B)
      (ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B) (ZMod 2)}
    (hN : ∀ x y z, N z (x, y) ≠ 0 →
      floerDegree (hH zero) x + floerDegree (hH one) y = floerDegree (hH inf) z + m)
    (h : floerDegree (hH zero) x + floerDegree (hH one) y ≠ floerDegree (hH inf) z + m + 1) :
    (ω.floerMatrix (Je inf) B (hH inf) * N) z (x, y) = 0 ∧
      (N * (ω.floerMatrix (Je zero) B (hH zero) ⊗ₖ 1 + 1 ⊗ₖ ω.floerMatrix (Je one) B (hH one)) :
        Matrix _ _ (ZMod 2)) z (x, y) = 0 := by
  rw [mul_kronecker_one_add_one_kronecker_apply, Matrix.mul_apply]
  refine ⟨Finset.sum_eq_zero fun z' _ ↦ by_contra fun hne ↦ h ?_, ?_⟩
  · have h₁ := floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne)
    have h₂ := hN _ _ _ (right_ne_zero_of_mul hne)
    omega
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    all_goals
      refine fun w _ ↦ by_contra fun hne ↦ h ?_
      have h₁ := floerDegree_eq_add_one_of_floerMatrix_ne_zero (right_ne_zero_of_mul hne)
      have h₂ := hN _ _ _ (left_ne_zero_of_mul hne)
      omega

omit [DecidableEq (ω.periodicOrbitsIn (H inf) B)] in
/-- The matrix `M_∞ A + A (M_0 ⊗ 1 + 1 ⊗ M_1)`, for the matrices `M_r` of the Floer differentials
and the matrix `A` of the counts `N`, vanishes at `(z, (x, y))` unless
`deg x + deg y = deg z + d + 1`. -/
theorem floerMatrix_mul_productCountMatrix_add_apply_of_ne
    (h : floerDegree (hH zero) x + floerDegree (hH one) y ≠ floerDegree (hH inf) z + d + 1) :
    (ω.floerMatrix (Je inf) B (hH inf) * productCountMatrix hH d N +
      productCountMatrix hH d N * (ω.floerMatrix (Je zero) B (hH zero) ⊗ₖ 1 +
        1 ⊗ₖ ω.floerMatrix (Je one) B (hH one)) : Matrix _ _ (ZMod 2)) z (x, y) = 0 := by
  obtain ⟨h₁, h₂⟩ := floerMatrix_mul_apply_eq_zero_and_mul_kronecker_apply_eq_zero (Je := Je)
    (fun _ _ _ ↦ floerDegree_add_floerDegree_eq_of_productCountMatrix_ne_zero (N := N)) h
  rw [Matrix.add_apply, h₁, h₂, add_zero]

/-- **Identities between operations are identities between counts.** Suppose that there are
connecting trajectories between different orbits only if the degree increases (`hM`), and that
`N x y z ≠ 0` only if `deg z + d ≤ deg x + deg y` (`hN`). Let `M_r` be the matrix of the Floer
differential of `(H_r, J_r)`, and let `A` and `A'` be the matrices of the counts `N` in the degrees
`deg x + deg y = deg z + d` and of counts `N'` in the degrees `deg x + deg y = deg z + d'`, for
`d' = d + 1`. Then `M_∞ A + A (M_0 ⊗ 1 + 1 ⊗ M_1) = A'` exactly when `N' x y z` plus the number of
once-broken solutions is even for all orbits with `deg x + deg y = deg z + d'`. -/
theorem floerMatrix_mul_productCountMatrix_add_eq_iff {d' : ℤ} (hd : d' = d + 1)
    {N' : ω.periodicOrbitsIn (H zero) B → ω.periodicOrbitsIn (H one) B →
      ω.periodicOrbitsIn (H inf) B → ℕ}
    (hM : ∀ r (x y : ω.periodicOrbitsIn (H r) B), x ≠ y →
      Nat.card (ω.ConnectingModuliSpace (H r) (Je r) B x y) ≠ 0 →
        floerDegree (hH r) x + 1 ≤ floerDegree (hH r) y)
    (hN : ∀ x y z, N x y z ≠ 0 → floerDegree (hH inf) z + d ≤
      floerDegree (hH zero) x + floerDegree (hH one) y) :
    (ω.floerMatrix (Je inf) B (hH inf) * productCountMatrix hH d N +
      productCountMatrix hH d N * (ω.floerMatrix (Je zero) B (hH zero) ⊗ₖ 1 +
        1 ⊗ₖ ω.floerMatrix (Je one) B (hH one)) = productCountMatrix hH d' N') ↔
      ∀ x y z, floerDegree (hH zero) x + floerDegree (hH one) y = floerDegree (hH inf) z + d' →
        Even (N' x y z + ω.onceBrokenCount Je N x y z) := by
  subst hd
  simp_rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add, CharTwo.add_eq_zero]
  refine ⟨fun h0 x y z h ↦ ?_, fun h0 ↦ Matrix.ext fun z ⟨x, y⟩ ↦ ?_⟩
  · rw [← floerMatrix_mul_productCountMatrix_add_apply hM hN (h.trans (add_assoc _ _ _).symm), h0,
      productCountMatrix_apply, ite_eq_left h]
  · rw [productCountMatrix_apply, ← add_assoc]
    split_ifs with h
    · rw [floerMatrix_mul_productCountMatrix_add_apply hM hN h,
        h0 x y z (h.trans (add_assoc _ _ _))]
    · exact floerMatrix_mul_productCountMatrix_add_apply_of_ne h

/-- **Operations which commute with the differentials.** Under the assumptions of
`TauCeti.SymplecticForm.floerMatrix_mul_productCountMatrix_add_eq_iff`, the matrix
`M_∞ A + A (M_0 ⊗ 1 + 1 ⊗ M_1)` is zero exactly when the number of once-broken solutions is even for
all orbits with `deg x + deg y = deg z + d + 1`. -/
theorem floerMatrix_mul_productCountMatrix_add_eq_zero_iff
    (hM : ∀ r (x y : ω.periodicOrbitsIn (H r) B), x ≠ y →
      Nat.card (ω.ConnectingModuliSpace (H r) (Je r) B x y) ≠ 0 →
        floerDegree (hH r) x + 1 ≤ floerDegree (hH r) y)
    (hN : ∀ x y z, N x y z ≠ 0 → floerDegree (hH inf) z + d ≤
      floerDegree (hH zero) x + floerDegree (hH one) y) :
    ω.floerMatrix (Je inf) B (hH inf) * productCountMatrix hH d N +
      productCountMatrix hH d N * (ω.floerMatrix (Je zero) B (hH zero) ⊗ₖ 1 +
        1 ⊗ₖ ω.floerMatrix (Je one) B (hH one)) = 0 ↔
      ∀ x y z, floerDegree (hH zero) x + floerDegree (hH one) y = floerDegree (hH inf) z + d + 1 →
        Even (ω.onceBrokenCount Je N x y z) := by
  simpa only [productCountMatrix_zero, Pi.zero_apply, zero_add, ← add_assoc] using
    floerMatrix_mul_productCountMatrix_add_eq_iff (N' := 0) rfl hM hN

end TauCeti.SymplecticForm

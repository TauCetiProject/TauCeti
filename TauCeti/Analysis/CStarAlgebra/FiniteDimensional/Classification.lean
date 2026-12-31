/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Category.Karoubi
import TauCeti.Analysis.CStarAlgebra.Category.Simple.EndMatrix
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
import TauCeti.Analysis.CStarAlgebra.Module.Category.Basic
import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Finite-dimensional C⋆-algebras are direct sums of matrix algebras

Every finite-dimensional complex C⋆-algebra `A` is isomorphic, as a star algebra, to a finite
product of matrix algebras `M_{n i}(ℂ)` with every `n i` positive
(`TauCeti.CStarAlgebra.exists_nonempty_starAlgEquiv_pi_cstarMatrix`). A unit is not assumed: a
cluster point of the approximate unit of `A` is a unit
(`TauCeti.CStarAlgebra.exists_forall_mul_eq_of_finiteDimensional`). The zero algebra is the product
over the empty family.

The proof takes the result from C⋆-categories. The algebra `A` acts on itself by left
multiplication, and as `A` has a unit this identifies `A` with the endomorphism algebra of the
right Hilbert module `A`. The dagger Karoubi envelope of the C⋆-category of Hilbert modules has
unitary splittings, so there the module is an orthogonal sum of objects with scalar endomorphisms,
and `TauCeti.CStarCategory.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix` applies.

An isomorphism `e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ` gives matrix units in `A`, which form
a linear basis (`TauCeti.CStarAlgebra.matrixUnitBasis`). So the dimension of `A` is the sum of the
squares of the block sizes (`TauCeti.CStarAlgebra.finrank_eq_sum_card_sq`), and `A` is commutative
exactly when every block has size at most one
(`TauCeti.CStarAlgebra.forall_mul_comm_iff_forall_subsingleton`). Hence a commutative
finite-dimensional C⋆-algebra is `ℂ^d`, with `d` its dimension
(`TauCeti.CStarAlgebra.nonempty_starAlgEquiv_pi_of_mul_comm`).
-/

public section

open CategoryTheory Filter Module Topology

namespace TauCeti.CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A]

section Classification

variable [FiniteDimensional ℂ A]

variable (A) in
/-- A finite-dimensional C⋆-algebra has a unit. -/
theorem exists_forall_mul_eq_of_finiteDimensional :
    ∃ e : A, (∀ a, e * a = a) ∧ ∀ a, a * e = a := by
  let := _root_.CStarAlgebra.spectralOrder A
  have := _root_.CStarAlgebra.spectralOrderedRing A
  have : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
  have h := _root_.CStarAlgebra.increasingApproximateUnit A
  obtain ⟨e, -, he⟩ := (isCompact_closedBall (0 : A) 1).exists_clusterPt
    (le_principal_iff.2 h.closedBall_mem)
  have : (𝓝 e ⊓ _root_.CStarAlgebra.approximateUnit A).NeBot := he
  have hid : Tendsto id (𝓝 e ⊓ _root_.CStarAlgebra.approximateUnit A) (𝓝 e) := inf_le_left
  exact ⟨e, fun a ↦ tendsto_nhds_unique (hid.mul_const a)
      ((h.tendsto_mul_right a).mono_left inf_le_right),
    fun a ↦ tendsto_nhds_unique (hid.const_mul a)
      ((h.tendsto_mul_left a).mono_left inf_le_right)⟩

/-- A finite-dimensional C⋆-algebra is the algebra of adjointable operators on itself, as a right
Hilbert module. -/
private theorem bijective_mulLeftStarHom [PartialOrder A] [StarOrderedRing A] :
    Function.Bijective (AdjointableMap.mulLeftStarHom A) := by
  refine ⟨AdjointableMap.isometry_mulLeftStarHom.injective, fun T ↦ ?_⟩
  obtain ⟨e, he, -⟩ := exists_forall_mul_eq_of_finiteDimensional A
  refine ⟨T e, AdjointableMap.ext fun x ↦ ?_⟩
  have h := T.map_smul_coeff (MulOpposite.op x) e
  simpa [he] using h.symm

variable (A) in
/-- **Finite-dimensional C⋆-algebras are direct sums of matrix algebras.** Every finite-dimensional
C⋆-algebra over `ℂ` is isomorphic, as a star algebra, to a finite product of matrix algebras of
positive sizes. The product is empty for the zero algebra. -/
theorem exists_nonempty_starAlgEquiv_pi_cstarMatrix :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 < n i) ∧
      Nonempty (A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) := by
  let := _root_.CStarAlgebra.spectralOrder A
  have := _root_.CStarAlgebra.spectralOrderedRing A
  let X := HilbertModuleCat.of Aᵐᵒᵖ A
  let Y := (toDaggerKaroubi (HilbertModuleCat Aᵐᵒᵖ)).obj X
  let e : A ≃⋆ₐ[ℂ] End Y :=
    ((StarAlgEquiv.ofBijective _ bijective_mulLeftStarHom).trans X.endStarAlgEquiv.symm).trans
      ((toDaggerKaroubi (HilbertModuleCat Aᵐᵒᵖ)).mapEndStarAlgEquiv ℂ X)
  have : FiniteDimensional ℂ (Y ⟶ Y) := by
    let f : A →ₗ[ℂ] (Y ⟶ Y) :=
      { toFun a := (e a).asHom
        map_add' a b := by simp
        map_smul' c a := by simp }
    exact Module.Finite.of_surjective f fun g ↦ ⟨e.symm (.of g), by simp [f]⟩
  obtain ⟨κ, _, t, -, -, hpos, -, ⟨f⟩⟩ :=
    CStarCategory.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix Y
  let σ := Fintype.equivFin κ
  exact ⟨Fintype.card κ, fun i ↦ finrank ℂ (t (σ.symm i) ⟶ Y), fun i ↦ hpos _,
    ⟨(e.trans f).trans <| .ofAlgEquiv (AlgEquiv.piCongrLeft' ℂ _ σ) fun x ↦ rfl⟩⟩

end Classification

section Blocks

variable {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ)

/-- The **matrix units** of a C⋆-algebra `A` with an isomorphism `e` to a direct sum of matrix
algebras, as a linear basis of `A`. The vector at `⟨i, p, q⟩` corresponds under `e` to the matrix
unit `e_{pq}` of the block `i` (`TauCeti.CStarAlgebra.map_matrixUnitBasis_apply`). -/
noncomputable def matrixUnitBasis : Basis (Σ i, m i × m i) ℂ A :=
  (Pi.basis fun i ↦ (Matrix.stdBasis ℂ (m i) (m i)).map (CStarMatrix.ofMatrixₗ (R := ℂ))).map
    (e.symm : (∀ i, CStarMatrix (m i) (m i) ℂ) ≃⋆ₐ[ℂ] A).toLinearEquiv

section Apply

variable [DecidableEq ι] [∀ i, DecidableEq (m i)]

/-- The isomorphism `e` sends the matrix units of `A` to those of the blocks. -/
@[simp]
theorem map_matrixUnitBasis_apply (i : ι) (p q : m i) :
    e (matrixUnitBasis e ⟨i, p, q⟩) = Pi.single i (.matrixUnit p q) := by
  have h : CStarMatrix.ofMatrix (Matrix.single p q (1 : ℂ)) = .matrixUnit p q := by
    rw [← CStarMatrix.ofMatrix_symm_matrixUnit, Equiv.apply_symm_apply]
  simp only [matrixUnitBasis, Basis.map_apply, Pi.basis_apply, Matrix.stdBasis_eq_single,
    CStarMatrix.ofMatrixₗ_apply, h]
  exact e.apply_symm_apply _

/-- The matrix units of `A` are the images under `e.symm` of those of the blocks. -/
theorem matrixUnitBasis_apply (i : ι) (p q : m i) :
    matrixUnitBasis e ⟨i, p, q⟩ = e.symm (Pi.single i (.matrixUnit p q)) := by
  rw [← map_matrixUnitBasis_apply e, e.symm_apply_apply]

end Apply

/-- The coordinates in the basis of matrix units are the matrix entries. -/
@[simp]
theorem matrixUnitBasis_repr_apply (a : A) (i : ι) (p q : m i) :
    (matrixUnitBasis e).repr a ⟨i, p, q⟩ = e a i p q := by
  simp [matrixUnitBasis, Matrix.stdBasis]

/-- The adjoint of the matrix unit `e_{pq}` is `e_{qp}`. -/
@[simp]
theorem star_matrixUnitBasis_apply (i : ι) (p q : m i) :
    star (matrixUnitBasis e ⟨i, p, q⟩) = matrixUnitBasis e ⟨i, q, p⟩ := by
  classical
  apply EquivLike.injective e
  rw [map_star e]
  simp

/-- The product of the matrix units `e_{pq}` and `e_{qr}` of one block is `e_{pr}`. -/
@[simp]
theorem matrixUnitBasis_mul_matrixUnitBasis_same (i : ι) (p q r : m i) :
    matrixUnitBasis e ⟨i, p, q⟩ * matrixUnitBasis e ⟨i, q, r⟩ = matrixUnitBasis e ⟨i, p, r⟩ := by
  classical
  apply EquivLike.injective e
  simp [← Pi.single_mul]

/-- The product of the matrix units `e_{pq}` and `e_{q'r}` of one block is `0` for `q ≠ q'`. -/
theorem matrixUnitBasis_mul_matrixUnitBasis_of_ne (i : ι) (p : m i) {q q' : m i} (h : q ≠ q')
    (r : m i) : matrixUnitBasis e ⟨i, p, q⟩ * matrixUnitBasis e ⟨i, q', r⟩ = 0 := by
  classical
  apply EquivLike.injective e
  simp [← Pi.single_mul, h]

/-- The product of matrix units of different blocks is `0`. -/
theorem matrixUnitBasis_mul_matrixUnitBasis_of_fst_ne {x y : Σ i, m i × m i} (h : x.1 ≠ y.1) :
    matrixUnitBasis e x * matrixUnitBasis e y = 0 := by
  classical
  obtain ⟨i, p, q⟩ := x
  obtain ⟨j, r, s⟩ := y
  apply EquivLike.injective e
  ext k : 1
  obtain rfl | hk := eq_or_ne k i
  · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hk]

/-- The diagonal matrix units of the block `i` sum to the unit of this block. -/
theorem map_sum_matrixUnitBasis_diag [DecidableEq ι] [∀ i, DecidableEq (m i)] (i : ι) :
    e (∑ p, matrixUnitBasis e ⟨i, p, p⟩) = Pi.single i 1 := by
  rw [map_sum, ← CStarMatrix.sum_matrixUnit_self]
  simp only [map_matrixUnitBasis_apply]
  exact (map_sum (AddMonoidHom.single (fun i ↦ CStarMatrix (m i) (m i) ℂ) i) _ _).symm

/-- The diagonal matrix units of all blocks sum to the unit. -/
theorem map_sum_sum_matrixUnitBasis_diag [∀ i, DecidableEq (m i)] :
    e (∑ i, ∑ p, matrixUnitBasis e ⟨i, p, p⟩) = 1 := by
  classical
  rw [map_sum e, Finset.sum_congr rfl fun i _ ↦ map_sum_matrixUnitBasis_diag e i]
  exact Finset.univ_sum_single (1 : ∀ i, CStarMatrix (m i) (m i) ℂ)

include e

/-- **Dimension formula.** The dimension of a direct sum of matrix algebras is the sum of the
squares of the block sizes. -/
theorem finrank_eq_sum_card_sq : finrank ℂ A = ∑ i, Fintype.card (m i) ^ 2 := by
  rw [finrank_eq_card_basis (matrixUnitBasis e)]
  simp [sq]

omit [Fintype ι] in
/-- A direct sum of matrix algebras is commutative exactly when every block has size at most
one. -/
theorem forall_mul_comm_iff_forall_subsingleton :
    (∀ a b : A, a * b = b * a) ↔ ∀ i, Subsingleton (m i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun p q ↦ by_contra fun hpq ↦ ?_⟩, fun h a b ↦ EquivLike.injective e ?_⟩
  · have h' := congrFun (congrArg e (h (e.symm (Pi.single i (.matrixUnit p q)))
      (e.symm (Pi.single i (.matrixUnit q q))))) i
    have h'' := congrFun (congrFun h' p) q
    simp [CStarMatrix.mul_apply, CStarMatrix.matrixUnit_apply, Ne.symm hpq] at h''
  · ext i p q
    have := Fintype.sum_subsingleton (fun r ↦ e a i p r * e b i r q) p
    have := Fintype.sum_subsingleton (fun r ↦ e b i p r * e a i r q) p
    obtain rfl := Subsingleton.elim p q
    simp_all [CStarMatrix.mul_apply, mul_comm]

end Blocks

section Commutative

/-- A direct sum of matrix algebras of size one is a direct sum of copies of `ℂ`. -/
private def piUniqueStarAlgEquiv {ι κ : Type*} {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, Unique (m i)] (σ : κ ≃ ι) :
    (∀ i, CStarMatrix (m i) (m i) ℂ) ≃⋆ₐ[ℂ] (κ → ℂ) where
  toFun x k := x (σ k) default default
  invFun f i := .ofMatrix (.of fun _ _ ↦ f (σ.symm i))
  left_inv x := by
    ext i p q
    simp only [Subsingleton.elim p default, Subsingleton.elim q default]
    exact congrArg (fun j ↦ x j default default) (σ.apply_symm_apply i)
  right_inv f := by ext; simp
  map_mul' x y := by ext; simp [CStarMatrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' x := by ext; simp [CStarMatrix.star_apply]

variable [FiniteDimensional ℂ A]

/-- **Commutative finite-dimensional C⋆-algebras.** A commutative C⋆-algebra of finite dimension `d`
is isomorphic, as a star algebra, to `ℂ^d`. -/
theorem nonempty_starAlgEquiv_pi_of_mul_comm (h : ∀ a b : A, a * b = b * a) :
    Nonempty (A ≃⋆ₐ[ℂ] (Fin (finrank ℂ A) → ℂ)) := by
  obtain ⟨k, n, hn, ⟨e⟩⟩ := exists_nonempty_starAlgEquiv_pi_cstarMatrix A
  have := (forall_mul_comm_iff_forall_subsingleton e).1 h
  have (i : Fin k) : Unique (Fin (n i)) := uniqueOfSubsingleton ⟨0, hn i⟩
  have hd : finrank ℂ A = k := by simp [finrank_eq_sum_card_sq e]
  exact ⟨e.trans (piUniqueStarAlgEquiv (finCongr hd))⟩

end Commutative

end TauCeti.CStarAlgebra

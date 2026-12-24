/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Laurent coordinates on the intersection of two polynomial charts

A finite polynomial basis gives Laurent coordinates after inverting the variable.
If the variables on two charts act by inverse operators on the overlap, inverting
the second set of coordinates gives a Laurent-linear change of basis. Its
matrix tests agreement of sections. Membership in either chart can be read
from the negative or positive coefficients in the corresponding coordinates.
-/

public section

namespace LaurentPolynomial

open Polynomial Module

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R[X] M] [Module R[X] N]

section Coordinates

variable [Finite ι] (b : Basis ι R[X] M) (f : M →ₗ[R[X]] N) [IsLocalizedModule.Away X f]

private noncomputable def chartMap : M →ₗ[R[X]] (ι → R[T;T⁻¹]) :=
  (LinearMap.pi fun i : ι ↦ Algebra.linearMap R[X] R[T;T⁻¹] ∘ₗ LinearMap.proj i) ∘ₗ
    b.equivFun.toLinearMap

private theorem chartMap_localized :
    IsLocalizedModule (.powers X) (chartMap b) :=
  (IsLocalizedModule.comp_iff_of_bijective_right _ _ b.equivFun.bijective).mpr
    (IsLocalizedModule.pi _ fun _ : ι ↦ Algebra.linearMap R[X] R[T;T⁻¹])

/-- Coordinates in the localized polynomial basis, without requiring a Laurent module
structure on the target of the localization map. -/
noncomputable def chartEquiv : N ≃ₗ[R[X]] (ι → R[T;T⁻¹]) :=
  have := chartMap_localized b
  IsLocalizedModule.linearEquiv (.powers X) f (chartMap b)

@[simp]
theorem chartEquiv_apply (x : M) (i : ι) :
    chartEquiv b f (f x) i = toLaurent (b.repr x i) := by
  unfold chartEquiv
  rw [IsLocalizedModule.linearEquiv_apply]
  exact algebraMap_eq_toLaurent _

/-- A section on the overlap extends to the chart iff its Laurent coordinates
have no negative coefficients. -/
theorem mem_range_iff_chartEquiv (z : N) :
    z ∈ LinearMap.range f ↔ ∀ i n, n < 0 → (chartEquiv b f z i).coeff n = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact TauCeti.exists_toLaurent_eq_iff.mp ⟨_, (chartEquiv_apply b f x i).symm⟩
  intro h
  choose p hp using fun i ↦ TauCeti.exists_toLaurent_eq_iff.mpr (h i)
  refine ⟨b.equivFun.symm p, (chartEquiv b f).injective ?_⟩
  funext i
  rw [chartEquiv_apply]
  change toLaurent (b.equivFun (b.equivFun.symm p) i) = _
  rw [LinearEquiv.apply_symm_apply, hp]

end Coordinates

section Reciprocal

variable {N' κ : Type*} [AddCommMonoid N'] [Module R[X] N']
  (a : N ≃ₗ[R[X]] (ι → R[T;T⁻¹]))
  (c : N' ≃ₗ[R[X]] (κ → R[T;T⁻¹])) (e : N ≃+ N')
  (hC : ∀ (r : R) x, e (Polynomial.C r • x) = Polynomial.C r • e x)
  (hX : ∀ x, (X : R[X]) • e ((X : R[X]) • x) = e x)

private noncomputable def reverseAddEquiv : N ≃+ (κ → R[T;T⁻¹]) :=
  (e.trans c.toAddEquiv).trans (AddEquiv.piCongrRight fun _ ↦ invert.toAddEquiv)

include hC in
private theorem reverse_C (r : R) (x : N) :
    reverseAddEquiv c e (Polynomial.C r • x) = Polynomial.C r • reverseAddEquiv c e x := by
  ext i : 1
  change invert (c (e _) i) = Polynomial.C r • invert (c (e x) i)
  rw [hC, map_smul, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
    algebraMap_eq_toLaurent, Polynomial.toLaurent_C, invert_C]

include hX in
private theorem reverse_X (x : N) :
    reverseAddEquiv c e ((X : R[X]) • x) = (X : R[X]) • reverseAddEquiv c e x := by
  ext i : 1
  have he := congrArg (fun z ↦ invert (c z i)) (hX x)
  change invert (c (e ((X : R[X]) • x)) i) = (X : R[X]) • invert (c (e x) i)
  rw [← he, map_smul c, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
    algebraMap_eq_toLaurent, Polynomial.toLaurent_X, invert_T, ← mul_assoc, ← T_add]
  simp

/-- Read the coordinates of the second chart in the inverse variable. The two
actions of the variable are required to be inverse on the overlap. -/
noncomputable def reciprocalChart
    (hc : ∀ (r : R) x, e (Polynomial.C r • x) = Polynomial.C r • e x)
    (hx : ∀ x, (X : R[X]) • e ((X : R[X]) • x) = e x) :
    N ≃ₗ[R[X]] (κ → R[T;T⁻¹]) where
  __ := reverseAddEquiv c e
  map_smul' p x := by
    change reverseAddEquiv c e (p • x) = p • reverseAddEquiv c e x
    induction p using Polynomial.induction_on with
    | C r => exact reverse_C c e hc r x
    | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
    | monomial n r ih =>
      rw [pow_succ', mul_left_comm, mul_smul, reverse_X c e hx, ih, mul_smul X]

/-- Laurent-linear transition from the first chart to the inverted second chart. -/
noncomputable def transition
    (hc : ∀ (r : R) x, e (Polynomial.C r • x) = Polynomial.C r • e x)
    (hx : ∀ x, (X : R[X]) • e ((X : R[X]) • x) = e x) :
    (ι → R[T;T⁻¹]) ≃ₗ[R[T;T⁻¹]] (κ → R[T;T⁻¹]) :=
  (a.symm.trans (reciprocalChart c e hc hx)).extendScalarsOfIsLocalization
    (.powers X) R[T;T⁻¹]

@[simp]
theorem transition_apply (x : N) (i : κ) :
    transition a c e hC hX (a x) i = invert (c (e x) i) := by
  change invert (c (e (a.symm (a x))) i) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The transition equation characterizes agreement of sections on the overlap. -/
theorem transition_eq_iff (x : N) (y : N') :
    transition a c e hC hX (a x) = (fun i ↦ invert (c y i)) ↔ e x = y := by
  simp only [funext_iff, transition_apply, EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h ↦ c.injective (funext h), fun h i ↦ by rw [h]⟩

end Reciprocal

section Matrix

variable {N' : Type*} [AddCommMonoid N'] [Module R[X] N'] [Fintype ι] [DecidableEq ι]
  (a : N ≃ₗ[R[X]] (ι → R[T;T⁻¹])) (c : N' ≃ₗ[R[X]] (ι → R[T;T⁻¹]))
  (e : N ≃+ N')
  (hC : ∀ (r : R) x, e (Polynomial.C r • x) = Polynomial.C r • e x)
  (hX : ∀ x, (X : R[X]) • e ((X : R[X]) • x) = e x)

/-- Invertible matrix of the transition in the first chart's Laurent variable. -/
noncomputable def transitionMatrix
    (hc : ∀ (r : R) x, e (Polynomial.C r • x) = Polynomial.C r • e x)
    (hx : ∀ x, (X : R[X]) • e ((X : R[X]) • x) = e x) :
    Matrix.GeneralLinearGroup ι R[T;T⁻¹] :=
  Units.mapEquiv LinearMap.toMatrixAlgEquiv'.toMulEquiv
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (transition a c e hc hx))

open scoped Matrix

@[simp]
theorem transitionMatrix_mulVec (v : ι → R[T;T⁻¹]) :
    (transitionMatrix a c e hC hX).val *ᵥ v = transition a c e hC hX v := by
  exact LinearMap.toMatrix'_mulVec (transition a c e hC hX).toLinearMap v

variable {M' : Type*} [AddCommMonoid M'] [Module R[X] M']
  (b : Basis ι R[X] M) (b' : Basis ι R[X] M')
  (f : M →ₗ[R[X]] N) (g : M' →ₗ[R[X]] N') [IsLocalizedModule.Away X f]
  [IsLocalizedModule.Away X g]

/-- A pair of polynomial sections agrees after localization precisely when their
coordinates satisfy the Laurent transition equation. -/
theorem transitionMatrix_eq_iff (x : M) (y : M') :
    (transitionMatrix (chartEquiv b f) (chartEquiv b' g) e hC hX).val *ᵥ
      (fun i ↦ toLaurent (b.repr x i)) = (fun i ↦ invert (toLaurent (b'.repr y i))) ↔
      e (f x) = g y := by
  rw [transitionMatrix_mulVec]
  simpa only [show chartEquiv b f (f x) = _ from funext (chartEquiv_apply b f x),
    chartEquiv_apply] using
    transition_eq_iff (chartEquiv b f) (chartEquiv b' g) e hC hX (f x) (g y)

/-- In first-chart coordinates, extending over the second chart means the
transition matrix sends the vector to one with no positive coefficients. -/
theorem mem_range_iff_transitionMatrix (z : N) :
    e z ∈ LinearMap.range g ↔ ∀ i n, 0 < n →
      (((transitionMatrix a (chartEquiv b' g) e hC hX).val *ᵥ a z) i).coeff n = 0 := by
  simp only [mem_range_iff_chartEquiv b' g, transitionMatrix_mulVec, transition_apply,
    invert_apply]
  constructor
  · exact fun h i n hn ↦ h i (-n) (neg_neg_of_pos hn)
  · intro h i n hn
    simpa using h i (-n) (neg_pos.mpr hn)

end Matrix

end LaurentPolynomial

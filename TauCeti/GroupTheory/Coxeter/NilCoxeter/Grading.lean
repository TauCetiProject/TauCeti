/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter.Skew
public import TauCeti.LinearAlgebra.DirectSum.Basis
public import TauCeti.Algebra.DirectSum.RestrictScalars

/-!
# The length grading of a skew nilCoxeter algebra

The skew nilCoxeter algebra of an action on a commutative coefficient algebra is graded
by Coxeter length. Coefficients have degree zero and `T_w` has degree `length w`.
Each homogeneous piece is free over the coefficient algebra, with basis the elements
of that length. The coefficient action need not be central: the grading is a graded
ring and an internal decomposition of the left coefficient module. Restricting scalars
to the central base semiring also gives a graded algebra.

This is the grading on the polynomial–nilCoxeter model corresponding to the crossing
filtration of quiver Hecke algebras.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
-/

public section

noncomputable section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (ρ : W →* (A ≃ₐ[R] A))

/-- The coefficient span of the standard elements of Coxeter length `d`. -/
def skewNilCoxeterLengthPiece (d : ℕ) : Submodule A (cs.skewNilCoxeterAlgebra ρ) :=
  Submodule.span A (cs.skewNilCoxeterBasis ρ '' {w | cs.length w = d})

/-- Homogeneity means that every nonzero standard coordinate has the specified length. -/
@[simp]
theorem mem_skewNilCoxeterLengthPiece_iff (d : ℕ) (x : cs.skewNilCoxeterAlgebra ρ) :
    x ∈ cs.skewNilCoxeterLengthPiece ρ d ↔
      ∀ w, (cs.skewNilCoxeterBasis ρ).repr x w ≠ 0 → cs.length w = d := by
  rw [skewNilCoxeterLengthPiece, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]

/-- A standard element is homogeneous of its Coxeter length. -/
-- Membership already simplifies to the coordinate criterion.
theorem skewNilCoxeterT_mem_skewNilCoxeterLengthPiece (w : W) :
    cs.skewNilCoxeterT ρ w ∈ cs.skewNilCoxeterLengthPiece ρ (cs.length w) := by
  rw [← skewNilCoxeterBasis_apply]
  exact Submodule.subset_span ⟨w, rfl, rfl⟩

/-- A coefficient multiple of a standard element has the same Coxeter length. -/
theorem smul_skewNilCoxeterT_mem_skewNilCoxeterLengthPiece (a : A) (w : W) :
    a • cs.skewNilCoxeterT ρ w ∈ cs.skewNilCoxeterLengthPiece ρ (cs.length w) :=
  Submodule.smul_mem _ a (cs.skewNilCoxeterT_mem_skewNilCoxeterLengthPiece ρ w)

/-- The embedded coefficient algebra is concentrated in degree zero. -/
-- Membership already simplifies to the coordinate criterion.
theorem skewNilCoxeterCoeff_mem_skewNilCoxeterLengthPiece (a : A) :
    cs.skewNilCoxeterCoeff ρ a ∈ cs.skewNilCoxeterLengthPiece ρ 0 := by
  rw [← mul_one (cs.skewNilCoxeterCoeff ρ a), skewNilCoxeterCoeff_mul]
  exact Submodule.smul_mem _ a
    (by simpa using cs.skewNilCoxeterT_mem_skewNilCoxeterLengthPiece ρ (1 : W))

/-- The length pieces form an internal direct sum over the moving coefficient algebra. -/
theorem isInternal_skewNilCoxeterLengthPiece :
    DirectSum.IsInternal (cs.skewNilCoxeterLengthPiece ρ) :=
  (cs.skewNilCoxeterBasis ρ).isInternal_span_image_fiber cs.length

/-- Multiplication adds lengths whenever it is nonzero, including moving coefficients. -/
instance : SetLike.GradedMonoid (cs.skewNilCoxeterLengthPiece ρ) where
  one_mem := by simpa using cs.skewNilCoxeterT_mem_skewNilCoxeterLengthPiece ρ (1 : W)
  mul_mem {i j} x y hx hy := by
    classical
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      simp only [Set.mem_ofPred_eq] at hu
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, hv, rfl⟩ := hy
        simp only [Set.mem_ofPred_eq] at hv
        simp only [skewNilCoxeterBasis_apply]
        rw [skewNilCoxeterT_mul]
        split_ifs with h
        · simpa only [h, hu, hv] using cs.skewNilCoxeterT_mem_skewNilCoxeterLengthPiece ρ (u * v)
        · exact zero_mem _
      | zero => simp
      | add y z _ _ hy hz => simpa [mul_add] using add_mem hy hz
      | smul a y _ hy =>
        -- Moving a coefficient through T_u twists it by the action of u.
        simpa only [skewNilCoxeterBasis_apply, skewNilCoxeterT_mul_smul] using
          Submodule.smul_mem (cs.skewNilCoxeterLengthPiece ρ (i + j)) (ρ u a) hy
    | zero => simp
    | add x z _ _ hx hz => simpa [add_mul] using add_mem hx hz
    | smul a x _ hx => simpa only [smul_mul_assoc] using
        Submodule.smul_mem (cs.skewNilCoxeterLengthPiece ρ (i + j)) a hx

/-- The skew nilCoxeter ring is graded by length. This does not assert that the moving
coefficient algebra acts centrally. -/
instance : GradedRing (cs.skewNilCoxeterLengthPiece ρ) :=
  { (cs.isInternal_skewNilCoxeterLengthPiece ρ).chooseDecomposition with }

/-- Restriction to the central base semiring preserves multiplication of length pieces. -/
instance : SetLike.GradedMonoid
    (fun d => (cs.skewNilCoxeterLengthPiece ρ d).restrictScalars R) where
  one_mem := by
    rw [Submodule.restrictScalars_mem]
    exact SetLike.one_mem_graded (cs.skewNilCoxeterLengthPiece ρ)
  mul_mem {_ _} _ _ hx hy := by
    rw [Submodule.restrictScalars_mem] at hx hy ⊢
    exact SetLike.mul_mem_graded hx hy

/-- Over the central base semiring, the length grading is an algebra grading. -/
instance : GradedAlgebra
    (fun d => (cs.skewNilCoxeterLengthPiece ρ d).restrictScalars R) :=
  { ((cs.isInternal_skewNilCoxeterLengthPiece ρ).restrictScalars (R := R)).chooseDecomposition
    with }

/-- The standard elements of length `d` form a basis of the degree-`d` piece. -/
def skewNilCoxeterLengthBasis (d : ℕ) :
    Module.Basis {w : W // cs.length w = d} A (cs.skewNilCoxeterLengthPiece ρ d) :=
  (cs.skewNilCoxeterBasis ρ).spanImageFiber cs.length d

/-- The basis of a length piece uses the same standard elements as the whole algebra. -/
@[simp]
theorem coe_skewNilCoxeterLengthBasis (d : ℕ) (w : {w : W // cs.length w = d}) :
    (cs.skewNilCoxeterLengthBasis ρ d w : cs.skewNilCoxeterAlgebra ρ) =
      cs.skewNilCoxeterT ρ w := by
  exact ((cs.skewNilCoxeterBasis ρ).spanImageFiber_apply cs.length d w).trans
    (cs.skewNilCoxeterBasis_apply ρ w)

/-- Coordinates in a homogeneous piece are the ambient standard coordinates. -/
@[simp]
theorem skewNilCoxeterLengthBasis_repr (d : ℕ) (x : cs.skewNilCoxeterLengthPiece ρ d)
    (w : {w : W // cs.length w = d}) :
    (cs.skewNilCoxeterLengthBasis ρ d).repr x w =
      (cs.skewNilCoxeterBasis ρ).repr x w :=
  Module.Basis.spanImageFiber_repr_apply _ _ _ _ _

/-- Homogeneous projection retains precisely the standard coordinates of that length. -/
-- The ambient coordinate map already simplifies to evaluation at single 1 1.
theorem skewNilCoxeterBasis_repr_decompose (x : cs.skewNilCoxeterAlgebra ρ) (d : ℕ) (w : W) :
    (cs.skewNilCoxeterBasis ρ).repr
        (DirectSum.decompose (cs.skewNilCoxeterLengthPiece ρ) x d) w =
      if cs.length w = d then (cs.skewNilCoxeterBasis ρ).repr x w else 0 :=
  (cs.skewNilCoxeterBasis ρ).repr_decompose_apply
    (fun w => by simpa using cs.skewNilCoxeterT_mem_skewNilCoxeterLengthPiece ρ w) x d w

/-- Every length piece is free over the coefficient algebra. -/
instance (d : ℕ) : Module.Free A (cs.skewNilCoxeterLengthPiece ρ d) :=
  .of_basis (cs.skewNilCoxeterLengthBasis ρ d)

/-- For a finite Coxeter group, each length piece is finite over the coefficient algebra. -/
instance [Finite W] (d : ℕ) : Module.Finite A (cs.skewNilCoxeterLengthPiece ρ d) :=
  .of_basis (cs.skewNilCoxeterLengthBasis ρ d)

/-- The rank of a length piece counts group elements of that length. -/
theorem finrank_skewNilCoxeterLengthPiece [StrongRankCondition A] (d : ℕ) :
    Module.finrank A (cs.skewNilCoxeterLengthPiece ρ d) = Nat.card {w : W // cs.length w = d} :=
  Module.finrank_eq_nat_card_basis (cs.skewNilCoxeterLengthBasis ρ d)

end CoxeterSystem

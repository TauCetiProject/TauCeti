/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Grading
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The ideal of relations of a linear system

Let `F` be a `k`-algebra and `V` a `k`-submodule of `F`. The ideal of relations
`V.relationIdeal` of the symmetric algebra `Sym V` is the kernel of the evaluation
`Sym V → F[X]` sending `s ∈ V` to `s X`. The variable `X` records the degree, so this ideal is
homogeneous (`Submodule.isHomogeneous_relationIdeal`), and a form of degree `n` lies in it exactly
when its value in `F` vanishes (`Submodule.mem_relationIdeal_iff_of_mem_homogeneousSubmodule`).
Thus the ideal of relations consists of the elements of `Sym V` whose homogeneous components all
vanish in `F`; it is spanned by the forms in the elements of `V` that vanish in `F`.

Geometrically, let `F` be the function field of a variety over a field `k` and `V` a nonzero
finite-dimensional linear system. Then `V` defines a rational map from the variety to
`Proj (Sym V)`, the projective space of lines in the dual `V*`, sending a point `x` to the line
of the functional `s ↦ s(x)`. For a basis `s₀, …, sₙ` of `V`, the forms of `V.relationIdeal`
are the `P` with `P(s₀, …, sₙ) = 0`, and they make up the homogeneous ideal of the closure of the
image of this rational map; the ideal does not distinguish the image from its closure.

A linear automorphism `g` of `V` induces the graded automorphism `Sym g` of `Sym V`, and hence a
projective transformation of `Proj (Sym V)`. This is the dual action of `g` on lines of `V*`; it
has the same kernel, the nonzero scalars, as the action of `g` on lines of `V`. That the
transformation preserves the closure of the image is expressed by `Sym g` carrying
`V.relationIdeal` onto itself. When `F` is a field, this
holds for the twisted field automorphisms `s ↦ c σ(s)`, `c ≠ 0`
(`Submodule.comap_symmetricAlgebraMap_relationIdeal_eq_of_forall_eq_mul`). The converse, for
generating `V`, is in `TauCeti.FieldTheory.IntermediateField.Adjoin.RelationIdeal`.

## Main declarations

* `Submodule.relationIdeal`: the ideal of relations of `V` in `Sym V`.
* `Submodule.isHomogeneous_relationIdeal`: the ideal of relations is homogeneous.
* `Submodule.mem_relationIdeal_iff_of_mem_homogeneousSubmodule`: a form of degree `n` is a
  relation exactly when its value vanishes.
* `Submodule.comap_symmetricAlgebraMap_relationIdeal_eq_of_forall_eq_mul`: twisted field
  automorphisms preserve the relations.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.2, for the homogeneous
  ideal of a projective variety.
-/

public section

open Polynomial

namespace Submodule

section CommSemiring

variable {k F : Type*} [CommSemiring k] [CommSemiring F] [Algebra k F] (V : Submodule k F)

/-- The evaluation `Sym V → F[X]` sending `s ∈ V` to `s X`. A form of degree `n` is sent to its
value times `Xⁿ`. -/
noncomputable def relationEval : SymmetricAlgebra k V →ₐ[k] F[X] :=
  SymmetricAlgebra.lift ((monomial 1).restrictScalars k ∘ₗ V.subtype)

/-- The evaluation `Sym V → F[X]` is the lift of `s ↦ s X`. -/
theorem relationEval_def :
    V.relationEval = SymmetricAlgebra.lift ((monomial 1).restrictScalars k ∘ₗ V.subtype) :=
  (rfl)

/-- The evaluation `Sym V → F[X]` sends the generator of `s ∈ V` to `s X`. -/
@[simp]
theorem relationEval_ι (s : V) :
    V.relationEval (SymmetricAlgebra.ι k V s) = C (s : F) * X := by
  simp [relationEval, C_mul_X_eq_monomial]

/-- On a form of degree `n`, the evaluation `Sym V → F[X]` is the value of the form in `F` times
`Xⁿ`. -/
theorem relationEval_of_mem_homogeneousSubmodule {n : ℕ} {a : SymmetricAlgebra k V}
    (ha : a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k V n) :
    V.relationEval a = C (SymmetricAlgebra.lift V.subtype a) * X ^ n := by
  rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    ((IsScalarTower.toAlgHom k F F[X]).comp (SymmetricAlgebra.lift V.subtype)) V.relationEval X
    (fun s ↦ by rw [relationEval_ι]; simp [X_mul_C]) ha]
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', algebraMap_eq]
  exact mul_comm _ _

/-- The **ideal of relations** of a submodule `V` of `F`: the ideal of `Sym V` consisting of the
elements whose homogeneous components all vanish in `F`, defined as the kernel of the evaluation
`s ↦ s X` into `F[X]`. It is homogeneous (`isHomogeneous_relationIdeal`), so it is spanned by the
forms whose values in `F` vanish (`mem_relationIdeal_iff_of_mem_homogeneousSubmodule`). When `F`
is the function field of a variety and `V` is a nonzero finite-dimensional linear system, it is
the homogeneous ideal of the closure of the image of the rational map to `Proj (Sym V)`. -/
noncomputable def relationIdeal : Ideal (SymmetricAlgebra k V) :=
  RingHom.ker (V.relationEval : SymmetricAlgebra k V →+* F[X])

/-- The ideal of relations is the kernel of the evaluation `Sym V → F[X]`. -/
theorem relationIdeal_def :
    V.relationIdeal = RingHom.ker (V.relationEval : SymmetricAlgebra k V →+* F[X]) :=
  (rfl)

/-- An element of `Sym V` is a relation of `V` exactly when its evaluation in `F[X]` vanishes. -/
theorem mem_relationIdeal_iff {a : SymmetricAlgebra k V} :
    a ∈ V.relationIdeal ↔ V.relationEval a = 0 :=
  RingHom.mem_ker

/-- A form of degree `n` is a relation of `V` exactly when its value in `F` vanishes. -/
theorem mem_relationIdeal_iff_of_mem_homogeneousSubmodule {n : ℕ} {a : SymmetricAlgebra k V}
    (ha : a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k V n) :
    a ∈ V.relationIdeal ↔ SymmetricAlgebra.lift V.subtype a = 0 := by
  rw [mem_relationIdeal_iff, relationEval_of_mem_homogeneousSubmodule V ha,
    C_mul_X_pow_eq_monomial, monomial_eq_zero_iff]

/-- The ideal of relations is homogeneous: the homogeneous components of a relation are
relations. -/
theorem isHomogeneous_relationIdeal :
    Ideal.IsHomogeneous (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V) V.relationIdeal := by
  classical
  intro n a ha
  rw [mem_relationIdeal_iff_of_mem_homogeneousSubmodule V (SetLike.coe_mem _)]
  -- the `n`-th coefficient of the evaluation of `a` is the value of its degree `n` component
  have hsum := congrArg (fun p : F[X] ↦ p.coeff n) ((mem_relationIdeal_iff V).mp ha)
  rw [← DirectSum.sum_support_decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V) a,
    map_sum, finsetSum_coeff] at hsum
  simp only [relationEval_of_mem_homogeneousSubmodule V (SetLike.coe_mem _), coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Polynomial.coeff_zero] at hsum
  split_ifs at hsum with h
  · exact hsum
  · rw [DFinsupp.notMem_support_iff.mp h, ZeroMemClass.coe_zero, map_zero]

end CommSemiring

section Field

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (V : Submodule k F)

/-- **Twisted field automorphisms preserve the relations.** If a linear map `g` of `V` is
`s ↦ c σ(s)` for a field embedding `σ` and a nonzero `c`, then `Sym g` maps a form into the
ideal of relations exactly when the form is a relation. -/
theorem comap_symmetricAlgebraMap_relationIdeal_eq_of_forall_eq_mul (g : V →ₗ[k] V)
    (σ : F →ₐ[k] F) {c : F} (hc : c ≠ 0) (h : ∀ s : V, (g s : F) = c * σ s) :
    V.relationIdeal.comap (SymmetricAlgebra.map k g) = V.relationIdeal := by
  -- `Θ` applies `σ` to the coefficients and substitutes `c X` for `X`.
  let Θ : F[X] →ₐ[k] F[X] :=
    ((aeval (C c * X)).restrictScalars k).comp (Polynomial.mapAlgHom σ)
  have hΘ : Function.Injective Θ := by
    refine (injective_iff_map_eq_zero Θ).mpr fun p hp ↦ ?_
    have hp' : (p.map (σ : F →+* F)).comp (C c * X) = 0 := by
      simpa [Θ, comp_eq_aeval] using hp
    rw [comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hc)] at hp'
    exact (Polynomial.map_eq_zero_iff (RingHom.injective (σ : F →+* F))).mp hp'
  have hcomp : V.relationEval.comp (SymmetricAlgebra.map k g) = Θ.comp V.relationEval := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun s ↦ ?_)
    simp [Θ, h]
    ring
  ext a
  simp only [Ideal.mem_comap, AlgHom.coe_toRingHom, mem_relationIdeal_iff]
  rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, map_eq_zero_iff Θ hΘ]

end Field

end Submodule

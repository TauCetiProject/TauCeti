/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
public import TauCeti.Algebra.Category.GradedModuleCat.Shift
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Basic
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Equivalence.Pow

/-!
# The shift identities of the graded Ext-Euler characteristic

Let `C` be a `k`-linear abelian category with a grading shift `e : C ≌ C`, written `{1}`.  The
q-Euler characteristic `χ_q(X, Y) = ∑ n,j (-1)^n q⁻ʲ dim_k Ext^n(X, Y{j})` of
`TauCeti.gradedExtEuler` is q-linear in its second argument and q-antilinear in its first:

```text
χ_q(X, Y{1}) = q · χ_q(X, Y),        χ_q(X{1}, Y) = q⁻¹ · χ_q(X, Y).
```

These are the generating identities behind the sesquilinearity of the q-Euler form, and they fix
the handedness of the internal grading.

Both identities come from a reindexing of the internal degree.  Shifting the target by one
identifies `Ext^{n,j}(X, Y{1})` with `Ext^{n,j+1}(X, Y)`, which multiplies the target-shift graded
dimension by `q`; shifting the source instead identifies `Ext^{n,j}(X{1}, Y)` with
`Ext^{n,j-1}(X, Y)` and multiplies it by `q⁻¹`.  The source identity uses that `Ext` is invariant
under the equivalence `e`, so it needs `e` to be `k`-linear and not merely additive: an additive
isomorphism of `k`-vector spaces need not preserve dimension.  The comparison of `e ^ (j + 1)`
with the composites `e ^ j ∘ e` and `e ∘ e ^ j` is
`CategoryTheory.Equivalence.powSuccIso` and `CategoryTheory.Equivalence.powSuccRightIso`.

Every identity below takes a single admissibility witness, for the unshifted pair: the shifted
witness it needs is the one this file constructs from it.

Iterating the source identity moves any source shift into the internal degree:
`Extⁿ(X{j}, Y) ≅ Extⁿ(X, Y{-j})` for every `j : ℤ`.  Hence the graded `Ext` dimension, defined in
the target-shift convention, also has the reindexed source-shift form

```text
qdim Extⁿ(X, Y) = ∑ j, q⁻ʲ dim_k Extⁿ(X, Y{j}) = ∑ j, qʲ dim_k Extⁿ(X{j}, Y).
```

## Main definitions

* `TauCeti.shiftSourceObjIso`: the comparison `(Y{j-1}){1} ≅ Y{j}` through which a source shift
  is moved into the internal degree.
* `TauCeti.gradedExtShiftTargetEquiv`: `Ext^{n,j}(X, Y{1}) ≃ₗ[k] Ext^{n,j+1}(X, Y)`.
* `TauCeti.gradedExtShiftTargetInverseEquiv`: `Ext^{n,j}(X, Y{-1}) ≃ₗ[k] Ext^{n,j-1}(X, Y)`.
* `TauCeti.gradedExtShiftSourceEquiv`: `Ext^{n,j}(X{1}, Y) ≃ₗ[k] Ext^{n,j-1}(X, Y)`.
* `TauCeti.gradedExtShiftSourceInverseEquiv`: `Ext^{n,j}(X{-1}, Y) ≃ₗ[k] Ext^{n,j+1}(X, Y)`.
* `TauCeti.GradedModuleCat.gradedExtZeroEquivHom`: for graded modules,
  `Ext^{0,j}(X, Y) ≃ₗ[k] Hom(X, Y{j})`.

## Main results

* `TauCeti.IsGradedEulerAdmissible.shiftTarget`,
  `TauCeti.IsGradedEulerAdmissible.shiftSource`,
  `TauCeti.IsSlicewiseEulerAdmissible.shiftTarget`, and
  `TauCeti.IsSlicewiseEulerAdmissible.shiftSource`: graded and slicewise Euler-admissibility are
  preserved by the grading shift in either variable;
  `TauCeti.IsGradedEulerAdmissible.shiftTargetInverse`,
  `TauCeti.IsGradedEulerAdmissible.shiftSourceInverse`,
  `TauCeti.IsSlicewiseEulerAdmissible.shiftTargetInverse`, and
  `TauCeti.IsSlicewiseEulerAdmissible.shiftSourceInverse` are the same for the inverse shift.
* `TauCeti.IsGradedEulerAdmissible.shiftObj`,
  `TauCeti.IsGradedEulerAdmissible.shiftObjTarget`,
  `TauCeti.IsSlicewiseEulerAdmissible.shiftObj`, and
  `TauCeti.IsSlicewiseEulerAdmissible.shiftObjTarget`: for graded modules, graded and slicewise
  admissibility are preserved by any integer internal shift of the source or of the target.
* `TauCeti.gradedExtEuler_shiftTarget`: `χ_q(X, Y{1}) = q · χ_q(X, Y)`.
* `TauCeti.gradedExtEuler_shiftSource`: `χ_q(X{1}, Y) = q⁻¹ · χ_q(X, Y)`.
* `TauCeti.gradedExtEuler_shiftTargetInverse` and
  `TauCeti.gradedExtEuler_shiftSourceInverse`: the two identities for the inverse shift `{-1}`.
* `TauCeti.nonempty_linearEquiv_ext_pow_gradedExt`: `Extⁿ(X{i}, Y) ≃ₗ[k] Extⁿ(X, Y{-i})` for
  every `i : ℤ`.
* `TauCeti.gradedExtDimension_eq_gradedDimension_extPowSource` and
  `TauCeti.coeff_gradedExtDimension_eq_finrank_ext_pow`: the reindexed source-shift form
  `qdim Extⁿ(X, Y) = ∑ j, qʲ dim_k Extⁿ(X{j}, Y)`, with
  `TauCeti.gradedExtDimension_eq_gradedDimension_extShiftObjSource` its form for graded modules
  and their explicit internal shifts.

## References

* Zsuzsanna Dancso and Anthony Licata, "Koszul algebras and flow lattices", *Journal of
  Combinatorial Theory, Series A* 185 (2022), Sections 1.2 and 2.2, for the q-antilinear/q-linear
  convention of the q-Euler form.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian LaurentPolynomial

universe w v u t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (k : Type t) (e : C ≌ C)

/-! ### Shifting the target

Nothing in this section needs the shift to be additive or linear: the reindexing is induced by an
isomorphism of objects.  The two reindexing equivalences need only a commutative ring of scalars;
`k` is a field only from the point where dimensions are taken. -/

section CommRing

variable [CommRing k] [Linear k C]

/-- Shifting the target of a bigraded `Ext` group raises its internal degree by one:
`Ext^{n,j}(X, Y{1}) ≅ Ext^{n,j+1}(X, Y)`. -/
noncomputable def gradedExtShiftTargetEquiv (X Y : C) (n : ℕ) (j : ℤ) :
    GradedExt.{w} e X (e.functor.obj Y) n j ≃ₗ[k] GradedExt.{w} e X Y n (j + 1) :=
  extLinearEquivOfIso k (Iso.refl X) ((e.powSuccIso j).app Y).symm n

/-- `TauCeti.gradedExtShiftTargetEquiv` composes with the comparison isomorphism
`(Y{1}){j} ≅ Y{j+1}`. -/
@[simp]
theorem gradedExtShiftTargetEquiv_apply (X Y : C) (n : ℕ) (j : ℤ)
    (x : GradedExt.{w} e X (e.functor.obj Y) n j) :
    gradedExtShiftTargetEquiv k e X Y n j x =
      x.comp (Ext.mk₀ ((e.powSuccIso j).app Y).inv) (add_zero n) := by
  simp [gradedExtShiftTargetEquiv]

/-- Shifting the target by the inverse shift lowers the internal degree by one:
`Ext^{n,j}(X, Y{-1}) ≅ Ext^{n,j-1}(X, Y)`. -/
noncomputable def gradedExtShiftTargetInverseEquiv (X Y : C) (n : ℕ) (j : ℤ) :
    GradedExt.{w} e X (e.inverse.obj Y) n j ≃ₗ[k] GradedExt.{w} e X Y n (j - 1) :=
  extLinearEquivOfIso k (Iso.refl X) ((e.powPredIso j).app Y) n

/-- `TauCeti.gradedExtShiftTargetInverseEquiv` composes with the comparison isomorphism
`(Y{-1}){j} ≅ Y{j-1}`. -/
@[simp]
theorem gradedExtShiftTargetInverseEquiv_apply (X Y : C) (n : ℕ) (j : ℤ)
    (x : GradedExt.{w} e X (e.inverse.obj Y) n j) :
    gradedExtShiftTargetInverseEquiv k e X Y n j x =
      x.comp (Ext.mk₀ ((e.powPredIso j).app Y).hom) (add_zero n) := by
  simp [gradedExtShiftTargetInverseEquiv]

end CommRing

section Field

variable [Field k] [Linear k C]
variable {k e}
variable {X Y : C}

/-- Finite Laurent support in one cohomological degree is preserved by shifting the target. -/
theorem HasFiniteLaurentSupport.gradedExtShiftTarget {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    HasFiniteLaurentSupport k (GradedExt.{w} e X (e.functor.obj Y) n) :=
  (h.reindex_add 1).of_equiv fun j => (gradedExtShiftTargetEquiv k e X Y n j).symm

/-- Finite Laurent support in one cohomological degree is preserved by the inverse shift of the
target. -/
theorem HasFiniteLaurentSupport.gradedExtShiftTargetInverse {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    HasFiniteLaurentSupport k (GradedExt.{w} e X (e.inverse.obj Y) n) :=
  (h.reindex_add (-1)).of_equiv fun j => (gradedExtShiftTargetInverseEquiv k e X Y n j).symm

/-- Finite internal support of bigraded `Ext` is preserved by shifting the target. -/
theorem IsGradedExtInternallyFinite.shiftTarget
    (h : IsGradedExtInternallyFinite.{w} k e X Y) :
    IsGradedExtInternallyFinite.{w} k e X (e.functor.obj Y) :=
  ⟨fun n => (h.finiteLaurentSupport n).gradedExtShiftTarget⟩

/-- Finite internal support of bigraded `Ext` is preserved by the inverse shift of the target. -/
theorem IsGradedExtInternallyFinite.shiftTargetInverse
    (h : IsGradedExtInternallyFinite.{w} k e X Y) :
    IsGradedExtInternallyFinite.{w} k e X (e.inverse.obj Y) :=
  ⟨fun n => (h.finiteLaurentSupport n).gradedExtShiftTargetInverse⟩

/-- A cohomological vanishing bound is preserved by shifting the target. -/
theorem IsGradedExtBoundedBy.shiftTarget {N : ℕ} (h : IsGradedExtBoundedBy.{w} e X Y N) :
    IsGradedExtBoundedBy.{w} e X (e.functor.obj Y) N :=
  ⟨fun n hn j => have := h.subsingleton hn (j + 1)
    (extAddEquivOfIso (Iso.refl X) ((e.powSuccIso j).app Y).symm n).toEquiv.subsingleton⟩

/-- A cohomological vanishing bound is preserved by the inverse shift of the target. -/
theorem IsGradedExtBoundedBy.shiftTargetInverse {N : ℕ} (h : IsGradedExtBoundedBy.{w} e X Y N) :
    IsGradedExtBoundedBy.{w} e X (e.inverse.obj Y) N :=
  ⟨fun n hn j => have := h.subsingleton hn (j - 1)
    (extAddEquivOfIso (Iso.refl X) ((e.powPredIso j).app Y) n).toEquiv.subsingleton⟩

/-- Eventual cohomological vanishing of bigraded `Ext` is preserved by shifting the target. -/
theorem IsGradedExtBounded.shiftTarget (h : IsGradedExtBounded.{w} e X Y) :
    IsGradedExtBounded.{w} e X (e.functor.obj Y) :=
  ⟨h.exists_bound.choose, h.exists_bound.choose_spec.shiftTarget⟩

/-- Eventual cohomological vanishing of bigraded `Ext` is preserved by the inverse shift of the
target. -/
theorem IsGradedExtBounded.shiftTargetInverse (h : IsGradedExtBounded.{w} e X Y) :
    IsGradedExtBounded.{w} e X (e.inverse.obj Y) :=
  ⟨h.exists_bound.choose, h.exists_bound.choose_spec.shiftTargetInverse⟩

/-- **Graded Euler-admissibility is preserved by shifting the target.** -/
theorem IsGradedEulerAdmissible.shiftTarget (h : IsGradedEulerAdmissible.{w} k e X Y) :
    IsGradedEulerAdmissible.{w} k e X (e.functor.obj Y) :=
  ⟨h.internallyFinite.shiftTarget, h.bounded.shiftTarget⟩

/-- **Graded Euler-admissibility is preserved by the inverse shift of the target.** -/
theorem IsGradedEulerAdmissible.shiftTargetInverse (h : IsGradedEulerAdmissible.{w} k e X Y) :
    IsGradedEulerAdmissible.{w} k e X (e.inverse.obj Y) :=
  ⟨h.internallyFinite.shiftTargetInverse, h.bounded.shiftTargetInverse⟩

/-- Slicewise Euler-admissibility is preserved by shifting the target. -/
theorem IsSlicewiseEulerAdmissible.shiftTarget (h : IsSlicewiseEulerAdmissible.{w} k e X Y) :
    IsSlicewiseEulerAdmissible.{w} k e X (e.functor.obj Y) :=
  ⟨fun j ↦ (h.isEulerAdmissible (j + 1)).congr fun n ↦
    (gradedExtShiftTargetEquiv k e X Y n j).symm⟩

/-- Slicewise Euler-admissibility is preserved by the inverse shift of the target. -/
theorem IsSlicewiseEulerAdmissible.shiftTargetInverse
    (h : IsSlicewiseEulerAdmissible.{w} k e X Y) :
    IsSlicewiseEulerAdmissible.{w} k e X (e.inverse.obj Y) :=
  ⟨fun j ↦ (h.isEulerAdmissible (j - 1)).congr fun n ↦
    (gradedExtShiftTargetInverseEquiv k e X Y n j).symm⟩

/-- Shifting the target multiplies the graded `Ext` dimension in one cohomological degree by
`q`. -/
theorem gradedExtDimension_shiftTarget {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    gradedExtDimension k e h.gradedExtShiftTarget = T 1 * gradedExtDimension k e h := by
  simp only [gradedExtDimension_eq_targetShiftGradedDimension,
    ← targetShiftGradedDimension_reindex_add h 1]
  exact (targetShiftGradedDimension_equiv (h.reindex_add 1) fun j =>
    (gradedExtShiftTargetEquiv k e X Y n j).symm).symm

/-- Shifting the target multiplies every truncation of the q-Euler sum by `q`. -/
private theorem truncatedGradedExtEuler_shiftTarget
    (h : IsGradedExtInternallyFinite.{w} k e X Y) (N : ℕ) :
    truncatedGradedExtEuler k e h.shiftTarget N = T 1 * truncatedGradedExtEuler k e h N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [truncatedGradedExtEuler_succ, truncatedGradedExtEuler_succ, ih, mul_add,
        gradedExtDimension_shiftTarget (h.finiteLaurentSupport N), mul_smul_comm]

/-- **`χ_q(X, Y{1}) = q · χ_q(X, Y)`**: the q-Euler characteristic is q-linear in its second
argument. -/
theorem gradedExtEuler_shiftTarget (h : IsGradedEulerAdmissible.{w} k e X Y) :
    gradedExtEuler k e h.shiftTarget = T 1 * gradedExtEuler k e h := by
  obtain ⟨N, hN⟩ := h.bounded.exists_bound
  rw [gradedExtEuler_eq k e h hN, gradedExtEuler_eq k e h.shiftTarget hN.shiftTarget]
  exact truncatedGradedExtEuler_shiftTarget h.internallyFinite N

/-- **`χ_q(X, Y{-1}) = q⁻¹ · χ_q(X, Y)`**: the inverse shift of the second argument. -/
theorem gradedExtEuler_shiftTargetInverse (h : IsGradedEulerAdmissible.{w} k e X Y) :
    gradedExtEuler k e h.shiftTargetInverse = T (-1) * gradedExtEuler k e h := by
  have hcounit : gradedExtEuler k e h = gradedExtEuler k e h.shiftTargetInverse.shiftTarget :=
    gradedExtEuler_of_iso k h h.shiftTargetInverse.shiftTarget (Iso.refl X)
      (e.counitIso.app Y).symm
  rw [hcounit, gradedExtEuler_shiftTarget h.shiftTargetInverse, ← mul_assoc, ← T_add]
  simp

end Field

/-! ### Shifting the source

The source identity uses that `Ext` is invariant under `e`, so `e` must be `k`-linear and not
merely additive.  As for the target, the two reindexing equivalences need only a commutative ring
of scalars. -/

/-- The comparison `(Y{j-1}){1} ≅ Y{j}`, which moves a source shift into the internal degree. -/
noncomputable def shiftSourceObjIso (Y : C) (j : ℤ) :
    e.functor.obj ((e ^ (j - 1)).functor.obj Y) ≅ (e ^ j).functor.obj Y :=
  ((e.powSuccRightIso (j - 1)).app Y).symm ≪≫
    eqToIso (congrArg (fun i : ℤ => (e ^ i).functor.obj Y) (by ring : j - 1 + 1 = j))

section CommRingSource

variable [CommRing k] [Linear k C] [e.functor.Linear k]

/-- Shifting the source of a bigraded `Ext` group lowers its internal degree by one:
`Ext^{n,j}(X{1}, Y) ≅ Ext^{n,j-1}(X, Y)`. -/
noncomputable def gradedExtShiftSourceEquiv (X Y : C) (n : ℕ) (j : ℤ) :
    GradedExt.{w} e (e.functor.obj X) Y n j ≃ₗ[k] GradedExt.{w} e X Y n (j - 1) :=
  ((extLinearEquivOfEquivalence k e X ((e ^ (j - 1)).functor.obj Y) n).trans
    (extLinearEquivOfIso k (Iso.refl (e.functor.obj X)) (shiftSourceObjIso e Y j) n)).symm

/-- The inverse of `TauCeti.gradedExtShiftSourceEquiv` transports along `e` and then composes with
the comparison isomorphism `(Y{j-1}){1} ≅ Y{j}`; this is the direction in which the equivalence is
built. -/
@[simp]
theorem gradedExtShiftSourceEquiv_symm_apply (X Y : C) (n : ℕ) (j : ℤ)
    (x : GradedExt.{w} e X Y n (j - 1)) :
    (gradedExtShiftSourceEquiv k e X Y n j).symm x =
      (x.mapExactFunctor e.functor).comp
        (Ext.mk₀ (shiftSourceObjIso e Y j).hom) (add_zero n) := by
  simp [gradedExtShiftSourceEquiv]

/-- Shifting the source by the inverse shift raises the internal degree by one:
`Ext^{n,j}(X{-1}, Y) ≅ Ext^{n,j+1}(X, Y)`. -/
noncomputable def gradedExtShiftSourceInverseEquiv (X Y : C) (n : ℕ) (j : ℤ) :
    GradedExt.{w} e (e.inverse.obj X) Y n j ≃ₗ[k] GradedExt.{w} e X Y n (j + 1) :=
  (extLinearEquivOfEquivalence k e (e.inverse.obj X) ((e ^ j).functor.obj Y) n).trans
    (extLinearEquivOfIso k (e.counitIso.app X) ((e.powSuccRightIso j).app Y).symm n)

/-- `TauCeti.gradedExtShiftSourceInverseEquiv` transports along `e` and then composes with the
counit and the comparison isomorphism `(Y{j}){1} ≅ Y{j+1}`. -/
@[simp]
theorem gradedExtShiftSourceInverseEquiv_apply (X Y : C) (n : ℕ) (j : ℤ)
    (x : GradedExt.{w} e (e.inverse.obj X) Y n j) :
    gradedExtShiftSourceInverseEquiv k e X Y n j x =
      (Ext.mk₀ (e.counitIso.app X).inv).comp
        ((x.mapExactFunctor e.functor).comp
          (Ext.mk₀ ((e.powSuccRightIso j).app Y).inv) (add_zero n)) (zero_add n) := by
  simp [gradedExtShiftSourceInverseEquiv]

/-- **A source shift by `{i}` is a target shift by `{-i}`**: for every `i : ℤ` there is a
`k`-linear equivalence `Extⁿ(X{i}, Y) ≃ₗ[k] Ext^{n,-i}(X, Y) = Extⁿ(X, Y{-i})`. -/
theorem nonempty_linearEquiv_ext_pow_gradedExt (X Y : C) (n : ℕ) (i : ℤ) :
    Nonempty (Ext.{w} ((e ^ i).functor.obj X) Y n ≃ₗ[k] GradedExt.{w} e X Y n (-i)) := by
  induction i generalizing X with
  | zero => exact ⟨extLinearEquivOfIso k (eqToIso (by simp)) (eqToIso (by simp)) n⟩
  | succ i ih =>
    -- `X{i+1} ≅ (X{1}){i}`, and the source shift `{1}` lowers the internal degree by one.
    obtain ⟨φ⟩ := ih (e.functor.obj X)
    rw [show -((i : ℤ) + 1) = -i - 1 by ring]
    exact ⟨(extLinearEquivOfIso k ((e.powSuccIso i).app X) (Iso.refl Y) n).trans
      (φ.trans (gradedExtShiftSourceEquiv k e X Y n (-i)))⟩
  | pred i ih =>
    -- `X{-i-1} ≅ (X{-1}){-i}`, and the source shift `{-1}` raises the internal degree by one.
    obtain ⟨φ⟩ := ih (e.inverse.obj X)
    rw [show -(-(i : ℤ) - 1) = -(-i) + 1 by ring]
    exact ⟨(extLinearEquivOfIso k ((e.powPredIso (-i)).app X).symm (Iso.refl Y) n).trans
      (φ.trans (gradedExtShiftSourceInverseEquiv k e X Y n (-(-i))))⟩

end CommRingSource

section FieldSource

variable [Field k] [Linear k C] [e.functor.Linear k]
variable {k e}
variable {X Y : C}

/-- Finite Laurent support in one cohomological degree is preserved by shifting the source. -/
theorem HasFiniteLaurentSupport.gradedExtShiftSource {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    HasFiniteLaurentSupport k (GradedExt.{w} e (e.functor.obj X) Y n) :=
  (h.reindex_add (-1)).of_equiv fun j => (gradedExtShiftSourceEquiv k e X Y n j).symm

/-- Finite Laurent support in one cohomological degree is preserved by the inverse shift of the
source. -/
theorem HasFiniteLaurentSupport.gradedExtShiftSourceInverse {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    HasFiniteLaurentSupport k (GradedExt.{w} e (e.inverse.obj X) Y n) :=
  (h.reindex_add 1).of_equiv fun j => (gradedExtShiftSourceInverseEquiv k e X Y n j).symm

/-- Finite internal support of bigraded `Ext` is preserved by shifting the source. -/
theorem IsGradedExtInternallyFinite.shiftSource
    (h : IsGradedExtInternallyFinite.{w} k e X Y) :
    IsGradedExtInternallyFinite.{w} k e (e.functor.obj X) Y :=
  ⟨fun n => (h.finiteLaurentSupport n).gradedExtShiftSource⟩

/-- Finite internal support of bigraded `Ext` is preserved by the inverse shift of the source. -/
theorem IsGradedExtInternallyFinite.shiftSourceInverse
    (h : IsGradedExtInternallyFinite.{w} k e X Y) :
    IsGradedExtInternallyFinite.{w} k e (e.inverse.obj X) Y :=
  ⟨fun n => (h.finiteLaurentSupport n).gradedExtShiftSourceInverse⟩

omit [Functor.Linear k e.functor] in
/-- A cohomological vanishing bound is preserved by shifting the source. -/
theorem IsGradedExtBoundedBy.shiftSource {N : ℕ} (h : IsGradedExtBoundedBy.{w} e X Y N) :
    IsGradedExtBoundedBy.{w} e (e.functor.obj X) Y N :=
  ⟨fun n hn j => have := h.subsingleton hn (j - 1)
    (((e.extAddEquiv X ((e ^ (j - 1)).functor.obj Y) n).trans
      (extAddEquivOfIso (Iso.refl (e.functor.obj X))
        (shiftSourceObjIso e Y j) n)).symm).toEquiv.subsingleton⟩

omit [Functor.Linear k e.functor] in
/-- A cohomological vanishing bound is preserved by the inverse shift of the source. -/
theorem IsGradedExtBoundedBy.shiftSourceInverse {N : ℕ} (h : IsGradedExtBoundedBy.{w} e X Y N) :
    IsGradedExtBoundedBy.{w} e (e.inverse.obj X) Y N :=
  ⟨fun n hn j =>
    have := h.subsingleton hn (j + 1)
    have equiv : GradedExt.{w} e (e.inverse.obj X) Y n j ≃+ GradedExt.{w} e X Y n (j + 1) :=
      (e.extAddEquiv (e.inverse.obj X) ((e ^ j).functor.obj Y) n).trans
        (extAddEquivOfIso (e.counitIso.app X) ((e.powSuccRightIso j).app Y).symm n)
    equiv.toEquiv.subsingleton⟩

omit [Functor.Linear k e.functor] in
/-- Eventual cohomological vanishing of bigraded `Ext` is preserved by shifting the source. -/
theorem IsGradedExtBounded.shiftSource (h : IsGradedExtBounded.{w} e X Y) :
    IsGradedExtBounded.{w} e (e.functor.obj X) Y :=
  ⟨h.exists_bound.choose, h.exists_bound.choose_spec.shiftSource⟩

omit [Functor.Linear k e.functor] in
/-- Eventual cohomological vanishing of bigraded `Ext` is preserved by the inverse shift of the
source. -/
theorem IsGradedExtBounded.shiftSourceInverse (h : IsGradedExtBounded.{w} e X Y) :
    IsGradedExtBounded.{w} e (e.inverse.obj X) Y :=
  ⟨h.exists_bound.choose, h.exists_bound.choose_spec.shiftSourceInverse⟩

/-- **Graded Euler-admissibility is preserved by shifting the source.** -/
theorem IsGradedEulerAdmissible.shiftSource (h : IsGradedEulerAdmissible.{w} k e X Y) :
    IsGradedEulerAdmissible.{w} k e (e.functor.obj X) Y :=
  ⟨h.internallyFinite.shiftSource, h.bounded.shiftSource⟩

/-- **Graded Euler-admissibility is preserved by the inverse shift of the source.** -/
theorem IsGradedEulerAdmissible.shiftSourceInverse (h : IsGradedEulerAdmissible.{w} k e X Y) :
    IsGradedEulerAdmissible.{w} k e (e.inverse.obj X) Y :=
  ⟨h.internallyFinite.shiftSourceInverse, h.bounded.shiftSourceInverse⟩

/-- Slicewise Euler-admissibility is preserved by shifting the source. -/
theorem IsSlicewiseEulerAdmissible.shiftSource (h : IsSlicewiseEulerAdmissible.{w} k e X Y) :
    IsSlicewiseEulerAdmissible.{w} k e (e.functor.obj X) Y :=
  ⟨fun j ↦ (h.isEulerAdmissible (j - 1)).congr fun n ↦
    (gradedExtShiftSourceEquiv k e X Y n j).symm⟩

/-- Slicewise Euler-admissibility is preserved by the inverse shift of the source. -/
theorem IsSlicewiseEulerAdmissible.shiftSourceInverse
    (h : IsSlicewiseEulerAdmissible.{w} k e X Y) :
    IsSlicewiseEulerAdmissible.{w} k e (e.inverse.obj X) Y :=
  ⟨fun j ↦ (h.isEulerAdmissible (j + 1)).congr fun n ↦
    (gradedExtShiftSourceInverseEquiv k e X Y n j).symm⟩

/-- Shifting the source multiplies the graded `Ext` dimension in one cohomological degree by
`q⁻¹`. -/
theorem gradedExtDimension_shiftSource {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    gradedExtDimension k e h.gradedExtShiftSource = T (-1) * gradedExtDimension k e h := by
  simp only [gradedExtDimension_eq_targetShiftGradedDimension,
    ← targetShiftGradedDimension_reindex_add h (-1)]
  exact (targetShiftGradedDimension_equiv (h.reindex_add (-1)) fun j =>
    (gradedExtShiftSourceEquiv k e X Y n j).symm).symm

/-- Shifting the source multiplies every truncation of the q-Euler sum by `q⁻¹`. -/
private theorem truncatedGradedExtEuler_shiftSource
    (h : IsGradedExtInternallyFinite.{w} k e X Y) (N : ℕ) :
    truncatedGradedExtEuler k e h.shiftSource N = T (-1) * truncatedGradedExtEuler k e h N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [truncatedGradedExtEuler_succ, truncatedGradedExtEuler_succ, ih, mul_add,
        gradedExtDimension_shiftSource (h.finiteLaurentSupport N), mul_smul_comm]

/-- **`χ_q(X{1}, Y) = q⁻¹ · χ_q(X, Y)`**: the q-Euler characteristic is q-antilinear in its first
argument. -/
theorem gradedExtEuler_shiftSource (h : IsGradedEulerAdmissible.{w} k e X Y) :
    gradedExtEuler k e h.shiftSource = T (-1) * gradedExtEuler k e h := by
  obtain ⟨N, hN⟩ := h.bounded.exists_bound
  rw [gradedExtEuler_eq k e h hN, gradedExtEuler_eq k e h.shiftSource hN.shiftSource]
  exact truncatedGradedExtEuler_shiftSource h.internallyFinite N

/-- **`χ_q(X{-1}, Y) = q · χ_q(X, Y)`**: the inverse shift of the first argument. -/
theorem gradedExtEuler_shiftSourceInverse (h : IsGradedEulerAdmissible.{w} k e X Y) :
    gradedExtEuler k e h.shiftSourceInverse = T 1 * gradedExtEuler k e h := by
  have hcounit : gradedExtEuler k e h = gradedExtEuler k e h.shiftSourceInverse.shiftSource :=
    gradedExtEuler_of_iso k h h.shiftSourceInverse.shiftSource (e.counitIso.app X).symm
      (Iso.refl Y)
  rw [hcounit, gradedExtEuler_shiftSource h.shiftSourceInverse, ← mul_assoc, ← T_add]
  simp

/-! ### The reindexed source-shift form of the graded `Ext` dimension -/

/-- Finite Laurent support of the bigraded `Ext` groups in one cohomological degree gives finite
Laurent support of the family `j ↦ Extⁿ(X{j}, Y)` of `Ext` groups out of the shifted sources. -/
theorem HasFiniteLaurentSupport.extPowSource {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    HasFiniteLaurentSupport k (fun j : ℤ => Ext.{w} ((e ^ j).functor.obj X) Y n) :=
  h.reindex_neg.of_equiv fun j => (nonempty_linearEquiv_ext_pow_gradedExt k e X Y n j).some.symm

/-- **The reindexed source-shift form of the graded `Ext` dimension**:
`qdim Extⁿ(X, Y) = ∑ j, qʲ dim_k Extⁿ(X{j}, Y)`.  The graded `Ext` dimension, defined in the
target-shift convention `∑ j, q⁻ʲ dim_k Extⁿ(X, Y{j})`, is the graded dimension of the family of
`Ext` groups out of the shifted sources. -/
theorem gradedExtDimension_eq_gradedDimension_extPowSource {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) :
    gradedExtDimension k e h =
      gradedDimension k (fun j : ℤ => Ext.{w} ((e ^ j).functor.obj X) Y n) h.extPowSource := by
  rw [gradedExtDimension_eq_targetShiftGradedDimension, ← gradedDimension_reindex_neg h]
  exact gradedDimension_equiv h.reindex_neg fun j =>
    (nonempty_linearEquiv_ext_pow_gradedExt k e X Y n j).some.symm

/-- The coefficient of `qʲ` in the graded `Ext` dimension is `dim_k Extⁿ(X{j}, Y)`. -/
theorem coeff_gradedExtDimension_eq_finrank_ext_pow {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} e X Y n)) (j : ℤ) :
    (gradedExtDimension k e h).coeff j =
      Module.finrank k (Ext.{w} ((e ^ j).functor.obj X) Y n) := by
  rw [gradedExtDimension_eq_gradedDimension_extPowSource, coeff_gradedDimension]

end FieldSource

section GradedModules

universe uk uA

section CommRing

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [HasExt.{w} (GradedModuleCat.{v} 𝒜)]

/-- Bigraded `Ext` in internal degree `j` is a subsingleton if and only if ordinary `Ext` into the
explicit internal shift `Y{j}` is a subsingleton. -/
theorem GradedModuleCat.subsingleton_gradedExt_iff_subsingleton_ext_shiftObj
    {X Y : GradedModuleCat.{v} 𝒜} {n : ℕ} {j : ℤ} :
    Subsingleton (GradedExt.{w} (GradedModuleCat.shift 𝒜) X Y n j) ↔
      Subsingleton (Ext.{w} X (Y.shiftObj j) n) :=
  (extAddEquivOfIso (Iso.refl X)
    ((GradedModuleCat.shiftPowIso 𝒜 j).app Y) n).toEquiv.subsingleton_congr

/-- **Bigraded `Ext` in cohomological degree zero is graded Hom into the internal shift**:
`Ext⁰(X, Y{j}) ≃ₗ[k] Hom(X, Y{j})`, for the explicit shift `Y{j}`. -/
noncomputable def GradedModuleCat.gradedExtZeroEquivHom (X Y : GradedModuleCat.{v} 𝒜) (j : ℤ) :
    GradedExt.{w} (GradedModuleCat.shift 𝒜) X Y 0 j ≃ₗ[k] (X ⟶ Y.shiftObj j) :=
  (Ext.linearEquiv₀ (R := k)).trans (GradedModuleCat.homShiftPowEquiv 𝒜 X Y j)

/-- The identification of degree-zero bigraded `Ext` with graded Hom reads a class as a map and
composes it with the comparison of the `j`-th power of the shift with the shift by `j`. -/
@[simp]
theorem GradedModuleCat.gradedExtZeroEquivHom_apply (X Y : GradedModuleCat.{v} 𝒜) (j : ℤ)
    (x : GradedExt.{w} (GradedModuleCat.shift 𝒜) X Y 0 j) :
    GradedModuleCat.gradedExtZeroEquivHom X Y j x =
      Ext.linearEquiv₀ (R := k) x ≫ (GradedModuleCat.shiftPowIso 𝒜 j).hom.app Y := by
  rw [GradedModuleCat.gradedExtZeroEquivHom, LinearEquiv.trans_apply,
    GradedModuleCat.homShiftPowEquiv_apply]

/-- The class of a graded map into the internal shift `Y{j}` is the class of its composite with the
comparison of the shift by `j` with the `j`-th power of the shift. -/
@[simp]
theorem GradedModuleCat.gradedExtZeroEquivHom_symm_apply (X Y : GradedModuleCat.{v} 𝒜) (j : ℤ)
    (f : X ⟶ Y.shiftObj j) :
    (GradedModuleCat.gradedExtZeroEquivHom.{w} X Y j).symm f =
      Ext.mk₀ (f ≫ (GradedModuleCat.shiftPowIso 𝒜 j).inv.app Y) := by
  rw [GradedModuleCat.gradedExtZeroEquivHom, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    GradedModuleCat.homShiftPowEquiv_symm_apply, Ext.linearEquiv₀_symm_apply]

/-- If `X` is generated in degree `d` and `Y` is concentrated in degree zero, then `Ext⁰(X, Y{j})`
vanishes for `j ≠ d`. -/
theorem GradedModuleCat.subsingleton_gradedExt_zero_of_isGeneratedInDegree
    {X Y : GradedModuleCat.{v} 𝒜} {d j : ℤ} (hX : X.grading.IsGeneratedInDegree A d)
    (hY : ∀ p, p ≠ 0 → Y.grading.piece p = ⊥) (hj : j ≠ d) :
    Subsingleton (GradedExt.{w} (GradedModuleCat.shift 𝒜) X Y 0 j) :=
  have := GradedModuleCat.subsingleton_hom_shiftObj_of_isGeneratedInDegree hX hY hj
  (GradedModuleCat.gradedExtZeroEquivHom X Y j).injective.subsingleton

/-- Any integer internal shift of a source preserves a uniform cohomological bound on its
graded Ext groups. -/
theorem IsGradedExtBoundedBy.shiftObj {X Y : GradedModuleCat.{v} 𝒜} {N : ℕ}
    (h : IsGradedExtBoundedBy.{w} (GradedModuleCat.shift 𝒜) X Y N) (d : ℤ) :
    IsGradedExtBoundedBy.{w} (GradedModuleCat.shift 𝒜) (X.shiftObj d) Y N :=
  X.shiftObj_induction (fun M ↦ IsGradedExtBoundedBy.{w} (GradedModuleCat.shift 𝒜) M Y N)
    (fun _ _ hM i ↦ hM.of_iso i (Iso.refl Y))
    (fun _ hM ↦ hM.shiftSource) (fun _ hM ↦ hM.shiftSourceInverse) h d

/-- An arbitrary internal shift of the target preserves a fixed cohomological bound. -/
theorem IsGradedExtBoundedBy.shiftObjTarget {X Y : GradedModuleCat.{v} 𝒜} {N : ℕ}
    (h : IsGradedExtBoundedBy.{w} (GradedModuleCat.shift 𝒜) X Y N) (d : ℤ) :
    IsGradedExtBoundedBy.{w} (GradedModuleCat.shift 𝒜) X (Y.shiftObj d) N :=
  Y.shiftObj_induction (fun M ↦ IsGradedExtBoundedBy.{w} (GradedModuleCat.shift 𝒜) X M N)
    (fun _ _ hM j ↦ hM.of_iso (Iso.refl X) j)
    (fun _ hM ↦ hM.shiftTarget) (fun _ hM ↦ hM.shiftTargetInverse) h d

end CommRing

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [HasExt.{w} (GradedModuleCat.{v} 𝒜)]

/-- Any integer internal shift of an Euler-admissible source remains Euler-admissible.
No boundedness or positivity hypothesis on the algebra grading is needed. -/
theorem IsGradedEulerAdmissible.shiftObj {X Y : GradedModuleCat.{v} 𝒜}
    (h : IsGradedEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X Y) (d : ℤ) :
    IsGradedEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) (X.shiftObj d) Y :=
  X.shiftObj_induction (fun M ↦ IsGradedEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) M Y)
    (fun _ _ hM i ↦ hM.of_iso k i (Iso.refl Y))
    (fun _ hM ↦ hM.shiftSource) (fun _ hM ↦ hM.shiftSourceInverse) h d

/-- Any integer internal shift of the target of an Euler-admissible pair remains
Euler-admissible. This is the target counterpart of
`TauCeti.IsGradedEulerAdmissible.shiftObj`. -/
theorem IsGradedEulerAdmissible.shiftObjTarget {X Y : GradedModuleCat.{v} 𝒜}
    (h : IsGradedEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X Y) (d : ℤ) :
    IsGradedEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X (Y.shiftObj d) :=
  Y.shiftObj_induction (fun M ↦ IsGradedEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X M)
    (fun _ _ hM j ↦ hM.of_iso k (Iso.refl X) j)
    (fun _ hM ↦ hM.shiftTarget) (fun _ hM ↦ hM.shiftTargetInverse) h d

/-- Any integer internal shift of a slicewise Euler-admissible source remains slicewise
Euler-admissible. -/
theorem IsSlicewiseEulerAdmissible.shiftObj {X Y : GradedModuleCat.{v} 𝒜}
    (h : IsSlicewiseEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X Y) (d : ℤ) :
    IsSlicewiseEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) (X.shiftObj d) Y :=
  X.shiftObj_induction (fun M ↦ IsSlicewiseEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) M Y)
    (fun _ _ hM i ↦ hM.of_iso i (Iso.refl Y))
    (fun _ hM ↦ hM.shiftSource) (fun _ hM ↦ hM.shiftSourceInverse) h d

/-- Any integer internal shift of the target of a slicewise Euler-admissible pair remains
slicewise Euler-admissible. This is the target counterpart of
`TauCeti.IsSlicewiseEulerAdmissible.shiftObj`. -/
theorem IsSlicewiseEulerAdmissible.shiftObjTarget {X Y : GradedModuleCat.{v} 𝒜}
    (h : IsSlicewiseEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X Y) (d : ℤ) :
    IsSlicewiseEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X (Y.shiftObj d) :=
  Y.shiftObj_induction (fun M ↦ IsSlicewiseEulerAdmissible.{w} k (GradedModuleCat.shift 𝒜) X M)
    (fun _ _ hM j ↦ hM.of_iso (Iso.refl X) j)
    (fun _ hM ↦ hM.shiftTarget) (fun _ hM ↦ hM.shiftTargetInverse) h d

/-- For graded modules, finite Laurent support of the bigraded `Ext` groups in one cohomological
degree gives finite Laurent support of `j ↦ Extⁿ(X{j}, Y)` for the explicit internal shifts
`X{j}`. -/
theorem HasFiniteLaurentSupport.extShiftObjSource {X Y : GradedModuleCat.{v} 𝒜} {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} (GradedModuleCat.shift 𝒜) X Y n)) :
    HasFiniteLaurentSupport k (fun j : ℤ => Ext.{w} (X.shiftObj j) Y n) :=
  h.extPowSource.of_equiv fun j =>
    extLinearEquivOfIso k ((GradedModuleCat.shiftPowIso 𝒜 j).app X) (Iso.refl Y) n

/-- **The reindexed source-shift form for graded modules**:
`qdim Extⁿ(X, Y) = ∑ j, qʲ dim_k Extⁿ(X{j}, Y)`, with the explicit internal shifts `X{j}`. -/
theorem gradedExtDimension_eq_gradedDimension_extShiftObjSource
    {X Y : GradedModuleCat.{v} 𝒜} {n : ℕ}
    (h : HasFiniteLaurentSupport k (GradedExt.{w} (GradedModuleCat.shift 𝒜) X Y n)) :
    gradedExtDimension k (GradedModuleCat.shift 𝒜) h =
      gradedDimension k (fun j : ℤ => Ext.{w} (X.shiftObj j) Y n) h.extShiftObjSource := by
  rw [gradedExtDimension_eq_gradedDimension_extPowSource]
  exact gradedDimension_equiv h.extPowSource fun j =>
    extLinearEquivOfIso k ((GradedModuleCat.shiftPowIso 𝒜 j).app X) (Iso.refl Y) n

end GradedModules

end TauCeti

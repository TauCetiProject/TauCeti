/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.Reflection
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Reflections in the orthogonal group of a quadratic form

This file constructs the reflections in vectors of invertible norm for a quadratic form
`Q : QuadraticForm R M` and proves their group-theoretic, functorial, and transitivity properties
inside `TauCeti.QuadraticMap.orthogonalGroup Q`.

The reflection in a vector `v` of invertible norm fixes the kernel of `polar Q v` (the hyperplane
`v ^ ⊥` when `2` is invertible). Reflections are the generators into which the Cartan-Dieudonné
theorem `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq` factors an orthogonal
automorphism, and the images of the generating vectors of the Pin group under twisted conjugation.
The reflections defined using an invertible norm hold over an arbitrary commutative ring. The
coefficient-spelling lemmas assume a field, and the second spelling also requires `2 ≠ 0`. The
equal-norm dichotomy and Witt transitivity assume a field in which `2` is nonzero. The
characteristic restriction is not incidental: in characteristic two `polar Q v v = 2 • Q v`
vanishes, so `v` lies in the kernel of `polar Q v`, `reflection Q v` fixes `v`, and it is not a
reflection in a complement of `v`. Over a field it is a transvection when `polar Q v ≠ 0` and the
identity when `polar Q v = 0`; over a general ring it can be the identity in other cases too.

As a closing application, on a nonzero finite-dimensional space over a field of characteristic not
two, a nondegenerate form has a vector of nonzero norm whose reflection has determinant `-1`, so
the determinant hits `±1` and `SO(Q)` has index two in `O(Q)`.

## Main definitions

* `TauCeti.QuadraticMap.reflection Q v`: the reflection in a vector `v` with `Q v` invertible, built
  from Mathlib's `Module.reflection`; it is the reflection in the hyperplane `v ^ ⊥` when `2` is
  invertible.
* `TauCeti.QuadraticMap.reflectionOrthogonal Q v`: the same reflection bundled as an element of
  `orthogonalGroup Q`, so that statements about products of reflections and about the ranges of the
  Pin and Spin actions can name it. `TauCeti.QuadraticMap.reflectionOrthogonal_mul_self` and
  `TauCeti.QuadraticMap.reflectionOrthogonal_inv` are its group-level involution facts.
* `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero Q v hv`: over a field, the same reflection
  for a vector with `hv : Q v ≠ 0`, for statements quantifying over vectors of nonzero norm, with
  its formula, its fixed vectors, its involution facts
  `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_mul_self` and
  `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_inv`, and its compatibility with restriction
  to a submodule.
* `QuadraticMap.reflectionTransport`: a specified transport between equal nonzero norm vectors,
  with its one-reflection and two-reflection characteristic equations. No nondegeneracy or
  finite-dimensionality is needed.

## Main results

* `TauCeti.QuadraticMap.reflection_mem_orthogonalGroup`: the reflection in a vector of invertible
  norm is orthogonal; `TauCeti.QuadraticMap.reflection_mul_self` says it is an involution, and
  `TauCeti.QuadraticMap.reflection_apply_of_isOrtho` that it fixes every vector orthogonal to `v`,
  `TauCeti.QuadraticMap.reflection_smul_eq` that rescaling by a scalar keeping the norm invertible
  does not change it, and `TauCeti.QuadraticMap.det_reflection` computes its determinant on a
  finite free module. In characteristic two it is the transvection
  `y ↦ y + (polar Q v y / Q v) • v` (`TauCeti.QuadraticMap.reflection_apply_of_charTwo`,
  `TauCeti.QuadraticMap.reflectionOrthogonal_apply_of_charTwo`).
  These are the factors in the Cartan-Dieudonné theorem
  `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq` (a field of characteristic not
  two, a nondegenerate form, finite dimension; none of that is assumed here), and the image of the
  Pin group's generating vectors under twisted conjugation.
* `TauCeti.QuadraticMap.reflection_map` and
  `TauCeti.QuadraticMap.orthogonalGroupCongr_reflectionOrthogonal`: an isometric equivalence `e`
  carries the reflection in `v` to the reflection in `e v`; inside `O(Q)` this is the conjugation
  law `g τ_v g⁻¹ = τ_{g v}`, `TauCeti.QuadraticMap.mul_reflectionOrthogonal_mul_inv`
  (`TauCeti.QuadraticMap.mul_reflection_mul_inv` for linear equivalences), and it gives the
  commutator `⁅τ_v, g⁆ = τ_v τ_{g v}`, `TauCeti.QuadraticMap.commutatorElement_reflection`.
* `QuadraticForm.polar_div_eq_two_mul_polar_div_polar`: over a field with `2 ≠ 0`, the
  reflection coefficient `polar Q v x / Q v` equals `2 * polar Q v x / polar Q v v`, so the two
  spellings of the reflection in the literature
  (`TauCeti.QuadraticMap.reflection_apply_eq_sub_div` and
  `TauCeti.QuadraticMap.reflection_apply_eq_sub_two_mul_div`) are the same map.
* `QuadraticForm.mixedReflectionFormula_apply_self`: the incorrect mixed convention with
  coefficient `2 * polar Q v v / Q v` sends `v` to `-3 • v`.
* `QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq`: **Witt transitivity**, the orthogonal
  group acts transitively on the vectors of a fixed nonzero value, by reflecting in `x - y` or in
  `x + y`.
* `TauCeti.QuadraticMap.exists_orthogonalGroup_smul_eq_of_anisotropic`: over any field, the
  orthogonal group of an anisotropic form acts transitively on each level set, by reflecting in
  `x - y`.
* `TauCeti.QuadraticMap.range_orthogonalDet` and
  `TauCeti.QuadraticMap.index_specialOrthogonalWithin`: for a nondegenerate form on a nonzero
  finite-dimensional space over a field of characteristic not two, the determinant takes exactly the
  values `±1`, so `SO(Q)` has index two in `O(Q)`; on the zero space the two coincide
  (`QuadraticMap.specialOrthogonalWithin_eq_top`).

## Implementation notes

The reflections divide by `Q v`, so they are stated for a quadratic form `Q : QuadraticForm R M`
(valued in `R`) rather than a general `QuadraticMap R M N`. The `ReflectionField` section divides
by `Q v` over a field; its second coefficient spelling also assumes `2 ≠ 0`. The Cartan--Dieudonné
dichotomy and `reflectionTransport` assume a field, a nonzero common quadratic value, and `2 ≠ 0`.
The determinant range and index-two results assume a nondegenerate form on a nonzero
finite-dimensional space over a field in which `2 ≠ 0`.

## References

* J.-P. Serre, *A Course in Arithmetic* (1973), Chapter IV.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2.
* E. Artin, *Geometric Algebra* (1957), Chapter III.
-/

public section

open QuadraticMap

universe u v

namespace TauCeti

namespace QuadraticMap

section Reflection

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]

/-- The linear functional `y ↦ polar Q v y / Q v`, whose kernel the reflection in `v` fixes. It is
normalized so that it takes the value `2` at `v`, which is Mathlib's convention for
`Module.reflection`. -/
private def reflectionDual : Module.Dual R M := ⅟(Q v) • Q.polarBilin v

private theorem reflectionDual_apply (y : M) :
    reflectionDual Q v y = ⅟(Q v) * polar Q v y := by
  simp [reflectionDual]

private theorem reflectionDual_apply_self : reflectionDual Q v v = 2 := by
  rw [reflectionDual_apply, polar_self, two_nsmul, ← two_mul, ← mul_assoc, mul_right_comm,
    invOf_mul_self, one_mul]

/-- The reflection in a vector `v` of invertible norm: `y ↦ y - (polar Q v y / Q v) • v`. This is
Mathlib's `Module.reflection` for the functional `y ↦ polar Q v y / Q v`. When `2` is invertible it
is the reflection in the hyperplane `v ^ ⊥`. In characteristic two `v` lies in the kernel of
`polar Q v` and the map fixes `v`; over a field it is then a transvection, or the identity when
`polar Q v = 0`. -/
noncomputable def reflection : M ≃ₗ[R] M :=
  Module.reflection (reflectionDual_apply_self Q v)

theorem reflection_apply (y : M) :
    reflection Q v y = y - (⅟(Q v) * polar Q v y) • v := by
  rw [reflection, Module.reflection_apply, reflectionDual_apply]

/-- In characteristic two the reflection in `v` is the transvection
`y ↦ y + (polar Q v y / Q v) • v`. -/
theorem reflection_apply_of_charTwo [CharP R 2] (y : M) :
    reflection Q v y = y + (⅟(Q v) * polar Q v y) • v := by
  rw [reflection_apply, sub_eq_add_neg, ← neg_smul, CharTwo.neg_eq]

/-- Rescaling a vector of invertible norm by a scalar that keeps the norm invertible does not
change its quadratic reflection. -/
@[simp]
theorem reflection_smul_eq (a : R) [Invertible (Q (a • v))] :
    reflection Q (a • v) = reflection Q v := by
  have hcoeff : ⅟(Q (a • v)) * a * a = ⅟(Q v) := by
    rw [← mul_right_inj_of_invertible (c := Q v)]
    calc
      Q v * (⅟(Q (a • v)) * a * a) = ⅟(Q (a • v)) * (a * a * Q v) := by ring
      _ = ⅟(Q (a • v)) * Q (a • v) := by
        congr 1
        exact (QuadraticMap.map_smul Q a v).symm
      _ = 1 := invOf_mul_self _
      _ = Q v * ⅟(Q v) := (mul_invOf_self _).symm
  ext m
  rw [reflection_apply, reflection_apply, polar_smul_left]
  simp only [smul_eq_mul, smul_smul]
  congr 2
  calc
    ⅟(Q (a • v)) * (a * polar Q v m) * a =
        (⅟(Q (a • v)) * a * a) * polar Q v m := by ring
    _ = ⅟(Q v) * polar Q v m := by rw [hcoeff]

@[simp]
theorem reflection_apply_self : reflection Q v v = -v :=
  Module.reflection_apply_self _

/-- The reflection in `v` fixes the kernel of `polar Q v`. -/
theorem reflection_apply_of_polar_eq_zero {y : M} (hy : polar Q v y = 0) :
    reflection Q v y = y := by
  rw [reflection_apply, hy, mul_zero, zero_smul, sub_zero]

/-- The reflection in `v` fixes every vector orthogonal to `v`. When `2` is invertible, together
with `reflection_apply_self` this says it is the reflection in the hyperplane `v ^ ⊥`. -/
theorem reflection_apply_of_isOrtho {y : M} (hy : Q.IsOrtho v y) : reflection Q v y = y :=
  reflection_apply_of_polar_eq_zero Q v hy.polar_eq_zero

/-- A reflection is an involution, so it has order dividing two in the orthogonal group. -/
theorem reflection_mul_self : reflection Q v * reflection Q v = 1 :=
  LinearEquiv.ext fun y => Module.involutive_reflection _ y

/-- A reflection is its own inverse. -/
@[simp]
theorem reflection_inv : (reflection Q v)⁻¹ = reflection Q v :=
  Module.reflection_inv _

/-- A reflection is its own inverse, as a linear equivalence. -/
@[simp]
theorem reflection_symm : (reflection Q v).symm = reflection Q v :=
  Module.reflection_symm _

/-- The determinant of a reflection is `-1` on a finite free module. -/
@[simp]
theorem det_reflection [Module.Free R M] [Module.Finite R M] :
    LinearEquiv.det (reflection Q v) = (-1 : Rˣ) := by
  exact Module.det_reflection (reflectionDual_apply_self Q v)

/-- **Reflections are orthogonal.** These are the generators a Cartan-Dieudonné theorem writes an
orthogonal automorphism as a product of, over a field of characteristic not two, for a nondegenerate
form, in finite dimension; none of that is assumed here. In characteristic two `polar Q v v` is
`2 • Q v = 0`, so `v` lies in the kernel of `polar Q v` and `reflection Q v` fixes `v` (over a
field it is a transvection or the identity), which is why that theorem excludes characteristic
two. They are also the image of the
generating vectors of the Pin group under twisted conjugation. -/
theorem reflection_mem_orthogonalGroup : reflection Q v ∈ orthogonalGroup Q := by
  rw [mem_orthogonalGroup_iff]
  intro y
  rw [reflection_apply]
  refine apply_sub_smul_of_polar_eq_smul ?_
  rw [QuadraticMap.polar_comm ⇑Q y v, smul_eq_mul, mul_right_comm, invOf_mul_self, one_mul]

/-- The reflection in a vector of invertible norm, as an element of the orthogonal group.

`reflection_mem_orthogonalGroup` gives the membership; this bundles it, so that statements about
reflections inside `orthogonalGroup Q` — products of reflections, membership in the range of the
Pin and Spin actions, generation results — can name the group element instead of repeating the
anonymous constructor. -/
noncomputable def reflectionOrthogonal : orthogonalGroup Q :=
  ⟨reflection Q v, reflection_mem_orthogonalGroup Q v⟩

@[simp]
theorem coe_reflectionOrthogonal :
    (reflectionOrthogonal Q v : M ≃ₗ[R] M) = reflection Q v := by
  simp only [reflectionOrthogonal]

/-- In characteristic two the bundled reflection in `v` is the transvection
`y ↦ y + (polar Q v y / Q v) • v`. -/
theorem reflectionOrthogonal_apply_of_charTwo [CharP R 2] (y : M) :
    (reflectionOrthogonal Q v : M ≃ₗ[R] M) y = y + (⅟(Q v) * polar Q v y) • v := by
  rw [coe_reflectionOrthogonal, reflection_apply_of_charTwo]

/-- Rescaling the defining vector by a scalar that keeps its norm invertible does not change the
bundled orthogonal reflection. -/
@[simp]
theorem reflectionOrthogonal_smul_eq (a : R) [Invertible (Q (a • v))] :
    reflectionOrthogonal Q (a • v) = reflectionOrthogonal Q v := by
  apply Subtype.ext
  simp only [coe_reflectionOrthogonal]
  exact reflection_smul_eq Q v a

/-- The bundled reflection is an involution, so it has order dividing two in the orthogonal
group. -/
@[simp]
theorem reflectionOrthogonal_mul_self :
    reflectionOrthogonal Q v * reflectionOrthogonal Q v = 1 :=
  Subtype.ext <| by
    simp only [Subgroup.coe_mul, coe_reflectionOrthogonal, Subgroup.coe_one, reflection_mul_self]

/-- The bundled reflection is its own inverse in the orthogonal group. -/
@[simp]
theorem reflectionOrthogonal_inv :
    (reflectionOrthogonal Q v)⁻¹ = reflectionOrthogonal Q v :=
  inv_eq_of_mul_eq_one_left (reflectionOrthogonal_mul_self Q v)

end Reflection

end QuadraticMap

end TauCeti

namespace QuadraticMap

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]

open TauCeti.QuadraticMap (reflectionOrthogonal coe_reflectionOrthogonal det_reflection)

/-- The orthogonal determinant of a reflection is minus one. -/
theorem orthogonalDet_reflectionOrthogonal [Module.Free R M]
    [Module.Finite R M] :
    orthogonalDet Q (reflectionOrthogonal Q v) = (-1 : Rˣ) := by
  rw [orthogonalDet_apply, coe_reflectionOrthogonal, det_reflection]

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section ReflectionMap

variable {R : Type u} {M : Type v} {M₁ : Type*} {M₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}

/-- An isometric equivalence `e` carries the reflection in `v` to the reflection in `e v`:
`τ_{e v} = e ∘ τ_v ∘ e⁻¹`. This is the quadratic-form analogue of Mathlib's
`Submodule.reflection_map_apply` in `Mathlib.Analysis.InnerProductSpace.Projection.Reflection`. -/
theorem reflection_map_apply (e : Q₁.IsometryEquiv Q₂) (v : M₁) [Invertible (Q₁ v)]
    [Invertible (Q₂ (e v))] (x : M₂) :
    reflection Q₂ (e v) x = e (reflection Q₁ v (e.symm x)) := by
  have hinv : ⅟(Q₂ (e v)) = ⅟(Q₁ v) := Invertible.congr _ _ (e.map_app v)
  have hpolar : polar Q₂ (e v) x = polar Q₁ v (e.symm x) := by
    rw [← e.apply_symm_apply x]
    simpa using e.toIsometry.polar_apply v (e.symm x)
  rw [reflection_apply, reflection_apply, map_sub, map_smul, e.apply_symm_apply, hinv, hpolar]

/-- An isometric equivalence `e` carries the reflection in `v` to the reflection in `e v`, as linear
equivalences: `τ_{e v} = e ∘ τ_v ∘ e⁻¹`. -/
theorem reflection_map (e : Q₁.IsometryEquiv Q₂) (v : M₁) [Invertible (Q₁ v)]
    [Invertible (Q₂ (e v))] :
    reflection Q₂ (e v) = e.toLinearEquiv.symm.trans ((reflection Q₁ v).trans e.toLinearEquiv) :=
  LinearEquiv.ext (reflection_map_apply e v)

/-- Transporting orthogonal groups along an isometric equivalence `e` carries the reflection in `v`
to the reflection in `e v`. -/
theorem orthogonalGroupCongr_reflectionOrthogonal (e : Q₁.IsometryEquiv Q₂) (v : M₁)
    [Invertible (Q₁ v)] [Invertible (Q₂ (e v))] :
    e.orthogonalGroupCongr (reflectionOrthogonal Q₁ v) = reflectionOrthogonal Q₂ (e v) :=
  Subtype.ext <| LinearEquiv.ext fun x => by
    simp [reflection_map_apply]

/-- **The conjugation law for reflections**: `g τ_v g⁻¹ = τ_{g v}` for `g ∈ O(Q)`. So every
conjugate of `τ_v` in `O(Q)` is the reflection in a vector of the `O(Q)`-orbit of `v`, in particular
in a vector with the same value of `Q`. -/
theorem mul_reflectionOrthogonal_mul_inv (Q : QuadraticForm R M) (g : orthogonalGroup Q) (v : M)
    [Invertible (Q v)] [Invertible (Q ((g : M ≃ₗ[R] M) v))] :
    g * reflectionOrthogonal Q v * g⁻¹ = reflectionOrthogonal Q ((g : M ≃ₗ[R] M) v) := by
  refine Subtype.ext <| LinearEquiv.ext fun x => ?_
  let e := orthogonalGroupEquivIsometryEquiv Q g
  have hv : e v = (g : M ≃ₗ[R] M) v := congrFun (coe_orthogonalGroupEquivIsometryEquiv Q g) v
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_reflectionOrthogonal,
    mul_apply_eq_comp, LinearEquiv.coe_inv]
  -- Generalize over the `Invertible` instance so that `g v` can be rewritten to `e v` under it.
  revert ‹Invertible (Q ((g : M ≃ₗ[R] M) v))›
  rw [← hv]
  intro _
  rw [reflection_map_apply e v x, ← QuadraticMap.IsometryEquiv.coe_toLinearEquiv e.symm,
    ← QuadraticMap.IsometryEquiv.coe_symm_toLinearEquiv,
    _root_.QuadraticMap.toLinearEquiv_orthogonalGroupEquivIsometryEquiv,
    coe_orthogonalGroupEquivIsometryEquiv]

/-- **The conjugation law for reflections**, for a linear equivalence `g` in `O(Q)`:
`g τ_v g⁻¹ = τ_{g v}`. This is `mul_reflectionOrthogonal_mul_inv` without the bundling in
`orthogonalGroup Q`. -/
theorem mul_reflection_mul_inv {Q : QuadraticForm R M} {g : M ≃ₗ[R] M}
    (hg : g ∈ orthogonalGroup Q) (v : M) [Invertible (Q v)] [Invertible (Q (g v))] :
    g * reflection Q v * g⁻¹ = reflection Q (g v) := by
  simpa using congrArg Subtype.val (mul_reflectionOrthogonal_mul_inv Q ⟨g, hg⟩ v)

open scoped commutatorElement in
/-- For `g` in `O(Q)`, the commutator of the reflection in `v` with `g` is the product of the
reflections in `v` and in `g v`: `⁅τ_v, g⁆ = τ_v τ_{g v}`, by the conjugation law
`mul_reflection_mul_inv`. -/
theorem commutatorElement_reflection {Q : QuadraticForm R M} {g : M ≃ₗ[R] M}
    (hg : g ∈ orthogonalGroup Q) (v : M) [Invertible (Q v)] [Invertible (Q (g v))] :
    ⁅reflection Q v, g⁆ = reflection Q v * reflection Q (g v) := by
  rw [← mul_reflection_mul_inv hg v, commutatorElement_def, reflection_inv]
  simp only [mul_assoc]

end ReflectionMap

section ReflectionField

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

/-- Over a field, the reflection in `v` is `x ↦ x - (polar Q v x / Q v) • v`. -/
theorem reflection_apply_eq_sub_div (v : V) [Invertible (Q v)] (x : V) :
    reflection Q v x = x - (polar Q v x / Q v) • v := by
  rw [reflection_apply, invOf_eq_inv, div_eq_inv_mul]

/-- Over a field, the reflection in a vector `v` of nonzero norm, as an element of
`orthogonalGroup Q`: this is `reflectionOrthogonal Q v` with the `Invertible (Q v)` instance built
from `hv`, for statements that quantify over the vectors of nonzero norm. -/
noncomputable def reflectionOrthogonalOfNeZero (v : V) (hv : Q v ≠ 0) : orthogonalGroup Q :=
  letI := invertibleOfNonzero hv
  reflectionOrthogonal Q v

/-- `reflectionOrthogonalOfNeZero` agrees with `reflectionOrthogonal` for any `Invertible (Q v)`
instance. -/
theorem reflectionOrthogonalOfNeZero_eq (v : V) (hv : Q v ≠ 0) [Invertible (Q v)] :
    reflectionOrthogonalOfNeZero Q v hv = reflectionOrthogonal Q v := by
  rw [reflectionOrthogonalOfNeZero, Subsingleton.elim (invertibleOfNonzero hv) ‹_›]

/-- The reflection in a vector `v` of nonzero norm is `x ↦ x - ((Q v)⁻¹ * polar Q v x) • v`. -/
theorem reflectionOrthogonalOfNeZero_apply (v : V) (hv : Q v ≠ 0) (x : V) :
    (reflectionOrthogonalOfNeZero Q v hv : V ≃ₗ[K] V) x = x - ((Q v)⁻¹ * polar Q v x) • v := by
  let _ := invertibleOfNonzero hv
  rw [reflectionOrthogonalOfNeZero_eq, coe_reflectionOrthogonal, reflection_apply, invOf_eq_inv]

/-- The reflection in `v` fixes every vector in the kernel of `polar Q v`. -/
theorem reflectionOrthogonalOfNeZero_apply_of_polar_eq_zero (v : V) (hv : Q v ≠ 0) {x : V}
    (hx : polar Q v x = 0) : (reflectionOrthogonalOfNeZero Q v hv : V ≃ₗ[K] V) x = x := by
  rw [reflectionOrthogonalOfNeZero_apply, hx, mul_zero, zero_smul, sub_zero]

/-- The reflection in a vector of nonzero norm is an involution. -/
@[simp]
theorem reflectionOrthogonalOfNeZero_mul_self (v : V) (hv : Q v ≠ 0) :
    reflectionOrthogonalOfNeZero Q v hv * reflectionOrthogonalOfNeZero Q v hv = 1 := by
  let _ := invertibleOfNonzero hv
  rw [reflectionOrthogonalOfNeZero_eq, reflectionOrthogonal_mul_self]

/-- The reflection in a vector of nonzero norm is its own inverse in the orthogonal group. -/
@[simp]
theorem reflectionOrthogonalOfNeZero_inv (v : V) (hv : Q v ≠ 0) :
    (reflectionOrthogonalOfNeZero Q v hv)⁻¹ = reflectionOrthogonalOfNeZero Q v hv :=
  inv_eq_of_mul_eq_one_left (reflectionOrthogonalOfNeZero_mul_self Q v hv)

/-- On a submodule `U`, the reflection in a vector `v ∈ U` of the ambient form restricts to the
reflection in `v` of the restricted form `Q.restrict U`. -/
theorem reflectionOrthogonalOfNeZero_restrict_apply (U : Submodule K V) (v : U)
    (hv : Q.restrict U v ≠ 0) (y : U) :
    (reflectionOrthogonalOfNeZero Q v (by rwa [QuadraticMap.restrict_apply] at hv) :
      V ≃ₗ[K] V) y = ((reflectionOrthogonalOfNeZero (Q.restrict U) v hv : U ≃ₗ[K] U) y : V) := by
  simp [reflectionOrthogonalOfNeZero_apply, QuadraticMap.restrict_apply, QuadraticMap.polar]

end ReflectionField

end QuadraticMap

end TauCeti

namespace QuadraticForm

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

/-- **The two spellings of the reflection coefficient agree.** Dividing the un-halved polar form by
`Q v` is the same as dividing twice it by `polar Q v v = 2 • Q v`, the form in which sources whose
bilinear form `b` satisfies `b v v = Q v` write the reflection. No anisotropy is needed, since both
sides vanish when `Q v = 0`. -/
theorem polar_div_eq_two_mul_polar_div_polar [NeZero (2 : K)] (v x : V) :
    polar Q v x / Q v = 2 * polar Q v x / polar Q v v := by
  rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]

/-- **The mixed reflection formula gives the wrong value.** If the factor `2` from the
half-polar convention is combined with Mathlib's un-halved polar form while the denominator is
left as `Q v`, the resulting expression sends `v` to `-3 • v`. -/
theorem mixedReflectionFormula_apply_self (v : V) (hv : Q v ≠ 0) :
    v - (2 * polar Q v v / Q v) • v = (-3 : K) • v := by
  rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  module

/-- When `2 ≠ 0`, the mixed reflection formula does not negate an anisotropic vector, so it
cannot be either of the two valid formulas for the reflection in that vector. -/
theorem mixedReflectionFormula_apply_self_ne [NeZero (2 : K)] (v : V) (hv : Q v ≠ 0) :
    v - (2 * polar Q v v / Q v) • v ≠ -v := by
  rw [mixedReflectionFormula_apply_self Q v hv]
  have hv₀ : v ≠ 0 := fun h ↦ hv (by simp [h])
  have hcoeff : (-3 : K) ≠ -1 := by
    intro h
    apply NeZero.ne (2 : K)
    calc
      (2 : K) = (-1) - (-3) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  simpa only [neg_smul, one_smul] using
    (smul_left_injective K hv₀).ne hcoeff

end QuadraticForm

namespace TauCeti

namespace QuadraticMap

section ReflectionField

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

/-- The reflection in `v` is `x ↦ x - (2 * polar Q v x / polar Q v v) • v`. -/
theorem reflection_apply_eq_sub_two_mul_div [NeZero (2 : K)] (v : V) [Invertible (Q v)]
    (x : V) : reflection Q v x = x - (2 * polar Q v x / polar Q v v) • v := by
  rw [reflection_apply_eq_sub_div, Q.polar_div_eq_two_mul_polar_div_polar]

end ReflectionField

section CartanDieudonneStep

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

/-- If `x` and `y` have the same quadratic value, reflecting `x` in `x - y` carries it to `y`
whenever `x - y` has invertible norm. -/
theorem reflection_sub_apply_eq_of_map_eq (x y : M) (hxy : Q x = Q y)
    [Invertible (Q (x - y))] :
    reflection Q (x - y) x = y := by
  rw [reflection_apply]
  have hpolar : polar Q (x - y) x = Q (x - y) := by
    calc
      _ = (2 : R) * Q x - polar Q y x := by
        rw [polar_sub_left, polar_self]
        ring
      _ = Q (x - y) := by
        conv_rhs =>
          rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, polar_neg_right]
        rw [hxy, QuadraticMap.polar_comm ⇑Q y x]
        ring
  rw [hpolar, invOf_mul_self, one_smul, sub_sub_cancel]

/-- If `x` and `y` have the same quadratic value, reflecting `x` in `x + y` carries it to `-y`
whenever `x + y` has invertible norm. -/
theorem reflection_add_apply_eq_neg_of_map_eq (x y : M) (hxy : Q x = Q y)
    [Invertible (Q (x + y))] :
    reflection Q (x + y) x = -y := by
  have key : ∀ (z : M) (_ : Invertible (Q z)), z = x - -y → reflection Q z x = -y := by
    rintro z _ rfl
    exact reflection_sub_apply_eq_of_map_eq Q x (-y) (hxy.trans (Q.map_neg y).symm)
  exact key _ _ (sub_neg_eq_add x y).symm

section Field

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [NeZero (2 : K)]

/-- If `x` and `y` have the same nonzero quadratic value, at least one of `x - y` and `x + y`
has nonzero, hence invertible, norm. -/
theorem isUnit_sub_or_add_of_map_eq (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    IsUnit (Q (x - y)) ∨ IsUnit (Q (x + y)) := by
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  by_cases hsub : Q (x - y) = 0
  · right
    intro hadd
    have hsum : Q (x - y) + Q (x + y) = 4 * Q y := by
      rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, polar_neg_right,
        QuadraticMap.map_add ⇑Q, hxy]
      ring
    have hzero : (4 : K) * Q y = 0 := by simpa [hsub, hadd] using hsum.symm
    have h4 : (4 : K) ≠ 0 := by
      simpa only [show (4 : K) = 2 * 2 by norm_num] using
        mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))
    exact hy ((mul_eq_zero.mp hzero).resolve_left h4)
  · exact Or.inl hsub

end Field

end CartanDieudonneStep

section Anisotropic

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- **Transitivity on level sets of an anisotropic form**: over any field, the reflection in
`v - v'` carries `v` to `v'` whenever `Q v = Q v'`, so the orthogonal group of an anisotropic form
acts transitively on each level set of `Q`. -/
theorem exists_orthogonalGroup_smul_eq_of_anisotropic (hQ : Q.Anisotropic) {v v' : V}
    (h : Q v = Q v') : ∃ g : orthogonalGroup Q, g • v = v' := by
  by_cases hvv : v = v'
  · exact ⟨1, by rw [one_smul, hvv]⟩
  have hne : Q (v - v') ≠ 0 := fun h0 ↦ hvv (sub_eq_zero.mp (hQ _ h0))
  let _ := invertibleOfNonzero hne
  exact ⟨reflectionOrthogonal Q (v - v'), by
    rw [Subgroup.smul_def, LinearEquiv.smul_def, coe_reflectionOrthogonal,
      reflection_sub_apply_eq_of_map_eq Q v v' h]⟩

end Anisotropic

end QuadraticMap

end TauCeti

namespace QuadraticMap

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [NeZero (2 : K)]

open TauCeti.QuadraticMap (isUnit_sub_or_add_of_map_eq orthogonalGroupEquivIsometryEquiv
  reflectionOrthogonal reflection_add_apply_eq_neg_of_map_eq reflection_sub_apply_eq_of_map_eq
  reflection)

/-- A specified orthogonal transport between vectors of the same nonzero quadratic value.
It is the reflection in `x - y` when that vector is anisotropic; otherwise it is the reflection
in `x + y` followed by the reflection in `y`. In particular it uses at most two reflections,
even when the form is degenerate or the space is infinite-dimensional.

This is the explicit transitivity construction of Artin, *Geometric Algebra*, Chapter III. -/
noncomputable def reflectionTransport (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    TauCeti.QuadraticMap.orthogonalGroup Q := by
  classical
  by_cases hsub : Q (x - y) ≠ 0
  · letI := (isUnit_iff_ne_zero.mpr hsub).invertible
    exact reflectionOrthogonal Q (x - y)
  · have hadd : IsUnit (Q (x + y)) :=
      (isUnit_sub_or_add_of_map_eq Q x y hxy hy).resolve_left
        (by simpa only [isUnit_iff_ne_zero] using hsub)
    letI := hadd.invertible
    letI := (isUnit_iff_ne_zero.mpr hy).invertible
    exact reflectionOrthogonal Q y * reflectionOrthogonal Q (x + y)

/-- The anisotropic-difference branch of the specified transport is one reflection. -/
@[simp]
theorem reflectionTransport_eq_reflection (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0)
    [Invertible (Q (x - y))] :
    Q.reflectionTransport x y hxy hy = reflectionOrthogonal Q (x - y) := by
  simp only [reflectionTransport,
    dite_eq_left (isUnit_of_invertible (Q (x - y))).ne_zero]
  congr 1
  exact Subsingleton.elim _ _

/-- The isotropic-difference branch of the specified transport is two reflections. -/
@[simp]
theorem reflectionTransport_eq_reflection_mul_reflection (x y : V) (hxy : Q x = Q y)
    (hy : Q y ≠ 0) (hsub : Q (x - y) = 0)
    [Invertible (Q y)] [Invertible (Q (x + y))] :
    Q.reflectionTransport x y hxy hy =
      reflectionOrthogonal Q y * reflectionOrthogonal Q (x + y) := by
  simp only [reflectionTransport, dite_eq_right (not_ne_iff.mpr hsub)]
  congr 2 <;> exact Subsingleton.elim _ _

-- Branch normalization can erase the transport head before its application equation matches.
/-- The specified product of at most two reflections sends `x` to `y`. -/
@[simp↓]
theorem reflectionTransport_apply (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    (Q.reflectionTransport x y hxy hy : V ≃ₗ[K] V) x = y := by
  by_cases hsub : Q (x - y) ≠ 0
  · let := (isUnit_iff_ne_zero.mpr hsub).invertible
    simpa using reflection_sub_apply_eq_of_map_eq Q x y hxy
  · have hadd := (isUnit_sub_or_add_of_map_eq Q x y hxy hy).resolve_left
      (by simpa only [isUnit_iff_ne_zero] using hsub)
    let := hadd.invertible
    let := (isUnit_iff_ne_zero.mpr hy).invertible
    have hneg := reflection_add_apply_eq_neg_of_map_eq Q x y hxy
    simp [reflectionTransport_eq_reflection_mul_reflection Q x y hxy hy
      (not_ne_iff.mp hsub), hneg, map_neg]

-- Match self-transport before normalizing its two-reflection branch.
/-- Transporting a vector to itself gives the identity, although the specified factorization
in this branch consists of two equal reflections. -/
@[simp↓]
theorem reflectionTransport_self (x : V) (hx : Q x ≠ 0) :
    Q.reflectionTransport x x rfl hx = 1 := by
  let := (isUnit_iff_ne_zero.mpr hx).invertible
  let : Invertible (Q (x + x)) := by
    apply (isUnit_iff_ne_zero.mpr ?_).invertible
    simpa only [← two_smul K x, Q.map_smul, smul_eq_mul] using
      mul_ne_zero (mul_ne_zero two_ne_zero two_ne_zero) hx
  have hrefl : reflectionOrthogonal Q (x + x) = reflectionOrthogonal Q x := by
    have key (y : V) (hy : y = (2 : K) • x) [Invertible (Q y)] :
        reflectionOrthogonal Q y = reflectionOrthogonal Q x := by
      subst hy
      exact TauCeti.QuadraticMap.reflectionOrthogonal_smul_eq Q x (2 : K)
    exact key (x + x) (two_smul K x).symm
  rw [reflectionTransport_eq_reflection_mul_reflection Q x x rfl hx (by simp), hrefl]
  exact TauCeti.QuadraticMap.reflectionOrthogonal_mul_self Q x

/-- **Witt transitivity** (Lam I.4.5): over a field of characteristic different from two, any two
vectors with the same nonzero value are related by an isometry of the quadratic form. -/
theorem exists_isometryEquiv_apply_eq_of_map_eq {x y : V} (hxy : Q x = Q y)
    (hy : Q y ≠ 0) : ∃ f : Q.IsometryEquiv Q, f x = y := by
  exact ⟨orthogonalGroupEquivIsometryEquiv Q (Q.reflectionTransport x y hxy hy), by simp⟩

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section DetField

variable {K : Type u} {V : Type v} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- **The determinant lands exactly in `μ₂`.** For a nondegenerate form over a field of
characteristic not two on a nonzero finite-dimensional space, the determinants of the orthogonal
automorphisms are exactly the square roots of unity `±1`. -/
theorem range_orthogonalDet [Nontrivial V] (hQ : Q.Nondegenerate) :
    (orthogonalDet Q).range = rootsOfUnity 2 K := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  refine le_antisymm ?_ fun ζ hζ => ?_
  · rintro - ⟨g, rfl⟩
    exact (mem_rootsOfUnity 2 _).mpr <|
      orthogonalDet_sq ((nondegenerate_polar_iff.mpr hQ).1) g
  · have hζ' : (ζ : K) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 2 ζ).mp hζ, Units.val_one]
    rcases sq_eq_one_iff.mp hζ' with h | h
    · exact ⟨1, by simpa [Units.ext_iff] using h.symm⟩
    · obtain ⟨v, hv⟩ : ∃ v, Q v ≠ 0 := not_forall.mp fun h => hQ.ne_zero (QuadraticMap.ext h)
      let _ := invertibleOfNonzero hv
      exact ⟨reflectionOrthogonal Q v, by simpa [Units.ext_iff] using h.symm⟩

/-- **`SO(Q)` has index two in `O(Q)`** for a nondegenerate form over a field of characteristic
not two, on a nonzero finite-dimensional space. On the zero space the two groups coincide
(`specialOrthogonalWithin_eq_top`). -/
theorem index_specialOrthogonalWithin [Nontrivial V] (hQ : Q.Nondegenerate) :
    (specialOrthogonalWithin Q).index = 2 := by
  rw [specialOrthogonalWithin_eq_ker, Subgroup.index_ker, range_orthogonalDet hQ,
    card_rootsOfUnity_two_eq_two_iff.2 (NeZero.ne 2)]

end DetField

end QuadraticMap

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Conjugation on the group algebra of a normal subgroup

Let `N` be a normal subgroup of a group `G`.  Conjugating by `g : G` is an automorphism of `N`
(`MulAut.conjNormal`), so it permutes the basis of the group algebra `A[N]` and therefore induces an
`R`-algebra automorphism of `A[N]`, for any `R`-algebra `A`.  This file packages that automorphism
as a monoid homomorphism `MonoidAlgebra.conjNormalAlgAut : G →* (A[N] ≃ₐ[R] A[N])`, obtained by
composing Mathlib's `MonoidAlgebra.domCongrAut` with `MulAut.conjNormal`.

## Main definitions

* `MonoidAlgebra.conjNormalAlgAut`: conjugation by `g : G` as an algebra automorphism of `A[N]`.
* `MonoidAlgebra.conjCenter`: its restriction to the centre of `A[N]`.

## Main statements

* `MonoidAlgebra.conjNormalAlgAut_apply`: conjugation by `g` is `MonoidAlgebra.domCongr` along
  `MulAut.conjNormal g`, which gives access to the `MonoidAlgebra.domCongr` API.
* `MonoidAlgebra.conjNormalAlgAut_single`: conjugation acts on the group-algebra basis by
  conjugating the group element.
* `MonoidAlgebra.of_mul_mapDomain_subtype`: inside `A[G]`, conjugation by `g` on `A[N]` is
  conjugation by the group element `g`.
* `MonoidAlgebra.conjCenter_of_mem`: conjugation by an element of `N` fixes the centre of `A[N]`.
* `MonoidAlgebra.finite_range_conjCenter`: for `N` finite, an element of the centre of `A[N]` has
  finitely many conjugates.

Conjugating by `g` and then by `g⁻¹` is the identity; that cancellation is left to `simp`, which
proves it from `map_inv` and `AlgEquiv.symm_apply_apply`.
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

variable (R A : Type*) {G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Group G]
  (N : Subgroup G) [N.Normal]

/-- **Conjugation, read on the group algebra of a normal subgroup.**  Conjugating by `g : G`
permutes `N`, hence permutes the basis of `A[N]`; this is the resulting `R`-algebra automorphism.
Translation by a representation of `G` is semilinear over it. -/
noncomputable def conjNormalAlgAut : G →* (A[N] ≃ₐ[R] A[N]) :=
  (domCongrAut (R := R) (A := A) (M := N)).comp MulAut.conjNormal

variable {R A N}

/-- Conjugation by `g` is `MonoidAlgebra.domCongr` along the automorphism `MulAut.conjNormal g`
of `N`. -/
theorem conjNormalAlgAut_apply (g : G) :
    conjNormalAlgAut R A N g = domCongr R A (MulAut.conjNormal g) :=
  (rfl)

/-- Conjugation acts on the group-algebra basis by conjugating the group element. -/
@[simp]
theorem conjNormalAlgAut_single (g : G) (n : N) (a : A) :
    conjNormalAlgAut R A N g (single n a) = single (MulAut.conjNormal g n) a :=
  domCongr_single _ _ _

variable (R) in
/-- In `A[G]`, conjugation by `g` on `A[N]` is conjugation by the group element `g`. -/
theorem of_mul_mapDomain_subtype (g : G) (x : A[N]) :
    of A G g * mapDomain N.subtype x =
      mapDomain N.subtype (conjNormalAlgAut R A N g x) * of A G g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mapDomain_add, mapDomain_add, mul_add, add_mul, hx, hy]
  | single n r => simp [single_mul_single]

variable (R A N) in
/-- **Conjugation by `g : G` on the centre of the group algebra of a normal subgroup**, the
restriction of `MonoidAlgebra.conjNormalAlgAut`. -/
noncomputable def conjCenter (g : G) :
    Subalgebra.center R A[N] ≃ₐ[R] Subalgebra.center R A[N] :=
  Subalgebra.centerCongr (conjNormalAlgAut R A N g)

@[simp]
theorem coe_conjCenter (g : G) (b : Subalgebra.center R A[N]) :
    (conjCenter R A N g b : A[N]) = conjNormalAlgAut R A N g b := (rfl)

/-- Conjugation by `g` on the centre is induced by `MonoidAlgebra.domCongr` along the automorphism
`MulAut.conjNormal g` of `N`. -/
theorem conjCenter_apply (g : G) :
    conjCenter R A N g = Subalgebra.centerCongr (domCongr R A (MulAut.conjNormal g)) :=
  (rfl)

/-- Conjugation by an element of `N` fixes the centre of `A[N]`. -/
@[simp]
theorem conjCenter_of_mem {g : G} (hg : g ∈ N) (b : Subalgebra.center R A[N]) :
    conjCenter R A N g b = b := by
  have hof : of A G g = mapDomain N.subtype (of A N ⟨g, hg⟩) := by simp
  refine Subtype.ext (mapDomain_injective N.subtype_injective ?_)
  refine ((Group.isUnit g).map (of A G)).mul_right_cancel ?_
  rw [coe_conjCenter, ← of_mul_mapDomain_subtype, hof, ← mapDomain_mul,
    ← mapDomain_mul, Subalgebra.mem_center_iff.1 b.property]

/-- Conjugation by `1` is the identity. Not a `simp` lemma: `simp` proves it from
`conjCenter_of_mem`. -/
theorem conjCenter_one (b : Subalgebra.center R A[N]) : conjCenter R A N 1 b = b :=
  conjCenter_of_mem (one_mem N) b

@[simp]
theorem conjCenter_conjCenter (g h : G) (b : Subalgebra.center R A[N]) :
    conjCenter R A N g (conjCenter R A N h b) = conjCenter R A N (g * h) b :=
  Subtype.ext <| by simp only [coe_conjCenter, map_mul, AlgEquiv.mul_apply]

@[simp]
theorem conjCenter_symm (g : G) : (conjCenter R A N g).symm = conjCenter R A N g⁻¹ :=
  AlgEquiv.ext fun b ↦ (conjCenter R A N g).symm_apply_eq.2 <| by
    rw [conjCenter_conjCenter, mul_inv_cancel, conjCenter_one]

/-- **An element of the centre of `A[N]` has finitely many conjugates under `G`**, for `N` finite
and `G` arbitrary: the conjugates depend only on the induced automorphisms of `N`. -/
theorem finite_range_conjCenter [Finite N] (b : Subalgebra.center R A[N]) :
    (Set.range fun g ↦ conjCenter R A N g b).Finite :=
  (Set.finite_range fun σ : N ≃* N ↦ Subalgebra.centerCongr (domCongr R A σ) b).subset <|
    Set.range_subset_iff.2 fun g ↦ ⟨MulAut.conjNormal g, by rw [conjCenter_apply]⟩

end MonoidAlgebra

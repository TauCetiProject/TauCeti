/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Gluing
public import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# The stabilization operators on the fibres of Hurwitz spaces

Let `c` be a finite conjugacy class of a group `G`. The homology of the marked Hurwitz space
`Hur^c_{G,n}` is braid-group homology with coefficients in the permutation representation of
`TauCeti.BraidGroup n` on the fibre `TauCeti.HurwitzFiber c full n`: the tuples `c^n`, cut down to
the generating tuples (the fibre of `CHur^c_{G,n}`) when `full` holds. That of the unmarked space
`Hur^c_{G,n}/G` uses the fibre `TauCeti.UnmarkedFiber c full n` of these tuples up to
simultaneous conjugation. The stabilization operator `U` of Ellenberg, Venkatesh and Westerland
glues on the left, for each `g ∈ c`, the constant block `(g, …, g)` of length `m`, and sums over
`g`. On braid-group homology it is induced by a morphism of representations along the block
inclusion `TauCeti.BraidGroup.shiftHom m n : B_n → B_(m+n)`, which this file constructs:

* `TauCeti.markedStabilizer k c full m n`, from the permutation representation on the fibre of
  length `n` to the restriction of that on the fibre of length `m + n`: the sum over `g ∈ c` of the
  linear extensions of the gluing maps `TauCeti.HurwitzFiber.glueHom m g`;
* `TauCeti.unmarkedStabilizer k c full m n`, sending the class of a fibre point `s` to the sum over
  `g ∈ c` of the classes of the glued points. A single gluing map does not descend to classes,
  since conjugating `s` by `h` conjugates the block `(g, …, g)` to `(h⁻¹ g h, …)`; but the sum over
  the whole class `c` is invariant.

The unmarked operator is the map induced by the marked one on classes under simultaneous
conjugation (`TauCeti.unmarkedStabilizer_hom_mapDomainLinearMap`). Their images under
`groupHomology.map` along the block inclusion are the operators `U` on the homology of the Hurwitz
spaces whose stability, for `m` a multiple of the orders of the elements of `c`, is the subject of
homological stability. The corresponding element of the component ring is
`TauCeti.ComponentRing.stabilizationSum`.

## Main definitions

* `TauCeti.markedStabilizer`: the stabilization operator on the marked fibres.
* `TauCeti.unmarkedStabilizer`: the stabilization operator on the unmarked fibres.

## Main results

* `TauCeti.markedStabilizer_hom_single` and `TauCeti.unmarkedStabilizer_hom_single_mk`: the
  operators on basis vectors.
* `TauCeti.unmarkedStabilizer_hom_mapDomainLinearMap`: the class map intertwines the two operators.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §2.6 and Lemma 3.5.
-/

public section

namespace TauCeti

open BraidGroup CategoryTheory MonoidAlgebra

variable {G : Type*} [Group G] (k : Type*) [Ring k] {c : ConjClasses G} {full : Bool} {m n : ℕ}

section Marked

variable (c full m n) [Fintype c.carrier]

/-- The marked stabilization operator `U` from the permutation representation on the fibre
`TauCeti.HurwitzFiber c full n` (the tuples `c^n`, cut down to the generating tuples when `full`
holds) to that on the fibre of length `m + n`: the sum over `g ∈ c` of the linear extensions of
the gluing maps of the constant blocks `(g, …, g)` of length `m`, a morphism of representations
along the block inclusion `TauCeti.BraidGroup.shiftHom m n`. -/
noncomputable def markedStabilizer :
    Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c full n) ⟶
      Rep.res (shiftHom m n)
        (Rep.ofMulAction k (BraidGroup (m + n)) (HurwitzFiber c full (m + n))) :=
  ∑ g : c.carrier, (HurwitzFiber.glueHom m g).toRepRes

variable {c full m n}

/-- The marked stabilization operator sends the basis vector of a fibre point `s` to the sum over
`g ∈ c` of the basis vectors of the glued points. -/
@[simp]
theorem markedStabilizer_hom_single (s : HurwitzFiber c full n) (r : k) :
    (dsimp% only (markedStabilizer k c full m n).hom (single s r)) =
      ∑ g : c.carrier, single (HurwitzFiber.glue m g s) r := by
  rw [markedStabilizer, Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [MulActionHom.toRepRes_hom_single]
  exact congrArg (single · r) (HurwitzFiber.glueHom_apply g s)

end Marked

section Unmarked

variable [Fintype c.carrier]

/-- The sum over `g ∈ c` of the classes of the points glued from `s`. It is invariant under
simultaneous conjugation of `s`, which permutes the blocks. -/
private theorem sum_single_mk_glue_conjAct_smul (x : ConjAct G) (s : HurwitzFiber c full n) :
    ∑ g : c.carrier, single (Quotient.mk'' (HurwitzFiber.glue m g (x • s)) :
        UnmarkedFiber c full (m + n)) (1 : k) =
      ∑ g : c.carrier, single (Quotient.mk'' (HurwitzFiber.glue m g s)) 1 := by
  obtain ⟨h, rfl⟩ := ConjAct.toConjAct.surjective x
  let e : c.carrier ≃ c.carrier := (MulAut.conj h⁻¹).toEquiv.subtypeEquiv fun a ↦
    ⟨fun ha ↦ by simpa using ConjClasses.conj_inv_mem_carrier ha h,
      fun ha ↦ by simpa [mul_assoc] using ConjClasses.conj_mem_carrier ha h⟩
  refine Fintype.sum_equiv e _ _ fun g ↦ ?_
  have he : e g = ⟨h⁻¹ * g * h, ConjClasses.conj_inv_mem_carrier g.property h⟩ :=
    Subtype.ext (by simp [e])
  rw [he, HurwitzFiber.glue_conjAct_smul]
  exact congrArg (single · 1) MulAction.orbitRel.Quotient.quotient_smul_eq

/-- The value of the unmarked stabilization operator on the basis vector of a class. -/
private noncomputable def unmarkedGlueSum :
    UnmarkedFiber c full n → MonoidAlgebra k (UnmarkedFiber c full (m + n)) :=
  MulAction.orbitRelQuotientLift
    (fun s ↦ ∑ g : c.carrier, single (Quotient.mk'' (HurwitzFiber.glue m g s)) 1)
    (sum_single_mk_glue_conjAct_smul k)

/-- The linear extension of `unmarkedGlueSum`. -/
private noncomputable def unmarkedGlueSumLinearMap :
    MonoidAlgebra k (UnmarkedFiber c full n) →ₗ[k] MonoidAlgebra k (UnmarkedFiber c full (m + n)) :=
  (MonoidAlgebra.basis _ k).constr ℕ (unmarkedGlueSum k)

private theorem unmarkedGlueSumLinearMap_single_mk (s : HurwitzFiber c full n) (r : k) :
    unmarkedGlueSumLinearMap (m := m) k (single (Quotient.mk'' s) r) =
      ∑ g : c.carrier, single (Quotient.mk'' (HurwitzFiber.glue m g s)) r := by
  simp [unmarkedGlueSumLinearMap, basis_constr_single, unmarkedGlueSum, Finset.smul_sum]

variable (c full m n)

/-- The unmarked stabilization operator `U` from the permutation representation on the unmarked
fibre `TauCeti.UnmarkedFiber c full n` (the fibre `TauCeti.HurwitzFiber c full n` up to simultaneous
conjugation) to that on the unmarked fibre of length `m + n`, sending the class of a fibre point
`s` to the sum over `g ∈ c` of the classes of the points obtained by gluing `(g, …, g)` of length
`m` to `s`; a morphism of representations along the block inclusion
`TauCeti.BraidGroup.shiftHom m n`. -/
noncomputable def unmarkedStabilizer :
    Rep.ofMulAction k (BraidGroup n) (UnmarkedFiber c full n) ⟶
      Rep.res (shiftHom m n)
        (Rep.ofMulAction k (BraidGroup (m + n)) (UnmarkedFiber c full (m + n))) :=
  Rep.ofHom
    { toLinearMap := unmarkedGlueSumLinearMap k
      isIntertwining' b := by
        refine MonoidAlgebra.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
        obtain ⟨s, rfl⟩ := Quotient.mk''_surjective q
        simp [unmarkedGlueSumLinearMap_single_mk, HurwitzFiber.glue_smul] }

variable {c full m n}

/-- The unmarked stabilization operator sends the basis vector of the class of `s` to the sum over
`g ∈ c` of the basis vectors of the classes of the glued points. -/
@[simp]
theorem unmarkedStabilizer_hom_single_mk (s : HurwitzFiber c full n) (r : k) :
    (dsimp% only (unmarkedStabilizer k c full m n).hom (single (Quotient.mk'' s) r)) =
      ∑ g : c.carrier, single (Quotient.mk'' (HurwitzFiber.glue m g s)) r := by
  rw [unmarkedStabilizer, Rep.hom_ofHom]
  exact unmarkedGlueSumLinearMap_single_mk k s r

/-- **The unmarked stabilization operator is induced by the marked one.** Passing to classes under
simultaneous conjugation intertwines the marked and unmarked stabilization operators. -/
theorem unmarkedStabilizer_hom_mapDomainLinearMap
    (x : MonoidAlgebra k (HurwitzFiber c full n)) :
    (unmarkedStabilizer k c full m n).hom (mapDomainLinearMap k k Quotient.mk'' x) =
      mapDomainLinearMap k k Quotient.mk'' ((markedStabilizer k c full m n).hom x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s r => simp

end Unmarked

end TauCeti

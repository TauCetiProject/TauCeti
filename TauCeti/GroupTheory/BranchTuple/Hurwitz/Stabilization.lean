/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Gluing
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basic
public import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# The stabilization operators on the fibres of Hurwitz spaces

Let `c` be a finite conjugacy class of a group `G`. The homology of the marked Hurwitz space
`Hur^c_{G,n}` is braid-group homology with coefficients in the permutation representation
`k[c^n]` of `TauCeti.BraidGroup n` on the fibre `TauCeti.HurwitzFiber c full n`, and that of the
unmarked space `Hur^c_{G,n}/G` uses the fibre `TauCeti.UnmarkedFiber c full n` of tuples up to
simultaneous conjugation. The stabilization operator `U` of Ellenberg, Venkatesh and Westerland
glues on the left, for each `g ∈ c`, the constant block `(g, …, g)` of length `m`, and sums over
`g`. On braid-group homology it is induced by a morphism of representations along the block
inclusion `TauCeti.BraidGroup.shiftHom m n : B_n → B_(m+n)`, which this file constructs:

* `TauCeti.markedStabilizer k c full m n : k[c^n] ⟶ res k[c^(m+n)]`, the sum over `g ∈ c` of the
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

* `TauCeti.HurwitzFiber.glueHom m g`: gluing `(g, …, g)` as a map equivariant along the block
  inclusion.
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

namespace HurwitzFiber

/-- Gluing the constant block `(g, …, g)` of length `m` on the left, as a map of fibres
equivariant along the block inclusion `TauCeti.BraidGroup.shiftHom m n`. -/
def glueHom (m : ℕ) (g : c.carrier) :
    HurwitzFiber c full n →ₑ[shiftHom m n] HurwitzFiber c full (m + n) where
  toFun := glue m g
  map_smul' b s := glue_smul g s b

/-- The equivariant gluing map is `TauCeti.HurwitzFiber.glue`. -/
@[simp]
theorem glueHom_apply (g : c.carrier) (s : HurwitzFiber c full n) :
    glueHom m g s = glue m g s :=
  (rfl)

end HurwitzFiber

section Marked

variable (c full m n) [Fintype c.carrier]

/-- The marked stabilization operator `U : k[c^n] → k[c^(m+n)]`: the sum over `g ∈ c` of the linear
extensions of the gluing maps of the constant blocks `(g, …, g)` of length `m`, a morphism of
representations along the block inclusion `TauCeti.BraidGroup.shiftHom m n`. -/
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
  simp [HurwitzFiber.glueHom]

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
  refine Fintype.sum_equiv (conjugateCarrierEquiv h⁻¹ c) _ _ fun g ↦ ?_
  have he : conjugateCarrierEquiv h⁻¹ c g =
      ⟨h⁻¹ * g * h, ConjClasses.conj_inv_mem_carrier g.property h⟩ :=
    Subtype.ext (by simp)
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
  Finsupp.linearCombination k (unmarkedGlueSum k) ∘ₗ (coeffLinearEquiv k).toLinearMap

private theorem unmarkedGlueSumLinearMap_single_mk (s : HurwitzFiber c full n) (r : k) :
    unmarkedGlueSumLinearMap (m := m) k (single (Quotient.mk'' s) r) =
      ∑ g : c.carrier, single (Quotient.mk'' (HurwitzFiber.glue m g s)) r := by
  simp [unmarkedGlueSumLinearMap, unmarkedGlueSum, Finset.smul_sum]

variable (c full m n)

/-- The unmarked stabilization operator `U : k[c^n/G] → k[c^(m+n)/G]`, sending the class of a fibre
point `s` to the sum over `g ∈ c` of the classes of the points obtained by gluing `(g, …, g)` of
length `m` to `s`; a morphism of representations along the block inclusion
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

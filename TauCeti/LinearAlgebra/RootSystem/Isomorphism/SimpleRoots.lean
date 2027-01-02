/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Pairing
import TauCeti.LinearAlgebra.RootSystem.Base.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# Isomorphisms of root pairings from matching simple roots and coroots

Let `P` and `Q` be finite root pairings over a domain of characteristic zero, with bases `b` and
`c`, and let `f` be a linear isomorphism of their weight modules. If `f` carries the simple roots of
`b` to those of `c` and matches the simple coroots, viewed as functionals on the weight modules,
then `f` is the weight map of an isomorphism of root pairings carrying `b` to `c`: simple
reflections generate everything else. The roots need not span, so this applies to the root datum of
a reductive group with a positive-dimensional centre, where an isomorphism of root data is more than
one of root systems. Characteristic zero is needed: over `𝔽₅` the six roots of `A₂` and all nonzero
vectors of the plane have a common base.

The matching of simple roots is itself a consequence of an equality of cones: the simple roots of a
base are recovered from the additive monoid they generate, as its indecomposable elements
(`RootPairing.Base.exists_supportEquiv_of_map_posRootCone_eq`).

## Main definitions

* `RootPairing.Base.equivOfSimple`: the isomorphism of root pairings determined by a linear
  isomorphism matching simple roots and simple coroots.

## Main results

* `RootPairing.Base.weightEquiv_equivOfSimple`: it acts on weights by the given map, and
  `RootPairing.Base.eq_equivOfSimple_iff`: it is the only isomorphism that does.
* `RootPairing.Base.map_equivOfSimple`: it carries the first base to the second.
* `RootPairing.Base.equiv_ext`: an isomorphism out of a semisimple root datum is determined by its
  values on the simple roots.

## References

* Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter VI, §1.
* T. A. Springer, *Linear Algebraic Groups*, §7.4 and §9.6 (root data and their isomorphisms).
-/

public section

namespace RootPairing.Base

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} (b : P.Base) (c : Q.Base)

/-- **An isomorphism out of a semisimple root datum is determined by its values on the simple
roots.** If no nonzero weight is killed by every coroot, two isomorphisms which agree on the
indices of the simple roots are equal. -/
theorem equiv_ext (hP : P.corootKer = ⊥) {g g' : P.Equiv Q}
    (h : ∀ i ∈ b.support, g.indexEquiv i = g'.indexEquiv i) : g = g' := by
  refine Equiv.weightEquiv_injective (LinearEquiv.ext fun x ↦ ?_)
  obtain ⟨y, hy⟩ := g.weightEquiv.surjective (g'.weightEquiv x)
  suffices y - x ∈ P.corootKer by
    rw [hP, Submodule.mem_bot, sub_eq_zero] at this
    rw [← hy, this]
  refine mem_corootKer.mpr (P.coroot'_eq_zero_of_forall_mem_support b fun i hi ↦ ?_)
  have h₁ := g.toHom.coroot'_weightMap i y
  have h₂ := g'.toHom.coroot'_weightMap i x
  rw [← Equiv.weightEquiv_apply] at h₁ h₂
  rw [map_sub, ← h₁, ← h₂, hy, h i hi, sub_self]

variable [CharZero R] [IsDomain R] [Finite ι] [Finite ι₂] (f : M ≃ₗ[R] M₂)
  (e : b.support ≃ c.support)
  (hroot : ∀ i : b.support, f (P.root i) = Q.root (e i))
  (hcoroot : ∀ (i : b.support) (x : M), Q.coroot' (e i) (f x) = P.coroot' i x)

include hroot hcoroot in
/-- The bijection of roots attached to matching simple roots and coroots is realized by `f`: a root
and its image have the same coordinates in the simple roots. -/
private theorem apply_root_of_simple [P.IsCrystallographic] [P.IsReduced] [Q.IsCrystallographic]
    [Q.IsReduced] (i : ι) :
    f (P.root i) = Q.root (b.indexEquivOfCartanMatrixEq c e
      (b.cartanMatrixIn_apply_eq_of_apply_root_eq ℤ c f e hroot fun i _ ↦ hcoroot i _) i) := by
  rw [← b.sum_rootCoefficients_smul_root, ← c.sum_rootCoefficients_smul_root, map_sum,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, hroot, rootCoefficients_indexEquivOfCartanMatrixEq, Function.comp_apply,
    Equiv.symm_apply_apply]

include hroot hcoroot in
/-- The bijection of roots attached to matching simple roots and coroots matches all coroots: every
coroot is reached from the simple ones by simple reflections. -/
private theorem coroot'_apply_of_simple [P.IsCrystallographic] [P.IsReduced] [Q.IsCrystallographic]
    [Q.IsReduced] (i : ι) (x : M) :
    Q.coroot' (b.indexEquivOfCartanMatrixEq c e
      (b.cartanMatrixIn_apply_eq_of_apply_root_eq ℤ c f e hroot fun i _ ↦ hcoroot i _) i) (f x) =
        P.coroot' i x := by
  have hrefl (i : b.support) (x : M) : f (P.reflection i x) = Q.reflection (e i) (f x) := by
    rw [reflection_apply, reflection_apply, map_sub, map_smul, hroot, hcoroot]
  induction i using b.induction_reflect generalizing x with
  | h₀ i hi =>
    rw [indexEquivOfCartanMatrixEq_reflectionPerm_self, coroot'_reflectionPerm_self,
      coroot'_reflectionPerm_self, LinearMap.neg_apply, LinearMap.neg_apply, hi]
  | h₁ i hi => rw [← hcoroot ⟨i, hi⟩, ← indexEquivOfCartanMatrixEq_apply_support]
  | h₂ i j hi hj =>
    rw [← coroot'_reflection, ← hi, hrefl ⟨j, hj⟩, coroot'_reflection,
      ← indexEquivOfCartanMatrixEq_reflectionPerm b c e _ ⟨j, hj⟩]

/-- **The isomorphism of root pairings determined by matching simple roots and coroots**, over a
domain of characteristic zero. A linear isomorphism `f` of the weight modules that carries the
simple roots of `b` to those of `c` along `e` and is compatible with the corresponding simple
coroots is the weight map of an isomorphism of root pairings. Its map on coweights is the transpose
of `f`. -/
noncomputable def equivOfSimple : P.Equiv Q :=
  have := b.isCrystallographic
  have := b.isReduced
  have := c.isCrystallographic
  have := c.isReduced
  .ofWeightEquiv P Q f
    (b.indexEquivOfCartanMatrixEq c e
      (b.cartanMatrixIn_apply_eq_of_apply_root_eq ℤ c f e hroot fun i _ ↦ hcoroot i _))
    (b.apply_root_of_simple c f e hroot hcoroot) (b.coroot'_apply_of_simple c f e hroot hcoroot)

/-- The isomorphism determined by matching simple roots and coroots has the given map on weights. -/
@[simp]
theorem weightEquiv_equivOfSimple : (b.equivOfSimple c f e hroot hcoroot).weightEquiv = f := by
  rw [equivOfSimple, Equiv.weightEquiv_ofWeightEquiv]

/-- The weight map of the isomorphism determined by matching simple roots and coroots is the given
map. -/
@[simp]
theorem weightMap_equivOfSimple :
    (b.equivOfSimple c f e hroot hcoroot).toHom.weightMap = f.toLinearMap := by
  ext x
  rw [← Equiv.weightEquiv_apply, weightEquiv_equivOfSimple, LinearEquiv.coe_toLinearMap]

/-- The isomorphism determined by matching simple roots and coroots is the only one with the given
map on weights. -/
theorem eq_equivOfSimple_iff {g : P.Equiv Q} :
    g = b.equivOfSimple c f e hroot hcoroot ↔ g.weightEquiv = f := by
  rw [← Equiv.weightEquiv_injective.eq_iff, weightEquiv_equivOfSimple]

/-- The isomorphism determined by matching simple roots and coroots has the given map on simple
indices. -/
@[simp]
theorem indexEquiv_equivOfSimple_apply (i : b.support) :
    (b.equivOfSimple c f e hroot hcoroot).indexEquiv i = e i := by
  have := b.isCrystallographic
  have := b.isReduced
  have := c.isCrystallographic
  have := c.isReduced
  rw [equivOfSimple, Equiv.indexEquiv_ofWeightEquiv, indexEquivOfCartanMatrixEq_apply_support]

/-- **The isomorphism determined by matching simple roots and coroots carries `b` to `c`.** -/
@[simp]
theorem map_equivOfSimple : b.map (b.equivOfSimple c f e hroot hcoroot) = c :=
  map_eq_of_indexEquiv_apply e (b.indexEquiv_equivOfSimple_apply c f e hroot hcoroot)

end RootPairing.Base

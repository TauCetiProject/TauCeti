/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Additivity
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.PiZero
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.Path.Segment

/-!
# The Eilenberg swindle on K-theory

Let `E` be an exact category and `F, T : E ⥤ E'` conflation-exact functors with `F ⊞ T ≅ T`. By
additivity `K_n(F) * K_n(T) = K_n(T)`, so `F` induces the trivial maps of K-groups. If the identity
functor of `E` has such a companion `T : E ⥤ E`, then the identity maps of the K-groups of `E` are
trivial. So the K-groups of `E` vanish in every degree `n ≥ 0`, and the K-theory space of `E` is
contractible. This is the Eilenberg swindle; `T` plays the role of a functor `X ↦ X ⊞ X ⊞ ⋯`.

The passage from K-groups to spaces is Whitehead's theorem for the path-connected CW complex
`BQ(E)`, whose homotopy groups in positive degrees are the K-groups.

## Main results

* `TauCeti.ExactStructure.contractibleSpace_classifyingSpaceQ_iff`: `BQ(E)` is contractible exactly
  when all K-groups of `E` vanish.
* `TauCeti.ExactStructure.SmallKGroup.map_eq_one_of_biprod_iso`: if `F ⊞ T ≅ T`, then `F` induces
  the trivial maps of K-groups.
* `TauCeti.ExactStructure.subsingleton_smallKGroup_of_id_biprod_iso` and
  `TauCeti.ExactStructure.contractibleSpace_smallKTheorySpace_of_id_biprod_iso`: if `𝟭 ⊞ T ≅ T`,
  then the K-groups of `E` vanish and its K-theory space is contractible.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, Example 2.1.3, and
  Chapter V, §1, for the additivity theorem and its use for flasque categories.
-/

public section

open CategoryTheory Limits

universe w v v' u u'

namespace TauCeti.ExactStructure

section ClassifyingSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- **The classifying space `BQ(E)` is contractible exactly when all K-groups of `E` vanish**, by
Whitehead's theorem: `BQ(E)` is a path-connected CW complex. -/
theorem contractibleSpace_classifyingSpaceQ_iff :
    ContractibleSpace E.classifyingSpaceQ ↔ ∀ n, Subsingleton (E.KGroup n) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  have : CWType E.classifyingSpaceQ := SSet.cwType_toTop _
  exact contractibleSpace_of_subsingleton_homotopyGroup E.zeroVertex h

/-- If all K-groups of `E` vanish, then the K-theory space `Ω BQ(E)` is contractible. -/
theorem contractibleSpace_kTheorySpace (h : ∀ n, Subsingleton (E.KGroup n)) :
    ContractibleSpace E.KTheorySpace :=
  have := E.contractibleSpace_classifyingSpaceQ_iff.2 h
  inferInstance

end ClassifyingSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C] {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [EssentiallySmall.{w} D] {E : ExactStructure C} {E' : ExactStructure D}

/-- **The swindle for a functor.** If `F` and `T` are conflation-exact and `F ⊞ T ≅ T`, then `F`
induces the trivial maps of K-groups. -/
theorem SmallKGroup.map_eq_one_of_biprod_iso {F T : C ⥤ D} [F.Additive] [T.Additive]
    (hF : E.IsConflationExact E' F) (hT : E.IsConflationExact E' T) (e : F ⊞ T ≅ T) (n : ℕ) :
    SmallKGroup.map.{w} hF n = 1 :=
  MonoidHom.ext fun x ↦ mul_eq_right.1 <| by
    rw [← SmallKGroup.map_biprod hF hT, SmallKGroup.map_eq_of_iso (hF.biprod hT) hT e]

variable {T : C ⥤ C} [T.Additive]

/-- **The Eilenberg swindle on K-groups.** If an essentially small exact category has a
conflation-exact endofunctor `T` with `𝟭 ⊞ T ≅ T`, then all its K-groups vanish. -/
theorem subsingleton_smallKGroup_of_id_biprod_iso (hT : E.IsConflationExact E T)
    (e : 𝟭 C ⊞ T ≅ T) (n : ℕ) : Subsingleton (E.SmallKGroup.{w} n) :=
  have h := (SmallKGroup.map_id.{w} E n).symm.trans
    (SmallKGroup.map_eq_one_of_biprod_iso .id hT e n)
  subsingleton_of_forall_eq 1 fun x ↦ DFunLike.congr_fun h x

/-- **The Eilenberg swindle on K-theory spaces.** If an essentially small exact category has a
conflation-exact endofunctor `T` with `𝟭 ⊞ T ≅ T`, then its K-theory space is contractible. -/
theorem contractibleSpace_smallKTheorySpace_of_id_biprod_iso (hT : E.IsConflationExact E T)
    (e : 𝟭 C ⊞ T ≅ T) : ContractibleSpace E.SmallKTheorySpace.{w} :=
  contractibleSpace_kTheorySpace _ (subsingleton_smallKGroup_of_id_biprod_iso.{w} hT e)

end TauCeti.ExactStructure

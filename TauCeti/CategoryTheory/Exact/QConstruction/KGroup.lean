/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.HomotopyGroup
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# The K-groups of an exact category

For an exact category `E`, Quillen's K-theory space is the loop space `K(E) = Ω BQ(E)` of the
classifying space `BQ(E)` of the Q-construction, based at the vertex of the zero object, and the
K-groups are `K_n(E) = π_(n+1)(BQ(E), 0)` for `n ≥ 0`. From `K₁(E)` on they are homotopy groups in
degree at least two, so the commutative group structure of Mathlib's homotopy groups applies to
them.

The base point is the vertex of the chosen zero object `0`. Any other zero object `Z` gives the
same groups: there is exactly one Q-morphism from `Z` to `0`, a Q-isomorphism, and base-point
change along its edge identifies the homotopy groups at the vertex of `Z` with the K-groups,
compatibly for two zero objects.

The loop-space shift identifies the homotopy groups of the K-theory space with the K-groups: its
path components with `K₀(E)`, where concatenation of loops becomes the group law, and its higher
homotopy groups with the higher K-groups.

A conflation-exact functor `F` induces the functor `Q(F)` of Q-constructions and a map of
K-groups: the map that `Q(F)` induces on homotopy groups of classifying spaces, followed by
base-point change along the edge of the Q-isomorphism `F 0 ≅ 0`. These maps are functorial, and a
natural isomorphism of conflation-exact functors induces a homotopy of the maps of classifying
spaces and equal maps of K-groups.

When every object of `C` is zero, the zero object is terminal in the Q-construction, so `BQ(E)`
is contractible and all K-groups vanish.

## Main definitions

* `TauCeti.ExactStructure.classifyingSpaceQ`: the classifying space `BQ(E)`.
* `TauCeti.ExactStructure.KTheorySpace`: the K-theory space `K(E) = Ω BQ(E)`.
* `TauCeti.ExactStructure.KGroup`: the K-groups `K_n(E) = π_(n+1)(BQ(E), 0)`.
* `TauCeti.ExactStructure.homotopyGroupMulEquivKGroup`: the change of zero object.
* `TauCeti.ExactStructure.zerothHomotopyKTheorySpaceEquiv`: the path components of `K(E)` are
  `K₀(E)`.
* `TauCeti.ExactStructure.homotopyGroupKTheorySpaceMulEquiv`: `π_(n+1) K(E) ≃* K_(n+1)(E)`.
* `TauCeti.ExactStructure.KGroup.map`: the map of K-groups induced by a conflation-exact functor.

## Main results

* `TauCeti.ExactStructure.homotopyGroupMulEquivOfPath_trans_homotopyGroupMulEquivKGroup`: the
  changes of zero object are compatible.
* `TauCeti.ExactStructure.zerothHomotopyKTheorySpaceEquiv_mk_trans`: concatenation of loops is
  the group law of `K₀(E)`.
* `TauCeti.ExactStructure.KGroup.map_id`, `TauCeti.ExactStructure.KGroup.map_comp`: the maps of
  K-groups are functorial.
* `TauCeti.ExactStructure.QConstruction.homotopic_classifyingSpaceMap_map_of_iso`: isomorphic
  conflation-exact functors induce homotopic maps of classifying spaces.
* `TauCeti.ExactStructure.KGroup.map_eq_of_iso`: isomorphic conflation-exact functors induce the
  same maps of K-groups.
* `TauCeti.ExactStructure.KGroup.map_bijective_of_isWeakHomotopyEquivalence`: a functor which
  induces a weak homotopy equivalence of classifying spaces induces bijections of K-groups.
* `TauCeti.ExactStructure.KGroup.map_eq_one_of_isZero`: a functor with zero values induces the
  trivial maps of K-groups.
* `TauCeti.ExactStructure.contractibleSpace_classifyingSpaceQ`,
  `TauCeti.ExactStructure.subsingleton_kGroup`: when every object is zero, `BQ(E)` is contractible
  and the K-groups vanish.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Definition 6.3.
-/

public section

open CategoryTheory Limits ZeroObject TauCeti.CategoryTheory
open TauCeti.CategoryTheory.classifyingSpace
open scoped Topology Topology.Homotopy

universe v u

namespace TauCeti

namespace ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- **The classifying space `BQ(E)`** of an exact category: the classifying space of its
Q-construction. -/
noncomputable abbrev classifyingSpaceQ : TopCat.{max u v} :=
  classifyingSpace E.QConstruction

/-- The base point of `BQ(E)`: the vertex of the zero object. -/
noncomputable abbrev zeroVertex : E.classifyingSpaceQ :=
  vertex (QConstruction.mk E 0)

/-- **Quillen's K-theory space** `K(E) = Ω BQ(E)`: the loops in `BQ(E)` at the vertex of the zero
object. -/
abbrev KTheorySpace : Type (max u v) :=
  Ω E.classifyingSpaceQ E.zeroVertex

/-- **The K-groups** `K_n(E) = π_(n+1)(BQ(E), 0)` of an exact category, for `n ≥ 0`. -/
abbrev KGroup (n : ℕ) : Type (max u v) :=
  π_ (n + 1) E.classifyingSpaceQ E.zeroVertex

/-! ### Change of zero object -/

/-- The edge of `BQ(E)` from the vertex of a zero object `Z` to the base point: the edge of the
Q-isomorphism `Z ≅ 0`, which is the only Q-morphism from `Z` to `0` (`zeroPath_eq_edge`). -/
noncomputable def zeroPath {Z : C} (hZ : IsZero Z) :
    Path (vertex (QConstruction.mk E Z)) E.zeroVertex :=
  edge (QConstruction.ofIso hZ.isoZero).hom

/-- The edge `zeroPath` is the edge of every Q-morphism from the zero object `Z` to `0`. -/
theorem zeroPath_eq_edge {Z : C} (hZ : IsZero Z)
    (f : QConstruction.mk E Z ⟶ QConstruction.mk E 0) : E.zeroPath hZ = edge f := by
  have := QConstruction.subsingleton_hom_of_isZero (E := E) Z (isZero_zero C)
  rw [zeroPath, Subsingleton.elim (QConstruction.ofIso hZ.isoZero).hom f]

/-- The edge from the vertex of `0` to itself is the constant path. -/
@[simp]
theorem zeroPath_zero : E.zeroPath (isZero_zero C) = Path.refl E.zeroVertex := by
  rw [E.zeroPath_eq_edge _ (𝟙 _), edge_id]

/-- **Change of zero object.** For every zero object `Z`, the homotopy groups of `BQ(E)` at the
vertex of `Z` are the K-groups, by base-point change along `zeroPath`. -/
noncomputable def homotopyGroupMulEquivKGroup {Z : C} (hZ : IsZero Z) (n : ℕ) :
    π_ (n + 1) E.classifyingSpaceQ (vertex (QConstruction.mk E Z)) ≃* E.KGroup n :=
  homotopyGroupMulEquivOfPath (E.zeroPath hZ)

/-- The change of zero object is base-point change along `zeroPath`. -/
@[simp]
theorem homotopyGroupMulEquivKGroup_apply {Z : C} (hZ : IsZero Z) (n : ℕ)
    (a : π_ (n + 1) E.classifyingSpaceQ (vertex (QConstruction.mk E Z))) :
    E.homotopyGroupMulEquivKGroup hZ n a = homotopyGroupTransport (E.zeroPath hZ) a :=
  homotopyGroupMulEquivOfPath_apply _ a

/-- For the zero object itself, the change of zero object is the identity. -/
@[simp]
theorem homotopyGroupMulEquivKGroup_zero (n : ℕ) :
    E.homotopyGroupMulEquivKGroup (isZero_zero C) n = MulEquiv.refl (E.KGroup n) := by
  rw [homotopyGroupMulEquivKGroup, zeroPath_zero, homotopyGroupMulEquivOfPath_refl]

/-- **The changes of zero object are compatible.** For zero objects `Z` and `Z'`, moving the base
point from `Z` to `Z'` along the edge of the Q-isomorphism `Z ≅ Z'`, and then to `0`, is the
change of zero object of `Z`. -/
theorem homotopyGroupMulEquivOfPath_trans_homotopyGroupMulEquivKGroup {Z Z' : C} (hZ : IsZero Z)
    (hZ' : IsZero Z') (n : ℕ) :
    (homotopyGroupMulEquivOfPath (edge (QConstruction.ofIso (hZ.iso hZ')).hom)).trans
        (E.homotopyGroupMulEquivKGroup hZ' n) = E.homotopyGroupMulEquivKGroup hZ n := by
  rw [homotopyGroupMulEquivKGroup, homotopyGroupMulEquivKGroup,
    ← homotopyGroupMulEquivOfPath_trans, zeroPath,
    E.zeroPath_eq_edge hZ (_ ≫ (QConstruction.ofIso hZ'.isoZero).hom)]
  exact homotopyGroupMulEquivOfPath_congr (edge_trans_homotopic _ _)

/-! ### The homotopy groups of the K-theory space -/

/-- **The path components of the K-theory space are `K₀`.** The path components of
`K(E) = Ω BQ(E)` are the homotopy classes of loops at the base point, which form
`K₀(E) = π₁(BQ(E), 0)`. -/
noncomputable def zerothHomotopyKTheorySpaceEquiv :
    ZerothHomotopy E.KTheorySpace ≃ E.KGroup 0 :=
  HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup.trans
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv

/-- The path component of a loop `γ` is sent to the class of `γ` in the fundamental group, read
in the first homotopy group. -/
@[simp]
theorem zerothHomotopyKTheorySpaceEquiv_mk (γ : E.KTheorySpace) :
    E.zerothHomotopyKTheorySpaceEquiv ⟦γ⟧ =
      HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath (.mk γ)) :=
  congrArg HomotopyGroup.pi1MulEquivFundamentalGroup.symm
    (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk γ)

/-- **Concatenation of loops is the group law of `K₀`.** The path component of the loop `γ`
followed by `δ` is sent to the product of the classes of `δ` and of `γ`, in this order: products
in Mathlib's fundamental group, and so in its first homotopy group, compose loops from right to
left. -/
theorem zerothHomotopyKTheorySpaceEquiv_mk_trans (γ δ : E.KTheorySpace) :
    E.zerothHomotopyKTheorySpaceEquiv ⟦γ.trans δ⟧ =
      E.zerothHomotopyKTheorySpaceEquiv ⟦δ⟧ * E.zerothHomotopyKTheorySpaceEquiv ⟦γ⟧ := by
  -- Mathlib's fundamental group multiplies `p * q` as the path `q` followed by `p`.
  rw [zerothHomotopyKTheorySpaceEquiv_mk, zerothHomotopyKTheorySpaceEquiv_mk,
    zerothHomotopyKTheorySpaceEquiv_mk, ← map_mul, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.mk_trans]

/-- **The higher homotopy groups of the K-theory space are the higher K-groups.** The loop-space
shift identifies `π_(n+1) K(E)`, based at the constant loop, with
`K_(n+1)(E) = π_(n+2)(BQ(E), 0)`. -/
noncomputable def homotopyGroupKTheorySpaceMulEquiv (n : ℕ) :
    π_ (n + 1) E.KTheorySpace (Path.refl E.zeroVertex) ≃* E.KGroup (n + 1) :=
  HomotopyGroup.pathLoopSpaceMulEquiv n

/-- The identification `π_(n+1) K(E) ≃* K_(n+1)(E)` is the loop-space shift
`HomotopyGroup.pathLoopSpaceMulEquiv`. -/
theorem homotopyGroupKTheorySpaceMulEquiv_def (n : ℕ) :
    E.homotopyGroupKTheorySpaceMulEquiv n = HomotopyGroup.pathLoopSpaceMulEquiv n :=
  (rfl)

/-! ### Maps induced by exact functors -/

section Map

variable {E} {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D} {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Isomorphic exact functors induce homotopic maps of classifying spaces.** A natural
isomorphism `e : F ≅ G` of conflation-exact functors induces a natural isomorphism of the induced
functors on Q-constructions, and so a homotopy between the maps of classifying spaces. -/
theorem QConstruction.homotopic_classifyingSpaceMap_map_of_iso (hF : E.IsConflationExact E' F)
    (hG : E.IsConflationExact E' G) (e : F ≅ G) :
    (QConstruction.map hF).classifyingSpaceMap.hom.Homotopic
      (QConstruction.map hG).classifyingSpaceMap.hom :=
  ⟨(QConstruction.mapNatIso hF hG e).hom.classifyingSpaceHomotopy⟩

/-- Functors `Q(E) ⥤ Q(E')` joined by a natural transformation induce the same homomorphism from
the homotopy groups at the base point of `BQ(E)` to those at the base point of `BQ(E')`. The
Q-morphisms that move the base point into `0` play no role, as there is only one. -/
theorem QConstruction.classifyingSpaceHomotopyGroupHom_eq_of_natTrans
    {Φ Ψ : E.QConstruction ⥤ E'.QConstruction} (η : Φ ⟶ Ψ)
    {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (f : Φ.obj (QConstruction.mk E 0) ⟶ QConstruction.mk E' 0)
    (g : Ψ.obj (QConstruction.mk E 0) ⟶ QConstruction.mk E' 0) :
    Φ.classifyingSpaceHomotopyGroupHom (N := N) f = Ψ.classifyingSpaceHomotopyGroupHom g := by
  rw [← η.classifyingSpaceHomotopyGroupHom_app_comp g]
  congr 1
  exact (QConstruction.subsingleton_hom_of_isZero (Φ.obj (QConstruction.mk E 0)).obj
    (isZero_zero D)).elim _ _

/-- **The map of K-groups induced by an exact functor.** A conflation-exact functor `F` induces the
map `K_n(E) → K_n(E')` of the functor `Q(F)` on homotopy groups of classifying spaces, followed by
base-point change along the edge of the Q-isomorphism `F 0 ≅ 0`. -/
noncomputable def KGroup.map (hF : E.IsConflationExact E' F) (n : ℕ) :
    E.KGroup n →* E'.KGroup n :=
  (QConstruction.map hF).classifyingSpaceHomotopyGroupHom (QConstruction.mapZeroObject hF).hom

/-- The map of K-groups induced by `F` is the homomorphism of homotopy groups of the functor
`Q(F)` and the Q-isomorphism `F 0 ≅ 0`. -/
theorem KGroup.map_def (hF : E.IsConflationExact E' F) (n : ℕ) :
    KGroup.map hF n = (QConstruction.map hF).classifyingSpaceHomotopyGroupHom
      (QConstruction.mapZeroObject hF).hom :=
  (rfl)

/-- The map of K-groups induced by `F` applies the map of classifying spaces of `Q(F)` and then
transports along the edge of the Q-isomorphism `F 0 ≅ 0`. -/
theorem KGroup.map_apply (hF : E.IsConflationExact E' F) (n : ℕ) (a : E.KGroup n) :
    KGroup.map hF n a = homotopyGroupTransport (edge (QConstruction.mapZeroObject hF).hom)
      (HomotopyGroup.map (QConstruction.map hF).classifyingSpaceMap.hom
        ((QConstruction.map hF).classifyingSpaceMap_vertex _) a) := by
  rw [KGroup.map_def, Functor.classifyingSpaceHomotopyGroupHom_apply]

/-- If a conflation-exact functor induces a weak homotopy equivalence `BQ(E) → BQ(E')`, then it
induces bijections of K-groups. -/
theorem KGroup.map_bijective_of_isWeakHomotopyEquivalence (hF : E.IsConflationExact E' F)
    (h : (QConstruction.map hF).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    Function.Bijective (KGroup.map hF n) := by
  have hmap : ⇑(KGroup.map hF n) =
      homotopyGroupMulEquivOfPath (edge (QConstruction.mapZeroObject hF).hom) ∘
        HomotopyGroup.map (QConstruction.map hF).classifyingSpaceMap.hom
          ((QConstruction.map hF).classifyingSpaceMap_vertex _) :=
    funext fun a ↦ (KGroup.map_apply hF n a).trans (homotopyGroupMulEquivOfPath_apply _ _).symm
  rw [hmap]
  exact (MulEquiv.bijective _).comp
    ((HomotopyGroup.bijective_map_congr rfl rfl _).1 (h.map_bijective _ _))

variable (E) in
/-- The identity functor induces the identity of the K-groups. -/
@[simp]
theorem KGroup.map_id (n : ℕ) :
    KGroup.map (IsConflationExact.id (E := E)) n = MonoidHom.id (E.KGroup n) :=
  (QConstruction.classifyingSpaceHomotopyGroupHom_eq_of_natTrans
    (eqToHom (QConstruction.map_id E)) _ (𝟙 (QConstruction.mk E 0))).trans
      (Functor.classifyingSpaceHomotopyGroupHom_id _)

/-- **Functoriality.** A composite of conflation-exact functors induces the composite of the maps
of K-groups. -/
theorem KGroup.map_comp {K : Type u} [Category.{v} K] [Preadditive K] [HasZeroObject K]
    [HasBinaryBiproducts K] {E'' : ExactStructure K} {H : D ⥤ K} [H.Additive]
    (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) (n : ℕ) :
    KGroup.map (hF.comp hH) n = (KGroup.map hH n).comp (KGroup.map hF n) :=
  (QConstruction.classifyingSpaceHomotopyGroupHom_eq_of_natTrans
    (eqToHom (QConstruction.map_comp hF hH)) _ _).trans
      (Functor.classifyingSpaceHomotopyGroupHom_comp _ _ _ _)

/-- **Isomorphic exact functors induce the same maps of K-groups.** -/
theorem KGroup.map_eq_of_iso (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G)
    (e : F ≅ G) (n : ℕ) : KGroup.map hF n = KGroup.map hG n :=
  QConstruction.classifyingSpaceHomotopyGroupHom_eq_of_natTrans
    (QConstruction.mapNatIso hF hG e).hom _ _

/-- **A functor whose values are zero objects induces the trivial maps of K-groups.** The functor it
induces on Q-constructions maps to the constant functor at the zero object. -/
theorem KGroup.map_eq_one_of_isZero (hF : E.IsConflationExact E' F) (h : ∀ X, IsZero (F.obj X))
    (n : ℕ) : KGroup.map hF n = 1 :=
  (QConstruction.classifyingSpaceHomotopyGroupHom_eq_of_natTrans
    (Ψ := (Functor.const _).obj (QConstruction.mk E' 0))
    { app := fun Z ↦ (QConstruction.ofIso (h Z.obj).isoZero).hom
      naturality := fun Z _ _ ↦
        (QConstruction.subsingleton_hom_of_isZero (F.obj Z.obj) (isZero_zero D)).elim _ _ }
    _ (𝟙 _)).trans (Functor.classifyingSpaceHomotopyGroupHom_const _)

end Map

/-! ### Zero exact categories -/

/-- **The classifying space of a zero exact category is contractible.** When every object of `C`
is zero, every object of the Q-construction has exactly one Q-morphism to the zero object, which
is therefore terminal. -/
theorem contractibleSpace_classifyingSpaceQ (h : ∀ X : C, IsZero X) :
    ContractibleSpace E.classifyingSpaceQ :=
  IsTerminal.contractibleSpace_classifyingSpace (t := QConstruction.mk E 0) <|
    IsTerminal.ofUniqueHom (fun Z => (QConstruction.ofIso (h Z.obj).isoZero).hom) fun Z _ =>
      (QConstruction.subsingleton_hom_of_isZero Z.obj (isZero_zero C)).elim _ _

/-- **The K-groups of a zero exact category vanish.** -/
theorem subsingleton_kGroup (h : ∀ X : C, IsZero X) (n : ℕ) : Subsingleton (E.KGroup n) :=
  have := E.contractibleSpace_classifyingSpaceQ h
  inferInstance

end ExactStructure

end TauCeti

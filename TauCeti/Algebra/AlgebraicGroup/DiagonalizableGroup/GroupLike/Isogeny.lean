/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Isogeny
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.GroupLikeEvaluation

/-!
# Central isogenies between diagonalizable coordinate algebras

Suppose group-like elements span the source coordinate algebra and form a basis of the
target. A morphism is a central isogeny precisely when its map on group-like elements
is injective with finite cokernel.
Group-like elements give intrinsic character groups without a choice of group algebra
presentation. This form applies to geometric fibres of groups of multiplicative
type, where the defining character group is available only after scalar extension.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9.
-/

public section

open CategoryTheory

namespace TauCeti.DiagonalizableGroup

universe u

variable {k : Type u} [CommRing k] {H K : CommHopfAlgCat.{u} k}

/-- If group-like elements span `H` and form a basis of `K`, a morphism `H ⟶ K` is a
central isogeny exactly when its intrinsic character map is injective with finite cokernel. -/
@[simp] theorem isCentralIsogeny_iff_mapGroupLike_injective_and_finite_quotient
    (hH : Submodule.span k (Set.range (GroupLike.val (R := k) (A := H))) = ⊤)
    (hKl : LinearIndependent k (GroupLike.val (R := k) (A := K)))
    (hK : Submodule.span k (Set.range (GroupLike.val (R := k) (A := K))) = ⊤)
    (f : H ⟶ K) :
    CommHopfAlgCat.IsCentralIsogeny f ↔
      Function.Injective f.hom.mapGroupLike ∧
        Finite (GroupLike k K ⧸ f.hom.mapGroupLike.range) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have (A : CommHopfAlgCat.{u} k) : Subsingleton A := Module.subsingleton k A
    have (A : CommHopfAlgCat.{u} k) : Subsingleton (GroupLike k A) :=
      GroupLike.val_injective.subsingleton
    exact iff_of_true (CommHopfAlgCat.isCentralIsogeny_of_bijective f
      ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩)
      ⟨Function.injective_of_subsingleton _, inferInstance⟩
  by_cases hf : Function.Injective f.hom.mapGroupLike
  case neg =>
    exact iff_of_false (fun h ↦ hf (BialgHom.mapGroupLike_injective h.injective))
      (fun h ↦ hf h.1)
  have hHl := f.hom.linearIndep_groupLikeVal_of_mapGroupLike_injective hf hKl
  let eH := CommHopfAlgCat.evaluationIso hHl hH
  let eK := CommHopfAlgCat.evaluationIso hKl hK
  let p := f.hom.mapGroupLike
  let g := CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k p)
  have hcomm : eH.hom ≫ f = g ≫ eK.hom :=
    CommHopfAlgCat.evaluationIso_naturality hHl hH hKl hK f
  have hiff : CommHopfAlgCat.IsCentralIsogeny f ↔ CommHopfAlgCat.IsCentralIsogeny g := by
    rw [CommHopfAlgCat.isCentralIsogeny_iff_isCentralIsogeny_hopfSpec_map,
      CommHopfAlgCat.isCentralIsogeny_iff_isCentralIsogeny_hopfSpec_map]
    let F := AlgebraicGeometry.hopfSpec (CommRingCat.of k)
    have hc : F.map f.op ≫ F.map eH.hom.op = F.map eK.hom.op ≫ F.map g.op := by
      simpa only [← F.map_comp, ← op_comp] using congrArg (fun q => F.map q.op) hcomm
    have h₁ := MorphismProperty.cancel_right_of_respectsIso
      (GroupScheme.centralIsogenies k) (F.map f.op) (F.map eH.hom.op)
    have h₂ := MorphismProperty.cancel_left_of_respectsIso
      (GroupScheme.centralIsogenies k) (F.map eK.hom.op) (F.map g.op)
    exact h₁.symm.trans (hc ▸ h₂)
  exact hiff.trans (isCentralIsogeny_mapDomainBialgHom_iff k p)

end TauCeti.DiagonalizableGroup

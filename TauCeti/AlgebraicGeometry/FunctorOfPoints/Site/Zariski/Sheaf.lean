/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Sites.Preserves
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.CommAlgCat.Limits
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# Zariski sheaves take finite products of algebras to products

On the affine site `(CommAlgCat R)ᵒᵖ` a finite product of algebras is covered by its factors for the
Zariski topology, and two distinct factors overlap in the zero algebra, which the empty family
covers. So a sheaf of sets for the Zariski topology, or for a finer one such as the fppf or the fpqc
topology, preserves finite products.

## Main results

* `TauCeti.CommAlgCat.preservesFiniteProducts_of_isSheaf`: a sheaf for a topology at least as fine
  as the Zariski topology preserves finite products.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v} {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

/-- A sheaf of sets for a topology at least as fine as the Zariski topology takes finite products
of algebras to products. -/
theorem preservesFiniteProducts_of_isSheaf (hZ : zariskiTopology R ≤ J)
    (hF : Presieve.IsSheaf J F) : PreservesFiniteProducts F := by
  refine ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩
  -- As in Mathlib's Presieve.isSheaf_iff_preservesFiniteProducts, apply the sheaf
  -- condition to a disjoint coproduct and to the empty cover of the initial object.
  let X (i : Fin n) := (K.obj ⟨i⟩).unop
  let π (i : Fin n) := (Sigma.ι X i).unop
  let U := unopUnop (CommAlgCat.{u} R) ⋙ forget₂ _ CommRingCat.{u} ⋙ forget CommRingCat
  have hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom) := by
    have h := isLimitFanMkObjOfIsLimit U (fun i ↦ op (X i)) (fun i ↦ (Sigma.ι X i).op)
      (Cofan.IsColimit.op (coproductIsCoproduct X))
    have he : ⇑(RingHom.pi fun i ↦ (π i).hom.toRingHom) =
        fun x i ↦ U.map (Sigma.ι X i).op x := by
      funext x i
      simp only [U, π, Functor.comp_map, unopUnop_map, Quiver.Hom.unop_op,
        CommAlgCat.forget₂_commRingCat_map, TypeCat.ofHom_apply, RingHom.pi_apply]
      exact (CommRingCat.ofHom_apply (π i).hom.toRingHom x).symm
    rw [he]
    exact (Types.nonempty_isLimit_fan_iff_bijective _).mp ⟨h⟩
  have (i : Fin n) : Mono ((Cofan.mk (∐ X) (Sigma.ι X)).inj i) := by
    have := ConcreteCategory.epi_of_surjective (π i) ((Function.surjective_eval i).comp hπ.2)
    exact inferInstanceAs (Mono (π i).op)
  have hd : Pairwise fun i j ↦ IsPullback (initial.to _) (initial.to _) (Sigma.ι X i)
      (Sigma.ι X j) := by
    intro i j hij
    let P := pullback (Sigma.ι X i) (Sigma.ι X j)
    have : Subsingleton P.unop := subsingleton_of_surjective_pi π hπ.2 hij
      (pullback.condition (f := Sigma.ι X i) (g := Sigma.ι X j))
    have hP : IsInitial P := initialOpOfTerminal (X := P.unop) (IsTerminal.ofUniqueHom
      (fun A ↦ CommAlgCat.ofHom (default : A →ₐ[R] P.unop))
      (fun _ _ ↦ CommAlgCat.hom_ext (Subsingleton.elim _ _)))
    exact IsPullback.of_iso_pullback ⟨initialIsInitial.hom_ext _ _⟩
      (initialIsoIsInitial hP) (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
  have : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) F := by
    refine Presieve.preservesProduct_of_isSheafFor F ?_ initialIsInitial _
      (coproductIsCoproduct X) hd (hF.isSheafFor _ (hZ _
        (mem_zariskiTopology_of_bijective_pi π hπ fun i ↦ Sieve.ofArrows_mk _ _ i)))
    apply hF.isSheafFor _ (hZ _ _)
    rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
    refine bot_mem_zariskiTopology_iff.2 ?_
    exact (initial.to (op (CommAlgCat.of R PUnit.{u+1}))).unop.hom.toRingHom.codomain_trivial
  exact preservesLimit_of_iso_diagram F Discrete.natIsoFunctor.symm

end TauCeti.CommAlgCat

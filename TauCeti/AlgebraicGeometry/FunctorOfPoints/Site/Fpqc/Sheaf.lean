/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.Preserves
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.Ring.Pushout
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# The affine fpqc sheaf criterion

A finite fpqc family factors through a faithfully flat map to the product algebra, followed
by its projections. Thus descent for a presheaf of sets amounts to preservation of finite
products and an equalizer condition for each faithfully flat map. The empty product
gives a unique section over the zero algebra, where distinct factors overlap.

The factorization in `fpqcTopology_le_iff` is the one used for module descent in
`TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FpqcStack`. The sheaf criterion
`isSheaf_fpqcTopology_iff` uses the algebraic affine coverings of
[Stacks 022A](https://stacks.math.columbia.edu/tag/022A).
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}

private theorem preservesFiniteProducts_of_isSheaf (hF : Presieve.IsSheaf (fpqcTopology R) F) :
    PreservesFiniteProducts F := by
  refine ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩
  -- As in Mathlib's Presieve.isSheaf_iff_preservesFiniteProducts, apply the sheaf
  -- condition to a disjoint coproduct and to the empty cover of the initial object.
  let X (i : Fin n) := (K.obj ⟨i⟩).unop
  let π (i : Fin n) := (Sigma.ι X i).unop
  -- Transport limit preservation from rings under R to the forgetful functor.
  have : PreservesLimits (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) :=
    preservesLimits_of_natIso (underForgetIsoForget₂ R)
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
      (coproductIsCoproduct X) hd (hF.isSheafFor _ (generate_ofArrows_mem_fpqcTopology π
        (.of_bijective hπ)))
    apply hF.isSheafFor
    rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot, bot_mem_fpqcTopology_iff]
    exact (initial.to (op (CommAlgCat.of R PUnit.{u+1}))).unop.hom.toRingHom.codomain_trivial
  exact preservesLimit_of_iso_diagram F Discrete.natIsoFunctor.symm

/-- To test the fpqc sheaf condition after checking finite products, it suffices to test
single faithfully flat maps. -/
theorem isSheaf_fpqcTopology_iff_singleton (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf (fpqcTopology R) F ↔ PreservesFiniteProducts F ∧
      ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat →
        Presieve.IsSheafFor F (Presieve.singleton f.op) := by
  refine ⟨fun h ↦ ⟨preservesFiniteProducts_of_isSheaf h,
    fun f hf ↦ h.isSheafFor _ (generate_singleton_op_mem_fpqcTopology f hf)⟩, ?_⟩
  rintro ⟨hprod, hs⟩
  refine Presieve.isSheaf_of_le F (fpqcTopology_le_iff.mpr ⟨?_, ?_⟩)
    (Sheaf.sheaf_for_finestTopology {F} (Set.mem_singleton F))
  · intro A B f hf
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    intro G hG Y g
    rw [Set.mem_singleton_iff.mp hG]
    have h := Precoverage.pullbackArrows_mem g ((singleton_mem_fpqcPrecoverage_iff f.op).mpr hf)
    rw [Presieve.pullback_singleton, singleton_mem_fpqcPrecoverage_iff] at h
    rw [← Sieve.pullbackArrows_comm, ← Presieve.isSheafFor_iff_generate,
      Presieve.pullback_singleton]
    exact hs _ h
  · intro n A B π hπ
    apply Sheaf.mem_finestTopology_of_forall_isSheafFor
    intro G hG Y g
    rw [Set.mem_singleton_iff.mp hG]
    have sq (i : Fin n) := IsPullback.of_hasPullback g (π i).op
    rw [← Sieve.ofArrows_eq_pullback_of_isPullback _ sq, Sieve.ofArrows,
      ← Presieve.isSheafFor_iff_generate]
    -- The pullback is again a product decomposition, so every family glues uniquely.
    have hb := CommRingCat.bijective_pi_of_isPushout hπ
      fun i ↦ (isPushout_of_isPullback (sq i)).flip
    have h := (opOp _ ⋙ F).bijective_pi_map_of_bijective
      (F := forget (CommAlgCat.{u} R)) (f := fun i ↦ (pullback.fst g (π i).op).unop) hb
    rw [Function.bijective_iff_existsUnique] at h
    rw [Presieve.isSheafFor_arrows_iff]
    intro x _
    simpa only [funext_iff, Functor.comp_map, opOp_map, Quiver.Hom.op_unop,
      Functor.comp_obj, opOp_obj, op_unop] using h x

/-- **Affine fpqc sheaf criterion.** A presheaf of sets is an fpqc sheaf iff it preserves
finite products and, for each faithfully flat map `A → B`, the diagram
`F(A) → F(B) ⇉ F(B ⊗[A] B)` is an equalizer. The pushout model of the tensor product
uses the algebra structure given by the specified map. -/
theorem isSheaf_fpqcTopology_iff (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf (fpqcTopology R) F ↔ PreservesFiniteProducts F ∧
      ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat →
        ∀ x : F.obj (op (op B)),
          F.map (pushout.inl f f).op.op x = F.map (pushout.inr f f).op.op x →
            ∃! y, F.map f.op.op y = x := by
  rw [isSheaf_fpqcTopology_iff_singleton]
  refine and_congr_right fun _ ↦ forall_congr' fun A ↦ forall_congr' fun B ↦
    forall_congr' fun f ↦ forall_congr' fun _ ↦ ?_
  have h := (IsPushout.of_hasPushout f f).op.flip
  rw [Equalizer.Presieve.isSheafFor_singleton_iff h.cone h.isLimit,
    Types.type_equalizer_iff_unique]
  simp only [IsPullback.cone_fst, IsPullback.cone_snd]

end TauCeti.CommAlgCat

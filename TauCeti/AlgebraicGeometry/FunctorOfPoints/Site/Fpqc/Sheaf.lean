/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.Preserves
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.CommAlgCat.Limits
import TauCeti.Algebra.Category.Ring.Pushout
import TauCeti.CategoryTheory.Limits.Types.Products
import TauCeti.RingTheory.RingHom.FaithfullyFlat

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

Preservation of finite products needs only descent for the Zariski topology, which is coarser
(`zariskiTopology_le_fpqcTopology`, `preservesFiniteProducts_of_isSheaf`). For a topology between
the two, a sheaf with local sections therefore has a section over a single faithfully flat
extension (`exists_faithfullyFlat_nonempty`).
-/

public section

open CategoryTheory Limits Opposite TensorProduct

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- The Zariski topology on affine test objects is coarser than the fpqc topology. -/
theorem zariskiTopology_le_fpqcTopology : zariskiTopology R ≤ fpqcTopology R := by
  intro X S hS
  obtain ⟨n, f, hf, h⟩ := exists_away_of_mem_zariskiTopology (A := X.unop) hS
  refine mem_fpqcTopology_iff.2 ⟨n, _, fun i ↦ X.unop.principalLocalizationMap (f i), ?_, h⟩
  have : (RingHom.pi fun i ↦ (X.unop.principalLocalizationMap (f i)).hom.toRingHom) =
      RingHom.pi fun i ↦ algebraMap X.unop (Localization.Away (f i)) :=
    RingHom.ext fun a ↦ funext fun i ↦ X.unop.principalLocalizationMap_apply (f i) a
  rw [this]
  exact RingHom.FaithfullyFlat.pi_algebraMap_localizationAway f hf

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

/-- To test the fpqc sheaf condition after checking finite products, it suffices to test
single faithfully flat maps. -/
theorem isSheaf_fpqcTopology_iff_singleton (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf (fpqcTopology R) F ↔ PreservesFiniteProducts F ∧
      ∀ {A B : CommAlgCat.{u} R} (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat →
        Presieve.IsSheafFor F (Presieve.singleton f.op) := by
  refine ⟨fun h ↦ ⟨preservesFiniteProducts_of_isSheaf zariskiTopology_le_fpqcTopology h,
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

/-- A faithfully flat `R`-algebra covers the affine site of `R` for the fpqc topology. -/
theorem coversTop_fpqcTopology_of_faithfullyFlat (S : CommAlgCat.{u} R) [Module.FaithfullyFlat R S]
    {ι : Type*} [Nonempty ι] : (fpqcTopology R).CoversTop fun _ : ι ↦ op S := by
  intro X
  let f : X.unop ⟶ .of R (X.unop ⊗[R] S) := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  refine (fpqcTopology R).superset_covering ?_ (generate_singleton_op_mem_fpqcTopology f ?_)
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact ⟨Classical.arbitrary ι, ⟨(CommAlgCat.ofHom Algebra.TensorProduct.includeRight).op⟩⟩
  · exact (RingHom.faithfullyFlat_algebraMap_iff (R := X.unop) (S := X.unop ⊗[R] S)).2 inferInstance

/-- Let `J` lie between the Zariski and the fpqc topology. A `J`-sheaf of sets having sections
locally for `J` has a section over a single faithfully flat extension of any given algebra `A`. -/
theorem exists_faithfullyFlat_nonempty (hZ : zariskiTopology R ≤ J) (hJ : J ≤ fpqcTopology R)
    (F : Sheaf J (Type v))
    (hF : J.CoversTop fun U : {U // Nonempty (F.obj.obj (op U))} ↦ U.val) (A : CommAlgCat.{u} R) :
    ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      Nonempty (F.obj.obj (op (op B))) := by
  obtain ⟨n, B, f, hf, hS⟩ := mem_fpqcTopology_iff.1 (hJ _ (hF (op A)))
  refine ⟨.of R (∀ i, B i), CommAlgCat.ofHom (AlgHom.pi fun i ↦ (f i).hom), hf, ?_⟩
  have := preservesFiniteProducts_of_isSheaf hZ ((isSheaf_iff_isSheaf_of_type J _).1 F.property)
  have hb := (opOp _ ⋙ F.obj).bijective_pi_map_of_bijective (F := forget (CommAlgCat.{u} R))
    (X := .of R (∀ i, B i)) (f := fun i ↦ CommAlgCat.ofHom (Pi.evalAlgHom R (fun i ↦ B i) i))
    Function.bijective_id
  choose U hU using hS
  exact ⟨(hb.surjective fun i ↦ F.obj.map (hU i).some.op (U i).property.some).choose⟩

end TauCeti.CommAlgCat

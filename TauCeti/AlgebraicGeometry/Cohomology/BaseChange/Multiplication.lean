/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Surjective
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Multiplication
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Multiplication of sections and base change

This file relates multiplication of global sections of `F` and `G` to that of `j^* F` and `j^* G`,
for `j : Z ⟶ X` over `Spec K ⟶ Spec R` (`CommSq.span_range_pullbackSections_tmulRight_eq_top`,
`CommSq.surjective_sectionsFunctor_μ_pullback`). Let now `R` be Noetherian, `X` quasi-compact with
affine diagonal and `F ⊗ G` quasi-coherent with `R`-flat stalks and finite cohomology. If the
degree-zero base change maps of `F` and of `G` and the multiplication are surjective over some
nonzero algebra over each residue field of `R` at a maximal ideal, then after every scalar extension
the degree-zero base change map of `F ⊗ G` is bijective and the multiplication is surjective
(`Scheme.Modules.bijective_cohomologyBaseChange_zero_tensor_of_forall_exists_surjective_μ`,
`Scheme.Modules.surjective_sectionsFunctor_μ_pullback_of_forall_exists_surjective_μ`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11, for base change.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Functor.LaxMonoidal (μ)

universe u

namespace CategoryTheory.CommSq

variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K] {X Z : Scheme.{u}}
  [X.Over (Spec (.of R))] [Z.Over (Spec (.of K))] {j : Z ⟶ X} {F G : X.Modules}
  (H : CommSq j (Z ↘ Spec (.of K)) (X ↘ Spec (.of R)) (Spec.algebraMap R K))

/-- If the degree-zero base change maps of `F` and `G` and the multiplication of global sections of
`j^* F` and `j^* G` are surjective, then the pullbacks of the products `a ⊗ b` of global sections
generate the global sections of `j^* (F ⊗ G)` over `K`. -/
theorem span_range_pullbackSections_tmulRight_eq_top
    (hF : Function.Surjective (cohomologyBaseChange H F 0))
    (hG : Function.Surjective (cohomologyBaseChange H G 0))
    (h : Function.Surjective (μ (sectionsFunctor ⊤) ((pullback j).obj F) ((pullback j).obj G))) :
    Submodule.span K (M := Γ((pullback j).obj (F ⊗ G), ⊤)) (Set.range fun p : Γ(F, ⊤) × Γ(G, ⊤) ↦
      j.pullbackSections (F ⊗ G) ⊤ (tmulRight F p.2 p.1)) = ⊤ := by
  refine ((Functor.OplaxMonoidal.δ (pullback j) F G).span_image_app_top_eq_top_iff _).mp <|
    .trans (congrArg (Submodule.span K) ?_)
      ((surjective_sectionsFunctor_μ_top_iff_span_image2_eq_top K
        ((H.surjective_cohomologyBaseChange_zero_iff_span F).mp hF)
        ((H.surjective_cohomologyBaseChange_zero_iff_span G).mp hG)).mp h)
  refine (Set.range_comp _ _).symm.trans (.trans ?_ (Set.image2_range _ _ _).symm)
  exact congrArg Set.range (funext fun p ↦ j.δ_app_pullbackSections_tmulRight F G p.2 p.1)

/-- **Surjective multiplication passes to a base change.** If the degree-zero base change map of
`F ⊗ G` and the multiplication of global sections of `F` and `G` are surjective, then so is the
multiplication of global sections of `j^* F` and `j^* G`. -/
theorem surjective_sectionsFunctor_μ_pullback
    (hFG : Function.Surjective (cohomologyBaseChange H (F ⊗ G) 0))
    (h : Function.Surjective (μ (sectionsFunctor ⊤) F G)) :
    Function.Surjective (μ (sectionsFunctor ⊤) ((pullback j).obj F) ((pullback j).obj G)) :=
  j.surjective_sectionsFunctor_μ_pullback F G (span_eq_top_of_sectionsBaseModule K _
    (span_range_pullbackSections_of_surjective_cohomologyBaseChange_zero H (F ⊗ G) hFG)) h

end CategoryTheory.CommSq

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [CompactSpace X] [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
  (F G : X.Modules) [(F ⊗ G).IsQuasicoherent]
  (hflat : ∀ x : X, Module.Flat R ((F ⊗ G).presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology (F ⊗ G) n))
  (h : ∀ (I : Ideal R) [I.IsMaximal], ∃ (K : Type u) (_ : CommRing K) (_ : Nontrivial K)
    (_ : Algebra R K) (_ : Algebra I.ResidueField K) (_ : IsScalarTower R I.ResidueField K)
    (Z : Scheme.{u}) (_ : Z.Over (Spec (.of K))) (j : Z ⟶ X)
    (H : IsPullback j (Z ↘ Spec (.of K)) (X ↘ Spec (.of R)) (Spec.algebraMap R K)),
    Function.Surjective (cohomologyBaseChange H.toCommSq F 0) ∧
    Function.Surjective (cohomologyBaseChange H.toCommSq G 0) ∧
    Function.Surjective (μ (sectionsFunctor ⊤) ((pullback j).obj F) ((pullback j).obj G)))
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R)) (Spec.algebraMap R R'))

include hflat hfin h H

/-- Let `X` be a quasi-compact scheme with affine diagonal over a Noetherian ring `R`, and `F ⊗ G`
quasi-coherent with stalks flat over `R` and finite cohomology. Suppose that the residue field of
every maximal ideal of `R` has a nonzero algebra `K` such that the degree-zero base change maps of
`F` and `G` to `K` and the multiplication of global sections of their pullbacks to `X ×_R K` are
surjective. Then the degree-zero base change map of `F ⊗ G` to every `R`-algebra is bijective. -/
theorem bijective_cohomologyBaseChange_zero_tensor_of_forall_exists_surjective_μ :
    Function.Bijective (cohomologyBaseChange H.toCommSq (F ⊗ G) 0) := by
  refine bijective_cohomologyBaseChange_zero_of_forall_surjective _ hflat hfin (fun I _ ↦ ?_) H
  obtain ⟨K, _, _, _, _, _, Z, _, j, HK, hF, hG, hμ⟩ := h I
  -- The products generate over `K`, so the base change map to `K`, hence to `κ(I)`, is surjective.
  have hsurj := (HK.toCommSq.surjective_cohomologyBaseChange_zero_iff_span (F ⊗ G)).mpr (eq_top_mono
    (Submodule.span_mono (Set.range_subset_iff.mpr fun _ ↦ Set.mem_range_self _))
    (HK.toCommSq.span_range_pullbackSections_tmulRight_eq_top hF hG hμ))
  obtain ⟨a, ha, hbij⟩ := exists_notMem_forall_bijective_cohomologyBaseChange (F ⊗ G) hflat hfin
    ⟨I, inferInstance⟩ HK hsurj
  exact (hbij I.ResidueField (isUnit_iff_ne_zero.mpr fun h₀ ↦
    ha (Ideal.algebraMap_residueField_eq_zero.mp h₀)) _ _ (.of_hasPullback _ _)).surjective

/-- In the situation of `bijective_cohomologyBaseChange_zero_tensor_of_forall_exists_surjective_μ`,
the multiplication of global sections of `g^* F` and `g^* G` is surjective for every base change
`g : Y ⟶ X` along a scalar extension of `R`. -/
theorem surjective_sectionsFunctor_μ_pullback_of_forall_exists_surjective_μ :
    Function.Surjective (μ (sectionsFunctor ⊤) ((pullback g).obj F) ((pullback g).obj G)) := by
  refine H.toCommSq.surjective_sectionsFunctor_μ_pullback
    (bijective_cohomologyBaseChange_zero_tensor_of_forall_exists_surjective_μ
      F G hflat hfin h H).surjective ?_
  -- It remains to treat `X` itself, where Nakayama's lemma applies.
  have : Module.Finite R Γ(F ⊗ G, ⊤) := have := hfin 0; .equiv (cohomologyZeroBaseLinearEquiv R X _)
  refine (surjective_sectionsFunctor_μ_top_iff_span_image2_eq_top R Submodule.span_univ
    Submodule.span_univ).mpr (Submodule.eq_top_of_forall_exists_baseChange_eq_top fun I _ ↦ ?_)
  obtain ⟨K, _, _, _, _, _, Z, _, j, HK, hF, hG, hμ⟩ := h I
  refine ⟨K, inferInstance, inferInstance, ?_, ?_⟩
  · refine Ideal.smul_top_ne_top_of_le_ker_algebraMap ?_
    rw [IsScalarTower.algebraMap_eq R I.ResidueField K, RingHom.ker_comp_of_injective _
      (algebraMap I.ResidueField K).injective, Ideal.ker_algebraMap_residueField]
  let e := globalSectionsBaseChangeLinearEquiv HK.toCommSq (F ⊗ G)
    (bijective_cohomologyBaseChange_zero_tensor_of_forall_exists_surjective_μ F G hflat hfin h HK)
  rw [← Submodule.map_eq_top_iff (e := e), Submodule.baseChange_span,
    ← Submodule.span_image_linearEquiv, eq_top_iff,
    ← HK.toCommSq.span_range_pullbackSections_tmulRight_eq_top hF hG hμ]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun _ ↦ ⟨_, ⟨_, ⟨_, Set.mem_univ _, _,
    Set.mem_univ _, rfl⟩, rfl⟩, globalSectionsBaseChangeLinearEquiv_one_tmul ..⟩)

end AlgebraicGeometry.Scheme.Modules

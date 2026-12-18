/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.RankLocus
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FiniteProjectiveModel

/-!
# Single-degree rank loci for higher direct images

The finite projective model of a proper family gives an open locus on the affine base where
the higher direct image in a chosen degree has the prescribed finite rank and the other degrees
vanish. The openness follows from `CochainComplex.isOpen_singleDegreeHomologyRankLocus`.
The rank and vanishing after affine base change follow from
`finite_projective_homology_extendScalars_of_forall_comap_mem_singleDegreeHomologyRankLocus`.
The comparison with the model holds separately for each Cartesian base change and
each degree.

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary 2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {A B : CommRingCat.{u}}

/-- For a ring map whose spectrum map has image in the rank locus, the comparison in each degree
identifies the chosen higher direct image with the sheaf of a finite projective module of the
prescribed rank and shows that the other degrees vanish. -/
theorem exists_tilde_iso_higherDirectImage_and_isZero_of_range_subset_singleDegreeHomologyRankLocus
    {X : Scheme.{u}} {f : X ⟶ Spec B} (M : X.Modules)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (φ : A ⟶ B)
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (hmodel : ∀ q : ℕ, Nonempty
      (((((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
        (Scheme.Modules.pullback (Spec.map φ)).mapHomologicalComplex (.up ℤ)).obj K).homology
          (q : ℤ)) ≅ (f.higherDirectImage q).obj M))
    (q r : ℕ) (h : Set.range (Spec.map φ) ⊆ K.singleDegreeHomologyRankLocus (q : ℤ) r) :
    (∃ N : ModuleCat.{u} B, Module.Finite B N ∧ Module.Projective B N ∧
      (∀ p : PrimeSpectrum B, rankAtStalk N p = r) ∧
      Nonempty (tilde N ≅ (f.higherDirectImage q).obj M)) ∧
      ∀ j : ℕ, j ≠ q → IsZero ((f.higherDirectImage j).obj M) := by
  let P := ((ModuleCat.extendScalars φ.hom).mapHomologicalComplex (.up ℤ)).obj K
  obtain ⟨hz, hf, hp, hr, _⟩ :=
    K.finite_projective_homology_extendScalars_of_forall_comap_mem_singleDegreeHomologyRankLocus
      hfin hproj φ.hom q r (fun I _ ↦ h ⟨⟨I, inferInstance⟩, rfl⟩)
  refine ⟨⟨P.homology q, hf, hp, hr, ?_⟩, ?_⟩
  · obtain ⟨e⟩ := hmodel q
    exact ⟨tildeHomologyPullbackIso K φ q ≪≫ e⟩
  · intro j hj
    obtain ⟨e⟩ := hmodel j
    have : Subsingleton (P.homology (j : ℤ)) := hz _ (by exact_mod_cast hj)
    exact IsZero.of_iso ((tilde.functor B).map_isZero (ModuleCat.isZero_of_subsingleton _))
      (tildeHomologyPullbackIso K φ j ≪≫ e).symm

/-- A proper family over a Noetherian affine base with finitely presented, base-flat coefficients
has an open single-degree rank locus. It is the fibre rank locus of a bounded finite projective
model. Every affine base change into it has finite locally free higher direct image of the
given rank in degree `q` and vanishing higher direct images in the other degrees. -/
theorem exists_open_higherDirectImage_singleDegreeRank_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsFinitePresentation] (hflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (q r : ℕ) :
    ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) (W : (Spec (.of R)).Opens),
      K.IsStrictlyGE 0 ∧ K.IsStrictlyLE b ∧
      (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
      K.ComputesHigherDirectImages (X ↘ Spec (.of R)) M ∧
      W.carrier = K.singleDegreeHomologyRankLocus (q : ℤ) r ∧
      ∀ {B : CommRingCat.{u}} (φ : CommRingCat.of R ⟶ B) {X' : Scheme.{u}}
        {g' : X' ⟶ X} {f' : X' ⟶ Spec B},
        IsPullback g' f' (X ↘ Spec (.of R)) (Spec.map φ) → Set.range (Spec.map φ) ⊆ W.carrier →
            (∃ N : ModuleCat.{u} B, Module.Finite B N ∧ Module.Projective B N ∧
              (∀ p : PrimeSpectrum B, rankAtStalk N p = r) ∧
              Nonempty (tilde N ≅
                (f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M))) ∧
            ∀ j : ℕ, j ≠ q → IsZero ((f'.higherDirectImage j).obj
              ((Scheme.Modules.pullback g').obj M)) := by
  obtain ⟨K, b, h₀, hb, hK, hmodel⟩ :=
    exists_finite_projective_complex_higherDirectImage_of_isProper M hflat
  let : K.IsStrictlyGE 0 := h₀
  let : K.IsStrictlyLE b := hb
  have hfin (i : ℤ) : Module.Finite R (K.X i) := (hK i).1
  have hproj (i : ℤ) : Module.Projective R (K.X i) := (hK i).2
  let W : (Spec (.of R)).Opens := ⟨K.singleDegreeHomologyRankLocus (q : ℤ) r,
    K.isOpen_singleDegreeHomologyRankLocus 0 b hfin hproj q r⟩
  refine ⟨K, b, W, h₀, hb, hK, hmodel, rfl, ?_⟩
  intro B φ X' g' f' H h
  exact exists_tilde_iso_higherDirectImage_and_isZero_of_range_subset_singleDegreeHomologyRankLocus
    (A := .of R) ((Scheme.Modules.pullback g').obj M) K φ hfin hproj (hmodel.nonempty_iso H) q r h

end TauCeti.AlgebraicGeometry

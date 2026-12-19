/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.ComplexPullback
import TauCeti.Algebra.Homology.ModuleCat.BaseChange
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso

/-!
# Local finite free models of affine complexes

A bounded complex of flat modules over a Noetherian ring with finitely generated
cohomology admits a finite projective model. Near any prime, all its terms become
finite free on a single principal open. Sheafification gives a finite free model
whose comparison map remains a quasi-isomorphism under arbitrary scheme pullback.
The same conclusion applies to an affine complex of quasi-coherent sheaves whose
complex of global sections satisfies the algebraic hypotheses.

## References

* D. Mumford, *Abelian Varieties*, §5.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}}

/-- A strictly perfect complex on an affine scheme becomes termwise free of finite rank on
a single principal neighborhood of each point. -/
theorem exists_finiteFree_pullback_of_isStrictlyPerfect
    (E : CochainComplex (Spec R).Modules ℤ) (hE : isStrictlyPerfect (Spec R) E)
    (p : PrimeSpectrum R) :
    ∃ s ∉ p.asIdeal,
      let A := CommRingCat.of (Localization.Away s)
      let f := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
      ∀ i, ∃ n : ℕ, Nonempty ((pullback f).obj (E.X i) ≅ SheafOfModules.free
        (R := (Spec A).ringCatSheaf) (ULift.{u} (Fin n))) := by
  obtain ⟨V, hp, hfree⟩ := exists_restrict_free_of_isStrictlyPerfect hE p
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hsV : PrimeSpectrum.basicOpen s ≤ V⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp V.is_open'
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
  have hf : Set.range f ⊆ V := by
    rintro _ ⟨q, rfl⟩
    exact hsV ((PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).le ⟨q, rfl⟩)
  have hfactor : Set.range f ⊆ Set.range V.ι := by simpa using hf
  let g := IsOpenImmersion.lift V.ι f hfactor
  have hgf : g ≫ V.ι = f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨s, (PrimeSpectrum.mem_basicOpen _ _).1 hps, fun i ↦ ?_⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := hfree i
  let := Fintype.ofFinite I
  let b : I ≃ ULift.{u} (Fin (Fintype.card I)) := (Fintype.equivFin I).trans Equiv.ulift.symm
  exact ⟨Fintype.card I, ⟨(pullbackCongr hgf).symm.app (E.X i) ≪≫
    (pullbackComp g V.ι).symm.app (E.X i) ≪≫
    (pullback g).mapIso (((restrictFunctorIsoPullback V.ι).app (E.X i)).symm ≪≫ e) ≪≫
    SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I ≪≫
    SheafOfModules.freeFunctor.mapIso b.toIso⟩⟩

/-- A bounded flat ring complex with finite cohomology over a Noetherian ring has a strictly
perfect associated-sheaf model, with its original degree bounds. The comparison map is a
quasi-isomorphism after arbitrary scheme pullback, including nonflat pullback. -/
theorem exists_strictlyPerfect_model_tilde [IsNoetherianRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hflat : ∀ i, Module.Flat R (K.X i)) (hK : ∀ i, Module.Finite R (K.homology i)) :
    ∃ (P : CochainComplex (Spec R).Modules ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      isStrictlyPerfect (Spec R) P ∧
      ∃ φ : P ⟶ (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj K),
        QuasiIso φ ∧ ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec R),
          QuasiIso (((pullback g).mapHomologicalComplex (.up ℤ)).map φ) := by
  obtain ⟨Q, ψ, hQa, hQb, hQ, hψ₀, hψ⟩ :=
    CochainComplex.exists_quasiIso_finite_projective K a b hflat hK
  let T := (tilde.functor R).mapHomologicalComplex (.up ℤ)
  refine ⟨T.obj Q,
    HomologicalComplex.map_isStrictlySupported Q (tilde.functor R)
      (ComplexShape.embeddingUpIntGE a),
    HomologicalComplex.map_isStrictlySupported Q (tilde.functor R)
      (ComplexShape.embeddingUpIntLE b),
    isStrictlyPerfect_tilde ((CochainComplex.bounded_iff _ Q).2 ⟨a, b, hQa, hQb⟩)
      (fun i ↦ (hQ i).1) (fun i ↦ (hQ i).2), T.map ψ, ?_, ?_⟩
  · exact HomologicalComplex.quasiIso_map_of_preservesHomology ψ (tilde.functor R)
  · intro Y g
    exact quasiIso_pullback_tilde_of_quasiIso_extendScalars ψ (fun B t ↦ hψ B t.hom) g

/-- A bounded flat complex with finite cohomology over a Noetherian ring has a finite free
sheaf model on a principal neighborhood of every prime, with the original degree bounds.
The comparison is a quasi-isomorphism and remains so after every scheme pullback. -/
theorem exists_finiteFree_model_tilde [IsNoetherianRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hflat : ∀ i, Module.Flat R (K.X i)) (hK : ∀ i, Module.Finite R (K.homology i))
    (p : PrimeSpectrum R) :
    ∃ s ∉ p.asIdeal,
      let A := CommRingCat.of (Localization.Away s)
      let f := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
      ∃ (P : CochainComplex (Spec A).Modules ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        (∀ i, ∃ n : ℕ, Nonempty (P.X i ≅ SheafOfModules.free
          (R := (Spec A).ringCatSheaf) (ULift.{u} (Fin n)))) ∧
        ∃ φ : P ⟶ ((pullback f).mapHomologicalComplex (.up ℤ)).obj
          (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj K),
          QuasiIso φ ∧ ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec A),
            QuasiIso (((pullback g).mapHomologicalComplex (.up ℤ)).map φ) := by
  obtain ⟨Q, hQa, hQb, hQ, ψ, _, hψ⟩ :=
    exists_strictlyPerfect_model_tilde K a b hflat hK
  obtain ⟨s, hs, hfree⟩ := exists_finiteFree_pullback_of_isStrictlyPerfect Q hQ p
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
  let F := (pullback f).mapHomologicalComplex (.up ℤ)
  refine ⟨s, hs, F.obj Q,
    HomologicalComplex.map_isStrictlySupported Q (pullback f) (ComplexShape.embeddingUpIntGE a),
    HomologicalComplex.map_isStrictlySupported Q (pullback f) (ComplexShape.embeddingUpIntLE b),
    hfree, F.map ψ, hψ _ f, ?_⟩
  intro Y g
  exact (NatIso.quasiIso_map_iff (Functor.mapHomologicalComplexCompIso (pullbackComp g f) _) ψ).2
    (hψ Y (g ≫ f))

/-- A bounded termwise quasi-coherent complex on an affine scheme whose global sections
are termwise flat and have finite cohomology admits the same local finite free model.
Its actual comparison map remains a quasi-isomorphism under arbitrary scheme pullback. -/
theorem exists_finiteFree_model_of_finite_homology [IsNoetherianRing R]
    (E : CochainComplex (Spec R).Modules ℤ) (a b : ℤ)
    [E.IsStrictlyGE a] [E.IsStrictlyLE b]
    (hqc : ∀ i, (E.X i).IsQuasicoherent)
    (hflat : ∀ i, Module.Flat R (moduleSpecΓFunctor.obj (E.X i)))
    (hE : ∀ i, Module.Finite R
      (((moduleSpecΓFunctor.mapHomologicalComplex (.up ℤ)).obj E).homology i))
    (p : PrimeSpectrum R) :
    ∃ s ∉ p.asIdeal,
      let A := CommRingCat.of (Localization.Away s)
      let f := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
      ∃ (P : CochainComplex (Spec A).Modules ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        (∀ i, ∃ n : ℕ, Nonempty (P.X i ≅ SheafOfModules.free
          (R := (Spec A).ringCatSheaf) (ULift.{u} (Fin n)))) ∧
        ∃ φ : P ⟶ ((pullback f).mapHomologicalComplex (.up ℤ)).obj E,
          QuasiIso φ ∧ ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec A),
            QuasiIso (((pullback g).mapHomologicalComplex (.up ℤ)).map φ) := by
  let K : CochainComplex (ModuleCat.{u} R) ℤ :=
    (moduleSpecΓFunctor.mapHomologicalComplex (.up ℤ)).obj E
  have : K.IsStrictlyGE a := HomologicalComplex.map_isStrictlySupported E moduleSpecΓFunctor
    (ComplexShape.embeddingUpIntGE a)
  have : K.IsStrictlyLE b := HomologicalComplex.map_isStrictlySupported E moduleSpecΓFunctor
    (ComplexShape.embeddingUpIntLE b)
  obtain ⟨s, hs, P, hPa, hPb, hfree, φ, hφ, hbase⟩ :=
    exists_finiteFree_model_tilde K a b hflat hE p
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
  let F := (pullback f).mapHomologicalComplex (.up ℤ)
  let e := tildeΓComplexIso E hqc
  have := hφ
  refine ⟨s, hs, P, hPa, hPb, hfree, φ ≫ F.map e.hom, inferInstance, ?_⟩
  intro Y g
  have := hbase Y g
  rw [Functor.map_comp]
  infer_instance

end AlgebraicGeometry.Scheme.Modules

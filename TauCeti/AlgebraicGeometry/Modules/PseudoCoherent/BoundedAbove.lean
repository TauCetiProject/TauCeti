/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Complex
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution

/-!
# Pseudo-coherence of bounded above affine complexes

Two sufficient criteria for an object of `D(𝒪_{Spec R})` to be pseudo-coherent:

* `CochainComplex.isPseudoCoherentComplex_Q_obj_of_finite_homology`: for `R` Noetherian, a complex
  of quasi-coherent sheaves whose complex of global sections has bounded above and finitely
  generated cohomology represents a pseudo-coherent derived object.
* `CochainComplex.isPseudoCoherentComplex_Q_obj_tilde_of_finite_projective`: for any commutative
  ring `R`, the sheafification `P~` of a bounded above complex `P` of finitely generated projective
  `R`-modules represents a pseudo-coherent derived object.

## References

* [Stacks: Section 36.10](https://stacks.math.columbia.edu/tag/08E4), in particular
  Lemmas 36.10.2 and 36.10.3, on pseudo-coherent complexes on affine schemes.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace CochainComplex

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.PseudoCoherence

universe u w

/-- A termwise quasi-coherent complex on a Noetherian affine scheme represents a pseudo-coherent
derived object if the cohomology of its global sections is bounded above and finitely generated
in each degree. This is a sufficient affine criterion (Stacks, Lemmas 36.10.2 and 36.10.3).
Neither termwise flatness nor a lower degree bound is needed. -/
theorem isPseudoCoherentComplex_Q_obj_of_finite_homology
    {R : CommRingCat.{u}} [IsNoetherianRing R] [HasDerivedCategory.{w} (Spec R).Modules]
    (E : CochainComplex (Spec R).Modules ℤ) (b : ℤ)
    [CochainComplex.IsLE ((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (.up ℤ) |>.obj E) b]
    (hqc : ∀ i, (E.X i).IsQuasicoherent)
    (hE : ∀ i, Module.Finite R
      (((moduleSpecΓFunctor.mapHomologicalComplex (.up ℤ)).obj E).homology i)) :
    IsPseudoCoherentComplex (Q.obj E) := by
  let K : CochainComplex (ModuleCat.{u} R) ℤ :=
    (moduleSpecΓFunctor.mapHomologicalComplex (.up ℤ)).obj E
  have : K.IsLE b := inferInstanceAs (CochainComplex.IsLE
    ((moduleSpecΓFunctor (R := R)).mapHomologicalComplex (.up ℤ) |>.obj E) b)
  obtain ⟨L, ψ, hL, hψ, hterms⟩ := CochainComplex.exists_quasiIso_finite_free K b hE
  let T := (tilde.functor R).mapHomologicalComplex (.up ℤ)
  let P : CochainComplex (Spec R).Modules ℤ := T.obj L
  let φ : P ⟶ E := T.map ψ ≫ (tildeΓComplexIso E hqc).hom
  have : QuasiIso (T.map ψ) := HomologicalComplex.quasiIso_map_of_preservesHomology ψ _
  have : QuasiIso φ := by dsimp only [φ]; infer_instance
  have : P.IsStrictlyLE b := HomologicalComplex.map_isStrictlySupported L (tilde.functor R)
    (ComplexShape.embeddingUpIntLE b)
  refine (P.isPseudoCoherentComplex_Q_obj_of_finite_free b fun i ↦ ?_).of_iso
    (asIso (Q.map φ))
  obtain ⟨hf, hm⟩ := hterms i
  let ι := Module.Free.ChooseBasisIndex R (L.X i)
  let basis := Module.Free.chooseBasis R (L.X i)
  exact ⟨ι, inferInstance, ⟨(tilde.functor R).mapIso basis.repr.toModuleIso ≪≫ tildeFinsupp ι⟩⟩

/-- On `Spec R`, a bounded above complex `P` of finitely generated projective `R`-modules
represents, through `M ↦ M~`, a pseudo-coherent object of `D(𝒪_{Spec R})` (compare Stacks,
Lemma 36.10.2, Tag 08E7). The terms of `P~` need only be locally free of finite rank, not free. -/
theorem isPseudoCoherentComplex_Q_obj_tilde_of_finite_projective {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (Spec R).Modules] (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) :
    IsPseudoCoherentComplex (Q.obj (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj P)) := by
  obtain ⟨L, ⟨e⟩, hL, hterms⟩ := P.exists_homotopyEquiv_finite_free b hP
  let T := (tilde.functor R).mapHomologicalComplex (.up ℤ)
  have : QuasiIso (T.map e.hom) := HomologicalComplex.quasiIso_map_of_preservesHomology e.hom _
  let L' : CochainComplex (Spec R).Modules ℤ := T.obj L
  have : L'.IsStrictlyLE b := HomologicalComplex.map_isStrictlySupported L
    (tilde.functor R) (ComplexShape.embeddingUpIntLE b)
  refine (L'.isPseudoCoherentComplex_Q_obj_of_finite_free b fun i ↦ ?_).of_iso
    (asIso (Q.map (T.map e.hom))).symm
  obtain ⟨hf, hm⟩ := hterms i
  exact ⟨Module.Free.ChooseBasisIndex R (L.X i), inferInstance,
    ⟨(tilde.functor R).mapIso (Module.Free.chooseBasis R (L.X i)).repr.toModuleIso ≪≫
      tildeFinsupp _⟩⟩

end CochainComplex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.Algebra.Homology.ModuleCat.PseudoCoherent
public import TauCeti.Algebra.Homology.ModuleCat.TorAmplitude
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.Embedding.TruncLE
import TauCeti.Algebra.Homology.ModuleCat.FiberVanishing
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Finite projective models from residue-field bounds

A pseudo-coherent complex over a commutative ring whose derived maximal residue fibres
have cohomology in a common interval admits a finite projective model in that interval.
Fibre vanishing gives exactness outside the interval and projectivity at the truncation
boundaries, over any commutative ring. Over a Noetherian ring, bounded finitely generated
cohomology gives pseudo-coherence by
`DerivedCategory.isPseudoCoherent_iff_boundedAbove_finite_homology`. The Tor bound is
still needed for perfection.

## References

* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V) (residue-field criterion).
* [Stacks Project, Tag 0658](https://stacks.math.columbia.edu/tag/0658) (prescribed bounds).
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti

universe u w

namespace CochainComplex

variable {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{u} R) ℤ)

/-- A complex of finite projectives whose termwise reductions to all maximal residue fields
have cohomology in `[a, b]` has a finite projective model supported in `[a, b]`. -/
theorem exists_finite_projective_model_of_fiber_vanishing
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {a b : ℤ}
    [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)]
    (h : ∀ (m : Ideal R) [m.IsMaximal] (i : ℤ), i < a ∨ b < i → Subsingleton
      (((complexBaseChange (algebraMap R m.ResidueField)).obj P).homology i)) :
    ∃ L : CochainComplex (ModuleCat.{u} R) ℤ,
      L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
        (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        Nonempty (Q.obj L ≅ Q.obj P) := by
  let U := P.truncLE b
  have hterms := P.finite_projective_truncLE_of_fiber_vanishing b
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
    (fun m _ ↦ h m (b + 1) (Or.inr (by lia)))
  have (i : ℤ) : Module.Finite R (U.X i) := (hterms i).1
  have (i : ℤ) : Module.Projective R (U.X i) := (hterms i).2
  have hex (i : ℤ) (hi : i < a ∨ b < i) : P.ExactAt i := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
    exact P.subsingleton_homology_of_forall_subsingleton (i := i - 1) (k := i + 1)
      (by simp) (by simp) (fun m _ ↦ h m i hi)
  have : P.IsGE a := (P.isGE_iff a).2 fun i hi ↦ hex i (Or.inl hi)
  have : P.IsLE b := (P.isLE_iff b).2 fun i hi ↦ hex i (Or.inr hi)
  have : QuasiIso (P.ιTruncLE b) := inferInstance
  let e : Q.obj U ≅ Q.obj P := asIso (Q.map (P.ιTruncLE b))
  have : U.IsGE a := (isGE_Q_obj_iff U a).1 (TStructure.t.isGE_of_iso e.symm a)
  refine ⟨U.truncGE a, inferInstance, inferInstance, ?_,
    ⟨(asIso (Q.map (U.πTruncGE a))).symm ≪≫ e⟩⟩
  by_cases hab : b < a
  · intro i
    have hz : IsZero ((U.truncGE a).X i) := by
      by_cases hi : i < a
      · exact (U.truncGE a).isZero_of_isStrictlyGE a i hi
      · exact (U.truncGE a).isZero_of_isStrictlyLE b i (by lia)
    have := ModuleCat.subsingleton_of_isZero hz
    exact ⟨inferInstance, inferInstance⟩
  have hU (m : Ideal R) [m.IsMaximal] : Subsingleton
      (((complexBaseChange (algebraMap R m.ResidueField)).obj U).homology (a - 1)) := by
    let F := ModuleCat.extendScalars (algebraMap R m.ResidueField)
    let φ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (P.ιTruncLE b)
    have hIso (i : ℤ) (hi : i < b) : IsIso (φ.f i) := by
      have : IsIso ((P.ιTruncLE b).f i) :=
        P.isIso_ιTruncLE_f (ComplexShape.embeddingUpIntLE b) (i := (b - i).toNat) (by simp; lia)
          (by rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff]; lia)
      change IsIso (F.map ((P.ιTruncLE b).f i))
      infer_instance
    -- The two incoming terms suffice for the map on opcycles to be an isomorphism.
    let ψ := (HomologicalComplex.shortComplexFunctor _ _ (a - 1)).map φ
    have : IsIso ψ.τ₁ := by
      change IsIso (φ.f ((ComplexShape.up ℤ).prev (a - 1)))
      exact hIso _ (by simp; lia)
    have : IsIso ψ.τ₂ := hIso (a - 1) (by lia)
    have hmono : Mono (HomologicalComplex.homologyMap φ (a - 1)) :=
      ShortComplex.mono_homologyMap_of_mono_opcyclesMap' ψ
        (inferInstance : Mono (ShortComplex.opcyclesMap ψ))
    have := h m (a - 1) (Or.inl (by lia))
    exact ((ModuleCat.mono_iff_injective _).1 hmono).subsingleton
  exact U.finite_projective_truncGE_of_fiber_vanishing a
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) hU

end CochainComplex

namespace TauCeti.DerivedDeRham

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {K : DerivedCategory (ModuleCat.{u} R)} {a b : ℤ}

/-- A pseudo-coherent object whose derived maximal residue fibres have cohomology in
`[a, b]` admits a finite projective representative supported in `[a, b]`. -/
theorem IsPseudoCoherent.exists_finite_projective_model_of_residueField
    (hK : IsPseudoCoherent R K)
    (h : ∀ (m : Ideal R) [m.IsMaximal] (i : ℤ), i < a ∨ b < i →
      IsZero ((homologyFunctor (ModuleCat.{u} R) i).obj
        (((derivedTensor (ModuleCat.{u} R)).obj K).obj
          ((singleFunctor _ 0).obj (ModuleCat.of R m.ResidueField))))) :
    ∃ L : CochainComplex (ModuleCat.{u} R) ℤ,
      L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
        (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        Nonempty (Q.obj L ≅ K) := by
  obtain ⟨P, c, _, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff_exists_finite_projective K).1 hK
  have (i : ℤ) : Module.Finite R (P.X i) := (hterms i).1
  have (i : ℤ) : Module.Projective R (P.X i) := (hterms i).2
  have : P.IsKFlat :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P c fun _ ↦ inferInstance
  obtain ⟨L, ha, hb, hL, ⟨eL⟩⟩ :=
    P.exists_finite_projective_model_of_fiber_vanishing (a := a) (b := b)
      (fun m _ i hi ↦ by
        let f := algebraMap R m.ResidueField
        let eN := (singleFunctor (ModuleCat.{u} R) 0).mapIso
          (ModuleCat.restrictScalarsAlgebraMapIso (S := m.ResidueField) m.ResidueField)
        let eH := (homologyFunctor _ i).mapIso
          ((((derivedTensor _).mapIso e).app _) ≪≫ ((derivedTensor _).obj K).mapIso eN)
        exact ModuleCat.subsingleton_of_isZero
          ((ModuleCat.restrictScalars f).isZero_of_isZero_obj
            ((h m i hi).of_iso (f.restrictScalarsHomologyComplexBaseChangeIso P i ≪≫ eH))))
  exact ⟨L, ha, hb, hL, ⟨eL ≪≫ e⟩⟩

/-- On a pseudo-coherent object, testing Tor amplitude on the maximal residue fields suffices. -/
theorem IsPseudoCoherent.torAmplitude_iff_residueField (hK : IsPseudoCoherent R K) :
    torAmplitude (ModuleCat.{u} R) a b K ↔
      ∀ (m : Ideal R) [m.IsMaximal] (i : ℤ), i < a ∨ b < i →
        IsZero ((homologyFunctor (ModuleCat.{u} R) i).obj
          (((derivedTensor (ModuleCat.{u} R)).obj K).obj
            ((singleFunctor _ 0).obj (ModuleCat.of R m.ResidueField)))) := by
  constructor
  · intro h m _ i hi
    exact torAmplitude_iff.1 h _ i hi
  · intro h
    obtain ⟨L, _, _, hterms, ⟨e⟩⟩ := hK.exists_finite_projective_model_of_residueField h
    have (i : ℤ) : Module.Projective R (L.X i) := (hterms i).2
    exact (torAmplitude _ a b).prop_of_iso e (torAmplitude_Q_obj_of_flat L)

/-- Over any commutative ring, a complex is perfect exactly when it is pseudo-coherent
and has finite Tor amplitude. -/
theorem isPerfect_iff_isPseudoCoherent_and_finiteTorAmplitude :
    IsPerfect R K ↔ IsPseudoCoherent R K ∧ finiteTorAmplitude (ModuleCat.{u} R) K := by
  constructor
  · exact fun hK ↦ ⟨hK.isPseudoCoherent, hK.finiteTorAmplitude⟩
  · rintro ⟨hK, hTor⟩
    obtain ⟨a, b, habt⟩ := finiteTorAmplitude_iff.1 hTor
    obtain ⟨L, ha, hb, hterms, e⟩ := hK.exists_finite_projective_model_of_residueField
      ((hK.torAmplitude_iff_residueField).1 habt)
    exact (isPerfect_iff K).2 ⟨L, a, b, ha, hb, fun i ↦ (hterms i).1, fun i ↦ (hterms i).2, e⟩

end TauCeti.DerivedDeRham

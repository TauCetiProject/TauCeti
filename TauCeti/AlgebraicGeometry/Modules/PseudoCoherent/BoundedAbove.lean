/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Complex
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Category.ModuleCat.Localization
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution
import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution.LocalizationSpan
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Pseudo-coherence of bounded above affine complexes

Three sufficient criteria for an object of `D(𝒪_{Spec R})` to be pseudo-coherent:

* `CochainComplex.isPseudoCoherentComplex_Q_obj_tilde_of_finite_free`: for any commutative ring
  `R`, the sheafification `L~` of a bounded above complex `L` of finite free `R`-modules
  represents a pseudo-coherent derived object.
* `CochainComplex.isPseudoCoherentComplex_Q_obj_of_finite_homology`: for `R` Noetherian, a complex
  of quasi-coherent sheaves whose complex of global sections has bounded above and finitely
  generated cohomology represents a pseudo-coherent derived object.
* `CochainComplex.isPseudoCoherentComplex_Q_obj_tilde_of_finite_projective`: for any commutative
  ring `R`, the sheafification `P~` of a bounded above complex `P` of finitely generated projective
  `R`-modules represents a pseudo-coherent derived object.

Conversely, every pseudo-coherent object of `D(𝒪_{Spec R})` is of this form:

* `TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex.exists_iso_Q_obj_tilde`: a
  pseudo-coherent object of `D(𝒪_{Spec R})` is represented by the sheafification `L~` of a bounded
  above complex `L` of finite free `R`-modules.
* `TauCeti.AlgebraicGeometry.PseudoCoherence.isPseudoCoherentComplex_affine_iff`: an object of
  `D(𝒪_{Spec R})` is pseudo-coherent exactly when it is represented by the sheafification of a
  bounded above complex of finitely generated projective `R`-modules.

The converse is a gluing argument. A pseudo-coherent object `K` has quasi-coherent cohomology, so
it is `M~` for a complex `M` of `R`-modules (`DQCoh.affineEquiv`). On every basic open `D(g)`
contained in an open on which `K` has a local model, the global sections of that model are a
bounded above complex of finite free `R_g`-modules, which the full faithfulness of `N ↦ N~` on
`D(R_g)` identifies with `M_g` up to quasi-isomorphism. Finite free models of complexes of modules
glue along standard open covers (`CochainComplex.exists_quasiIso_finite_free_of_localizationSpan`).

## References

* [Stacks: Section 36.10](https://stacks.math.columbia.edu/tag/08E4), in particular
  Lemmas 36.10.1, 36.10.2 and 36.10.3, on pseudo-coherent complexes on affine schemes.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace CochainComplex

open AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry.PseudoCoherence

universe u w

/-- On `Spec R`, the sheafification of a bounded above complex of finite free `R`-modules
represents a pseudo-coherent derived object. -/
theorem isPseudoCoherentComplex_Q_obj_tilde_of_finite_free {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (Spec R).Modules] (L : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    [L.IsStrictlyLE b] (hL : ∀ i, Module.Free R (L.X i) ∧ Module.Finite R (L.X i)) :
    IsPseudoCoherentComplex (Q.obj (((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj L)) := by
  let P : CochainComplex (Spec R).Modules ℤ :=
    ((tilde.functor R).mapHomologicalComplex (.up ℤ)).obj L
  have : P.IsStrictlyLE b := HomologicalComplex.map_isStrictlySupported L (tilde.functor R)
    (ComplexShape.embeddingUpIntLE b)
  apply P.isPseudoCoherentComplex_Q_obj_of_finite_free b
  intro i
  obtain ⟨hf, hm⟩ := hL i
  exact ⟨Module.Free.ChooseBasisIndex R (L.X i), inferInstance,
    ⟨(tilde.functor R).mapIso (Module.Free.chooseBasis R (L.X i)).repr.toModuleIso ≪≫
      tildeFinsupp _⟩⟩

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
  exact (L.isPseudoCoherentComplex_Q_obj_tilde_of_finite_free b hterms).of_iso
    (asIso (Q.map (T.map e.hom))).symm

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
  exact (L.isPseudoCoherentComplex_Q_obj_tilde_of_finite_free b hterms).of_iso (asIso (Q.map φ))

end CochainComplex

namespace TauCeti.AlgebraicGeometry.PseudoCoherence

open _root_.AlgebraicGeometry Scheme.Modules Coherent

universe u w w'

variable {A : CommRingCat.{u}}

/-- **The local step.** Let `g ∈ A` and let `k : Spec A_g ⟶ Spec A` be the inclusion of the basic
open `D(g)`. If the restriction to `Spec A_g` of the sheafification `M~` of a complex `M` of
`A`-modules is isomorphic in `D(𝒪_{Spec A_g})` to a bounded above complex of free modules of finite
rank, then the localization `M_g` receives a quasi-isomorphism from a bounded above complex of
finitely generated projective (indeed free) `A_g`-modules: the global sections of that complex. -/
private theorem exists_quasiIso_localizedModule (g : A) (M : CochainComplex (ModuleCat.{u} A) ℤ)
    [HasDerivedCategory.{w} (Spec (.of (Localization.Away g))).Modules]
    (P : CochainComplex (Spec (.of (Localization.Away g))).Modules ℤ) (b : ℤ) [P.IsStrictlyLE b]
    (hP : ∀ i, ∃ ι : Type u, Finite ι ∧ Nonempty (P.X i ≅
      SheafOfModules.free (R := (Spec (.of (Localization.Away g))).ringCatSheaf) ι))
    [HasDerivedCategory.{w'} (Spec A).Modules]
    (e : (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))).derivedRestrict.obj
      (Q.obj (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj M)) ≅ Q.obj P) :
    ∃ (L : CochainComplex (ModuleCat.{u} (Localization.Away g)) ℤ) (bL : ℤ)
      (ψ : L ⟶ ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
        _).obj M), L.IsStrictlyLE bL ∧ QuasiIso ψ ∧
        ∀ i, Module.Projective (Localization.Away g) (L.X i) ∧
          Module.Finite (Localization.Away g) (L.X i) := by
  let B : CommRingCat.{u} := .of (Localization.Away g)
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap A (Localization.Away g))
  let := HasDerivedCategory.standard (ModuleCat.{u} B)
  -- the restriction of `N~` to `Spec A_g` is `N_g~`, naturally in the `A`-module `N`
  let η : tilde.functor A ⋙ restrictFunctor (Spec.map φ) ≅
      ModuleCat.localizedModuleFunctor (Submonoid.powers g) ⋙ tilde.functor B :=
    Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback (Spec.map φ)) ≪≫
      tildeFunctorCompPullbackIso φ ≪≫
      Functor.isoWhiskerRight
        (ModuleCat.localizedModuleFunctorIsoExtendScalars.{u, u} (Submonoid.powers g)).symm _
  have hqc (i : ℤ) : (P.X i).IsQuasicoherent := by
    obtain ⟨ι, -, ⟨e'⟩⟩ := hP i
    exact (isQuasicoherent _).prop_of_iso e'.symm
      ((isQuasicoherent_iff_isIso_fromTildeΓ _).2 inferInstance)
  -- the complex of global sections of `P` consists of finite free `A_g`-modules
  let L : CochainComplex (ModuleCat.{u} B) ℤ :=
    (moduleSpecΓFunctor (R := B)).mapHomologicalComplex (.up ℤ) |>.obj P
  have : L.IsStrictlyLE b := HomologicalComplex.map_isStrictlySupported P moduleSpecΓFunctor
    (ComplexShape.embeddingUpIntLE b)
  have hL (i : ℤ) : Module.Free B (L.X i) ∧ Module.Finite B (L.X i) := by
    obtain ⟨ι, hι, ⟨e'⟩⟩ := hP i
    let f := (moduleSpecΓFunctor.mapIso e' ≪≫ moduleSpecΓFunctorFreeIso ι).toLinearEquiv
    exact ⟨Module.Free.of_equiv f.symm, Module.Finite.equiv f.symm⟩
  -- in `D(A_g)`, `L` and `M_g` become isomorphic, since `M ↦ M~` is fully faithful on `D(A_g)`
  let F := (tilde.functor B).mapDerivedCategory
  let e' : F.obj (Q.obj L) ≅ F.obj (Q.obj
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex _).obj M)) :=
    (tilde.functor B).mapDerivedCategoryFactors.app L ≪≫ Q.mapIso (tildeΓComplexIso P hqc) ≪≫
      e.symm ≪≫ (restrictFunctor (Spec.map φ)).mapDerivedCategoryFactors.app _ ≪≫
      Q.mapIso ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app M ≪≫
        (NatIso.mapHomologicalComplex η _).app M ≪≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app M).symm) ≪≫
      ((tilde.functor B).mapDerivedCategoryFactors.app _).symm
  have (i : ℤ) : Projective (L.X i) := have := (hL i).1; inferInstance
  have : L.IsKProjective := CochainComplex.isKProjective_of_projective L b
  obtain ⟨ψ, hψ⟩ := CochainComplex.IsKProjective.Q_map_surjective L _
    ((fullyFaithfulMapDerivedCategoryTildeFunctor B).preimageIso e').hom
  refine ⟨L, b, ψ, inferInstance, ?_, fun i ↦ ⟨?_, (hL i).2⟩⟩
  · rw [← isIso_Q_map_iff_quasiIso, hψ]
    infer_instance
  · have := (hL i).1
    infer_instance

variable [HasDerivedCategory.{w} (Spec A).Modules]

/-- **Pseudo-coherent complexes on an affine scheme are global** (Stacks, Lemma 36.10.2,
Tag 08E7). A pseudo-coherent object `K` of `D(𝒪_{Spec A})` is represented by the sheafification
`P~` of a bounded above complex `P` of finite free `A`-modules.

By definition such a model exists only locally. Since `K` has quasi-coherent cohomology, it is
`M~` for a complex `M` of `A`-modules (`DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff`).
On a basic open `D(g)` inside an open carrying a local model, the full faithfulness of
`M ↦ M~` on `D(A_g)` turns the local model into a finite free model of `M_g`, and finite free
models of complexes of modules glue along standard open covers
(`CochainComplex.exists_quasiIso_finite_free_of_localizationSpan`). -/
theorem IsPseudoCoherentComplex.exists_iso_Q_obj_tilde {K : DerivedCategory (Spec A).Modules}
    (h : IsPseudoCoherentComplex K) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ), P.IsStrictlyLE b ∧
      (∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) ∧
      Nonempty (Q.obj (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj P) ≅ K) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let T := (tilde.functor A).mapHomologicalComplex (.up ℤ)
  -- `K` has quasi-coherent cohomology, so it is `M~` for a complex `M` of `A`-modules
  obtain ⟨M', ⟨e⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff K).2
    (DQCoh.of_isPseudoCoherentComplex h)
  let M := Q.objPreimage M'
  let eK : Q.obj (T.obj M) ≅ K := ((tilde.functor A).mapDerivedCategoryFactors.app M).symm ≪≫
    (tilde.functor A).mapDerivedCategory.mapIso (Q.objObjPreimageIso M') ≪≫ e
  -- the elements `g` such that `M_g` has a finite projective model
  let s : Set A := {g | ∃ (L : CochainComplex (ModuleCat.{u} (Localization.Away g)) ℤ) (bL : ℤ)
    (ψ : L ⟶ ((ModuleCat.localizedModuleFunctor (Submonoid.powers g)).mapHomologicalComplex
      _).obj M), L.IsStrictlyLE bL ∧ QuasiIso ψ ∧
      ∀ i, Module.Projective (Localization.Away g) (L.X i) ∧
        Module.Finite (Localization.Away g) (L.X i)}
  -- every point of `Spec A` lies in a basic open `D(g)` with `g ∈ s`
  have key (x : Spec A) : ∃ g ∈ s, g ∉ x.asIdeal := by
    obtain ⟨U, hx, P, ⟨n, hn⟩, hfree, ⟨e'⟩⟩ := isPseudoCoherentComplex_iff.1 h x
    obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.1 PrimeSpectrum.isBasis_basic_opens hx
    let k := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))
    have hk : Set.range k ⊆ U := by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_localizationAway]
      exact hgU
    let := HasDerivedCategory.standard U.toScheme.Modules
    let := HasDerivedCategory.standard (Spec (.of (Localization.Away g))).Modules
    -- restrict the local model from `U` to `Spec A_g`
    obtain ⟨P', ⟨b, hb⟩, hfree', ⟨e''⟩⟩ :=
      IsPseudoCoherentComplex.exists_iso_derivedRestrict_restrict U.ι
        (IsOpenImmersion.lift U.ι k (by rwa [Scheme.Opens.range_ι])) k
        (IsOpenImmersion.lift_fac _ _ _) ⟨n, hn⟩ hfree e'
    exact ⟨g, exists_quasiIso_localizedModule g M P' b hfree'
      (k.derivedRestrict.mapIso eK ≪≫ e''), hxg⟩
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hgs, hgm⟩ := key ⟨m, hm.isPrime⟩
    exact hgm (hle (Ideal.subset_span hgs))
  obtain ⟨P, φ, b, hP, hφ, hfree⟩ :=
    CochainComplex.exists_quasiIso_finite_free_of_localizationSpan s hs M fun _ hg ↦ hg
  have : QuasiIso (T.map φ) := HomologicalComplex.quasiIso_map_of_preservesHomology φ _
  exact ⟨P, b, hP, hfree, ⟨asIso (Q.map (T.map φ)) ≪≫ eK⟩⟩

/-- **Pseudo-coherent complexes on an affine scheme** (Stacks, Lemmas 36.10.1 and 36.10.2,
Tag 08E7). An object `K` of `D(𝒪_{Spec A})` is pseudo-coherent exactly when it is represented by
the sheafification `P~` of a bounded above complex `P` of finitely generated projective
`A`-modules. The complex `P` may moreover be taken with free terms
(`IsPseudoCoherentComplex.exists_iso_Q_obj_tilde`). -/
theorem isPseudoCoherentComplex_affine_iff (K : DerivedCategory (Spec A).Modules) :
    IsPseudoCoherentComplex K ↔
      ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ), P.IsStrictlyLE b ∧
        (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧
        Nonempty (Q.obj (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj P) ≅ K) := by
  refine ⟨fun h ↦ ?_, fun ⟨P, b, hP, hfin, ⟨e⟩⟩ ↦
    (P.isPseudoCoherentComplex_Q_obj_tilde_of_finite_projective b hfin).of_iso e⟩
  obtain ⟨P, b, hP, hfree, he⟩ := h.exists_iso_Q_obj_tilde
  exact ⟨P, b, hP, fun i ↦ have := (hfree i).1; ⟨(hfree i).2, inferInstance⟩, he⟩

end TauCeti.AlgebraicGeometry.PseudoCoherence

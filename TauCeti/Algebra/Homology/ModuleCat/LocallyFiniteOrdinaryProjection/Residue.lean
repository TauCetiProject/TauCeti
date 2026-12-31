/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.LocallyFiniteOrdinaryProjection
public import TauCeti.Algebra.Homology.ModuleCat.Minimal.Residue
import TauCeti.Algebra.Homology.ModuleCat.Minimal.CompleteFlat
import TauCeti.LinearAlgebra.End.AdicLocallyFinite.BaseChange

/-!
# Locally finite endomorphisms of complete flat complexes and residual homology

Let `(R, 𝔪, k)` be a local ring and `C` a complex of `R`-modules with a chain endomorphism `T`.
Local finiteness of `T` (`HomologicalComplex.Hom.IsLocallyFinite`) asks that each component of `T`
be locally finite for `𝔪`. It depends on the chosen complex and not only on its homotopy type, but
it is controlled by the homology of the reduction `k ⊗_R C`:

* if `T` is locally finite, then every orbit of each endomorphism `Hᵢ(k ⊗_R T)` spans a
  finite-dimensional subspace; more generally this holds for the reduction to any noetherian
  `R`-algebra `S` and local finiteness for the kernel of `R → S`
  (`HomologicalComplex.Hom.IsLocallyFinite.isLocallyFinite_homologyMap_extendScalars`);
* if `R` is noetherian and `C` is *minimal* (`HomologicalComplex.IsMinimal`), the converse holds
  (`HomologicalComplex.IsMinimal.isLocallyFinite_iff`), because `k ⊗_R C` then has zero
  differentials and local finiteness is detected modulo `𝔪`.

Combined with the minimal deformation retracts of complete flat complexes
(`HomologicalComplex.exists_isMinimal_homotopyEquiv_of_flat`), this gives Pilloni's
characterisation of locally finite endomorphisms
(`HomologicalComplex.exists_isLocallyFinite_homotopy_iff`), with representatives taken up to
homotopy equivalence: over a noetherian local ring, a chain endomorphism `T` of a complex of flat
`𝔪`-adically complete modules with finitely many nonzero terms corresponds, under a homotopy
equivalence and up to homotopy, to a locally finite chain endomorphism of another such complex
exactly when every `Hᵢ(k ⊗_R T)` is locally finite. A suitable representative is the transfer
`e⁻¹ ∘ T ∘ e` of `T` along a homotopy equivalence `e` from a minimal complex
(`HomologicalComplex.IsMinimal.isLocallyFinite_comp_comp_iff`). For a K-flat cochain complex, for
instance a bounded-above complex of flat modules, `k ⊗_R C` computes the derived reduction
`C ⊗ᴸ_R k`, so the criterion is the local finiteness of the endomorphisms of `Hⁱ(C ⊗ᴸ_R k)`
induced by `T`
(`HomologicalComplex.isLocallyFinite_homologyFunctor_map_derivedExtendScalars_iff`).

A locally finite representative is what the ordinary projector of complexes
(`HomologicalComplex.Hom.IsLocallyFinite.ordinaryProjection`) needs; the transfer to a minimal
complex replaces the terms of `C`, which may have infinite rank, by terms whose reductions are the
residual homology of `C`.

## Main results

* `HomologicalComplex.isLocallyFinite_homologyMap`: over a noetherian ring, the homology of a chain
  endomorphism of a complex killed by a power of `I` is locally finite where the endomorphism is.
* `HomologicalComplex.isLocallyFinite_f_iff_isLocallyFinite_homologyMap`: in a degree where the
  differentials vanish, a chain endomorphism is locally finite exactly when its homology is.
* `HomologicalComplex.isLocallyFinite_homologyMap_iff_of_homotopy`: chain endomorphisms which
  correspond under a homotopy equivalence have locally finite homology in the same degrees.
* `HomologicalComplex.Hom.IsLocallyFinite.isLocallyFinite_homologyMap_extendScalars`: a chain
  endomorphism locally finite for the kernel of `R → S`, with `S` noetherian, has locally finite
  homology after extension of scalars to `S`.
* `HomologicalComplex.IsMinimal.isLocallyFinite_iff`: on a minimal complex, local finiteness is
  local finiteness of the residual homology.
* `HomologicalComplex.IsMinimal.isLocallyFinite_comp_comp_iff`: the transfer of `T` to a minimal
  complex homotopy equivalent to `C` is locally finite exactly when the residual homology of `T`
  is.
* `HomologicalComplex.exists_isLocallyFinite_homotopy_iff`: Pilloni's characterisation of chain
  endomorphisms of complete flat complexes admitting a locally finite complete flat
  representative.
* `HomologicalComplex.isLocallyFinite_homologyFunctor_map_derivedExtendScalars_iff`: for a K-flat
  complex, the residual homology may be computed by the derived reduction.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Duke Math. J. 169 (2020), §2.3, Definitions 2.3.1–2.3.2, Lemma 2.3.1 and Proposition 2.3.1.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS 134 (2021), §2.11.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u v w w'

namespace HomologicalComplex

section Homology

variable {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι} {I : Ideal R}

/-- **Homology of a locally finite endomorphism.** Over a noetherian ring, let `T` be a chain
endomorphism of a complex `C` whose degree-`i` term is killed by a power of `I`. If `T` is locally
finite for `I` in degree `i`, then so is the endomorphism it induces on `Hᵢ(C)`. -/
theorem isLocallyFinite_homologyMap [IsNoetherianRing R]
    {C : HomologicalComplex (ModuleCat.{v} R) c} {T : C ⟶ C} {i : ι}
    (hT : Module.End.IsLocallyFinite (T.f i).hom I) {m : ℕ}
    (hm : I ^ m • (⊤ : Submodule R (C.X i)) = ⊥) :
    Module.End.IsLocallyFinite (homologyMap T i).hom I := by
  -- The cycles are a submodule of `Cᵢ` and the homology a quotient of the cycles.
  have hcycles : Module.End.IsLocallyFinite (cyclesMap T i).hom I :=
    hT.of_injective ((ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance)
      (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, cyclesMap_i]) hm
  exact hcycles.of_surjective ((ModuleCat.epi_iff_surjective (C.homologyπ i)).1 inferInstance)
    (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, homologyπ_naturality])

/-- In a degree `j` where all differentials into and out of `j` vanish, a chain endomorphism is
locally finite exactly when the endomorphism it induces on `Hⱼ(C)` is. -/
theorem isLocallyFinite_f_iff_isLocallyFinite_homologyMap
    {C : HomologicalComplex (ModuleCat.{v} R) c} (T : C ⟶ C) {j : ι}
    (hin : ∀ i, C.d i j = 0) (hout : ∀ k, C.d j k = 0) :
    Module.End.IsLocallyFinite (T.f j).hom I ↔
      Module.End.IsLocallyFinite (homologyMap T j).hom I := by
  have := C.isIso_iCycles j (c.next j) rfl (hout _)
  have := C.isIso_homologyπ (c.prev j) j rfl (hin _)
  rw [← Module.End.isLocallyFinite_iff_of_bijective
      (ConcreteCategory.bijective_of_isIso (C.iCycles j))
      (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, cyclesMap_i]),
    Module.End.isLocallyFinite_iff_of_bijective
      (ConcreteCategory.bijective_of_isIso (C.homologyπ j))
      (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, homologyπ_naturality])]

/-- **Local finiteness of homology is a homotopy invariant.** Let `e : N ≃ C` be a homotopy
equivalence and `T : C ⟶ C`, `T' : N ⟶ N` chain endomorphisms with `e ∘ T'` homotopic to
`T ∘ e`. Then `Hᵢ(T')` is locally finite exactly when `Hᵢ(T)` is. -/
theorem isLocallyFinite_homologyMap_iff_of_homotopy
    {N C : HomologicalComplex (ModuleCat.{v} R) c} (e : HomotopyEquiv N C) {T : C ⟶ C}
    {T' : N ⟶ N} (h : Homotopy (e.hom ≫ T) (T' ≫ e.hom)) (i : ι) :
    Module.End.IsLocallyFinite (homologyMap T' i).hom I ↔
      Module.End.IsLocallyFinite (homologyMap T i).hom I :=
  Module.End.isLocallyFinite_iff_of_bijective
    (ConcreteCategory.bijective_of_isIso (e.toHomologyIso i).hom) (by
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, HomotopyEquiv.toHomologyIso,
        ← homologyMap_comp, ← homologyMap_comp, h.homologyMap_eq])

end Homology

section Residue

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- The extension of scalars of a module endomorphism is its base change, up to the comparison
`ModuleCat.extendScalarsAlgebraMapIso`; the two are locally finite together. -/
private theorem isLocallyFinite_extendScalars_map_iff {S : Type u} [CommRing S] [Algebra R S]
    {M : ModuleCat.{v} R} (f : M ⟶ M) (J : Ideal S) :
    Module.End.IsLocallyFinite ((ModuleCat.extendScalars.{u, u, v} (algebraMap R S)).map f).hom J ↔
      Module.End.IsLocallyFinite (f.hom.baseChange S) J :=
  (Module.End.isLocallyFinite_iff_of_bijective
    (ConcreteCategory.bijective_of_isIso (ModuleCat.extendScalarsAlgebraMapIso M).inv)
    (by rw [← ModuleCat.hom_comp, ← ModuleCat.extendScalarsAlgebraMapIso_inv_naturality,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom])).symm

/-- **Reduction of a locally finite endomorphism.** Let `S` be a noetherian `R`-algebra and `I` the
kernel of `R → S`; for instance `S` is the residue field of a local ring and `I` its maximal ideal.
If a chain endomorphism `T` of a complex `C` of `R`-modules is locally finite for `I`, then every
orbit of the endomorphism `Hᵢ(S ⊗_R T)` of `Hᵢ(S ⊗_R C)` spans a finitely generated
`S`-submodule. -/
theorem Hom.IsLocallyFinite.isLocallyFinite_homologyMap_extendScalars {S : Type u} [CommRing S]
    [Algebra R S] [IsNoetherianRing S] {C : HomologicalComplex (ModuleCat.{v} R) c} {T : C ⟶ C}
    (hT : T.IsLocallyFinite (RingHom.ker (algebraMap R S))) (i : ι) :
    Module.End.IsLocallyFinite (homologyMap
      (((ModuleCat.extendScalars.{u, u, v} (algebraMap R S)).mapHomologicalComplex c).map T)
        i).hom ⊥ := by
  refine isLocallyFinite_homologyMap ?_ (m := 1) (by rw [pow_one, Submodule.bot_smul])
  rw [Functor.mapHomologicalComplex_map_f, isLocallyFinite_extendScalars_map_iff]
  exact (hT.isLocallyFinite_f i).baseChange

variable [IsLocalRing R]

/-- **Local finiteness on a minimal complex.** A chain endomorphism `T` of a minimal complex `N`
over a noetherian local ring `R` with residue field `k` is locally finite for the maximal ideal
exactly when every orbit of every `Hᵢ(k ⊗_R T)` spans a finite-dimensional subspace. -/
theorem IsMinimal.isLocallyFinite_iff [IsNoetherianRing R]
    {N : HomologicalComplex (ModuleCat.{v} R) c} (hN : N.IsMinimal) {T : N ⟶ N} :
    T.IsLocallyFinite (maximalIdeal R) ↔ ∀ i, Module.End.IsLocallyFinite (homologyMap
      (((ModuleCat.extendScalars.{u, u, v} (algebraMap R (ResidueField R))).mapHomologicalComplex
        c).map T) i).hom ⊥ := by
  have hS : Function.Surjective (algebraMap R (ResidueField R)) := by
    rw [ResidueField.algebraMap_eq]
    exact residue_surjective
  have hker : RingHom.ker (algebraMap R (ResidueField R)) = maximalIdeal R := by
    rw [ResidueField.algebraMap_eq, ker_residue]
  refine ⟨fun hT i ↦ (hker ▸ hT).isLocallyFinite_homologyMap_extendScalars i,
    fun h ↦ Hom.isLocallyFinite_iff.2 fun i ↦ ?_⟩
  -- The reduction `k ⊗_R N` has zero differentials, so its homology is `k ⊗_R Nᵢ`.
  have hi := (isLocallyFinite_f_iff_isLocallyFinite_homologyMap _
    (fun _ ↦ hN.extendScalars_residueField_d_eq_zero _ _)
    (fun _ ↦ hN.extendScalars_residueField_d_eq_zero _ _)).2 (h i)
  rwa [Functor.mapHomologicalComplex_map_f, isLocallyFinite_extendScalars_map_iff,
    Module.End.isLocallyFinite_baseChange_iff hS, hker] at hi

/-- Chain endomorphisms which correspond under a homotopy equivalence have locally finite residual
homology in the same degrees. -/
private theorem isLocallyFinite_homologyMap_extendScalars_iff_of_homotopy
    {N C : HomologicalComplex (ModuleCat.{v} R) c} (e : HomotopyEquiv N C) {T : C ⟶ C}
    {T' : N ⟶ N} (h : Homotopy (e.hom ≫ T) (T' ≫ e.hom)) (i : ι) :
    Module.End.IsLocallyFinite (homologyMap
      (((ModuleCat.extendScalars.{u, u, v} (algebraMap R (ResidueField R))).mapHomologicalComplex
        c).map T') i).hom ⊥ ↔
    Module.End.IsLocallyFinite (homologyMap
      (((ModuleCat.extendScalars.{u, u, v} (algebraMap R (ResidueField R))).mapHomologicalComplex
        c).map T) i).hom ⊥ :=
  isLocallyFinite_homologyMap_iff_of_homotopy ((ModuleCat.extendScalars _).mapHomotopyEquiv e)
    ((Homotopy.ofEq (Functor.map_comp _ _ _).symm).trans
      (((ModuleCat.extendScalars _).mapHomotopy h).trans (Homotopy.ofEq (Functor.map_comp _ _ _))))
    i

/-- **Transfer to a minimal complex.** Let `e : N ≃ C` be a homotopy equivalence from a minimal
complex `N` over a noetherian local ring `R` with residue field `k`, and `T` a chain endomorphism
of `C`. The transferred endomorphism `e.inv ∘ T ∘ e.hom` of `N` is locally finite for the maximal
ideal exactly when every orbit of every `Hᵢ(k ⊗_R T)` spans a finite-dimensional subspace. -/
theorem IsMinimal.isLocallyFinite_comp_comp_iff [IsNoetherianRing R]
    {N C : HomologicalComplex (ModuleCat.{v} R) c} (hN : N.IsMinimal) (e : HomotopyEquiv N C)
    {T : C ⟶ C} :
    (e.hom ≫ T ≫ e.inv).IsLocallyFinite (maximalIdeal R) ↔ ∀ i, Module.End.IsLocallyFinite
      (homologyMap
        (((ModuleCat.extendScalars.{u, u, v} (algebraMap R (ResidueField R))).mapHomologicalComplex
          c).map T) i).hom ⊥ := by
  rw [hN.isLocallyFinite_iff]
  -- `e ∘ (e⁻¹ ∘ T ∘ e)` is homotopic to `T ∘ e`, since `e ∘ e⁻¹` is homotopic to the identity.
  have h : Homotopy (e.hom ≫ T) ((e.hom ≫ T ≫ e.inv) ≫ e.hom) :=
    (e.homotopyInvHomId.compLeftId (e.hom ≫ T)).symm.trans (Homotopy.ofEq (by simp))
  exact forall_congr' fun i ↦ isLocallyFinite_homologyMap_extendScalars_iff_of_homotopy e h i

/-- **Pilloni's characterisation of locally finite endomorphisms.** Let `C` be a complex of flat
`𝔪`-adically complete modules over a noetherian local ring `(R, 𝔪, k)`, with finitely many nonzero
terms and indexed by a shape without loops, and let `T` be a chain endomorphism of `C`. Then `T`
admits a locally finite complete flat representative, that is, a complex `N` of the same kind with
a homotopy equivalence `e : N ≃ C` and a chain endomorphism `T'` of `N`, locally finite for `𝔪`,
such that `e ∘ T'` is homotopic to `T ∘ e`, exactly when every orbit of every endomorphism
`Hᵢ(k ⊗_R T)` of `Hᵢ(k ⊗_R C)` spans a finite-dimensional subspace. -/
theorem exists_isLocallyFinite_homotopy_iff [IsNoetherianRing R] (hc : ∀ k, ¬ c.Rel k k)
    (C : HomologicalComplex (ModuleCat.{v} R) c) [∀ k, Module.Flat R (C.X k)]
    [∀ k, IsAdicComplete (maximalIdeal R) (C.X k)] (hC : {k | ¬ IsZero (C.X k)}.Finite)
    (T : C ⟶ C) :
    (∃ (N : HomologicalComplex (ModuleCat.{v} R) c) (e : HomotopyEquiv N C) (T' : N ⟶ N),
      (∀ k, Module.Flat R (N.X k) ∧ IsAdicComplete (maximalIdeal R) (N.X k)) ∧
        {k | ¬ IsZero (N.X k)}.Finite ∧ Nonempty (Homotopy (e.hom ≫ T) (T' ≫ e.hom)) ∧
          T'.IsLocallyFinite (maximalIdeal R)) ↔
      ∀ i, Module.End.IsLocallyFinite (homologyMap
        (((ModuleCat.extendScalars.{u, u, v} (algebraMap R (ResidueField R))).mapHomologicalComplex
          c).map T) i).hom ⊥ := by
  refine ⟨fun ⟨N, e, T', _, _, ⟨h⟩, hT'⟩ i ↦ ?_, fun h ↦ ?_⟩
  · -- A locally finite representative has locally finite residual homology.
    have hker : RingHom.ker (algebraMap R (ResidueField R)) = maximalIdeal R := by
      rw [ResidueField.algebraMap_eq, ker_residue]
    exact (isLocallyFinite_homologyMap_extendScalars_iff_of_homotopy e h i).1
      ((hker ▸ hT').isLocallyFinite_homologyMap_extendScalars i)
  · -- The transfer of `T` to a minimal deformation retract of `C` is a locally finite
    -- representative.
    obtain ⟨N, e, hN, -, hzero, hflat⟩ := exists_isMinimal_homotopyEquiv_of_flat hc C hC
    refine ⟨N, e, e.hom ≫ T ≫ e.inv, hflat, hC.subset fun k hk hCk ↦ hk (hzero k hCk),
      ⟨(e.homotopyInvHomId.compLeftId (e.hom ≫ T)).symm.trans (Homotopy.ofEq (by simp))⟩,
      (hN.isLocallyFinite_comp_comp_iff e).2 h⟩

end Residue

section Derived

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- **Derived reduction of a chain endomorphism.** For a K-flat cochain complex `C` of
`R`-modules, for instance a bounded-above complex of flat modules, and a ring homomorphism
`f : R → S`, the endomorphism of `Hⁱ(C ⊗ᴸ_R S)` induced by a chain endomorphism `T` is locally
finite for an ideal `J` of `S` exactly when the endomorphism `Hⁱ(S ⊗_R T)` of `Hⁱ(S ⊗_R C)` is. -/
theorem isLocallyFinite_homologyFunctor_map_derivedExtendScalars_iff
    {C : CochainComplex (ModuleCat.{u} R) ℤ} [C.IsKFlat] (T : C ⟶ C) (i : ℤ) (J : Ideal S) :
    Module.End.IsLocallyFinite ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).map
      ((TauCeti.derivedExtendScalars.{u, w, w'} f).map (DerivedCategory.Q.map T))).hom J ↔
    Module.End.IsLocallyFinite
      (homologyMap (((ModuleCat.extendScalars f).mapHomologicalComplex _).map T) i).hom J := by
  -- For K-flat `C`, the derived reduction is the degreewise reduction, naturally in `C`.
  let φ := (DerivedCategory.homologyFunctor _ i).mapIso
    (TauCeti.derivedExtendScalarsKFlatIso.{u, w, w'} f C) ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app _
  refine Module.End.isLocallyFinite_iff_of_bijective
    (ConcreteCategory.bijective_of_isIso φ.hom) ?_
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  congr 1
  have hcounit := (TauCeti.derivedExtendScalarsCounit.{u, w, w'} f).naturality T
  have hfactors := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).hom.naturality
    (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map T)
  dsimp at hcounit hfactors
  simp only [φ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    TauCeti.derivedExtendScalarsKFlatIso_hom, ← Functor.map_comp_assoc, hcounit,
    Functor.map_comp, Category.assoc, hfactors]

end Derived

end HomologicalComplex

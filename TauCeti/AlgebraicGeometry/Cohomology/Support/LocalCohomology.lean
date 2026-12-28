/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Map.InjectiveResolution
public import TauCeti.Algebra.Homology.LocalCohomology.RightDerived
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.AlgebraicGeometry.Cohomology.Support
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flasque
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.SupportedKernel.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.ModuleCatSheaf
public import TauCeti.CategoryTheory.Abelian.RightDerived.Precomp
public import TauCeti.Topology.Sheaves.SupportedCohomology.Derived
public import TauCeti.Topology.Sheaves.SupportedCohomology.Resolution
public import TauCeti.Topology.Sheaves.SupportedCohomology.UnderlyingAbelian

import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Local cohomology of a module is cohomology with supports on the spectrum

Let `A` be a Noetherian ring, `I` an ideal of `A`, `M` an `A`-module and `Z = V(I)` the closed
subset of `Spec A` cut out by `I`. Mathlib defines the local cohomology module
`H^q_I(M) = (localCohomology I q).obj M` as the colimit over `n` of the modules
`Ext^q(A ⧸ Iⁿ, M)`. This file identifies it with the cohomology of the quasi-coherent sheaf `M~` on
`Spec A` with supports in `Z`:

`H^q_Z(Spec A, M~) ≅ H^q_I(M)`,

naturally in `M` and linearly over `A`
(`TauCeti.AlgebraicGeometry.localCohomologyIsoSupportedModuleH`; Stacks, Lemma 51.2.1 (0A6T)).
Here `H^q_Z(Spec A, M~)` is `CategoryTheory.Sheaf.supportedModuleH`, computed in sheaves of
`A`-modules on the underlying space of `Spec A`. Forgetting the module structure, the same groups
are the cohomology with supports `Scheme.Modules.cohomologyWithSupport` of the `𝒪`-module `M~`
(`TauCeti.AlgebraicGeometry.cohomologyWithSupportTildeAddEquiv`).

The proof compares two computations of right derived functors.

* Local cohomology is the right derived functor of the `I`-power torsion functor `Γ_I`, for any
  ring (`localCohomology.isoRightDerivedTorsionFunctor`), and cohomology with supports is the right
  derived functor of the sections supported in `Z`
  (`CategoryTheory.Sheaf.rightDerivedSupportedSubmoduleSectionsIso`).
* The sections of `M~` supported in `V(I)` are `Γ_I(M)` when `I` is finitely generated
  (`TauCeti.AlgebraicGeometry.torsionFunctorIsoSupportedSections`): a section vanishes on the
  complement of `V(I)`, which is covered by the basic opens `D(f)` for `f ∈ I`, exactly when it is
  killed by a power of every `f ∈ I`.
* The functor `M ↦ M~` is exact (`TauCeti.AlgebraicGeometry.tildeSheafFunctor`), and over a
  Noetherian ring it sends injective modules to flasque sheaves (Hartshorne, Proposition III.3.4,
  `TauCeti.AlgebraicGeometry.isFlasque_tilde_of_injective` and
  `TauCeti.AlgebraicGeometry.isFlasque_modulesSpecToSheaf`), which are acyclic
  for supported sections. So it sends an injective resolution of `M` to a
  resolution of `M~` computing its cohomology with supports
  (`CategoryTheory.Functor.rightDerivedPrecompIsoOfAdapted`).

The Noetherian hypothesis cannot be dropped: for the non-Noetherian ring
`A = k[x₀, x₁, …] ⧸ (x_j ^ (j + 2))` and `I = (x₀, x₁, …)`, the geometric `H⁰` is `A` while
`H⁰_I(A) = 0` (`TauCeti/Examples/AlgebraicGeometry/Cohomology/Support/WholeSpectrum.lean`).

## Main declarations

* `TauCeti.AlgebraicGeometry.mem_supportedSubmodule_tilde_iff`: a global section of `M~` is
  supported in `V(I)` exactly when the corresponding element of `M` is `I`-power torsion, for `I`
  finitely generated; the direction from torsion to support holds for every ideal
  (`TauCeti.AlgebraicGeometry.mem_supportedSubmodule_tilde_of_mem_primaryComponent`).
* `TauCeti.AlgebraicGeometry.torsionFunctorIsoSupportedSections`: `Γ_I(M) ≅ Γ_{V(I)}(Spec A, M~)`,
  naturally in `M`.
* `TauCeti.AlgebraicGeometry.rightDerivedTorsionFunctorIsoSupportedSections`: for Noetherian `A`,
  `RᵠΓ_I(M) ≅ RᵠΓ_{V(I)}(Spec A, M~)`, naturally in `M`; its components are computed through
  any injective resolution by
  `TauCeti.AlgebraicGeometry.rightDerivedTorsionFunctorIsoSupportedSections_hom_app_comp`.
* `TauCeti.AlgebraicGeometry.localCohomologyIsoSupportedModuleH`: for Noetherian `A`,
  `H^q_I(M) ≅ H^q_{V(I)}(Spec A, M~)`, naturally in `M`; its components are described by
  `TauCeti.AlgebraicGeometry.localCohomologyIsoSupportedModuleH_hom_app`.
* `TauCeti.AlgebraicGeometry.localCohomologyIsoSupportedModuleH_hom_app_ιApp`: in terms of `Ext`
  classes, the comparison sends the class of `e ∈ Ext^q(A ⧸ Iⁿ, M)` to the image `e~` of `e` under
  `M ↦ M~`, precomposed with the morphism
  `TauCeti.AlgebraicGeometry.supportedFreeModuleSheafToTildeQuotientPow`
  `Q_{V(I)}(Spec A) ⟶ (A ⧸ Iⁿ)~` given by the global section `1`.
* `TauCeti.AlgebraicGeometry.cohomologyWithSupportTildeAddEquiv`: the same comparison for the
  cohomology with supports of the `𝒪_{Spec A}`-module `M~`, natural in `M`
  (`TauCeti.AlgebraicGeometry.cohomologyWithSupportTildeAddEquiv_cohomologyWithSupportMap`) and
  `A`-linear (`TauCeti.AlgebraicGeometry.cohomologyWithSupportTildeAddEquiv_smul`).

## References

* [Stacks Project, Lemma 51.2.1](https://stacks.math.columbia.edu/tag/0A6T)
* R. Hartshorne, *Algebraic Geometry*, Exercise III.3.3 and Proposition III.3.4.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {A : CommRingCat.{u}}

variable (I : Ideal A) (Z : Closeds (Spec A))

/-- For a finite set `G` of elements of `A` and `Z = V(G)`, the section of `M~` defined by `m`
vanishes on the complement of `Z`, which is covered by the basic opens `D(g)`, `g ∈ G`, exactly
when every `g ∈ G` kills `m` by a power. -/
private lemma toOpen_compl_eq_zero_iff (G : Finset A)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus (G : Set A)) {M : ModuleCat.{u} A}
    (m : M) : tilde.toOpen M (⊤ ⊓ Z.compl) m = 0 ↔ ∀ g ∈ G, ∃ n : ℕ, g ^ n • m = 0 := by
  classical
  let G' := G.image (Scheme.ΓSpecIso A).inv
  let U : (Spec A).Opens := ⨆ g : G', (Spec A).basicOpen g.val
  have hU : U = ⊤ ⊓ Z.compl := by
    dsimp only [U, G']
    rw [iSup_subtype, Finset.iSup_finset_image]
    -- Compare sets to identify the opens of `Spec A` with those of `PrimeSpectrum A`.
    apply SetLike.coe_injective
    simp only [Opens.coe_iSup, Opens.coe_inf, Opens.coe_top, Set.univ_inter]
    simp only [basicOpen_eq_of_affine]
    have hcover := congrArg (fun V : Opens (PrimeSpectrum A) ↦ (V : Set (PrimeSpectrum A)))
      (PrimeSpectrum.iSup_basicOpen_eq_compl_zeroLocus (G : Set A))
    simpa only [Opens.coe_iSup, iSup_subtype, Finset.mem_coe, ← hZ] using! hcover
  let e : M →ₗ[A] Γ(tilde M, ⊤) := (tilde.toOpen M ⊤).hom
  let s := e m
  have h : tilde.toOpen M U m = 0 ↔
      ∀ g ∈ G', ∃ n : ℕ, g ^ n • s = 0 := by
    -- The underlying `A`-module and `𝒪`-module have the same restriction maps and sections.
    have hres : (tilde M).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (tilde.toOpen M ⊤ m) = tilde.toOpen M U m :=
      congr($(tilde.toOpen_res M ⊤ U (homOfLE le_top)) m)
    exact hres ▸ ((tilde M).map_eq_zero_iff_mem_primaryComponent (W := ⊤) isCompact_univ G'
      (tilde.toOpen M ⊤ m)).trans (Ideal.mem_primaryComponent_span_iff G')
  rw [hU] at h
  refine h.trans ?_
  simp only [G', Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hsmul (a : A) (t : Γ(tilde M, ⊤)) :
      (Scheme.ΓSpecIso A).inv a • t = a • t := by
    have hid : (Spec A).presheaf.map (Opens.leTop (⊤ : (Spec A).Opens)).op = 𝟙 _ :=
      (Spec A).presheaf.map_id (op ⊤)
    simpa only [hid, CommRingCat.id_apply] using
      (Scheme.Modules.smul_Spec_def (M := tilde M) (U := ⊤) a t).symm
  simp only [← map_pow, hsmul]
  have hinj : Function.Injective e :=
    (ModuleCat.mono_iff_injective (tilde.toOpen M ⊤)).mp inferInstance
  simp only [s, ← e.map_smul, e.map_eq_zero_iff hinj]

/-- **Sections of `M~` supported in `V(I)`.** For a finitely generated ideal `I`, a global
section of `M~` vanishes on the complement of `V(I)` exactly when the corresponding element of `M`
is killed by a power of `I`. -/
theorem mem_supportedSubmodule_tilde_iff (hI : I.FG)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) {M : ModuleCat.{u} A}
    (s : ((tildeSheafFunctor A).obj M).obj.obj (op ⊤)) :
    s ∈ ((tildeSheafFunctor A).obj M).supportedSubmodule Z ⊤ ↔
      (tilde.isoTop M).inv s ∈ I.primaryComponent M := by
  let F := ((tildeSheafFunctor A).obj M).obj
  -- `tilde.isoTop M`, with its target written as the global sections of the sheaf of modules: the
  -- target of `tilde.isoTop M` is the same module, presented through the `𝒪`-module `tilde M`,
  -- and only up to unfolding, so `rw` cannot match sections across the two presentations
  let e : M ≅ F.obj (op ⊤) := tilde.isoTop M
  change s ∈ _ ↔ e.inv s ∈ _
  obtain ⟨m, rfl⟩ := e.toLinearEquiv.surjective s
  rw [Iso.toLinearEquiv_apply, Iso.hom_inv_id_apply, Sheaf.mem_supportedSubmodule_iff]
  obtain ⟨G, rfl⟩ := hI
  rw [PrimeSpectrum.zeroLocus_span] at hZ
  -- `e.hom m` is the section `tilde.toOpen M ⊤ m`, whose restriction is the section of `m`
  rw [show F.map (Z.complInclusion ⊤).op (e.hom m) = tilde.toOpen M (⊤ ⊓ Z.compl) m
    from congr($(tilde.toOpen_res M ⊤ _ (homOfLE inf_le_left)) m)]
  exact (toOpen_compl_eq_zero_iff Z G hZ m).trans (Ideal.mem_primaryComponent_span_iff G).symm

/-- For any ideal `I`, a global section of `M~` whose corresponding element of `M` is `I`-power
torsion is supported in `V(I)`: this direction of `mem_supportedSubmodule_tilde_iff` needs no
finite generation, since every point outside `V(I)` lies in a basic open `D(a)` with `a ∈ I`. -/
theorem mem_supportedSubmodule_tilde_of_mem_primaryComponent
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) {M : ModuleCat.{u} A}
    {s : ((tildeSheafFunctor A).obj M).obj.obj (op ⊤)}
    (hs : (tilde.isoTop M).inv s ∈ I.primaryComponent M) :
    s ∈ ((tildeSheafFunctor A).obj M).supportedSubmodule Z ⊤ := by
  rw [Sheaf.mem_supportedSubmodule_iff_sectionSupport_subset]
  intro x hx
  by_contra hxZ
  have hxI : ¬ (I : Set A) ⊆ x.asIdeal := fun h ↦
    hxZ (by rw [hZ]; exact (PrimeSpectrum.mem_zeroLocus x _).mpr h)
  obtain ⟨a, ha, hax⟩ := Set.not_subset.mp hxI
  obtain ⟨k, hk⟩ := (I.primaryComponent_mem _ _).mp hs
  -- the section is supported in `V(a)`, by the finitely generated case for the ideal `(a)`
  have hsa := (mem_supportedSubmodule_tilde_iff (Ideal.span {a})
    ⟨PrimeSpectrum.zeroLocus {a}, PrimeSpectrum.isClosed_zeroLocus _⟩
    (Submodule.fg_span_singleton a) (PrimeSpectrum.zeroLocus_span _).symm s).2 <|
      (Ideal.mem_primaryComponent_span_singleton_iff a).mpr
        ⟨k, (Submodule.mem_torsionBySet_iff _ _).mp hk ⟨a ^ k, Ideal.pow_mem_pow ha k⟩⟩
  rw [Sheaf.mem_supportedSubmodule_iff_sectionSupport_subset] at hsa
  exact hax (Set.singleton_subset_iff.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp (hsa hx)))

/-- For a finitely generated ideal `I`, the `A`-linear equivalence between the `I`-power torsion
`Γ_I(M)` of `M` and the global sections of `M~` supported in `V(I)`, sending `m` to the section it
defines. The sheaf `(tildeSheafFunctor A).obj M` is written in its `simp`-normal form
`modulesSpecToSheaf.obj ((tilde.functor A).obj M)`. -/
def torsionLinearEquivSupportedSubmodule (hI : I.FG)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A) :
    I.primaryComponent M ≃ₗ[A]
      (modulesSpecToSheaf.obj ((tilde.functor A).obj M)).supportedSubmodule Z ⊤ :=
  -- `tilde.isoTop M`, with its target written as the global sections of the sheaf of modules
  let e : M ≅ ((tildeSheafFunctor A).obj M).obj.obj (op ⊤) := tilde.isoTop M
  (e.toLinearEquiv.submoduleMap (I.primaryComponent M)).trans
    (LinearEquiv.ofEq _ _ <| by
      ext s
      rw [Submodule.mem_map_equiv]
      exact (mem_supportedSubmodule_tilde_iff I Z hI hZ s).symm)

/-- The equivalence `torsionLinearEquivSupportedSubmodule` sends `m` to the global section of `M~`
it defines. -/
@[simp]
lemma coe_torsionLinearEquivSupportedSubmodule_apply (hI : I.FG)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A)
    (m : I.primaryComponent M) :
    (torsionLinearEquivSupportedSubmodule I Z hI hZ M m).val = tilde.toOpen M ⊤ m :=
  (rfl)

/-- The inverse of `torsionLinearEquivSupportedSubmodule` sends a supported global section of `M~`
to the corresponding element of `M`. -/
@[simp]
lemma coe_torsionLinearEquivSupportedSubmodule_symm_apply (hI : I.FG)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A)
    (s : (modulesSpecToSheaf.obj ((tilde.functor A).obj M)).supportedSubmodule Z ⊤) :
    ((torsionLinearEquivSupportedSubmodule I Z hI hZ M).symm s : M) =
      (tilde.isoTop M).inv s.val :=
  (rfl)

/-- **Torsion is supported sections.** For a finitely generated ideal `I`, the `I`-power torsion
functor `M ↦ Γ_I(M)` is naturally isomorphic to the functor of global sections of `M~` supported
in `V(I)`. -/
def torsionFunctorIsoSupportedSections (hI : I.FG)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) :
    localCohomology.torsionFunctor I ≅
      tildeSheafFunctor A ⋙ Sheaf.supportedSubmoduleSectionsFunctor Z ⊤ :=
  NatIso.ofComponents (fun M ↦ (torsionLinearEquivSupportedSubmodule I Z hI hZ M).toModuleIso)
    fun {M N} f ↦ by
      ext m
      apply Subtype.ext
      simp only [LinearEquiv.toModuleIso_hom, Functor.comp_map, localCohomology.torsionFunctor_map]
      -- `erw` sees through the evaluation `sheafSections` of the supported-section sheaf, which
      -- the abbreviation `supportedSubmoduleSectionsFunctor` unfolds to, to apply the formula
      -- for the induced map on supported sections
      erw [Sheaf.coe_supportedSubmoduleFunctor_map_hom_app_apply]
      exact congr($(tilde.toOpen_map_app f ⊤) m.val).symm

/-- The component of `torsionFunctorIsoSupportedSections` at `M` sends `m` to the global section of
`M~` it defines. -/
lemma coe_torsionFunctorIsoSupportedSections_hom_app_apply (hI : I.FG)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A)
    (m : I.primaryComponent M) :
    ((torsionFunctorIsoSupportedSections I Z hI hZ).hom.app M m :
      ((tildeSheafFunctor A).obj M).supportedSubmodule Z ⊤).val = tilde.toOpen M ⊤ m :=
  (rfl)

/-- The morphism `Q_Z(Spec A) ⟶ (A ⧸ Iⁿ)~` of sheaves of `A`-modules on `Spec A`, from the
relative free module sheaf `Q_Z(Spec A)` representing global sections supported in `Z = V(I)`
(`TopologicalSpace.Closeds.supportedFreeModuleSheafHomEquiv`), corresponding to the global section
`1` of `(A ⧸ Iⁿ)~`, which is supported in `Z` because `Iⁿ` kills it. -/
def supportedFreeModuleSheafToTildeQuotientPow
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (n : ℕ) :
    (Z.supportedFreeModuleSheafFunctor A).obj ⊤ ⟶
      (tildeSheafFunctor A).obj (ModuleCat.of A (A ⧸ I ^ n)) :=
  (Z.supportedFreeModuleSheafHomEquiv A ⊤ _).symm
    ⟨(tilde.isoTop (ModuleCat.of A (A ⧸ I ^ n))).hom 1,
      mem_supportedSubmodule_tilde_of_mem_primaryComponent I Z hZ (by simp)⟩

/-- The morphism `supportedFreeModuleSheafToTildeQuotientPow` corresponds to the global section of
`(A ⧸ Iⁿ)~` defined by `1`. It is a pre-`simp` lemma (`simp↓`), so that it fires before
`Closeds.coe_supportedFreeModuleSheafHomEquiv_apply` unfolds the supported-section
representation. -/
@[simp↓]
lemma coe_supportedFreeModuleSheafHomEquiv_supportedFreeModuleSheafToTildeQuotientPow
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (n : ℕ) :
    (Z.supportedFreeModuleSheafHomEquiv A ⊤ _
        (supportedFreeModuleSheafToTildeQuotientPow I Z hZ n) :
        ((tildeSheafFunctor A).obj (ModuleCat.of A (A ⧸ I ^ n))).obj.obj (op ⊤)) =
      tilde.toOpen (ModuleCat.of A (A ⧸ I ^ n)) ⊤ 1 := by
  rw [supportedFreeModuleSheafToTildeQuotientPow, LinearEquiv.apply_symm_apply]
  exact congr($(tilde.isoTop_hom (ModuleCat.of A (A ⧸ I ^ n))) 1)

/-- Composed with the image `u~ : (A ⧸ Iⁿ)~ ⟶ N~` of a map `u : A ⧸ Iⁿ ⟶ N`, the morphism
`supportedFreeModuleSheafToTildeQuotientPow` corresponds to the global section of `N~` defined by
the `I`-power torsion element `u(1)` of `N`. -/
lemma supportedFreeModuleSheafHomEquiv_supportedFreeModuleSheafToTildeQuotientPow_comp
    (hI : I.FG) (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (n : ℕ)
    {N : ModuleCat.{u} A} (u : ModuleCat.of A (A ⧸ I ^ n) ⟶ N) :
    Z.supportedFreeModuleSheafHomEquiv A ⊤ _
        (supportedFreeModuleSheafToTildeQuotientPow I Z hZ n ≫ (tildeSheafFunctor A).map u) =
      (torsionFunctorIsoSupportedSections I Z hI hZ).hom.app N
        ((localCohomology.homToTorsionFunctor I n).app N u) := by
  apply Subtype.ext
  rw [Closeds.coe_supportedFreeModuleSheafHomEquiv_comp,
    coe_supportedFreeModuleSheafHomEquiv_supportedFreeModuleSheafToTildeQuotientPow]
  -- `erw`: the sections of `(A ⧸ Iⁿ)~` occur both as sections of `tildeSheafFunctor A` and of
  -- `modulesSpecToSheaf.obj (tilde _)`, so plain `rw` cannot typecheck the motive.
  erw [coe_torsionFunctorIsoSupportedSections_hom_app_apply,
    localCohomology.coe_homToTorsionFunctor_app_apply]
  exact congr($(tilde.toOpen_map_app u ⊤) 1)

/-! The data making flasque sheaves on `Spec A` a class adapted to sections supported in `Z`
(`Functor.rightDerivedObjIsoOfResolution`), and sending injective modules into it under `M ↦ M~`
for Noetherian `A`. -/

variable [IsNoetherianRing A]

/-- For Noetherian `A`, `M ↦ M~` sends injective modules to flasque sheaves. -/
private lemma isFlasque_tildeSheafFunctor_obj (M : ModuleCat.{u} A) (_ : Injective M) :
    Sheaf.isFlasque _ _ ((tildeSheafFunctor A).obj M) :=
  have : Module.Injective A M := Module.injective_module_of_injective_object A M
  Sheaf.isFlasque_iff.mpr (isFlasque_modulesSpecToSheaf (F := tilde M))

/-- For a Noetherian ring `A`, the right derived functors of `I`-power torsion are the right
derived functors of the sections supported in `Z = V(I)`, applied to `M~`:
`RᵠΓ_I(M) ≅ RᵠΓ_Z(Spec A, M~)`, naturally in `M`. This is
`Functor.rightDerivedPrecompIsoOfAdapted` for `M ↦ M~` and `torsionFunctorIsoSupportedSections`,
with flasque sheaves as the adapted class: `M ↦ M~` sends injective modules to flasque sheaves
(`isFlasque_tilde_of_injective` and `isFlasque_modulesSpecToSheaf`). -/
def rightDerivedTorsionFunctorIsoSupportedSections
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (q : ℕ) :
    (localCohomology.torsionFunctor I).rightDerived q ≅
      tildeSheafFunctor A ⋙ (Sheaf.supportedSubmoduleSectionsFunctor Z ⊤).rightDerived q :=
  Functor.rightDerivedPrecompIsoOfAdapted (tildeSheafFunctor A)
      (Sheaf.supportedSubmoduleSectionsFunctor Z ⊤) (Sheaf.isFlasque _ _)
      Sheaf.isFlasque_of_injective
      Sheaf.isFlasque_X₃_of_shortExact
      (Sheaf.shortExact_map_supportedSubmoduleSectionsFunctor_of_mem_isFlasque Z ⊤)
      isFlasque_tildeSheafFunctor_obj (localCohomology.torsionFunctor I)
      (torsionFunctorIsoSupportedSections I Z (IsNoetherian.noetherian I) hZ) q

/-- The component of `rightDerivedTorsionFunctorIsoSupportedSections` at `M`, computed through any
injective resolution `J` of `M`: followed by the computation of `RᵠΓ_Z(Spec A, M~)` by the flasque
resolution `J~` of `M~` (`Sheaf.rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque`), it is
the computation of `RᵠΓ_I(M)` by `J` followed by the map induced on `q`-th cohomology by
`torsionFunctorIsoSupportedSections`, `Γ_I(J) ≅ Γ_Z(Spec A, J~)`. -/
@[reassoc]
lemma rightDerivedTorsionFunctorIsoSupportedSections_hom_app_comp
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (q : ℕ) {M : ModuleCat.{u} A}
    (J : InjectiveResolution M) :
    (rightDerivedTorsionFunctorIsoSupportedSections I Z hZ q).hom.app M ≫
        (Sheaf.rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque Z
          ((tildeSheafFunctor A).mapResolutionι J)
          (fun n ↦
            have := J.injective n
            have : Module.Injective A (J.cocomplex.X n) :=
              Module.injective_module_of_injective_object A _
            isFlasque_modulesSpecToSheaf (F := tilde (J.cocomplex.X n))) ⊤ q).hom =
      (J.isoRightDerivedObj (localCohomology.torsionFunctor I) q).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex
          (torsionFunctorIsoSupportedSections I Z (IsNoetherian.noetherian I) hZ).hom _).app
            J.cocomplex) q := by
  have hK (n : ℕ) := isFlasque_tildeSheafFunctor_obj (J.cocomplex.X n) (J.injective n)
  -- The flasque computation of `RᵠΓ_Z(Spec A, M~)` by `J~` is the computation by the adapted
  -- resolution `J~` in `Functor.rightDerivedPrecompIsoOfAdapted_hom_app_comp`.
  open CategoryTheory.Sheaf in
  rw [rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_eq_rightDerivedObjIsoOfResolution
    Z ((tildeSheafFunctor A).mapResolutionι J) (fun n ↦ Sheaf.isFlasque_iff.mp (hK n)) ⊤ q
    Sheaf.isFlasque_of_injective Sheaf.isFlasque_X₃_of_shortExact
    (Sheaf.shortExact_map_supportedSubmoduleSectionsFunctor_of_mem_isFlasque Z ⊤) hK]
  exact Functor.rightDerivedPrecompIsoOfAdapted_hom_app_comp _ _ _ Sheaf.isFlasque_of_injective
    Sheaf.isFlasque_X₃_of_shortExact
    (Sheaf.shortExact_map_supportedSubmoduleSectionsFunctor_of_mem_isFlasque Z ⊤)
    isFlasque_tildeSheafFunctor_obj (localCohomology.torsionFunctor I)
    (torsionFunctorIsoSupportedSections I Z (IsNoetherian.noetherian I) hZ) J q

/-- **Local cohomology is cohomology with supports** (Stacks, Lemma 51.2.1 (0A6T)). For a
Noetherian ring `A`, an ideal `I` and `Z = V(I)`, the local cohomology `H^q_I(M)` of an `A`-module
`M` is naturally isomorphic to the cohomology `H^q_Z(Spec A, M~)` of the sheaf of `A`-modules `M~`
on `Spec A` with supports in `Z`. -/
def localCohomologyIsoSupportedModuleH (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I)
    (q : ℕ) :
    localCohomology I q ≅ tildeSheafFunctor A ⋙ Sheaf.supportedModuleHPresheafFunctor Z q ⋙
      (evaluation _ _).obj (op ⊤) :=
  localCohomology.isoRightDerivedTorsionFunctor I q ≪≫
    rightDerivedTorsionFunctorIsoSupportedSections I Z hZ q ≪≫
    Functor.isoWhiskerLeft _ (Sheaf.rightDerivedSupportedSubmoduleSectionsIso Z ⊤ q)

/-- The component of `localCohomologyIsoSupportedModuleH` at `M`: the identification of
`H^q_I(M)` with derived `I`-power torsion (`localCohomology.isoRightDerivedTorsionFunctor`), then
its identification with derived supported sections of `M~`
(`rightDerivedTorsionFunctorIsoSupportedSections`), then the identification of derived supported
sections of `M~` with its cohomology with supports
(`Sheaf.rightDerivedSupportedSubmoduleSectionsIso`). -/
lemma localCohomologyIsoSupportedModuleH_hom_app
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (q : ℕ) (M : ModuleCat.{u} A) :
    (localCohomologyIsoSupportedModuleH I Z hZ q).hom.app M =
      (localCohomology.isoRightDerivedTorsionFunctor I q).hom.app M ≫
        (rightDerivedTorsionFunctorIsoSupportedSections I Z hZ q).hom.app M ≫
        (Sheaf.rightDerivedSupportedSubmoduleSectionsIso Z ⊤ q).hom.app
          ((tildeSheafFunctor A).obj M) :=
  (rfl)

/-- **Local cohomology is cohomology with supports**, for the `𝒪_{Spec A}`-module `M~`: for a
Noetherian ring `A`, an ideal `I` and `Z = V(I)`, the cohomology with supports
`H^q_Z(Spec A, M~)` of `Scheme.Modules.cohomologyWithSupport` is additively equivalent to the
local cohomology `H^q_I(M)`. -/
def cohomologyWithSupportTildeAddEquiv (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I)
    (M : ModuleCat.{u} A) (q : ℕ) :
    (tilde M).cohomologyWithSupport Z ⊤ q ≃+ (localCohomology I q).obj M :=
  -- The underlying abelian sheaf of the sheaf of `A`-modules `M~` is the underlying abelian sheaf
  -- of the `𝒪`-module `M~` by definition, so the target of `supportedModuleHForgetAddEquiv` is
  -- `(tilde M).cohomologyWithSupport Z ⊤ q`.
  (Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q).symm.trans
    ((localCohomologyIsoSupportedModuleH I Z hZ q).app M).symm.toLinearEquiv.toAddEquiv

/-- The comparison `cohomologyWithSupportTildeAddEquiv` passes to cohomology with supports of the
sheaf of `A`-modules `M~` and then applies `localCohomologyIsoSupportedModuleH`. -/
lemma cohomologyWithSupportTildeAddEquiv_apply
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A) (q : ℕ)
    (x : (tilde M).cohomologyWithSupport Z ⊤ q) :
    cohomologyWithSupportTildeAddEquiv I Z hZ M q x =
      (localCohomologyIsoSupportedModuleH I Z hZ q).inv.app M
        ((Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q).symm x) :=
  (rfl)

/-- The inverse comparison first realizes local cohomology as supported cohomology with
module coefficients and then forgets the module structure of the sheaf. -/
lemma cohomologyWithSupportTildeAddEquiv_symm_apply
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A) (q : ℕ)
    (x : (localCohomology I q).obj M) :
    (cohomologyWithSupportTildeAddEquiv I Z hZ M q).symm x =
      Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q
        ((localCohomologyIsoSupportedModuleH I Z hZ q).hom.app M x) := by
  apply (AddEquiv.symm_apply_eq _).2
  symm
  refine (cohomologyWithSupportTildeAddEquiv_apply I Z hZ M q _).trans ?_
  calc
    _ = (localCohomologyIsoSupportedModuleH I Z hZ q).inv.app M
        ((localCohomologyIsoSupportedModuleH I Z hZ q).hom.app M x) :=
      congrArg ((localCohomologyIsoSupportedModuleH I Z hZ q).inv.app M)
        ((Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q).symm_apply_apply
          _)
    _ = x := ((localCohomologyIsoSupportedModuleH I Z hZ q).app M).hom_inv_id_apply x

/-- The comparison `H^q_Z(Spec A, M~) ≃+ H^q_I(M)` is natural in `M`: it carries the map induced
on cohomology with supports by `f~ : M~ ⟶ N~` to the map induced on local cohomology by
`f : M ⟶ N`. -/
theorem cohomologyWithSupportTildeAddEquiv_cohomologyWithSupportMap
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) {M N : ModuleCat.{u} A} (f : M ⟶ N)
    (q : ℕ) (x : (tilde M).cohomologyWithSupport Z ⊤ q) :
    cohomologyWithSupportTildeAddEquiv I Z hZ N q
        (Scheme.Modules.cohomologyWithSupportMap Z ⊤ (tilde.map f) q x) =
      (localCohomology I q).map f (cohomologyWithSupportTildeAddEquiv I Z hZ M q x) := by
  -- with module coefficients, the map induced by `f~` is postcomposition with `f~`
  have hy : (Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj N) Z ⊤ q).symm
      (Scheme.Modules.cohomologyWithSupportMap Z ⊤ (tilde.map f) q x) =
        ((Sheaf.supportedModuleHPresheafFunctor Z q).map ((tildeSheafFunctor A).map f)).app (op ⊤)
          ((Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q).symm x) := by
    refine (AddEquiv.symm_apply_eq _).2 ?_
    rw [Sheaf.supportedModuleHPresheafFunctor_map_app_apply,
      Sheaf.supportedModuleHForgetAddEquiv_comp, Abelian.Ext.mapExactFunctor_mk₀,
      Scheme.Modules.cohomologyWithSupportMap_apply]
    -- `x` is the image of its preimage, and forgetting the module structure of the morphism of
    -- sheaves of `A`-modules `f~` gives the morphism of underlying abelian sheaves
    exact congrArg (fun z ↦ Abelian.Ext.comp z
        (Abelian.Ext.mk₀ ((Scheme.Modules.toSheaf (Spec A)).map (tilde.map f)))
        (add_zero q : q + 0 = q))
      ((Sheaf.supportedModuleHForgetAddEquiv ((tildeSheafFunctor A).obj M) Z ⊤ q).apply_symm_apply
        x).symm
  rw [cohomologyWithSupportTildeAddEquiv_apply, cohomologyWithSupportTildeAddEquiv_apply, hy]
  exact ConcreteCategory.congr_hom
    ((localCohomologyIsoSupportedModuleH I Z hZ q).inv.naturality f) _

/-- The comparison `H^q_Z(Spec A, M~) ≃+ H^q_I(M)` is `A`-linear, where `a ∈ A` acts on
cohomology with supports as the global function `a` on `Spec A`. -/
theorem cohomologyWithSupportTildeAddEquiv_smul
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (M : ModuleCat.{u} A) (q : ℕ) (a : A)
    (x : (tilde M).cohomologyWithSupport Z ⊤ q) :
    cohomologyWithSupportTildeAddEquiv I Z hZ M q ((Scheme.ΓSpecIso A).inv a • x) =
      a • cohomologyWithSupportTildeAddEquiv I Z hZ M q x := by
  -- the global function `a` acts on `M~` as the map induced by multiplication by `a` on `M`
  rw [← Scheme.Modules.cohomologyWithSupportMap_globalSectionsSmul, ← tilde_map_smul_id,
    cohomologyWithSupportTildeAddEquiv_cohomologyWithSupportMap, Functor.map_smul,
    CategoryTheory.Functor.map_id]
  -- the morphism `a • 𝟙` of `A`-modules is multiplication by `a`
  rfl

/-- **The comparison on the terms of the colimit.** For a Noetherian ring `A`, an ideal `I` and
`Z = V(I)`, the comparison `H^q_I(M) ≅ H^q_Z(Spec A, M~)` of `localCohomologyIsoSupportedModuleH`
sends the class of `e ∈ Ext^q(A ⧸ Iⁿ, M)` to the class `Q_Z(Spec A) ⟶ (A ⧸ Iⁿ)~ ⟶ M~[q]` in
`Ext^q(Q_Z(Spec A), M~)`: the image `e~` of `e` under the exact functor `M ↦ M~`, precomposed with
the morphism `supportedFreeModuleSheafToTildeQuotientPow` given by the global section `1` of
`(A ⧸ Iⁿ)~`. -/
theorem localCohomologyIsoSupportedModuleH_hom_app_ιApp
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (q n : ℕ) (M : ModuleCat.{u} A)
    (e : Abelian.Ext (ModuleCat.of A (A ⧸ I ^ n)) M q) :
    (localCohomologyIsoSupportedModuleH I Z hZ q).hom.app M
        (localCohomology.ιApp I q (op (op n)) M e) =
      (Abelian.Ext.mk₀ (supportedFreeModuleSheafToTildeQuotientPow I Z hZ n)).comp
        (e.mapExactFunctor (tildeSheafFunctor A)) (zero_add q) := by
  let J := injectiveResolution M
  let J' := injectiveResolution ((tildeSheafFunctor A).obj M)
  obtain ⟨u, hu, rfl⟩ := J.extMk_surjective e (q + 1) rfl
  -- a chain map from the flasque resolution `J~` of `M~` to the injective resolution `J'`
  let ψ := InjectiveResolution.descOfQuasiIso (𝟙 _) J' ((tildeSheafFunctor A).mapResolutionι J)
  have hι : (tildeSheafFunctor A).mapResolutionι J ≫ ψ = J'.ι := by
    rw [InjectiveResolution.ι_comp_descOfQuasiIso, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hψ : (tildeSheafFunctor A).map (J.ι.f 0) ≫ ψ.f 0 = J'.ι.f 0 := by
    simpa only [HomologicalComplex.comp_f, Functor.mapResolutionι_f_zero,
      CochainComplex.single₀_map_f_zero] using congrArg (fun f ↦ f.f 0) hι
  rw [J.mapExactFunctor_extMk _ J' ψ hψ, J'.mk₀_comp_extMk,
    localCohomologyIsoSupportedModuleH_hom_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  -- `Φ₁`: `erw`, since `Ext^q(A ⧸ Iⁿ, M)` is the term `((diagram _ q).obj _).obj M` of the colimit
  -- that `ιApp` is applied to only up to unfolding `localCohomology.diagram`
  erw [localCohomology.isoRightDerivedTorsionFunctor_hom_app_ιApp_extMk I q n M u hu]
  -- `Φ₂`: computing `R^q Γ_I(M) ≅ R^q Γ_Z(Spec A, M~)` through `J` and the flasque resolution `J~`
  have hK (k : ℕ) : TopCat.Presheaf.IsFlasque
      (((tildeSheafFunctor A).mapHomologicalComplex _).obj J.cocomplex |>.X k).obj :=
    have := J.injective k
    have : Module.Injective A (J.cocomplex.X k) := Module.injective_module_of_injective_object A _
    isFlasque_modulesSpecToSheaf (F := tilde (J.cocomplex.X k))
  have hA := rightDerivedTorsionFunctorIsoSupportedSections_hom_app_comp I Z hZ q J
  -- the flasque computation through `J~`, compared with the injective resolution `J'`
  have hB := Sheaf.rightDerivedSupportedSubmoduleSectionsObjIsoOfIsFlasque_hom_comp_homologyMap
    Z ((tildeSheafFunctor A).mapResolutionι J) hK ⊤ q J' ψ hι
  -- `Φ₃` sends the result to the `Ext` class of a cocycle of `Hom(Q_Z(Spec A), J')`
  rw [Sheaf.rightDerivedSupportedSubmoduleSectionsIso_hom_app_apply,
    ← ConcreteCategory.comp_apply _ (J'.isoRightDerivedObj _ q).hom, ← hB,
    ← Category.assoc, hA, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Iso.inv_hom_id_apply]
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
  -- `erw`: the cocycle's complex is `J` under the composite functor, not under its two factors
  erw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    J'.homologyLinearCoyonedaEquiv_moduleCatKerHomologyClass]
  -- the two cocycles `Q_Z(Spec A) ⟶ J'^q` correspond to the same supported section
  congr 1
  refine (Z.supportedFreeModuleSheafHomEquiv A ⊤ _).injective (Subtype.ext ?_)
  rw [← Category.assoc, Closeds.coe_supportedFreeModuleSheafHomEquiv_comp]
  simp only [NatTrans.mapHomologicalComplex_app_f, Functor.mapHomologicalComplex_map_f]
  -- `erw`: sections of `J'^q` lie in `supportedSubmoduleSectionsFunctor` and `supportedSubmodule`,
  -- and the cocycle in the evaluated `linearCoyoneda` and the sheaf Hom module
  erw [supportedFreeModuleSheafHomEquiv_supportedFreeModuleSheafToTildeQuotientPow_comp I Z
      (IsNoetherian.noetherian I),
    Sheaf.supportedSubmoduleSectionsRepresentableIso_inv_app_apply,
    LinearEquiv.apply_symm_apply, Sheaf.coe_supportedSubmoduleFunctor_map_hom_app_apply]

end

end AlgebraicGeometry

end TauCeti

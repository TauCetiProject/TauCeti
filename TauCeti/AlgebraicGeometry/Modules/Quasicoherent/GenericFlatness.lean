/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.Modules.Stalk

import Mathlib.RingTheory.Flat.Localization
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Generic flatness of quasi-coherent modules of finite type

Let `f : X ⟶ S` be a quasi-compact morphism locally of finite type to an integral scheme, and
let `M` be a quasi-coherent `𝒪_X`-module of finite type. Then `M` is flat over `S` above a dense
open subset `U ⊆ S`: for every `x ∈ X` with `f x ∈ U`, the stalk `M_x` is flat over the local
ring `𝒪_{S, f x}`, which acts on `M_x` through the stalk map `𝒪_{S, f x} ⟶ 𝒪_{X, x}`. This is the
module version of generic flatness; for `M = 𝒪_X` it is the flatness of `f` over a dense open
subset, `AlgebraicGeometry.Scheme.Hom.exists_dense_open_flat_of_isIntegral`.

Choose a nonempty affine open `A ⊆ S`, whose ring of sections `R = Γ(S, A)` is a domain, and
cover `f⁻¹(A)` by finitely many affine opens `W`. Each `Γ(X, W)` is a finitely generated
`R`-algebra and each `Γ(M, W)` a finite `Γ(X, W)`-module, so generic freeness
(`Module.freeLocus_mem_nhds_bot`) gives a nonzero `a_W ∈ R` such that `Γ(M, W)` is free over
`R` at every prime of `R` not containing `a_W`. Since the stalk `M_x` at `x ∈ W` is a localization
of `Γ(M, W)`, it is flat over `R` at such primes
(`PrimeSpectrum.flat_of_isLocalizedModule_of_comap_mem_freeLocus`), and so flat over the
localization `𝒪_{S, f x}` of `R`. The basic open set of `∏ a_W` is the required dense open.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.exists_dense_open_flat_stalk_of_isIntegral`: generic flatness
  of a quasi-coherent module of finite type over an integral base.

## References

* The Stacks Project, Proposition 29.28.1 (Tag 052A), and Lemmas 10.118.1 (Tag 051R) and
  10.118.2 (Tag 051S).
* H. Matsumura, *Commutative Ring Theory*, Theorem 24.1.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X S : Scheme.{u}}

/-- Let `A ⊆ S` and `W ⊆ f⁻¹(A)` be affine opens and `M` a quasi-coherent `𝒪_X`-module. If, for
a point `x ∈ W`, the prime of `Γ(S, A)` at `f x` lies in the free locus over `Γ(S, A)` of the
sections `Γ(M, W)`, then the stalk `M_x` is flat over `𝒪_{S, f x}`. -/
private theorem flat_stalk_of_primeIdealOf_mem_freeLocus (f : X ⟶ S) (M : X.Modules)
    [M.IsQuasicoherent] {A : S.Opens} (hA : IsAffineOpen A) {W : X.Opens} (hW : IsAffineOpen W)
    (hWA : W ≤ f ⁻¹ᵁ A) (x : W) :
    letI := (f.appLE A W hWA).hom.toAlgebra
    letI : Module Γ(S, A) Γ(M, W) := Module.compHom _ (f.appLE A W hWA).hom
    hA.primeIdealOf ⟨f x, hWA x.property⟩ ∈ Module.freeLocus Γ(S, A) Γ(M, W) →
    letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x) := by
  intro hfree
  let R := Γ(S, A)
  let B := Γ(X, W)
  let P := M.presheaf.stalk (x : X)
  let : Algebra R B := (f.appLE A W hWA).hom.toAlgebra
  let : Module R Γ(M, W) := Module.compHom _ (f.appLE A W hWA).hom
  let : Module (S.presheaf.stalk (f x)) P := Module.compHom _ (f.stalkMap x).hom
  have : IsScalarTower R B Γ(M, W) := IsScalarTower.of_compHom _ _ _
  -- `R` acts on `M_x` through `𝒪_{S, f x}`, which is the localization of `R` at `f x`.
  let : Algebra R (S.presheaf.stalk (f x)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨f x, hWA x.property⟩
  let : Module R P := Module.compHom _ (algebraMap R (S.presheaf.stalk (f x)))
  have : IsScalarTower R (S.presheaf.stalk (f x)) P := IsScalarTower.of_compHom _ _ _
  have : IsScalarTower R B P := by
    refine IsScalarTower.of_algebraMap_smul fun r m ↦ ?_
    have h := ConcreteCategory.congr_hom (f.appLE_germ A W hWA x.property) r
    simp only [CommRingCat.comp_apply] at h
    rw [section_smul_stalk_def, RingHom.algebraMap_toAlgebra, h,
      ← algebraMap_smul (S.presheaf.stalk (f x)) r m,
      TopCat.Presheaf.stalk_open_algebraMap S.presheaf (U := A) ⟨f x, hWA x.property⟩]
    exact (MulAction.compHom_smul_def (G := P) (f.stalkMap x).hom.toMonoidHom _ m).symm
  have := hA.isLocalization_stalk ⟨f x, hWA x.property⟩
  rw [Module.flat_iff_of_isLocalization (S.presheaf.stalk (f x))
    (hA.primeIdealOf ⟨f x, hWA x.property⟩).asIdeal.primeCompl]
  -- `M_x` is the localization of `Γ(M, W)` at the prime of `x`, which lies over that of `f x`.
  have := M.isLocalizedModule_germₗ x hW
  refine PrimeSpectrum.flat_of_isLocalizedModule_of_comap_mem_freeLocus (R := R)
    (hW.primeIdealOf x) (M.germₗ x) ?_
  rwa [RingHom.algebraMap_toAlgebra, IsAffineOpen.comap_primeIdealOf_appLE A hA W hW hWA x.property]

/-- Generic flatness above an affine open `A` of `S` whose ring of sections is a domain, for a
single affine open `W ⊆ f⁻¹(A)`: some nonzero `a ∈ Γ(S, A)` makes the stalks of `M` at the points
of `W` above the basic open set of `a` flat over `S`. -/
private theorem exists_ne_zero_flat_stalk_of_mem_basicOpen (f : X ⟶ S) [LocallyOfFiniteType f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] {A : S.Opens} (hA : IsAffineOpen A)
    [IsDomain Γ(S, A)] {W : X.Opens} (hW : IsAffineOpen W) (hWA : W ≤ f ⁻¹ᵁ A) :
    ∃ a : Γ(S, A), a ≠ 0 ∧ ∀ x : W, f x ∈ S.basicOpen a →
      letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x) := by
  let R := Γ(S, A)
  let B := Γ(X, W)
  let : Algebra R B := (f.appLE A W hWA).hom.toAlgebra
  let : Module R Γ(M, W) := Module.compHom _ (f.appLE A W hWA).hom
  have : IsScalarTower R B Γ(M, W) := IsScalarTower.of_compHom _ _ _
  have : Algebra.FiniteType R B := f.finiteType_appLE hA hW hWA
  have : Module.Finite B Γ(M, W) := M.finite_sections_of_isAffineOpen W hW
  -- Generic freeness gives a basic open neighbourhood of the generic point in the free locus.
  obtain ⟨_, ⟨a, rfl⟩, ha, hfree⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).mem_nhds_iff.mp
      (Module.freeLocus_mem_nhds_bot (B := B) Γ(M, W))
  refine ⟨a, by simpa using ha, fun x hx ↦ flat_stalk_of_primeIdealOf_mem_freeLocus f M hA hW hWA x
    (hfree ((PrimeSpectrum.mem_basicOpen _ _).mpr ?_))⟩
  exact (hA.mem_basicOpen_iff_notMem_primeIdealOf ⟨f x, hWA x.property⟩ a).mp hx

/-- **Generic flatness** of a quasi-coherent module of finite type over an integral base. Let
`f : X ⟶ S` be quasi-compact and locally of finite type with `S` integral, and let `M` be a
quasi-coherent `𝒪_X`-module of finite type. Then there is a dense open `U ⊆ S` over which `M` is
flat: for every `x` with `f x ∈ U`, the stalk `M_x` is flat over `𝒪_{S, f x}`, acting through the
stalk map of `f` at `x`. The base need not be Noetherian. -/
theorem exists_dense_open_flat_stalk_of_isIntegral [IsIntegral S] (f : X ⟶ S) [QuasiCompact f]
    [LocallyOfFiniteType f] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ U : S.Opens, Dense (U : Set S) ∧ ∀ x : X, f x ∈ U →
      letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x) := by
  classical
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨A, hA, hsA, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  have : Nonempty A := ⟨⟨s, hsA⟩⟩
  -- The preimage of the affine open `A` is covered by finitely many affine opens `W`.
  obtain ⟨I, hI, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (f.isCompact_preimage hA.isCompact)
  have := hI.fintype
  have hWA (W : I) : (W : X.Opens) ≤ f ⁻¹ᵁ A :=
    hcover ▸ le_biSup (fun W : X.affineOpens ↦ (W : X.Opens)) W.property
  choose a ha hflat using fun W : I ↦
    exists_ne_zero_flat_stalk_of_mem_basicOpen f M hA W.val.property (hWA W)
  -- The basic open set of the product of the chosen sections works for every `W` at once.
  refine ⟨S.basicOpen (∏ W, a W), (S.basicOpen _).isOpen.dense ?_, fun x hx ↦ ?_⟩
  · rw [← Opens.ne_bot_iff_nonempty, ne_eq, basicOpen_eq_bot_iff]
    exact Finset.prod_ne_zero_iff.mpr fun W _ ↦ ha W
  · have hxA : x ∈ f ⁻¹ᵁ A := S.basicOpen_le _ hx
    rw [hcover] at hxA
    simp only [Opens.mem_iSup] at hxA
    obtain ⟨W, hW, hxW⟩ := hxA
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ ⟨W, hW⟩)
    rw [hc, Scheme.basicOpen_mul] at hx
    exact hflat ⟨W, hW⟩ ⟨x, hxW⟩ hx.1

end AlgebraicGeometry.Scheme.Modules

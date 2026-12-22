/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.Boundaries
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Global sections and the cohomology sheaves of a complex

Let `X` be a scheme. Global sections `Γ(X, -)` are left exact, so for a complex `K` of
`𝒪_X`-modules they always commute with cycles, but in general not with cohomology: the
cohomology `Hᵐ(Γ(X, K))` of the complex of global sections and the global sections `Γ(X, Hᵐ(K))`
of the cohomology sheaf differ. This file gives conditions under which they agree, in the strong
form that `Γ(X, -)` preserves the homology of the short complex `K.sc m`, so that Mathlib's
`ShortComplex.mapHomologyIso` identifies `Hᵐ(Γ(X, K))` with `Γ(X, Hᵐ(K))` naturally.

* `Scheme.Modules.shortExact_map_sectionsFunctor`: global sections of a short exact sequence of
  `𝒪_X`-modules whose last map is surjective on global sections are short exact.
* `Scheme.Modules.preservesLeftHomologyOf_sectionsFunctor`: for a short complex
  `S = (M₁ ⟶ M₂ ⟶ M₃)`, global sections preserve the homology of `S` as soon as the kernel and
  the image of `M₁ ⟶ ker(M₂ ⟶ M₃)` have vanishing first cohomology.
* `Scheme.Modules.preservesLeftHomologyOf_sectionsFunctor_of_isQuasicoherent`: on an affine
  scheme, global sections preserve the homology of a short complex of quasi-coherent modules, by
  Serre's vanishing theorem.
* `Scheme.Modules.preservesLeftHomologyOf_sectionsFunctor_sc`: if `K` is bounded below, and its
  terms and its cohomology sheaves have no higher cohomology, then the sheaves of cycles and
  boundaries of `K` have no higher cohomology
  (`Scheme.Modules.subsingleton_cohomology_cycles_and_image_toCycles`), and global sections
  preserve the homology of every `K.sc m`. On an affine scheme this applies to a bounded below
  complex of injective modules whose cohomology sheaves are quasi-coherent.

The proof of `subsingleton_cohomology_cycles_and_image_toCycles` is dimension shifting along the
short exact sequences `0 ⟶ Zⁱ ⟶ Kⁱ ⟶ Bⁱ⁺¹ ⟶ 0` and `0 ⟶ Bⁱ ⟶ Zⁱ ⟶ Hⁱ ⟶ 0`, by induction on
`i` starting below the lowest nonzero term.

These statements are the bounded below input to the computation of the cohomology of unbounded
complexes with quasi-coherent cohomology on affine schemes, in
`TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections`.

## References

* [Stacks: Section 36.3](https://stacks.math.columbia.edu/tag/06YZ), complexes with
  quasi-coherent cohomology on affine schemes.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Sections over an open of a short exact sequence of `𝒪_X`-modules whose last map is
surjective on those sections form a short exact sequence of modules. -/
theorem shortExact_map_sectionsFunctor {S : ShortComplex X.Modules} (hS : S.ShortExact)
    {U : X.Opens} (hg : Function.Surjective (S.g.app U)) :
    (S.map (Scheme.Modules.sectionsFunctor U)).ShortExact := by
  have : Epi ((Scheme.Modules.sectionsFunctor U).map S.g) :=
    (ModuleCat.epi_iff_surjective _).2 hg
  exact hS.map_of_epi (Scheme.Modules.sectionsFunctor U)

/-- **Global sections preserve the homology of a short complex with acyclic boundaries.** For a
short complex `S = (M₁ ⟶ M₂ ⟶ M₃)` of `𝒪_X`-modules, if the kernel and the image of the map
`M₁ ⟶ ker(M₂ ⟶ M₃)` have vanishing first cohomology, then global sections preserve the
homology of `S`: the homology of the complex of global sections is the module of global sections
of the homology. -/
theorem preservesLeftHomologyOf_sectionsFunctor (S : ShortComplex X.Modules)
    (h₁ : Subsingleton (Cohomology (kernel S.toCycles) 1))
    (h₂ : Subsingleton (Cohomology (image S.toCycles) 1)) :
    (Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).PreservesLeftHomologyOf S := by
  let G := Scheme.Modules.sectionsFunctor (⊤ : X.Opens)
  -- global sections preserve the cokernel of `S.toCycles`: on global sections,
  -- `Γ(M₁) ⟶ Γ(ker) ⟶ Γ(coker) ⟶ 0` is exact
  have hK := (ShortComplex.exact_kernel S.toCycles).shortExact_factorThruImage
  have hI := ShortComplex.shortExact_image_ι_cokernel_π S.toCycles
  have hsurj : Function.Surjective ((cokernel.π S.toCycles).app ⊤) := sections_surjective hI h₂
  have : Epi (G.map (factorThruImage S.toCycles)) :=
    (ModuleCat.epi_iff_surjective _).2 (sections_surjective hK h₁)
  have hI' := shortExact_map_sectionsFunctor hI hsurj
  have := hI'.epi_g
  have hcok : IsColimit ((CokernelCofork.ofπ (cokernel.π S.toCycles)
      (cokernel.condition S.toCycles)).map G) :=
    isCokernelEpiComp hI'.exact.gIsCokernel
      (G.map (factorThruImage S.toCycles)) (by
        -- Expose the mapped short complex's first map so G.map_comp applies.
        change G.map S.toCycles = G.map _ ≫ G.map _
        rw [← G.map_comp, image.fac])
  have : PreservesColimit (parallelPair S.toCycles 0) G :=
    preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel S.toCycles)
      ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hcok)
  have : S.leftHomologyData.IsPreservedBy G := { g := inferInstance, f' := this }
  exact Functor.PreservesLeftHomologyOf.mk' G S.leftHomologyData

/-- **Global sections preserve the homology of quasi-coherent short complexes on affine schemes.**
On an affine scheme, global sections preserve the homology of a short complex whose first two
terms are quasi-coherent: the kernel and image of its first map are quasi-coherent and acyclic. -/
theorem preservesLeftHomologyOf_sectionsFunctor_of_isQuasicoherent [IsAffine X]
    (S : ShortComplex X.Modules) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] :
    (Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).PreservesLeftHomologyOf S := by
  let eK : kernel S.toCycles ≅ kernel S.f :=
    (kernelCompMono S.toCycles S.iCycles).symm ≪≫ kernelIsoOfEq S.toCycles_i
  let eI : image S.toCycles ≅ image S.f :=
    image.isoStrongEpiMono (factorThruImage S.toCycles) (image.ι S.toCycles ≫ S.iCycles)
      (by simp)
  have : (kernel S.toCycles).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso eK.symm inferInstance
  have : (image S.toCycles).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso eI.symm inferInstance
  -- the kernel and the image of `S.toCycles` are quasi-coherent
  exact preservesLeftHomologyOf_sectionsFunctor S
    (Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (kernel S.toCycles) 0)
    (Scheme.Modules.subsingleton_cohomology_succ_of_isAffine (image S.toCycles) 0)

section Complex

variable (K : CochainComplex X.Modules ℤ)

/-- **Acyclicity of cycles and boundaries.** If a complex `K` of `𝒪_X`-modules vanishes below some
degree, and its terms and its cohomology sheaves have no higher cohomology, then neither have its
sheaves of cycles `Zⁱ` nor its sheaves of boundaries, the images of `Kⁱ ⟶ Zⁱ⁺¹`. -/
theorem subsingleton_cohomology_cycles_and_image_toCycles (a : ℤ) [K.IsStrictlyGE a]
    (hX : ∀ i p, Subsingleton (Cohomology (K.X i) (p + 1)))
    (hH : ∀ i p, Subsingleton (Cohomology (K.homology i) (p + 1))) (i : ℤ) :
    (∀ p, Subsingleton (Cohomology (K.cycles i) (p + 1))) ∧
      ∀ j, i + 1 = j → ∀ p, Subsingleton (Cohomology (image (K.toCycles i j)) (p + 1)) := by
  -- `0 ⟶ Zⁱ ⟶ Kⁱ ⟶ Bʲ ⟶ 0`: the boundaries `Bʲ` are acyclic as soon as the cycles `Zⁱ` are
  have hB (i j : ℤ) (hij : i + 1 = j) (hZ : ∀ p, Subsingleton (Cohomology (K.cycles i) (p + 1)))
      (p : ℕ) : Subsingleton (Cohomology (kernel (K.homologyπ j)) (p + 1)) := by
    have := K.epi_toBoundaries (i := i) (j := j) (by simpa using hij)
    have hS : (ShortComplex.mk _ _ (K.iCycles_toBoundaries i j)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _
          (K.toBoundariesIsCokernel (by simpa using hij)) }
    exact subsingleton_cohomology_X₃ hS (p + 1) (p + 1 + 1) rfl (hX i p) (hZ (p + 1))
  -- below `a` everything vanishes
  have hzero (i : ℤ) (hi : i < a) (p : ℕ) : Subsingleton (Cohomology (K.cycles i) (p + 1)) :=
    subsingleton_cohomology_of_isZero
      ((K.isZero_of_isStrictlyGE a i hi).of_mono (K.iCycles i)) _
  suffices h : ∀ k : ℕ, ∀ p, Subsingleton (Cohomology (K.cycles (a - 1 + k)) (p + 1)) by
    have hZ (i : ℤ) : ∀ p, Subsingleton (Cohomology (K.cycles i) (p + 1)) := by
      by_cases hi : a - 1 ≤ i
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = a - 1 + k := ⟨(i - (a - 1)).toNat, by lia⟩
        exact h k
      · exact hzero i (by lia)
    refine ⟨hZ i, fun j hij p ↦ ?_⟩
    -- the boundaries are the image of `Kⁱ ⟶ Zʲ`
    have := K.epi_toBoundaries (i := i) (j := j) (by simpa using hij)
    have := strongEpi_of_epi (K.toBoundaries i j)
    exact (_root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
      (image.isoStrongEpiMono (K.toBoundaries i j) (kernel.ι (K.homologyπ j))
        (K.toBoundaries_ι i j)) _).mp (hB i j hij (hZ i) p)
  intro k
  induction k with
  | zero => exact hzero _ (by lia)
  | succ k ih =>
    rw [show a - 1 + ((k + 1 : ℕ) : ℤ) = a - 1 + k + 1 by push_cast; ring]
    set i := a - 1 + (k : ℤ)
    -- `0 ⟶ Bⁱ⁺¹ ⟶ Zⁱ⁺¹ ⟶ Hⁱ⁺¹ ⟶ 0`
    intro p
    have hS : (ShortComplex.mk _ _ (kernel.condition (K.homologyπ (i + 1)))).ShortExact :=
      { exact := ShortComplex.exact_kernel _ }
    exact subsingleton_cohomology_X₂ hS (p + 1) (hB i (i + 1) rfl ih p) (hH (i + 1) p)

/-- **Global sections commute with the cohomology of bounded below complexes with `Γ`-acyclic
terms and cohomology sheaves.** If a complex `K` of `𝒪_X`-modules vanishes below some degree, and
its terms and its cohomology sheaves have no higher cohomology, then global sections preserve the
homology of `K` in every degree `j`: `Hʲ(Γ(X, K)) ≅ Γ(X, Hʲ(K))`, via
`ShortComplex.mapHomologyIso`. -/
theorem preservesLeftHomologyOf_sectionsFunctor_sc (a : ℤ) [K.IsStrictlyGE a]
    (hX : ∀ i p, Subsingleton (Cohomology (K.X i) (p + 1)))
    (hH : ∀ i p, Subsingleton (Cohomology (K.homology i) (p + 1))) (j : ℤ) :
    (Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).PreservesLeftHomologyOf (K.sc j) := by
  have h := subsingleton_cohomology_cycles_and_image_toCycles K a hX hH ((ComplexShape.up ℤ).prev j)
  exact preservesLeftHomologyOf_sectionsFunctor (K.sc j)
    ((_root_.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
      (K.kernelToCyclesIso _ j (by simp)) _).mpr (h.1 0)) (h.2 j (by simp) 0)

end Complex

end TauCeti.AlgebraicGeometry.Scheme.Modules

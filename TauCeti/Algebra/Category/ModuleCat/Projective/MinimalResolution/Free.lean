/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import TauCeti.Algebra.Homology.ModuleCat.Minimal.Basic
public import TauCeti.RingTheory.LocalRing.Module

/-!
# Minimal free resolutions over a Noetherian local ring

Let `(R, 𝔪)` be a Noetherian local ring and `M` a finite `R`-module. Then `M` has a *minimal
free resolution*

`⋯ ⟶ F₂ ⟶ F₁ ⟶ F₀ ⟶ M ⟶ 0`

by finite free modules, every differential `Fᵢ₊₁ ⟶ Fᵢ` having image in `𝔪 • Fᵢ`
(`ModuleCat.minimalFreeResolution`). No bound on the projective dimension of `M` is assumed, so
the resolution may be infinite: over `k[x]/(x²)`, for instance, the residue field `k` has the
minimal free resolution all of whose differentials are multiplication by `x`. Minimal free
resolutions are where eventual periodicity of resolutions over a hypersurface is read off
(Eisenbud), since their terms and differentials do not depend on choices.

The resolution is built by iterating minimal covers. Every finite module `X` is the image of a
finite free module `F` under a surjection `F ↠ X` whose kernel lies in `𝔪 • F`
(`TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul_shrink`). Covering `M` and
then, again and again, the kernel of the last map, gives the resolution: since `R` is
Noetherian, each kernel is a submodule of a finite free module and so finite, and the image of
each differential is the kernel of the previous map, which lies in `𝔪` times its source. The
assembly with `ChainComplex.mk'` follows Mathlib's `CategoryTheory.ProjectiveResolution.of`, with
minimal covers in place of projective covers.

Two minimal projective resolutions with finite terms are isomorphic as complexes over `M`
(`CategoryTheory.ProjectiveResolution.isoOfMinimal`), so the resolution constructed here is
unique up to isomorphism, and its terms and differentials are invariants of `M`. When `M` has
projective dimension at most `n`, a minimal free resolution of length at most `n` is
`ModuleCat.exists_projectiveResolution_finite_free_minimal`.

## Main definitions

* `ModuleCat.minimalFreeResolution`: a minimal free resolution of a finite module over a
  Noetherian local ring.

## Main results

* `ModuleCat.isMinimal_minimalFreeResolution_complex`: every differential of
  `ModuleCat.minimalFreeResolution M` has image in the maximal ideal times its target.
* The instances `ModuleCat.finite_minimalFreeResolution_complex_X` and
  `ModuleCat.free_minimalFreeResolution_complex_X`: its terms are finite free modules.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Section 20:
  minimal free resolutions.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Section 1.3.
* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. **260** (1980), Section 6.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u v

namespace ModuleCat

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]

/-! ### Minimal covers -/

/-- Every module `X` receives a map from a finite free module, which is a surjection with kernel
in `𝔪` times its source when `X` is finite. The map chosen for a module that is not finite is
never used. -/
private theorem exists_minimalCover (X : ModuleCat.{v} R) :
    ∃ (F : ModuleCat.{v} R) (p : F ⟶ X), Module.Finite R F ∧ Module.Free R F ∧
      (Module.Finite R X →
        Function.Surjective p.hom ∧ LinearMap.ker p.hom ≤ maximalIdeal R • ⊤) := by
  by_cases hX : Module.Finite R X
  · obtain ⟨n, g, hg, hker⟩ :=
      TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul_shrink (R := R) X
    exact ⟨of R (Fin n → Shrink.{v} R), ofHom g, inferInstanceAs (Module.Finite R (Fin n → _)),
      inferInstanceAs (Module.Free R (Fin n → _)), fun _ ↦ ⟨hg, hker⟩⟩
  · exact ⟨of R (Fin 0 → Shrink.{v} R), 0, inferInstanceAs (Module.Finite R (Fin 0 → _)),
      inferInstanceAs (Module.Free R (Fin 0 → _)), fun h ↦ (hX h).elim⟩

/-- The source of the chosen minimal cover of `X`. -/
private noncomputable def coverObj (X : ModuleCat.{v} R) : ModuleCat.{v} R :=
  (exists_minimalCover X).choose

/-- The chosen minimal cover of `X`. -/
private noncomputable def cover (X : ModuleCat.{v} R) : coverObj X ⟶ X :=
  (exists_minimalCover X).choose_spec.choose

private instance (X : ModuleCat.{v} R) : Module.Finite R (coverObj X) :=
  (exists_minimalCover X).choose_spec.choose_spec.1

private instance (X : ModuleCat.{v} R) : Module.Free R (coverObj X) :=
  (exists_minimalCover X).choose_spec.choose_spec.2.1

private theorem surjective_cover (X : ModuleCat.{v} R) [Module.Finite R X] :
    Function.Surjective (cover X).hom :=
  ((exists_minimalCover X).choose_spec.choose_spec.2.2 inferInstance).1

private theorem ker_cover_le (X : ModuleCat.{v} R) [Module.Finite R X] :
    LinearMap.ker (cover X).hom ≤ maximalIdeal R • ⊤ :=
  ((exists_minimalCover X).choose_spec.choose_spec.2.2 inferInstance).2

/-! ### Covering the kernel of a map -/

/-- The minimal cover of the kernel of `f`, followed by the inclusion of that kernel. -/
private noncomputable def coverKer {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    coverObj (of R (LinearMap.ker f.hom)) ⟶ X :=
  cover (of R (LinearMap.ker f.hom)) ≫ ofHom (LinearMap.ker f.hom).subtype

private theorem coverKer_comp {X Y : ModuleCat.{v} R} (f : X ⟶ Y) : coverKer f ≫ f = 0 := by
  ext x
  exact ((cover (of R (LinearMap.ker f.hom))).hom x).property

/-! ### The complex -/

variable (M : ModuleCat.{v} R)

/-- The complex `⋯ ⟶ F₁ ⟶ F₀` obtained by covering `M` minimally and then, at each step, the
kernel of the last differential. -/
private noncomputable def complex : ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.mk' _ _ (coverKer (cover M)) fun f ↦ ⟨_, coverKer f, coverKer_comp f⟩

private theorem complex_d_one_zero : (complex M).d 1 0 = coverKer (cover M) :=
  ChainComplex.mk'_d_1_0 ..

private theorem complex_d_one_zero_comp_cover : (complex M).d 1 0 ≫ cover M = 0 := by
  rw [complex_d_one_zero]
  exact coverKer_comp _

/-- Each later differential is, up to an isomorphism of its source, the cover of the kernel of
the previous one. -/
private theorem exists_complex_d_succ (n : ℕ) :
    ∃ e : (complex M).X (n + 2) ≅ coverObj (of R (LinearMap.ker ((complex M).d (n + 1) n).hom)),
      (complex M).d (n + 2) (n + 1) = e.hom ≫ coverKer ((complex M).d (n + 1) n) :=
  ⟨_, ChainComplex.mk'_d ..⟩

private theorem finite_free_complex_X :
    ∀ n, Module.Finite R ((complex M).X n) ∧ Module.Free R ((complex M).X n)
  | 0 => ⟨inferInstanceAs (Module.Finite R (coverObj M)),
      inferInstanceAs (Module.Free R (coverObj M))⟩
  | 1 => ⟨inferInstanceAs (Module.Finite R (coverObj _)),
      inferInstanceAs (Module.Free R (coverObj _))⟩
  | n + 2 =>
    let e := (ChainComplex.mk'XIso _ _ (coverKer (cover M))
      (fun f ↦ ⟨_, coverKer f, coverKer_comp f⟩) n).toLinearEquiv
    ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

private instance (n : ℕ) : Module.Finite R ((complex M).X n) := (finite_free_complex_X M n).1

private instance (n : ℕ) : Module.Free R ((complex M).X n) := (finite_free_complex_X M n).2

variable [IsNoetherianRing R]

/-- The kernel of a map out of a finite module is finite, since `R` is Noetherian. -/
private instance {X Y : ModuleCat.{v} R} [Module.Finite R X] (f : X ⟶ Y) :
    Module.Finite R (of R (LinearMap.ker f.hom)) :=
  inferInstanceAs (Module.Finite R (LinearMap.ker f.hom))

private theorem range_coverKer {X Y : ModuleCat.{v} R} [Module.Finite R X] (f : X ⟶ Y) :
    LinearMap.range (coverKer f).hom = LinearMap.ker f.hom := by
  rw [coverKer, hom_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (surjective_cover _)), hom_ofHom, Submodule.range_subtype]

private theorem ker_coverKer_le {X Y : ModuleCat.{v} R} [Module.Finite R X] (f : X ⟶ Y) :
    LinearMap.ker (coverKer f).hom ≤ maximalIdeal R • ⊤ := by
  rw [coverKer, hom_comp, hom_ofHom,
    LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _)]
  exact ker_cover_le _

private theorem range_complex_d_one_zero :
    LinearMap.range ((complex M).d 1 0).hom = LinearMap.ker (cover M).hom :=
  (congrArg (fun g ↦ LinearMap.range (Hom.hom g)) (complex_d_one_zero M)).trans
    (range_coverKer _)

private theorem ker_complex_d_one_zero_le :
    LinearMap.ker ((complex M).d 1 0).hom ≤ maximalIdeal R • ⊤ :=
  (congrArg (fun g ↦ LinearMap.ker (Hom.hom g)) (complex_d_one_zero M)).le.trans
    (ker_coverKer_le _)

/-- The image of each differential is the kernel of the previous map, the augmentation `F₀ ↠ M`
coming first. -/
private theorem range_complex_d_succ (n : ℕ) :
    LinearMap.range ((complex M).d (n + 2) (n + 1)).hom =
      LinearMap.ker ((complex M).d (n + 1) n).hom := by
  obtain ⟨e, he⟩ := exists_complex_d_succ M n
  rw [he, hom_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (ConcreteCategory.bijective_of_isIso e.hom).2), range_coverKer]

/-- Every differential has kernel in `𝔪` times its source. -/
private theorem ker_complex_d_le : ∀ n,
    LinearMap.ker ((complex M).d (n + 1) n).hom ≤ maximalIdeal R • ⊤
  | 0 => ker_complex_d_one_zero_le M
  | n + 1 => by
    intro x hx
    obtain ⟨e, he⟩ := exists_complex_d_succ M n
    rw [he, LinearMap.mem_ker, hom_comp, LinearMap.comp_apply] at hx
    have hm := Submodule.smul_top_le_comap_smul_top (maximalIdeal R) e.inv.hom
      (ker_coverKer_le _ hx)
    simpa using hm

private theorem complex_exactAt_succ (n : ℕ) : (complex M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  exact (range_complex_d_succ M n).ge

variable [Module.Finite R M]

private theorem isMinimal_complex : (complex M).IsMinimal := by
  rw [ChainComplex.isMinimal_iff_range_d_succ_le_maximalIdeal_smul]
  rintro (_ | n)
  · exact (range_complex_d_one_zero M).trans_le (ker_cover_le M)
  · rw [range_complex_d_succ]
    exact ker_complex_d_le M n

/-! ### The resolution -/

/-- **Minimal free resolutions.** Over a Noetherian local ring `(R, 𝔪)`, a finite module `M` has
a projective resolution `⋯ ⟶ F₁ ⟶ F₀ ⟶ M` by finite free modules in which every differential
`Fᵢ₊₁ ⟶ Fᵢ` has image in `𝔪 • Fᵢ`. Its projective dimension need not be finite.

The terms are finite and free (`ModuleCat.finite_minimalFreeResolution_complex_X`,
`ModuleCat.free_minimalFreeResolution_complex_X`) and the complex is minimal
(`ModuleCat.isMinimal_minimalFreeResolution_complex`). Any other minimal projective resolution
of `M` with finite terms is isomorphic to it (`CategoryTheory.ProjectiveResolution.isoOfMinimal`).
-/
noncomputable def minimalFreeResolution : ProjectiveResolution M where
  complex := complex M
  projective n := ModuleCat.projective_of_categoryTheory_projective _
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨cover M, complex_d_one_zero_comp_cover M⟩
  quasiIso := ⟨fun n ↦ by
    rcases n with _ | n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
        ((complex M).shape _ _ (by simp)) (HomologicalComplex.single_obj_d (c := .down ℕ) ..)
        (HomologicalComplex.single_obj_d (c := .down ℕ) ..)]
      refine ⟨?_, (epi_iff_surjective _).2 (surjective_cover M)⟩
      rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
      exact (range_complex_d_one_zero M).ge
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact complex_exactAt_succ M n⟩

/-- The terms of `ModuleCat.minimalFreeResolution M` are finite modules. -/
instance finite_minimalFreeResolution_complex_X (n : ℕ) :
    Module.Finite R ((minimalFreeResolution M).complex.X n) :=
  inferInstanceAs (Module.Finite R ((complex M).X n))

/-- The terms of `ModuleCat.minimalFreeResolution M` are free modules. -/
instance free_minimalFreeResolution_complex_X (n : ℕ) :
    Module.Free R ((minimalFreeResolution M).complex.X n) :=
  inferInstanceAs (Module.Free R ((complex M).X n))

/-- `ModuleCat.minimalFreeResolution M` is minimal: every differential `Fᵢ₊₁ ⟶ Fᵢ` has image in
`𝔪 • Fᵢ`. -/
theorem isMinimal_minimalFreeResolution_complex :
    (minimalFreeResolution M).complex.IsMinimal :=
  isMinimal_complex M

end ModuleCat

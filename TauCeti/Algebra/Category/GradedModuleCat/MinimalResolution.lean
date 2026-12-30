/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Resolution
public import TauCeti.Algebra.Homology.GradedModuleCat.Minimal

/-!
# Ext and uniqueness of minimal graded resolutions

For a minimal graded projective resolution, every differential has image in the positive-degree
algebra action. Against a target annihilated by that action, the Hom complex has zero
differentials. Its terms therefore compute Ext in every degree, including degree zero.

`GradedProjectiveResolution.IsMinimal.extLinearEquiv` identifies graded Hom from the `n`th
resolution term with `Extⁿ`. The vanishing characterization converts diagonal Ext vanishing
into vanishing of graded Hom, without assuming the resolution is linear. The equivalence is
natural in the target. Neither nonnegative grading nor semisimplicity is needed for this
computation; those hypotheses enter when detecting generating degrees or constructing minimal
resolutions.

`GradedProjectiveResolution.exists_isMinimal_of_forall_cover` assembles a minimal resolution from
any supply of minimal projective surjections that is stable under passing to kernels.

`GradedProjectiveResolution.IsMinimal.isGradedMinimal_complex` identifies the underlying complex
of a minimal resolution as minimal. If each term is bounded below in internal degree, any chain
endomorphism homotopic to the identity is therefore an isomorphism by
`HomologicalComplex.IsGradedMinimal.isIso_of_homotopy_id`.
When the scalar pieces decompose the algebra, any two minimal graded projective resolutions
of the same module with terms bounded below in internal degree are isomorphic as chain complexes
and term-by-term in `GradedModuleCat`
(`GradedProjectiveResolution.IsMinimal.isoOfMinimal`,
`GradedProjectiveResolution.IsMinimal.termObjIso`).

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Section 1.2, for the minimal-resolution computation underlying the diagonal Ext criterion.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Section 20
  (Theorem 20.2 and Lemma 20.3), for uniqueness up to isomorphism of minimal projective
  resolutions.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded
  projectives and graded Nakayama.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Section 2.4, for computing Ext
  from projective resolutions and homotopy uniqueness of projective resolutions.

The uniqueness argument adapts `HomologicalComplex.IsMinimal`
(`TauCeti.Algebra.Homology.ModuleCat.Minimal`) and
`CategoryTheory.ProjectiveResolution.isoOfMinimal`
(`TauCeti.Algebra.Category.ModuleCat.Projective.MinimalResolution.Uniqueness`) to graded modules,
using Mathlib's `CategoryTheory.ProjectiveResolution.homotopyEquiv` for the comparison homotopy
equivalence.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {M N N' : GradedModuleCat.{v} 𝒜}

namespace GradedProjectiveResolution

variable {r : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}

/-- Every differential of a minimal resolution dies after mapping to a target annihilated by
positive-degree scalars. -/
@[reassoc (attr := simp)]
theorem IsMinimal.differential_comp_eq_zero (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥)
    (n : ℕ) (f : r.termObj n ⟶ N) : r.differential n ≫ f = 0 := by
  have hker : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k (r.X n)) ≤
      LinearMap.ker (f.hom.restrictScalars k) := by
    refine Submodule.smul_le.mpr fun a ha x _ ↦ ?_
    have hz := Submodule.smul_mem_smul ha (Submodule.mem_top : f.hom x ∈ (⊤ : Submodule k N))
    rw [hN] at hz
    simpa only [LinearMap.mem_ker, LinearMap.restrictScalars_apply, map_smul,
      Submodule.mem_bot] using hz
  apply GradedModuleCat.hom_ext
  ext x
  exact hker (isMinimal_iff.mp hr n x)

/-- Precomposition with the augmentation of a minimal resolution is an equivalence for a
positive-action-annihilated target. This also explains the degree-zero Ext computation. -/
noncomputable def IsMinimal.augmentationLinearEquiv (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥) :
    (M ⟶ N) ≃ₗ[k] (r.termObj 0 ⟶ N) :=
  r.augmentationLinearEquiv (hr.differential_comp_eq_zero hN 0)

/-- The augmentation equivalence is precomposition with the original augmentation. -/
@[simp]
theorem IsMinimal.augmentationLinearEquiv_apply (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥) (f : M ⟶ N) :
    hr.augmentationLinearEquiv hN f = r.augmentation ≫ f :=
  r.augmentationLinearEquiv_apply (hr.differential_comp_eq_zero hN 0) f

open GradedModuleCat in
/-- Iterating minimal projective surjections along successive kernels gives a minimal resolution.
Suppose every graded module satisfying `S` is the target of a projective surjection whose kernel
lies in the positive-degree action on the source, whose source satisfies `T`, and whose kernel
again satisfies `S`. Then every graded module satisfying `S` has a minimal graded projective
resolution all of whose terms satisfy `T`. -/
theorem exists_isMinimal_of_forall_cover (S T : GradedModuleCat.{v} 𝒜 → Prop)
    (hcover : ∀ N, S N → ∃ (P : GradedModuleCat.{v} 𝒜) (π : P ⟶ N), Module.Projective A P ∧
      Function.Surjective π.hom ∧
      (∀ x, π.hom x = 0 → x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k P)) ∧
      T P ∧ S (kernelObj π))
    (M : GradedModuleCat.{v} 𝒜) (hM : S M) :
    ∃ r : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading,
      r.IsMinimal ∧ ∀ n, T (r.termObj n) := by
  choose P π hP hπ hmin hT hS using fun N : {N // S N} => hcover N.val N.property
  -- The successive kernels, starting from `M`.
  let K : ℕ → {N // S N} := fun n => Nat.rec ⟨M, hM⟩ (fun _ N => ⟨kernelObj (π N), hS N⟩) n
  refine ⟨{
    X := fun n => P (K n)
    grading := fun n => (P (K n)).grading
    projective := fun n => hP (K n)
    d := fun n => (π (K (n + 1)) ≫ kernelι (π (K n))).hom
    π := (π (K 0)).hom
    isHomogeneous_d := fun n => (π (K (n + 1)) ≫ kernelι (π (K n))).isHomogeneous
    isHomogeneous_π := (π (K 0)).isHomogeneous
    surjective_π := hπ (K 0)
    exact_d_π := by
      rw [GradedModuleCat.hom_comp, hom_kernelι]
      exact (hπ (K (0 + 1))).comp_exact_iff_exact.mpr (LinearMap.exact_subtype_ker_map _)
    exact_d_d := fun n => by
      rw [GradedModuleCat.hom_comp, hom_kernelι, GradedModuleCat.hom_comp, hom_kernelι,
        (Submodule.injective_subtype _).comp_exact_iff_exact]
      exact (hπ (K (n + 2))).comp_exact_iff_exact.mpr (LinearMap.exact_subtype_ker_map _) },
    isMinimal_iff.mpr fun n x => hmin (K n) _ (π (K (n + 1)) |>.hom x).property, fun n => hT (K n)⟩

/-- The underlying complex of a graded projective resolution is minimal precisely when the
resolution is minimal. Adapted from Richard Eager's unpublished Lean formalization of
Grassmannians. -/
@[simp]
theorem isGradedMinimal_complex_iff : r.complex.IsGradedMinimal ↔ r.IsMinimal := by
  rw [HomologicalComplex.isGradedMinimal_iff_forall_rel, isMinimal_iff, positivePart_eq_iSup]
  constructor
  · intro h n
    have hn := h (n + 1) n (ComplexShape.down_mk _ _ rfl)
    rw [r.complex_d] at hn
    simpa only [differential, GradedModuleCat.hom_ofHom] using hn
  · intro h i j hij
    obtain rfl : j + 1 = i := hij
    rw [r.complex_d]
    simpa only [differential, GradedModuleCat.hom_ofHom] using h j

/-- The chain complex of a minimal graded projective resolution is minimal. -/
theorem IsMinimal.isGradedMinimal_complex (hr : r.IsMinimal) : r.complex.IsGradedMinimal :=
  isGradedMinimal_complex_iff.mpr hr

variable [DirectSum.Decomposition 𝒜]

/-- **Uniqueness of minimal graded projective resolutions.** When the scalar pieces decompose the
algebra, any two minimal graded projective resolutions of `M` whose terms have bounded-below
gradings are isomorphic as chain complexes in `GradedModuleCat 𝒜`. -/
noncomputable def IsMinimal.isoOfMinimal
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) :
    r.toProjectiveResolution.complex ≅ r₂.toProjectiveResolution.complex :=
  have h₁ : r.toProjectiveResolution.complex.IsGradedMinimal := by
    rw [r.toProjectiveResolution_complex]
    exact hr₁.isGradedMinimal_complex
  have h₂ : r₂.toProjectiveResolution.complex.IsGradedMinimal := by
    rw [r₂.toProjectiveResolution_complex]
    exact hr₂.isGradedMinimal_complex
  have := h₁.isIso_hom_of_homotopyEquiv h₂
    (fun n ↦ by rw [r.toProjectiveResolution_complex, complex_X]; exact hb₁ n)
    (fun n ↦ by rw [r₂.toProjectiveResolution_complex, complex_X]; exact hb₂ n)
    (r.toProjectiveResolution.homotopyEquiv r₂.toProjectiveResolution)
  asIso (r.toProjectiveResolution.homotopyEquiv r₂.toProjectiveResolution).hom

/-- The comparison isomorphism of minimal resolutions uses the forward chain map of
`ProjectiveResolution.homotopyEquiv`. -/
theorem IsMinimal.isoOfMinimal_hom
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) :
    (hr₁.isoOfMinimal hr₂ hb₁ hb₂).hom =
      (r.toProjectiveResolution.homotopyEquiv r₂.toProjectiveResolution).hom :=
  (rfl)

/-- The forward comparison isomorphism of minimal resolutions commutes with the augmentations. -/
@[reassoc (attr := simp)]
theorem IsMinimal.isoOfMinimal_hom_π
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) :
    (hr₁.isoOfMinimal hr₂ hb₁ hb₂).hom ≫ r₂.toProjectiveResolution.π =
      r.toProjectiveResolution.π := by
  rw [hr₁.isoOfMinimal_hom, ProjectiveResolution.homotopyEquiv_hom_π]

/-- The inverse comparison isomorphism of minimal resolutions commutes with the augmentations. -/
@[reassoc (attr := simp)]
theorem IsMinimal.isoOfMinimal_inv_π
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) :
    (hr₁.isoOfMinimal hr₂ hb₁ hb₂).inv ≫ r.toProjectiveResolution.π =
      r₂.toProjectiveResolution.π := by
  rw [Iso.inv_comp_eq, hr₁.isoOfMinimal_hom_π]

/-- **Termwise uniqueness of minimal graded projective resolutions.** Any two minimal graded
projective resolutions of `M` whose terms have bounded-below gradings have isomorphic terms in
every homological degree. -/
noncomputable def IsMinimal.termObjIso
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) (n : ℕ) :
    r.termObj n ≅ r₂.termObj n :=
  (r.toProjectiveResolutionXIso n).symm ≪≫
    (HomologicalComplex.eval _ _ n).mapIso (hr₁.isoOfMinimal hr₂ hb₁ hb₂) ≪≫
    r₂.toProjectiveResolutionXIso n

/-- In homological degree `n`, `termObjIso` conjugates the `n`th component of `isoOfMinimal` by the
term identifications `toProjectiveResolutionXIso`. -/
theorem IsMinimal.termObjIso_hom
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) (n : ℕ) :
    (hr₁.termObjIso hr₂ hb₁ hb₂ n).hom =
      (r.toProjectiveResolutionXIso n).inv ≫
        (hr₁.isoOfMinimal hr₂ hb₁ hb₂).hom.f n ≫
        (r₂.toProjectiveResolutionXIso n).hom :=
  (rfl)

/-- The forward termwise isomorphism of minimal resolutions commutes with differentials. -/
@[reassoc (attr := simp)]
theorem IsMinimal.termObjIso_hom_comp_differential
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) (n : ℕ) :
    (hr₁.termObjIso hr₂ hb₁ hb₂ (n + 1)).hom ≫ r₂.differential n =
      r.differential n ≫ (hr₁.termObjIso hr₂ hb₁ hb₂ n).hom := by
  have hcomm := (hr₁.isoOfMinimal hr₂ hb₁ hb₂).hom.comm (n + 1) n
  rw [r.toProjectiveResolution_complex_d, r₂.toProjectiveResolution_complex_d] at hcomm
  have hcomm' := congrArg
    (fun φ ↦ (r.toProjectiveResolutionXIso (n + 1)).inv ≫ φ ≫
      (r₂.toProjectiveResolutionXIso n).hom) hcomm
  simpa only [IsMinimal.termObjIso_hom, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using hcomm'

/-- The inverse termwise isomorphism of minimal resolutions commutes with differentials. -/
@[reassoc (attr := simp)]
theorem IsMinimal.termObjIso_inv_comp_differential
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) (n : ℕ) :
    (hr₁.termObjIso hr₂ hb₁ hb₂ (n + 1)).inv ≫ r.differential n =
      r₂.differential n ≫ (hr₁.termObjIso hr₂ hb₁ hb₂ n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hr₁.termObjIso_hom_comp_differential]

/-- In homological degree zero, the forward termwise isomorphism commutes with the augmentations. -/
@[reassoc (attr := simp)]
theorem IsMinimal.termObjIso_zero_hom_comp_augmentation
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) :
    (hr₁.termObjIso hr₂ hb₁ hb₂ 0).hom ≫ r₂.augmentation = r.augmentation := by
  have h0 := congrArg (fun ψ ↦ (r.toProjectiveResolutionXIso 0).inv ≫ ψ.f 0)
    (hr₁.isoOfMinimal_hom_π hr₂ hb₁ hb₂)
  simp only [HomologicalComplex.comp_f, toProjectiveResolution_π_f_zero] at h0
  rw [hr₁.termObjIso_hom, Category.assoc, Category.assoc]
  exact h0.trans (Iso.inv_hom_id_assoc (r.toProjectiveResolutionXIso 0) r.augmentation)

/-- In homological degree zero, the inverse termwise isomorphism commutes with the augmentations. -/
@[reassoc (attr := simp)]
theorem IsMinimal.termObjIso_zero_inv_comp_augmentation
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal)
    (hb₁ : ∀ n, ∃ b : ℤ, ∀ p < b, (r.grading n).piece p = ⊥)
    (hb₂ : ∀ n, ∃ b : ℤ, ∀ p < b, (r₂.grading n).piece p = ⊥) :
    (hr₁.termObjIso hr₂ hb₁ hb₂ 0).inv ≫ r.augmentation = r₂.augmentation := by
  rw [Iso.inv_comp_eq, hr₁.termObjIso_zero_hom_comp_augmentation]

/-- Over a nonnegatively graded algebra, any two minimal graded projective resolutions of `M` with
finitely generated terms are isomorphic as chain complexes. -/
noncomputable def IsMinimal.isoOfMinimalOfModuleFinite
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    [∀ n, Module.Finite A (r.X n)] [∀ n, Module.Finite A (r₂.X n)]
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal) :
    r.toProjectiveResolution.complex ≅ r₂.toProjectiveResolution.complex :=
  hr₁.isoOfMinimal hr₂
    (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg (G := r.grading n))
    (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg (G := r₂.grading n))

/-- `isoOfMinimalOfModuleFinite` specializes `isoOfMinimal` using the automatic lower bounds on
finitely generated modules over a nonnegatively graded algebra. -/
@[simp]
theorem IsMinimal.isoOfMinimalOfModuleFinite_eq_isoOfMinimal
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    [∀ n, Module.Finite A (r.X n)] [∀ n, Module.Finite A (r₂.X n)]
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal) :
    hr₁.isoOfMinimalOfModuleFinite hneg hr₂ =
      hr₁.isoOfMinimal hr₂
        (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
          (G := r.grading n))
        (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
          (G := r₂.grading n)) :=
  (rfl)

/-- Over a nonnegatively graded algebra, any two minimal graded projective resolutions of `M` with
finitely generated terms have isomorphic terms in every homological degree. -/
noncomputable def IsMinimal.termObjIsoOfModuleFinite
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    [∀ n, Module.Finite A (r.X n)] [∀ n, Module.Finite A (r₂.X n)]
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    r.termObj n ≅ r₂.termObj n :=
  hr₁.termObjIso hr₂
    (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg (G := r.grading n))
    (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg (G := r₂.grading n))
    n

/-- `termObjIsoOfModuleFinite` specializes `termObjIso` using the automatic lower bounds on finitely
generated modules over a nonnegatively graded algebra. -/
@[simp]
theorem IsMinimal.termObjIsoOfModuleFinite_eq_termObjIso
    {r₂ : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading}
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    [∀ n, Module.Finite A (r.X n)] [∀ n, Module.Finite A (r₂.X n)]
    (hr₁ : r.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ) :
    hr₁.termObjIsoOfModuleFinite hneg hr₂ n =
      hr₁.termObjIso hr₂
        (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
          (G := r.grading n))
        (fun n ↦ InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
          (G := r₂.grading n)) n :=
  (rfl)

private theorem IsMinimal.complex_d_comp_eq_zero (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥)
    (n : ℕ) (f : r.toProjectiveResolution.complex.X n ⟶ N) :
    r.toProjectiveResolution.complex.d (n + 1) n ≫ f = 0 := by
  rw [r.toProjectiveResolution_complex_d]
  simp only [Category.assoc, hr.differential_comp_eq_zero hN, comp_zero]

variable [HasExt.{w} (GradedModuleCat.{v} 𝒜)]

/-- A minimal resolution computes Ext as graded Hom from its terms whenever positive-degree
scalars annihilate the target. The statement includes degree zero. -/
noncomputable def IsMinimal.extLinearEquiv (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥)
    (n : ℕ) : (r.termObj n ⟶ N) ≃ₗ[k] Ext.{w} M N n :=
  match n with
  | 0 => (hr.augmentationLinearEquiv hN).symm.trans (Ext.linearEquiv₀ (R := k)).symm
  | n + 1 =>
      (Linear.homCongr k (r.toProjectiveResolutionXIso (n + 1)).symm (Iso.refl N)).trans
        (r.toProjectiveResolution.extLinearEquiv n
          (hr.complex_d_comp_eq_zero hN (n + 1)) (hr.complex_d_comp_eq_zero hN n))

/-- In degree zero, a map pulled back along the augmentation represents the ordinary Hom class. -/
@[simp]
theorem IsMinimal.extLinearEquiv_zero_augmentation_comp (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥) (f : M ⟶ N) :
    hr.extLinearEquiv hN 0 (r.augmentation ≫ f) = Ext.mk₀ f := by
  dsimp only [IsMinimal.extLinearEquiv, LinearEquiv.trans_apply]
  rw [← hr.augmentationLinearEquiv_apply hN f, LinearEquiv.symm_apply_apply]
  simp

/-- The degree-zero equivalence descends a map through the augmentation. -/
@[reassoc (attr := simp)]
theorem IsMinimal.augmentation_comp_linearEquiv₀_extLinearEquiv (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥)
    (f : r.termObj 0 ⟶ N) :
    r.augmentation ≫ Ext.linearEquiv₀ (R := k) (hr.extLinearEquiv hN 0 f) = f := by
  obtain ⟨g, rfl⟩ := (hr.augmentationLinearEquiv hN).surjective f
  simp only [IsMinimal.augmentationLinearEquiv_apply,
    IsMinimal.extLinearEquiv_zero_augmentation_comp]
  simpa only [Ext.linearEquiv₀_symm_apply] using
    congrArg (r.augmentation ≫ ·) ((Ext.linearEquiv₀ (R := k)).apply_symm_apply g)

/-- In positive degree the equivalence sends a graded map to its projective-resolution class. -/
@[simp]
theorem IsMinimal.extLinearEquiv_succ_apply (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥)
    (n : ℕ) (f : r.termObj (n + 1) ⟶ N) :
    hr.extLinearEquiv hN (n + 1) f =
      r.toProjectiveResolution.extMk ((r.toProjectiveResolutionXIso (n + 1)).hom ≫ f)
        (n + 2) rfl
        (by
          rw [r.toProjectiveResolution_complex_d]
          simp only [Category.assoc, Iso.inv_hom_id_assoc,
            hr.differential_comp_eq_zero hN, comp_zero]) := by
  simp [IsMinimal.extLinearEquiv, Linear.homCongr_apply]

/-- Ext against an annihilated target vanishes exactly when graded Hom from the corresponding
term of the minimal resolution vanishes. -/
theorem IsMinimal.subsingleton_ext_iff (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥) (n : ℕ) :
    Subsingleton (Ext.{w} M N n) ↔ Subsingleton (r.termObj n ⟶ N) :=
  (hr.extLinearEquiv hN n).toEquiv.subsingleton_congr.symm

/-- The minimal-resolution Ext computation is natural under maps between targets annihilated
by positive-degree scalars. -/
theorem IsMinimal.extLinearEquiv_comp (hr : r.IsMinimal)
    (hN : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) = ⊥)
    (hN' : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N') = ⊥)
    (n : ℕ) (f : r.termObj n ⟶ N) (g : N ⟶ N') :
    hr.extLinearEquiv hN' n (f ≫ g) =
      (hr.extLinearEquiv hN n f).comp (Ext.mk₀ g) (add_zero _) := by
  cases n with
  | zero =>
      obtain ⟨f, rfl⟩ := (hr.augmentationLinearEquiv hN).surjective f
      simp only [IsMinimal.augmentationLinearEquiv_apply, Category.assoc,
        IsMinimal.extLinearEquiv_zero_augmentation_comp, Ext.mk₀_comp_mk₀]
  | succ n =>
      simp only [IsMinimal.extLinearEquiv_succ_apply,
        ProjectiveResolution.extMk_comp_mk₀, Category.assoc]

end GradedProjectiveResolution

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.HomologyOrientation
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Kahler.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Cons
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The canonical homology orientation of a closed Kähler surface

Let `(M, g, o)` be a closed oriented Riemannian four-manifold with a compatible almost complex
structure `J`. Taubes's canonical homology orientation `h_can`
(`TauCeti.SeibergWitten.canonicalHomologyOrientation`) is an orientation of

`det H¹(M) ⊗ (det (H⁰(M) × H⁺))^*`,

where `H⁺` is the space of harmonic self-dual two-forms. It is the complex orientation of the
complex-linear part `δ_ω` of `δ₀ = (-d*, √2 d⁺)`, transported to `δ₀` along a path of Fredholm
operators between Sobolev spaces. This file evaluates it in frames of harmonic forms when `M` is
Kähler, that is, when the Kähler form `ω` is closed and the Nijenhuis tensor of `J` vanishes. This
calibration fixes the sign and ordering conventions in the definition of `h_can`.

* **No transport.** On a Kähler surface `δ₀` is complex linear for the complex structures `J₁` of
  one-forms and `J′` of `Ω⁰ ⊕ Ω⁺`
  (`TauCeti.SeibergWitten.isComplexLinearMap_asdDeformationOperator`), so the path is constant
  (`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_eq_of_nijenhuis_eq_zero`). The inclusions
  of smooth forms into the Sobolev spaces intertwine the complex structures, so the canonical
  orientation is the complex orientation of `δ₀` on smooth forms
  (`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation_eq_complexDetLineOrientation`).
* **Harmonic frames.** The kernel `H¹` of `δ₀` is stable under `J₁`, and the harmonic complement
  `H⁰ ⊕ H⁺` of its range under `J′`
  (`TauCeti.SeibergWitten.deformationTargetComplexStructure_mem_prod_harmonicForms`). So complex
  frames `(a₀, J₁ a₀, …)` and `(u₀, J′ u₀, …)` of these spaces are positive for the complex
  orientation (`TauCeti.SeibergWitten.exists_map_complexDetLineOrientation_eq_rayOfNeZero`).
* **The Kähler form.** Since `J′ (1, 0) = (0, ω / √2)`, the frame of `H⁰ ⊕ H⁺` can be taken to start
  with the constant function `1` followed by any positive multiple of `ω`. This is the Kähler
  calibration
  `TauCeti.SeibergWitten.isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul_of_mk_zero_mem`,
  applied to `δ₀`.

For `b₁ = 2` and `b₀ + b₂⁺ = 2` this says that `h_can` is given by the frames `([a], [J₁ a])` of
`H¹(M)`, for any nonzero harmonic one-form `a`, and `(1, ω)` of `H⁰(M) × H⁺`
(`TauCeti.SeibergWitten.exists_canonicalHomologyOrientation_eq_rayOfNeZero_of_finrank_eq_two`).

## Main definitions

* `TauCeti.SeibergWitten.harmonicDeformationTargetComplexStructure`: `J′` restricted to the harmonic
  complement `H⁰ ⊕ H⁺` of the range of `δ₀`.

## Main results

* `TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation_eq_complexDetLineOrientation`,
  `TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_map_complexDetLineOrientation`: the
  canonical orientation of `δ₀` and `h_can` are the complex orientation of `δ₀`.
* `TauCeti.SeibergWitten.exists_map_complexDetLineOrientation_eq_rayOfNeZero`,
  `TauCeti.SeibergWitten.`
  `exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_eq_smul_kahlerTwoForm`:
  the complex orientation of `δ₀` in harmonic frames.
* `TauCeti.SeibergWitten.exists_canonicalHomologyOrientation_eq_rayOfNeZero_of_finrank_eq_two`: the
  frames `([a], [J₁ a])` and `(1, ω)` are positive for `h_can`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6: on a Kähler surface the deformation complex is the Dolbeault complex, and the
  orientation of its determinant line.
-/

public section

noncomputable section

open Bundle LinearMap Module exteriorPower
open scoped Manifold ContDiff TensorProduct Distributions TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2))}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M} (hJo : J.IsCompatibleOrientation o)
  [T2Space M] [CompactSpace M]
  (hω : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0)
  (hN : J.nijenhuis = 0)

/-- The harmonic self-dual two-forms `H⁺` of a closed oriented Riemannian four-manifold. -/
local notation "H⁺" => Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms o))
  (harmonicForms (k := 2) (l := 2) o rfl)

/-- The harmonic functions and harmonic self-dual two-forms, the complement of the range of `δ₀`
given by the Hodge decomposition. -/
local notation "H⁰⁺" => Submodule.prod (harmonicForms (k := 0) (l := 2 + 2) o rfl) H⁺

/-- `J₁` restricted to the kernel `H¹` of `δ₀`, which it preserves on a Kähler surface. -/
local notation "J₁ᴴ" => AlmostComplexStructure.restrict
  (SmoothAlmostComplexStructure.covectorComplexStructure J) (ker (asdDeformationOperator o))
  fun _ hx ↦ IsComplexLinearMap.apply_apply_eq_zero_of_apply_eq_zero
    (isComplexLinearMap_asdDeformationOperator hJo hω hN) hx

/-- The complex structure `J′` restricted to the harmonic complement `H⁰ ⊕ H⁺` of the range of `δ₀`,
which it preserves on a Kähler surface
(`TauCeti.SeibergWitten.deformationTargetComplexStructure_mem_prod_harmonicForms`). -/
@[expose]
def harmonicDeformationTargetComplexStructure : AlmostComplexStructure H⁰⁺ :=
  (deformationTargetComplexStructure o J hJo).restrict H⁰⁺
    fun _ hp ↦ deformationTargetComplexStructure_mem_prod_harmonicForms hJo hω hN hp

/-- `J′` restricted to `H⁰ ⊕ H⁺`. -/
local notation "J′ᴴ" => harmonicDeformationTargetComplexStructure hJo hω hN

attribute [local instance] finiteDimensional_ker_asdDeformationOperator
  finiteDimensional_quotient_range_asdDeformationOperator

/-! ### The complex orientation of `δ₀` in harmonic frames -/

/-- The complex orientation of `δ₀` read in de Rham cohomology: if the element of the determinant
line of `δ₀` corresponding to `([a₀] ∧ [J₁ a₀] ∧ ⋯) ⊗ φ` is complex positive, then the complex
orientation is its ray. -/
private theorem exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_isComplexPositiveDetLine
    {k : ℕ} (hk : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) = 2 * k)
    {a : Fin k → ker (asdDeformationOperator o)}
    (ha : LinearIndependent ℝ ((J₁ᴴ).complexRealFrame a))
    {φ : Dual ℝ (detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))} (hφ : φ ≠ 0)
    (hz : (isComplexLinearMap_asdDeformationOperator hJo hω hN).IsComplexPositiveDetLine
      ((asdDeformationHarmonicDetLineEquiv o).symm
        (ιMulti ℝ _ ((J₁ᴴ).complexRealFrame a ∘
          Fin.cast ((asdDeformationKerEquiv o).finrank_eq.trans hk)) ⊗ₜ[ℝ]
            (φ ∘ₗ (harmonicDeformationTargetEquiv o).detLineCongr.toLinearMap)))) :
    ∃ h : ιMulti ℝ _ (asdDeformationKerEquiv o ∘ (J₁ᴴ).complexRealFrame a ∘ Fin.cast hk) ⊗ₜ[ℝ]
        φ ≠ 0,
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
          (isComplexLinearMap_asdDeformationOperator hJo hω hN).complexDetLineOrientation =
        rayOfNeZero ℝ _ h := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have := finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  have hw := asdDeformationDeRhamDetLineEquiv_asdDeformationHarmonicDetLineEquiv_symm_tmul o
    (ιMulti ℝ _ ((J₁ᴴ).complexRealFrame a ∘
      Fin.cast ((asdDeformationKerEquiv o).finrank_eq.trans hk)))
    (φ ∘ₗ (harmonicDeformationTargetEquiv o).detLineCongr.toLinearMap)
  rw [LinearEquiv.detLineCongr_ιMulti, comp_assoc, ← LinearEquiv.coe_trans,
    LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, comp_id] at hw
  have hne : ιMulti ℝ _ (asdDeformationKerEquiv o ∘ (J₁ᴴ).complexRealFrame a ∘ Fin.cast hk) ⊗ₜ[ℝ]
      φ ≠ 0 := by
    have h1 := (asdDeformationKerEquiv o).toLinearMap.linearIndependent_iff
      (LinearEquiv.ker _) |>.2 ha
    have h2 := (ιMulti_ne_zero_iff _).2 (h1.comp _ (Fin.cast_injective hk))
    exact tmul_ne_zero h2 hφ
  refine ⟨hne, ?_⟩
  rw [IsComplexLinearMap.complexDetLineOrientation_eq _ hz
    (fun h ↦ hne (hw.symm.trans (h ▸ LinearEquiv.map_zero _))), Module.Ray.map_apply]
  -- The image of the element is `([a₀] ∧ [J₁ a₀] ∧ ⋯) ⊗ φ` by `hw`, after merging the casts.
  simp only [hw]
  simp only [Function.comp_def, Fin.cast_cast]

/-- **The complex orientation of `δ₀` in harmonic frames.** On a closed Kähler surface let the
first Betti number be `2 k` and let `H⁰(M) × H⁺` have dimension `2 c`. Let `a` be a family of `k`
harmonic one-forms, vectors of `ker δ₀`, whose complex frame `(a₀, J₁ a₀, …)` is linearly
independent, `u` a family of `c` vectors of `H⁰ ⊕ H⁺`, and `φ` a functional positive on the classes
of `u₀ ∧ J′ u₀ ∧ ⋯`. Then the complex orientation of the determinant line of `δ₀`, read in de Rham
cohomology, is the ray of `([a₀] ∧ [J₁ a₀] ∧ ⋯) ⊗ φ`. -/
theorem exists_map_complexDetLineOrientation_eq_rayOfNeZero {k c : ℕ}
    (hk : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) = 2 * k)
    (hc : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) = 2 * c)
    {a : Fin k → ker (asdDeformationOperator o)}
    (ha : LinearIndependent ℝ ((J₁ᴴ).complexRealFrame a))
    {u : Fin c → H⁰⁺}
    {φ : Dual ℝ (detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))}
    (hφ : 0 < φ (ιMulti ℝ _ (harmonicDeformationTargetEquiv o ∘ (J′ᴴ).complexRealFrame u ∘
      Fin.cast hc))) :
    ∃ h : ιMulti ℝ _ (asdDeformationKerEquiv o ∘ (J₁ᴴ).complexRealFrame a ∘ Fin.cast hk) ⊗ₜ[ℝ]
        φ ≠ 0,
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
          (isComplexLinearMap_asdDeformationOperator hJo hω hN).complexDetLineOrientation =
        rayOfNeZero ℝ _ h := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have := finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  have : FiniteDimensional ℝ H⁰⁺ := (Submodule.prodEquiv _ _).symm.finiteDimensional
  -- The functional `φ`, read on `det (H⁰ ⊕ H⁺)`, is positive on the frame of `u`.
  exact exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_isComplexPositiveDetLine hJo hω hN
    hk ha (fun h ↦ by simp [h] at hφ)
    ((isComplexLinearMap_asdDeformationOperator hJo hω hN
      ).isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul
        (isCompl_range_asdDeformationOperator_prod_harmonicForms o)
        (fun _ hp ↦ deformationTargetComplexStructure_mem_prod_harmonicForms hJo hω hN hp) _
        ((harmonicDeformationTargetEquiv o).finrank_eq.trans hc) ha (u := u)
        (by
          delta harmonicDeformationTargetComplexStructure at hφ
          simpa [LinearEquiv.detLineCongr_ιMulti, Function.comp_def] using hφ))

/-- **The Kähler calibration of the complex orientation of `δ₀`.** On a closed Kähler surface let
the first Betti number be `2 k` and let `H⁰(M) × H⁺` have dimension `2 c + 2`. Let `a` be a family
of `k` harmonic one-forms, vectors of `ker δ₀`, whose complex frame `(a₀, J₁ a₀, …)` is linearly
independent, let `η` be a positive multiple of the Kähler form, `u` a family of `c` vectors of
`H⁰ ⊕ H⁺`, and `φ` a functional positive on `([1], 0) ∧ (0, η) ∧ [u₀] ∧ [J′ u₀] ∧ ⋯`. Then the
complex orientation of the determinant line of `δ₀`, read in de Rham cohomology, is the ray of
`([a₀] ∧ [J₁ a₀] ∧ ⋯) ⊗ φ`. The frame of `H⁰(M) × H⁺` starts with `(1, η)` because
`J′ (1, 0) = (0, ω / √2)`: this is
`TauCeti.SeibergWitten.isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul_of_mk_zero_mem`
for `T = δ₀`, read in de Rham cohomology. -/
theorem exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_eq_smul_kahlerTwoForm {k c : ℕ}
    (hk : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) = 2 * k)
    (hc : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) = 2 * c + 2)
    {a : Fin k → ker (asdDeformationOperator o)}
    (ha : LinearIndependent ℝ ((J₁ᴴ).complexRealFrame a))
    {η : H⁺} {r : ℝ} (hr : 0 < r)
    (hη : ((η : SmoothForm.selfDualForms o) : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
      r • J.kahlerTwoForm hJo.inner_apply_apply)
    {u : Fin c → H⁰⁺}
    {φ : Dual ℝ (detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))}
    (hφ : 0 < φ (ιMulti ℝ _ ((Fin.cons (deRhamCohomology.const _ M 1, 0) (Fin.cons (0, η)
      (harmonicDeformationTargetEquiv o ∘ (J′ᴴ).complexRealFrame u)) :
        Fin (2 * c + 1 + 1) → deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) ∘
          Fin.cast hc))) :
    ∃ h : ιMulti ℝ _ (asdDeformationKerEquiv o ∘ (J₁ᴴ).complexRealFrame a ∘ Fin.cast hk) ⊗ₜ[ℝ]
        φ ≠ 0,
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
          (isComplexLinearMap_asdDeformationOperator hJo hω hN).complexDetLineOrientation =
        rayOfNeZero ℝ _ h := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have := finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  have : FiniteDimensional ℝ H⁰⁺ := (Submodule.prodEquiv _ _).symm.finiteDimensional
  set eH := harmonicDeformationTargetEquiv o
  -- The constant function `g₁ = 1`, so that `(g₁, 0) ∈ H⁰ ⊕ H⁺`.
  set g₁ := (closedFormsZeroEquiv 𝓘(ℝ, CoordinateSpace n) M).symm (LocallyConstant.const M 1)
  have hg : g₁.val ∈ harmonicForms (k := 0) (l := 2 + 2) o rfl :=
    (mem_harmonicForms_zero_iff o _ _).2
      ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 g₁.property)
  -- `J′ (g₁, 0) = (0, η')` for the positive multiple `η' = (√2 / 2 / r) η` of `η`.
  have hη' : (((√2 / 2 / r) • (η : SmoothForm.selfDualForms o) : SmoothForm.selfDualForms o) :
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
        (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g₁.val := by
    have hw : SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g₁.val =
        J.kahlerTwoForm hJo.inner_apply_apply := Subtype.ext <| funext fun y ↦ by
      rw [SmoothForm.wedge_zero_right_apply_eq_smul]
      simp [g₁]
    rw [hw, Submodule.coe_smul, hη, smul_smul, div_mul_cancel₀ _ hr.ne']
  have hH := eH.finrank_eq.trans hc
  refine exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_isComplexPositiveDetLine hJo hω hN
    hk ha (fun h ↦ by simp [h] at hφ)
    (isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul_of_mk_zero_mem o J hJo
      (isComplexLinearMap_asdDeformationOperator hJo hω hN)
      (isCompl_range_asdDeformationOperator_prod_harmonicForms o)
      (fun _ hp ↦ deformationTargetComplexStructure_mem_prod_harmonicForms hJo hω hN hp) _ hH ha
      (g := g₁.val) ⟨hg, zero_mem _⟩ hη' (u := u) ?_)
  -- Under `eH` the frame `(g₁, 0), (0, η'), u₀, J′ u₀, …` is `([1], 0), (√2 / 2 / r) (0, η), …`.
  have hx : eH ⟨(g₁.val, 0), hg, zero_mem _⟩ = (deRhamCohomology.const _ M 1, 0) := by
    rw [harmonicDeformationTargetEquiv_apply, harmonicForms.toDeRhamCohomology_apply,
      deRhamCohomology.const_eq_mk]
    exact congrArg₂ Prod.mk (congrArg _ (Subtype.ext rfl)) (Subtype.ext rfl)
  have hy : eH ⟨(0, (√2 / 2 / r) • (η : SmoothForm.selfDualForms o)),
      zero_mem _, Submodule.smul_mem _ _ η.property⟩ = (√2 / 2 / r) • (0, η) := by
    rw [harmonicDeformationTargetEquiv_apply, Prod.smul_mk, smul_zero]
    exact congrArg₂ Prod.mk (by simp) (Subtype.ext rfl)
  have hcast : Fin.cast hH ∘ Fin.cast eH.finrank_eq.symm = Fin.cast hc :=
    funext fun _ ↦ Fin.cast_cast _ _
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.detLineCongr_ιMulti]
  simp only [← Function.comp_assoc]
  rw [Fin.comp_cons, Fin.comp_cons, hx, hy, Function.comp_assoc, hcast,
    ιMulti_cons_cons_smul_comp_cast, map_smul, smul_eq_mul]
  delta harmonicDeformationTargetComplexStructure at hφ
  positivity

/-! ### The canonical orientation of a Kähler surface is the complex orientation of `δ₀` -/

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (τ : ι → Trivialization (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
    (π (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x)))
  [∀ i, MemTrivializationAtlas (τ i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (τ i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)))
  (hb : ∀ k, Complexification.conj _ (b k) = b k)
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (τ' : ι' → Trivialization ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
    (π ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
      ((fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
        (fun x ↦ selfDualSubspace o x))))
  [∀ j, MemTrivializationAtlas (τ' j)] (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (τ' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))))
  (hb' : ∀ k, Complexification.conj _ (b' k) = b' k)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

include hω hN in
omit [T2Space M] [CompactSpace M] in
/-- On a Kähler surface the operators `δ_t` on smooth sections do not depend on `t`, since
`δ_t = δ₀` on forms (`TauCeti.SeibergWitten.deformationHomotopy_eq_asdDeformationOperator`). -/
theorem deformationHomotopyCoordSection_eq_of_nijenhuis_eq_zero (t : ℝ) :
    deformationHomotopyCoordSection o J hJo t = deformationHomotopyCoordSection o J hJo 0 :=
  LinearMap.ext fun u ↦ by
    simp only [deformationHomotopyCoordSection_apply, deformationHomotopySection_apply,
      deformationHomotopy_eq_asdDeformationOperator hJo hω hN]

include hω hN in
omit [CompactSpace M] in
/-- On a Kähler surface the realizations `H^s → H^(s - 1)` of `δ_t` do not depend on `t`: the path
along which the canonical orientation of `δ₀` is transported is constant. -/
theorem deformationHomotopyRealSobolev_eq_of_nijenhuis_eq_zero (t s : ℝ) :
    deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s =
      deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 0 s :=
  DFunLike.coe_injective <| (denseRange_toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s).equalizer
    (map_continuous _) (map_continuous _) <| funext fun u ↦ by
      simp only [Function.comp_apply, deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace,
        deformationHomotopyCoordSection_eq_of_nijenhuis_eq_zero hJo hω hN t]

/-- **The canonical orientation of `δ₀` on a closed Kähler surface is its complex orientation.**
Since `δ₀` is itself complex linear for `J₁` and `J′`, nothing is transported, and the canonical
orientation built from the Sobolev realizations is the complex orientation of `δ₀` acting on
smooth forms. -/
theorem asdDeformationFormCanonicalOrientation_eq_complexDetLineOrientation (s : ℝ) :
    asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
        hχφ s =
      (isComplexLinearMap_asdDeformationOperator hJo hω hN).complexDetLineOrientation := by
  rw [asdDeformationFormCanonicalOrientation_def, asdDeformationCoordSectionDetLineEquiv_def,
    asdDeformationSmoothOrientation_def]
  refine IsComplexLinearMap.map_detLineCongr_symm_canonicalDetLineOrientationOfRegularity
    _ _ _ (deformationHomotopyRealSobolev_eq_of_nijenhuis_eq_zero hJo hω hN he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 1 s).symm
    (isComplexLinearMap_asdDeformationOperator hJo hω hN) _ _ _ _ _ _ _ _ (fun a ↦ ?_) fun p ↦ ?_
  · refine Eq.trans (congrArg _ ?_)
      (sectionChartRealSobolevComplexStructure_toSectionChartRealSobolevSpace he ψ τ ρ hρ b
        hb _ _ hψ hρψ s _).symm
    exact ((J.covectorSectionComplexStructure_apply _).trans (by simp)).symm
  · refine Eq.trans (congrArg _ ?_)
      (sectionChartRealSobolevComplexStructure_toSectionChartRealSobolevSpace he' φ τ' χ hχ
        b' hb' _ _ hφ hχφ (s - 1) _).symm
    exact (deformationTargetSectionComplexStructure_deformationTargetSectionEquiv o J hJo p).symm

/-- **`h_can` on a closed Kähler surface is the complex orientation of `δ₀`**, read in de Rham
cohomology through harmonic forms. With
`exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_eq_smul_kahlerTwoForm`
this evaluates `h_can` in frames of harmonic forms for all Betti numbers. -/
theorem canonicalHomologyOrientation_eq_map_complexDetLineOrientation (s : ℝ) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
        (isComplexLinearMap_asdDeformationOperator hJo hω hN).complexDetLineOrientation := by
  rw [canonicalHomologyOrientation_def,
    asdDeformationFormCanonicalOrientation_eq_complexDetLineOrientation hJo hω hN]

include hω hN in
/-- **The Kähler calibration of `h_can`.** Let `M` be a closed Kähler surface with `b₁ = 2` and
`b₀ + b₂⁺ = 2`, such as `S¹ × S¹ × S²` with a product Kähler structure. Let `a` be a nonzero
harmonic one-form, `a' = J₁ a`, and `η` a positive multiple of the Kähler form. Then the frames
`([a], [J₁ a])` of `H¹(M)` and `(1, η)` of `H⁰(M) × H⁺` are positive for `h_can`: it is the ray of
`([a] ∧ [J₁ a]) ⊗ θ` for every functional `θ` positive on `([1], 0) ∧ (0, η)`. On
`S¹ × S¹ × S²` with coordinates `s`, `t` on the circles and `J ∂_s = ∂_t` one has `J₁ ds = dt`, so
`h_can` is given by the frames `(ds, dt)` and `(1, ω)`. -/
theorem exists_canonicalHomologyOrientation_eq_rayOfNeZero_of_finrank_eq_two
    (hb₁ : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) = 2)
    (hb₂ : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) = 2)
    {a a' : harmonicForms (k := 1) (l := 3) o rfl} (ha : a ≠ 0)
    (ha' : (a' : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) = J.covectorComplexStructure a)
    {η : H⁺} {r : ℝ} (hr : 0 < r)
    (hη : ((η : SmoothForm.selfDualForms o) : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
      r • J.kahlerTwoForm hJo.inner_apply_apply)
    {θ : Dual ℝ (detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))}
    (hθ : 0 < θ (ιMulti ℝ _ (![(deRhamCohomology.const _ M 1, 0), (0, η)] ∘ Fin.cast hb₂)))
    (s : ℝ) :
    ∃ h : ιMulti ℝ _ (![harmonicForms.toDeRhamCohomology o _ a,
        harmonicForms.toDeRhamCohomology o _ a'] ∘ Fin.cast hb₁) ⊗ₜ[ℝ] θ ≠ 0,
      canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
        rayOfNeZero ℝ _ h := by
  have hker (x : harmonicForms (k := 1) (l := 3) o rfl) :
      x.val ∈ ker (asdDeformationOperator o) :=
    (ker_asdDeformationOperator_eq_harmonicForms o).symm ▸ x.property
  set JK := J₁ᴴ
  have hJ : JK ⟨a, hker a⟩ = ⟨a', hker a'⟩ :=
    Subtype.ext ((AlmostComplexStructure.coe_restrict_apply _ _ _ _).trans ha'.symm)
  have hframe : JK.complexRealFrame ![⟨a, hker a⟩] = ![⟨a, hker a⟩, ⟨a', hker a'⟩] := by
    funext i
    fin_cases i
    · exact JK.complexRealFrame_apply_two_mul ![⟨a, hker a⟩] 0
    · exact (JK.complexRealFrame_apply_two_mul_add_one ![⟨a, hker a⟩] 0).trans hJ
  have hind : LinearIndependent ℝ (JK.complexRealFrame ![⟨a, hker a⟩]) := by
    rw [hframe, ← hJ]
    exact JK.linearIndependent_pair fun h ↦ ha (Subtype.ext (Subtype.ext_iff.1 h :
      (a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1) = 0))
  -- With `c = 0` the frame `([1], 0), (0, η), …` of `H⁰(M) × H⁺` is the pair `![([1], 0), (0, η)]`.
  have hcons : (Fin.cons (deRhamCohomology.const _ M 1, 0) (Fin.cons (0, η)
      (harmonicDeformationTargetEquiv o ∘ (J′ᴴ).complexRealFrame ![])) :
        Fin (2 * 0 + 1 + 1) → deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) =
      ![(deRhamCohomology.const _ M 1, 0), (0, η)] := by
    funext i
    fin_cases i <;> simp
  have key := exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_eq_smul_kahlerTwoForm hJo hω
    hN (k := 1) (c := 0) hb₁ hb₂ hind hr hη (u := ![]) (φ := θ) (by rw [hcons]; exact hθ)
  rw [canonicalHomologyOrientation_eq_map_complexDetLineOrientation hJo hω hN]
  have hclass : asdDeformationKerEquiv o ∘ JK.complexRealFrame ![⟨a, hker a⟩] ∘ Fin.cast hb₁ =
      ![harmonicForms.toDeRhamCohomology o _ a, harmonicForms.toDeRhamCohomology o _ a'] ∘
        Fin.cast hb₁ := by
    rw [hframe]
    funext i
    obtain ⟨i, rfl⟩ := (finCongr hb₁).symm.surjective i
    fin_cases i <;> simp
  rw [hclass] at key
  exact key

end SeibergWitten

end TauCeti

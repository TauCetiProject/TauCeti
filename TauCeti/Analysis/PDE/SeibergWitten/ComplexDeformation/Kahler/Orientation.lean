/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.HomologyOrientation
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Kahler.Basic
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
  with the constant function `1` followed by any positive multiple of `ω`.

For `b₁ = 2` and `b₀ + b₂⁺ = 2` this says that `h_can` is given by the frames `([a], [J₁ a])` of
`H¹(M)`, for any nonzero harmonic one-form `a`, and `(1, ω)` of `H⁰(M) × H⁺`
(`TauCeti.SeibergWitten.exists_canonicalHomologyOrientation_eq_rayOfNeZero_of_finrank_eq_two`).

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

attribute [local instance] finiteDimensional_ker_asdDeformationOperator
  finiteDimensional_quotient_range_asdDeformationOperator

/-! ### The complex orientation of `δ₀` in harmonic frames -/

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
    (ha : LinearIndependent ℝ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
      (isComplexLinearMap_asdDeformationOperator hJo hω hN).apply_apply_eq_zero_of_apply_eq_zero
        hx).complexRealFrame a))
    {u : Fin c → H⁰⁺}
    {φ : Dual ℝ (detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))}
    (hφ : 0 < φ (ιMulti ℝ _ (harmonicDeformationTargetEquiv o ∘
      ((deformationTargetComplexStructure o J hJo).restrict H⁰⁺ fun _ hp ↦
        deformationTargetComplexStructure_mem_prod_harmonicForms hJo hω hN hp).complexRealFrame u ∘
          Fin.cast hc))) :
    ∃ h : ιMulti ℝ _ (asdDeformationKerEquiv o ∘ (J.covectorComplexStructure.restrict _ fun _ hx ↦
        (isComplexLinearMap_asdDeformationOperator hJo hω hN).apply_apply_eq_zero_of_apply_eq_zero
          hx).complexRealFrame a ∘ Fin.cast hk) ⊗ₜ[ℝ] φ ≠ 0,
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
          (isComplexLinearMap_asdDeformationOperator hJo hω hN).complexDetLineOrientation =
        rayOfNeZero ℝ _ h := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have := finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  have : FiniteDimensional ℝ H⁰⁺ := (Submodule.prodEquiv _ _).symm.finiteDimensional
  set eK := asdDeformationKerEquiv o
  set eH := harmonicDeformationTargetEquiv o
  have hK := eK.finrank_eq.trans hk
  have hH := eH.finrank_eq.trans hc
  -- The functional `φ`, read on `det (H⁰ ⊕ H⁺)`, is positive on the frame of `u`.
  have hz := (isComplexLinearMap_asdDeformationOperator hJo hω hN
    ).isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul
      (isCompl_range_asdDeformationOperator_prod_harmonicForms o)
      (fun _ hp ↦ deformationTargetComplexStructure_mem_prod_harmonicForms hJo hω hN hp) hK hH ha
      (u := u) (φ := φ ∘ₗ eH.detLineCongr.toLinearMap)
      (by simpa [LinearEquiv.detLineCongr_ιMulti, Function.comp_def] using hφ)
  have hw := asdDeformationDeRhamDetLineEquiv_detLineEquivOfIsCompl_symm_tmul o
    (ιMulti ℝ _ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
      (isComplexLinearMap_asdDeformationOperator hJo hω hN).apply_apply_eq_zero_of_apply_eq_zero
        hx).complexRealFrame a ∘ Fin.cast hK)) (φ ∘ₗ eH.detLineCongr.toLinearMap)
  rw [LinearEquiv.detLineCongr_ιMulti, comp_assoc, ← LinearEquiv.coe_trans,
    LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, comp_id] at hw
  have hne : ιMulti ℝ _ (eK ∘ (J.covectorComplexStructure.restrict _ fun _ hx ↦
        (isComplexLinearMap_asdDeformationOperator hJo hω hN).apply_apply_eq_zero_of_apply_eq_zero
          hx).complexRealFrame a ∘ Fin.cast hk) ⊗ₜ[ℝ] φ ≠ 0 := by
    have h1 := (asdDeformationKerEquiv o).toLinearMap.linearIndependent_iff
      (LinearEquiv.ker _) |>.2 ha
    have h2 := (ιMulti_ne_zero_iff _).2 (h1.comp _ (Fin.cast_injective hk))
    exact tmul_ne_zero h2 fun h ↦ by simp [h] at hφ
  refine ⟨hne, ?_⟩
  rw [IsComplexLinearMap.complexDetLineOrientation_eq _ hz
    (fun h ↦ hne (hw.symm.trans (h ▸ LinearEquiv.map_zero _))), Module.Ray.map_apply]
  congr 1

/-- Scaling the second vector of a family by `r` scales its exterior product by `r`. -/
private theorem ιMulti_cons_cons_smul_comp_cast {V : Type*} [AddCommGroup V] [Module ℝ V] {d m : ℕ}
    (h : d = m + 1 + 1) (r : ℝ) (x y : V) (w : Fin m → V) :
    ιMulti ℝ d ((Fin.cons x (Fin.cons (r • y) w) : Fin (m + 1 + 1) → V) ∘ Fin.cast h) =
      r • ιMulti ℝ d ((Fin.cons x (Fin.cons y w) : Fin (m + 1 + 1) → V) ∘ Fin.cast h) := by
  subst h
  have hu (z : V) : (Fin.cons x (Fin.cons z w) : Fin (m + 1 + 1) → V) =
      Function.update (Fin.cons x (Fin.cons y w)) (Fin.succ 0) z := by
    rw [← Fin.cons_update, Fin.update_cons_zero]
  simp only [Fin.cast_refl, Function.comp_id]
  rw [hu (r • y), AlternatingMap.map_update_smul, ← hu]

/-- **The Kähler calibration of the complex orientation of `δ₀`.** On a closed Kähler surface let
the first Betti number be `2 k` and let `H⁰(M) × H⁺` have dimension `2 c + 2`. Let `a` be a family
of `k` harmonic one-forms, vectors of `ker δ₀`, whose complex frame `(a₀, J₁ a₀, …)` is linearly
independent, let `η` be a positive multiple of the Kähler form, `u` a family of `c` vectors of
`H⁰ ⊕ H⁺`, and `φ` a functional positive on `([1], 0) ∧ (0, η) ∧ [u₀] ∧ [J′ u₀] ∧ ⋯`. Then the
complex orientation of the determinant line of `δ₀`, read in de Rham cohomology, is the ray of
`([a₀] ∧ [J₁ a₀] ∧ ⋯) ⊗ φ`. The frame of `H⁰(M) × H⁺` starts with `(1, η)` because
`J′ (1, 0) = (0, ω / √2)`. -/
theorem exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_eq_smul_kahlerTwoForm {k c : ℕ}
    (hk : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) = 2 * k)
    (hc : finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) = 2 * c + 2)
    {a : Fin k → ker (asdDeformationOperator o)}
    (ha : LinearIndependent ℝ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
      (isComplexLinearMap_asdDeformationOperator hJo hω hN).apply_apply_eq_zero_of_apply_eq_zero
        hx).complexRealFrame a))
    {η : H⁺} {r : ℝ} (hr : 0 < r)
    (hη : ((η : SmoothForm.selfDualForms o) : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
      r • J.kahlerTwoForm hJo.inner_apply_apply)
    {u : Fin c → H⁰⁺}
    {φ : Dual ℝ (detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))}
    (hφ : 0 < φ (ιMulti ℝ _ ((Fin.cons (deRhamCohomology.const _ M 1, 0) (Fin.cons (0, η)
      (harmonicDeformationTargetEquiv o ∘
        ((deformationTargetComplexStructure o J hJo).restrict H⁰⁺ fun _ hp ↦
          deformationTargetComplexStructure_mem_prod_harmonicForms hJo hω hN hp).complexRealFrame
            u)) : Fin (2 * c + 1 + 1) → deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) ∘
          Fin.cast hc))) :
    ∃ h : ιMulti ℝ _ (asdDeformationKerEquiv o ∘ (J.covectorComplexStructure.restrict _ fun _ hx ↦
        (isComplexLinearMap_asdDeformationOperator hJo hω hN).apply_apply_eq_zero_of_apply_eq_zero
          hx).complexRealFrame a ∘ Fin.cast hk) ⊗ₜ[ℝ] φ ≠ 0,
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
          (isComplexLinearMap_asdDeformationOperator hJo hω hN).complexDetLineOrientation =
        rayOfNeZero ℝ _ h := by
  -- The constant function `1` and the pair `(1, 0)` of `H⁰ ⊕ H⁺`.
  set g₁ := (closedFormsZeroEquiv 𝓘(ℝ, CoordinateSpace n) M).symm (LocallyConstant.const M 1)
  have hg : g₁.val ∈ harmonicForms (k := 0) (l := 2 + 2) o rfl :=
    (mem_harmonicForms_zero_iff o _ _).2
      ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 g₁.property)
  set x : H⁰⁺ := ⟨(g₁.val, 0), hg, zero_mem _⟩
  set JH := (deformationTargetComplexStructure o J hJo).restrict H⁰⁺ fun _ hp ↦
    deformationTargetComplexStructure_mem_prod_harmonicForms hJo hω hN hp
  have hx : harmonicDeformationTargetEquiv o x = (deRhamCohomology.const _ M 1, 0) := by
    rw [harmonicDeformationTargetEquiv_apply, harmonicForms.toDeRhamCohomology_apply,
      deRhamCohomology.const_eq_mk]
    rfl
  -- `J′ (1, 0) = (0, (√2 / 2) ω)`.
  have hη' : (((√2 / 2 / r) • (η : SmoothForm.selfDualForms o) : SmoothForm.selfDualForms o) :
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
        (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g₁.val := by
    have hw : SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g₁.val =
        J.kahlerTwoForm hJo.inner_apply_apply := Subtype.ext <| funext fun y ↦ by
      rw [SmoothForm.wedge_zero_right_apply_eq_smul]
      simp [g₁]
    rw [hw, Submodule.coe_smul, hη, smul_smul, div_mul_cancel₀ _ hr.ne']
  have hJx : harmonicDeformationTargetEquiv o (JH x) = (√2 / 2 / r) • (0, η) := by
    have h : (JH x : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) =
        (0, (√2 / 2 / r) • (η : SmoothForm.selfDualForms o)) :=
      (AlmostComplexStructure.coe_restrict_apply _ _ _ x).trans
        (deformationTargetComplexStructure_mk_zero_eq o J hJo hη')
    have h₁ : (⟨(JH x).val.1, (JH x).property.1⟩ : harmonicForms (k := 0) (l := 2 + 2) o rfl) = 0 :=
      Subtype.ext (congrArg Prod.fst h)
    rw [harmonicDeformationTargetEquiv_apply]
    refine Prod.ext ?_ (Subtype.ext (congrArg Prod.snd h))
    rw [h₁, LinearMap.map_zero, Prod.smul_fst, smul_zero]
  refine exists_map_complexDetLineOrientation_eq_rayOfNeZero hJo hω hN hk
    (c := c + 1) (hc.trans (by ring)) ha (u := Fin.cons x u) ?_
  have hframe : harmonicDeformationTargetEquiv o ∘ JH.complexRealFrame (Fin.cons x u) ∘
      Fin.cast (hc.trans (by ring)) =
      (Fin.cons (deRhamCohomology.const _ M 1, 0) (Fin.cons ((√2 / 2 / r) • (0, η))
        (harmonicDeformationTargetEquiv o ∘ JH.complexRealFrame u)) : Fin (2 * c + 1 + 1) →
          deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺) ∘ Fin.cast hc := by
    rw [AlmostComplexStructure.complexRealFrame_cons, ← hx, ← hJx, ← Fin.comp_cons,
      ← Fin.comp_cons]
    rfl
  rw [hframe, ιMulti_cons_cons_smul_comp_cast, map_smul, smul_eq_mul]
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
  set JK := J.covectorComplexStructure.restrict (ker (asdDeformationOperator o)) fun _ hx ↦
    (isComplexLinearMap_asdDeformationOperator hJo hω hN).apply_apply_eq_zero_of_apply_eq_zero hx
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
  have key := exists_map_complexDetLineOrientation_eq_rayOfNeZero_of_eq_smul_kahlerTwoForm hJo hω
    hN (k := 1) (c := 0) hb₁ hb₂ hind hr hη (u := ![]) (φ := θ) (by
      convert hθ using 5
      funext i
      fin_cases i <;> rfl)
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

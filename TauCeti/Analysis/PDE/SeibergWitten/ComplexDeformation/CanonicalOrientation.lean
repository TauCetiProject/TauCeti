/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Index
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real

/-!
# The canonical orientation of `δ₀` transported from `δ_ω`

Let `(M, g, o)` be a closed oriented Riemannian four-manifold with a compatible almost complex
structure `J`. Taubes orients the determinant line of the Atiyah–Hitchin–Singer operator
`δ₀ = (-d*, √2 d⁺) : Ω¹ → Ω⁰ ⊕ Ω⁺` by transporting the complex orientation of its complex-linear
part `δ_ω` along the straight path `δ_t = (1 - t) δ₀ + t δ_ω`
(`TauCeti.SeibergWitten.deformationHomotopySection`). This file carries out that transport on the
real Sobolev spaces of the two bundles.

* **The complex structures.** The almost complex structure `J₁` of one-forms and Taubes's
  structure `J′` of `Ω⁰ ⊕ Ω⁺`, read on smooth sections
  (`TauCeti.SeibergWitten.covectorSectionComplexStructure`,
  `TauCeti.SeibergWitten.deformationTargetSectionComplexStructure`), commute with multiplication by
  smooth functions, so they are differential operators of order `0`, bundle maps
  (`TauCeti.SeibergWitten.covectorSectionComplexStructure_mem_differentialOperators_zero`,
  `TauCeti.SeibergWitten.deformationTargetSectionComplexStructure_mem_differentialOperators_zero`).
  The operator `δ_ω` intertwines them
  (`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopyCoordSection_one`).
* **The realizations.** Every `δ_t` is elliptic of order `1`, so its complexification extends to a
  Fredholm operator `H^s → H^(s - 1)` of the complexified bundles, which commutes with
  conjugation. Its restriction to the fixed points of conjugation is the real realization
  `H^s(M; Λ¹ T*M) → H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)` of `δ_t`
  (`TauCeti.SeibergWitten.deformationHomotopyRealSobolev`), a Fredholm operator
  (`TauCeti.SeibergWitten.isFredholm_deformationHomotopyRealSobolev`). Since `δ_t - δ_t'` has
  order `0`, two realizations differ by a compact operator
  (`TauCeti.SeibergWitten.isCompactOperator_deformationHomotopyRealSobolev_sub`), and the
  realization of `δ_ω` is complex linear for the almost complex structures of `J₁` and `J′` on the
  real Sobolev spaces
  (`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopyRealSobolev_one`).
* **The canonical orientation.** The determinant line of the realization of `δ₀` therefore carries
  the canonical orientation (`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`): the
  complex orientation of the realization of `δ_ω`, transported along the segment of Fredholm
  operators from it to the realization of `δ₀`.

The path `δ_t` is read here on the section spaces of the model `ℝⁿ`
(`TauCeti.SeibergWitten.deformationHomotopyCoordSection`), the spaces on which the Sobolev
spaces of sections are built.

## Main definitions

* `TauCeti.SeibergWitten.covectorSectionComplexStructure`,
  `TauCeti.SeibergWitten.deformationTargetSectionComplexStructure`: `J₁` and `J′` on smooth
  sections.
* `TauCeti.SeibergWitten.deformationHomotopyRealSobolev`: the real Sobolev realization of `δ_t`.
* `TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`: the canonical orientation of the
  realization of `δ₀`.

## Main results

* `TauCeti.SeibergWitten.isFredholm_deformationHomotopyRealSobolev`: the realizations are Fredholm.
* `TauCeti.SeibergWitten.isCompactOperator_deformationHomotopyRealSobolev_sub`: they differ by
  compact operators.
* `TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopyRealSobolev_one`: the realization of
  `δ_ω` is complex linear.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
-/

public section

noncomputable section

open Bundle Module exteriorPower ContMDiffSection
open scoped Manifold ContDiff TensorProduct Distributions TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

/-! ### The complex structures on smooth sections -/

section Covector

variable (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M)

/-- **The almost complex structure `J₁` of one-forms on smooth sections** of `Λ¹ T*M`, given by
`(J₁ a)_x(v) = -a_x(J_x v)` (`TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`). -/
def covectorSectionComplexStructure :
    AlmostComplexStructure Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ :=
  J.covectorComplexStructure.transport
    (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1)

/-- `J₁` on sections acts at every point by `a ↦ -a ∘ J_x`. -/
theorem covectorSectionComplexStructure_apply_apply
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :
    covectorSectionComplexStructure J s x v = -s x ![J x (v 0)] := by
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [covectorSectionComplexStructure, AlmostComplexStructure.transport_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_apply, SmoothBundleForm.toContMDiffSection_apply, hv,
    SmoothAlmostComplexStructure.covectorComplexStructure_apply_vec,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, SmoothBundleForm.coe_ofContMDiffSection,
    Matrix.cons_val_zero]

/-- `J₁` on sections commutes with multiplication by smooth functions: it is a bundle map. -/
theorem covectorSectionComplexStructure_smul (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    covectorSectionComplexStructure J (f • s) = f • covectorSectionComplexStructure J s := by
  ext x v
  simp [covectorSectionComplexStructure_apply_apply]

/-- `J₁` on sections is a differential operator of order `0`, a bundle map. -/
theorem covectorSectionComplexStructure_mem_differentialOperators_zero :
    (covectorSectionComplexStructure J).toLinearMap ∈ differentialOperators ℝ
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
        CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ 0 :=
  TauCeti.mem_differentialOperators_zero_iff.2 (covectorSectionComplexStructure_smul J)

end Covector

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M) (hJo : J.IsCompatibleOrientation o)

/-- The smooth sections of `Λ¹ T*M` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ¹" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The smooth sections of `Λ⁰ T*M ⊕ Λ⁺` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ⁰⁺" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
  (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
    (fun x ↦ selfDualSubspace o x)⟯

/-- **Taubes's almost complex structure `J′` on smooth sections** of `Λ⁰ T*M ⊕ Λ⁺`
(`TauCeti.SeibergWitten.deformationTargetComplexStructure`). -/
def deformationTargetSectionComplexStructure : AlmostComplexStructure Γ⁰⁺ :=
  (deformationTargetComplexStructure o J hJo).transport (deformationTargetSectionEquiv o)

/-- `J′` on sections acts at every point `x` by `deformationComplexStructure` of `J_x` on
`ℝ × Λ²`. -/
theorem deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply (q : Γ⁰⁺)
    (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     deformationTargetFiberEval o x (deformationTargetSectionComplexStructure o J hJo q x) =
      deformationComplexStructure (J.almostComplexStructureAt x)
        (deformationTargetFiberEval o x (q x))) := by
  obtain ⟨p, rfl⟩ := (deformationTargetSectionEquiv o).surjective q
  rw [deformationTargetSectionComplexStructure, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply, deformationTargetSectionEquiv_apply,
    deformationTargetSectionEquiv_apply, deformationTargetFiberEval_apply,
    deformationTargetFiberEval_apply]
  exact deformationTargetComplexStructure_apply_eq o J hJo p x

/-- `J′` on sections commutes with multiplication by smooth functions: it is a bundle map. -/
theorem deformationTargetSectionComplexStructure_smul (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (q : Γ⁰⁺) :
    deformationTargetSectionComplexStructure o J hJo (f • q) =
      f • deformationTargetSectionComplexStructure o J hJo q := by
  ext1 x
  apply deformationTargetFiberEval_injective o x
  rw [deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply,
    ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, map_smul, map_smul, map_smul,
    deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply]

/-- `J′` on sections is a differential operator of order `0`, a bundle map. -/
theorem deformationTargetSectionComplexStructure_mem_differentialOperators_zero :
    (deformationTargetSectionComplexStructure o J hJo).toLinearMap ∈
      differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ Γ⁰⁺ Γ⁰⁺ 0 :=
  TauCeti.mem_differentialOperators_zero_iff.2
    (deformationTargetSectionComplexStructure_smul o J hJo)

/-! ### The path `δ_t` on sections of the model -/

/-- **`δ_t` on the smooth sections of a manifold modelled on `ℝⁿ`**: the operator
`TauCeti.SeibergWitten.deformationHomotopySection`, `Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)`, with its domain
and target written for the model `ℝⁿ`, in which the Sobolev spaces of sections are built. -/
def deformationHomotopyCoordSection (t : ℝ) : Γ¹ →ₗ[ℝ] Γ⁰⁺ :=
  deformationHomotopySection o J hJo t

@[simp]
theorem deformationHomotopyCoordSection_apply (t : ℝ) (u : Γ¹) :
    deformationHomotopyCoordSection o J hJo t u = deformationHomotopySection o J hJo t u :=
  (rfl)

/-- **`δ_ω` on sections is complex linear** for `J₁` and `J′`. -/
theorem isComplexLinearMap_deformationHomotopyCoordSection_one :
    IsComplexLinearMap (covectorSectionComplexStructure J)
      (deformationTargetSectionComplexStructure o J hJo)
      (deformationHomotopyCoordSection o J hJo 1) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun u ↦ ?_
  have h := (isComplexLinearMap_iff_apply _ _ _).1
    (isComplexLinearMap_complexDeformationOperator o J hJo)
    ((SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1).symm u)
  rw [deformationHomotopyCoordSection_apply, deformationHomotopyCoordSection_apply,
    deformationHomotopySection_one, deformationOperatorSection_apply,
    deformationOperatorSection_apply, covectorSectionComplexStructure,
    deformationTargetSectionComplexStructure, AlmostComplexStructure.transport_apply,
    AlmostComplexStructure.transport_apply, LinearEquiv.symm_apply_apply,
    ← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
    ← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  exact congrArg (deformationTargetSectionEquiv o) h

variable [T2Space M]

/-- The complexification of `δ_t` is a classical pseudodifferential operator of order `1`. -/
theorem complexifyLinearMap_deformationHomotopyCoordSection_mem (t : ℝ) :
    complexifyLinearMap (deformationHomotopyCoordSection o J hJo t) ∈
      sectionClassicalPseudodifferentialOperators 1 :=
  complexifyLinearMap_deformationHomotopySection_mem_sectionClassicalPseudodifferentialOperators
    o J hJo t

/-- The complexification of `δ_t` is elliptic. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection (t : ℝ) :
    IsSectionClassicalElliptic 1
      (complexifyLinearMap (deformationHomotopyCoordSection o J hJo t)) :=
  isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopySection o J hJo t

/-- The complexifications of two operators of the path `δ_t` differ by an operator of order `0`,
since `δ_t' - δ_t = (δ_t' - δ₀) - (δ_t - δ₀)` is a bundle map. -/
theorem complexifyLinearMap_deformationHomotopyCoordSection_sub_mem (t t' : ℝ) :
    complexifyLinearMap (deformationHomotopyCoordSection o J hJo t') -
        complexifyLinearMap (deformationHomotopyCoordSection o J hJo t) ∈
      sectionClassicalPseudodifferentialOperators 0 := by
  have h : deformationHomotopyCoordSection o J hJo t' - deformationHomotopyCoordSection o J hJo t ∈
      differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ Γ¹ Γ⁰⁺ 0 := by
    have h := sub_mem (deformationHomotopySection_sub_mem_differentialOperators_zero o J hJo t')
      (deformationHomotopySection_sub_mem_differentialOperators_zero o J hJo t)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  rw [← map_sub]
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators h

/-! ### The realizations of `δ_t` on real Sobolev spaces -/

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

/-- **The real Sobolev realization of `δ_t`**, `H^s(M; Λ¹ T*M) → H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)`: the
extension of the complexification of `δ_t` to the Sobolev spaces of the complexified bundles,
restricted to the fixed points of conjugation (`TauCeti.sectionChartRealSobolevExtension`). -/
def deformationHomotopyRealSobolev (t s : ℝ) :
    sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →L[ℝ]
      sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) :=
  sectionChartRealSobolevExtension he ψ τ ρ hρ b he' φ τ' χ hχ b' hb hb'
    (complexifyLinearMap_conjEquiv (deformationHomotopyCoordSection o J hJo t))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ (le_refl (s - 1)))

/-- The realization of `δ_t` acts as the extension of the complexification of `δ_t`. -/
theorem coe_deformationHomotopyRealSobolev_apply (t s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) :
    (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s x :
        sectionChartSobolevSpace he' φ (fun j ↦ (τ' j).complexification) χ hχ b' (s - 1)) =
      sectionChartSobolevExtension he ψ (fun i ↦ (τ i).complexification) ρ hρ b
        he' φ (fun j ↦ (τ' j).complexification) χ hχ b'
          (complexifyLinearMap (deformationHomotopyCoordSection o J hJo t)) s (s - 1) x :=
  coe_sectionChartRealSobolevExtension_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

variable [CompactSpace M]

include hφ hχφ in
/-- **The realization of `δ_t` is Fredholm** on a closed manifold, since `δ_t` is elliptic. -/
theorem isFredholm_deformationHomotopyRealSobolev (t s : ℝ) :
    (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t
      s).IsFredholm :=
  isFredholm_sectionChartRealSobolevExtension _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection o J hJo t
      ).isFredholm_sectionChartSobolevExtension
      (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ hφ hχφ s)

omit [CompactSpace M] in
/-- **The realizations of `δ_t` differ by compact operators**: `δ_t' - δ_t` has order `0`, so the
difference of the realizations `H^s → H^(s - 1)` factors through a compact inclusion. -/
theorem isCompactOperator_deformationHomotopyRealSobolev_sub (t t' s : ℝ) :
    IsCompactOperator ⇑(deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
        hψ hρψ t' s -
      deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s) :=
  isCompactOperator_sectionChartRealSobolevExtension_sub he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t)
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t')
    (complexifyLinearMap_deformationHomotopyCoordSection_sub_mem o J hJo t t') zero_lt_one hψ hρψ

/-- The almost complex structure of the real Sobolev space `H^s(M; Λ¹ T*M)` given by `J₁`
(`TauCeti.sectionChartRealSobolevComplexStructure`). -/
abbrev covectorRealSobolevComplexStructure (s : ℝ) :
    AlmostComplexStructure (sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) :=
  sectionChartRealSobolevComplexStructure he ψ τ ρ hρ b hb
    (covectorSectionComplexStructure_mem_differentialOperators_zero J)
    (covectorSectionComplexStructure J).square_neg hψ hρψ s

/-- The almost complex structure of the real Sobolev space `H^q(M; Λ⁰ T*M ⊕ Λ⁺)` given by `J′`
(`TauCeti.sectionChartRealSobolevComplexStructure`). -/
abbrev deformationTargetRealSobolevComplexStructure (q : ℝ) :
    AlmostComplexStructure (sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' q) :=
  sectionChartRealSobolevComplexStructure he' φ τ' χ hχ b' hb'
    (deformationTargetSectionComplexStructure_mem_differentialOperators_zero o J hJo)
    (deformationTargetSectionComplexStructure o J hJo).square_neg hφ hχφ q

omit [CompactSpace M] in
/-- **The realization of `δ_ω` is complex linear** for the almost complex structures of `J₁` and
`J′` on the real Sobolev spaces. -/
theorem isComplexLinearMap_deformationHomotopyRealSobolev_one (s : ℝ) :
    IsComplexLinearMap (covectorRealSobolevComplexStructure J he ψ τ ρ hρ b hb hψ hρψ s)
      (deformationTargetRealSobolevComplexStructure o J hJo he' φ τ' χ hχ b' hb' hφ hχφ (s - 1))
      (deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ 1 s :
        _ →ₗ[ℝ] _) :=
  isComplexLinearMap_sectionChartRealSobolevExtension he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo 1) _ _ _ _
    (isComplexLinearMap_deformationHomotopyCoordSection_one o J hJo) hψ hρψ hφ hχφ
    (le_refl (s - 1))

/-! ### The canonical orientation of `δ₀` -/

/-! ### The canonical orientation of `δ₀` -/

/-- **The canonical orientation of `δ₀`** (Taubes): the complex orientation of the real Sobolev
realization `H^s → H^(s - 1)` of `δ_ω`, for the almost complex structures of `J₁` and `J′`,
transported to the determinant line of the realization of `δ₀` along the segment of Fredholm
operators between them, which is the realization of the path `δ_t` run from `t = 1` to `t = 0`
(`TauCeti.sectionChartRealSobolevCanonicalOrientation`). -/
def asdDeformationCanonicalOrientation (s : ℝ) :=
  sectionChartRealSobolevCanonicalOrientation he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo 1)
    (isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection o J hJo 1)
    (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo 0)
    (complexifyLinearMap_deformationHomotopyCoordSection_sub_mem o J hJo 1 0) zero_lt_one
    (covectorSectionComplexStructure_mem_differentialOperators_zero J)
    (covectorSectionComplexStructure J).square_neg
    (deformationTargetSectionComplexStructure_mem_differentialOperators_zero o J hJo)
    (deformationTargetSectionComplexStructure o J hJo).square_neg
    (isComplexLinearMap_deformationHomotopyCoordSection_one o J hJo) hψ hρψ hφ hχφ s

end SeibergWitten

end TauCeti

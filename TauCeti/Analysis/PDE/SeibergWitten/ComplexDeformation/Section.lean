/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Section

/-!
# The homotopy from the Atiyah–Hitchin–Singer operator to `δ_ω` is elliptic

On an oriented Riemannian four-manifold `(M, g, o)` with a compatible almost complex structure
`J`, the operators `δ_t = (1 - t) δ₀ + t δ_ω` (`TauCeti.SeibergWitten.deformationHomotopy`) of the
linear homotopy from the Atiyah–Hitchin–Singer operator `δ₀` to its complex-linear part `δ_ω` all
have the commutator of `δ₀` with functions
(`TauCeti.SeibergWitten.hasAsdDeformationCommutator_deformationHomotopy`, from
`TauCeti.SeibergWitten.deformationHomotopy_commutator_eq`). Read on sections as maps
`Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)` (`TauCeti.SeibergWitten.deformationHomotopySection`), they are
therefore first-order elliptic operators, and `δ_t - δ₀` has order zero. So the straight path from
`δ_ω` to `δ₀` is a path of elliptic operators differing by bundle maps, which is what the Fredholm
theory of that path on a closed manifold starts from.

Taubes's almost complex structure `J′` of `Λ⁰ T*M ⊕ Λ⁺`, read on sections
(`TauCeti.SeibergWitten.deformationTargetSectionComplexStructure`), commutes with multiplication by
smooth functions, so it is a bundle map, and the endpoint `δ_ω` intertwines it with the structure
`J₁` of one-forms (`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopySection_one`).

## Main definitions

* `TauCeti.SeibergWitten.deformationHomotopySection`: `δ_t` on sections.
* `TauCeti.SeibergWitten.deformationTargetSectionComplexStructure`: `J′` on sections.

## Main results

* `TauCeti.SeibergWitten.isSectionElliptic_deformationHomotopySection`: every `δ_t` is elliptic.
* `TauCeti.SeibergWitten.deformationHomotopySection_sub_mem_differentialOperators_zero`:
  `δ_t - δ₀` has order zero.
* `TauCeti.SeibergWitten.deformationTargetSectionComplexStructure_mem_differentialOperators_zero`:
  `J′` on sections is a bundle map.
* `TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopySection_one`: `δ_ω` on sections is
  complex linear for `J₁` and `J′`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Module exteriorPower
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o)

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

/-- Every operator `δ_t` of the homotopy from `δ₀` to `δ_ω` has the commutator of `δ₀`. -/
theorem hasAsdDeformationCommutator_deformationHomotopy (t : ℝ) :
    HasAsdDeformationCommutator (deformationHomotopy o J hJo t) :=
  deformationHomotopy_commutator_eq o J hJo t

/-- **The linear deformation homotopy on sections**, `δ_t = (1 - t) δ₀ + t δ_ω`, from the
Atiyah–Hitchin–Singer operator `δ₀` (`t = 0`) to Taubes's complex-linear operator `δ_ω` (`t = 1`)
of a compatible almost complex structure `J`. -/
def deformationHomotopySection (t : ℝ) :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      DeformationTargetSection o :=
  deformationOperatorSection o (deformationHomotopy o J hJo t)

/-- `δ_t` on sections is `δ_t` of the corresponding smooth forms. -/
@[simp]
theorem deformationHomotopySection_apply (t : ℝ)
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    deformationHomotopySection o J hJo t s =
      deformationTargetSectionEquiv o
        (deformationHomotopy o J hJo t (SmoothBundleForm.ofContMDiffSection s)) :=
  deformationOperatorSection_apply o _ s

/-- The homotopy starts at `δ₀`. -/
@[simp]
theorem deformationHomotopySection_zero :
    deformationHomotopySection o J hJo 0 = asdDeformationSection o :=
  LinearMap.ext fun s ↦ by simp

/-- The homotopy ends at Taubes's complex-linear operator `δ_ω`. -/
@[simp]
theorem deformationHomotopySection_one :
    deformationHomotopySection o J hJo 1 =
      deformationOperatorSection o (complexDeformationOperator o J hJo) := by
  rw [deformationHomotopySection, deformationHomotopy_one]

/-- Every `δ_t` is a differential operator of order at most one. -/
theorem deformationHomotopySection_mem_differentialOperators_one (t : ℝ) :
    deformationHomotopySection o J hJo t ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      (DeformationTargetSection o) 1 :=
  deformationOperatorSection_mem_differentialOperators_one
    (hasAsdDeformationCommutator_deformationHomotopy o J hJo t)

/-- **`δ_t - δ₀` has order zero**: it commutes with multiplication by smooth functions, so `δ_t`
is `δ₀` perturbed by a bundle map. -/
theorem deformationHomotopySection_sub_mem_differentialOperators_zero (t : ℝ) :
    deformationHomotopySection o J hJo t - asdDeformationSection o ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
        (DeformationTargetSection o) 0 :=
  deformationOperatorSection_sub_asdDeformationSection_mem_differentialOperators_zero
    (hasAsdDeformationCommutator_deformationHomotopy o J hJo t)

/-- **Every operator `δ_t` of the homotopy from `δ₀` to `δ_ω` is elliptic.** -/
theorem isSectionElliptic_deformationHomotopySection [T2Space M] (t : ℝ) :
    IsSectionElliptic
      ⟨deformationHomotopySection o J hJo t,
        deformationHomotopySection_mem_differentialOperators_one o J hJo t⟩ :=
  isSectionElliptic_deformationOperatorSection
    (hasAsdDeformationCommutator_deformationHomotopy o J hJo t)

/-! ### Taubes's complex structure on sections -/

/-- **Taubes's almost complex structure `J′` on smooth sections** of `Λ⁰ T*M ⊕ Λ⁺`
(`TauCeti.SeibergWitten.deformationTargetComplexStructure`). -/
def deformationTargetSectionComplexStructure :
    AlmostComplexStructure (DeformationTargetSection o) :=
  (deformationTargetComplexStructure o J hJo).transport (deformationTargetSectionEquiv o)

/-- `J′` on the section of a pair of forms `p` is the section of `J′ p`. -/
@[simp]
theorem deformationTargetSectionComplexStructure_deformationTargetSectionEquiv
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) :
    deformationTargetSectionComplexStructure o J hJo (deformationTargetSectionEquiv o p) =
      deformationTargetSectionEquiv o (deformationTargetComplexStructure o J hJo p) := by
  rw [deformationTargetSectionComplexStructure, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply]

/-- `J′` on sections acts at every point `x` by `deformationComplexStructure` of `J_x` on
`ℝ × Λ²`. -/
theorem deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply
    (q : DeformationTargetSection o) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     deformationTargetFiberEval o x (deformationTargetSectionComplexStructure o J hJo q x) =
      deformationComplexStructure (J.almostComplexStructureAt x)
        (deformationTargetFiberEval o x (q x))) := by
  obtain ⟨p, rfl⟩ := (deformationTargetSectionEquiv o).surjective q
  simpa [deformationTargetSectionComplexStructure] using
    deformationTargetComplexStructure_apply_eq o J hJo p x

/-- `J′` on sections commutes with multiplication by smooth functions: it is a bundle map. -/
theorem deformationTargetSectionComplexStructure_smul (f : C^∞⟮I, M; ℝ⟯)
    (q : DeformationTargetSection o) :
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
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ (DeformationTargetSection o)
        (DeformationTargetSection o) 0 :=
  mem_differentialOperators_zero_iff.2 (deformationTargetSectionComplexStructure_smul o J hJo)

/-- **`δ_ω` on sections is complex linear** for the almost complex structures `J₁` of one-forms
and `J′` of `Λ⁰ T*M ⊕ Λ⁺`. -/
theorem isComplexLinearMap_deformationHomotopySection_one :
    IsComplexLinearMap J.covectorSectionComplexStructure
      (deformationTargetSectionComplexStructure o J hJo)
      (deformationHomotopySection o J hJo 1) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun u ↦ ?_
  have h := (isComplexLinearMap_iff_apply _ _ _).1
    (isComplexLinearMap_complexDeformationOperator o J hJo)
    ((SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm u)
  simpa [deformationOperatorSection_apply, J.covectorSectionComplexStructure_apply,
    deformationTargetSectionComplexStructure] using congrArg (deformationTargetSectionEquiv o) h

end SeibergWitten

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Trivialization of a line bundle by a nowhere-zero section

A nowhere-zero `C^n` section of a line bundle gives a fibre-linear `C^n` diffeomorphism
from the trivial line bundle. Its forward map takes a scalar to that scalar times the
chosen section. Its inverse is the coordinate along the chosen section, with the base
point unchanged. Hence the coordinate of a `C^n` section along the chosen one is a `C^n` function
(`TauCeti.VectorBundle.contMDiff_lineCoord_apply`), and so is the coordinate of a `C^n` section
along a map (`TauCeti.VectorBundle.contMDiff_lineCoord_apply_comp`). So every `C^n` section is a
`C^n` multiple of the chosen section (`TauCeti.VectorBundle.exists_contMDiffMap_forall_eq_smul`).
The model field can be the line's scalar field or a subfield over which the latter is finite
dimensional. In particular, the construction applies to a holomorphic section using the complex
model and to a smooth complex line bundle using the real model.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, §2.2.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.VectorBundle

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [FiniteDimensional 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, Module 𝕜' (V b)]
  [∀ b, IsScalarTower 𝕜 𝕜' (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle 𝕜' F V]
  {s : ∀ b, V b} (hF : Module.finrank 𝕜' F = 1)
  (hs : ContMDiff I (I.prod 𝓘(𝕜, F)) n fun b ↦ TotalSpace.mk' F b (s b))
  (hs₀ : ∀ b, s b ≠ 0)

/-- The trivial line bundle maps diffeomorphically onto a line bundle with a nowhere-zero
`C^n` section. The fibre map is the scalar-linear map taking `1` to the section. -/
def lineSectionDiffeomorph :
    TotalSpace 𝕜' (Trivial B 𝕜') ≃ₘ^n⟮I.prod 𝓘(𝕜, 𝕜'), I.prod 𝓘(𝕜, F)⟯ TotalSpace F V :=
  bundleDiffeomorph (fun b ↦ (lineCoord hF (hs₀ b)).symm.restrictScalars' 𝕜) <| by
    have hsnd : ContMDiff (I.prod 𝓘(𝕜, 𝕜')) 𝓘(𝕜, 𝕜') n
        (fun p : TotalSpace 𝕜' (Trivial B 𝕜') ↦ p.snd) :=
      (Trivial.contMDiff_mk_iff.mp contMDiff_id).2
    have hsection : ContMDiff (I.prod 𝓘(𝕜, 𝕜')) (I.prod 𝓘(𝕜, F)) n
        (fun p : TotalSpace 𝕜' (Trivial B 𝕜') ↦ TotalSpace.mk' F p.proj (s p.proj)) :=
      hs.comp (Bundle.contMDiff_proj (Trivial B 𝕜'))
    simpa only [ContinuousLinearEquiv.coe_restrictScalars', lineCoord_symm_apply] using
      hsnd.smul_totalSpace hsection

/-- The trivialization sends a scalar to its multiple of the chosen section. -/
@[simp]
theorem lineSectionDiffeomorph_apply (p : TotalSpace 𝕜' (Trivial B 𝕜')) :
    lineSectionDiffeomorph hF hs hs₀ p = TotalSpace.mk' F p.proj (p.snd • s p.proj) := by
  simp only [lineSectionDiffeomorph, bundleDiffeomorph_apply,
    ContinuousLinearEquiv.coe_restrictScalars', lineCoord_symm_apply]

/-- The inverse trivialization reads each fibre vector in the chosen section. -/
@[simp]
theorem lineSectionDiffeomorph_symm_apply (p : TotalSpace F V) :
    (lineSectionDiffeomorph hF hs hs₀).symm p =
      TotalSpace.mk' 𝕜' (E := Trivial B 𝕜') p.proj (lineCoord hF (hs₀ p.proj) p.snd) := by
  simp only [lineSectionDiffeomorph, bundleDiffeomorph_symm_apply,
    ContinuousLinearEquiv.coe_restrictScalars'_symm, ContinuousLinearEquiv.symm_symm]

section AlongMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ψ : M → B} {t : ∀ x, V (ψ x)}

include hs in
/-- The coordinate, along the chosen nowhere-zero section, of a `C^n` section along a map `ψ` is a
`C^n` function. -/
theorem contMDiff_lineCoord_apply_comp
    (ht : ContMDiff IM (I.prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F (ψ x) (t x)) :
    ContMDiff IM 𝓘(𝕜, 𝕜') n fun x ↦ lineCoord hF (hs₀ (ψ x)) (t x) := by
  have h := (lineSectionDiffeomorph hF hs hs₀).symm.contMDiff.comp ht
  simp only [Function.comp_def, lineSectionDiffeomorph_symm_apply] at h
  exact (Trivial.contMDiff_mk_iff.mp h).2

include hs in
/-- The coordinate, along the chosen nowhere-zero `C^n` section with `n ≠ 0`, of a section along a
map `ψ` is differentiable wherever the section is. -/
theorem mdifferentiableAt_lineCoord_apply_comp (hn : n ≠ 0) {x : M}
    (ht : MDifferentiableAt IM (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F (ψ x) (t x)) x) :
    MDifferentiableAt IM 𝓘(𝕜, 𝕜') (fun x ↦ lineCoord hF (hs₀ (ψ x)) (t x)) x := by
  have h := ((lineSectionDiffeomorph hF hs hs₀).symm.contMDiff.mdifferentiable hn _).comp x ht
  simp only [Function.comp_def, lineSectionDiffeomorph_symm_apply] at h
  exact (Trivial.mdifferentiableAt_mk_iff.mp h).2

end AlongMap

include hs in
/-- The coordinate of a `C^n` section along the chosen nowhere-zero section is a `C^n`
function. -/
theorem contMDiff_lineCoord_apply {t : ∀ b, V b}
    (ht : ContMDiff I (I.prod 𝓘(𝕜, F)) n fun b ↦ TotalSpace.mk' F b (t b)) :
    ContMDiff I 𝓘(𝕜, 𝕜') n fun b ↦ lineCoord hF (hs₀ b) (t b) :=
  contMDiff_lineCoord_apply_comp hF hs hs₀ (ψ := id) ht

include hF hs hs₀ in
/-- Every `C^n` section of a line bundle is a `C^n` function times a nowhere-zero `C^n`
section. -/
theorem exists_contMDiffMap_forall_eq_smul {t : ∀ b, V b}
    (ht : ContMDiff I (I.prod 𝓘(𝕜, F)) n fun b ↦ TotalSpace.mk' F b (t b)) :
    ∃ f : C^n⟮I, B; 𝓘(𝕜, 𝕜'), 𝕜'⟯, ∀ b, t b = f b • s b :=
  ⟨⟨fun b ↦ lineCoord hF (hs₀ b) (t b), contMDiff_lineCoord_apply hF hs hs₀ ht⟩,
    fun b ↦ (lineCoord_smul_self hF (hs₀ b) (t b)).symm⟩

end TauCeti.VectorBundle

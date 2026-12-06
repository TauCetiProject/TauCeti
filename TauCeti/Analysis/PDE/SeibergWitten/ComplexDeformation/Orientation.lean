/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.DetLine

/-!
# Complex-positive frames for the complex orientation of `δ_ω`

On an oriented Riemannian four-manifold with a compatible almost complex structure `J` and Kähler
form `ω`, Taubes's complex-linear deformation operator
`δ_ω : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` (`TauCeti.SeibergWitten.complexDeformationOperator`) intertwines
`J₁` on one-forms with the target structure
`J′(f, η) = (-(√2 / 2) ⟨ω, η⟩, (√2 / 2) f ω - D_J η / 2)`
(`TauCeti.SeibergWitten.deformationTargetComplexStructure`). Its determinant line therefore
carries the complex orientation, the canonical orientation from which Taubes's homology
orientation is built. This file reads that orientation in frames of the kernel and of a
complement of the range, the model of the harmonic forms `H¹` and `H⁰ ⊕ H⁺`.

**The target frame.** On functions `J′` is multiplication by the Kähler form:
`J′(g, 0) = (0, (√2 / 2) g ω)`
(`TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`). For `g = 1` this is
`J′(1, 0) = (0, ω_u)` with `ω_u = ω / √2`, so `(1, ω_u)` is a frame `(c, J′ c)` of a complex
line.

**The calibration.** Let `C` be a complement of the range of `δ_ω` which is a `J′`-stable plane
containing `(g, 0)`, and suppose the kernel of `δ_ω` is a plane. Then for every nonzero `a` in the
kernel, the element of the determinant line corresponding to `(a ∧ J₁ a) ⊗ φ` under
`LinearMap.detLineEquivOfIsCompl`, for any functional `φ` positive on `(g, 0) ∧ (0, (√2 / 2) g ω)`,
lies in the complex orientation of `δ_ω`
(`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`). This is
the Kähler calibration of the product orientation: for `S¹ × S¹ × S²` with its product Kähler
structure and `J ∂_s = ∂_t`, `H¹` has the frame `(ds, dt)` with `J₁ ds = dt` and `H⁰ ⊕ H⁺` the
frame `(1, ω_u)`. The identification of the kernel and the cokernel with harmonic forms (Hodge
theory) is not done here; the statement takes the complement `C` as a hypothesis, as
`TauCeti.SeibergWitten.sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv` does for `δ₀`.

## Main results

* `TauCeti.SeibergWitten.deformationTargetComplexStructure_mk_zero_eq`: `J′(g, 0) = (0, η)` for
  the self-dual form `η = (√2 / 2) g ω`.
* `isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`: the
  frames `(a, J₁ a)` of the kernel and `(g, 0), (0, (√2 / 2) g ω)` of a complement are complex
  positive for the complex orientation of `δ_ω`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6: orientations of determinant lines through harmonic forms.
-/

public section

noncomputable section

open Bundle Module Real exteriorPower
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
  (hJo : J.IsCompatibleOrientation o)

/-- **`J′` on functions is multiplication by the Kähler form.** For a function `g` and the
self-dual form `η = (√2 / 2) g ω`, `J′(g, 0) = (0, η)`. For `g = 1` this is `J′(1, 0) = (0, ω_u)`
with `ω_u = ω / √2`. -/
theorem deformationTargetComplexStructure_mk_zero_eq {g : SmoothForm I M ℝ 0}
    {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g) :
    deformationTargetComplexStructure o J hJo (g, 0) = (0, η) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp
  · simp [hη]

/-- **The Kähler calibration of the complex orientation of `δ_ω`.** Let `C` be a complement of the
range of `δ_ω` which is a `J′`-stable plane containing `(g, 0)` for a nonzero function `g`, and let
the kernel of `δ_ω` be a plane. For nonzero `a` in the kernel, and `η = (√2 / 2) g ω`, the element
of the determinant line corresponding under `LinearMap.detLineEquivOfIsCompl` to
`(a ∧ J₁ a) ⊗ φ`, for a functional `φ` positive on `(g, 0) ∧ (0, η)`, lies in the complex
orientation of `δ_ω`. For `g = 1` the frame of `C` is `(1, ω_u)`. -/
theorem isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul
    {C : Submodule ℝ (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o)}
    (hC : IsCompl (LinearMap.range (complexDeformationOperator o J hJo)) C)
    (hCJ : ∀ y ∈ C, deformationTargetComplexStructure o J hJo y ∈ C)
    (hK2 : finrank ℝ (LinearMap.ker (complexDeformationOperator o J hJo)) = 2)
    (hC2 : finrank ℝ C = 2) {a : LinearMap.ker (complexDeformationOperator o J hJo)}
    (ha : a ≠ 0) {g : SmoothForm I M ℝ 0} (hg : (g, 0) ∈ C) (hg0 : g ≠ 0)
    {η : SmoothForm.selfDualForms (I := I) (M := M) o}
    (hη : (η : SmoothForm I M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g)
    {φ : Dual ℝ (detLine ℝ C)}
    (hφ : 0 < φ (ιMulti ℝ _ (![⟨(g, 0), hg⟩,
      ⟨(0, η), by rw [← deformationTargetComplexStructure_mk_zero_eq o J hJo hη]; exact hCJ _ hg⟩] ∘
        Fin.cast hC2))) :
    (isComplexLinearMap_complexDeformationOperator o J hJo).IsComplexPositiveDetLine
      ((LinearMap.detLineEquivOfIsCompl hC).symm
        (ιMulti ℝ _ (![a, J.covectorComplexStructure.restrict _
          (fun _ hx ↦ (isComplexLinearMap_complexDeformationOperator o J hJo
            ).apply_apply_eq_zero_of_apply_eq_zero hx) a] ∘ Fin.cast hK2) ⊗ₜ φ)) := by
  -- The second vector of the frame of `C` is `J′` of the first.
  have hmem : ((0, η) : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) o) ∈ C := by
    rw [← deformationTargetComplexStructure_mk_zero_eq o J hJo hη]
    exact hCJ _ hg
  have hc : (deformationTargetComplexStructure o J hJo).restrict C hCJ ⟨(g, 0), hg⟩ =
      ⟨(0, η), hmem⟩ :=
    Subtype.ext ((AlmostComplexStructure.coe_restrict_apply _ _ _ _).trans
      (deformationTargetComplexStructure_mk_zero_eq o J hJo hη))
  rw [← hc] at hφ
  exact (isComplexLinearMap_complexDeformationOperator o J hJo
    ).isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul hC hCJ hK2 hC2 ha
    (by simpa using hg0) hφ

end TauCeti.SeibergWitten

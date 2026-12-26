/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.Topology
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Family

/-!
# `H¹_c` is Hausdorff on an oriented manifold

Let `M` be an oriented boundaryless Hausdorff σ-compact manifold of finite dimension `k + 1`,
compact or not. Its first compactly supported de Rham cohomology `H¹_c(M)` carries the quotient
topology of the LF topology of the compactly supported closed one-forms
(`TauCeti.compactlySupportedDeRhamCohomology.quotientTopology`), the target topology for the
compactly supported flux of symplectic isotopies. This file shows that every linear functional
on `H¹_c(M)` is continuous for this topology
(`TauCeti.compactlySupportedDeRhamCohomology.continuous_linearMap`). Since linear functionals
separate the points of a real vector space, so do the continuous ones
(`TauCeti.compactlySupportedDeRhamCohomology.separatingDual_quotientTopology`), and the topology
is Hausdorff
(`TauCeti.compactlySupportedDeRhamCohomology.t2Space_quotientTopology`); equivalently, the
compactly supported closed one-forms with zero class, the differentials `d C_c^∞(M)`, form a closed
subspace of the compactly supported closed one-forms
(`TauCeti.compactlySupportedDeRhamCohomology.isClosed_ker_mk`).

* **Poincaré functionals are continuous.** For a smooth `k`-form `β`, the integral
  `ψ ↦ ∫_M β ∧ ψ` is continuous on the bundle tests of the cotangent bundle
  (`TauCeti.compactlySupportedForms.continuous_integralTopForm_wedge_cotangentTestEquiv_symm`): by
  the universal property of the LF topology it suffices to check continuity on each fixed-compact
  support stage, where the sections depend jointly continuously on the stage element and the base
  point, and integrals of such families are continuous
  (`TauCeti.continuous_integralTopForm_wedge_of_continuous_degreeOneEquiv`). Hence the Poincaré
  pairing `[ψ] ↦ ∫_M β ∧ ψ` with a closed `k`-form `β` is continuous on `H¹_c(M)`
  (`TauCeti.compactlySupportedDeRhamCohomology.continuous_poincarePairing`).
* **Every functional is a Poincaré functional.** By Poincaré duality
  (`TauCeti.bijective_poincarePairing`), every linear functional on `H¹_c(M)` is the Poincaré
  pairing with the class of a closed `k`-form.

## Main definitions

* `TauCeti.compactlySupportedForms.integralTopFormWedgeₗ`: the integral `ψ ↦ ∫_M β ∧ ψ` as a linear
  functional on bundle tests.

## Main results

* `TauCeti.compactlySupportedDeRhamCohomology.continuous_poincarePairing`: the Poincaré pairing
  with a de Rham class is continuous on `H¹_c(M)`.
* `TauCeti.compactlySupportedDeRhamCohomology.continuous_linearMap`: every linear functional on
  `H¹_c(M)` is continuous.
* `TauCeti.compactlySupportedDeRhamCohomology.separatingDual_quotientTopology`: continuous linear
  functionals separate the points of `H¹_c(M)`.
* `TauCeti.compactlySupportedDeRhamCohomology.t2Space_quotientTopology`: `H¹_c(M)` is Hausdorff.
* `TauCeti.compactlySupportedDeRhamCohomology.isClosed_ker_mk`: the compactly supported closed
  one-forms with a compactly supported primitive form a closed subspace.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (Poincaré duality for noncompact manifolds).
* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III (the inductive limit
  topology of compactly supported smooth functions and sections).
-/

public section

noncomputable section

open Bundle Set Topology ContMDiffSection
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

namespace compactlySupportedForms

/-- The integral `∫_M β ∧ ψ` against a fixed smooth `k`-form `β`, as a linear functional of the
compactly supported one-form `ψ` of a bundle test of the cotangent bundle. -/
def integralTopFormWedgeₗ (o : Manifold.Orientation I M (Fin (k + 1)))
    (β : SmoothForm I M ℝ k) :
    BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun s := integralTopForm o
    (SmoothForm.wedge β ((cotangentTestEquiv I M).symm s : SmoothForm I M ℝ 1)).val
  map_add' s t := by
    simp only [map_add, Submodule.coe_add]
    exact integralTopForm_add_of_mem_compactlySupportedForms o
      (SmoothForm.wedge_mem_compactlySupportedForms _
        ((cotangentTestEquiv I M).symm s).property)
      (SmoothForm.wedge_mem_compactlySupportedForms _
        ((cotangentTestEquiv I M).symm t).property)
  map_smul' c s := by
    simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
    exact integralTopForm_smul o c _

@[simp]
theorem integralTopFormWedgeₗ_apply (o : Manifold.Orientation I M (Fin (k + 1)))
    (β : SmoothForm I M ℝ k)
    (s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) :
    integralTopFormWedgeₗ o β s = integralTopForm o
      (RoughForm.wedge β.val ((cotangentTestEquiv I M).symm s : SmoothForm I M ℝ 1).val) := by
  exact congrArg (integralTopForm o) (SmoothForm.coe_wedge _ _)

/-- **Poincaré functionals are continuous on compactly supported one-forms.** On an oriented
manifold of dimension `k + 1`, for a smooth `k`-form `β`, the integral `∫_M β ∧ ψ` of the
compactly supported one-form `ψ` of a bundle test `s` of the cotangent bundle depends
continuously on `s` for the LF topology of bundle tests. -/
theorem continuous_integralTopForm_wedge_cotangentTestEquiv_symm
    (o : Manifold.Orientation I M (Fin (k + 1))) (β : SmoothForm I M ℝ k) :
    Continuous fun s : BundleTest I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) ↦
      integralTopForm o
        (RoughForm.wedge β.val ((cotangentTestEquiv I M).symm s : SmoothForm I M ℝ 1).val) := by
  refine ((BundleTest.continuous_iff_continuous_comp (integralTopFormWedgeₗ o β)).2
    fun K ↦ ?_).congr (integralTopFormWedgeₗ_apply o β)
  -- On a stage, the sections depend jointly continuously on the stage element and the base point.
  let := frameTopology (I := I) (n := ∞)
    (fun x : M ↦ trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x)
    (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x).open_baseSet⟩) fun _ ↦ subset_rfl
  refine (continuous_integralTopForm_wedge_of_continuous_degreeOneEquiv o β
    (θ := fun σ : supportedIn I (E →L[ℝ] ℝ) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K ↦
      ((cotangentTestEquiv I M).symm
        (BundleTest.ofCompactlySupported I _ _ (ofSupportedIn K σ)) : SmoothForm I M ℝ 1))
    (continuous_degreeOneEquiv_cotangentTestEquiv_symm_ofSupportedIn K) K.isCompact
    fun σ ↦ ?_).congr fun σ ↦ ?_
  · -- The section of the one-form of a stage element is the stage element itself.
    have hσ : SmoothForm.degreeOneEquiv ((cotangentTestEquiv I M).symm
        (BundleTest.ofCompactlySupported I _ _ (ofSupportedIn K σ)) : SmoothForm I M ℝ 1) =
          (σ : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :=
      ContMDiffSection.ext fun x ↦ by
        simp only [degreeOneEquiv_cotangentTestEquiv_symm_apply,
          BundleTest.coe_ofCompactlySupported, ofSupportedIn_apply]
    rw [← SmoothForm.tsupport_degreeOneEquiv, hσ]
    exact mem_supportedIn.1 σ.property
  · rw [Function.comp_apply, Function.comp_apply, integralTopFormWedgeₗ_apply]

end compactlySupportedForms

namespace compactlySupportedDeRhamCohomology

open compactlySupportedClosedForms

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The Poincaré pairing is continuous on `H¹_c(M)`.** On an oriented boundaryless manifold of
dimension `k + 1`, the Poincaré pairing `[ψ] ↦ ∫_M β ∧ ψ` with the class `x = [β]` of a closed
`k`-form is continuous for the quotient topology on `H¹_c(M)`. -/
theorem continuous_poincarePairing (o : Manifold.Orientation I M (Fin (k + 1)))
    (x : deRhamCohomology I M k) :
    letI := quotientTopology I M
    Continuous (poincarePairing I M o x) := by
  let := testTopology I M
  let := quotientTopology I M
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective (I := I) (M := M) k x
  rw [continuous_iff_continuous_comp_mk]
  refine ((compactlySupportedForms.continuous_integralTopForm_wedge_cotangentTestEquiv_symm o
    β.val).comp isInducing_toCotangentTest.continuous).congr fun φ ↦ ?_
  simp only [Function.comp_apply, poincarePairing_mk, coe_cotangentTestEquiv_symm_toCotangentTest]

/-- **Every linear functional on `H¹_c(M)` is continuous.** On an oriented boundaryless Hausdorff
σ-compact manifold, every real linear functional on the first compactly supported de Rham
cohomology is continuous for the quotient topology: by Poincaré duality it is the pairing with a
de Rham class. -/
theorem continuous_linearMap (o : Manifold.Orientation I M (Fin (k + 1)))
    (f : compactlySupportedDeRhamCohomology I M 1 →ₗ[ℝ] ℝ) :
    letI := quotientTopology I M
    Continuous f := by
  obtain ⟨x, rfl⟩ := (bijective_poincarePairing (k := k) (l := 1) o).2 f
  exact continuous_poincarePairing o x

/-- **Continuous functionals separate the points of `H¹_c(M)`.** On an oriented boundaryless
Hausdorff σ-compact manifold, the continuous linear functionals on the first compactly supported
de Rham cohomology, with its quotient topology, separate points: every linear functional is
continuous. -/
theorem separatingDual_quotientTopology (o : Manifold.Orientation I M (Fin (k + 1))) :
    letI := quotientTopology I M
    SeparatingDual ℝ (compactlySupportedDeRhamCohomology I M 1) := by
  let := quotientTopology I M
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hx
  exact ⟨⟨f, continuous_linearMap o f⟩, hf⟩

/-- **`H¹_c(M)` is Hausdorff.** On an oriented boundaryless Hausdorff σ-compact manifold, the
quotient topology on the first compactly supported de Rham cohomology is Hausdorff, since its
continuous linear functionals separate points. -/
theorem t2Space_quotientTopology (o : Manifold.Orientation I M (Fin (k + 1))) :
    letI := quotientTopology I M
    T2Space (compactlySupportedDeRhamCohomology I M 1) := by
  let := quotientTopology I M
  have := separatingDual_quotientTopology o
  exact SeparatingDual.t2Space (R := ℝ)

/-- **The differentials `d C_c^∞(M)` are closed.** On an oriented boundaryless Hausdorff σ-compact
manifold, the compactly supported closed one-forms whose class in `H¹_c(M)` vanishes, that is the
differentials of compactly supported functions, form a closed subspace for the test topology. -/
theorem isClosed_ker_mk (o : Manifold.Orientation I M (Fin (k + 1))) :
    letI := testTopology I M
    IsClosed (LinearMap.ker (mk I (M := M) 1) : Set (compactlySupportedClosedForms I M 1)) := by
  let := testTopology I M
  let := quotientTopology I M
  have := t2Space_quotientTopology o
  exact isClosed_singleton.preimage continuous_mk

end compactlySupportedDeRhamCohomology

end TauCeti

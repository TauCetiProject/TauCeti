/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Basic
public import TauCeti.Topology.MappingTorus.Section
public import TauCeti.Topology.VectorBundle.Complex.FreeLoop

/-!
# The Chern transgression of loops of seamed paths

Let `φ` be a diffeomorphism of a σ-compact manifold `M` preserving a nondegenerate two-form `σ`,
and let `Y_φ = (ℝ × M) / ((t + 1, x) ∼ (t, φ x))` be its smooth mapping torus, with vertical tangent
bundle `V = ker dp` and fiber form `σ_v`. A `φ⁻¹`-seamed path `γ`, a path with
`γ 1 = φ⁻¹ (γ 0)` (`TauCeti.SeamedPath`), is a section `t ↦ [t, γ t]` of the projection
`Y_φ → ℝ / ℤ`, and so a free loop of `Y_φ` (`TauCeti.SmoothMappingTorus.seamedPathLoop`). A loop
`s ↦ γ_s` of seamed paths therefore sweeps out the torus `(t, s) ↦ [t, γ_s t]` in `Y_φ`, oriented
by `dt ∧ ds`, whose class in `H₂(Y_φ; ℤ)` is its torus class (`TauCeti.SeamedPath.torusClassHom`).

The **Chern transgression** of loops of seamed paths
(`TauCeti.SmoothMappingTorus.chernTransgression`) is the homomorphism `π₁(SeamedPath φ⁻¹, γ) → ℤ`
sending a loop of seamed paths to the first Chern number of `(V, σ_v)` on the torus it sweeps out,
the vertical Chern number of `TauCeti.SmoothMappingTorus.verticalTorusChernNumber`
(`TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk`). It is the Chern transgression of loops
of free loops of `Y_φ` (`TauCeti.freeLoopClutchingNumberHom`), for `V` with a complex structure
compatible with `σ_v`, read on loops of seamed paths through their free loops; any complex structure
on `V` tamed by `σ_v` gives the same homomorphism
(`TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk_eq_torusClutchingNumber`). The loops of
seamed paths sweep out tori in `Y_φ`, not spheres or tori in `M`.

In the Floer theory of the symplectomorphism `φ⁻¹`, the Chern transgression and the area
transgression `TauCeti.SmoothMappingTorus.areaTransgression` are the two periods of loops of seamed
paths, which the reference cylinders of the Floer complex are taken modulo.

## Main definitions

* `TauCeti.SmoothMappingTorus.seamedPathLoop φ`: the free loop of `Y_φ` traced by a seamed path.
* `TauCeti.SmoothMappingTorus.chernTransgression hσ h G γ`: the Chern transgression
  `π₁(SeamedPath φ⁻¹, γ) → ℤ`.

## Main results

* `TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk`: the Chern transgression of a loop of
  seamed paths is the vertical Chern number of the torus it sweeps out.
* `TauCeti.SmoothMappingTorus.chernTransgression_ofMul_mk_eq_torusClutchingNumber`: it is the
  torus clutching number of `V` for every complex structure tamed by `σ_v`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* S. Dostoglou and D. A. Salamon, *Self-dual instantons and holomorphic curves*, Ann. of Math. 139
  (1994), 581–640.
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable (φ : M ≃ₘ⟮I, I⟯ M) in
/-- The free loop `exp (2πit) ↦ [t, γ t]` of the smooth mapping torus `Y_φ` traced by a
`φ⁻¹`-seamed path `γ`: its section `TauCeti.SeamedPath.sectionLoop` in the topological mapping
torus of `φ⁻¹`, read in `Y_φ` through `TauCeti.SmoothMappingTorus.homeomorphMappingTorus`. -/
def seamedPathLoop : C(SeamedPath φ.toHomeomorph.symm, C(Circle, SmoothMappingTorus φ)) :=
  ContinuousMap.comp ⟨fun g ↦ (homeomorphMappingTorus φ).symm.toContinuousMap.comp g,
    ContinuousMap.continuous_postcomp _⟩ (SeamedPath.sectionLoop φ.toHomeomorph.symm)

/-- The free loop of a seamed path is its section in the topological mapping torus, read in the
smooth mapping torus. -/
theorem seamedPathLoop_apply (φ : M ≃ₘ⟮I, I⟯ M) (γ : SeamedPath φ.toHomeomorph.symm)
    (z : Circle) :
    seamedPathLoop φ γ z = (homeomorphMappingTorus φ).symm (SeamedPath.sectionLoop _ γ z) :=
  (rfl)

/-- The free loop of a seamed path `γ` passes through `[t, γ t]` at `exp (2πit)`. -/
theorem seamedPathLoop_unitToCircle (φ : M ≃ₘ⟮I, I⟯ M) (γ : SeamedPath φ.toHomeomorph.symm)
    (t : unitInterval) : seamedPathLoop φ γ (unitToCircle t) = mk φ t (γ.val t) := by
  rw [seamedPathLoop_apply, SeamedPath.sectionLoop_unitToCircle, homeomorphMappingTorus_symm_mk]

section Chern

variable [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [FiniteDimensional ℝ E]
  [SigmaCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
  (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]

/-- **The Chern transgression of loops of seamed paths**: the homomorphism
`π₁(SeamedPath φ⁻¹, γ) → ℤ` sending a loop `s ↦ γ_s` of `φ⁻¹`-seamed paths at `γ` to the first
Chern number of the vertical tangent bundle `(V, σ_v)` of the mapping torus `Y_φ` on the torus
`(t, s) ↦ [t, γ_s t]` it sweeps out. It is the Chern transgression
`TauCeti.freeLoopClutchingNumberHom` of `V`, with a complex structure compatible with `σ_v` and
model fibre `G`, on the loops of free loops `s ↦ seamedPathLoop φ γ_s`. -/
def chernTransgression (γ : SeamedPath φ.toHomeomorph.symm) :
    Additive (HomotopyGroup (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) →+ ℤ :=
  letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  (freeLoopClutchingNumberHom G (SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff
      (fiberForm φ σ hσ) (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
      (nondegenerate_restrict_bilinFormAt_fiberForm h)).choose.Fiber
    (seamedPathLoop φ γ)).comp (HomotopyGroup.mapHom (seamedPathLoop φ) rfl).toAdditive

/-- **The Chern transgression is that of every tame structure.** The Chern transgression of a loop
`p` of seamed paths is the torus clutching number of `J.Fiber` on the torus that `p` sweeps out in
`Y_φ`, for every continuous complex structure `J` on `V = ker dp` tamed by the fiber form on every
fibre, with any complex model fibre `G'`. -/
theorem chernTransgression_ofMul_mk_eq_torusClutchingNumber (G' : Type*) [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker),
      (∀ y, (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) y _
        (nondegenerate_restrict_bilinFormAt_fiberForm h y)).Tames (J.almostComplexStructureAt y)) →
        chernTransgression hσ h G γ (Additive.ofMul ⟦p⟧) =
          torusClutchingNumber G' J.Fiber (freeLoopTorusCube
            (GenLoop.map (seamedPathLoop φ) rfl p :
          SingularCube C(Circle, SmoothMappingTorus φ) 1)) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  intro J hJ
  set q := GenLoop.map (seamedPathLoop φ) rfl p
  have hR := freeLoopTorusCube_right_eq_left q
  have hT (s : unitInterval) :=
    (freeLoopTorusCube_top q s).trans (freeLoopTorusCube_bottom q s).symm
  -- Both sides are the vertical Chern number of the swept torus: on the left for the compatible
  -- structure chosen in `chernTransgression`, on the right for `J`.
  obtain ⟨hJ₀, -⟩ := SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff
    (fiberForm φ σ hσ)
    (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
    (nondegenerate_restrict_bilinFormAt_fiberForm h) |>.choose_spec
  rw [torusClutchingNumber_eq_verticalTorusChernNumber hσ h G G' _ hR hT J hJ,
    ← torusClutchingNumber_eq_verticalTorusChernNumber hσ h G G _ hR hT _ fun y ↦ (hJ₀ y).tames]
  simp only [chernTransgression, AddMonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.toAdditive_apply_apply, HomotopyGroup.mapHom_apply]
  -- The class of `p` is carried to the class of its loop of free loops `q`.
  exact freeLoopClutchingNumberHom_ofMul_mk q

/-- **The Chern transgression of a loop of seamed paths is a vertical Chern number**: the vertical
Chern number of the torus `(t, s) ↦ [t, γ_s t]` that the loop `s ↦ γ_s` sweeps out in `Y_φ`. -/
theorem chernTransgression_ofMul_mk {γ : SeamedPath φ.toHomeomorph.symm}
    (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ) :
    chernTransgression hσ h G γ (Additive.ofMul ⟦p⟧) =
      verticalTorusChernNumber hσ h G (freeLoopTorusCube
        (GenLoop.map (seamedPathLoop φ) rfl p :
          SingularCube C(Circle, SmoothMappingTorus φ) 1)) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  obtain ⟨hJ₀, -⟩ := SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff
    (fiberForm φ σ hσ)
    (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
    (nondegenerate_restrict_bilinFormAt_fiberForm h) |>.choose_spec
  set q := GenLoop.map (seamedPathLoop φ) rfl p
  rw [chernTransgression_ofMul_mk_eq_torusClutchingNumber hσ h G G p _ fun y ↦ (hJ₀ y).tames]
  exact torusClutchingNumber_eq_verticalTorusChernNumber hσ h G G _
    (freeLoopTorusCube_right_eq_left q)
    (fun s ↦ (freeLoopTorusCube_top q s).trans (freeLoopTorusCube_bottom q s).symm) _
    fun y ↦ (hJ₀ y).tames

end Chern

end TauCeti.SmoothMappingTorus

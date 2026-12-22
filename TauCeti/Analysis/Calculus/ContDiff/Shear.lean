/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear

/-!
# Shear charts of a normed space

Given a linear homeomorphism `A : V × W ≃L[𝕜] Y` and a map `g : V → W` which is `C^m` on an open
set, the shear `(u, w) ↦ (u, w - g u)` of the graph of `g` is a partial homeomorphism of `Y`,
`C^m` with `C^m` inverse, once read through `A`.

## Main declarations

* `ContinuousLinearEquiv.exists_contDiffOn_shear`: the existence of such a shear chart, with its
  explicit formula and source.
* `ContDiffOn.exists_contDiffOn_graphShear`: the shear `z ↦ (z.1, z.2 - g z.1)` of `V × W` itself,
  moving the graph of `g` to the zero section.
* `HasFDerivAt.shear`: the nonlinear shear `(a, v) ↦ (a + α v, v)` has as derivative the linear
  shear `ContinuousLinearMap.shearEquiv` along the derivative of `α`.
-/

public section

open scoped ContDiff

namespace ContinuousLinearEquiv

variable {𝕜 V W Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {m : ℕ∞ω}

/-- **A shear chart of a normed space**: given a linear homeomorphism `A : V × W ≃ Y`, a basepoint
`c₀` and a map `g : V → W` which is `C^m` on an open set `U`, there is a partial homeomorphism of
`Y`, `C^m` with `C^m` inverse, which sends `x` to `A (u, w - g u)`, where `(u, w) = A⁻¹ (x - c₀)`,
and whose source is the set of points with `u ∈ U`. -/
theorem exists_contDiffOn_shear (A : (V × W) ≃L[𝕜] Y) (c₀ : Y) {U : Set V}
    (hU : IsOpen U) {g : V → W} (hg : ContDiffOn 𝕜 m g U) :
    ∃ Ψ : OpenPartialHomeomorph Y Y, ContDiffOn 𝕜 m Ψ Ψ.source ∧ ContDiffOn 𝕜 m Ψ.symm Ψ.target ∧
      (∀ x, x ∈ Ψ.source ↔ (A.symm (x - c₀)).1 ∈ U) ∧
      ∀ x, Ψ x = A ((A.symm (x - c₀)).1, (A.symm (x - c₀)).2 - g (A.symm (x - c₀)).1) := by
  have hminus : ContDiffOn 𝕜 m (fun p : V × W ↦ (p.1, p.2 - g p.1)) (Prod.fst ⁻¹' U) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub
      (hg.comp contDiffOn_fst (fun _ hp ↦ hp)))
  have hplus : ContDiffOn 𝕜 m (fun p : V × W ↦ (p.1, p.2 + g p.1)) (Prod.fst ⁻¹' U) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add
      (hg.comp contDiffOn_fst (fun _ hp ↦ hp)))
  -- Subtract the smooth graph in the transverse coordinate.
  let shear : OpenPartialHomeomorph (V × W) (V × W) :=
    { toFun := fun p ↦ (p.1, p.2 - g p.1)
      invFun := fun p ↦ (p.1, p.2 + g p.1)
      source := Prod.fst ⁻¹' U
      target := Prod.fst ⁻¹' U
      map_source' := fun _ hp ↦ hp
      map_target' := fun _ hp ↦ hp
      left_inv' := fun p _ ↦ by simp
      right_inv' := fun p _ ↦ by simp
      open_source := hU.preimage continuous_fst
      open_target := hU.preimage continuous_fst
      continuousOn_toFun := hminus.continuousOn
      continuousOn_invFun := hplus.continuousOn }
  let affine := (Homeomorph.addRight (-c₀)).trans A.symm.toHomeomorph
  let Ψ := (affine.toOpenPartialHomeomorph.trans shear).transHomeomorph A.toHomeomorph
  have hΨ_apply (x : Y) : Ψ x =
      A ((A.symm (x - c₀)).1, (A.symm (x - c₀)).2 - g (A.symm (x - c₀)).1) := by
    simp [Ψ, affine, shear, ← sub_eq_add_neg]
  have hΨ_symm_apply (y : Y) : Ψ.symm y =
      A ((A.symm y).1, (A.symm y).2 + g (A.symm y).1) + c₀ := by
    simp [Ψ, affine, shear, Homeomorph.addRight_symm]
  have hΨ_source (x : Y) : x ∈ Ψ.source ↔ (A.symm (x - c₀)).1 ∈ U := by
    simp [Ψ, affine, shear, ← sub_eq_add_neg]
  have hΨ_target (y : Y) : y ∈ Ψ.target ↔ (A.symm y).1 ∈ U := by
    simp [Ψ, affine, shear]
  refine ⟨Ψ, ?_, ?_, hΨ_source, hΨ_apply⟩
  · refine (A.contDiff.comp_contDiffOn
      (hminus.comp (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
        fun x hx ↦ (hΨ_source x).1 hx)).congr fun x _ ↦ hΨ_apply x
  · refine ((A.contDiff.comp_contDiffOn
      (hplus.comp A.symm.contDiff.contDiffOn fun y hy ↦ (hΨ_target y).1 hy)).add
        contDiffOn_const).congr fun y _ ↦ hΨ_symm_apply y

end ContinuousLinearEquiv

namespace ContDiffOn

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] {m : ℕ∞ω}

/-- **The graph shear**: if `g : V → W` is `C^m` on an open set `U`, the shear
`z ↦ (z.1, z.2 - g z.1)` of `V × W` is a partial homeomorphism, `C^m` with `C^m` inverse, whose
source is the set of points over `U`. It moves the graph of `g` over `U` to the zero section. -/
theorem exists_contDiffOn_graphShear {U : Set V} {g : V → W} (hg : ContDiffOn 𝕜 m g U)
    (hU : IsOpen U) :
    ∃ Ψ : OpenPartialHomeomorph (V × W) (V × W), ContDiffOn 𝕜 m Ψ Ψ.source ∧
      ContDiffOn 𝕜 m Ψ.symm Ψ.target ∧ (∀ z, z ∈ Ψ.source ↔ z.1 ∈ U) ∧
      ∀ z, Ψ z = (z.1, z.2 - g z.1) := by
  obtain ⟨Ψ, hΨ, hΨinv, hsrc, happly⟩ :=
    (ContinuousLinearEquiv.refl 𝕜 (V × W)).exists_contDiffOn_shear 0 hU hg
  exact ⟨Ψ, hΨ, hΨinv, fun z ↦ by simpa using hsrc z, fun z ↦ by simpa using happly z⟩

end ContDiffOn

namespace HasFDerivAt

variable {𝕜 P Q : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- **The derivative of a shear.** If `α : Q → P` has derivative `L` at `p.2`, the nonlinear
shear `(a, v) ↦ (a + α v, v)` of `P × Q` has the linear shear along `L` as derivative at `p`. -/
theorem shear {α : Q → P} {L : Q →L[𝕜] P} {p : P × Q} (hα : HasFDerivAt α L p.2) :
    HasFDerivAt (fun p : P × Q ↦ (p.1 + α p.2, p.2)) (L.shearEquiv : P × Q →L[𝕜] P × Q) p :=
  ((hasFDerivAt_fst.add (hα.comp p hasFDerivAt_snd)).prodMk hasFDerivAt_snd).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

end HasFDerivAt

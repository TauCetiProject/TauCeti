/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.RegularFiber

import TauCeti.Topology.Connected.Level.Set

/-!
# The flow action on a compact component of a level

Let `σ` be a symplectic form on a boundaryless Hausdorff manifold `M`, and let
`F : M → (ι → ℝ)` be a smooth family of pairwise Poisson-commuting functions, with the conventions
`ι_{X_f} σ = -df` and `{f, g} = σ(X_f, X_g) = dg(X_f)`. The Hamiltonian vector fields `X_{Fᵢ}`
need not be complete on `M`. Let `L` be the connected component of a point `x` in its level
`F⁻¹(F x)`, and suppose that `L` is compact. Then every `X_{Fᵢ}` is complete along `L`
(`IsNondegenerate.mem_flowDomain_and_flowOf_mem_connectedComponentIn_of_isCompact`),
and this file shows that the restricted flows form an action of `ι → ℝ` on `L` itself, with the
properties of the Liouville–Arnold theorem.

The vector `v : ι → ℝ` moves a point `y` of `L` by the time-one map of the maximal flow of the
Hamiltonian vector field of `v ⬝ᵥ F = ∑ i, vᵢ Fᵢ`
(`TauCeti.SmoothTwoForm.IsSymplectic.componentFlowAction`); the vector `t eᵢ` moves it along the
flow of `Fᵢ` for time `t` (`TauCeti.SmoothTwoForm.IsSymplectic.coe_componentFlowAction_single`).
This needs no choice: on any open neighbourhood `W` of `L` on which the restricted Hamiltonian
vector fields are complete, such as the one supplied by
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField`,
it is the restriction to `L` of the Hamiltonian flow action of the restricted family
(`IsSymplectic.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback`),
and when the vector fields are complete on `M` it is the restriction of the Hamiltonian flow action
of `F`. The statements about the action are read off from those on such a neighbourhood.

The action is jointly continuous. On a manifold of dimension `2 · |ι|`, when every point of `L`
is a regular point of `F` (other components of the level need not be regular), the action is
transitive, the stabilizer `Λ` of a point of `L` does not depend on the point and is a discrete
full lattice of rank `|ι|`, and the orbit map `[v] ↦ v • y` descends to a Lagrangian embedding of
the torus `(ι → ℝ) / Λ` with range `L`. It is therefore a diffeomorphism of `(ι → ℝ) / Λ` onto
`L`, with its structure of an open submanifold of the regular fibre over `F x` of the restriction
of `F` to an open set of regular points containing `L` (`TauCeti.regularFiberComponent`). Taking
`Λ` to be this stabilizer gives the existential forms of these statements: `L` is the range of a
Lagrangian embedding of a torus `(ι → ℝ) / Λ` for some discrete full lattice `Λ`
(`IsSymplectic.exists_isLagrangianEmbedding_of_isCompact`), and is diffeomorphic to such a torus
(`IsSymplectic.exists_diffeomorph_regularFiberComponent_of_isCompact`).

## Main definitions

In the namespace `TauCeti.SmoothTwoForm.IsSymplectic`:

* `componentFlowAction`: the action of `ι → ℝ` on a compact component of a level by the
  restricted Hamiltonian flows, with `componentFlowAddAction` the same action as an additive
  action.
* `componentFlowStabilizer`: the stabilizer of a point of the component, its period lattice.
* `ofQuotientComponentFlowStabilizer`: the orbit map, descended to the quotient by the stabilizer.
* `quotientComponentFlowStabilizerDiffeomorph`: the diffeomorphism `(ι → ℝ) / Λ ≃ L` of a compact
  regular component.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsSymplectic`:

* `coe_componentFlowAction_single`: the vector `t eᵢ` acts by the flow of `Fᵢ` for time `t`.
* `coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback`: the action is the restriction
  of the flow action on any neighbourhood of the component where the restricted flows are complete.
* `continuous_componentFlowAction_uncurry`: the action is jointly continuous.
* `exists_componentFlowAction_eq`: the action is transitive on a regular component.
* `componentFlowStabilizer_eq_componentFlowStabilizer`: all points of a regular component have the
  same stabilizer.
* `isZLattice_componentFlowStabilizer`, `finrank_componentFlowStabilizer`: the stabilizer is a full
  lattice of rank `|ι|`.
* `isLagrangianEmbedding_ofQuotientComponentFlowStabilizer`,
  `range_ofQuotientComponentFlowStabilizer`: the descended orbit map is a Lagrangian embedding,
  with range the component.
* `exists_isLagrangianEmbedding_of_isCompact`: a compact regular component is the range of a
  Lagrangian embedding of a torus `(ι → ℝ) / Λ` for a discrete full lattice `Λ`.
* `exists_diffeomorph_regularFiberComponent_of_isCompact`: a compact regular component is
  diffeomorphic to a torus `(ι → ℝ) / Λ` for a discrete full lattice `Λ`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.4.
-/

public section

noncomputable section

open Function Set Module TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type*} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0) {x : M}
  (hK : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x))

include hσ in
/-- On an open set `W` containing the connected component `L` of `x` in its level, on which the
restricted Hamiltonian vector fields are complete, the flow action of the restricted family keeps
the points of `L` in `L`. -/
private theorem coe_hamiltonianFlowAction_mpullback_mem_connectedComponentIn
    {W : Opens M} (hF' : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ))
    (hcomm' : ∀ i j x, poissonBracket (SmoothForm.mpullback (Subtype.val : W → M)
      contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i) ((F ∘ Subtype.val) · j) x = 0)
    (hc' : ∀ i, IsCompleteVectorField (hamiltonianVectorField (SmoothForm.mpullback
      (Subtype.val : W → M) contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i)))
    (v : ι → ℝ) {y : M} (hy : y ∈ connectedComponentIn (F ⁻¹' {F x}) x) (hyW : y ∈ W) :
    (((hσ.mpullback_subtype_val W).hamiltonianFlowAction hF' hcomm' hc' v).toMul ⟨y, hyW⟩ : M) ∈
      connectedComponentIn (F ⁻¹' {F x}) x := by
  -- The point lies in the component of `y` in its level in `W`; the inclusion of `W` carries that
  -- component into the component of `y` in its level in `M`, which is `L`.
  have h := (hσ.mpullback_subtype_val W).hamiltonianFlowAction_apply_mem_connectedComponentIn hF'
    hcomm' hc' ⟨y, hyW⟩ v
  rw [← connectedComponentIn_preimage_singleton_eq hy]
  refine connectedComponentIn_mono _ ?_
    (continuous_subtypeVal.continuousOn.image_connectedComponentIn_subset (mem_preimage.2 rfl)
      (mem_image_of_mem _ h))
  rintro _ ⟨z, hz, rfl⟩
  exact hz

include hσ hF hcomm hK

/-- The Hamiltonian flow of a linear combination `v ⬝ᵥ F` of Poisson-commuting functions keeps a
compact component of a level in itself. -/
private theorem flowOf_hamiltonianVectorField_dotProduct_mem_connectedComponentIn (v : ι → ℝ)
    (t : ℝ) {y : M} (hy : y ∈ connectedComponentIn (F ⁻¹' {F x}) x) :
    flowOf (σ.hamiltonianVectorField fun z ↦ v ⬝ᵥ F z) t y ∈
      connectedComponentIn (F ⁻¹' {F x}) x := by
  obtain ⟨W, hLW, -, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField
      (hF.of_le (by simp)) hcomm hK
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  rw [hσ.flowOf_hamiltonianVectorField_dotProduct_eq_coe_mpullback_subtype_val hF hFW hcommW hcW v t
    ⟨y, hLW hy⟩]
  exact hσ.coe_hamiltonianFlowAction_mpullback_mem_connectedComponentIn hFW hcommW hcW _ hy _

/-! ### The action on a compact component -/

/-- **The flow action on a compact component of a level.** Let the connected component `L` of `x`
in its level `F⁻¹(F x)` be compact. The vector `v : ι → ℝ` moves a point `y` of `L` by the time-one
map of the maximal flow of the Hamiltonian vector field of `v ⬝ᵥ F = ∑ i, vᵢ Fᵢ`, which is defined
along `L` and keeps `L` in itself; the vector `t eᵢ` moves `y` along the flow of `Fᵢ` for time `t`
(`coe_componentFlowAction_single`). No completeness of the Hamiltonian vector fields on `M` is
needed. -/
def componentFlowAction (v : ι → ℝ) (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    connectedComponentIn (F ⁻¹' {F x}) x :=
  ⟨flowOf (σ.hamiltonianVectorField fun z ↦ v ⬝ᵥ F z) 1 y,
    hσ.flowOf_hamiltonianVectorField_dotProduct_mem_connectedComponentIn hF hcomm hK v 1 y.property⟩

/-- The vector `v` moves a point of the component by the time-one map of the flow of `v ⬝ᵥ F`. -/
@[simp]
theorem coe_componentFlowAction (v : ι → ℝ) (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    (hσ.componentFlowAction hF hcomm hK v y : M) =
      flowOf (σ.hamiltonianVectorField fun z ↦ v ⬝ᵥ F z) 1 y :=
  (rfl)

/-- **The flow action on a compact component is the restricted flow action.** On an open set `W`
containing the compact component `L` of `x` in its level, on which the restrictions of the `Fᵢ`
have complete Hamiltonian vector fields for the restriction of `σ`, each `v : ι → ℝ` moves a point
of `L` as the flow action of the restricted family on `W` moves it. -/
theorem coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback {W : Opens M}
    (hLW : connectedComponentIn (F ⁻¹' {F x}) x ⊆ W)
    (hF' : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ))
    (hcomm' : ∀ i j x, poissonBracket (SmoothForm.mpullback (Subtype.val : W → M)
      contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i) ((F ∘ Subtype.val) · j) x = 0)
    (hc' : ∀ i, IsCompleteVectorField (hamiltonianVectorField (SmoothForm.mpullback
      (Subtype.val : W → M) contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i)))
    (v : ι → ℝ) (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    (hσ.componentFlowAction hF hcomm hK v y : M) =
      (((hσ.mpullback_subtype_val W).hamiltonianFlowAction hF' hcomm' hc' v).toMul
        ⟨y, hLW y.property⟩ : M) := by
  rw [coe_componentFlowAction,
    hσ.flowOf_hamiltonianVectorField_dotProduct_eq_coe_mpullback_subtype_val hF hF' hcomm' hc' v 1
      ⟨y, hLW y.property⟩, one_smul]

/-- **For complete vector fields, the flow action on a compact component is the restriction of
the Hamiltonian flow action.** -/
theorem coe_componentFlowAction_eq_hamiltonianFlowAction
    (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i))) (v : ι → ℝ)
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    (hσ.componentFlowAction hF hcomm hK v y : M) = (hσ.hamiltonianFlowAction hF hcomm hc v).toMul y
    := by
  rw [coe_componentFlowAction, hσ.flowOf_hamiltonianVectorField_dotProduct hF hcomm hc, one_smul]

/-- The vector `t • v` moves a point of the component along the flow of `v ⬝ᵥ F` for time `t`. -/
theorem coe_componentFlowAction_smul (v : ι → ℝ) (t : ℝ)
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    (hσ.componentFlowAction hF hcomm hK (t • v) y : M) =
      flowOf (σ.hamiltonianVectorField fun z ↦ v ⬝ᵥ F z) t y := by
  obtain ⟨W, hLW, -, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField
      (hF.of_le (by simp)) hcomm hK
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  rw [hσ.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback hF hcomm hK hLW hFW hcommW
    hcW]
  exact (hσ.flowOf_hamiltonianVectorField_dotProduct_eq_coe_mpullback_subtype_val hF hFW hcommW hcW
    v t ⟨y, hLW y.property⟩).symm

/-- **The action on a compact component restricts to the flows on the coordinate axes.** The
vector `t eᵢ` moves a point of the component along the maximal flow of `Fᵢ` for time `t`. -/
theorem coe_componentFlowAction_single [DecidableEq ι] (i : ι) (t : ℝ)
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    (hσ.componentFlowAction hF hcomm hK (Pi.single i t) y : M) =
      flowOf (σ.hamiltonianVectorField (F · i)) t y := by
  rw [show Pi.single i t = t • Pi.single i (1 : ℝ) by rw [← Pi.single_smul', smul_eq_mul, mul_one],
    coe_componentFlowAction_smul]
  simp only [single_one_dotProduct]

/-- The zero vector acts on the component as the identity. -/
@[simp]
theorem componentFlowAction_zero (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    hσ.componentFlowAction hF hcomm hK 0 y = y := by
  obtain ⟨W, hLW, -, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField
      (hF.of_le (by simp)) hcomm hK
  refine Subtype.ext ?_
  rw [hσ.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback hF hcomm hK hLW
    (hF.comp contMDiff_subtypeVal) hcommW hcW, hamiltonianFlowAction_zero_apply]

/-- The action of `v + w` on the component is the action of `v` after that of `w`. -/
theorem componentFlowAction_add (v w : ι → ℝ) (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    hσ.componentFlowAction hF hcomm hK (v + w) y =
      hσ.componentFlowAction hF hcomm hK v (hσ.componentFlowAction hF hcomm hK w y) := by
  obtain ⟨W, hLW, -, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField
      (hF.of_le (by simp)) hcomm hK
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  have h (u : ι → ℝ) (z : connectedComponentIn (F ⁻¹' {F x}) x) :=
    hσ.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback hF hcomm hK hLW hFW hcommW
      hcW u z
  -- The point `w • y` of `W` is the action of `w` on `y` in `W`.
  have hw : (⟨hσ.componentFlowAction hF hcomm hK w y,
      hLW (hσ.componentFlowAction hF hcomm hK w y).property⟩ : W) =
        ((hσ.mpullback_subtype_val W).hamiltonianFlowAction hFW hcommW hcW w).toMul
          ⟨y, hLW y.property⟩ :=
    Subtype.ext (h w y)
  refine Subtype.ext ?_
  rw [h, h, hw, hamiltonianFlowAction_add_apply]

/-- **The flow action on a compact component as an additive action.** The vector `v : ι → ℝ`
acts on a point `y` of the compact component by `v +ᵥ y = componentFlowAction v y`. It depends
on the hypotheses on `σ` and `F`, so it is not an instance; it makes Mathlib's orbit and
stabilizer API available for this action. -/
abbrev componentFlowAddAction : AddAction (ι → ℝ) (connectedComponentIn (F ⁻¹' {F x}) x) where
  vadd := hσ.componentFlowAction hF hcomm hK
  zero_vadd := hσ.componentFlowAction_zero hF hcomm hK
  add_vadd := hσ.componentFlowAction_add hF hcomm hK

/-- **The flow action on a compact component is jointly continuous.** -/
theorem continuous_componentFlowAction_uncurry :
    Continuous fun p : (ι → ℝ) × connectedComponentIn (F ⁻¹' {F x}) x ↦
      hσ.componentFlowAction hF hcomm hK p.1 p.2 := by
  obtain ⟨W, hLW, -, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField
      (hF.of_le (by simp)) hcomm hK
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  -- Read in `M`, the action is the jointly smooth flow action on `W`, applied to `(v, y)`.
  have hW := ((hσ.mpullback_subtype_val W).contMDiff_hamiltonianFlowAction_uncurry hFW hcommW
    hcW).continuous
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  have heq : (fun p : (ι → ℝ) × connectedComponentIn (F ⁻¹' {F x}) x ↦
      ((hσ.componentFlowAction hF hcomm hK p.1 p.2 : connectedComponentIn (F ⁻¹' {F x}) x) :
        M)) = fun p ↦
        (((hσ.mpullback_subtype_val W).hamiltonianFlowAction hFW hcommW hcW p.1).toMul
          ⟨p.2, hLW p.2.property⟩ : M) :=
    funext fun p ↦ hσ.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback hF hcomm hK
      hLW hFW hcommW hcW p.1 p.2
  rw [comp_def, heq]
  exact continuous_subtypeVal.comp (hW.comp (continuous_fst.prodMk
    ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))

omit [I.Boundaryless] in
/-- A compact regular component of a level has an open neighbourhood `W` on which the restricted
Hamiltonian vector fields are complete, such that, for any base point `y` of the component, the
component of `y` in its level in `W` is compact, consists of regular points of the restriction of
`F` and is carried by the inclusion of `W` onto the component in `M`. -/
private theorem exists_opens_isCompact_connectedComponentIn_of_mem
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    ∃ (W : Opens M) (hLW : connectedComponentIn (F ⁻¹' {F x}) x ⊆ W),
      IsCompact (connectedComponentIn ((fun z : W ↦ F z) ⁻¹' {F y}) ⟨y, hLW y.property⟩) ∧
      (∀ z ∈ connectedComponentIn ((fun z : W ↦ F z) ⁻¹' {F y}) ⟨y, hLW y.property⟩,
        IsRegularPoint I 𝓘(ℝ, ι → ℝ) (fun z : W ↦ F z) z) ∧
      ((↑) : W → M) '' connectedComponentIn ((fun z : W ↦ F z) ⁻¹' {F y}) ⟨y, hLW y.property⟩ =
        connectedComponentIn (F ⁻¹' {F x}) x ∧
      (∀ i j z, SmoothTwoForm.poissonBracket
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ)
        (fun z : W ↦ F z i) (fun z : W ↦ F z j) z = 0) ∧
      ∀ i, IsCompleteVectorField (SmoothTwoForm.hamiltonianVectorField
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ) fun z : W ↦ F z i) := by
  have hLy := connectedComponentIn_preimage_singleton_eq y.property
  obtain ⟨W, hyW, himage, hKW, hregW, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompact_connectedComponentIn_isCompleteVectorField
      (hF.of_le (by simp)) hcomm (x := y) (by rw [hLy]; exact hreg) (by rwa [hLy])
  rw [hLy] at himage
  have hLW : connectedComponentIn (F ⁻¹' {F x}) x ⊆ W := by
    rw [← himage]
    rintro _ ⟨w, -, rfl⟩
    exact w.property
  exact ⟨W, hLW, hKW, hregW, himage, hcommW, hcW⟩

/-- **The flow action is transitive on a compact regular component.** On a manifold of dimension
`2 · |ι|`, if the compact component `L` of `x` in its level consists of regular points of `F`, any
point of `L` is moved to any other by some `v : ι → ℝ`. -/
theorem exists_componentFlowAction_eq (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (y z : connectedComponentIn (F ⁻¹' {F x}) x) :
    ∃ v, hσ.componentFlowAction hF hcomm hK v y = z := by
  -- On a neighbourhood `W` of `L` with complete flows, the point `z` lies in the component of `y`
  -- in its level in `W`, on which the flow action of the restricted family is transitive.
  obtain ⟨W, hLW, -, hregW, himage, hcommW, hcW⟩ :=
    hσ.exists_opens_isCompact_connectedComponentIn_of_mem hF hcomm hK hreg y
  have hz : (z : M) ∈ ((↑) : W → M) ''
      connectedComponentIn ((fun z : W ↦ F z) ⁻¹' {F y}) ⟨y, hLW y.property⟩ := by
    rw [himage]
    exact z.property
  obtain ⟨z', hz', hz'z⟩ := hz
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  obtain ⟨v, hv⟩ := (hσ.mpullback_subtype_val W).exists_hamiltonianFlowAction_apply_eq hFW hcommW
    hcW hdim hregW hz'
  refine ⟨v, Subtype.ext ?_⟩
  rw [hσ.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback hF hcomm hK hLW hFW hcommW
    hcW, ← hz'z]
  exact congrArg Subtype.val hv

/-- The flow action on a compact regular component is pretransitive. -/
theorem isPretransitive_componentFlowAddAction (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    letI := hσ.componentFlowAddAction hF hcomm hK
    AddAction.IsPretransitive (ι → ℝ) (connectedComponentIn (F ⁻¹' {F x}) x) :=
  letI := hσ.componentFlowAddAction hF hcomm hK
  ⟨hσ.exists_componentFlowAction_eq hF hcomm hK hdim hreg⟩

/-! ### The stabilizer -/

/-- The **stabilizer** of a point `y` of a compact component of a level for the flow action on
the component: the subgroup of the vectors `v : ι → ℝ` with `v • y = y`. It is discrete when `y`
is a regular point of `F` (`discreteTopology_componentFlowStabilizer`). On a manifold of dimension
`2 · |ι|`, when the component is regular, it does not depend on `y`
(`componentFlowStabilizer_eq_componentFlowStabilizer`) and is a full lattice
(`isZLattice_componentFlowStabilizer`): the period lattice of the Liouville torus. -/
def componentFlowStabilizer (y : connectedComponentIn (F ⁻¹' {F x}) x) : AddSubgroup (ι → ℝ) :=
  letI := hσ.componentFlowAddAction hF hcomm hK
  AddAction.stabilizer (ι → ℝ) y

@[simp]
theorem mem_componentFlowStabilizer {y : connectedComponentIn (F ⁻¹' {F x}) x} {v : ι → ℝ} :
    v ∈ hσ.componentFlowStabilizer hF hcomm hK y ↔ hσ.componentFlowAction hF hcomm hK v y = y :=
  Iff.rfl

/-- **Stabilizers on a neighbourhood of the component.** On an open set `W` containing the compact
component of `x` in its level, on which the restricted Hamiltonian vector fields are complete, the
stabilizer of a point of the component for the flow action on the component is its stabilizer for
the flow action of the restricted family on `W`. -/
theorem componentFlowStabilizer_eq_hamiltonianFlowStabilizer_mpullback {W : Opens M}
    (hLW : connectedComponentIn (F ⁻¹' {F x}) x ⊆ W)
    (hF' : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ))
    (hcomm' : ∀ i j x, poissonBracket (SmoothForm.mpullback (Subtype.val : W → M)
      contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i) ((F ∘ Subtype.val) · j) x = 0)
    (hc' : ∀ i, IsCompleteVectorField (hamiltonianVectorField (SmoothForm.mpullback
      (Subtype.val : W → M) contMDiff_subtypeVal σ) ((F ∘ Subtype.val) · i)))
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    hσ.componentFlowStabilizer hF hcomm hK y =
      (hσ.mpullback_subtype_val W).hamiltonianFlowStabilizer hF' hcomm' hc'
        ⟨y, hLW y.property⟩ := by
  ext v
  rw [mem_componentFlowStabilizer, mem_hamiltonianFlowStabilizer, ← Subtype.val_injective.eq_iff,
    ← Subtype.val_injective.eq_iff,
    hσ.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback hF hcomm hK hLW hF' hcomm'
      hc']

/-- For complete Hamiltonian vector fields, the stabilizer of a point of a compact component for
the flow action on the component is its stabilizer for the Hamiltonian flow action of `F`. -/
theorem componentFlowStabilizer_eq_hamiltonianFlowStabilizer
    (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    hσ.componentFlowStabilizer hF hcomm hK y = hσ.hamiltonianFlowStabilizer hF hcomm hc y := by
  ext v
  rw [mem_componentFlowStabilizer, mem_hamiltonianFlowStabilizer, ← Subtype.val_injective.eq_iff,
    hσ.coe_componentFlowAction_eq_hamiltonianFlowAction hF hcomm hK hc]

/-- **Points of one orbit have the same stabilizer.** Since `ι → ℝ` is commutative, `v • y` and
`y` have the same stabilizer. This is Mathlib's `AddAction.stabilizer_vadd_eq_right` for the flow
action on the component. -/
@[simp]
theorem componentFlowStabilizer_componentFlowAction (v : ι → ℝ)
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    hσ.componentFlowStabilizer hF hcomm hK (hσ.componentFlowAction hF hcomm hK v y) =
      hσ.componentFlowStabilizer hF hcomm hK y :=
  letI := hσ.componentFlowAddAction hF hcomm hK
  AddAction.stabilizer_vadd_eq_right v y

/-- **The period lattice of a compact regular component does not depend on the point.** On a
manifold of dimension `2 · |ι|`, if the compact component of `x` in its level consists of regular
points of `F`, all its points have the same stabilizer. -/
theorem componentFlowStabilizer_eq_componentFlowStabilizer
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (y z : connectedComponentIn (F ⁻¹' {F x}) x) :
    hσ.componentFlowStabilizer hF hcomm hK y = hσ.componentFlowStabilizer hF hcomm hK z := by
  obtain ⟨v, rfl⟩ := hσ.exists_componentFlowAction_eq hF hcomm hK hdim hreg y z
  exact (hσ.componentFlowStabilizer_componentFlowAction hF hcomm hK v y).symm

/-- **The stabilizer of a regular point of a compact component is discrete.** -/
theorem discreteTopology_componentFlowStabilizer {y : connectedComponentIn (F ⁻¹' {F x}) x}
    (hy : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    DiscreteTopology (hσ.componentFlowStabilizer hF hcomm hK y) := by
  obtain ⟨W, hLW, -, hcommW, hcW⟩ :=
    hσ.isNondegenerate.exists_opens_isCompleteVectorField_hamiltonianVectorField
      (hF.of_le (by simp)) hcomm hK
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  rw [hσ.componentFlowStabilizer_eq_hamiltonianFlowStabilizer_mpullback hF hcomm hK hLW hFW hcommW
    hcW]
  exact (hσ.mpullback_subtype_val W).discreteTopology_hamiltonianFlowStabilizer hFW hcommW hcW
    (IsRegularPoint.comp (g := (Subtype.val : W → M)) hy (isRegularPoint_subtype_val _))

/-! ### The quotient by the stabilizer -/

/-- The orbit map `v ↦ v • y` of the flow action on a compact component, descended to the quotient
of `ι → ℝ` by translation by the stabilizer `Λ` of `y`. On a manifold of dimension `2 · |ι|`, when
the component consists of regular points of `F`, it is a Lagrangian embedding with range the
component (`isLagrangianEmbedding_ofQuotientComponentFlowStabilizer`,
`range_ofQuotientComponentFlowStabilizer`). -/
def ofQuotientComponentFlowStabilizer (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    AddAction.orbitRel.Quotient (hσ.componentFlowStabilizer hF hcomm hK y).toIntSubmodule
      (ι → ℝ) → M :=
  Quotient.lift (fun v ↦ (hσ.componentFlowAction hF hcomm hK v y : M)) fun v w hvw ↦ by
    have h : v - w ∈ hσ.componentFlowStabilizer hF hcomm hK y :=
      (Submodule.orbitRel_apply_iff_sub_mem _).1 hvw
    rw [← hσ.componentFlowStabilizer_componentFlowAction hF hcomm hK w y,
      mem_componentFlowStabilizer, ← componentFlowAction_add, sub_add_cancel] at h
    exact congrArg Subtype.val h

@[simp]
theorem ofQuotientComponentFlowStabilizer_mk (y : connectedComponentIn (F ⁻¹' {F x}) x)
    (v : ι → ℝ) :
    hσ.ofQuotientComponentFlowStabilizer hF hcomm hK y (Quotient.mk _ v) =
      hσ.componentFlowAction hF hcomm hK v y :=
  (rfl)

/-- **The range of the descended orbit map is the component.** On a manifold of dimension
`2 · |ι|`, if the compact component of `x` in its level consists of regular points of `F`, the
range of `[v] ↦ v • y` is this component, for every point `y` of it. -/
theorem range_ofQuotientComponentFlowStabilizer (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (y : connectedComponentIn (F ⁻¹' {F x}) x) :
    range (hσ.ofQuotientComponentFlowStabilizer hF hcomm hK y) =
      connectedComponentIn (F ⁻¹' {F x}) x := by
  refine subset_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨p, rfl⟩
    induction p using Quotient.ind with
    | _ v => exact (hσ.componentFlowAction hF hcomm hK v y).property
  · obtain ⟨v, hv⟩ := hσ.exists_componentFlowAction_eq hF hcomm hK hdim hreg y ⟨z, hz⟩
    exact ⟨Quotient.mk _ v, congrArg Subtype.val hv⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
omit hσ hF hcomm hK in
/-- A Lagrangian embedding of the quotient of `ι → ℝ` by a discrete subgroup transfers to the
quotient by an equal subgroup, along a map that agrees on representatives. -/
private theorem isLagrangianEmbedding_of_eq {Λ Λ' : AddSubgroup (ι → ℝ)} (h : Λ = Λ')
    [DiscreteTopology Λ] [DiscreteTopology Λ']
    {f : AddAction.orbitRel.Quotient Λ.toIntSubmodule (ι → ℝ) → M}
    {g : AddAction.orbitRel.Quotient Λ'.toIntSubmodule (ι → ℝ) → M}
    (hfg : ∀ v, f (Quotient.mk _ v) = g (Quotient.mk _ v)) (hσ : σ.IsNondegenerate)
    (hg : hσ.IsLagrangianEmbedding 𝓘(ℝ, ι → ℝ) g) :
    hσ.IsLagrangianEmbedding 𝓘(ℝ, ι → ℝ) f := by
  subst h
  have hfg' : f = g := funext fun p ↦ Quotient.inductionOn p hfg
  rwa [hfg']

/-- **Compact regular components are Lagrangian tori `ℝⁿ / Λ` for the flow action on them.** On a
manifold of dimension `2 · |ι|`, if the compact component `L` of `x` in its level consists of
regular points of `F`, the map `[v] ↦ v • y` from the quotient of `ι → ℝ` by the stabilizer `Λ`
of a point `y` of `L` is a Lagrangian embedding; its range is `L`
(`range_ofQuotientComponentFlowStabilizer`). The stabilizer is discrete
(`discreteTopology_componentFlowStabilizer`) and a full lattice
(`isZLattice_componentFlowStabilizer`), so `(ι → ℝ) / Λ` is a torus. -/
theorem isLagrangianEmbedding_ofQuotientComponentFlowStabilizer
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (y : connectedComponentIn (F ⁻¹' {F x}) x)
    [DiscreteTopology (hσ.componentFlowStabilizer hF hcomm hK y)] :
    hσ.isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, ι → ℝ)
      (hσ.ofQuotientComponentFlowStabilizer hF hcomm hK y) := by
  -- Compare with the Lagrangian embedding given by the flow action on a neighbourhood `W` of `L`
  -- with complete flows, whose stabilizer of `y` is the same subgroup.
  obtain ⟨W, hLW, -, hregW, -, hcommW, hcW⟩ :=
    hσ.exists_opens_isCompact_connectedComponentIn_of_mem hF hcomm hK hreg y
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  have hσW := hσ.mpullback_subtype_val W
  have := hσW.discreteTopology_hamiltonianFlowStabilizer hFW hcommW hcW
    (hregW _ (mem_connectedComponentIn rfl))
  refine isLagrangianEmbedding_of_eq
    (hσ.componentFlowStabilizer_eq_hamiltonianFlowStabilizer_mpullback hF hcomm hK hLW hFW hcommW
      hcW y) (fun v ↦ ?_) hσ.isNondegenerate
    (hσ.isNondegenerate.isLagrangianEmbedding_subtype_val_comp_iff.2
      (hσW.isLagrangianEmbedding_ofQuotientHamiltonianFlowStabilizer hFW hcommW hcW hdim hregW))
  rw [ofQuotientComponentFlowStabilizer_mk, comp_apply, ofQuotientHamiltonianFlowStabilizer_mk]
  exact hσ.coe_componentFlowAction_eq_coe_hamiltonianFlowAction_mpullback hF hcomm hK hLW hFW
    hcommW hcW v y

omit hσ hF hcomm hK in
/-- Being a full lattice transfers between equal discrete subgroups. -/
private theorem isZLattice_of_eq {Λ Λ' : AddSubgroup (ι → ℝ)} (h : Λ = Λ')
    [DiscreteTopology Λ] [DiscreteTopology Λ'] (hΛ' : IsZLattice ℝ Λ'.toIntSubmodule) :
    IsZLattice ℝ Λ.toIntSubmodule := by
  subst h
  exact hΛ'

/-- **The stabilizer of a point of a compact regular component is a full lattice.** On a manifold
of dimension `2 · |ι|`, if the compact component of `x` in its level consists of regular points of
`F`, the stabilizer `Λ` of each of its points spans `ι → ℝ`, so `(ι → ℝ) / Λ` is a compact torus.
-/
theorem isZLattice_componentFlowStabilizer (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (y : connectedComponentIn (F ⁻¹' {F x}) x)
    [DiscreteTopology (hσ.componentFlowStabilizer hF hcomm hK y)] :
    IsZLattice ℝ (hσ.componentFlowStabilizer hF hcomm hK y).toIntSubmodule := by
  -- It is the stabilizer of `y` for the flow action on a neighbourhood `W` of the component with
  -- complete flows, where the component is a compact regular component of a level.
  obtain ⟨W, hLW, hKW, hregW, -, hcommW, hcW⟩ :=
    hσ.exists_opens_isCompact_connectedComponentIn_of_mem hF hcomm hK hreg y
  have hFW : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ (F ∘ Subtype.val : W → ι → ℝ) :=
    hF.comp contMDiff_subtypeVal
  have hσW := hσ.mpullback_subtype_val W
  have := hσW.discreteTopology_hamiltonianFlowStabilizer hFW hcommW hcW
    (hregW _ (mem_connectedComponentIn rfl))
  exact isZLattice_of_eq
    (hσ.componentFlowStabilizer_eq_hamiltonianFlowStabilizer_mpullback hF hcomm hK hLW hFW hcommW
      hcW y) (hσW.isZLattice_hamiltonianFlowStabilizer hFW hcommW hcW hdim hregW hKW)

/-- **The period lattice of a compact regular component has rank `n`.** On a manifold of dimension
`2 · |ι|`, if the compact component of `x` in its level consists of regular points of `F`, the
stabilizer of each of its points is a free abelian group of rank `|ι|`. -/
theorem finrank_componentFlowStabilizer (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (y : connectedComponentIn (F ⁻¹' {F x}) x)
    [DiscreteTopology (hσ.componentFlowStabilizer hF hcomm hK y)] :
    finrank ℤ (hσ.componentFlowStabilizer hF hcomm hK y).toIntSubmodule = Fintype.card ι := by
  have := hσ.isZLattice_componentFlowStabilizer hF hcomm hK hdim hreg y
  rw [ZLattice.rank ℝ, finrank_fintype_fun_eq_card]

/-- **Compact regular components are Lagrangian tori `ℝⁿ / Λ`** (the smooth part of the
Liouville–Arnold theorem). Let `F` be a family of `n` Poisson-commuting functions on a
`2n`-dimensional symplectic manifold, whose Hamiltonian vector fields need not be complete. If the
connected component `L` of `x` in its level `F⁻¹(F x)` is compact and consists of regular points of
`F`, then there are a discrete full lattice `Λ ⊆ ι → ℝ` and a Lagrangian embedding of the torus
`(ι → ℝ) / Λ` into `M` with range `L`: the stabilizer of `x` for the flow action on `L` and the
descended orbit map. -/
theorem exists_isLagrangianEmbedding_of_isCompact (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    ∃ (Λ : AddSubgroup (ι → ℝ)) (_ : DiscreteTopology Λ)
      (f : AddAction.orbitRel.Quotient Λ.toIntSubmodule (ι → ℝ) → M),
      IsZLattice ℝ Λ.toIntSubmodule ∧ hσ.isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, ι → ℝ) f ∧
        range f = connectedComponentIn (F ⁻¹' {F x}) x := by
  let y : connectedComponentIn (F ⁻¹' {F x}) x := ⟨x, mem_connectedComponentIn rfl⟩
  have := hσ.discreteTopology_componentFlowStabilizer hF hcomm hK (hreg y y.property)
  exact ⟨_, this, _, hσ.isZLattice_componentFlowStabilizer hF hcomm hK hdim hreg y,
    hσ.isLagrangianEmbedding_ofQuotientComponentFlowStabilizer hF hcomm hK hdim hreg y,
    hσ.range_ofQuotientComponentFlowStabilizer hF hcomm hK hdim hreg y⟩

/-! ### The diffeomorphism with the regular fibre -/

variable {U : Opens M} (hU : ∀ y : U, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)

/-- The model space of the regular fibres of `F`, of dimension `dim M - |ι|`. -/
local notation "Fib" => Fin (finrank ℝ E - finrank ℝ (ι → ℝ)) → ℝ

/-- **Compact regular components are diffeomorphic to `ℝⁿ / Λ` by the flow action on them** (the
Liouville–Arnold theorem on a compact regular component of a level). On a manifold of dimension
`2 · |ι|`, let the compact component `L` of `x` in its level lie in an open set `U` of regular
points of `F`. The orbit map `[v] ↦ v • y` of the flow action on `L` is a diffeomorphism of the
quotient `(ι → ℝ) / Λ` by the stabilizer `Λ` of a point `y` of `L`, a full lattice, onto `L`, with
its structure of an open submanifold of the regular fibre over `F x` of the restriction of `F` to
`U` (`TauCeti.regularFiberComponent`). The Hamiltonian vector fields need not be complete. -/
def quotientComponentFlowStabilizerDiffeomorph (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U) (y : connectedComponentIn (F ⁻¹' {F x}) x)
    [DiscreteTopology (hσ.componentFlowStabilizer hF hcomm hK y)] :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    AddAction.orbitRel.Quotient (hσ.componentFlowStabilizer hF hcomm hK y).toIntSubmodule
        (ι → ℝ) ≃ₘ⟮𝓘(ℝ, ι → ℝ), 𝓘(ℝ, Fib)⟯
      regularFiberComponent (by simp) hF BoundarylessManifold.isInteriorPoint hU hLU :=
  have hreg : ∀ z ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F z :=
    fun z hz ↦ hU ⟨z, hLU hz⟩
  (hσ.isLagrangianEmbedding_ofQuotientComponentFlowStabilizer hF hcomm hK hdim hreg
    y).isSmoothEmbedding.regularFiberComponentDiffeomorph _ hF _ hU hLU
      (hσ.range_ofQuotientComponentFlowStabilizer hF hcomm hK hdim hreg y)

/-- The diffeomorphism `(ι → ℝ) / Λ ≃ L` is the descended orbit map; with
`ofQuotientComponentFlowStabilizer_mk` it sends the class of `v` to `v • y`. -/
@[simp]
theorem coe_quotientComponentFlowStabilizerDiffeomorph_apply
    (hdim : 2 * Fintype.card ι = finrank ℝ E) (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U)
    (y : connectedComponentIn (F ⁻¹' {F x}) x)
    [DiscreteTopology (hσ.componentFlowStabilizer hF hcomm hK y)]
    (p : AddAction.orbitRel.Quotient (hσ.componentFlowStabilizer hF hcomm hK y).toIntSubmodule
      (ι → ℝ)) :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    (((hσ.quotientComponentFlowStabilizerDiffeomorph hF hcomm hK hU hdim hLU y p :
      {z : U // F z = F x}) : U) : M) = hσ.ofQuotientComponentFlowStabilizer hF hcomm hK y p :=
  Manifold.IsSmoothEmbedding.coe_regularFiberComponentDiffeomorph_apply _ hF _ hU hLU _ _ p

/-- The inverse of the diffeomorphism `(ι → ℝ) / Λ ≃ L` sends a point `z` of `L` to the class of
any `v` with `v • y = z`. -/
@[simp]
theorem ofQuotientComponentFlowStabilizer_quotientComponentFlowStabilizerDiffeomorph_symm_apply
    (hdim : 2 * Fintype.card ι = finrank ℝ E) (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U)
    (y : connectedComponentIn (F ⁻¹' {F x}) x)
    [DiscreteTopology (hσ.componentFlowStabilizer hF hcomm hK y)]
    (z : regularFiberComponent (by simp) hF BoundarylessManifold.isInteriorPoint hU hLU) :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    hσ.ofQuotientComponentFlowStabilizer hF hcomm hK y
        ((hσ.quotientComponentFlowStabilizerDiffeomorph hF hcomm hK hU hdim hLU y).symm z) =
      (((z : {z : U // F z = F x}) : U) : M) :=
  Manifold.IsSmoothEmbedding.apply_regularFiberComponentDiffeomorph_symm_apply _ hF _ hU hLU _ _ z

/-- **Compact regular components of a level are tori `ℝⁿ / Λ`** (the smooth part of the
Liouville–Arnold theorem). Let `F` be a family of `n` Poisson-commuting functions on a
`2n`-dimensional symplectic manifold, whose Hamiltonian vector fields need not be complete. If the
connected component `L` of `x` in its level `F⁻¹(F x)` is compact and lies in an open set `U` of
regular points of `F`, then there are a discrete full lattice `Λ ⊆ ι → ℝ` and a diffeomorphism of
the torus `(ι → ℝ) / Λ` onto `L`, with its structure of an open submanifold of the regular fibre
over `F x` of the restriction of `F` to `U` (`TauCeti.regularFiberComponent`), whose composite with
the inclusion of `L` in `M` is a Lagrangian embedding: the stabilizer of `x` for the flow action on
`L` and `quotientComponentFlowStabilizerDiffeomorph`. -/
theorem exists_diffeomorph_regularFiberComponent_of_isCompact
    (hdim : 2 * Fintype.card ι = finrank ℝ E) (hLU : connectedComponentIn (F ⁻¹' {F x}) x ⊆ U) :
    letI := regularFiberComponentChartedSpace (x := x) (by simp) hF
      BoundarylessManifold.isInteriorPoint hU
    ∃ (Λ : AddSubgroup (ι → ℝ)) (_ : DiscreteTopology Λ)
      (e : AddAction.orbitRel.Quotient Λ.toIntSubmodule (ι → ℝ) ≃ₘ⟮𝓘(ℝ, ι → ℝ), 𝓘(ℝ, Fib)⟯
        regularFiberComponent (by simp) hF BoundarylessManifold.isInteriorPoint hU hLU),
      IsZLattice ℝ Λ.toIntSubmodule ∧
        hσ.isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, ι → ℝ)
          fun p ↦ (((e p : {y : U // F y = F x}) : U) : M) := by
  have hreg : ∀ z ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F z :=
    fun z hz ↦ hU ⟨z, hLU hz⟩
  let y : connectedComponentIn (F ⁻¹' {F x}) x := ⟨x, mem_connectedComponentIn rfl⟩
  have := hσ.discreteTopology_componentFlowStabilizer hF hcomm hK (hreg y y.property)
  refine ⟨_, this, hσ.quotientComponentFlowStabilizerDiffeomorph hF hcomm hK hU hdim hLU y,
    hσ.isZLattice_componentFlowStabilizer hF hcomm hK hdim hreg y, ?_⟩
  simpa using hσ.isLagrangianEmbedding_ofQuotientComponentFlowStabilizer hF hcomm hK hdim hreg y


end IsSymplectic

end SmoothTwoForm

end TauCeti

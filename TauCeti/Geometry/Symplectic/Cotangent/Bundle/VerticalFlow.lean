/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Manifold.FiberBundle.Basic
import TauCeti.Topology.FiberBundle.Separation

/-!
# Hamiltonian flows of functions on the base of a cotangent bundle

Let `M` be a manifold with cotangent bundle `π : T*M → M` and canonical two-form `ω = -dλ`.
For any function `g` on `M`, the vertical vector field `X(x, p) = (0, -dg_x)` satisfies
`ι_X ω = d(g ∘ π)` in arbitrary dimension. In the chart at `p`, where
`ω((δq, δp), (δq', δp')) = δp'(δq) - δp(δq')`, the vector `(0, -dg_x)` pairs with `(δq', δp')`
to `dg_x(δq') = d(g ∘ π)(δq', δp')`.

Where the flat map `v ↦ ω(v, ·)` is invertible, this field agrees with the Hamiltonian vector
field defined using its inverse. This holds everywhere in finite dimension. At points where
`g` is not differentiable, its differential is zero by convention. The pullback is also
nondifferentiable throughout the fibre, so the field vanishes there.

On a Hausdorff Banach manifold, suppose `g` is `C²` at `x`. If the canonical flat map is
invertible along the line `t ↦ (x, p - t dg_x)`, the Hamiltonian flow of `g ∘ π` through
`(x, p)` is given by

`φ_t(x, p) = (x, p - t dg_x)`

(`TauCeti.CotangentBundle.flowOf_hamiltonianVectorField_comp_proj_of_isInvertible_flat`).
In finite dimension the formula applies to all `p`, so the fibre over `x` is invariant and for
globally `C²` functions the flow is complete. This describes the action of `T*_x M`
on the fibres of a Lagrangian fibration, by which a covector `dg_x` acts through the time-one map
of the Hamiltonian flow of `g ∘ π`; on `T*M` itself the action of `β` is translation by `-β`.

## Main results

* `TauCeti.CotangentBundle.isHamiltonianVectorField_comp_proj`: the vertical field satisfies
  Hamilton's equation for `g ∘ π` in every dimension.
* `TauCeti.CotangentBundle.hamiltonianVectorField_comp_proj_of_isInvertible_flat` and
  `TauCeti.CotangentBundle.isMIntegralCurve_hamiltonianVectorField_comp_proj_of_isInvertible_flat`:
  the field and curve formulas assuming invertibility at the point or along the line.
* `TauCeti.CotangentBundle.flowOf_hamiltonianVectorField_comp_proj_of_isInvertible_flat`:
  the flow formula on Banach manifolds under the same invertibility assumption along the line.
  For globally `C²` functions, the corollary
  `ContMDiff.flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection_of_isInvertible_flat`
  describes the image of the zero section.
* `TauCeti.CotangentBundle.hamiltonianVectorField_comp_proj`: in finite dimension,
  `X_(g ∘ π)(x, p) = (0, -dg_x)`.
* `TauCeti.CotangentBundle.isMIntegralCurve_hamiltonianVectorField_comp_proj`: in finite dimension,
  `t ↦ (x, p - t dg_x)` is an integral curve of `X_(g ∘ π)`.
* `TauCeti.CotangentBundle.flowOf_hamiltonianVectorField_comp_proj`: the Hamiltonian flow of
  `g ∘ π` in finite dimension is the fibre translation `(x, p) ↦ (x, p - t dg_x)`.
* `ContMDiff.flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection`: in finite dimension, for
  globally `C²` functions `g`, the time-one map of `g ∘ π` carries the zero section to the graph
  of `d(-g)`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- In any dimension, the vertical field `(0, -dg_x)` satisfies Hamilton's equation for the
pullback of `g` by the cotangent projection, even where `g` is not differentiable. -/
theorem isHamiltonianVectorField_comp_proj (g : M → ℝ) :
    (symplecticForm I M).IsHamiltonianVectorField (g ∘ TotalSpace.proj)
      (fun z ↦ ((0 : E), -mvfderiv I g z.proj)) := by
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun z w ↦ ?_
  let v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z := ((0 : E), -mvfderiv I g z.proj)
  refine (eval₂_symplecticForm z v w).trans ?_
  rw [mvfderiv, mfderiv_comp_proj, Bundle.mfderiv_proj]
  refine (strongDualCotangentSymplecticForm_apply (V := E) v w).trans ?_
  -- Tangent vectors at `z` are elements of the model space `E × (E →L[ℝ] ℝ)`.
  obtain ⟨a, b⟩ := w
  change b 0 - (-mvfderiv I g z.proj) a = mvfderiv I g z.proj a
  rw [map_zero, zero_sub]
  exact neg_neg (mvfderiv I g z.proj a)

/-- At any covector where the flat map is invertible, the Hamiltonian vector field of
`g ∘ π` is the vertical vector `-dg_x` over its base point `x`. -/
theorem hamiltonianVectorField_comp_proj_of_isInvertible_flat {g : M → ℝ}
    (z : CotangentBundle I M) (hz : ((symplecticForm I M).flat z).IsInvertible) :
    (symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) z =
      ((0 : E), -mvfderiv I g z.proj) :=
  (SmoothTwoForm.hamiltonianVectorField_eq_iff_of_isInvertible_flat hz).2
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 (isHamiltonianVectorField_comp_proj g) z)

/-- The vertical line `t ↦ (x, p - t dg_x)` is an integral curve of the Hamiltonian vector field
of `g ∘ π` when the canonical flat map is invertible along the line. -/
theorem isMIntegralCurve_hamiltonianVectorField_comp_proj_of_isInvertible_flat
    {g : M → ℝ} (z : CotangentBundle I M)
    (h : ∀ t : ℝ, ((symplecticForm I M).flat
      ⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩).IsInvertible) :
    IsMIntegralCurve
      (fun t : ℝ ↦ (⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ : CotangentBundle I M))
      ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) := by
  intro t
  let p : E →L[ℝ] ℝ := z.snd
  let dg : E →L[ℝ] ℝ := mvfderiv I g z.proj
  let c : ℝ → E →L[ℝ] ℝ := fun t ↦ p - t • dg
  have hc : HasFDerivAt c ((1 : ℝ →L[ℝ] ℝ).smulRight (-dg)) t := by
    refine (((hasFDerivAt_id t).smul_const dg).const_sub p).congr_fderiv ?_
    ext
    simp
  refine (hasMFDerivAt_mk (I := I) z.proj hc.hasMFDerivAt).congr_mfderiv ?_
  rw [hamiltonianVectorField_comp_proj_of_isInvertible_flat _ (h t)]
  refine ContinuousLinearMap.ext fun (s : ℝ) ↦ ?_
  -- Tangent vectors along the curve are elements of the model space `E × (E →L[ℝ] ℝ)`.
  change ((0 : E), s • -dg) = s • ((0 : E), -dg)
  simp

section

variable [CompleteSpace E] [T2Space M]

/-- On a Banach manifold, if `g` is `C²` at `x` and the canonical flat map is invertible along
the line `t ↦ (x, p - t dg_x)`, this line is the Hamiltonian flow of `g ∘ π` through `(x, p)`. -/
theorem flowOf_hamiltonianVectorField_comp_proj_of_isInvertible_flat
    {g : M → ℝ} (z : CotangentBundle I M)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g z.proj)
    (h : ∀ t : ℝ, ((symplecticForm I M).flat
      ⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩).IsInvertible) (t : ℝ) :
    flowOf ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) t z =
      (⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ : CotangentBundle I M) := by
  have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj_of_isInvertible_flat z h
  have hgπ (s : ℝ) : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (1 + 1)
      (g ∘ TotalSpace.proj) (⟨z.proj, z.snd - s • mvfderiv I g z.proj⟩ : CotangentBundle I M) := by
    rw [one_add_one_eq_two]
    refine ContMDiffAt.comp _ ?_ (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) _)
    exact hg
  simpa using hγ.flowOf_eq (fun s ↦
    SmoothTwoForm.contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp)
      (h s) (hgπ s)) t

/-- Let `g` be globally `C²` on a Hausdorff Banach manifold. If the canonical flat map is
invertible along every line `t ↦ (x, -t dg_x)`, the time-one map of `g ∘ π` carries the zero
section to the graph of `d(-g)`. -/
theorem
  _root_.ContMDiff.flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection_of_isInvertible_flat
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (h : ∀ (y : M) (t : ℝ), ((symplecticForm I M).flat
      ⟨y, 0 - t • mvfderiv I g y⟩).IsInvertible) :
    flowOf ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) 1 ∘
        zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) =
      fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y
        (mvfderiv I (-g) y) := by
  ext1 y
  rw [Function.comp_apply,
    flowOf_hamiltonianVectorField_comp_proj_of_isInvertible_flat _ (hg y) (h y), mvfderiv_neg]
  -- The zero covector moves to `0 - 1 • dg_y = -dg_y` in the fibre over `y`.
  exact congrArg (TotalSpace.mk y) ((zero_sub _).trans (congrArg Neg.neg (one_smul ℝ _)))

end

variable [FiniteDimensional ℝ E]

/-- **The Hamiltonian vector field of a function on the base is vertical.** In finite dimension,
the Hamiltonian vector field of `g ∘ π` at a covector `z` over `x` is the vertical vector `-dg_x`,
read in the preferred chart at `z`. This is zero when `g` is not differentiable at `x`. -/
theorem hamiltonianVectorField_comp_proj {g : M → ℝ} (z : CotangentBundle I M) :
    (symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj) z =
      ((0 : E), -mvfderiv I g z.proj) :=
  hamiltonianVectorField_comp_proj_of_isInvertible_flat z
    (isSymplectic_symplecticForm.isNondegenerate.isInvertible_flat z)

/-- **The vertical lines are integral curves of `X_(g ∘ π)`.** For any function `g` on a
finite-dimensional base and every covector `p` over `x`, the curve `t ↦ (x, p - t dg_x)` is an
integral curve of the Hamiltonian vector field of `g ∘ π`. -/
theorem isMIntegralCurve_hamiltonianVectorField_comp_proj {g : M → ℝ}
    (z : CotangentBundle I M) :
    IsMIntegralCurve
      (fun t : ℝ ↦ (⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ : CotangentBundle I M))
      ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) :=
  isMIntegralCurve_hamiltonianVectorField_comp_proj_of_isInvertible_flat z
    (fun _ ↦ isSymplectic_symplecticForm.isNondegenerate.isInvertible_flat _)

variable [T2Space M]

/-- **The Hamiltonian flow of a function on the base translates the fibres.** In finite
dimension, if `g` is `C²` at `x`, the Hamiltonian flow of `g ∘ π` on `T*M` moves a covector `p`
over `x` to `p - t dg_x` at time `t`. -/
theorem flowOf_hamiltonianVectorField_comp_proj {g : M → ℝ} (z : CotangentBundle I M)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g z.proj) (t : ℝ) :
    flowOf ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) t z =
      (⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ : CotangentBundle I M) := by
  let := FiniteDimensional.completeSpace ℝ E
  exact flowOf_hamiltonianVectorField_comp_proj_of_isInvertible_flat z hg
    (fun _ ↦ isSymplectic_symplecticForm.isNondegenerate.isInvertible_flat _) t

/-- **The time-one map of `g ∘ π` carries the zero section to the graph of `d(-g)`.** For a `C²`
function `g` on a finite-dimensional manifold `M`, the time-one map of the Hamiltonian flow of
`g ∘ π` sends the zero covector `0_x` to `(x, -dg_x)`. -/
theorem _root_.ContMDiff.flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    flowOf ((symplecticForm I M).hamiltonianVectorField (g ∘ TotalSpace.proj)) 1 ∘
        zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) =
      fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y
        (mvfderiv I (-g) y) := by
  let := FiniteDimensional.completeSpace ℝ E
  exact hg.flowOf_one_hamiltonianVectorField_comp_proj_comp_zeroSection_of_isInvertible_flat
    (fun _ _ ↦ isSymplectic_symplecticForm.isNondegenerate.isInvertible_flat _)

end CotangentBundle

end TauCeti

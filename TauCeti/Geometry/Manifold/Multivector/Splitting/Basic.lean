/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Multivector.Bivector
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Splitting charts of a bivector field

Let `π` be a bivector field on a manifold `M`. A *splitting chart* of `π` is a partial
diffeomorphism `Φ = (p, q, y)` from `M` to `((ι → ℝ) × (ι → ℝ)) × F`, for a finite index type `ι`
and a normed space `F`, in which

`π = ∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ} + θ`

for a bivector field `θ` on `F`, the *transverse* bivector field, which does not depend on `(p, q)`
(`TauCeti.MultivectorField.IsSplittingChart`). These are the coordinates of the Weinstein splitting
theorem. The equation is stated on covectors: `π` takes the pullbacks of two covectors `α`, `β` of
the model space to `∑ᵢ (α(∂_{pᵢ}) β(∂_{qᵢ}) - α(∂_{qᵢ}) β(∂_{pᵢ}))` plus the value of `θ` on their
restrictions to `F`. On functions it says that the bracket is the sum of the canonical bracket in
`(p, q)` and the bracket of `θ` in `y`
(`TauCeti.MultivectorField.IsSplittingChart.apply_mvfderiv_comp`); in particular the coordinates are
canonical, `{pᵢ, qⱼ} = δᵢⱼ` (`TauCeti.MultivectorField.IsSplittingChart.apply_mvfderiv_fst_snd`).

A bivector field with a splitting chart and `ι` nonempty does not vanish on the chart domain
(`TauCeti.MultivectorField.IsSplittingChart.apply_ne_zero`); the zero bivector field has splitting
charts with `ι` empty (`PartialDiffeomorph.isSplittingChart_zero`).

## References

* A. Weinstein, *The local structure of Poisson manifolds*, J. Differential Geom. 18 (1983),
  523–557, Theorem 2.1.
* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 3.2.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A partial diffeomorphism `Φ = (p, q, y)` from `M` to `((ι → ℝ) × (ι → ℝ)) × F` is a *splitting
chart* of the bivector field `π` with transverse bivector field `θ` on `F` if in it
`π = ∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ} + θ`. -/
def IsSplittingChart (π : MultivectorField I M 2)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞)
    (θ : MultivectorField 𝓘(ℝ, F) F 2) : Prop :=
  ∀ x ∈ Φ.source, ∀ α β : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ,
    π x ![α.comp (mvfderiv I Φ x), β.comp (mvfderiv I Φ x)] =
      ∑ i, (α ((Pi.single i 1, 0), 0) * β ((0, Pi.single i 1), 0) -
        α ((0, Pi.single i 1), 0) * β ((Pi.single i 1, 0), 0)) +
      θ (Φ x).2 ![α.comp (.inr ℝ _ F), β.comp (.inr ℝ _ F)]

variable {π : MultivectorField I M 2}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞}
  {θ : MultivectorField 𝓘(ℝ, F) F 2}

/-- The defining equation of a splitting chart, on pairs of covectors of the model space. -/
theorem isSplittingChart_iff : IsSplittingChart π Φ θ ↔
    ∀ x ∈ Φ.source, ∀ α β : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ,
      π x ![α.comp (mvfderiv I Φ x), β.comp (mvfderiv I Φ x)] =
        ∑ i, (α ((Pi.single i 1, 0), 0) * β ((0, Pi.single i 1), 0) -
          α ((0, Pi.single i 1), 0) * β ((Pi.single i 1, 0), 0)) +
        θ (Φ x).2 ![α.comp (.inr ℝ _ F), β.comp (.inr ℝ _ F)] :=
  Iff.rfl

/-- **The zero structure.** Every partial diffeomorphism to `F` is a splitting chart of the zero
bivector field, with no canonical pairs and zero transverse bivector field. -/
@[simp]
theorem _root_.PartialDiffeomorph.isSplittingChart_zero [IsEmpty ι]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞) :
    IsSplittingChart (0 : MultivectorField I M 2) Φ 0 := by
  simp [isSplittingChart_iff]

namespace IsSplittingChart

/-- **The bracket in a splitting chart.** For functions `f`, `g` of the coordinates `(p, q, y)`, the
bivector field takes the differentials of `f ∘ Φ` and `g ∘ Φ` to
`∑ᵢ (∂f/∂pᵢ ∂g/∂qᵢ - ∂f/∂qᵢ ∂g/∂pᵢ)` plus the value of `θ` on the differentials of `f` and `g`
along `F`. -/
theorem apply_mvfderiv_comp (h : IsSplittingChart π Φ θ) {x : M} (hx : x ∈ Φ.source)
    (f g : ((ι → ℝ) × (ι → ℝ)) × F → ℝ) :
    π x ![mvfderiv I (f ∘ Φ) x, mvfderiv I (g ∘ Φ) x] =
      ∑ i, (fderiv ℝ f (Φ x) ((Pi.single i 1, 0), 0) * fderiv ℝ g (Φ x) ((0, Pi.single i 1), 0) -
        fderiv ℝ f (Φ x) ((0, Pi.single i 1), 0) * fderiv ℝ g (Φ x) ((Pi.single i 1, 0), 0)) +
      θ (Φ x).2 ![(fderiv ℝ f (Φ x)).comp (.inr ℝ _ F), (fderiv ℝ g (Φ x)).comp (.inr ℝ _ F)] := by
  have hΦ : IsLocalDiffeomorphAt I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) ∞ Φ x :=
    isLocalDiffeomorphAt_of_eqOn hx (Set.eqOn_refl _ _)
  have hd (k : ((ι → ℝ) × (ι → ℝ)) × F → ℝ) :
      mvfderiv I (k ∘ Φ) x = (fderiv ℝ k (Φ x)).comp (mvfderiv I Φ x) := by
    ext v
    rw [hΦ.mvfderiv_comp (by simp), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      mvfderiv_eq_fderiv_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    -- The tangent spaces of the model space are the model space, by definition.
    rfl
  rw [hd f, hd g, h x hx]

/-- A splitting chart restricts to a splitting chart on every open set. -/
theorem restrOpen (h : IsSplittingChart π Φ θ) {s : Set M} (hs : IsOpen s) :
    IsSplittingChart π (Φ.restrOpen s hs) θ := by
  rw [isSplittingChart_iff, PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.coe_restrOpen]
  exact fun x hx ↦ h x hx.1

/-- **The coordinates `(p, q)` of a splitting chart are canonical:** `{pᵢ, qⱼ} = δᵢⱼ`. -/
theorem apply_mvfderiv_fst_snd (h : IsSplittingChart π Φ θ) {x : M} (hx : x ∈ Φ.source)
    (i j : ι) : π x ![mvfderiv I (fun z ↦ (Φ z).1.1 i) x, mvfderiv I (fun z ↦ (Φ z).1.2 j) x] =
      if i = j then 1 else 0 := by
  -- The coordinates are linear functions of `(p, q, y)`, and the transverse term vanishes on them.
  let P : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
      (.fst ℝ _ F))
  let Q : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
      (.fst ℝ _ F))
  have hθ : θ (Φ x).2 ![P.comp (.inr ℝ _ F), Q.comp (.inr ℝ _ F)] = 0 :=
    (θ (Φ x).2).map_coord_zero 0
      (ContinuousLinearMap.ext fun v ↦ by simp [P] : P.comp (.inr ℝ _ F) = 0)
  refine (h.apply_mvfderiv_comp hx P Q).trans ?_
  rw [P.fderiv, Q.fderiv, hθ]
  simp [P, Q, Pi.single_apply]

/-- A bivector field with at least one canonical pair of coordinates in a splitting chart does not
vanish on the domain of the chart. -/
theorem apply_ne_zero [Nonempty ι] (h : IsSplittingChart π Φ θ) {x : M} (hx : x ∈ Φ.source) :
    π x ≠ 0 := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := h.apply_mvfderiv_fst_snd hx i i
  rw [h0, ite_eq_left rfl] at h1
  exact zero_ne_one h1

end IsSplittingChart

end TauCeti.MultivectorField

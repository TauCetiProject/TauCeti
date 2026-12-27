/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Symplectic normal frames of a map

Let `θ` be a two-form on a manifold `M` and let `f : Q → M` be a map. A **symplectic normal frame**
of `f` with matrix of pairings `Ω` is a family `e a`, `a ∈ ι`, of smooth vector fields along `f`
which are `θ`-orthogonal to the image of `df` and satisfy `θ (e a) (e b) = Ω a b`
(`TauCeti.SmoothTwoForm.IsNormalFrame`). When `f` is the embedding of a symplectic submanifold, `Ω`
is invertible, and `ι` has as many elements as the codimension, it is a frame of the symplectic
normal bundle in which the normal symplectic form is constant.

## Main definitions

* `TauCeti.SmoothTwoForm.IsNormalFrame θ I f Ω e`: the fields `e` are a symplectic normal frame of
  `f` with matrix of pairings `Ω`.

## Main results

* `TauCeti.SmoothTwoForm.isNormalFrame_pair_iff`: a pair `(v, w)` is a symplectic normal frame with
  the standard matrix exactly when both fields are smooth and orthogonal to `f` and `θ (v, w) = 1`.
* `TauCeti.SmoothTwoForm.IsNormalFrame.comp`: symplectic normal frames restrict along smooth maps.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (symplectic submanifolds and their normal bundles).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E E' V H H' G Q Q' M ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Q] [ChartedSpace H Q] [TopologicalSpace Q'] [ChartedSpace H' Q']
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  {θ : SmoothTwoForm J M} {f : Q → M}

variable (θ I f) in
/-- **Symplectic normal frames.** The vector fields `e a` along `f : Q → M` form a symplectic normal
frame of `f` for the two-form `θ`, with matrix of pairings `Ω`, if they are smooth, `θ`-orthogonal
to the image of the differential of `f`, and satisfy `θ (e a) (e b) = Ω a b` at every point. -/
structure IsNormalFrame (Ω : Matrix ι ι ℝ) (e : ι → ∀ q, TangentSpace J (f q)) : Prop where
  /-- The fields are smooth. -/
  contMDiff (a : ι) : ContMDiff I J.tangent ∞ fun q ↦ (⟨f q, e a q⟩ : TangentBundle J M)
  /-- The fields are orthogonal to the image of the differential of `f`. -/
  eval₂_mfderiv (a : ι) (q : Q) (u : TangentSpace I q) :
    θ.eval₂ (f q) (mfderiv I J f q u) (e a q) = 0
  /-- The pairings of the fields are the entries of `Ω`. -/
  eval₂_eq (a b : ι) (q : Q) : θ.eval₂ (f q) (e a q) (e b q) = Ω a b

/-- **Symplectic normal frames of two vectors.** A pair of vector fields along `f` is a symplectic
normal frame with the standard matrix of pairings exactly when both are smooth and orthogonal to
`f` and their pairing is `1`. -/
theorem isNormalFrame_pair_iff {v w : ∀ q, TangentSpace J (f q)} :
    θ.IsNormalFrame I f !![0, 1; -1, 0] ![v, w] ↔
      ContMDiff I J.tangent ∞ (fun q ↦ (⟨f q, v q⟩ : TangentBundle J M)) ∧
      ContMDiff I J.tangent ∞ (fun q ↦ (⟨f q, w q⟩ : TangentBundle J M)) ∧
      (∀ q u, θ.eval₂ (f q) (mfderiv I J f q u) (v q) = 0) ∧
      (∀ q u, θ.eval₂ (f q) (mfderiv I J f q u) (w q) = 0) ∧
      ∀ q, θ.eval₂ (f q) (v q) (w q) = 1 := by
  refine ⟨fun h ↦ ⟨h.contMDiff 0, h.contMDiff 1, h.eval₂_mfderiv 0, h.eval₂_mfderiv 1,
    h.eval₂_eq 0 1⟩, fun ⟨hv, hw, hv₀, hw₀, h₁⟩ ↦ ⟨Fin.forall_fin_two.2 ⟨hv, hw⟩,
      Fin.forall_fin_two.2 ⟨hv₀, hw₀⟩, fun a b q ↦ ?_⟩⟩
  fin_cases a <;> fin_cases b
  · exact SmoothBundleForm.eval₂_self θ (f q) _
  · exact h₁ q
  · exact (SmoothBundleForm.eval₂_swap θ _ _ _).trans (congrArg Neg.neg (h₁ q))
  · exact SmoothBundleForm.eval₂_self θ (f q) _

/-- **Restriction of a symplectic normal frame.** If `e` is a symplectic normal frame of a smooth
map `f`, then `e ∘ g` is one of `f ∘ g`, for every smooth map `g`. -/
theorem IsNormalFrame.comp {Ω : Matrix ι ι ℝ} {e : ι → ∀ q, TangentSpace J (f q)}
    (he : θ.IsNormalFrame I f Ω e) (hf : MDifferentiable I J f) {g : Q' → Q}
    (hg : ContMDiff I' I ∞ g) :
    θ.IsNormalFrame I' (f ∘ g) Ω fun a q ↦ e a (g q) where
  contMDiff a := (he.contMDiff a).comp hg
  eval₂_mfderiv a q u := by
    have h := mfderiv_comp_apply q (hf (g q)) (hg.mdifferentiableAt (by simp)) u
    exact (congrArg (fun w ↦ θ.eval₂ (f (g q)) w (e a (g q))) h).trans
      (he.eval₂_mfderiv a (g q) _)
  eval₂_eq a b q := he.eval₂_eq a b (g q)

end TauCeti.SmoothTwoForm

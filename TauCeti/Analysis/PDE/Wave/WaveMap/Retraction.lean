/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.WaveMap.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.TangentCone.Retraction

/-!
# The wave map equation through a retraction

Let `N ⊆ ℝᵐ` and let `r : ℝᵐ → ℝᵐ` be a retraction onto `N`: it fixes every point of `N`, maps a
neighbourhood of each point of `N` into `N`, and is `C²` at the points of `N` with symmetric
derivative there. The nearest-point retraction onto a compact submanifold is such a map. The
derivative of such an `r` at `p ∈ N` is the orthogonal projection onto the tangent space `T_pN`
(`Submodule.fderiv_eq_starProjection_of_isSymmetric`).

For an open time set `I` and a smooth map `u` on `I × E` into `N`, applying the wave operator
`P = ∂ₜ² - Δ` to `u = r ∘ u` gives `Pu = Dr(u)(Pu) + F(u, ∂u)`
(`Set.EqOn.waveOp_eq_fderiv_apply_waveOp_add`), with

`F(u, ∂u) = D²r(u)(∂ₜu, ∂ₜu) - Σᵢ D²r(u)(∂ᵢu, ∂ᵢu)`.

So `Pu - F(u, ∂u)` is the tangential part of `Pu`, and `u` is a wave map exactly when
`Pu = F(u, ∂u)` (`Set.EqOn.isWaveMapOn_iff_waveOp_eq_fderiv_fderiv`). The derivatives `∂ₜu`, `∂ᵢu`
are tangent to `N`, and on tangent vectors `D²r(p)` is the second fundamental form of `N`
(`ContDiffAt.fderiv_fderiv_apply_fderiv_apply_eq_secondFundamentalForm`), so this is the extrinsic
form `Pu = II(u)(∂ₜu, ∂ₜu) - Σᵢ II(u)(∂ᵢu, ∂ᵢu)` of the wave map equation, written as a semilinear
system on all of `ℝᵐ` whose nonlinearity is quadratic in `∂u`.

## References

* D. Tataru, *The wave maps equation*, Bull. Amer. Math. Soc. 41 (2004), 185–204, (3), p. 186,
  and p. 187.
* J. Shatah, M. Struwe, *Geometric Wave Equations*, Courant Lecture Notes 2 (1998), p. 4 and
  p. 17.
-/

public section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ}

/-- **The wave map equation through a retraction.** Let `r : ℝᵐ → ℝᵐ` fix every point of `N`, map
a neighbourhood of each point of `N` into `N`, and be `C²` at the points of `N` with symmetric
derivative there. For an open time set `I`, a smooth map `u` into `N` on `I × E` is a wave map
exactly when `Pu = D²r(u)(∂ₜu, ∂ₜu) - Σᵢ D²r(u)(∂ᵢu, ∂ᵢu)` on `I × E`. -/
theorem _root_.Set.EqOn.isWaveMapOn_iff_waveOp_eq_fderiv_fderiv {N : Set (EuclideanSpace ℝ (Fin m))}
    {r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hrN : EqOn r id N)
    (hr : ∀ z ∈ N, ContDiffAt ℝ 2 r z) (hr' : ∀ z ∈ N, ∀ᶠ y in 𝓝 z, r y ∈ N)
    (hsymm : ∀ z ∈ N, (fderiv ℝ r z).IsSymmetric) {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → E → EuclideanSpace ℝ (Fin m)} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ))
    (hN : ∀ t ∈ I, ∀ x, u t x ∈ N) :
    IsWaveMapOn N I u ↔ ∀ t ∈ I, ∀ x, waveOp u t x =
      fderiv ℝ (fderiv ℝ r) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ r) (u t x) (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))
          (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i)) := by
  -- `Pu = F(u, ∂u)` exactly when `Dr(u)(Pu) = 0`, since `Pu - F(u, ∂u) = Dr(u)(Pu)`
  have hiff (t : ℝ) (ht : t ∈ I) (x : E) : waveOp u t x =
      fderiv ℝ (fderiv ℝ r) (u t x) (timeDeriv u t x) (timeDeriv u t x) -
        ∑ i, fderiv ℝ (fderiv ℝ r) (u t x) (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i))
          (fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i)) ↔
      fderiv ℝ r (u t x) (waveOp u t x) = 0 := by
    have hC : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) :=
      (hu.of_le (by norm_num)).contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
    have hP := hrN.waveOp_eq_fderiv_apply_waveOp_add (hr _ (hN t ht x))
      (hC.comp t (contDiffAt_id.prodMk contDiffAt_const))
      hC.uncurry_left
      (eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ hN s hs x) (Eventually.of_forall (hN t ht))
      (stdOrthonormalBasis ℝ E)
    rw [← sub_eq_zero, sub_eq_iff_eq_add.2 hP]
  -- `Dr(u)(Pu) = 0` exactly when `Pu` is orthogonal to the tangent cone of `N` at `u`
  have hker (t : ℝ) (ht : t ∈ I) (x : E) :=
    ((hr _ (hN t ht x)).differentiableAt
      (by norm_num)).fderiv_apply_eq_zero_iff_forall_inner_eq_zero hrN (hN t ht x)
      (hr' _ (hN t ht x)) (hsymm _ (hN t ht x)) (v := waveOp u t x)
  refine ⟨fun h t ht x ↦ ?_, fun h ↦ .of_inner_waveOp_eq_zero hu hN fun t ht x ↦ ?_⟩
  · rw [hiff t ht x, hker t ht x]
    exact fun v hv ↦ h.inner_waveOp_eq_zero ht hv
  · rw [← hker t ht x, ← hiff t ht x]
    exact h t ht x

end TauCeti

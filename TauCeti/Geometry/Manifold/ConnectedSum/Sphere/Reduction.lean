/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ConnectedSum.Sphere.Basic
public import TauCeti.Geometry.Manifold.ConnectedSum.Congr
public import TauCeti.Geometry.Manifold.Orientation.Basic

import TauCeti.Geometry.Manifold.Orientation.CoordinateBall
import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import TauCeti.Geometry.Manifold.SmoothIsotopy.Orientation
import TauCeti.Geometry.Sphere.Connected

/-!
# Removing sphere factors from smooth connected sums

A summand covered by complementary balls can be removed from a connected sum along any
smooth coordinate ball. The disc theorem matches the chosen ball near its centre to one of
the complementary balls after an orthogonal change of coordinates. Stereographic balls
give the result for a unit sphere in any real inner-product space of the specified dimension.

## References

* M. W. Hirsch, *Differential Topology*, Chapter 4, §6, Theorem 6.6.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 15.4(2).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsComplementaryBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℝ E] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] in
private theorem nontrivial_model_of_complementary {s s' : E → N}
    (h : IsComplementaryBall s s') (hs : IsOpenEmbedding s) : Nontrivial E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hrange : range s = {s 0} :=
      range_eq_singleton fun x ↦ congrArg s (hE.elim x 0)
    have hclopen : IsClopen (range s) :=
      ⟨by rw [hrange]; exact isClosed_singleton, hs.isOpen_range⟩
    have hmem : s' 0 ∈ ({s 0} : Set N)ᶜ := h.range_eq ▸ mem_range_self 0
    have : s' 0 ∈ ({s 0} : Set N) := by
      rw [← hrange, hclopen.eq_univ (range_nonempty s)]
      trivial
    exact (hmem this).elim
  · exact hE

/-- A connected oriented summand covered by two complementary smooth balls can be
removed from a connected sum along any smooth coordinate ball of that summand. -/
theorem nonempty_diffeomorph_connectedSum
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {ι : Type*} [Fintype ι]
    {s s' t : E → N} {e : E → M} (h : IsComplementaryBall s s')
    (oN : Manifold.Orientation 𝓘(ℝ, E) N ι)
    (he : IsOpenEmbedding e) (hs : IsOpenEmbedding s) (ht : IsOpenEmbedding t)
    (de : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    (ds : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s)
    (ds' : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s')
    (dt : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t) :
    letI := ConnectedSum.chartedSpace (H := E) he ht
    Nonempty (ConnectedSum e t ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := by
  have : Nontrivial E := nontrivial_model_of_complementary h hs
  have hone : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hct := dt.contMDiff.of_le hone
  have hdt := dt.isInvertible_mfderiv (by simp)
  let oE := oN.pullback hct hdt oN.card_eq
  have hp : oE.IsOrientationPreservingAt oN t 0 :=
    Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ _
  let f := SmoothEmbedding.id.compLocalDiffeomorph t dt ht.isEmbedding
  let g := SmoothEmbedding.id.compLocalDiffeomorph s ds hs.isEmbedding
  obtain ⟨R, hR⟩ := g.exists_linearIsometryEquiv_isOrientationPreservingAt_zero hone oE oN
  have hsR := hs.comp_linearIsometryEquiv R
  have dsR := ds.comp_linearIsometryEquiv R
  let gR := SmoothEmbedding.id.compLocalDiffeomorph (s ∘ R) dsR hsR.isEmbedding
  obtain ⟨φ, hφ⟩ := f.exists_diffeomorph_comp_eventuallyEq gR oE oN
    (by simpa [f] using hp) (by simpa [g, gR] using hR)
  have hmatch : φ ∘ t =ᶠ[𝓝 0] s ∘ R := by simpa [f, gR] using hφ
  obtain ⟨ψ⟩ := ConnectedSum.nonempty_diffeomorph_of_eventuallyEq (e₁' := e)
    (Diffeomorph.refl 𝓘(ℝ, E) M ∞) φ (Eventually.of_forall fun _ ↦ rfl)
    hmatch he ht he hsR de dt de dsR
  let := ConnectedSum.chartedSpace (H := E) he ht
  let := ConnectedSum.chartedSpace (H := E) he hsR
  exact ⟨ψ.trans ((h.comp_linearIsometryEquiv R).connectedSumDiffeomorph
    he hsR de dsR (ds'.comp_linearIsometryEquiv R))⟩

end IsComplementaryBall

namespace ConnectedSum

local notation "Euc" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fact (finrank ℝ F = n + 1)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]

/-- Connected sum with a round sphere along arbitrary smooth coordinate balls gives the
other summand. The sphere's ball can have either orientation. -/
theorem nonempty_diffeomorph_sphere (hn : 0 < n) {e : Euc n → M} {s : Euc n → sphere (0 : F) 1}
    (he : IsOpenEmbedding e) (hs : IsOpenEmbedding s)
    (de : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e)
    (ds : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ s) :
    letI := ConnectedSum.chartedSpace (H := Euc n) he hs
    Nonempty (ConnectedSum e s ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M) := by
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
  have : NeZero n := ⟨hn.ne'⟩
  have := connectedSpace_sphere (E := F) n
  let o := (Module.finBasisOfFinrankEq ℝ F
    (Fact.out : finrank ℝ F = n + 1)).orientation.sphereOrientation
  exact (isComplementaryBall_sphereBall (n := n) (s 0)).nonempty_diffeomorph_connectedSum o he
    (isOpenEmbedding_sphereBall (n := n) (s 0)) hs de
    (isLocalDiffeomorph_sphereBall (n := n) (s 0) ∞)
    (isLocalDiffeomorph_neg_sphereBall_neg (n := n) (s 0) ∞) ds

end ConnectedSum
end TauCeti

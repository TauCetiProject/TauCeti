/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.HalfPlane
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth compactness up to a totally real boundary

For smooth Cauchy–Riemann data converging with all derivatives, the compactness theorem of
McDuff and Salamon (*J-holomorphic Curves and Symplectic Topology*, Theorem B.4.2 and
Remark B.4.3) gives smooth convergence on compact subsets up to the boundary. In half-plane
coordinates, derivatives at the real axis are taken within the closed upper part of the domain.

The finite-order theorem
`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane`
provides compactness at each order. A diagonal extraction retains convergence at all orders.
The finite-order limits agree on the domain by convergence of the values there, so their
derivatives within the domain agree even on its boundary.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For smoothly converging data in half-plane coordinates, a local compact image bound and a
local `Lᵖ` bound on weak derivatives, with `p > 2`, give a single subsequence converging with
all derivatives up to the real axis. The smooth limit solves the limiting equation and has
boundary values in the fixed space of the same isometric involution. -/
theorem exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane
    {p : ℝ≥0∞} (hp : 2 < p) {Ω : Opens ℂ}
    {R : V ≃ₗᵢ[ℝ] V} (hR : Involutive R) {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V}
    {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i : ℕ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i : ℕ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W.upperHalf (u n) D ∧
        eLpNorm D p (volume.restrict W.upperHalf) ≤ c) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∧
      IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) J₀ η₀ v ∧
      (∀ s : ℝ, (s : ℂ) ∈ Ω → R (v s) = v s) ∧
      ∀ i : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ i (u (φ n)) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
        (iteratedFDerivWithin ℝ i v ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) atTop
        ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  let H := (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}
  let P (k : ℕ) (l : Filter ℕ) := ∃ v : ℂ → V, ContDiffOn ℝ (k + 1 : ℕ) v H ∧
    IsWeakCauchyRiemannOn p H J₀ η₀ v ∧ (∀ s : ℝ, (s : ℂ) ∈ Ω → R (v s) = v s) ∧
    ∀ i ≤ k + 1, TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ i (u n) H)
      (iteratedFDerivWithin ℝ i v H) l H
  -- Extract for the entire finite jet so its zeroth component identifies the limit.
  obtain ⟨φ, hφ, hlim⟩ := extraction_forall_of_antitone (P := P)
    (fun _ _ _ hl ⟨v, hv, heq, hR, hconv⟩ ↦
      ⟨v, hv, heq, hR, fun i hi ↦ (hconv i hi).comp_tendsto (tendsto_id'.2 hl)⟩) fun k ψ hψ ↦ by
      obtain ⟨σ, v, hσ, hv, heq, hfix, hconv⟩ :=
        exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_halfPlane
          (ℓ := k + 1) (u := fun n ↦ u (ψ n)) hp (Nat.le_add_left 1 k) hR
          (fun n ↦ (hJ (ψ n)).of_le (by exact_mod_cast le_top))
          (fun n ↦ (hη (ψ n)).of_le (by exact_mod_cast le_top))
          (fun i _ ↦ (hJt i).comp_tendsto hψ.tendsto_atTop)
          (fun i _ ↦ (hηt i).comp_tendsto hψ.tendsto_atTop)
          (fun n ↦ hJ2 (ψ n)) (fun n ↦ hu (ψ n)) (fun n ↦ huR (ψ n)) (fun n ↦ hJR (ψ n))
          (fun K hKH hKc ↦ (hK K hKH hKc).imp fun _ h ↦ ⟨h.1, fun n ↦ h.2 (ψ n)⟩)
          (fun W hWc hWΩ ↦ (hd W hWc hWΩ).imp fun _ h n ↦ h (ψ n))
      exact ⟨σ, hσ, v, hv, heq, hfix, fun i hi ↦ tendstoLocallyUniformlyOn_map_iff.2 (hconv i hi)⟩
  choose v hv heq hfix hconv using hlim
  have hval (k : ℕ) : TendstoLocallyUniformlyOn u (v k) (map φ atTop) H := by
    apply (tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff (𝕜 := ℝ)).mp
    simpa only [iteratedFDerivWithin_zero_eq] using hconv k 0 (Nat.zero_le _)
  have hagree (k : ℕ) : EqOn (v k) (v 0) H := (hval k).unique (hval 0)
  refine ⟨φ, v 0, hφ, contDiffOn_infty.2 (fun k ↦ ?_), heq 0, hfix 0, fun k ↦ ?_⟩
  · exact ((hv k).of_le (by exact_mod_cast Nat.le_succ k)).congr (hagree k).symm
  · exact (tendstoLocallyUniformlyOn_map_iff.1 (hconv k k (Nat.le_succ k))).congr_right
      fun _ hz ↦ iteratedFDerivWithin_congr (hagree k) hz k

end TauCeti

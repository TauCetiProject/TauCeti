/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.SpectralPart
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
import Mathlib.Algebra.Algebra.Spectrum.Pi
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Normed.Operator.IdempotentRange
import TauCeti.LinearAlgebra.Matrix.Triangular.BlockHom

/-!
# Quantitative stability of Riesz idempotents

Let `U` be a set of complex numbers whose frontier misses the spectrum of an element `a` of a
complex Banach algebra, and let `P b` be the Riesz idempotent of the part of the spectrum of `b`
in `U`. An element `s` with `s a = b s` satisfies `s (P a) = (P b) s`. This file proves the
quantitative form of this fact: for all `b` near `a` and every `s`,
`‖s (P a) - (P b) s‖ ≤ c ‖s a - b s‖`
(`TauCeti.exists_eventually_norm_mul_rieszIdempotent_sub_rieszIdempotent_mul_le`).

For bounded operators `T` and `S`, the choice `s = P T` bounds `(P T - P S) (P T)` by the
restriction of `T - S` to the range of `P T`. So the gap between the spectral subspaces of `T` and
of a nearby operator `S` is at most a constant times the norm of `T - S` on the spectral subspace
of `T` alone (`ContinuousLinearMap.exists_eventually_gap_range_rieszIdempotent_le`). In the
approximation of eigenvalue problems this is what makes the error of the eigenspaces depend only on
how well the eigenvectors of `T` are approximated.

The first estimate follows from the continuity of Riesz idempotents. The map
`(x, y) ↦ !![x, 0; s x - y s, y]` is a homomorphism of algebras (`TauCeti.blockTriangularHom`), so
the Riesz idempotent of the block triangular matrix `!![a, 0; s a - b s, b]` has
`s (P a) - (P b) s` as its lower left entry. By continuity at `!![a, 0; 0, a]` this entry has norm
at most `1` when `b - a` and `s a - b s` are small, and it is linear in `s`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.3.
* N. J. Higham, *Functions of Matrices*, SIAM, 2008, Chapter 3, for functions of block triangular
  matrices.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} {U : Set ℂ}

open scoped Matrix.Norms.Operator

/-- The Riesz idempotent of a block triangular matrix `!![a, 0; s a - b s, b]`. -/
private theorem rieszIdempotent_blockTriangularHom {b : A}
    (ha : Disjoint (frontier U) (spectrum ℂ a)) (hb : Disjoint (frontier U) (spectrum ℂ b))
    (s : A) :
    rieszIdempotent (blockTriangularHom ℂ s (a, b))
        (spectrumClopensOf (blockTriangularHom ℂ s (a, b)) U) =
      blockTriangularHom ℂ s (rieszIdempotent a (spectrumClopensOf a U),
        rieszIdempotent b (spectrumClopensOf b U)) := by
  have hab : Disjoint (frontier U) (spectrum ℂ (a, b)) := by
    rw [Prod.spectrum_eq]
    exact ha.union_right hb
  have hcont : Continuous (blockTriangularHom ℂ s) :=
    Continuous.congr (f := fun x : A × A ↦ !![x.1, 0; s * x.1 - x.2 * s, x.2]) (by fun_prop)
      fun x ↦ (blockTriangularHom_apply ℂ s x).symm
  rw [← AlgHom.map_rieszIdempotent_spectrumClopensOf _ hcont hab]
  congr 1
  exact Prod.ext
    (AlgHom.map_rieszIdempotent_spectrumClopensOf (AlgHom.fst ℂ A A) continuous_fst hab)
    (AlgHom.map_rieszIdempotent_spectrumClopensOf (AlgHom.snd ℂ A A) continuous_snd hab)

/-- **Riesz idempotents almost intertwine what the elements almost intertwine.** Let the frontier
of `U` miss the spectrum of `a`, and let `P b` be the Riesz idempotent of the part of the spectrum
of `b` in `U`. There is a constant `c` such that `‖s (P a) - (P b) s‖ ≤ c ‖s a - b s‖` for all `b`
near `a` and every `s`. -/
theorem exists_eventually_norm_mul_rieszIdempotent_sub_rieszIdempotent_mul_le
    (h : Disjoint (frontier U) (spectrum ℂ a)) :
    ∃ c > 0, ∀ᶠ b in 𝓝 a, ∀ s : A,
      ‖s * rieszIdempotent a (spectrumClopensOf a U) -
        rieszIdempotent b (spectrumClopensOf b U) * s‖ ≤ c * ‖s * a - b * s‖ := by
  -- The Riesz idempotent of `!![a, 0; y, b]` is a continuous function of `(b, y)` at `(a, 0)`,
  -- where it is diagonal.
  let M : A × A → Matrix (Fin 2) (Fin 2) A := fun x ↦ !![a, 0; x.2, x.1]
  have hM : Continuous M := by fun_prop
  have hM₀ : M (a, 0) = blockTriangularHom ℂ 0 (a, a) := by simp [M]
  have hσ : Disjoint (frontier U) (spectrum ℂ (M (a, 0))) := by
    refine h.mono_right ((hM₀ ▸ AlgHom.spectrum_apply_subset _ _).trans ?_)
    rw [Prod.spectrum_eq, union_self]
  have hcont : ContinuousAt
      (fun x ↦ rieszIdempotent (M x) (spectrumClopensOf (M x) U) 1 0) (a, 0) :=
    ((continuous_id.matrix_elem 1 0).continuousAt.comp
      (continuousAt_rieszIdempotent_spectrumClopensOf hσ)).comp hM.continuousAt
  have hzero : rieszIdempotent (M (a, 0)) (spectrumClopensOf (M (a, 0)) U) 1 0 = 0 := by
    rw [hM₀, rieszIdempotent_blockTriangularHom h h]
    simp
  have hsmall := hcont.norm.eventually_lt_const (u := 1) (by simp [hzero])
  rw [nhds_prod_eq] at hsmall
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hsmall
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hq
  refine ⟨δ⁻¹, inv_pos.2 hδ, ?_⟩
  filter_upwards [hp, spectrum.eventually_disjoint_of_isClosed isClosed_frontier h] with b hb hbU s
  set X := s * rieszIdempotent a (spectrumClopensOf a U) -
    rieszIdempotent b (spectrumClopensOf b U) * s with hX
  -- Rescale `s` so that `s a - b s` is small.
  have key (t : ℝ) (ht : 0 ≤ t) (hts : t * ‖s * a - b * s‖ < δ) : t * ‖X‖ < 1 := by
    have hq' : q (((t : ℂ) • s) * a - b * ((t : ℂ) • s)) := hball <| by
      rw [dist_zero_right, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul]
      simpa [abs_of_nonneg ht] using hts
    have hlt := hpq hb hq'
    have hMs : M (b, ((t : ℂ) • s) * a - b * ((t : ℂ) • s)) =
        blockTriangularHom ℂ ((t : ℂ) • s) (a, b) := by simp only [M, blockTriangularHom_apply]
    rw [hMs, rieszIdempotent_blockTriangularHom h hbU] at hlt
    simpa [← smul_sub, norm_smul, abs_of_nonneg ht, ← hX] using hlt
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  by_contra! hlt
  have hXpos : 0 < ‖X‖ := by
    refine (norm_nonneg X).lt_of_ne fun h0 ↦ ?_
    rw [← h0, zero_mul] at hlt
    exact hlt.not_ge (norm_nonneg _)
  exact (key ‖X‖⁻¹ (by positivity) (by rwa [inv_mul_lt_iff₀ hXpos])).ne (inv_mul_cancel₀ hXpos.ne')

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The gap between spectral subspaces.** Let the frontier of `U` miss the spectrum of a bounded
operator `T`, and let `G` be the spectral subspace of `T` for `U`, the range of the Riesz idempotent
of the part of the spectrum in `U`. For all operators `S` near `T` in norm, the gap between `G` and
the spectral subspace of `S` for `U` is at most a constant times the norm of `T - S` on `G`. -/
theorem exists_eventually_gap_range_rieszIdempotent_le {T : E →L[ℂ] E} {U : Set ℂ}
    (h : Disjoint (frontier U) (spectrum ℂ T)) :
    ∃ c : ℝ, ∀ᶠ S in 𝓝 T, (rieszIdempotent T (spectrumClopensOf T U)).range.gap
        (rieszIdempotent S (spectrumClopensOf S U)).range ≤
      c * ‖(T - S) ∘L (rieszIdempotent T (spectrumClopensOf T U)).range.subtypeL‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_eventually_norm_mul_rieszIdempotent_sub_rieszIdempotent_mul_le h
  set P := rieszIdempotent T (spectrumClopensOf T U)
  have hP : IsIdempotentElem P := isIdempotentElem_rieszIdempotent _ _
  have hPT : P * T = T * P := (commute_rieszIdempotent T _).eq.symm
  refine ⟨2 * (c * ‖P.rangeRestrict‖), ?_⟩
  have hnear := (continuousAt_rieszIdempotent_spectrumClopensOf h).eventually
    (Metric.closedBall_mem_nhds _ (half_pos one_pos))
  filter_upwards [hbound, hnear] with S hS hPS
  rw [dist_comm, dist_eq_norm] at hPS
  refine (IsIdempotentElem.gap_range_le hP (isIdempotentElem_rieszIdempotent _ _)
    (by linarith)).trans ?_
  have h₁ := hS P
  rw [hPT, ← sub_mul, ← sub_mul] at h₁
  -- `P` factors through its range, so `(T - S) * P` only involves `T - S` there.
  have hfac : P.range.subtypeL ∘L P.rangeRestrict = P := subtypeL_comp_codRestrict _ _ _
  have h₂ : ‖(T - S) * P‖ ≤ ‖(T - S) ∘L P.range.subtypeL‖ * ‖P.rangeRestrict‖ := by
    conv_lhs => rw [mul_def, ← hfac, ← comp_assoc]
    exact opNorm_comp_le _ _
  have h₃ : (1 - ‖P - rieszIdempotent S (spectrumClopensOf S U)‖)⁻¹ ≤ 2 :=
    inv_le_of_inv_le₀ two_pos (by linarith)
  calc (1 - ‖P - rieszIdempotent S (spectrumClopensOf S U)‖)⁻¹ *
        ‖(P - rieszIdempotent S (spectrumClopensOf S U)) * P‖
      ≤ 2 * (c * (‖(T - S) ∘L P.range.subtypeL‖ * ‖P.rangeRestrict‖)) := by
        gcongr
        exact h₁.trans (by gcongr)
    _ = _ := by ring

end ContinuousLinearMap

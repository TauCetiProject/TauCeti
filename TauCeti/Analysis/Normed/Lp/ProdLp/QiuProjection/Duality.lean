/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp.Dual

/-!
# Conjugate duality for Qiu's projection

Qiu's two-point coordinate projection has the same norm on `ℓ^p_2(ℓ^q_2)` and
`ℓ^{p'}_2(ℓ^{q'}_2)`, over either the real or complex scalars, including all endpoints.
The matrix of this projection is symmetric for the bilinear coordinate pairing.
The isometric product dual pairing transfers each operator bound to the conjugate
mixed norm; applying this twice gives equality.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, §§2–3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 313–318.
-/

public section

noncomputable section

namespace TauCeti

open WithLp
open scoped ENNReal

variable {p q p' q' : ℝ≥0∞} (𝕜 : Type*) [RCLike 𝕜]
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
  [p'.HolderConjugate p] [q'.HolderConjugate q]

private theorem norm_qiuProjection_conjugate_le :
    ‖qiuProjection p' q' 𝕜‖ ≤ ‖qiuProjection p q 𝕜‖ := by
  let M := (ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).toLinearIsometry
  let R := (prodDualPairing 𝕜 𝕜 𝕜 q' q).comp (M.withLpProdMap q' M)
  let J := (prodDualPairing 𝕜 (WithLp q (𝕜 × 𝕜)) (WithLp q (𝕜 × 𝕜)) p' p).comp
    (R.withLpProdMap p' R)
  have hJ (a : WithLp p' (WithLp q' (𝕜 × 𝕜) × WithLp q' (𝕜 × 𝕜)))
      (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
      J a x = a.fst.fst * x.fst.fst + a.fst.snd * x.fst.snd +
        (a.snd.fst * x.snd.fst + a.snd.snd * x.snd.snd) := by
    simp [J, R, M, mul_comm]
  have htranspose a x : J (qiuProjection p' q' 𝕜 a) x = J a (qiuProjection p q 𝕜 x) := by
    simp only [hJ, qiuProjection_fst_fst, qiuProjection_fst_snd,
      qiuProjection_snd_fst, qiuProjection_snd_snd]
    ring
  have hbound a : ‖qiuProjection p' q' 𝕜 a‖ ≤ ‖qiuProjection p q 𝕜‖ * ‖a‖ := by
    rw [← J.norm_map (qiuProjection p' q' 𝕜 a)]
    have hcomp : J (qiuProjection p' q' 𝕜 a) = (J a).comp (qiuProjection p q 𝕜) :=
      ContinuousLinearMap.ext (htranspose a)
    rw [hcomp]
    calc
      ‖(J a).comp (qiuProjection p q 𝕜)‖ ≤ ‖J a‖ * ‖qiuProjection p q 𝕜‖ :=
        (J a).opNorm_comp_le _
      _ = ‖qiuProjection p q 𝕜‖ * ‖a‖ := by rw [J.norm_map, mul_comm]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) hbound

/-- Conjugating both mixed exponents preserves the norm of Qiu's coordinate projection.
The real and complex scalar fields and the endpoints `1` and `∞` are included. -/
theorem norm_qiuProjection_holderConjugate :
    ‖qiuProjection p' q' 𝕜‖ = ‖qiuProjection p q 𝕜‖ := by
  exact le_antisymm (norm_qiuProjection_conjugate_le 𝕜)
    (norm_qiuProjection_conjugate_le (p := p') (q := q') (p' := p) (q' := q) 𝕜)

end TauCeti

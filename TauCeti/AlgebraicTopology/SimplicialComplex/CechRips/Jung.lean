/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CechRips.Basic
import TauCeti.Analysis.InnerProductSpace.Jung

/-!
# The Vietoris–Rips lemma

In a real inner product space, every face of the Vietoris–Rips complex at scale `r` is a face of
the Čech complex at scale `√2 r`: by Jung's theorem
`TauCeti.exists_mem_convexHull_dist_le_div_sqrt_two`, a finite set of diameter at most `2 r` lies in
a closed ball of radius `√2 r`.

## Main results

* `TauCeti.ripsComplex_le_cechComplex_sqrt_two`: **the Vietoris–Rips lemma**,
  `Rips(r) ⊆ Čech(√2 r)` in every real inner product space.

## Attribution

Adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>), file
`CKSD/Geometry/Persistence/CechRips.lean` (`CKSD.cech_rips_inclusions`), with AI assistance
(Claude); restated here for the complexes of an indexed family
in any real inner product space.
-/

public section

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Vietoris–Rips lemma** in a real inner product space: `Rips(r) ⊆ Čech(√2 r)`. -/
theorem ripsComplex_le_cechComplex_sqrt_two (x : ι → E) (r : ℝ) :
    ripsComplex x r ≤ cechComplex x (Real.sqrt 2 * r) := by
  classical
  intro σ hσ
  obtain ⟨hσ, h⟩ := mem_ripsComplex.1 hσ
  obtain ⟨z, -, hz⟩ := exists_mem_convexHull_dist_le_div_sqrt_two (hσ.image x)
    (δ := 2 * r) (by simpa using h)
  refine mem_cechComplex.2
    ⟨hσ, z, fun a ha => (hz (x a) (Finset.mem_image_of_mem x ha)).trans_eq ?_⟩
  rw [mul_div_right_comm, Real.div_sqrt]

end TauCeti

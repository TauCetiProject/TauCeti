/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Complex.DeBranges.Kernel
import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# Isometric inclusions of de Branges spaces

Let `E` and `E'` be Hermite–Biehler functions such that every `F ∈ B(E)` is in `B(E')`, with the
same norm. The inclusion is then a linear isometry `B(E) → B(E')`
(`TauCeti.DeBrangesSpace.inclusion`), so it also preserves inner products. Its adjoint sends the
reproducing kernel `K'_w` of `B(E')` to the reproducing kernel `K_w` of `B(E)`
(`TauCeti.DeBrangesSpace.adjoint_inclusion_kerFun`); in particular `K_w(w) ≤ K'_w(w)`
(`TauCeti.DeBrangesSpace.re_deBrangesKernel_self_le`).

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968.
-/

public noncomputable section

open Complex
open scoped InnerProductSpace

namespace TauCeti.DeBrangesSpace

variable {E E' : ℂ → ℂ} [Fact (IsHermiteBiehler E)] [Fact (IsHermiteBiehler E')]
  (h : ∀ F, MemDeBranges E F → MemDeBranges E' F ∧ deBrangesNorm E' F = deBrangesNorm E F)

/-- **The isometric inclusion `B(E) → B(E')`**, when each function of `B(E)` is in `B(E')` with the
same norm. -/
def inclusion : DeBrangesSpace E →ₗᵢ[ℂ] DeBrangesSpace E' where
  toFun F := of (toFun F) (h _ (memDeBranges_toFun F)).1
  map_add' _ _ := toFun_injective (by simp)
  map_smul' _ _ := toFun_injective (by simp)
  norm_map' F := by
    simpa [norm_eq] using (h _ (memDeBranges_toFun F)).2

/-- The inclusion does not change the underlying entire function. -/
@[simp]
theorem toFun_inclusion (F : DeBrangesSpace E) : toFun (inclusion h F) = toFun F :=
  toFun_of _

/-- The inclusion `B(E) → B(E)` is the identity. -/
@[simp]
theorem inclusion_self (h : ∀ F, MemDeBranges E F → MemDeBranges E F ∧
    deBrangesNorm E F = deBrangesNorm E F) : inclusion h = LinearIsometry.id :=
  LinearIsometry.ext fun F ↦ toFun_injective (toFun_inclusion h F)

/-- The inclusions compose: `B(E) → B(E') → B(E'')` is the inclusion `B(E) → B(E'')`. -/
@[simp]
theorem inclusion_inclusion {E'' : ℂ → ℂ} [Fact (IsHermiteBiehler E'')]
    (h' : ∀ F, MemDeBranges E' F → MemDeBranges E'' F ∧ deBrangesNorm E'' F = deBrangesNorm E' F)
    (F : DeBrangesSpace E) :
    inclusion h' (inclusion h F) =
      inclusion (fun G hG ↦ ⟨(h' G (h G hG).1).1, (h' G (h G hG).1).2.trans (h G hG).2⟩) F :=
  toFun_injective (by simp)

/-- **The adjoint of the inclusion on reproducing kernels**: it sends the kernel function of
`B(E')` at `w` to that of `B(E)` at `w`. -/
theorem adjoint_inclusion_kerFun (w : ℂ) :
    ContinuousLinearMap.adjoint (inclusion h).toContinuousLinearMap
        (RKHS.kerFun (DeBrangesSpace E') w 1) =
      RKHS.kerFun (DeBrangesSpace E) w 1 :=
  ext_inner_right ℂ fun F ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, RKHS.kerFun_one_inner, RKHS.kerFun_one_inner,
      coe_eq_toFun, coe_eq_toFun, LinearIsometry.coe_toContinuousLinearMap, toFun_inclusion]

include h in
/-- The diagonal of the reproducing kernel increases along an isometric inclusion:
`K_w(w) ≤ K'_w(w)`. -/
theorem re_deBrangesKernel_self_le (w : ℂ) :
    (deBrangesKernel E w w).re ≤ (deBrangesKernel E' w w).re := by
  rw [← norm_kerFun_one_sq, ← norm_kerFun_one_sq, ofReal_re, ofReal_re,
    ← adjoint_inclusion_kerFun h]
  gcongr
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [LinearIsometryEquiv.norm_map]
  exact (inclusion h).norm_toContinuousLinearMap_le

end TauCeti.DeBrangesSpace

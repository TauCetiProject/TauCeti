/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.PedersenIdeal
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star

/-!
# The Pedersen ideal of `C₀(X, A)`

For a locally compact regular (for example, a locally compact Hausdorff) space `X` and a unital
C⋆-algebra `A`, the Pedersen ideal of `C₀(X, A)` consists exactly of the compactly supported
functions (`TauCeti.pedersenIdeal_zeroAtInfty`, `TauCeti.mem_pedersenIdeal_zeroAtInfty_iff`). For
`A = ℂ` this is the Pedersen ideal of the commutative C⋆-algebra `C₀(X, ℂ)`.

The compactly supported functions form a dense two-sided ideal, so they contain the Pedersen ideal;
this holds for every topological space `X` and needs no unit in `A`. Conversely, a compactly
supported `f` equals `f * cfcₙ φ u`, where `u` is a self-adjoint function equal to `1` on the
support of `f`, and `φ` vanishes near `0` and satisfies `φ 1 = 1`; and the Pedersen ideal contains
`cfcₙ φ u`.

The unit of `A` is needed for the second inclusion: if `X` is a point, every function has compact
support and `C₀(X, A)` is `A`, whose Pedersen ideal can be proper.

## Main declarations

* `TauCeti.pedersenIdeal_zeroAtInfty_le`: functions in the Pedersen ideal of `C₀(X, A)` have
  compact support, for every topological space `X` and every C⋆-algebra `A`.
* `TauCeti.pedersenIdeal_zeroAtInfty` and `TauCeti.mem_pedersenIdeal_zeroAtInfty_iff`: for unital
  `A`, the Pedersen ideal of `C₀(X, A)` is the ideal of compactly supported functions.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.5.2.5.
* G. K. Pedersen, *C⋆-Algebras and their Automorphism Groups*, 5.6.
-/

public section

open Filter Topology ZeroAtInftyContinuousMap
open scoped CStarAlgebra ZeroAtInfty

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- Every function in the Pedersen ideal of `C₀(X, A)` has compact support. -/
theorem pedersenIdeal_zeroAtInfty_le {A : Type*} [NonUnitalCStarAlgebra A] :
    pedersenIdeal C₀(X, A) ≤ compactlySupportedIdeal X A :=
  pedersenIdeal_le_of_dense dense_compactlySupportedIdeal

variable [LocallyCompactSpace X] [RegularSpace X] {A : Type*} [CStarAlgebra A]

/-- On a compact set `K`, some function in the Pedersen ideal of `C₀(X, A)` equals `1`. -/
private theorem exists_mem_pedersenIdeal_eqOn_one {K : Set X} (hK : IsCompact K) :
    ∃ e ∈ pedersenIdeal C₀(X, A), Set.EqOn e 1 K := by
  obtain ⟨ψ, hψ, -⟩ := hK.exists_zeroAtInfty_eqOn_one_norm_le_one (R := ℝ)
  have hu : IsSelfAdjoint (ψ.smulConst (1 : A)) := by
    ext x
    simp
  have hφ : (fun t : ℝ ↦ max (2 * t - 1) 0) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Iio_mem_nhds (one_half_pos (α := ℝ))] with t ht
    exact max_eq_right (by linarith [Set.mem_Iio.mp ht])
  refine ⟨_, cfcₙ_mem_pedersenIdeal hφ (ψ.smulConst (1 : A)), fun x hx ↦ ?_⟩
  -- Evaluation at `x` commutes with the functional calculus and sends `ψ.smulConst 1` to `1`.
  have hux : ψ.smulConst (1 : A) x = 1 := by simp [hψ hx]
  have h := (evalNonUnitalStarAlgHom ℂ A x).map_cfcₙ (fun t : ℝ ↦ max (2 * t - 1) 0)
    (ψ.smulConst (1 : A)) (hφ := map_continuous _) (hφa := hu.map _)
  rw [evalNonUnitalStarAlgHom_apply, evalNonUnitalStarAlgHom_apply, hux, cfcₙ_eq_cfc,
    cfc_apply_one] at h
  rw [h]
  norm_num

/-- For a unital C⋆-algebra `A`, the Pedersen ideal of `C₀(X, A)` is the ideal of compactly
supported functions. -/
@[simp]
theorem pedersenIdeal_zeroAtInfty :
    pedersenIdeal C₀(X, A) = compactlySupportedIdeal X A := by
  refine le_antisymm pedersenIdeal_zeroAtInfty_le fun f hf ↦ ?_
  obtain ⟨e, he, he1⟩ :=
    exists_mem_pedersenIdeal_eqOn_one (A := A) (mem_compactlySupportedIdeal.mp hf).isCompact
  have hfe : f * e = f := by
    ext x
    by_cases hx : x ∈ tsupport f
    · simp [he1 hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  exact hfe ▸ (pedersenIdeal C₀(X, A)).mul_mem_left f e he

/-- For a unital C⋆-algebra `A`, a function lies in the Pedersen ideal of `C₀(X, A)` exactly when
it has compact support. -/
theorem mem_pedersenIdeal_zeroAtInfty_iff {f : C₀(X, A)} :
    f ∈ pedersenIdeal C₀(X, A) ↔ HasCompactSupport f := by
  rw [pedersenIdeal_zeroAtInfty, mem_compactlySupportedIdeal]

end TauCeti

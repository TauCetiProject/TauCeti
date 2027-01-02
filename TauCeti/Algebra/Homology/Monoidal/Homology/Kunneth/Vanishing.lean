/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Homology.ModuleCat.Tensor.FlatHomology
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Vanishing of the homology of a tensor product in low degrees

Let `K` be a chain complex of modules over a commutative ring, indexed by `ℕ`. If `K` has flat terms
in the degrees below `n` and is exact in the degrees at most `n`, then `K ⊗ L` is exact in degree
`n` for every chain complex `L`. For a module in place of `L` this is
`ChainComplex.exactAt_mapHomologicalComplex_tensorRight_of_exactAt`. If all terms and the homology
of `K` are flat, the statement follows from the Künneth theorem
(`ChainComplex.isIso_homologyKunneth_of_flat_homology_left`); here nothing is assumed about the
terms of `K` in the degrees from `n` on, nor about its homology in the degrees above `n`.

## Main results

* `ChainComplex.exactAt_tensorObj_of_exactAt_left`: `K ⊗ L` is exact in degree `n`.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u

namespace ChainComplex

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℕ)
  {n : ℕ} (hX : ∀ p < n, Module.Flat R (K.X p)) (hK : ∀ p ≤ n, K.ExactAt p)

include hX hK

/-- If a chain complex `K` of modules has flat terms in the degrees below `n` and is exact in the
degrees at most `n`, then `K ⊗ L` is exact in degree `n` for every chain complex `L`. -/
theorem exactAt_tensorObj_of_exactAt_left (L : ChainComplex (ModuleCat.{u} R) ℕ) :
    (HomologicalComplex.tensorObj K L).ExactAt n := by
  -- `K ⊗ L` is by definition the total complex of a bicomplex, whose row `q` is by definition the
  -- complex `K ⊗ L_q`.
  refine HomologicalComplex₂.exactAt_total_of_rows _ n fun p q hpq ↦ ?_
  exact K.exactAt_mapHomologicalComplex_tensorRight_of_exactAt (fun i hi ↦ hX i (by omega))
    (fun i hi ↦ hK i (by omega)) (L.X q)

end ChainComplex

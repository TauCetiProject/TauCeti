/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetric

/-!
# Currying symmetric multilinear maps

Currying the last argument of a symmetric continuous multilinear map gives a symmetric map with
values in the continuous linear maps.

## Main results

* `ContinuousMultilinearMap.curryRight_mem_symmetric`: `f.curryRight` is symmetric if `f` is.
* `ContinuousMultilinearMap.curryRight_curryRight_apply_comm`: the last two arguments of a symmetric
  map, curried twice, may be exchanged.
-/

public section

open Equiv

namespace ContinuousMultilinearMap

variable {R M N : Type*} [NontriviallyNormedField R] [NormedAddCommGroup M] [NormedSpace R M]
  [NormedAddCommGroup N] [NormedSpace R N] {k : ℕ}

/-- **Currying the last argument of a symmetric map** gives a symmetric map with values in the
linear maps. -/
theorem curryRight_mem_symmetric {f : M [×(k + 1)]→L[R] N}
    (hf : f ∈ symmetric R M N (Fin (k + 1))) :
    f.curryRight ∈ symmetric R M (M →L[R] N) (Fin k) := by
  refine mem_symmetric.2 fun v σ ↦ ContinuousLinearMap.ext fun x ↦ ?_
  let e : Perm (Fin (k + 1)) := finSuccEquivLast.symm.permCongr (optionCongr σ)
  rw [curryRight_apply, curryRight_apply, ← mem_symmetric.1 hf (Fin.snoc v x) e]
  refine congrArg f (funext fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last => simp [e, permCongr_apply]
  | cast i => simp [e, permCongr_apply]

/-- The last two arguments of a symmetric map may be exchanged. -/
theorem curryRight_curryRight_apply_comm {f : M [×(k + 2)]→L[R] N}
    (hf : f ∈ symmetric R M N (Fin (k + 2))) (v : Fin k → M) (x y : M) :
    f.curryRight.curryRight v x y = f.curryRight.curryRight v y x := by
  simp only [curryRight_apply]
  rw [← mem_symmetric.1 hf _ (swap (Fin.last k).castSucc (Fin.last (k + 1)))]
  refine congrArg f (funext fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      rw [Function.comp_apply, swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, i.isLt.ne])
        (Fin.castSucc_lt_last _).ne]
      simp

end ContinuousMultilinearMap

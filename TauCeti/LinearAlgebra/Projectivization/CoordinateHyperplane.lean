/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.ExtendByZero

/-!
# The coordinate hyperplane of a projective space

Extension by zero along `Fin.castSucc` embeds `K^(n + 1)` in `K^(n + 2)` as the coordinate
hyperplane with vanishing last coordinate, `v ↦ Fin.snoc v 0`. The induced map
`ℙ(K^(n + 1)) → ℙ(K^(n + 2))`, `[v₀ : … : vₙ] ↦ [v₀ : … : vₙ : 0]`, hits exactly the points
orthogonal to the last basis vector `[e_(n+1)]`
(`Projectivization.range_map_extendByZero_castSucc`).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K : Type*} [Field K] {n : ℕ}

/-- The image of `ℙ(K^(n + 1))` in `ℙ(K^(n + 2))` under `[v] ↦ [v₀ : … : vₙ : 0]`, the map induced
by extension by zero along `Fin.castSucc`, consists of the points orthogonal to the last basis
vector `[e_(n+1)]`. -/
theorem range_map_extendByZero_castSucc :
    Set.range
        (map (Function.ExtendByZero.linearMap K K (Fin.castSucc : Fin (n + 1) → Fin (n + 2)))
          (Function.ExtendByZero.linearMap_injective K (Fin.castSucc_injective _))) =
      {x | x.orthogonal (mk K (Pi.single (Fin.last (n + 1)) 1) (by simp))} := by
  ext x
  induction x with | h v hv => ?_
  simp only [Set.mem_range, Set.mem_ofPred_eq, orthogonal_mk, dotProduct_single, mul_one]
  constructor
  · rintro ⟨y, hy⟩
    induction y with | h u hu => ?_
    rw [map_mk] at hy
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 hy.symm
    rw [← ha, Pi.smul_apply, Function.ExtendByZero.linearMap_castSucc_last, smul_zero]
  · intro h
    -- `v` is the extension by zero of its initial segment, since its last coordinate vanishes.
    have hv' : Function.ExtendByZero.linearMap K K Fin.castSucc (Fin.init v) = v := by
      rw [Function.ExtendByZero.linearMap_castSucc_apply, ← h, Fin.snoc_init_self]
    refine ⟨mk K (Fin.init v) fun h₀ ↦ hv ?_, ?_⟩
    · rw [← hv', h₀, map_zero]
    · rw [map_mk, mk_eq_mk_iff' K _ _ _ _]
      exact ⟨1, by rw [one_smul, hv']⟩

end Projectivization

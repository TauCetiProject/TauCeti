/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower

/-!
# Intertwining weight transfer and semilinear composition for linear maps

This file provides two general linear-algebra building blocks:

* **Eigenvalue transfer across intertwining maps**: if an injective `K`-linear map `J : M →ₗ[K] T`
  and a `k`-linear map `B : H →ₗ[k] T` intertwine an operator `A : M → M` with `τH : H → H` via
  `τ : T → T` at `v` and `ξ` with `J v = B ξ`, then `τH ξ = c • ξ` transfers to
  `A v = algebraMap k K c • v` (`LinearMap.apply_eq_smul_of_injective_intertwine`). When `J` is
  bijective, a family of operators `A : G → M → M` yields a unique lift `v` with `J v = B ξ` and
  `A g v = algebraMap k K (c g) • v`
  (`LinearMap.existsUnique_apply_eq_smul_of_bijective_intertwine`).
* **Semilinear composition through a comparison equivalence**: given `J : M →ₗ[K] T`,
  `B : H ≃ₗ[k] T`, `r : H →ₗ[k] P`, and a ring homomorphism `ε : R₀ →+* k` compatible with the
  scalar actions on `K`, the composite `r ∘ B⁻¹ ∘ J` is `ε`-semilinear
  (`LinearMap.semilinearCompSymm`, `LinearMap.semilinearCompSymm_apply`) and commutes with
  compatible pullbacks (`LinearMap.semilinearCompSymm_apply_eq`).

## Provenance

* Extracted from the abstract linear-algebra core of `New.Variety.exists_hasHodgeTateWeight` in
  `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicComparison/HodgeTate/PeriodMap.lean`.
-/

public section

namespace LinearMap

section WeightTransfer

variable {K k M T H : Type*}
  [Semiring K] [CommSemiring k] [Algebra k K]
  [AddCommMonoid M] [Module K M]
  [AddCommMonoid T] [Module K T] [Module k T] [IsScalarTower k K T]
  [AddCommMonoid H] [Module k H]

/-- If an injective `K`-linear map `J : M →ₗ[K] T` satisfies `J (A v) = τ (J v)`, a `k`-linear map
`B : H →ₗ[k] T` satisfies `B (τH ξ) = τ (B ξ)`, `J v = B ξ`, and `τH ξ = c • ξ`, then
`A v = algebraMap k K c • v`. -/
theorem apply_eq_smul_of_injective_intertwine (J : M →ₗ[K] T) (hJ_inj : Function.Injective J)
    (B : H →ₗ[k] T) (A : M → M) (τ : T → T) (τH : H → H) (c : k) (v : M) (ξ : H)
    (hJ_eq : J (A v) = τ (J v)) (hB_eq : B (τH ξ) = τ (B ξ))
    (hv : J v = B ξ) (hξ : τH ξ = c • ξ) :
    A v = algebraMap k K c • v := by
  apply hJ_inj
  rw [hJ_eq, hv, ← hB_eq, hξ, B.map_smul, ← hv, ← algebraMap_smul K c (J v), J.map_smul]

/-- For a bijective `K`-linear map `J : M →ₗ[K] T` intertwining a family `A : G → M → M` with
`τ : G → T → T`, any `ξ : H` satisfying `B (τH g ξ) = τ g (B ξ)` and `τH g ξ = c g • ξ` lifts
uniquely to `v : M` with `J v = B ξ` and `A g v = algebraMap k K (c g) • v`. -/
theorem existsUnique_apply_eq_smul_of_bijective_intertwine {G : Type*}
    (J : M →ₗ[K] T) (hJ_bij : Function.Bijective J)
    (B : H →ₗ[k] T) (A : G → M → M) (τ : G → T → T) (τH : G → H → H) (c : G → k) (ξ : H)
    (hJ_eq : ∀ (g : G) (m : M), J (A g m) = τ g (J m))
    (hB_eq : ∀ g : G, B (τH g ξ) = τ g (B ξ))
    (hξ : ∀ g : G, τH g ξ = c g • ξ) :
    ∃! v : M, J v = B ξ ∧ ∀ g : G, A g v = algebraMap k K (c g) • v := by
  obtain ⟨v, hv⟩ := hJ_bij.surjective (B ξ)
  refine ⟨v, ⟨hv, fun g ↦ J.apply_eq_smul_of_injective_intertwine hJ_bij.injective B (A g) (τ g)
    (τH g) (c g) v ξ (hJ_eq g v) (hB_eq g) hv (hξ g)⟩, ?_⟩
  rintro w ⟨hw, -⟩
  exact hJ_bij.injective (hw.trans hv.symm)

end WeightTransfer

section SemilinearCompSymm

variable {R₀ K k M T H P : Type*}
  [CommSemiring R₀] [Semiring K] [Algebra R₀ K]
  [CommSemiring k] [Algebra k K]
  [AddCommMonoid M] [Module K M] [Module R₀ M] [IsScalarTower R₀ K M]
  [AddCommMonoid T] [Module K T] [Module k T] [IsScalarTower k K T]
  [AddCommMonoid H] [Module k H]
  [AddCommMonoid P] [Module k P]

/-- Given `J : M →ₗ[K] T`, `B : H ≃ₗ[k] T`, `r : H →ₗ[k] P`, and a ring homomorphism `ε : R₀ →+* k`
compatible with the algebras over `K`, the composite `r ∘ B⁻¹ ∘ J` is `ε`-semilinear. -/
def semilinearCompSymm (J : M →ₗ[K] T) (B : H ≃ₗ[k] T) (r : H →ₗ[k] P)
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z) :
    M →ₛₗ[ε] P where
  toFun m := r (B.symm (J m))
  map_add' x y := by rw [J.map_add, B.symm.map_add, r.map_add]
  map_smul' z m := by
    rw [← algebraMap_smul K z m, J.map_smul, ← hε z, algebraMap_smul, B.symm.map_smul, r.map_smul]

@[simp]
theorem semilinearCompSymm_apply (J : M →ₗ[K] T) (B : H ≃ₗ[k] T) (r : H →ₗ[k] P)
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z) (m : M) :
    J.semilinearCompSymm B r ε hε m = r (B.symm (J m)) :=
  (rfl)

/-- Naturality of `semilinearCompSymm`: if `J_Y v = B_Y ξ` and maps `u_M, u_T, u_H, u_P` intertwine
`(J_Y, J_W)`, `(B_Y, B_W)`, and `(r_Y, r_W)` at `v` and `ξ`, then
`semilinearCompSymm J_W B_W r_W ε hε (u_M v) = u_P (r_Y ξ)`. -/
theorem semilinearCompSymm_apply_eq {M_Y T_Y H_Y P_Y : Type*}
    (J_W : M →ₗ[K] T) (B_W : H ≃ₗ[k] T) (r_W : H →ₗ[k] P)
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z)
    (J_Y : M_Y → T_Y) (B_Y : H_Y → T_Y) (r_Y : H_Y → P_Y)
    (u_M : M_Y → M) (u_T : T_Y → T) (u_H : H_Y → H) (u_P : P_Y → P)
    (v : M_Y) (ξ : H_Y)
    (hv : J_Y v = B_Y ξ)
    (huJ : J_W (u_M v) = u_T (J_Y v))
    (huB : B_W (u_H ξ) = u_T (B_Y ξ))
    (hur : r_W (u_H ξ) = u_P (r_Y ξ)) :
    J_W.semilinearCompSymm B_W r_W ε hε (u_M v) = u_P (r_Y ξ) := by
  rw [semilinearCompSymm_apply, huJ, hv, ← huB, B_W.symm_apply_apply, hur]

end SemilinearCompSymm

end LinearMap

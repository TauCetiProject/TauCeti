/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
import TauCeti.Algebra.CharP.Unipotent

/-!
# Functions with the diagonal action

For a group `G` acting on a set `Y` and distributively on an abelian group `W`, the functions
`Y → W` with the diagonal action `(g • f) y = g • f (g⁻¹ • y)` form the type synonym
`TauCeti.DiagonalFun Y W`, with the topology of pointwise convergence. The constants embed `W`
equivariantly (`TauCeti.DiagonalFun.const`). If a prime `ℓ` kills `W`, `w ↦ z • w - w` is injective
on `W` and a power `z ^ ℓ ^ j` fixes `Y` pointwise, then `f ↦ z • f - f` is injective on the
functions (`TauCeti.DiagonalFun.smul_sub_injective`). In the Greenberg–Wiles count of Selmer
groups, these modules embed a module into a Higman-projective one of the same kind.

## Main definitions

* `TauCeti.DiagonalFun Y W`, `TauCeti.DiagonalFun.equiv`, `TauCeti.DiagonalFun.const`.

## Main results

* `TauCeti.DiagonalFun.equiv_smul_apply`: the diagonal action.
* `TauCeti.DiagonalFun.const_injective`, `TauCeti.DiagonalFun.isEmbedding_const`.
* `TauCeti.DiagonalFun.smul_eq_self`, `TauCeti.DiagonalFun.smul_sub_injective`.

## Provenance

Adapted from `New.DiscreteModule.diagonalPermModule` and
`New.DiscreteModule.FiniteKilledFixedInj.diagonalPermModule` in
`src/Lib/General/Algebra/CartanMap.lean` of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0), which descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC). There `Y` is a quotient of `G` by an open normal subgroup.
-/

public section

namespace TauCeti

/-- Functions `Y → W`, to be given the diagonal action of a group acting on `Y` and `W`. -/
@[expose] def DiagonalFun (Y W : Type*) : Type _ := Y → W

namespace DiagonalFun

variable {G Y W : Type*}

instance [AddCommGroup W] : AddCommGroup (DiagonalFun Y W) :=
  inferInstanceAs (AddCommGroup (Y → W))

instance [TopologicalSpace W] : TopologicalSpace (DiagonalFun Y W) :=
  inferInstanceAs (TopologicalSpace (Y → W))

instance [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] :
    IsTopologicalAddGroup (DiagonalFun Y W) :=
  inferInstanceAs (IsTopologicalAddGroup (Y → W))

instance [Finite Y] [Finite W] : Finite (DiagonalFun Y W) :=
  inferInstanceAs (Finite (Y → W))

variable [AddCommGroup W]

/-- The identification of `DiagonalFun Y W` with the functions `Y → W`. -/
def equiv : DiagonalFun Y W ≃+ (Y → W) := AddEquiv.refl _

variable [Group G] [MulAction G Y] [DistribMulAction G W]

instance : DistribMulAction G (DiagonalFun Y W) where
  smul g f := equiv.symm fun y ↦ g • equiv f (g⁻¹ • y)
  one_smul f := equiv.injective <| funext fun y ↦ by
    change (1 : G) • equiv f ((1 : G)⁻¹ • y) = equiv f y
    rw [inv_one, one_smul, one_smul]
  mul_smul g h f := equiv.injective <| funext fun y ↦ by
    change (g * h) • equiv f ((g * h)⁻¹ • y) = g • (h • equiv f (h⁻¹ • g⁻¹ • y))
    rw [mul_inv_rev, mul_smul, mul_smul]
  smul_zero g := equiv.injective <| funext fun y ↦ by
    change g • (0 : W) = 0
    exact smul_zero g
  smul_add g f f' := equiv.injective <| funext fun y ↦ by
    change g • (equiv f (g⁻¹ • y) + equiv f' (g⁻¹ • y)) =
      g • equiv f (g⁻¹ • y) + g • equiv f' (g⁻¹ • y)
    exact smul_add _ _ _

/-- The diagonal action: `(g • f) y = g • f (g⁻¹ • y)`. -/
theorem equiv_smul_apply (g : G) (f : DiagonalFun Y W) (y : Y) :
    equiv (g • f) y = g • equiv f (g⁻¹ • y) :=
  (rfl)

/-- The constant functions, an equivariant map from `W`. -/
def const : W →+[G] DiagonalFun Y W where
  toFun w := equiv.symm fun _ ↦ w
  map_zero' := (rfl)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

/-- A constant function takes its value everywhere. -/
@[simp]
theorem equiv_const_apply (w : W) (y : Y) : equiv (const (G := G) w) y = w :=
  (rfl)

/-- On a nonempty set, the constants are injective. -/
theorem const_injective [Nonempty Y] : Function.Injective (const (G := G) (Y := Y) (W := W)) :=
  fun w w' h ↦ by
    obtain ⟨y⟩ := ‹Nonempty Y›
    simpa using congrFun (congrArg equiv h) y

/-- On a nonempty set, the constants are a topological embedding. -/
theorem isEmbedding_const [TopologicalSpace W] [Nonempty Y] :
    Topology.IsEmbedding (const (G := G) (Y := Y) (W := W)) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact Topology.IsEmbedding.of_comp (continuous_pi fun _ ↦ continuous_id) (continuous_apply y)
    Topology.IsEmbedding.id

/-- An element fixing `Y` and `W` pointwise fixes the functions. -/
theorem smul_eq_self {g : G} (hY : ∀ y : Y, g • y = y) (hW : ∀ w : W, g • w = w)
    (f : DiagonalFun Y W) : g • f = f :=
  equiv.injective <| funext fun y ↦ by
    rw [equiv_smul_apply, hW, inv_smul_eq_iff.2 (hY y).symm]

/-- If `ℓ` kills `W`, `w ↦ z • w - w` is injective on `W` and `z ^ ℓ ^ j` fixes `Y` pointwise, then
`f ↦ z • f - f` is injective on the functions. -/
theorem smul_sub_injective {ℓ : ℕ} (hℓ : ℓ.Prime) (hkill : ∀ w : W, ℓ • w = 0) {z : G} {j : ℕ}
    (hY : ∀ y : Y, z ^ ℓ ^ j • y = y) (hinj : Function.Injective fun w : W ↦ z • w - w) :
    Function.Injective fun f : DiagonalFun Y W ↦ z • f - f := by
  let T : AddMonoid.End W := DistribSMul.toAddMonoidHom W z
  have hT : Function.Injective ⇑(T - 1 : AddMonoid.End W) := hinj
  have hTj := AddMonoid.End.injective_pow_prime_pow_sub_one hℓ hkill hT j
  -- the map is additive, so it suffices that its kernel is trivial
  refine (injective_iff_map_eq_zero
    ((DistribSMul.toAddMonoidHom (DiagonalFun Y W) z) - AddMonoidHom.id _)).2 fun f hf ↦ ?_
  have hfix : z • f = f := sub_eq_zero.1 hf
  have hfixj : z ^ ℓ ^ j • f = f := by
    induction ℓ ^ j with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
  refine equiv.injective (funext fun y ↦ hTj ?_)
  have hy := congrFun (congrArg equiv hfixj) y
  rw [equiv_smul_apply, inv_smul_eq_iff.2 (hY y).symm] at hy
  change (T ^ ℓ ^ j) (equiv f y) - equiv f y = (T ^ ℓ ^ j) 0 - 0
  rw [map_zero, sub_zero, sub_eq_zero, AddMonoid.End.coe_pow]
  -- `T` is multiplication by `z`
  have hTz : ⇑T = (z • ·) := rfl
  rw [hTz, smul_iterate]
  exact hy

end DiagonalFun

end TauCeti

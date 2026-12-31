/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AlternatingMap
public import TauCeti.Algebra.Lie.ExteriorPower

/-!
# The exterior powers of a Lie module

A Lie algebra `L` acting on a module `M` acts on each exterior power `⋀ᵏ M` by derivations: `x`
acts on a decomposable wedge one factor at a time,
`⁅x, m₁ ∧ ⋯ ∧ mₖ⁆ = ∑ i, m₁ ∧ ⋯ ∧ ⁅x, mᵢ⁆ ∧ ⋯ ∧ mₖ`. This is the action
`exteriorPower.lieMap k (LieModule.toEnd R L M x)` of the endomorphism `⁅x, -⁆` of `M`. It is a
scoped instance, like the action `ExteriorAlgebra.LieAction.instLieRingModule` on the whole exterior
algebra: an exterior power can carry other `L`-module structures.

The universal property of `⋀ᵏ M` is `L`-equivariant: `exteriorPower.alternatingMapLinearEquiv` is an
isomorphism of Lie modules from the alternating maps `Mᵏ → N` to the linear maps `⋀ᵏ M → N`
(`exteriorPower.LieAction.alternatingMapLieModuleEquiv`). So the homomorphisms of Lie modules
`⋀ᵏ M → N` are the `L`-invariant alternating maps.

## Main definitions

* `exteriorPower.LieAction.instLieRingModule`, `exteriorPower.LieAction.instLieModule`: the
  scoped Lie module structure of `⋀ᵏ M`.
* `exteriorPower.LieAction.alternatingMapLieModuleEquiv`: the universal property of `⋀ᵏ M` as an
  isomorphism of Lie modules.

## Main results

* `exteriorPower.LieAction.lie_ιMulti`: the action on a decomposable wedge.
* `exteriorPower.LieAction.lie_exteriorPower_zero`: the action on `⋀⁰ M` is trivial.

## References

* J. Dixmier, *Enveloping Algebras*, §1.2.14.
-/

public section

namespace exteriorPower.LieAction

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
  (L : Type*) [LieRing L] [LieAlgebra R L] [LieRingModule L M] [LieModule R L M] (k : ℕ)

/-- **The exterior powers of a Lie module.** `L` acts on `⋀ᵏ M` through the derivations
`exteriorPower.lieMap k (LieModule.toEnd R L M x)` extending its action on `M`. Scoped, like
`ExteriorAlgebra.LieAction.instLieRingModule`: an exterior power can carry other `L`-module
structures. -/
noncomputable scoped instance instLieRingModule : LieRingModule L (⋀[R]^k M) :=
  LieRingModule.compLieHom _ ((exteriorPower.lieMap k).comp (LieModule.toEnd R L M))

/-- The exterior powers of a Lie module are Lie modules over the base ring. -/
noncomputable scoped instance instLieModule : LieModule R L (⋀[R]^k M) :=
  LieModule.compLieHom _ _

variable {R M L k}

/-- The action of `x` on `⋀ᵏ M` is the action of the endomorphism `⁅x, -⁆` of `M`. -/
theorem lie_def (x : L) (y : ⋀[R]^k M) :
    ⁅x, y⁆ = exteriorPower.lieMap k (LieModule.toEnd R L M x) y :=
  rfl

/-- `L` acts on a decomposable wedge one factor at a time. -/
@[simp]
theorem lie_ιMulti (x : L) (v : Fin k → M) :
    ⁅x, exteriorPower.ιMulti R k v⁆ =
      ∑ i, exteriorPower.ιMulti R k (Function.update v i ⁅x, v i⁆) := by
  simp [lie_def]

/-- `L` acts trivially on `⋀⁰ M`. -/
@[simp]
theorem lie_exteriorPower_zero (x : L) (t : ⋀[R]^0 M) : ⁅x, t⁆ = 0 := by
  obtain ⟨r, rfl⟩ := (exteriorPower.zeroEquiv R M).symm.surjective t
  simp [lie_def, exteriorPower.zeroEquiv_symm_apply]

variable {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- **The universal property of `⋀ᵏ M` is an isomorphism of Lie modules** from the alternating
maps `Mᵏ → N` to the linear maps `⋀ᵏ M → N`: the linear map of the bracket of `x` with an
alternating map is the bracket of `x` with its linear map. The underlying linear equivalence is
`exteriorPower.alternatingMapLinearEquiv`. -/
noncomputable def alternatingMapLieModuleEquiv :
    (M [⋀^Fin k]→ₗ[R] N) ≃ₗ⁅R,L⁆ (⋀[R]^k M →ₗ[R] N) :=
  { exteriorPower.alternatingMapLinearEquiv with
    map_lie' := by
      intros
      ext
      simp }

@[simp]
theorem alternatingMapLieModuleEquiv_apply (ω : M [⋀^Fin k]→ₗ[R] N) :
    alternatingMapLieModuleEquiv (L := L) ω = exteriorPower.alternatingMapLinearEquiv ω :=
  (rfl)

@[simp]
theorem alternatingMapLieModuleEquiv_symm_apply (g : ⋀[R]^k M →ₗ[R] N) :
    (alternatingMapLieModuleEquiv (L := L)).symm g =
      exteriorPower.alternatingMapLinearEquiv.symm g :=
  (rfl)

end exteriorPower.LieAction

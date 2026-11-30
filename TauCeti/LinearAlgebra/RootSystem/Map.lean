/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Pushforward of a root pairing along linear equivalences

This file supplies evaluation rules for Mathlib's `RootPairing.map`, packages `(e, f, g⁻¹)` as the
canonical equivalence `RootPairing.equivMap : P.Equiv (P.map e f g)`, transports
`RootPairing.IsValuedIn` (hence `RootPairing.IsCrystallographic`) and `RootPairing.IsReduced` to
`P.map e f g`, and specializes to `RootPairing.mapDual` and `RootPairing.equivMapDual` on
`Module.Dual R M₂`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace RootPairing

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]

section Map

variable (P : RootPairing ι R M N) (e : ι ≃ ι₂) (f : M ≃ₗ[R] M₂) (g : N ≃ₗ[R] N₂)

/-- The bilinear pairing of `P.map e f g` pulls back along `f.symm` and `g.symm`. -/
@[simp] theorem toLinearMap_map (x : M₂) (y : N₂) :
    (P.map e f g).toLinearMap x y = P.toLinearMap (f.symm x) (g.symm y) := (rfl)

/-- Each root of `P.map e f g` is the image under `f` of the preimage root of `P`. -/
@[simp] theorem root_map (i : ι₂) : (P.map e f g).root i = f (P.root (e.symm i)) := (rfl)

/-- Each coroot of `P.map e f g` is the image under `g` of the preimage coroot of `P`. -/
@[simp] theorem coroot_map (i : ι₂) : (P.map e f g).coroot i = g (P.coroot (e.symm i)) := (rfl)

/-- Reflections of `P.map e f g` conjugate the reflection permutations of `P` by `e`. -/
@[simp] theorem reflectionPerm_map (i j : ι₂) :
    (P.map e f g).reflectionPerm i j = e (P.reflectionPerm (e.symm i) (e.symm j)) := (rfl)

-- Not `@[simp]`: `RootPairing.coroot'` is an `abbrev` for `toLinearMap.flip ∘ coroot`, so
-- `simp` already unfolds and proves this via `LinearMap.flip_apply`, `coroot_map`, and
-- `toLinearMap_map` (`simpNF`).
/-- Coroot functionals of `P.map e f g` pull back along `e.symm` and `f.symm`. -/
theorem coroot'_map (i : ι₂) (x : M₂) :
    (P.map e f g).coroot' i x = P.coroot' (e.symm i) (f.symm x) := by simp [coroot']

/-- The canonical equivalence `P.Equiv (P.map e f g)` carrying roots along `f`, coroots
contravariantly along `g.symm`, and indices along `e`. -/
def equivMap : P.Equiv (P.map e f g) where
  weightMap := f.toLinearMap
  coweightMap := g.symm.toLinearMap
  indexEquiv := e
  weight_coweight_transpose := by ext; simp
  root_weightMap := by ext; simp
  coroot_coweightMap := by ext; simp
  bijective_weightMap := f.bijective
  bijective_coweightMap := g.symm.bijective

/-- The weight map of `equivMap` applies `f`. -/
@[simp] theorem weightMap_equivMap_apply (x : M) : (P.equivMap e f g).weightMap x = f x := (rfl)

/-- The weight equivalence of `equivMap` is `f`. -/
@[simp] theorem weightEquiv_equivMap : (P.equivMap e f g).weightEquiv = f :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The contravariant coweight map of `equivMap` applies `g.symm`. -/
@[simp] theorem coweightMap_equivMap_apply (y : N₂) :
    (P.equivMap e f g).coweightMap y = g.symm y := (rfl)

/-- The contravariant coweight equivalence of `equivMap` is `g.symm`. -/
@[simp] theorem coweightEquiv_equivMap : (P.equivMap e f g).coweightEquiv = g.symm :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The index equivalence of `equivMap` is `e`. -/
@[simp] theorem indexEquiv_equivMap : (P.equivMap e f g).indexEquiv = e := (rfl)

/-- Pushing a root pairing forward along linear equivalences preserves coefficient-valuedness, and
in particular `RootPairing.IsCrystallographic`. -/
instance instIsValuedInMap (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.map e f g).IsValuedIn S :=
  (P.equivMap e f g).toHom.isValuedIn S

/-- Pushing a reduced root pairing forward along linear equivalences preserves reducedness. -/
instance instIsReducedMap [P.IsReduced] : (P.map e f g).IsReduced :=
  (P.equivMap e f g).toHom.isReduced f.injective

end Map

section MapDual

variable {ι ι₂ R M N M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂]
  (P : RootPairing ι R M N) (e : ι ≃ ι₂) (f : M ≃ₗ[R] M₂)

/-- Transport a root pairing along `e : ι ≃ ι₂` and `f : M ≃ₗ[R] M₂` onto `M₂` paired with its
linear dual `Module.Dual R M₂` by evaluation. -/
noncomputable def mapDual : RootPairing ι₂ R M₂ (Module.Dual R M₂) :=
  P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)

instance [P.IsRootSystem] : (P.mapDual e f).IsRootSystem :=
  inferInstanceAs (P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)).IsRootSystem

instance [P.IsReduced] : (P.mapDual e f).IsReduced :=
  inferInstanceAs (P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)).IsReduced

instance (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.mapDual e f).IsValuedIn S :=
  inferInstanceAs ((P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)).IsValuedIn S)

@[simp] theorem mapDual_toLinearMap : (P.mapDual e f).toLinearMap = Module.Dual.eval R M₂ := by
  ext x φ; simp [mapDual, RootPairing.map]
theorem mapDual_toLinearMap_apply (x : M₂) (φ : Module.Dual R M₂) :
    (P.mapDual e f).toLinearMap x φ = φ x := by simp
@[simp] theorem mapDual_root_apply (i : ι₂) :
    (P.mapDual e f).root i = f (P.root (e.symm i)) := by rfl
@[simp] theorem mapDual_coroot (i : ι₂) :
    (P.mapDual e f).coroot i = (P.coroot' (e.symm i)).comp f.symm.toLinearMap := by
  ext x; simp [mapDual, RootPairing.map, coroot']
theorem mapDual_coroot_apply (i : ι₂) (x : M₂) :
    (P.mapDual e f).coroot i x = P.coroot' (e.symm i) (f.symm x) := by simp

/-- The canonical equivalence of root pairings from `P` to `P.mapDual e f`. -/
noncomputable def equivMapDual : P.Equiv (P.mapDual e f) :=
  P.equivMap e f (P.flip.toPerfPair.trans f.symm.dualMap)

@[simp] theorem equivMapDual_weightMap : (P.equivMapDual e f).weightMap = f.toLinearMap :=
  LinearMap.ext (P.weightMap_equivMap_apply e f _)
@[simp] theorem equivMapDual_weightEquiv : (P.equivMapDual e f).weightEquiv = f :=
  P.weightEquiv_equivMap e f _
@[simp] theorem equivMapDual_coweightMap : (P.equivMapDual e f).coweightMap =
    (P.flip.toPerfPair.trans f.symm.dualMap).symm.toLinearMap :=
  LinearMap.ext (P.coweightMap_equivMap_apply e f _)
@[simp] theorem equivMapDual_indexEquiv : (P.equivMapDual e f).indexEquiv = e :=
  P.indexEquiv_equivMap e f _

end MapDual

end RootPairing

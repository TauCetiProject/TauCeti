/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.RepresentationTheory.GaloisDescent.Discrete
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Hilbert 90 for the general linear group

Let a finite group `G` act faithfully on a field `L` by ring automorphisms. Every cocycle of `G`
with values in `GL n L`, for the entrywise action, is a coboundary. A cocycle twists the entrywise
action on `n → L` into a semilinear action. The invariant vectors of that action span `n → L`, and
a basis of invariant vectors gives the columns of the matrix that splits the cocycle.

The same proof gives the statement for the locally constant cocycles of the Galois group of a
Galois extension `L/k`, finite or infinite: the twisted action is then smooth, and its invariant
vectors span `n → L` by Galois descent.

## Main results

* `TauCeti.GaloisDescent.exists_mul_map_eq_of_generalLinearGroup_cocycle`: Hilbert 90 for `GL n L`
  and a finite group.
* `TauCeti.GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle`:
  Hilbert 90 for `GL n L` and a Galois extension `L/k`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1, Proposition 3.
-/

public section

namespace TauCeti.GaloisDescent

open Matrix Topology

section TwistedRepresentation

variable {G L n : Type*} [Group G] [Field L] [MulSemiringAction G L] [Fintype n] [DecidableEq n]
  {c : G → GL n L}

private theorem coe_mul_of_cocycle
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h)) (g h : G) :
    (c (g * h) : Matrix n n L) =
      c g * (c h : Matrix n n L).map (MulSemiringAction.toRingHom G L g) := by
  rw [hc, Units.val_mul]
  ext i j
  simp

private theorem apply_one_of_cocycle
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h)) : c 1 = 1 := by
  have h : c 1 = c 1 * c 1 := by
    ext i j
    simpa [Matrix.mul_apply] using congrFun₂ (coe_mul_of_cocycle hc 1 1) i j
  exact left_eq_mul.mp h

/-- The semilinear action `g ↦ (v ↦ c g *ᵥ (g • v))` on `n → L`, twisted by the cocycle `c`. -/
private def twistedRepresentation (R : Type*) [CommRing R] [Algebra R L] [SMulCommClass G R L]
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h)) :
    Representation R G (n → L) where
  toFun g :=
    { toFun v := (c g : Matrix n n L) *ᵥ (g • v)
      map_add' v w := by rw [smul_add, mulVec_add]
      map_smul' r v := by rw [smul_comm g r v, mulVec_smul, RingHom.id_apply] }
  map_one' := LinearMap.ext fun v ↦ by simp [apply_one_of_cocycle hc]
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ ?_
    have hmap : g • ((c h : Matrix n n L) *ᵥ (h • v)) =
        (c h : Matrix n n L).map (MulSemiringAction.toRingHom G L g) *ᵥ ((g * h) • v) := by
      ext i
      simp [mulVec, dotProduct, Finset.smul_sum, mul_smul]
    simp [coe_mul_of_cocycle hc, hmap, mulVec_mulVec]

private theorem twistedRepresentation_apply (R : Type*) [CommRing R] [Algebra R L]
    [SMulCommClass G R L]
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h)) (g : G) (v : n → L) :
    twistedRepresentation R hc g v = (c g : Matrix n n L) *ᵥ (g • v) := rfl

private theorem twistedRepresentation_smul (R : Type*) [CommRing R] [Algebra R L]
    [SMulCommClass G R L]
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h))
    (g : G) (a : L) (v : n → L) :
    twistedRepresentation R hc g (a • v) = (g • a) • twistedRepresentation R hc g v := by
  rw [twistedRepresentation_apply, twistedRepresentation_apply, ← mulVec_smul]
  congr 1
  ext i
  simp

/-- If the invariant vectors of the twisted action span `n → L`, the cocycle is a coboundary: a
basis of invariant vectors gives the columns of the required matrix. -/
private theorem exists_mul_map_eq_of_span_eq_top (R : Type*) [CommRing R] [Algebra R L]
    [SMulCommClass G R L]
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h))
    (hspan : Submodule.span L ((twistedRepresentation R hc).invariants : Set (n → L)) = ⊤) :
    ∃ X : GL n L, ∀ g,
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) X = X := by
  let b := Module.Basis.ofSpan hspan.ge
  let e := Pi.basisFun L n
  let b' := b.reindex (b.indexEquiv e)
  have hb (g : G) (j : n) : (c g : Matrix n n L) *ᵥ (g • b' j) = b' j := by
    rw [← twistedRepresentation_apply R hc]
    apply ((twistedRepresentation R hc).mem_invariants _).mp
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hspan.ge ⟨_, rfl⟩
  refine ⟨⟨e.toMatrix b', b'.toMatrix e, e.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip e⟩, fun g ↦ ?_⟩
  ext i j
  simpa [e, Module.Basis.toMatrix_apply, Matrix.mul_apply, mulVec, dotProduct] using
    congrFun (hb g j) i

end TwistedRepresentation

/-- **Hilbert 90** for the general linear group. Let a finite group act faithfully on a field.
Every cocycle for the entrywise action on `GL n L` is a coboundary. -/
theorem exists_mul_map_eq_of_generalLinearGroup_cocycle {G L n : Type*} [Group G] [Finite G]
    [Field L] [MulSemiringAction G L] [FaithfulSMul G L] [Fintype n] [DecidableEq n]
    (c : G → GL n L)
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h)) :
    ∃ X : GL n L, ∀ g,
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) X = X :=
  exists_mul_map_eq_of_span_eq_top ℤ hc <|
    span_invariants_eq_top (twistedRepresentation_smul ℤ hc)

/-- **Hilbert 90** for the general linear group and a Galois extension `L/k`, finite or infinite.
Every locally constant cocycle of `Gal(L/k)` for the entrywise action on `GL n L` is a
coboundary. -/
theorem exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle {k L n : Type*}
    [Field k] [Field L] [Algebra k L] [IsGalois k L] [Fintype n] [DecidableEq n]
    (c : Gal(L/k) → GL n L) (hcont : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) (c h)) :
    ∃ X : GL n L, ∀ g,
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) X = X := by
  have : (twistedRepresentation k hc).IsSmooth := ⟨fun v ↦ by
    -- Near `1` the cocycle is `1` and each of the finitely many coordinates of `v` is fixed.
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have hv : ∀ᶠ g : Gal(L/k) in 𝓝 1, ∀ i, g • v i = v i := Filter.eventually_all.2 fun i ↦
      (stabilizer_isOpen_of_isIntegral (K := k) (v i)).mem_nhds (one_smul _ _)
    filter_upwards [hcont.eventually_eq 1, hv] with g h1 h2
    refine Representation.mem_stabilizer.2 ?_
    rw [twistedRepresentation_apply, h1, apply_one_of_cocycle hc, Units.val_one, one_mulVec]
    exact funext h2⟩
  exact exists_mul_map_eq_of_span_eq_top k hc <|
    span_invariants_eq_top_of_isSmooth (twistedRepresentation_smul k hc)

end TauCeti.GaloisDescent

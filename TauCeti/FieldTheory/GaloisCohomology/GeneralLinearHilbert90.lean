/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.RepresentationTheory.GaloisDescent.FiniteIndex
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Hilbert 90 for the general linear group

Let a finite group `G` act faithfully on a field `L` by ring automorphisms. Every cocycle of `G`
with values in `GL n L`, for the entrywise action, is a coboundary. A cocycle twists the entrywise
action on `n → L` into a semilinear action. The invariant vectors of that action span `n → L`, and
a basis of invariant vectors gives the columns of the matrix that splits the cocycle.

The same proof gives the statement for the locally constant cocycles of the Galois group of a
field extension `L/k`. The stabilizer of each standard basis vector contains the subgroup fixing
a finite intermediate extension. Finite-index descent puts these vectors in the invariant span.

## Main results

* `TauCeti.GaloisDescent.exists_mul_map_eq_of_generalLinearGroup_cocycle`: Hilbert 90 for `GL n L`
  and a finite group.
* `TauCeti.GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle`:
  Hilbert 90 for `GL n L` and a field extension `L/k`.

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
  toFun g := (Matrix.mulVecBilin R R (c g : Matrix n n L)).comp
    (DistribSMul.toLinearMap R (n → L) g)
  map_one' := LinearMap.ext fun v ↦ by simp [apply_one_of_cocycle hc]
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ ?_
    have hmap : g • ((c h : Matrix n n L) *ᵥ (h • v)) =
        (c h : Matrix n n L).map (MulSemiringAction.toRingHom G L g) *ᵥ ((g * h) • v) := by
      rw [mul_smul]
      exact funext ((MulSemiringAction.toRingHom G L g).map_mulVec (c h : Matrix n n L) (h • v))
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
  let := e.invertibleToMatrix b'
  refine ⟨unitOfInvertible (e.toMatrix b'), fun g ↦ ?_⟩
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

/-- **Hilbert 90** for the general linear group and a field extension `L/k`, finite or infinite.
Every locally constant cocycle of `Gal(L/k)` for the entrywise action on `GL n L` is a
coboundary. -/
theorem exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle {k L n : Type*}
    [Field k] [Field L] [Algebra k L] [Fintype n] [DecidableEq n]
    (c : Gal(L/k) → GL n L) (hcont : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) (c h)) :
    ∃ X : GL n L, ∀ g,
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) X = X := by
  apply exists_mul_map_eq_of_span_eq_top k hc
  apply top_unique
  rw [← (Pi.basisFun L n).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hv : {g : Gal(L/k) | c g = c 1} ∈ 𝓝 1 := hcont.eventually_eq 1
  obtain ⟨E, hE, hfix⟩ := (krullTopology_mem_nhds_one_iff k L _).mp hv
  let := hE
  let U := E.fixingSubgroup
  have : Finite (Gal(L/k) ⧸ U) := by
    let f : Gal(L/k) ⧸ U → (E →ₐ[k] L) := fun x ↦ x.out.toAlgHom.comp E.val
    apply Finite.of_injective f
    intro x y h
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    apply QuotientGroup.eq.mpr
    apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
    intro z hz
    have hz' : x.out z = y.out z := DFunLike.congr_fun h ⟨z, hz⟩
    rw [AlgEquiv.mul_apply, ← hz', AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.comap (MonoidHom.id _)).FiniteIndex := by simpa only [Subgroup.comap_id]
  refine mem_span_invariants_of_finiteIndex (MonoidHom.id _) U ?_
    (twistedRepresentation_smul k hc) ?_
  · intro g hg
    apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
    intro z hz
    exact (mem_fixingSubgroup_iff Gal(L/k)).mp hg z fun u ↦
      (IntermediateField.mem_fixingSubgroup_iff E _).mp u.property z hz
  · intro g hg
    have hg' : g ∈ U := hg
    rw [twistedRepresentation_apply, hfix hg', apply_one_of_cocycle hc, Units.val_one, one_mulVec]
    ext j
    simp [Pi.basisFun_apply, Pi.single_apply]

end TauCeti.GaloisDescent

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.RootSystem.Hom
public import Mathlib.LinearAlgebra.RootSystem.Reduced

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Algebra.Module.LinearMap.Defs
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Isogenies of root pairings

A morphism of root pairings carries each root to a root. An *isogeny* is allowed to rescale: it
carries each root to a positive integer multiple of a root, with the multiple depending on the
root. This is the notion of SGA III, Exposé XXI, 6.8, and it is what an isogeny of reductive group
schemes induces on root data; the special isogenies in characteristics two and three, which are not
isomorphisms, are the reason the notion is needed at all.

`TauCeti.RootPairingIsogeny P Q` carries a linear map of weight spaces, its transpose on coweight
spaces, and a bijection of index sets, together with a family `exponent : ι → ℤ` of positive
integers, and it asks

```text
weightMap (P.root i) = exponent i • Q.root (indexEquiv i),
coweightMap (Q.coroot (indexEquiv i)) = exponent i • P.coroot i.
```

Both lattice maps are required to be injective with finite-index image. At `exponent = 1` the root
and coroot equations are those of a `RootPairing.Hom`,
`TauCeti.RootPairingIsogeny.toHom` performs that conversion, and
`TauCeti.RootPairingIsogeny.ofEquiv` turns a `RootPairing.Equiv` into an isogeny. The transpose
condition is stated as the
bilinear identity `Q.toLinearMap (weightMap x) y = P.toLinearMap x (coweightMap y)`, which is the
unfolded form of the corresponding `RootPairing.Hom` field.

The two conditions are not independent of the pairings: they force
`TauCeti.RootPairingIsogeny.exponent_mul_pairing`,

```text
exponent i * Q.pairing (indexEquiv i) (indexEquiv j) = exponent j * P.pairing i j,
```

so an isogeny with a nonconstant exponent transforms the Cartan matrix rather than preserving it.
That is exactly what a length-exchanging map of a non-simply-laced diagram does, and it is why
`RootPairing.Hom`, whose index bijection preserves all Cartan integers, cannot express one.

Isogenies compose, with exponents multiplying along the composite, and for each positive integer
`c` the scaling `TauCeti.RootPairingIsogeny.smulId P c` is an isogeny of a finite free
`ℤ`-root pairing `P` with itself with constant exponent `c`. At `c` a prime `p` the latter is the
root-datum shadow of the `p`-power Frobenius
isogeny, which is what makes `f.comp f = smulId P p` the root-datum form of the relation
`τ ^ 2 = Frob_p` satisfied by a special isogeny.

## Main definitions

* `TauCeti.RootPairingIsogeny`: an isogeny of root pairings.
* `TauCeti.RootPairingIsogeny.comp`: the composite of two isogenies.
* `TauCeti.RootPairingIsogeny.smulId`: multiplication by a scalar, as an isogeny.
* `TauCeti.RootPairingIsogeny.ofMatrix`: an isogeny between root data on coordinate lattices,
  presented by an integer matrix.
* `TauCeti.RootPairingIsogeny.toHom`: an isogeny with constant exponent `1` as a root-pairing
  morphism.
* `TauCeti.RootPairingIsogeny.ofHom`: a morphism of root data that is injective on both lattices as
  an isogeny with all exponents `1`.
* `TauCeti.RootPairingIsogeny.ofWeightMap`: a map of weight lattices that matches roots and coroots
  up to positive factors, as an isogeny of root data.
* `TauCeti.RootPairingIsogeny.ofEquiv`: an equivalence of root pairings is an isogeny with all
  exponents `1`.

## Main results

* `TauCeti.RootPairingIsogeny.exponent_mul_pairing`: the exponents intertwine the two Cartan
  matrices.
* `RootPairing.IsReduced.eq_and_eq_of_smul_root_eq_smul_root`: if `a α = b β` for two roots of a
  reduced root pairing and `a ≠ -b`, then `α = β` and `a = b`.
* `TauCeti.RootPairingIsogeny.ext_weightMap`: an isogeny onto a reduced root pairing is determined
  by its map of weight lattices.
* `TauCeti.RootPairingIsogeny.comp_smulId`: every isogeny intertwines scaling on its source with
  scaling on its target, so scaling is central among the endo-isogenies of one pairing.
* `TauCeti.RootPairingIsogeny.comp_ofEquiv_smulId_eq_iff`: an automorphism composed with a scaling
  is that scaling exactly when the automorphism is trivial.

## References

* Schémas en groupes (SGA 3), Exposé XXI, 6.8.
* R. Steinberg, *Endomorphisms of linear algebraic groups*, Memoirs AMS 80 (1968), §11.
-/

public section

namespace TauCeti

variable {ι ι₂ ι₃ R M N M₂ N₂ M₃ N₃ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]

/-- **Proportional roots of a reduced root pairing.** If the multiples of two roots by `a` and `b`
agree, and `a ≠ -b`, then the roots agree and `a = b`. Without reducedness a root can be twice
another root, and `a = -b` is possible for opposite roots. -/
theorem _root_.RootPairing.IsReduced.eq_and_eq_of_smul_root_eq_smul_root {ι R M N : Type*}
    [CommRing R] [IsDomain R] [NeZero (2 : R)] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {P : RootPairing ι R M N} [P.IsReduced] {i j : ι} {a b : R} (hab : a + b ≠ 0)
    (h : a • P.root i = b • P.root j) : i = j ∧ a = b := by
  have h' := congrArg (P.coroot' i) h
  rw [map_smul, map_smul, P.root_coroot'_eq_pairing, P.root_coroot'_eq_pairing, P.pairing_same,
    smul_eq_mul, smul_eq_mul] at h'
  have hli : ¬LinearIndependent R ![P.root i, P.root j] := fun hli ↦ by
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp hli a (-b)
      (by rw [h, neg_smul, add_neg_cancel])
    exact hab (by rw [ha, neg_eq_zero.mp hb, add_zero])
  obtain hij | hij := RootPairing.IsReduced.eq_or_eq_neg i j hli
  · obtain rfl := P.root.injective hij
    rw [P.pairing_same] at h'
    exact ⟨rfl, mul_right_cancel₀ two_ne_zero h'⟩
  · have hp : P.pairing j i = -2 := by
      rw [← P.root_coroot'_eq_pairing, ← neg_eq_iff_eq_neg.mpr hij, map_neg,
        P.root_coroot'_eq_pairing, P.pairing_same]
    rw [hp, mul_neg, ← neg_mul] at h'
    exact (hab (eq_neg_iff_add_eq_zero.mp (mul_right_cancel₀ two_ne_zero h'))).elim

/-- An isogeny of root pairings: a pair of mutually transposed maps of weight and coweight spaces
and a bijection of index sets, carrying each root to a prescribed scalar multiple of a root and
each coroot to the same multiple of a coroot.

With all exponents equal to `1` this is a `RootPairing.Hom`; the extra generality is what an
isogeny of reductive group schemes that is not an isomorphism induces on root data. -/
@[ext]
structure RootPairingIsogeny (P : RootPairing ι R M N) (Q : RootPairing ι₂ R M₂ N₂) : Type _ where
  /-- A linear map on weight space. -/
  weightMap : M →ₗ[R] M₂
  /-- A contravariant linear map on coweight space. -/
  coweightMap : N₂ →ₗ[R] N
  /-- A bijection on index sets. -/
  indexEquiv : ι ≃ ι₂
  /-- The positive integer by which the root at each index is rescaled. -/
  exponent : ι → ℤ
  /-- Every root-rescaling exponent is positive. -/
  exponent_pos : ∀ i, 0 < exponent i
  /-- The map on the weight lattice is injective. -/
  weightMap_injective : Function.Injective weightMap
  /-- The contravariant map on the coweight lattice is injective. -/
  coweightMap_injective : Function.Injective coweightMap
  /-- The image in the target weight lattice has finite index. -/
  weightMap_finiteIndex : weightMap.range.toAddSubgroup.FiniteIndex
  /-- The image in the source coweight lattice has finite index. -/
  coweightMap_finiteIndex : coweightMap.range.toAddSubgroup.FiniteIndex
  /-- The weight and coweight maps are transposes with respect to the two root pairings. -/
  weight_coweight_transpose : ∀ (x : M) (y : N₂),
    Q.toLinearMap (weightMap x) y = P.toLinearMap x (coweightMap y)
  /-- The weight map sends each root to its prescribed positive integral multiple. -/
  root_weightMap : ∀ i, weightMap (P.root i) = (exponent i : R) • Q.root (indexEquiv i)
  /-- The coweight map sends each corresponding coroot to the same integral multiple. -/
  coroot_coweightMap : ∀ i,
    coweightMap (Q.coroot (indexEquiv i)) = (exponent i : R) • P.coroot i

attribute [simp] RootPairingIsogeny.root_weightMap RootPairingIsogeny.coroot_coweightMap

namespace RootPairingIsogeny

variable {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃}

/-- An isogeny whose exponents are all `1`, as a morphism of root pairings. -/
def toHom (f : RootPairingIsogeny P Q) (h : ∀ i, f.exponent i = 1) : RootPairing.Hom P Q where
  weightMap := f.weightMap
  coweightMap := f.coweightMap
  indexEquiv := f.indexEquiv
  weight_coweight_transpose := by
    ext y x
    exact f.weight_coweight_transpose x y
  root_weightMap := by
    ext i
    simp [f.root_weightMap, h i]
  coroot_coweightMap := by
    ext i
    simpa [h] using f.coroot_coweightMap (f.indexEquiv.symm i)

@[simp] theorem toHom_weightMap (f : RootPairingIsogeny P Q) (h : ∀ i, f.exponent i = 1) :
    (toHom f h).weightMap = f.weightMap := by
  rw [toHom]

@[simp] theorem toHom_coweightMap (f : RootPairingIsogeny P Q) (h : ∀ i, f.exponent i = 1) :
    (toHom f h).coweightMap = f.coweightMap := by
  rw [toHom]

@[simp] theorem toHom_indexEquiv (f : RootPairingIsogeny P Q) (h : ∀ i, f.exponent i = 1) :
    (toHom f h).indexEquiv = f.indexEquiv := by
  rw [toHom]

section OfHom

variable {ι ι₂ M N M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂}

/-- **A morphism of root data that is injective on both lattices is an isogeny**, with all exponents
equal to `1`. The images of the two lattices have finite index because the lattices of weights and
of coweights of a root datum have the same rank. -/
def ofHom [Module.Finite ℤ M₂] (f : P.Hom Q)
    (hf : Function.Injective f.weightMap) (hf' : Function.Injective f.coweightMap) :
    RootPairingIsogeny P Q :=
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ M₂ := .of_isPerfPair Q.toLinearMap
  have : Module.Finite ℤ M := .of_injective f.weightMap hf
  have : Module.Finite ℤ N := .equiv P.flip.toPerfPair.symm
  have hP : Module.finrank ℤ M = Module.finrank ℤ N := Module.finrank_of_isPerfPair P.toLinearMap
  have hQ : Module.finrank ℤ M₂ = Module.finrank ℤ N₂ := Module.finrank_of_isPerfPair Q.toLinearMap
  have hrank : Module.finrank ℤ M = Module.finrank ℤ M₂ :=
    (LinearMap.finrank_le_finrank_of_injective hf).antisymm <| by
      rw [hP, hQ]
      exact LinearMap.finrank_le_finrank_of_injective hf'
  { weightMap := f.weightMap
    coweightMap := f.coweightMap
    indexEquiv := f.indexEquiv
    exponent := 1
    exponent_pos := by simp
    weightMap_injective := hf
    coweightMap_injective := hf'
    weightMap_finiteIndex := LinearMap.finiteIndex_range_of_injective hf hrank
    coweightMap_finiteIndex :=
      LinearMap.finiteIndex_range_of_injective hf' (by rw [← hP, ← hQ, hrank])
    weight_coweight_transpose := fun x y ↦ by
      simpa using LinearMap.congr_fun (f.weight_coweight_transpose_apply P Q y) x
    root_weightMap := by simp [RootPairing.Hom.root_weightMap_apply]
    coroot_coweightMap := by simp [RootPairing.Hom.coroot_coweightMap_apply] }

variable [Module.Finite ℤ M₂] (f : P.Hom Q)
  (hf : Function.Injective f.weightMap) (hf' : Function.Injective f.coweightMap)

@[simp] theorem ofHom_weightMap : (ofHom f hf hf').weightMap = f.weightMap :=
  (rfl)

@[simp] theorem ofHom_coweightMap : (ofHom f hf hf').coweightMap = f.coweightMap :=
  (rfl)

@[simp] theorem ofHom_indexEquiv : (ofHom f hf hf').indexEquiv = f.indexEquiv :=
  (rfl)

@[simp] theorem ofHom_exponent (i : ι) : (ofHom f hf hf').exponent i = 1 :=
  (rfl)

/-- The morphism underlying the isogeny given by a morphism is that morphism. -/
@[simp] theorem toHom_ofHom : (ofHom f hf hf').toHom (fun _ ↦ ofHom_exponent f hf hf' _) = f := by
  ext <;> simp

/-- An isogeny with all exponents `1` is the one given by its underlying morphism. -/
@[simp] theorem ofHom_toHom (f : RootPairingIsogeny P Q) (h : ∀ i, f.exponent i = 1) :
    ofHom (f.toHom h) (by simpa using f.weightMap_injective)
      (by simpa using f.coweightMap_injective) = f := by
  ext <;> simp [h]

end OfHom

section OfWeightMap

variable {ι ι₂ M N M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂}

/-- **An isogeny of root data from its map of weight lattices.** Let `u` be an injective map of the
weight lattices whose image has finite index. If `u` sends every root of `P` to a positive multiple
of a root of `Q`, for a bijection of the roots, and matches the corresponding coroots up to the same
factors, then `u` and its transpose form an isogeny. -/
noncomputable def ofWeightMap [Module.Finite ℤ M₂] (u : M →ₗ[ℤ] M₂) (hu : Function.Injective u)
    (hfin : u.range.toAddSubgroup.FiniteIndex) (e : ι ≃ ι₂) (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (hroot : ∀ i, u (P.root i) = c i • Q.root (e i))
    (hcoroot : ∀ i x, Q.coroot' (e i) (u x) = c i * P.coroot' i x) : RootPairingIsogeny P Q :=
  let v : N₂ →ₗ[ℤ] N := P.toLinearMap.flip.toPerfPair.symm.toLinearMap ∘ₗ u.dualMap ∘ₗ
    Q.toLinearMap.flip
  have hv (x : M) (y : N₂) : Q.toLinearMap (u x) y = P.toLinearMap x (v y) := by simp [v]
  have hinj : Function.Injective v := (injective_iff_map_eq_zero v).mpr fun y hy ↦ by
    refine (LinearMap.IsPerfPair.bijective_right Q.toLinearMap).injective (LinearMap.ext fun m ↦ ?_)
    -- A multiple of `m` lies in the image of `u`.
    obtain ⟨x, hx⟩ := u.range.toAddSubgroup.nsmul_index_mem m
    have h := hv x y
    rw [hx, hy, map_zero, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, mul_eq_zero,
      or_iff_right (Nat.cast_ne_zero.mpr hfin.index_ne_zero)] at h
    rw [LinearMap.flip_apply, h, map_zero, LinearMap.zero_apply]
  { weightMap := u
    coweightMap := v
    indexEquiv := e
    exponent := c
    exponent_pos := hc
    weightMap_injective := hu
    coweightMap_injective := hinj
    weightMap_finiteIndex := hfin
    coweightMap_finiteIndex := by
      have : Module.IsReflexive ℤ M₂ := .of_isPerfPair Q.toLinearMap
      have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
      have : Module.Finite ℤ M := .of_injective u hu
      have : Module.Finite ℤ N := .equiv P.toLinearMap.flip.toPerfPair.symm
      refine LinearMap.finiteIndex_range_of_injective hinj ?_
      rw [← Module.finrank_of_isPerfPair Q.toLinearMap,
        ← Module.finrank_of_isPerfPair P.toLinearMap, ← LinearMap.finrank_range_of_inj hu]
      exact (AddSubgroup.finrank_eq_of_finiteIndex u.range.toAddSubgroup).symm
    weight_coweight_transpose := hv
    root_weightMap := hroot
    coroot_coweightMap := fun i ↦ by
      refine (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective
        (LinearMap.ext fun x ↦ ?_)
      rw [LinearMap.flip_apply, ← hv, map_zsmul, LinearMap.smul_apply, LinearMap.flip_apply]
      exact hcoroot i x }

section

variable [Module.Finite ℤ M₂] {u : M →ₗ[ℤ] M₂} {hu : Function.Injective u}
  {hfin : u.range.toAddSubgroup.FiniteIndex} {e : ι ≃ ι₂} {c : ι → ℤ} {hc : ∀ i, 0 < c i}
  {hroot : ∀ i, u (P.root i) = c i • Q.root (e i)}
  {hcoroot : ∀ i x, Q.coroot' (e i) (u x) = c i * P.coroot' i x}

@[simp] theorem ofWeightMap_weightMap :
    (ofWeightMap u hu hfin e c hc hroot hcoroot).weightMap = u :=
  (rfl)

@[simp] theorem ofWeightMap_indexEquiv :
    (ofWeightMap u hu hfin e c hc hroot hcoroot).indexEquiv = e :=
  (rfl)

@[simp] theorem ofWeightMap_exponent :
    (ofWeightMap u hu hfin e c hc hroot hcoroot).exponent = c :=
  (rfl)

end

end OfWeightMap

/-- **An isogeny onto a reduced root datum is determined by its map of weight lattices.** -/
theorem ext_weightMap [IsDomain R] [CharZero R] [Q.IsReduced]
    {f g : RootPairingIsogeny P Q} (h : f.weightMap = g.weightMap) : f = g := by
  have hi (i : ι) : f.indexEquiv i = g.indexEquiv i ∧ (f.exponent i : R) = g.exponent i :=
    RootPairing.IsReduced.eq_and_eq_of_smul_root_eq_smul_root
      (by exact_mod_cast (add_pos (f.exponent_pos i) (g.exponent_pos i)).ne')
      (by rw [← f.root_weightMap, ← g.root_weightMap, h])
  refine RootPairingIsogeny.ext h ?_ (Equiv.ext fun i ↦ (hi i).1)
    (funext fun i ↦ Int.cast_injective (hi i).2)
  refine LinearMap.ext fun y ↦ (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective ?_
  ext x
  rw [LinearMap.flip_apply, LinearMap.flip_apply, ← f.weight_coweight_transpose, h,
    g.weight_coweight_transpose]

/-- The exponents of an isogeny intertwine the Cartan matrices of its source and target. -/
theorem exponent_mul_pairing (f : RootPairingIsogeny P Q) (i j : ι) :
    (f.exponent i : R) * Q.pairing (f.indexEquiv i) (f.indexEquiv j) =
      (f.exponent j : R) * P.pairing i j := by
  have h : Q.toLinearMap (f.weightMap (P.root i)) (Q.coroot (f.indexEquiv j)) =
      P.toLinearMap (P.root i) (f.coweightMap (Q.coroot (f.indexEquiv j))) :=
    f.weight_coweight_transpose _ _
  rw [f.root_weightMap, f.coroot_coweightMap] at h
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    _root_.RootPairing.root_coroot_eq_pairing] using h

/-- Multiplication by a positive integer, as an isogeny of a finite free `ℤ`-root pairing with
itself. At a prime `p` this is the isogeny of root data underlying the `p`-power Frobenius. -/
def smulId [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (P : RootPairing ι ℤ M N) (c : ℕ+) : RootPairingIsogeny P P where
  weightMap := (c : ℕ) • LinearMap.id
  coweightMap := (c : ℕ) • LinearMap.id
  indexEquiv := Equiv.refl ι
  exponent := fun _ => c
  exponent_pos _ := by exact_mod_cast c.pos
  weightMap_injective :=
    AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree c.ne_zero
  coweightMap_injective :=
    AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree c.ne_zero
  weightMap_finiteIndex := LinearMap.finiteIndex_range_of_injective
    (AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree c.ne_zero) rfl
  coweightMap_finiteIndex := LinearMap.finiteIndex_range_of_injective
    (AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree c.ne_zero) rfl
  weight_coweight_transpose x y := by
    simp
  root_weightMap i := by simp
  coroot_coweightMap i := by simp

@[simp] theorem smulId_weightMap [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] (P : RootPairing ι ℤ M N) (c : ℕ+) :
    (smulId P c).weightMap = (c : ℕ) • LinearMap.id := by
  rw [smulId]

@[simp] theorem smulId_coweightMap [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] (P : RootPairing ι ℤ M N) (c : ℕ+) :
    (smulId P c).coweightMap = (c : ℕ) • LinearMap.id := by
  rw [smulId]

@[simp] theorem smulId_indexEquiv [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] (P : RootPairing ι ℤ M N) (c : ℕ+) :
    (smulId P c).indexEquiv = Equiv.refl ι := by
  rw [smulId]

@[simp] theorem smulId_exponent [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] (P : RootPairing ι ℤ M N) (c : ℕ+) (i : ι) :
    (smulId P c).exponent i = c := by
  rw [smulId]

/-- The composite of two isogenies, whose exponent at an index is the product of the exponent of
the first at that index and the exponent of the second at its image. -/
def comp (g : RootPairingIsogeny Q S) (f : RootPairingIsogeny P Q) :
    RootPairingIsogeny P S where
  weightMap := g.weightMap ∘ₗ f.weightMap
  coweightMap := f.coweightMap ∘ₗ g.coweightMap
  indexEquiv := f.indexEquiv.trans g.indexEquiv
  exponent := fun i => f.exponent i * g.exponent (f.indexEquiv i)
  exponent_pos i := mul_pos (f.exponent_pos i) (g.exponent_pos (f.indexEquiv i))
  weightMap_injective := g.weightMap_injective.comp f.weightMap_injective
  coweightMap_injective := f.coweightMap_injective.comp g.coweightMap_injective
  weightMap_finiteIndex := by
    have : f.weightMap.toAddMonoidHom.range.FiniteIndex := by
      simpa only [LinearMap.range_toAddSubgroup] using f.weightMap_finiteIndex
    have : g.weightMap.toAddMonoidHom.range.FiniteIndex := by
      simpa only [LinearMap.range_toAddSubgroup] using g.weightMap_finiteIndex
    simpa only [LinearMap.range_toAddSubgroup, LinearMap.toAddMonoidHom_comp] using
      AddMonoidHom.finiteIndex_range_comp f.weightMap.toAddMonoidHom
        g.weightMap.toAddMonoidHom
  coweightMap_finiteIndex := by
    have : g.coweightMap.toAddMonoidHom.range.FiniteIndex := by
      simpa only [LinearMap.range_toAddSubgroup] using g.coweightMap_finiteIndex
    have : f.coweightMap.toAddMonoidHom.range.FiniteIndex := by
      simpa only [LinearMap.range_toAddSubgroup] using f.coweightMap_finiteIndex
    simpa only [LinearMap.range_toAddSubgroup, LinearMap.toAddMonoidHom_comp] using
      AddMonoidHom.finiteIndex_range_comp g.coweightMap.toAddMonoidHom
        f.coweightMap.toAddMonoidHom
  weight_coweight_transpose x y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, g.weight_coweight_transpose,
      f.weight_coweight_transpose]
  root_weightMap i := by
    rw [LinearMap.comp_apply, f.root_weightMap, map_smul, g.root_weightMap, smul_smul]
    simp only [Int.cast_mul, Equiv.trans_apply]
  coroot_coweightMap i := by
    rw [LinearMap.comp_apply, Equiv.trans_apply, g.coroot_coweightMap, map_smul,
      f.coroot_coweightMap, smul_smul, mul_comm, Int.cast_mul]

@[simp] theorem comp_weightMap (g : RootPairingIsogeny Q S) (f : RootPairingIsogeny P Q) :
    (comp g f).weightMap = g.weightMap ∘ₗ f.weightMap := by
  rw [comp]

@[simp] theorem comp_coweightMap (g : RootPairingIsogeny Q S) (f : RootPairingIsogeny P Q) :
    (comp g f).coweightMap = f.coweightMap ∘ₗ g.coweightMap := by
  rw [comp]

@[simp] theorem comp_indexEquiv (g : RootPairingIsogeny Q S) (f : RootPairingIsogeny P Q) :
    (comp g f).indexEquiv = f.indexEquiv.trans g.indexEquiv := by
  rw [comp]

@[simp] theorem comp_exponent (g : RootPairingIsogeny Q S) (f : RootPairingIsogeny P Q)
    (i : ι) : (comp g f).exponent i = f.exponent i * g.exponent (f.indexEquiv i) := by
  rw [comp]

section Coordinates

open Matrix

variable {n : ℕ}

/-- An isogeny between root data on the coordinate lattices `Fin n → ℤ` with the
dot-product pairing, presented by the integer matrix acting on the character lattice. The map on
the cocharacter lattice is the transposed matrix, which is what the transpose condition forces.
Nonvanishing of the determinant supplies injectivity and finite-index image for both maps. -/
def ofMatrix (P : RootDatum ι (Fin n → ℤ) (Fin n → ℤ))
    (Q : RootDatum ι₂ (Fin n → ℤ) (Fin n → ℤ))
    (hP : ∀ x y : Fin n → ℤ, P.toLinearMap x y = x ⬝ᵥ y)
    (hQ : ∀ x y : Fin n → ℤ, Q.toLinearMap x y = x ⬝ᵥ y)
    (A : Matrix (Fin n) (Fin n) ℤ) (e : ι ≃ ι₂) (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0)
    (hroot : ∀ i, A *ᵥ P.root i = c i • Q.root (e i))
    (hcoroot : ∀ i, Aᵀ *ᵥ Q.coroot (e i) = c i • P.coroot i) :
    RootPairingIsogeny P Q where
  weightMap := A.mulVecLin
  coweightMap := Aᵀ.mulVecLin
  indexEquiv := e
  exponent := c
  exponent_pos := hc
  weightMap_injective := Matrix.mulVec_injective_of_det_ne_zero hA
  coweightMap_injective := Matrix.mulVec_injective_of_det_ne_zero (by simpa using hA)
  weightMap_finiteIndex :=
    LinearMap.finiteIndex_range_of_injective (Matrix.mulVec_injective_of_det_ne_zero hA) rfl
  coweightMap_finiteIndex := LinearMap.finiteIndex_range_of_injective
    (Matrix.mulVec_injective_of_det_ne_zero (by simpa using hA)) rfl
  weight_coweight_transpose x y := by
    rw [hQ, hP, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact (dotProduct_comm _ _).trans (dotProduct_transpose_mulVec A x y).symm
  root_weightMap := hroot
  coroot_coweightMap := hcoroot

@[simp] theorem ofMatrix_weightMap (P : RootDatum ι (Fin n → ℤ) (Fin n → ℤ))
    (Q : RootDatum ι₂ (Fin n → ℤ) (Fin n → ℤ))
    (hP : ∀ x y : Fin n → ℤ, P.toLinearMap x y = x ⬝ᵥ y)
    (hQ : ∀ x y : Fin n → ℤ, Q.toLinearMap x y = x ⬝ᵥ y)
    (A : Matrix (Fin n) (Fin n) ℤ) (e : ι ≃ ι₂) (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0)
    (hroot : ∀ i, A *ᵥ P.root i = c i • Q.root (e i))
    (hcoroot : ∀ i, Aᵀ *ᵥ Q.coroot (e i) = c i • P.coroot i) :
    (ofMatrix P Q hP hQ A e c hc hA hroot hcoroot).weightMap = A.mulVecLin := by
  rw [ofMatrix]

@[simp] theorem ofMatrix_coweightMap (P : RootDatum ι (Fin n → ℤ) (Fin n → ℤ))
    (Q : RootDatum ι₂ (Fin n → ℤ) (Fin n → ℤ))
    (hP : ∀ x y : Fin n → ℤ, P.toLinearMap x y = x ⬝ᵥ y)
    (hQ : ∀ x y : Fin n → ℤ, Q.toLinearMap x y = x ⬝ᵥ y)
    (A : Matrix (Fin n) (Fin n) ℤ) (e : ι ≃ ι₂) (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0)
    (hroot : ∀ i, A *ᵥ P.root i = c i • Q.root (e i))
    (hcoroot : ∀ i, Aᵀ *ᵥ Q.coroot (e i) = c i • P.coroot i) :
    (ofMatrix P Q hP hQ A e c hc hA hroot hcoroot).coweightMap = Aᵀ.mulVecLin := by
  rw [ofMatrix]

@[simp] theorem ofMatrix_indexEquiv (P : RootDatum ι (Fin n → ℤ) (Fin n → ℤ))
    (Q : RootDatum ι₂ (Fin n → ℤ) (Fin n → ℤ))
    (hP : ∀ x y : Fin n → ℤ, P.toLinearMap x y = x ⬝ᵥ y)
    (hQ : ∀ x y : Fin n → ℤ, Q.toLinearMap x y = x ⬝ᵥ y)
    (A : Matrix (Fin n) (Fin n) ℤ) (e : ι ≃ ι₂) (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0)
    (hroot : ∀ i, A *ᵥ P.root i = c i • Q.root (e i))
    (hcoroot : ∀ i, Aᵀ *ᵥ Q.coroot (e i) = c i • P.coroot i) :
    (ofMatrix P Q hP hQ A e c hc hA hroot hcoroot).indexEquiv = e := by
  rw [ofMatrix]

@[simp] theorem ofMatrix_exponent (P : RootDatum ι (Fin n → ℤ) (Fin n → ℤ))
    (Q : RootDatum ι₂ (Fin n → ℤ) (Fin n → ℤ))
    (hP : ∀ x y : Fin n → ℤ, P.toLinearMap x y = x ⬝ᵥ y)
    (hQ : ∀ x y : Fin n → ℤ, Q.toLinearMap x y = x ⬝ᵥ y)
    (A : Matrix (Fin n) (Fin n) ℤ) (e : ι ≃ ι₂) (c : ι → ℤ) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0)
    (hroot : ∀ i, A *ᵥ P.root i = c i • Q.root (e i))
    (hcoroot : ∀ i, Aᵀ *ᵥ Q.coroot (e i) = c i • P.coroot i) (i : ι) :
    (ofMatrix P Q hP hQ A e c hc hA hroot hcoroot).exponent i = c i := by
  rw [ofMatrix]

end Coordinates

end RootPairingIsogeny

/-- An equivalence of root pairings is an isogeny all of whose exponents are `1`. -/
def RootPairingIsogeny.ofEquiv {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}
    (f : RootPairing.Equiv P Q) : RootPairingIsogeny P Q where
  weightMap := f.toHom.weightMap
  coweightMap := f.toHom.coweightMap
  indexEquiv := f.toHom.indexEquiv
  exponent := fun _ => 1
  exponent_pos _ := by norm_num
  weightMap_injective := f.bijective_weightMap.injective
  coweightMap_injective := f.bijective_coweightMap.injective
  weightMap_finiteIndex := by
    rw [AddSubgroup.finiteIndex_iff]
    have hr : f.toHom.weightMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr f.bijective_weightMap.surjective
    rw [hr, Submodule.top_toAddSubgroup, AddSubgroup.index_top]
    exact one_ne_zero
  coweightMap_finiteIndex := by
    rw [AddSubgroup.finiteIndex_iff]
    have hr : f.toHom.coweightMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr f.bijective_coweightMap.surjective
    rw [hr, Submodule.top_toAddSubgroup, AddSubgroup.index_top]
    exact one_ne_zero
  weight_coweight_transpose x y := by
    simpa using congrArg (fun g : Module.Dual R M => g x)
      (_root_.RootPairing.Hom.weight_coweight_transpose_apply P Q y f.toHom)
  root_weightMap i := by simp [_root_.RootPairing.Hom.root_weightMap_apply P Q i f.toHom]
  coroot_coweightMap i := by
    simp [_root_.RootPairing.Hom.coroot_coweightMap_apply P Q _ f.toHom]

@[simp] theorem RootPairingIsogeny.ofEquiv_weightMap
    {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} (f : RootPairing.Equiv P Q) :
    (RootPairingIsogeny.ofEquiv f).weightMap = f.toHom.weightMap := by
  rw [RootPairingIsogeny.ofEquiv]

@[simp] theorem RootPairingIsogeny.ofEquiv_coweightMap
    {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} (f : RootPairing.Equiv P Q) :
    (RootPairingIsogeny.ofEquiv f).coweightMap = f.toHom.coweightMap := by
  rw [RootPairingIsogeny.ofEquiv]

@[simp] theorem RootPairingIsogeny.ofEquiv_indexEquiv
    {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} (f : RootPairing.Equiv P Q) :
    (RootPairingIsogeny.ofEquiv f).indexEquiv = f.toHom.indexEquiv := by
  rw [RootPairingIsogeny.ofEquiv]

@[simp] theorem RootPairingIsogeny.ofEquiv_exponent
    {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} (f : RootPairing.Equiv P Q) (i : ι) :
    (RootPairingIsogeny.ofEquiv f).exponent i = 1 := by
  rw [RootPairingIsogeny.ofEquiv]

namespace RootPairingIsogeny

variable {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃}

/-- The identity isogeny of a root pairing. -/
def id (P : RootPairing ι R M N) : RootPairingIsogeny P P :=
  ofEquiv (RootPairing.Equiv.id P)

@[simp] theorem id_weightMap (P : RootPairing ι R M N) :
    (id P).weightMap = LinearMap.id := by
  rw [id, ofEquiv]
  rfl

@[simp] theorem id_coweightMap (P : RootPairing ι R M N) :
    (id P).coweightMap = LinearMap.id := by
  rw [id, ofEquiv]
  rfl

@[simp] theorem id_indexEquiv (P : RootPairing ι R M N) :
    (id P).indexEquiv = Equiv.refl ι := by
  rw [id, ofEquiv]
  rfl

@[simp] theorem id_exponent (P : RootPairing ι R M N) (i : ι) :
    (id P).exponent i = 1 := by
  rw [id, ofEquiv]

/-- **The identity automorphism becomes the identity isogeny.** -/
@[simp] theorem ofEquiv_one : ofEquiv (1 : RootPairing.Equiv P P) = id P := by
  ext <;> simp

/-- Composing an isogeny on the left with the identity isogeny does not change it. -/
@[simp] theorem id_comp (f : RootPairingIsogeny P Q) : comp (id Q) f = f := by
  ext <;> simp [comp, id, ofEquiv]

/-- Composing an isogeny on the right with the identity isogeny does not change it. -/
@[simp] theorem comp_id (f : RootPairingIsogeny P Q) : comp f (id P) = f := by
  ext <;> simp [comp, id, ofEquiv]

variable {ι₄ M₄ N₄ : Type*} [AddCommGroup M₄] [Module R M₄]
  [AddCommGroup N₄] [Module R N₄]
  {T : RootPairing ι₄ R M₄ N₄}

/-- Composition of root-pairing isogenies is associative. -/
@[simp] theorem comp_assoc (h : RootPairingIsogeny S T) (g : RootPairingIsogeny Q S)
    (f : RootPairingIsogeny P Q) : comp (comp h g) f = comp h (comp g f) := by
  ext <;> simp [comp, mul_assoc]

/-- **Scaling is natural**: an isogeny `f : P ⟶ Q` intertwines multiplication by a positive integer
on `P` with multiplication by the same integer on `Q`. At `P = Q` this says that scaling is central
in the monoid of endo-isogenies, and since `TauCeti.RootPairingIsogeny.smulId` at a prime power `q`
is the root-datum shadow of the `q`-power Frobenius, that specialization is the root-datum form of
the fact that a Frobenius commutes with every endo-isogeny of the datum. -/
theorem comp_smulId [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    [Module.Free ℤ M₂] [Module.Finite ℤ M₂] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
    {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂}
    (f : RootPairingIsogeny P Q) (c : ℕ+) :
    comp f (smulId P c) = comp (smulId Q c) f := by
  ext <;> simp [mul_comm]

/-- **Scaling cancels an automorphism factor**: composing an automorphism of a finite free
`ℤ`-root pairing with multiplication by a positive integer returns that multiplication exactly when
the automorphism is trivial. Multiplication by `c` is injective on a torsion-free weight lattice, so
it cancels, and an automorphism of a root pairing is determined by its weight map. -/
theorem comp_ofEquiv_smulId_eq_iff [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] {P : RootPairing ι ℤ M N}
    (f : RootPairing.Equiv P P) (c : ℕ+) :
    comp (ofEquiv f) (smulId P c) = smulId P c ↔ f = 1 := by
  constructor
  · intro h
    -- Read the equality with the scaling outermost, where its injectivity on the weight lattice
    -- cancels it.
    rw [comp_smulId] at h
    have hw := congrArg weightMap h
    rw [comp_weightMap, ofEquiv_weightMap] at hw
    have hx : ∀ x, f.toHom.weightMap x = x := fun x =>
      (smulId P c).weightMap_injective (LinearMap.congr_fun hw x)
    -- An automorphism of a root pairing is determined by its weight map.
    apply RootPairing.Equiv.weightHom_injective P
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.ext fun x => by simpa using hx x
  · rintro rfl
    rw [ofEquiv_one, id_comp]

end RootPairingIsogeny

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.Quaternion.ReducedTrace
import TauCeti.Logic.Function.Basic

/-!
# Coefficientwise maps of quaternion algebras

A ring homomorphism `f : R →+* S` acts on quaternions coordinatewise.

## Main definitions

* `TauCeti.QuaternionAlgebra.map`: the ring homomorphism `ℍ[R,a,b,c] →+* ℍ[S,a',b',c']` applying
  `f` to each coordinate, for any target parameters with `f a = a'`, `f b = b'` and `f c = c'`.
* `Quaternion.map`: its instance `ℍ[R] →+* ℍ[S]` for the Hamilton quaternions.

## Main results

* `TauCeti.QuaternionAlgebra.mem_range_map`: a quaternion lies in the range of `map` exactly when
  its four coordinates lie in the range of `f`.
* `TauCeti.QuaternionAlgebra.normForm_map`: the coefficientwise map carries the reduced norm to
  the image of the reduced norm, and `TauCeti.QuaternionAlgebra.normForm_eq_of_map_coordinates`:
  the same with the coordinates of the image given.
* `TauCeti.QuaternionAlgebra.reducedTrace_map`: the coefficientwise map carries the reduced trace
  to the image of the reduced trace.
* `TauCeti.QuaternionAlgebra.comap_range_units_map_normFormMonoidHom`: an isomorphism of the
  coefficients identifies the groups of reduced norms.
-/

public section

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {a' b' c' : S}

/-- Apply a ring homomorphism to the coefficients of a quaternion. The target parameters are
any `a' b' c'` with `f a = a'`, `f b = b'` and `f c = c'`, so that the map can land, for example,
in `ℍ[S]` itself rather than in `ℍ[S,f (-1),f 0,f (-1)]`. -/
def map (a b c : R) (f : R →+* S) (ha : f a = a') (hb : f b = b') (hc : f c = c') :
    ℍ[R,a,b,c] →+* ℍ[S,a',b',c'] where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by subst ha hb hc; ext <;> simp

variable (a b c : R) (f : R →+* S) (ha : f a = a') (hb : f b = b') (hc : f c = c')

@[simp]
theorem map_mk (w x y z : R) :
    map a b c f ha hb hc ⟨w, x, y, z⟩ = ⟨f w, f x, f y, f z⟩ := (rfl)

@[simp]
theorem re_map (q : ℍ[R,a,b,c]) : (map a b c f ha hb hc q).re = f q.re := (rfl)

@[simp]
theorem imI_map (q : ℍ[R,a,b,c]) : (map a b c f ha hb hc q).imI = f q.imI := (rfl)

@[simp]
theorem imJ_map (q : ℍ[R,a,b,c]) : (map a b c f ha hb hc q).imJ = f q.imJ := (rfl)

@[simp]
theorem imK_map (q : ℍ[R,a,b,c]) : (map a b c f ha hb hc q).imK = f q.imK := (rfl)

/-- A quaternion lies in the range of `map` exactly when its four coordinates lie in the range
of `f`. -/
theorem mem_range_map {q : ℍ[S,a',b',c']} :
    q ∈ (map a b c f ha hb hc).range ↔
      q.re ∈ f.range ∧ q.imI ∈ f.range ∧ q.imJ ∈ f.range ∧ q.imK ∈ f.range := by
  refine ⟨?_, fun ⟨⟨w, hw⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ => ⟨⟨w, x, y, z⟩, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨_, (re_map ..).symm⟩, ⟨_, (imI_map ..).symm⟩, ⟨_, (imJ_map ..).symm⟩,
      ⟨_, (imK_map ..).symm⟩⟩
  · ext <;> simp [hw, hx, hy, hz]

@[simp]
theorem map_star (q : ℍ[R,a,b,c]) :
    map a b c f ha hb hc (star q) = star (map a b c f ha hb hc q) := by
  subst hb
  ext <;> simp

@[simp]
theorem map_coe (r : R) : map a b c f ha hb hc (r : ℍ[R,a,b,c]) = (f r : ℍ[S,a',b',c']) := by
  ext <;> simp

/-- Coefficient change is semilinear over the given ring homomorphism. -/
@[simp]
theorem map_smulₛₗ (r : R) (q : ℍ[R,a,b,c]) :
    map a b c f ha hb hc (r • q) = f r • map a b c f ha hb hc q := by
  rw [← QuaternionAlgebra.coe_mul_eq_smul, map_mul, map_coe, QuaternionAlgebra.coe_mul_eq_smul]

/-- In tuple coordinates, coefficient change acts by applying `f` at each index. -/
theorem map_eq_comp_piMap :
    ⇑(map a b c f ha hb hc) =
      (QuaternionAlgebra.equivTuple a' b' c').symm ∘ Pi.map (fun _ : Fin 4 ↦ ⇑f) ∘
        QuaternionAlgebra.equivTuple a b c := (rfl)

/-- The coordinates of the image of `q` are the images of the coordinates of `q`. -/
@[simp]
theorem equivTuple_map (q : ℍ[R,a,b,c]) (k : Fin 4) :
    QuaternionAlgebra.equivTuple a' b' c' (map a b c f ha hb hc q) k =
      f (QuaternionAlgebra.equivTuple a b c q k) := by
  rw [map_eq_comp_piMap, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
    Pi.map_apply]

/-- Coefficient change reflects and preserves injectivity. -/
@[simp]
theorem map_injective_iff : Function.Injective (map a b c f ha hb hc) ↔ Function.Injective f := by
  rw [map_eq_comp_piMap, Equiv.comp_injective, Equiv.injective_comp, Pi.map_injective,
    forall_const]

/-- Coefficient change reflects and preserves surjectivity. -/
@[simp]
theorem map_surjective_iff : Function.Surjective (map a b c f ha hb hc) ↔
    Function.Surjective f := by
  rw [map_eq_comp_piMap, Equiv.comp_surjective, Equiv.surjective_comp, Pi.map_surjective,
    forall_const]

/-- Coefficient change is bijective exactly when the coefficient map is. -/
@[simp]
theorem map_bijective_iff : Function.Bijective (map a b c f ha hb hc) ↔ Function.Bijective f := by
  simp only [Function.Bijective, map_injective_iff, map_surjective_iff]

/-- Coefficientwise maps carry the reduced trace to the image of the reduced trace. -/
@[simp]
theorem reducedTrace_map (q : ℍ[R,a,b,c]) :
    _root_.QuaternionAlgebra.reducedTrace a' b' c' (map a b c f ha hb hc q) =
      f (_root_.QuaternionAlgebra.reducedTrace a b c q) := by
  subst hb
  simp [_root_.QuaternionAlgebra.reducedTrace_apply, map_ofNat f 2]

/-- Coefficientwise maps carry the reduced norm to the image of the reduced norm. -/
@[simp]
theorem normForm_map (q : ℍ[R,a,b,c]) :
    _root_.QuaternionAlgebra.normForm a' b' c' (map a b c f ha hb hc q) =
      f (_root_.QuaternionAlgebra.normForm a b c q) := by
  subst ha hb hc
  simp [_root_.QuaternionAlgebra.normForm_apply_coordinates]

variable {a b c} in
include ha hb hc in
/-- If the coordinates of `q'` are the images under `f` of the coordinates of `q`, then the reduced
norm of `q'` is the image of the reduced norm of `q`. -/
theorem normForm_eq_of_map_coordinates {q : ℍ[R,a,b,c]} {q' : ℍ[S,a',b',c']} (hre : f q.re = q'.re)
    (hi : f q.imI = q'.imI) (hj : f q.imJ = q'.imJ) (hk : f q.imK = q'.imK) :
    _root_.QuaternionAlgebra.normForm a' b' c' q' =
      f (_root_.QuaternionAlgebra.normForm a b c q) := by
  rw [← normForm_map a b c f ha hb hc]
  exact congrArg _ (by ext <;> simp [hre, hi, hj, hk])

/-- **Reduced norms along an isomorphism of the coefficients.** For a ring isomorphism `e`, a unit
`u` of `R` is the reduced norm of a unit of `ℍ[R,a,b,c]` exactly when `e u` is the reduced norm of a
unit of `ℍ[S,e a,e b,e c]`. -/
theorem comap_range_units_map_normFormMonoidHom (e : R ≃+* S) (ha : e a = a') (hb : e b = b')
    (hc : e c = c') :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom a' b' c')).range.comap
        (Units.map (e : R →* S)) =
      (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom a b c)).range := by
  ext u
  have hs := (map_surjective_iff a b c (e : R →+* S) (by simpa using ha) (by simpa using hb)
    (by simpa using hc)).mpr e.surjective
  rw [Subgroup.mem_comap, mem_range_units_map_normFormMonoidHom_iff,
    mem_range_units_map_normFormMonoidHom_iff, Set.mem_range, hs.exists]
  simp

@[simp]
theorem map_id : map a b c (RingHom.id R) rfl rfl rfl = RingHom.id ℍ[R,a,b,c] := (rfl)

@[simp]
theorem map_comp {T : Type*} [CommRing T] (g : S →+* T) {a'' b'' c'' : T}
    (ha' : g a' = a'') (hb' : g b' = b'') (hc' : g c' = c'') :
    (map a' b' c' g ha' hb' hc').comp (map a b c f ha hb hc) =
      map a b c (g.comp f) (by rw [RingHom.comp_apply, ha, ha'])
        (by rw [RingHom.comp_apply, hb, hb']) (by rw [RingHom.comp_apply, hc, hc']) := (rfl)

end TauCeti.QuaternionAlgebra

namespace Quaternion

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply a ring homomorphism to the coefficients of a quaternion in `ℍ[R]`, landing in `ℍ[S]`:
the instance of `TauCeti.QuaternionAlgebra.map` at the parameters `-1, 0, -1`. -/
def map (f : R →+* S) : ℍ[R] →+* ℍ[S] :=
  TauCeti.QuaternionAlgebra.map (-1) 0 (-1) f (by rw [map_neg, map_one]) (map_zero f)
    (by rw [map_neg, map_one])

@[simp]
theorem map_mk (f : R →+* S) (w x y z : R) :
    map f (⟨w, x, y, z⟩ : ℍ[R]) = ⟨f w, f x, f y, f z⟩ := (rfl)

@[simp]
theorem re_map (f : R →+* S) (q : ℍ[R]) : (map f q).re = f q.re := (rfl)

@[simp]
theorem imI_map (f : R →+* S) (q : ℍ[R]) : (map f q).imI = f q.imI := (rfl)

@[simp]
theorem imJ_map (f : R →+* S) (q : ℍ[R]) : (map f q).imJ = f q.imJ := (rfl)

@[simp]
theorem imK_map (f : R →+* S) (q : ℍ[R]) : (map f q).imK = f q.imK := (rfl)

@[simp]
theorem map_star (f : R →+* S) (q : ℍ[R]) : map f (star q) = star (map f q) :=
  TauCeti.QuaternionAlgebra.map_star _ _ _ f _ _ _ q

@[simp]
theorem map_coe (f : R →+* S) (r : R) : map f (r : ℍ[R]) = (f r : ℍ[S]) :=
  TauCeti.QuaternionAlgebra.map_coe _ _ _ f _ _ _ r

@[simp]
theorem map_smulₛₗ (f : R →+* S) (r : R) (q : ℍ[R]) :
    map f (r • q) = f r • map f q :=
  TauCeti.QuaternionAlgebra.map_smulₛₗ _ _ _ f _ _ _ r q

@[simp]
theorem map_injective_iff (f : R →+* S) : Function.Injective (map f) ↔ Function.Injective f :=
  TauCeti.QuaternionAlgebra.map_injective_iff _ _ _ f _ _ _

@[simp]
theorem map_surjective_iff (f : R →+* S) : Function.Surjective (map f) ↔ Function.Surjective f :=
  TauCeti.QuaternionAlgebra.map_surjective_iff _ _ _ f _ _ _

@[simp]
theorem map_bijective_iff (f : R →+* S) : Function.Bijective (map f) ↔ Function.Bijective f :=
  TauCeti.QuaternionAlgebra.map_bijective_iff _ _ _ f _ _ _

@[simp]
theorem map_id : map (RingHom.id R) = RingHom.id ℍ[R] := (rfl)

@[simp]
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (map g).comp (map f) = map (g.comp f) := (rfl)

end Quaternion

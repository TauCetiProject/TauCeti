/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Centrality

/-!
# Milnor's algebraic `K₂`

For an associative unital ring `R`, **Milnor's algebraic `K₂(R)`** is the kernel of the canonical
homomorphism `TauCeti.SteinbergGroup.toStableGL : St(R) →* GL_∞(R)`. By
`TauCeti.SteinbergGroup.ker_toStableGL_le_center`, `K₂(R)` lies in the center of `St(R)`, so it is
a commutative group, functorial in `R`, and fits into the exact sequence
`1 → K₂(R) → St(R) → GL_∞(R) → K₁(R) → 1`.

## Main definitions

* `TauCeti.AlgebraicK2`: Milnor's algebraic `K₂(R) := ker (St(R) →* GL_∞(R))`.
* `TauCeti.AlgebraicK2.map`: the homomorphism `K₂(R) →* K₂(S)` induced by a ring homomorphism.
* `TauCeti.AlgebraicK2.mapEquiv`: the isomorphism `K₂(R) ≃* K₂(S)` induced by a ring isomorphism.

## Main results

* `TauCeti.AlgebraicK2.commute_coe`: an element of `K₂(R)` commutes with every element of `St(R)`.
* `TauCeti.AlgebraicK2.instCommGroup`: `AlgebraicK2 R` is a commutative group.
* `TauCeti.AlgebraicK2.map_id`, `TauCeti.AlgebraicK2.map_comp`, `TauCeti.AlgebraicK2.map_map`:
  functoriality of `AlgebraicK2`.
* `TauCeti.AlgebraicK2.mulExact_subtype_toStableGL`,
  `TauCeti.SteinbergGroup.mulExact_toStableGL_abelianizationOf`: exactness at `St(R)` and `GL_∞(R)`
  of `1 → K₂(R) → St(R) → GL_∞(R) → K₁(R) → 1`.
* `TauCeti.SteinbergGroup.toStableGL_injective_iff_subsingleton`: `St(R) → GL_∞(R)` is injective
  exactly when `K₂(R)` is trivial.
* `TauCeti.SteinbergGroup.toStableGL_eq_one_iff_of_injective_prod`: for jointly injective ring
  homomorphisms `f : R →+* S` and `g : R →+* T`, an element of `St(R)` lies in `K₂(R)` exactly when
  its images lie in `K₂(S)` and `K₂(T)`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §5,
  Theorem 5.1.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §5, Theorem 5.2.1.
-/

public section

noncomputable section

open Subgroup

namespace TauCeti

universe u

/-! ## Algebraic `K₂` -/

variable (R : Type u) [Ring R]

/-- **Algebraic `K₂`** of a ring `R`: the kernel of the canonical homomorphism
`St(R) →* GL_∞(R)`. By `TauCeti.SteinbergGroup.ker_toStableGL_le_center`, `K₂(R)` is central in
`St(R)` and hence a commutative group. -/
abbrev AlgebraicK2 : Type u :=
  (SteinbergGroup.toStableGL R).ker

namespace AlgebraicK2

variable {R} in
/-- Elements of `K₂(R)` commute with every element of the Steinberg group `St(R)`. -/
theorem commute_coe (x : AlgebraicK2 R) (g : SteinbergGroup R) :
    Commute (x : SteinbergGroup R) g :=
  (Subgroup.mem_center_iff.mp (SteinbergGroup.ker_toStableGL_le_center x.property) g).symm

/-- Algebraic `K₂(R)` is a commutative group, because `ker (St(R) →* GL_∞(R))` is central in
`St(R)`. -/
instance instCommGroup : CommGroup (AlgebraicK2 R) :=
  { (inferInstance : Group (SteinbergGroup.toStableGL R).ker) with
    mul_comm := fun a b ↦ Subtype.ext (commute_coe a b).eq }

section

variable {R}

/-- Every element of `K₂(R)` maps to `1` under `toStableGL R`. -/
@[simp]
theorem toStableGL_coe (x : AlgebraicK2 R) :
    SteinbergGroup.toStableGL R (x : SteinbergGroup R) = 1 :=
  x.property

end

/-- Exactness at `St(R)` of `1 → K₂(R) → St(R) → GL_∞(R) → K₁(R) → 1`: the kernel of
`St(R) →* GL_∞(R)` equals the image of `(toStableGL R).ker.subtype : K₂(R) →* St(R)`. -/
theorem mulExact_subtype_toStableGL :
    Function.MulExact (SteinbergGroup.toStableGL R).ker.subtype (SteinbergGroup.toStableGL R) :=
  MonoidHom.mulExact_subtype_ker_map _

variable {R} {S T : Type*} [Ring S] [Ring T]

/-- Ring homomorphisms preserve the kernel of `SteinbergGroup.toStableGL`. -/
theorem map_mem_ker (f : R →+* S) {z : SteinbergGroup R}
    (hz : z ∈ (SteinbergGroup.toStableGL R).ker) :
    IndexedSteinbergGroup.map f z ∈ (SteinbergGroup.toStableGL S).ker := by
  rw [MonoidHom.mem_ker, SteinbergGroup.toStableGL_map, MonoidHom.mem_ker.mp hz, map_one]

/-- The homomorphism `K₂(R) →* K₂(S)` induced by a ring homomorphism `f : R →+* S`, restricting
`IndexedSteinbergGroup.map f` to the kernels. -/
def map (f : R →+* S) : AlgebraicK2 R →* AlgebraicK2 S :=
  ((IndexedSteinbergGroup.map f).comp (SteinbergGroup.toStableGL R).ker.subtype).codRestrict _
    fun x ↦ map_mem_ker f x.property

/-- The kernel inclusion intertwines `AlgebraicK2.map f` with `IndexedSteinbergGroup.map f`. -/
theorem subtype_comp_map (f : R →+* S) :
    (SteinbergGroup.toStableGL S).ker.subtype.comp (map f) =
      (IndexedSteinbergGroup.map f).comp (SteinbergGroup.toStableGL R).ker.subtype :=
  (rfl)

/-- The underlying element in `St(S)` of `AlgebraicK2.map f x` is
`IndexedSteinbergGroup.map f x`. -/
@[simp]
theorem coe_map_apply (f : R →+* S) (x : AlgebraicK2 R) :
    (map f x : SteinbergGroup S) = IndexedSteinbergGroup.map f x :=
  DFunLike.congr_fun (subtype_comp_map f) x

/-- Applying `AlgebraicK2.map f` to an explicitly constructed element `⟨z, hz⟩ : AlgebraicK2 R`
yields `⟨IndexedSteinbergGroup.map f z, _⟩`. -/
@[simp]
theorem map_mk (f : R →+* S) (z : SteinbergGroup R)
    (hz : z ∈ (SteinbergGroup.toStableGL R).ker) :
    map f (⟨z, hz⟩ : AlgebraicK2 R) =
      ⟨IndexedSteinbergGroup.map f z, map_mem_ker f hz⟩ :=
  Subtype.ext (coe_map_apply f ⟨z, hz⟩)

/-- The identity ring homomorphism induces the identity of algebraic `K₂`. -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (AlgebraicK2 R) := by
  ext x
  simp

/-- Algebraic `K₂` is functorial in ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x
  simp

/-- Applying `AlgebraicK2.map f` followed by `AlgebraicK2.map g` equals
`AlgebraicK2.map (g.comp f)`. -/
@[simp]
theorem map_map (f : R →+* S) (g : S →+* T) (x : AlgebraicK2 R) :
    map g (map f x) = map (g.comp f) x := by
  rw [map_comp, MonoidHom.comp_apply]

/-- A ring isomorphism induces an isomorphism of algebraic `K₂`. -/
def mapEquiv (e : R ≃+* S) : AlgebraicK2 R ≃* AlgebraicK2 S :=
  MonoidHom.toMulEquiv (map e) (map e.symm) (by simp [← map_comp]) (by simp [← map_comp])

/-- The isomorphism of `K₂` induced by a ring isomorphism `e` is `AlgebraicK2.map e`. -/
@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (x : AlgebraicK2 R) : mapEquiv e x = map (e : R →+* S) x :=
  (rfl)

/-- The inverse of the isomorphism of `K₂` induced by `e` is induced by `e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv e).symm = mapEquiv e.symm :=
  (rfl)

end AlgebraicK2

namespace SteinbergGroup

variable {R} in
/-- The canonical homomorphism `St(R) → GL_∞(R)` is injective exactly when `K₂(R)` is trivial. -/
theorem toStableGL_injective_iff_subsingleton :
    Function.Injective (toStableGL R) ↔ Subsingleton (AlgebraicK2 R) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  exact ⟨fun h ↦ by rw [AlgebraicK2, h]; infer_instance, fun _ ↦ eq_bot_of_subsingleton _⟩

/-- Exactness at `GL_∞(R)` of `1 → K₂(R) → St(R) → GL_∞(R) → K₁(R) → 1`: `toStableGL R` and
`Group.Abelianization.of` form an exact pair. -/
theorem mulExact_toStableGL_abelianizationOf :
    Function.MulExact (toStableGL R)
      (Group.Abelianization.of : StableGeneralLinearGroup R →* AlgebraicK1 R) :=
  MonoidHom.mulExact_iff.2 (range_toStableGL.trans AlgebraicK1.ker_of.symm).symm

variable {R} {S T : Type*} [Ring S] [Ring T]

/-- If two ring homomorphisms `f : R →+* S` and `g : R →+* T` are jointly injective, then an
element of `St(R)` lies in `K₂(R)` exactly when its images under `f` and `g` lie in `K₂(S)` and
`K₂(T)`. -/
theorem toStableGL_eq_one_iff_of_injective_prod {f : R →+* S} {g : R →+* T}
    (hfg : Function.Injective (f.prod g)) {z : SteinbergGroup R} :
    toStableGL R z = 1 ↔
      toStableGL S (IndexedSteinbergGroup.map f z) = 1 ∧
        toStableGL T (IndexedSteinbergGroup.map g z) = 1 := by
  simp only [toStableGL_map]
  refine ⟨fun h ↦ by simp [h], fun ⟨hf, hg⟩ ↦ ?_⟩
  refine StableGeneralLinearGroup.map_injective hfg ?_
  rw [map_one]
  refine StableGeneralLinearGroup.eq_one_of_map_fst_eq_one_of_map_snd_eq_one ?_ ?_
  · rwa [StableGeneralLinearGroup.map_map, RingHom.fst_comp_prod]
  · rwa [StableGeneralLinearGroup.map_map, RingHom.snd_comp_prod]

end SteinbergGroup

end TauCeti

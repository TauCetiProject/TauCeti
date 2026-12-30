/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Extension by the identity on special linear groups

Over a commutative ring `R`, an embedding `e : n ↪ m` of finite index types extends a matrix
`u ∈ SL n R` by the identity: the entry of the extension at `(e i, e j)` is `u i j`, and every row
and column outside the range of `e` is that of the identity matrix. This is the restriction of
`Function.Embedding.extendGL` to determinant-one matrices, which it preserves since extension by
the identity does not change the determinant. For the two inclusions into `m ⊕ k` it gives the
block diagonal embeddings `u ↦ u ⊕ 1` and `u ↦ 1 ⊕ u`, and for `Fin.castLEEmb` the
stabilization `SLₘ(R) → SLₙ(R)`, `m ≤ n`.

Extension commutes with ring homomorphisms applied to the entries, so it maps the principal
congruence subgroup `SL_n(R, ker f)`, the kernel of `SL n R → SL n S` along `f : R →+* S`, into
`SL_m(R, ker f)`. This is how a homomorphism defined on a congruence subgroup of larger rank,
such as one on `SLₙ(A, I)` for `n ≥ 3`, is evaluated on matrices of smaller rank.

## Main definitions

* `Function.Embedding.extendSL`: extension by the identity `SL n R →* SL m R` along `n ↪ m`.
* `Function.Embedding.extendSLKer`: its restriction to the kernels of reduction along a ring
  homomorphism `f`, the principal congruence subgroups.

## Main results

* `Function.Embedding.toGL_extendSL`: the extension in `GL m R` is `Function.Embedding.extendGL`.
* `Function.Embedding.extendSL_apply_eq_iff`: the extension is characterized by its entries.
* `Function.Embedding.extendSL_injective`: extension by the identity is injective.
* `Function.Embedding.extendSL_refl`, `Function.Embedding.extendSL_trans`: extension along the
  identity is the identity, and successive extensions compose along the embeddings.
* `Function.Embedding.coe_extendSL_inl`, `Function.Embedding.coe_extendSL_inr`: along the
  inclusions into `m ⊕ k` the extension is the block diagonal matrix `u ⊕ 1`, resp. `1 ⊕ u`.
* `Function.Embedding.extendSL_transvection`: extension sends `eᵢⱼ(c)` to `e_{e i, e j}(c)`.
* `Function.Embedding.toGL_extendSL_mem_elementarySubgroup`: extension preserves having an
  elementary image in the general linear group.
* `Function.Embedding.map_extendSL`: extension commutes with ring homomorphisms.
* `Function.Embedding.extendSLKer_conjNormal`: on principal congruence subgroups, extension
  intertwines conjugation by `x` and by the extension of `x`.
* `Function.Embedding.kerMap_extendSLKer`: on principal congruence subgroups, extension commutes
  with the homomorphisms `Matrix.SpecialLinearGroup.kerMap` induced by ring homomorphisms.
-/

public section

open Matrix (SpecialLinearGroup GeneralLinearGroup)

namespace Function.Embedding

variable {n m p : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq p] [Fintype p] (e : n ↪ m) (R : Type*) [CommRing R]

/-- **Extension by the identity** along an embedding `e : n ↪ m` of finite index types, on special
linear groups: the matrix `Function.Embedding.extendGL` of `u ∈ SL n R`, with entry `u i j` at
`(e i, e j)` and the rows and columns of the identity matrix outside the range of `e`. It has
determinant one since extension by the identity does not change the determinant. -/
def extendSL : SpecialLinearGroup n R →* SpecialLinearGroup m R where
  toFun u := ⟨e.extendGL R (SpecialLinearGroup.toGL u), by
    rw [← GeneralLinearGroup.val_det_apply, det_extendGL, GeneralLinearGroup.val_det_apply]
    exact u.det_coe⟩
  map_one' := Subtype.ext <| by simp
  map_mul' u v := Subtype.ext <| by
    simp only [map_mul, Units.val_mul]
    -- the product in `SL m R` is that of the underlying matrices; `erw` sees through the group
    -- structure to the multiplication `SpecialLinearGroup.coe_mul` is stated for
    erw [SpecialLinearGroup.coe_mul]

variable {e R}

/-- The underlying matrix of `e.extendSL R u` is that of `e.extendGL R u`. -/
theorem coe_extendSL (u : SpecialLinearGroup n R) :
    (e.extendSL R u : Matrix m m R) = (e.extendGL R (SpecialLinearGroup.toGL u) : Matrix m m R) :=
  (rfl)

/-- In `GL m R`, the extension by the identity of `u ∈ SL n R` is that of `u` as an element of
`GL n R`. -/
@[simp]
theorem toGL_extendSL (u : SpecialLinearGroup n R) :
    SpecialLinearGroup.toGL (e.extendSL R u) = e.extendGL R (SpecialLinearGroup.toGL u) :=
  Units.ext <| by rw [SpecialLinearGroup.coe_GL_coe_matrix, coe_extendSL]

/-- The entries of `e.extendSL R u` on the range of `e` are those of `u`. -/
@[simp]
theorem coe_extendSL_apply_apply (u : SpecialLinearGroup n R) (i j : n) :
    (e.extendSL R u : Matrix m m R) (e i) (e j) = u i j := by
  rw [coe_extendSL, coe_extendGL_apply_apply, SpecialLinearGroup.coe_GL_coe_matrix]

/-- A row of `e.extendSL R u` outside the range of `e` is the corresponding row of the identity
matrix. -/
theorem coe_extendSL_apply_of_notMem_left (u : SpecialLinearGroup n R) {i : m}
    (hi : i ∉ Set.range e) (j : m) :
    (e.extendSL R u : Matrix m m R) i j = (1 : Matrix m m R) i j :=
  coe_extendGL_apply_of_notMem_left _ hi j

/-- A column of `e.extendSL R u` outside the range of `e` is the corresponding column of the
identity matrix. -/
theorem coe_extendSL_apply_of_notMem_right (u : SpecialLinearGroup n R) (i : m) {j : m}
    (hj : j ∉ Set.range e) :
    (e.extendSL R u : Matrix m m R) i j = (1 : Matrix m m R) i j :=
  coe_extendGL_apply_of_notMem_right _ i hj

/-- Characterization of `e.extendSL R u` by its entries: a matrix `v ∈ SL m R` is the extension
of `u` exactly when its entries at `(e i, e j)` are those of `u` and its entries in every other
row or column are those of the identity matrix. -/
theorem extendSL_apply_eq_iff {u : SpecialLinearGroup n R} {v : SpecialLinearGroup m R} :
    e.extendSL R u = v ↔ (∀ i j, (v : Matrix m m R) (e i) (e j) = u i j) ∧
      ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e →
        (v : Matrix m m R) i j = (1 : Matrix m m R) i j := by
  rw [← SpecialLinearGroup.toGL_injective.eq_iff, toGL_extendSL, extendGL_apply_eq_iff]
  simp only [SpecialLinearGroup.coe_GL_coe_matrix]

variable (e R) in
/-- Extension by the identity is injective. -/
theorem extendSL_injective : Function.Injective (e.extendSL R) := fun u v huv ↦
  SpecialLinearGroup.toGL_injective <| extendGL_injective e R <| by
    rw [← toGL_extendSL, huv, toGL_extendSL]

/-- Extension by the identity along the identity embedding is the identity. -/
@[simp]
theorem extendSL_refl :
    (Function.Embedding.refl n).extendSL R = MonoidHom.id (SpecialLinearGroup n R) :=
  MonoidHom.ext fun u ↦ SpecialLinearGroup.toGL_injective <| by simp

/-- Successive extensions by the identity compose according to the embeddings. -/
@[simp]
theorem extendSL_extendSL (e' : m ↪ p) (u : SpecialLinearGroup n R) :
    e'.extendSL R (e.extendSL R u) = (e.trans e').extendSL R u :=
  SpecialLinearGroup.toGL_injective <| by simp

/-- Extension by the identity along a composite embedding is the composite of the extensions. -/
theorem extendSL_trans (e' : m ↪ p) :
    (e.trans e').extendSL R = (e'.extendSL R).comp (e.extendSL R) := by
  ext u : 1
  simp

/-- Extension by the identity along the left inclusion `m ↪ m ⊕ p` is the block diagonal matrix
`u ⊕ 1`. -/
@[simp]
theorem coe_extendSL_inl (u : SpecialLinearGroup m R) :
    ((inl : m ↪ m ⊕ p).extendSL R u : Matrix (m ⊕ p) (m ⊕ p) R) =
      Matrix.fromBlocks (u : Matrix m m R) 0 0 1 := by
  rw [coe_extendSL, extendGL_inl_apply, TauCeti.coe_fromBlocksGL]
  simp

/-- Extension by the identity along the right inclusion `p ↪ m ⊕ p` is the block diagonal matrix
`1 ⊕ u`. -/
@[simp]
theorem coe_extendSL_inr (u : SpecialLinearGroup p R) :
    ((inr : p ↪ m ⊕ p).extendSL R u : Matrix (m ⊕ p) (m ⊕ p) R) =
      Matrix.fromBlocks 1 0 0 (u : Matrix p p R) := by
  rw [coe_extendSL, extendGL_inr_apply, TauCeti.coe_fromBlocksGL]
  simp

/-- Extension by the identity sends the transvection `eᵢⱼ(c)` to the transvection
`e_{e i, e j}(c)`. -/
@[simp]
theorem extendSL_transvection {i j : n} (hij : i ≠ j) (c : R) :
    e.extendSL R (SpecialLinearGroup.transvection hij c) =
      SpecialLinearGroup.transvection (e.injective.ne hij) c :=
  SpecialLinearGroup.toGL_injective <| by
    simp [TauCeti.toGL_transvection_eq_transvectionUnit]

/-- Extension by the identity commutes with applying a ring homomorphism to the entries. -/
theorem map_extendSL {S : Type*} [CommRing S] (f : R →+* S) (u : SpecialLinearGroup n R) :
    SpecialLinearGroup.map f (e.extendSL R u) = e.extendSL S (SpecialLinearGroup.map f u) := by
  refine SpecialLinearGroup.toGL_injective ?_
  rw [SpecialLinearGroup.toGL_map, toGL_extendSL, toGL_extendSL, SpecialLinearGroup.toGL_map,
    GeneralLinearGroup.map]
  exact (extendGL_map f _).symm

variable (e) in
/-- Extension by the identity maps matrices with elementary image in `GL n R` to matrices with
elementary image in `GL m R`. -/
theorem toGL_extendSL_mem_elementarySubgroup {u : SpecialLinearGroup n R}
    (hu : SpecialLinearGroup.toGL u ∈ TauCeti.elementarySubgroup n R) :
    SpecialLinearGroup.toGL (e.extendSL R u) ∈ TauCeti.elementarySubgroup m R := by
  rw [toGL_extendSL]
  exact map_extendGL_elementarySubgroup_le e R (Subgroup.mem_map_of_mem _ hu)

/-- Extension by the identity maps the kernel of reduction along a ring homomorphism into the
kernel of reduction. -/
theorem extendSL_mem_ker_map {S : Type*} [CommRing S] {f : R →+* S}
    {u : SpecialLinearGroup n R} (hu : u ∈ (SpecialLinearGroup.map f).ker) :
    e.extendSL R u ∈ (SpecialLinearGroup.map f).ker := by
  rw [MonoidHom.mem_ker, map_extendSL, MonoidHom.mem_ker.1 hu, map_one]

variable (e) in
/-- **Extension by the identity on principal congruence subgroups**: the restriction of
`Function.Embedding.extendSL` to the kernels of reduction along a ring homomorphism `f`. -/
def extendSLKer {S : Type*} [CommRing S] (f : R →+* S) :
    (SpecialLinearGroup.map (n := n) f).ker →* (SpecialLinearGroup.map (n := m) f).ker :=
  ((e.extendSL R).comp (Subgroup.subtype _)).codRestrict _ fun u ↦
    extendSL_mem_ker_map u.property

@[simp]
theorem coe_extendSLKer {S : Type*} [CommRing S] (f : R →+* S)
    (u : (SpecialLinearGroup.map (n := n) f).ker) :
    (e.extendSLKer f u : SpecialLinearGroup m R) = e.extendSL R u :=
  (rfl)

/-- Extension by the identity along the identity embedding is the identity on principal congruence
subgroups. -/
@[simp]
theorem extendSLKer_refl {S : Type*} [CommRing S] (f : R →+* S) :
    (Function.Embedding.refl n).extendSLKer f =
      MonoidHom.id (SpecialLinearGroup.map (n := n) f).ker :=
  MonoidHom.ext fun u ↦ Subtype.ext <| by simp

/-- Successive extensions on principal congruence subgroups compose according to the
embeddings. -/
@[simp]
theorem extendSLKer_extendSLKer {S : Type*} [CommRing S] (f : R →+* S) (e' : m ↪ p)
    (u : (SpecialLinearGroup.map (n := n) f).ker) :
    e'.extendSLKer f (e.extendSLKer f u) = (e.trans e').extendSLKer f u :=
  Subtype.ext (extendSL_extendSL e' (u : SpecialLinearGroup n R))

/-- Extension by the identity on principal congruence subgroups intertwines conjugation by `x` and
by its extension. -/
@[simp]
theorem extendSLKer_conjNormal {S : Type*} [CommRing S] (f : R →+* S) (x : SpecialLinearGroup n R)
    (u : (SpecialLinearGroup.map (n := n) f).ker) :
    e.extendSLKer f (MulAut.conjNormal x u) =
      MulAut.conjNormal (e.extendSL R x) (e.extendSLKer f u) :=
  Subtype.ext <| by simp

/-- Extension by the identity on principal congruence subgroups commutes with the homomorphisms
induced by a ring homomorphism `f` carrying `I` into `J`. -/
@[simp]
theorem kerMap_extendSLKer {S : Type*} [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S)
    (h : I ≤ J.comap f) (u : (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker) :
    SpecialLinearGroup.kerMap f h (e.extendSLKer (Ideal.Quotient.mk I) u) =
      e.extendSLKer (Ideal.Quotient.mk J) (SpecialLinearGroup.kerMap f h u) :=
  Subtype.ext <| by simp [map_extendSL]

end Function.Embedding

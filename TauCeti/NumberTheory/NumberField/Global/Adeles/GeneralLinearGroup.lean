/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

/-!
# Invertible matrices over the adeles from their infinite and finite parts

Let `K` be a number field or, more generally, the fraction field of a Dedekind domain `R`, with
adele ring `𝔸 = K_∞ × 𝔸_f`. Extending by the identity matrix in the other component embeds
`GL_ι(K_∞)` and `GL_ι(𝔸_f)` in `GL_ι(𝔸)`. The two images commute, and every invertible matrix over
`𝔸` is the product of its infinite and its finite part.

## Main definitions

* `NumberField.AdeleRing.ofInfiniteGL`: the embedding `x ↦ (x, 1)` of `GL_ι(K_∞)`.
* `NumberField.AdeleRing.ofFiniteGL`: the embedding `y ↦ (1, y)` of `GL_ι(𝔸_f)`.

## Main results

* `NumberField.AdeleRing.ofInfiniteGL_mul_ofFiniteGL`: `g = (g_∞, 1) (1, g_f)`.
* `NumberField.AdeleRing.commute_ofInfiniteGL_ofFiniteGL`: the two images commute.
-/

public section

noncomputable section

open IsDedekindDomain Matrix

namespace NumberField.AdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (R) in
/-- The invertible matrix `(x, 1)` over `𝔸 = K_∞ × 𝔸_f`, for `x ∈ GL_ι(K_∞)`. -/
def ofInfiniteGL : GL ι (InfiniteAdeleRing K) →* GL ι (AdeleRing R K) :=
  (GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm.toMonoidHom.comp
    (MonoidHom.inl _ _)

/-- The invertible matrix `(1, y)` over `𝔸 = K_∞ × 𝔸_f`, for `y ∈ GL_ι(𝔸_f)`. -/
def ofFiniteGL : GL ι (FiniteAdeleRing R K) →* GL ι (AdeleRing R K) :=
  (GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm.toMonoidHom.comp
    (MonoidHom.inr _ _)

/-- The entries of `(x, 1)`. -/
@[simp]
theorem ofInfiniteGL_apply (x : GL ι (InfiniteAdeleRing K)) (i j : ι) :
    (ofInfiniteGL R x : Matrix ι ι (AdeleRing R K)) i j = (x i j, (1 : Matrix ι ι _) i j) :=
  (rfl)

/-- The entries of `(1, y)`. -/
@[simp]
theorem ofFiniteGL_apply (y : GL ι (FiniteAdeleRing R K)) (i j : ι) :
    (ofFiniteGL y : Matrix ι ι (AdeleRing R K)) i j = ((1 : Matrix ι ι _) i j, y i j) :=
  (rfl)

/-- **An invertible matrix over the adeles is the product of its infinite and finite parts.** -/
theorem ofInfiniteGL_mul_ofFiniteGL (g : GL ι (AdeleRing R K)) :
    ofInfiniteGL R (GeneralLinearGroup.map (RingHom.fst _ _) g) *
      ofFiniteGL (GeneralLinearGroup.map (RingHom.snd _ _) g) = g := by
  simp only [ofInfiniteGL, ofFiniteGL, MonoidHom.comp_apply, ← map_mul, MonoidHom.inl_apply,
    MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul]
  exact (MulEquiv.symm_apply_eq _).2 (GeneralLinearGroup.prodEquiv_apply _ _ _ g).symm

/-- The images of `GL_ι(K_∞)` and `GL_ι(𝔸_f)` in `GL_ι(𝔸)` commute. -/
theorem commute_ofInfiniteGL_ofFiniteGL (x : GL ι (InfiniteAdeleRing K))
    (y : GL ι (FiniteAdeleRing R K)) : Commute (ofInfiniteGL R x) (ofFiniteGL y) :=
  (MonoidHom.commute_inl_inr x y).map
    (GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm.toMonoidHom

end NumberField.AdeleRing

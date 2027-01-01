/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod.Inclusion
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Prod.Inclusion

/-!
# Invertible matrices over the adeles from their infinite and finite parts

Let `K` be a number field or, more generally, the fraction field of a Dedekind domain `R`, with
adele ring `𝔸 = K_∞ × 𝔸_f`. Extending by the identity matrix in the other component embeds
`GL_ι(K_∞)` and `GL_ι(𝔸_f)` in `GL_ι(𝔸)`. The two images commute, and every invertible matrix over
`𝔸` is the product of its infinite and its finite part.

These are the embeddings `TauCeti.inlGL` and `TauCeti.inrGL` for a product of two rings. The
results on those are restated here for `𝔸`, because `simp` does not apply them to matrices over
`NumberField.AdeleRing R K`, which is a definition and not syntactically a product. The proofs here
unfold that definition.

## Main definitions

* `NumberField.AdeleRing.ofInfiniteGL`: the embedding `x ↦ (x, 1)` of `GL_ι(K_∞)`.
* `NumberField.AdeleRing.ofFiniteGL`: the embedding `y ↦ (1, y)` of `GL_ι(𝔸_f)`.

## Main results

* `NumberField.AdeleRing.ofInfiniteGL_map_fst_mul_ofFiniteGL_map_snd`: `g = (g_∞, 1) (1, g_f)`.
* `NumberField.AdeleRing.commute_ofInfiniteGL_ofFiniteGL`: the two images commute.
* `NumberField.AdeleRing.continuous_ofInfiniteGL`, `NumberField.AdeleRing.continuous_ofFiniteGL`:
  the embeddings are continuous.
* `NumberField.AdeleRing.ofInfiniteGL_mem_upperUnitriangularGroup_iff`,
  `NumberField.AdeleRing.ofFiniteGL_mem_upperUnitriangularGroup_iff`: the embeddings preserve and
  reflect upper unitriangular matrices.
-/

public section

noncomputable section

open IsDedekindDomain Matrix TauCeti

namespace NumberField.AdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

section Embedding

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (R) in
/-- The invertible matrix `(x, 1)` over `𝔸 = K_∞ × 𝔸_f`, for `x ∈ GL_ι(K_∞)`. -/
def ofInfiniteGL : GL ι (InfiniteAdeleRing K) →* GL ι (AdeleRing R K) :=
  inlGL (FiniteAdeleRing R K)

/-- The invertible matrix `(1, y)` over `𝔸 = K_∞ × 𝔸_f`, for `y ∈ GL_ι(𝔸_f)`. -/
def ofFiniteGL : GL ι (FiniteAdeleRing R K) →* GL ι (AdeleRing R K) :=
  inrGL (InfiniteAdeleRing K)

variable (R) in
/-- `ofInfiniteGL` is the embedding `inlGL` for the product `𝔸 = K_∞ × 𝔸_f`. -/
theorem ofInfiniteGL_def :
    ofInfiniteGL (K := K) (ι := ι) R = inlGL (FiniteAdeleRing R K) :=
  (rfl)

/-- `ofFiniteGL` is the embedding `inrGL` for the product `𝔸 = K_∞ × 𝔸_f`. -/
theorem ofFiniteGL_def :
    ofFiniteGL (R := R) (K := K) (ι := ι) = inrGL (InfiniteAdeleRing K) :=
  (rfl)

/-- The entries of `(x, 1)`. -/
@[simp]
theorem ofInfiniteGL_apply (x : GL ι (InfiniteAdeleRing K)) (i j : ι) :
    (ofInfiniteGL R x : Matrix ι ι (AdeleRing R K)) i j = (x i j, (1 : Matrix ι ι _) i j) :=
  inlGL_apply x i j

/-- The entries of `(1, y)`. -/
@[simp]
theorem ofFiniteGL_apply (y : GL ι (FiniteAdeleRing R K)) (i j : ι) :
    (ofFiniteGL y : Matrix ι ι (AdeleRing R K)) i j = ((1 : Matrix ι ι _) i j, y i j) :=
  inrGL_apply y i j

/-- The infinite part of `(x, 1)` is `x`. -/
@[simp]
theorem map_fst_ofInfiniteGL (x : GL ι (InfiniteAdeleRing K)) :
    GeneralLinearGroup.map (RingHom.fst _ _) (ofInfiniteGL R x) = x :=
  map_fst_inlGL x

/-- The finite part of `(x, 1)` is `1`. -/
@[simp]
theorem map_snd_ofInfiniteGL (x : GL ι (InfiniteAdeleRing K)) :
    GeneralLinearGroup.map (RingHom.snd _ _) (ofInfiniteGL R x) = 1 :=
  map_snd_inlGL x

/-- The infinite part of `(1, y)` is `1`. -/
@[simp]
theorem map_fst_ofFiniteGL (y : GL ι (FiniteAdeleRing R K)) :
    GeneralLinearGroup.map (RingHom.fst _ _) (ofFiniteGL y) = 1 :=
  map_fst_inrGL y

/-- The finite part of `(1, y)` is `y`. -/
@[simp]
theorem map_snd_ofFiniteGL (y : GL ι (FiniteAdeleRing R K)) :
    GeneralLinearGroup.map (RingHom.snd _ _) (ofFiniteGL y) = y :=
  map_snd_inrGL y

variable (R) in
/-- The embedding of `GL_ι(K_∞)` in `GL_ι(𝔸)` is injective. -/
theorem ofInfiniteGL_injective : Function.Injective (ofInfiniteGL (K := K) (ι := ι) R) :=
  inlGL_injective

/-- The embedding of `GL_ι(𝔸_f)` in `GL_ι(𝔸)` is injective. -/
theorem ofFiniteGL_injective : Function.Injective (ofFiniteGL (R := R) (K := K) (ι := ι)) :=
  inrGL_injective

variable (R) in
/-- The embedding of `GL_ι(K_∞)` in `GL_ι(𝔸)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofInfiniteGL : Continuous (ofInfiniteGL (K := K) (ι := ι) R) :=
  continuous_inlGL

/-- The embedding of `GL_ι(𝔸_f)` in `GL_ι(𝔸)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofFiniteGL : Continuous (ofFiniteGL (R := R) (K := K) (ι := ι)) :=
  continuous_inrGL

/-- **An invertible matrix over the adeles is the product of its infinite and finite parts.** -/
theorem ofInfiniteGL_map_fst_mul_ofFiniteGL_map_snd (g : GL ι (AdeleRing R K)) :
    ofInfiniteGL R (GeneralLinearGroup.map (RingHom.fst _ _) g) *
      ofFiniteGL (GeneralLinearGroup.map (RingHom.snd _ _) g) = g :=
  inlGL_map_fst_mul_inrGL_map_snd g

/-- The images of `GL_ι(K_∞)` and `GL_ι(𝔸_f)` in `GL_ι(𝔸)` commute. -/
theorem commute_ofInfiniteGL_ofFiniteGL (x : GL ι (InfiniteAdeleRing K))
    (y : GL ι (FiniteAdeleRing R K)) : Commute (ofInfiniteGL R x) (ofFiniteGL y) :=
  commute_inlGL_inrGL x y

end Embedding

section UpperUnitriangular

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `(x, 1)` is upper unitriangular exactly when `x` is. -/
@[simp high]
theorem ofInfiniteGL_mem_upperUnitriangularGroup_iff {x : GL ι (InfiniteAdeleRing K)} :
    ofInfiniteGL R x ∈ upperUnitriangularGroup ι (AdeleRing R K) ↔
      x ∈ upperUnitriangularGroup ι (InfiniteAdeleRing K) :=
  inlGL_mem_upperUnitriangularGroup_iff

/-- `(1, y)` is upper unitriangular exactly when `y` is. -/
@[simp high]
theorem ofFiniteGL_mem_upperUnitriangularGroup_iff {y : GL ι (FiniteAdeleRing R K)} :
    ofFiniteGL y ∈ upperUnitriangularGroup ι (AdeleRing R K) ↔
      y ∈ upperUnitriangularGroup ι (FiniteAdeleRing R K) :=
  inrGL_mem_upperUnitriangularGroup_iff

end UpperUnitriangular

end NumberField.AdeleRing

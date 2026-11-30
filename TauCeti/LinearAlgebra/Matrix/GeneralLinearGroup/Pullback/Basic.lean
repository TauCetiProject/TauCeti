/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Data.Matrix.Pullback
public import TauCeti.RingTheory.LocalRing.Pullback

/-!
# Invertible matrices over a fibre product of rings

Let `π₁ : A₁ →+* Q` and `π₂ : A₂ →+* Q` be ring homomorphisms and let
`D = A₁ ×_Q A₂ = RingHom.pullback π₁ π₂` be their fibre product, with projections
`p₁ : D →+* A₁` and `p₂ : D →+* A₂`. Matrices over `D` are pairs of matrices over `A₁` and `A₂`
which agree over `Q` (`RingHom.pullbackMatrixEquiv`), and so are invertible matrices:

```text
GLₙ(D) ≃* GLₙ(A₁) ×_{GLₙ(Q)} GLₙ(A₂).
```

## Main definitions

* `RingHom.pullbackGLEquiv`: the isomorphism of `GLₙ(A₁ ×_Q A₂)` with the fibre product subgroup
  of `GLₙ(A₁) × GLₙ(A₂)`.

## Main results

* `Matrix.GeneralLinearGroup.map_apply_eq_unitsMap`: the entrywise general linear group map
  agrees with the units map of the matrix ring homomorphism.
* `RingHom.mem_pullbackGLEquiv_eqLocus`: over commutative rings, a pair belongs to the
  compatible-pair subgroup exactly when its images under the general linear group maps agree.
* `RingHom.pullbackGL_ext`: the two projections jointly determine an invertible matrix.
-/

public section

open Matrix

/-- The general linear group map agrees pointwise with the units map of the entrywise matrix
ring homomorphism. -/
theorem Matrix.GeneralLinearGroup.map_apply_eq_unitsMap {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) {n : Type*} [Fintype n] [DecidableEq n]
    (a : GL n R) :
    GeneralLinearGroup.map f a = Units.map (f.mapMatrix (m := n)).toMonoidHom a := by
  apply GeneralLinearGroup.ext
  intro i j
  exact GeneralLinearGroup.map_apply f i j a

namespace RingHom

variable {R S T : Type*} [Ring R] [Ring S] [Semiring T] (f : R →+* T) (g : S →+* T)
  (n : Type*) [Fintype n] [DecidableEq n]

/-- **Invertible matrices over a fibre product.** `GLₙ(R ×_T S)` is isomorphic to the subgroup of
pairs `(u₁, u₂)` in `GLₙ(R) × GLₙ(S)` whose images in `GLₙ(T)` agree, by sending an invertible
matrix to its two entrywise projections. This is `RingHom.pullbackUnitsEquiv` for the matrix
rings, transported along `RingHom.pullbackMatrixEquiv`. -/
def pullbackGLEquiv :
    GL n (f.pullback g) ≃*
      ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S))) :=
  (Units.mapEquiv (pullbackMatrixEquiv f g (n := n)).toMulEquiv).trans
    ((f.mapMatrix (m := n)).pullbackUnitsEquiv (g.mapMatrix (m := n)))

/-- Over commutative rings, a pair belongs to the compatible-pair subgroup of
`pullbackGLEquiv` exactly when its images under the general linear group maps agree. -/
theorem mem_pullbackGLEquiv_eqLocus {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* T) (g : S →+* T) {n : Type*} [Fintype n] [DecidableEq n]
    (a : GL n R × GL n S) :
    a ∈ ((Units.map (f.mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.fst (GL n R) (GL n S))).eqLocus
      ((Units.map (g.mapMatrix (m := n)).toMonoidHom).comp
        (MonoidHom.snd (GL n R) (GL n S))) ↔
      GeneralLinearGroup.map f a.1 = GeneralLinearGroup.map g a.2 := by
  refine MonoidHom.mem_eqLocusM.trans ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
    GeneralLinearGroup.map_apply_eq_unitsMap]

variable {n}

/-- The first component of `pullbackGLEquiv` is the entrywise first projection. -/
@[simp]
theorem coe_pullbackGLEquiv_apply_fst (u : GL n (f.pullback g)) :
    ((pullbackGLEquiv f g n u : GL n R × GL n S).1 : GL n R) =
      Units.map
        ((f.pullbackFst g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n R) u := by
  ext i j
  simp [pullbackGLEquiv]

/-- The second component of `pullbackGLEquiv` is the entrywise second projection. -/
@[simp]
theorem coe_pullbackGLEquiv_apply_snd (u : GL n (f.pullback g)) :
    ((pullbackGLEquiv f g n u : GL n R × GL n S).2 : GL n S) =
      Units.map
        ((f.pullbackSnd g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n S) u := by
  ext i j
  simp [pullbackGLEquiv]

/-- The invertible matrix over `R ×_T S` glued from a compatible pair `(u₁, u₂)` projects to `u₁`
over `R`. -/
@[simp]
theorem unitsMap_pullbackFst_pullbackGLEquiv_symm
    (v : ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S)))) :
    Units.map ((f.pullbackFst g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n R)
        ((pullbackGLEquiv f g n).symm v) = v.val.1 := by
  rw [← coe_pullbackGLEquiv_apply_fst, MulEquiv.apply_symm_apply]

/-- The invertible matrix over `R ×_T S` glued from a compatible pair `(u₁, u₂)` projects to `u₂`
over `S`. -/
@[simp]
theorem unitsMap_pullbackSnd_pullbackGLEquiv_symm
    (v : ((Units.map (f.mapMatrix (m := n) : Matrix n n R →* Matrix n n T)).comp
          (MonoidHom.fst (GL n R) (GL n S))).eqLocus
        ((Units.map (g.mapMatrix (m := n) : Matrix n n S →* Matrix n n T)).comp
          (MonoidHom.snd (GL n R) (GL n S)))) :
    Units.map ((f.pullbackSnd g).mapMatrix (m := n) : Matrix n n (f.pullback g) →* Matrix n n S)
        ((pullbackGLEquiv f g n).symm v) = v.val.2 := by
  rw [← coe_pullbackGLEquiv_apply_snd, MulEquiv.apply_symm_apply]

/-- Invertible matrices over a ring fibre product agree if both projections agree. -/
theorem pullbackGL_ext {u v : GL n (f.pullback g)}
    (h₁ : (Units.map (f.pullbackFst g).mapMatrix.toMonoidHom u : GL n R) =
      Units.map (f.pullbackFst g).mapMatrix.toMonoidHom v)
    (h₂ : (Units.map (f.pullbackSnd g).mapMatrix.toMonoidHom u : GL n S) =
      Units.map (f.pullbackSnd g).mapMatrix.toMonoidHom v) :
    u = v := by
  apply (pullbackGLEquiv f g n).injective
  apply Subtype.ext
  apply Prod.ext
  · rw [coe_pullbackGLEquiv_apply_fst, coe_pullbackGLEquiv_apply_fst]
    exact h₁
  · rw [coe_pullbackGLEquiv_apply_snd, coe_pullbackGLEquiv_apply_snd]
    exact h₂

end RingHom

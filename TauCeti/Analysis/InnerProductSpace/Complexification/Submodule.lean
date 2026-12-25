/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Real and imaginary parts in the complexification of a subspace

For a subspace `S` of a real normed space, `S.complexifyL2` consists of the vectors of the `L²`
complexification whose real and imaginary parts lie in `S`. This file bundles the two parts as
real-linear maps into `S`.

## Main definitions

* `Submodule.complexifyL2Re`, `Submodule.complexifyL2Im`: the real and imaginary parts of a vector
  of `S.complexifyL2`, as vectors of `S`.
-/

public section

noncomputable section

open TauCeti WithLp

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Submodule ℝ E)

/-- The real part of a vector of the complexified subspace, as a vector of the subspace. -/
@[expose]
def complexifyL2Re : S.complexifyL2 →ₗ[ℝ] S where
  toFun z := ⟨z.val.ofLp.re, ((S.mem_complexifyL2 _).1 z.property).1⟩
  map_add' _ _ := rfl
  map_smul' r z := Subtype.ext (by simp)

/-- The imaginary part of a vector of the complexified subspace, as a vector of the subspace. -/
@[expose]
def complexifyL2Im : S.complexifyL2 →ₗ[ℝ] S where
  toFun z := ⟨z.val.ofLp.im, ((S.mem_complexifyL2 _).1 z.property).2⟩
  map_add' _ _ := rfl
  map_smul' r z := Subtype.ext (by simp)

@[simp]
theorem coe_complexifyL2Re_apply (z : S.complexifyL2) :
    (S.complexifyL2Re z : E) = z.val.ofLp.re :=
  (rfl)

@[simp]
theorem coe_complexifyL2Im_apply (z : S.complexifyL2) :
    (S.complexifyL2Im z : E) = z.val.ofLp.im :=
  (rfl)

/-- The real part of a complex multiple. -/
@[simp]
theorem complexifyL2Re_smul (c : ℂ) (z : S.complexifyL2) :
    S.complexifyL2Re (c • z) = c.re • S.complexifyL2Re z - c.im • S.complexifyL2Im z :=
  Subtype.ext (by simp [Complexification.smul_re])

/-- The imaginary part of a complex multiple. -/
@[simp]
theorem complexifyL2Im_smul (c : ℂ) (z : S.complexifyL2) :
    S.complexifyL2Im (c • z) = c.im • S.complexifyL2Re z + c.re • S.complexifyL2Im z :=
  Subtype.ext (by simp [Complexification.smul_im])

/-- The real part of a real vector `x + i 0` is `x`. -/
@[simp]
theorem complexifyL2Re_toLp_ofReal (x : S)
    (hx : toLp 2 (Complexification.ofReal (x : E)) ∈ S.complexifyL2) :
    S.complexifyL2Re ⟨toLp 2 (Complexification.ofReal (x : E)), hx⟩ = x :=
  Subtype.ext (by simp)

/-- The imaginary part of a real vector `x + i 0` is `0`. -/
@[simp]
theorem complexifyL2Im_toLp_ofReal (x : S)
    (hx : toLp 2 (Complexification.ofReal (x : E)) ∈ S.complexifyL2) :
    S.complexifyL2Im ⟨toLp 2 (Complexification.ofReal (x : E)), hx⟩ = 0 :=
  Subtype.ext (by simp)

end Submodule

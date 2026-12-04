/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Orthonormal bases from full orthonormal families

An orthonormal family indexed by a finite type whose cardinality equals the dimension of the
ambient finite-dimensional inner product space determines an orthonormal basis.
-/

public section

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] {v : ι → E}

/-- An orthonormal family with cardinality equal to the dimension is an orthonormal basis. -/
noncomputable def ofOrthonormalOfCardEqFinrank (hv : Orthonormal 𝕜 v)
    (hcard : Fintype.card ι = Module.finrank 𝕜 E) : OrthonormalBasis ι 𝕜 E :=
  OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

/-- The basis constructed from an orthonormal family has the same vectors. -/
@[simp]
theorem coe_ofOrthonormalOfCardEqFinrank (hv : Orthonormal 𝕜 v)
    (hcard : Fintype.card ι = Module.finrank 𝕜 E) :
    ⇑(ofOrthonormalOfCardEqFinrank hv hcard) = v :=
  OrthonormalBasis.coe_mk _ _

end OrthonormalBasis

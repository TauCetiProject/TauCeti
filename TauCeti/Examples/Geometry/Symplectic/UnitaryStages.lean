/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Stages

/-!
# Examples: reduction in stages for `T*U(n)`

The unitary group `U(n)` acts on its cotangent bundle `T*U(n)`, of dimension `2 n²`, by the
cotangent lift of left multiplication. Its normal subgroup `SU(n)` is the kernel of the determinant
`det : U(n) → U(1)` (`Matrix.UnitaryGroup.detCircle`), which identifies `U(n) ⧸ SU(n)` with `U(1)`
(`Matrix.UnitaryGroup.quotientKerDetCircleDiffeomorph`), with differential the trace
`𝔲(n) → 𝔲(1)` at the identity (`Matrix.UnitaryGroup.mfderiv_coe_detCircle_one`). The examples
below check reduction of `T*U(n)` in stages at zero, first by `SU(n)` and then by
`U(n) ⧸ SU(n) ≅ U(1)`:

* the determinant is onto (`Matrix.UnitaryGroup.detCircle_surjective`) and its Lie map is onto
  (`Matrix.UnitaryGroup.surjective_lieMap_detCircleSmoothHom`), so the first stage
  `T*U(n) //₀ SU(n)`, of dimension `2 n² - 2 (n² - 1) = 2`, is symplectomorphic to `T*U(1)` by the
  map sending the orbit of a covector `p` at `U` to the covector `p'` at `det U` with
  `p = p' ∘ d(det)_U`, compatibly with the Liouville forms
  (`TauCeti.CotangentBundle.exists_diffeomorph_comp_quotientMk_subtypeLevel_eq_reductionMap`);
* reducing the first stage by `U(1)` at zero gives a point
  (`subsingleton_and_nonempty_orbitRel_quotient_levelSubMulAction_quotient`, in the namespace
  `TauCeti.CotangentBundle`). The direct reduction `T*U(n) //₀ U(n)` is a point as well, by the
  general result `TauCeti.CotangentBundle.subsingleton_orbitRel_quotient_levelSubMulAction_iff`,
  which the examples below do not instantiate.

For `n = 2` this is the reduction `T*U(2) ⟶ T*U(1) ⟶ point` of an `8`-dimensional cotangent
bundle by `SU(2)` and then by `U(1)`. The dimension `n₁ = dim T*U(n) - dim SU(n)` of the
first-stage level is left as a parameter, as in the reduction-in-stages theorems.
-/

public section

noncomputable section

open Matrix.UnitaryGroup TauCeti.CotangentBundle
open scoped Matrix.Norms.L2Operator

namespace TauCeti.Examples.UnitaryStages

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {n₁ : ℕ}

/-- **The first stage of `T*U(n)` is `T*U(1)`.** The reduction of `T*U(n)` by `SU(n)` at zero is
symplectomorphic to `T*U(1)` through the determinant. -/
example := exists_diffeomorph_comp_quotientMk_subtypeLevel_eq_reductionMap
  (I := Unitary.model (Matrix n n ℂ)) (isClosed_ker_detCircle (n := n)) detCircleSmoothHom
  (by rw [toMonoidHom_detCircleSmoothHom])
  (by rw [coe_detCircleSmoothHom]; exact detCircle_surjective)
  surjective_lieMap_detCircleSmoothHom (n₁ := n₁)

/-- **The second stage of `T*U(n)` is a point.** Reducing `T*U(n) //₀ SU(n)` by the residual group
`U(n) ⧸ SU(n) ≅ U(1)` at zero gives a single point. -/
example := subsingleton_and_nonempty_orbitRel_quotient_levelSubMulAction_quotient
  (I := Unitary.model (Matrix n n ℂ)) (isClosed_ker_detCircle (n := n)) (n₁ := n₁)

end TauCeti.Examples.UnitaryStages

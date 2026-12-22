/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.Algebra.Category.Grp.NsmulShortComplex

-- The Tate short complex is not exposed, and its public lemmas give its first map only up to
-- `eqToHom`s that do not cancel without unfolding it; the commutativity of the first square of
-- the morphism out of it is checked by unfolding it.
import all TauCeti.Algebra.Category.Grp.KummerSequence

/-!
# The Kummer sequence maps to the sequence of the `n`-th power

For a functor `G : C ⥤ AddCommGrpCat` and `n ≠ 0`, evaluation at `(n : ℚ)⁻¹` maps the Tate short
complex `0 → 𝕋 → Hom(ℚ, G) → G → 0` of `CategoryTheory.Functor.tateShortComplex` (the Kummer
sequence for `G = G_m`) to the short complex `0 → G[n] → G → G → 0` of multiplication by `n`,
`CategoryTheory.Functor.nsmulShortComplex G n`, by the identity on the last term:
`n • χ (n : ℚ)⁻¹ = χ 1` (`CategoryTheory.Functor.evalRatNatTrans_inv_comp_nsmul_id`). For `G` the
units of a functor to rings, written additively, the target is the sequence
`0 → μ_n → G_m → G_m → 0` of the `n`-th power.

## Main definitions

* `CategoryTheory.Functor.tateEvalInvNatTrans G n`: evaluation `χ ↦ χ (n : ℚ)⁻¹` on the Tate
  module functor, with values in the `n`-torsion subfunctor `G.torsionByFunctor n`.
* `CategoryTheory.Functor.tateShortComplexToNsmulShortComplex G n`: for `n ≠ 0`, the morphism
  from the Tate short complex of `G` to `G.nsmulShortComplex n` given by `χ ↦ χ (n : ℚ)⁻¹` on the
  first two terms and by the identity on the last.

## Main results

* `CategoryTheory.Functor.nsmulShortComplex_shortExact_of_isAbsolutelyIntegrallyClosed`: for
  `n ≠ 0` and a functor to absolutely integrally closed rings, the `n`-th power sequence
  `0 → μ_n → G_m → G_m → 0` is short exact.

## References

* J. S. Milne, *Étale Cohomology*, Princeton University Press (1980), the Kummer sequence of the
  multiplicative group.
* [ShortProof]: the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `src/Lib/Cohomology/ProjectiveLine/ChernClass.lean`
  (declarations `New.Variety.kummerSeq`, `New.Variety.tateModule` and
  `New.Variety.tateModule_apply_inv_mem_rootsOfUnity`), as cited by the References of
  `TauCeti.Algebra.Category.Grp.KummerSequence`, the module of
  `CategoryTheory.Functor.tateShortComplex`, `CategoryTheory.Functor.tateFunctor` and
  `CategoryTheory.Functor.tateFunctor_apply_inv_nsmul`, on which the evaluation maps here are
  built.
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (G : C ⥤ AddCommGrpCat.{w})

/-- **The `n`-th power sequence `0 → μ_n → G_m → G_m → 0` is short exact** for a functor `g` to
absolutely integrally closed rings and `n ≠ 0`: every unit of such a ring is an `n`-th power. -/
theorem nsmulShortComplex_shortExact_of_isAbsolutelyIntegrallyClosed (g : C ⥤ CommRingCat.{w})
    [∀ c, TauCeti.IsAbsolutelyIntegrallyClosed (g.obj c)] {n : ℕ} (hn : n ≠ 0) :
    ((g ⋙ CommRingCat.additiveUnits).nsmulShortComplex n).ShortExact :=
  (nsmulShortComplex_shortExact_iff _ n).mpr fun c ↦
    (tateShortComplex_shortExact_iff _).mp (kummerShortComplex_shortExact g) c n hn

/-! ### Evaluation on the Tate module -/

variable (n : ℕ)

/-- Evaluation `χ ↦ χ (n : ℚ)⁻¹` on the Tate module at one object, with values in the
`n`-torsion. -/
private def tateEvalInvApp (c : C) : G.tateFunctor.obj c ⟶ (G.torsionByFunctor n).obj c :=
  AddCommGrpCat.ofHom <|
    ((AddMonoidHom.eval ((n : ℚ)⁻¹)).comp
      (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker.subtype).codRestrict _
        fun χ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (G.tateFunctor_apply_inv_nsmul χ n)

private theorem tateEvalInvApp_apply_val (c : C) (χ : G.tateFunctor.obj c) :
    (tateEvalInvApp G n c χ).val = χ.val (n : ℚ)⁻¹ :=
  rfl

/-- Evaluation `χ ↦ χ (n : ℚ)⁻¹` on the Tate module functor, with values in the `n`-torsion
subfunctor: `n • χ (n : ℚ)⁻¹ = 0` when `χ 1 = 0`. For `n = 0` it is zero, as `(0 : ℚ)⁻¹ = 0`. -/
def tateEvalInvNatTrans : G.tateFunctor ⟶ G.torsionByFunctor n where
  app := tateEvalInvApp G n
  naturality _ _ f := by
    ext χ
    apply Subtype.ext
    simp [tateEvalInvApp_apply_val, torsionByFunctor_map_apply_val, tateFunctor_map_apply_val]

/-- `G.tateEvalInvNatTrans n` sends `χ` to `χ (n : ℚ)⁻¹`. -/
@[simp]
theorem tateEvalInvNatTrans_app_apply_val (c : C) (χ : G.tateFunctor.obj c) :
    ((G.tateEvalInvNatTrans n).app c χ).val = χ.val (n : ℚ)⁻¹ :=
  (rfl)

/-! ### The morphism of short complexes -/

variable [NeZero n]

/-- The morphism from the Tate short complex `0 → 𝕋 → Hom(ℚ, G) → G → 0` to the short complex
`0 → G[n] → G → G → 0` of multiplication by `n`, for `n ≠ 0`: evaluation `χ ↦ χ (n : ℚ)⁻¹` on the
first two terms and the identity on the last. The terms of the Tate short complex are
`G.tateFunctor`, `G.homRatFunctor` and `G` up to the equalities `tateShortComplex_X₁`,
`tateShortComplex_X₂` and `tateShortComplex_X₃`, along which the components are composed with
`eqToHom`. For `G` the units of a functor to rings, it sends the Kummer sequence to the sequence
of the `n`-th power. -/
def tateShortComplexToNsmulShortComplex : G.tateShortComplex ⟶ G.nsmulShortComplex n where
  τ₁ := eqToHom (tateShortComplex_X₁ G) ≫ G.tateEvalInvNatTrans n
  τ₂ := eqToHom (tateShortComplex_X₂ G) ≫ G.evalRatNatTrans (n : ℚ)⁻¹
  τ₃ := eqToHom (tateShortComplex_X₃ G)
  -- With the Tate short complex unfolded, the `eqToHom`s are identities and both composites
  -- send `χ` to `χ (n : ℚ)⁻¹`.
  comm₁₂ := rfl
  comm₂₃ := by
    rw [tateShortComplex_g, Category.assoc, evalRatNatTrans_inv_comp_nsmul_id G (NeZero.ne n)]
    simp

/-- The first component of `G.tateShortComplexToNsmulShortComplex n` is evaluation at
`(n : ℚ)⁻¹`. -/
@[simp]
theorem tateShortComplexToNsmulShortComplex_τ₁ :
    (G.tateShortComplexToNsmulShortComplex n).τ₁ =
      eqToHom (tateShortComplex_X₁ G) ≫ G.tateEvalInvNatTrans n :=
  (rfl)

/-- The second component of `G.tateShortComplexToNsmulShortComplex n` is evaluation at
`(n : ℚ)⁻¹`. -/
@[simp]
theorem tateShortComplexToNsmulShortComplex_τ₂ :
    (G.tateShortComplexToNsmulShortComplex n).τ₂ =
      eqToHom (tateShortComplex_X₂ G) ≫ G.evalRatNatTrans (n : ℚ)⁻¹ :=
  (rfl)

/-- The morphism from the Tate short complex to the `n`-th power sequence is the identity on the
last term, whose source `G.tateShortComplex.X₃` is `G`. -/
@[simp]
theorem tateShortComplexToNsmulShortComplex_τ₃ :
    (G.tateShortComplexToNsmulShortComplex n).τ₃ = eqToHom (tateShortComplex_X₃ G) :=
  (rfl)

end CategoryTheory.Functor

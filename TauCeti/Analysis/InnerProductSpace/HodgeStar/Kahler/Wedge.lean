/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
-- Private: orthonormal coordinates and the `4 × 4` determinant are used only in proofs.
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Wedge products with the Kähler form on a Hermitian four-space

Let `V` be a four-dimensional real inner product space with an orthogonal complex structure `J`,
oriented as a complex space, and let `ω` be its Kähler form. This file evaluates two wedge
products of forms on a positively oriented unitary frame `e`, `J e₀ = e₁`, `J e₂ = e₃`, through
the Hodge star of `ω` and of the complex line `x ∧ J x`.

It also computes the Hodge star of a covector through `ω`: `⋆x^♭ = ω ∧ (J x)^♭`, which is
`⋆x = ω ∧ J x` in `⋀³ V`. Since `ω` is self-dual, the star of the four-form `ω ∧ β` is the inner
product `⟪ω, β⟫`. On an almost-Kähler four-manifold these two identities turn the codifferential
`d*a = -⋆d⋆a` of a one-form `a` into `-⟪ω, d(J a)⟫`, because `dω = 0`.

## Main results

In the namespace `TauCeti.AlmostComplexStructure`:

* `wedge_alternatingFormEquiv_kahlerForm_apply`: `ω ∧ β = ⟪ω, β⟫ vol`.
* `wedge_wedge_ofSubsingleton_innerSL_apply`:
  `(J x)^♭ ∧ x^♭ ∧ β = (β(x, J x) - ‖x‖² ⟪ω, β⟫) vol`.
* `hodgeStar_ιMulti_one_eq_wedge_kahlerForm`: `⋆x = ω ∧ J x` for a vector `x`.
* `formHodgeStar_ofSubsingleton_innerSL`: `⋆x^♭ = ω ∧ (J x)^♭` for the covector `x^♭ = ⟪x, ·⟫`.
* `formHodgeStar_wedge_alternatingFormEquiv_kahlerForm_apply_zero`: `⋆(ω ∧ β) = ⟪ω, β⟫` for a
  two-form `β`.
-/

public section

open Module exteriorPower ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = 4)]
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hkl : 2 + 2 = finrank ℝ V)

include h₀ h₂ in
/-- **`ω ∧ β = ⟪ω, β⟫ vol`**: the wedge of the Kähler form with a two-form `β`, evaluated on a
positively oriented unitary frame, is the inner product of `ω` with `β`. -/
theorem wedge_alternatingFormEquiv_kahlerForm_apply (β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedge (alternatingFormEquiv V 2 J.kahlerForm) β (e ∘ finCongr (hkl.trans Fact.out)) =
      ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm β⟫ := by
  obtain ⟨o, he⟩ : ∃ o, e.toBasis.orientation = o := ⟨_, rfl⟩
  rw [o.wedge_apply_orthonormalBasis even_two hkl e he,
    ← o.alternatingFormInner_formHodgeStar_left even_two, o.formHodgeStar_alternatingFormEquiv,
    hodgeStar_kahlerForm h₀ h₂ hkl he, alternatingFormInner_apply, LinearEquiv.symm_apply_apply]

include h₀ h₂ in
/-- **`(J x)^♭ ∧ x^♭ ∧ β = (β(x, J x) - ‖x‖² ⟪ω, β⟫) vol`**: the wedge of the covectors of `J x`
and `x` with a two-form `β`, evaluated on a positively oriented unitary frame. Here
`β(x, J x) - ‖x‖² ⟪ω, β⟫ = -⟪⋆(x ∧ J x), β⟫`. -/
theorem wedge_wedge_ofSubsingleton_innerSL_apply (x : V) (β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedge (wedge (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (J x)))
      (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ x))) β (e ∘ finCongr (hkl.trans Fact.out)) =
      β ![x, J x] - ‖x‖ ^ 2 * ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm β⟫ := by
  obtain ⟨o, he⟩ : ∃ o, e.toBasis.orientation = o := ⟨_, rfl⟩
  have hw : wedge (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (J x)))
      (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ x)) =
        alternatingFormEquiv V 2 (-ιMulti ℝ 2 ![x, J x]) := by
    ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, wedge_apply_one_one, alternatingFormEquiv_apply, inner_neg_left, inner_ιMulti_two]
    simp only [Fin.isValue, ofSubsingleton_apply_apply, Matrix.cons_val_fin_one,
      coe_innerSL_apply, neg_sub]
    ring
  set β₂ := (alternatingFormEquiv V 2).symm β with hβ₂
  have hβ : β = alternatingFormEquiv V 2 β₂ := by rw [hβ₂, LinearEquiv.apply_symm_apply]
  have hsym (y z : ⋀[ℝ]^2 V) : ⟪y, o.hodgeStar hkl z⟫ = ⟪o.hodgeStar hkl y, z⟫ :=
    (o.isSymmetric_hodgeStar_of_even even_two hkl y z).symm
  rw [hw, o.wedge_apply_orthonormalBasis even_two hkl e he, hβ,
    o.formHodgeStar_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv, hsym, map_neg,
    hodgeStar_ιMulti_apply h₀ h₂ hkl he, alternatingFormEquiv_apply, inner_neg_left,
    inner_sub_left, real_inner_smul_left, real_inner_comm β₂, real_inner_comm β₂]
  ring

/-! ### The Hodge star of a covector -/

variable {o : Orientation ℝ V (Fin 4)}

include h₀ h₂ in
/-- **The Hodge star of a vector is `ω ∧ J x`**: for the complex orientation, `⋆x = ω ∧ J x` in
`⋀³ V`. In a unitary frame, `⋆e₀ = e₁ ∧ e₂ ∧ e₃ = ω ∧ e₁`. -/
theorem hodgeStar_ιMulti_one_eq_wedge_kahlerForm (he : e.toBasis.orientation = o)
    (hkl : 1 + 3 = finrank ℝ V) (x : V) :
    o.hodgeStar hkl (ιMulti ℝ 1 ![x]) =
      exteriorPower.wedge ℝ V 2 1 J.kahlerForm (ιMulti ℝ 1 ![J x]) := by
  have happ (a b c : V) : Fin.append ![a, b] ![c] = ![a, b, c] := by
    ext i
    fin_cases i <;> rfl
  refine ext_inner_ιMulti fun w ↦ ?_
  -- Paired with `w₀ ∧ w₁ ∧ w₂`, the left side is the volume of `(x, w₀, w₁, w₂)`, and the right
  -- side is a sum of two `3 × 3` Gram determinants, by `ω = e₀ ∧ e₁ + e₂ ∧ e₃`; both are
  -- polynomials in the coordinates of `x` and `w` in the frame `e`.
  have hvol : Fin.append ![x] w ∘ Fin.cast (hkl.trans Fact.out).symm = ![x, w 0, w 1, w 2] := by
    ext i
    fin_cases i <;> rfl
  rw [← alternatingFormEquiv_apply, ← o.formHodgeStar_alternatingFormEquiv,
    o.formHodgeStar_alternatingFormEquiv_ιMulti_apply, hvol,
    kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂]
  -- `Matrix.det_fin_three` read at the index type `Fin (2 + 1)` that `wedge_ιMulti` produces.
  have hdet (A : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) : A.det = _ := Matrix.det_fin_three A
  simp only [map_add, LinearMap.add_apply, inner_add_left, wedge_ιMulti, happ,
    inner_ιMulti_ιMulti, hdet, o.volumeForm_robust e he, Basis.det_apply, Matrix.det_fin_four,
    Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ← e.repr_apply_apply]
  simp only [e.inner_eq_sum_repr, conj_trivial, Fin.sum_univ_four, repr_apply h₀ h₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

include h₀ h₂ in
/-- **The Hodge star of a covector is `ω ∧ (J x)^♭`**: for the complex orientation, the Hodge star
of the covector `x^♭ = ⟪x, ·⟫` is the wedge of the Kähler form with the covector of `J x`. -/
theorem formHodgeStar_ofSubsingleton_innerSL (he : e.toBasis.orientation = o)
    (hkl : 1 + 3 = finrank ℝ V) (x : V) :
    o.formHodgeStar hkl (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ x)) =
      wedge (alternatingFormEquiv V 2 J.kahlerForm)
        (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (J x))) := by
  rw [ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti,
    ofSubsingleton_innerSL_eq_alternatingFormEquiv_ιMulti, o.formHodgeStar_alternatingFormEquiv,
    hodgeStar_ιMulti_one_eq_wedge_kahlerForm h₀ h₂ he]
  exact alternatingFormEquiv_wedge (k := 2) (l := 1) _ _

include h₀ h₂ in
/-- **`⋆(ω ∧ β) = ⟪ω, β⟫`**: for the complex orientation, the Hodge star of the four-form `ω ∧ β`
is the inner product of the Kähler form with the two-form `β`. -/
theorem formHodgeStar_wedge_alternatingFormEquiv_kahlerForm_apply_zero
    (he : e.toBasis.orientation = o)
    (hkl : 2 + 2 + 0 = finrank ℝ V) (β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    o.formHodgeStar hkl (wedge (alternatingFormEquiv V 2 J.kahlerForm) β) 0 =
      alternatingFormInner V 2 (alternatingFormEquiv V 2 J.kahlerForm) β := by
  have h22 : 2 + 2 = finrank ℝ V := by omega
  -- Write `β = ⋆⋆β`, so that `⋆(ω ∧ ⋆(⋆β)) = ⟪ω, ⋆β⟫ = ⟪⋆ω, β⟫`, and `⋆ω = ω`.
  conv_lhs => rw [← o.formHodgeStar_formHodgeStar_of_even even_two h22 β]
  rw [o.formHodgeStar_wedge_formHodgeStar_apply_zero h22 hkl,
    ← o.alternatingFormInner_formHodgeStar_left even_two h22,
    o.formHodgeStar_alternatingFormEquiv, hodgeStar_kahlerForm h₀ h₂ h22 he]

end TauCeti.AlmostComplexStructure

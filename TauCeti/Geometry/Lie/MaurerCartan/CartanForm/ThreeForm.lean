/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.CartanThreeForm
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.LeftInvariantForm
public import TauCeti.Geometry.Lie.MaurerCartan.CartanForm
public import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm

/-!
# The Cartan three-form of a Lie group

Let `G` be a Lie group with Lie algebra `𝔤`, and let `B` be an `Ad`-invariant bilinear form on `𝔤`.
The **Cartan three-form** `χ` of `B` (`TauCeti.Lie.cartanThreeForm`) is the left-invariant
three-form on `G` with the value `B(ξ, [η, ζ])` at the identity. In terms of the left and right
Maurer–Cartan forms `θ` and `θ_R`,

`χ(v₀, v₁, v₂) = B(θ v₀, [θ v₁, θ v₂]) = B(θ_R v₀, [θ_R v₁, θ_R v₂])`,

and `χ` is closed. For symmetric `B` it is the Cartan form `TauCeti.Lie.cartanForm` of the invariant
polynomial `B` (`TauCeti.Lie.cartanForm_eq_cartanThreeForm`).

## Main definitions

* `TauCeti.Lie.cartanThreeForm B hB`: the Cartan three-form of an `Ad`-invariant form.

## Main results

* `TauCeti.Lie.cartanThreeForm_apply`, `TauCeti.Lie.cartanThreeForm_apply_right`: its values in
  terms of the left and right Maurer–Cartan forms.
* `TauCeti.Lie.isClosed_cartanThreeForm`: the Cartan three-form is closed.
* `TauCeti.Lie.cartanForm_eq_cartanThreeForm`: it is the Cartan form of an invariant polynomial of
  degree two.

## References

* A. Alekseev, A. Malkin, E. Meinrenken, *Lie group valued moment maps*, J. Differential Geom. 48
  (1998), 445–495.
-/

public section

noncomputable section

open GroupLieAlgebra (bracketCLM bracketCLM_apply)
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- The **Cartan three-form** of an `Ad`-invariant bilinear form `B` on the Lie algebra of `G`: the
left-invariant three-form with the value `B(ξ, [η, ζ])` at the identity
(`LinearMap.BilinMap.cartanThreeForm`). It is bi-invariant, see
`TauCeti.Lie.cartanThreeForm_apply` and `TauCeti.Lie.cartanThreeForm_apply_right`. -/
def cartanThreeForm (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) :
    SmoothForm I G ℝ 3 :=
  leftInvariantSmoothForm I G ℝ 3 (AlternatingMap.toContinuousAlternatingMap
    (B.cartanThreeForm (lieInvariant_of_isInvariantForm_adjointRepresentation hB)))

variable (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)

/-- The Cartan three-form in terms of the left Maurer–Cartan form `θ`:
`χ(v₀, v₁, v₂) = B(θ v₀, [θ v₁, θ v₂])`. -/
theorem cartanThreeForm_apply (g : G) (v : Fin 3 → TangentSpace I g) :
    (cartanThreeForm B hB).val g v =
      B ((leftMaurerCartanForm I G).val g ![v 0])
        (bracketCLM I G ((leftMaurerCartanForm I G).val g ![v 1])
          ((leftMaurerCartanForm I G).val g ![v 2])) := by
  rw [cartanThreeForm, leftInvariantSmoothForm_val, leftInvariantForm_apply,
    leftMaurerCartanForm_apply, leftMaurerCartanForm_apply, leftMaurerCartanForm_apply,
    AlternatingMap.coe_toContinuousAlternatingMap]
  -- The translates of the vectors lie in the tangent space at `g⁻¹ * g`, which is the Lie algebra
  -- only by definition, so the steps are composed as terms.
  exact (LinearMap.BilinMap.cartanThreeForm_apply (B := B)
    (hB := lieInvariant_of_isInvariantForm_adjointRepresentation hB)
      fun i ↦ mfderiv I I (g⁻¹ * ·) g (v i)).trans
      (congrArg (B (mfderiv I I (g⁻¹ * ·) g (v 0))) (bracketCLM_apply I G
        (mfderiv I I (g⁻¹ * ·) g (v 1)) (mfderiv I I (g⁻¹ * ·) g (v 2))).symm)

/-- **The Cartan three-form is closed.** -/
theorem isClosed_cartanThreeForm : (cartanThreeForm B hB).IsClosed := by
  rw [cartanThreeForm, isClosed_leftInvariantSmoothForm_iff]
  exact LinearMap.BilinMap.trivialD_cartanThreeForm

/-- The Cartan three-form in terms of the right Maurer–Cartan form `θ_R`:
`χ(v₀, v₁, v₂) = B(θ_R v₀, [θ_R v₁, θ_R v₂])`. -/
theorem cartanThreeForm_apply_right (g : G) (v : Fin 3 → TangentSpace I g) :
    (cartanThreeForm B hB).val g v =
      B ((rightMaurerCartanForm I G).val g ![v 0])
        (bracketCLM I G ((rightMaurerCartanForm I G).val g ![v 1])
          ((rightMaurerCartanForm I G).val g ![v 2])) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  simp only [rightMaurerCartanForm_apply_eq_adjointContinuousLinearMap]
  rw [cartanThreeForm_apply, ← adjointContinuousLinearMap_apply_of_eq_lie
    (bracketCLM_apply I G)]
  simpa only [adjointRepresentation_apply] using (hB.apply g _ _).symm

/-- **The Cartan three-form of a symmetric form `B` is the Cartan form of the invariant polynomial
`B`** of degree two: the transgression form `TauCeti.Lie.cartanForm`, for the Lie bracket `β`. -/
theorem cartanForm_eq_cartanThreeForm {β : E →L[ℝ] E →L[ℝ] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆)
    (f : invariantPolynomials I G ℝ 2) (hf : ∀ v, f.val v = B (v 0) (v 1)) :
    cartanForm (k := 1) β f = cartanThreeForm B hB := by
  let μ : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap B
  have hμ (a b : GroupLieAlgebra I G) : μ a b = B a b := LinearMap.toContinuousBilinearMap_apply ..
  rw [cartanForm_eq_of_bilinear hβ f (B := μ) fun v ↦ (hf v).trans (hμ _ _).symm]
  refine Subtype.ext (funext fun g ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  let r (i : Fin 3) : GroupLieAlgebra I G := (rightMaurerCartanForm I G).val g ![v i]
  let A := -rightMaurerCartanForm I G
  -- The negation of a form is taken pointwise, in `E`; the right side negates in the Lie algebra,
  -- which is `E` only by definition, so the coercion lemmas leave the two negations apart.
  have hA (i : Fin 3) : A.val g ![v i] = -r i := rfl
  have hAA (i j : Fin 3) : (SmoothForm.wedgeWith β A A).val g ![v i, v j] =
      ((2 : ℝ) • ⁅r i, r j⁆ :) := by
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply_one_one, hA, hA]
    refine (congrArg₂ (fun a b : GroupLieAlgebra I G ↦ a - b) (hβ (-r i) (-r j))
      (hβ (-r j) (-r i))).trans ?_
    rw [neg_lie, lie_neg, neg_neg, neg_lie, lie_neg, neg_neg, ← lie_skew (r j) (r i),
      sub_neg_eq_add, two_smul]
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  have e₁ := SmoothForm.wedgeWith_apply_two_one μ (SmoothForm.wedgeWith β A A) A g (v 0) (v 1) (v 2)
  rw [← hv, hAA, hAA, hAA, hA, hA, hA, hμ, hμ, hμ] at e₁
  have hχ : (cartanThreeForm B hB).val g v = B (r 0) ⁅r 1, r 2⁆ :=
    (cartanThreeForm_apply_right hB g v).trans
      (congrArg (B (r 0)) (bracketCLM_apply I G (r 1) (r 2)))
  have hinv := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  rw [hχ]
  refine (congrArg (-(6 : ℝ)⁻¹ • ·) e₁).trans ?_
  -- The polarization of an invariant polynomial is symmetric.
  have hs (x y : GroupLieAlgebra I G) : B x y = B y x := by
    have h := ContinuousMultilinearMap.mem_symmetric.1 (mem_invariantPolynomials_iff.1 f.property).1
      ![y, x] (Equiv.swap 0 1)
    exact (hf _).symm.trans (h.trans (hf _))
  simp only [map_smul, map_neg, LinearMap.smul_apply, smul_eq_mul]
  rw [hinv.apply_lie_assoc, hinv.apply_lie_assoc, hs ⁅r 1, r 2⁆,
    ← lie_skew (r 2) (r 1), map_neg]
  ring

end TauCeti.Lie

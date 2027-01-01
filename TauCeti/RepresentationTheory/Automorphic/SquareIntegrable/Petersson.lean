/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.RepresentationTheory.Automorphic.SquareIntegrable.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Dynamics.Flow.IntegralDeriv
import TauCeti.MeasureTheory.Group.QuotientMeasure.Basic

/-!
# The Petersson form

Let `Δ` be a subgroup of `G × D`, where `G` is the archimedean group and `D` the group of finite
adelic points, let `χ` be a unitary character of `Δ` and `ν` a measure on the orbit space
`Δ \ (G × D)`. On the space `smoothSquareIntegrable I χ ν` of the smooth functions with character
`χ` under `Δ` that are square integrable with all their derivatives, the **Petersson form** is

`⟨f, f'⟩ = ∫ conj (f x) * f' x dν(x)`.

It is hermitian, and positive definite if `ν` is positive on nonempty open sets. If `ν` is invariant
under right translation, then so is the form, and the real Lie algebra of `G` acts by
skew-adjoint operators. So the actions of a maximal compact subgroup of `G`, of the Lie algebra and
of `D` are unitary on every space of automorphic forms contained in `smoothSquareIntegrable I χ ν`.
This is the input for the semisimplicity of such a space.

Skew-adjointness is integration by parts: the integral of the derivative of `conj f * f'` along
`x ↦ x exp(tX)` vanishes, because right translation preserves `ν`.

Suppose that `ν` is invariant under right translation and positive on nonempty open sets. If `f ≠ 0`
is square integrable and a right translate of `f` is `c f`, then `‖c‖ = 1`
(`norm_eq_one_of_rightTranslate_eq_smul`). So let `y` act on `f ≠ 0` by the scalar `c`, for instance
a central `y`, and let `θ` be a character with `‖θ y‖ ‖c‖ ≠ 1`, such as a nonzero real power of the
norm if `‖c‖ = 1`. Then `θ f` is not square integrable over `Δ \ (G × D)` for any subgroup `Δ` under
which it has a unitary character (`not_memLp_norm_mulCharacter`). If `y` is central, then
such a `Δ` does not contain `y`: it can be the group `Γ` of rational points, but not `Γ Z`. For
these two statements the derivatives of the functions play no role.

## Main definitions

* `TauCeti.adelicSmoothFunctions.peterssonForm I χ ν`: the Petersson form.

## Main results

* `TauCeti.adelicSmoothFunctions.isPosDef_peterssonForm`: it is hermitian, and positive
  definite if `ν` is positive on nonempty open sets.
* `TauCeti.adelicSmoothFunctions.isInvariantSesqForm_peterssonForm`: it is invariant under right
  translation if `ν` is.
* `TauCeti.adelicSmoothFunctions.peterssonForm_lie_one_tmul_left`: for a right invariant measure the
  real Lie algebra acts by skew-adjoint operators, and
  `TauCeti.adelicSmoothFunctions.peterssonForm_lie_left`: the adjoint of the action of `Z` in the
  complexified Lie algebra is that of `-conj Z`.
* `TauCeti.adelicSmoothFunctions.not_memLp_norm_mulCharacter`: if `y` acts on `f` by a scalar and
  on the twist `θ f` by one that is not of absolute value one, then `θ f` is not square integrable.
* `TauCeti.adelicSmoothFunctions.peterssonForm_mulCharacter`: multiplication by a unitary character
  preserves the form.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open MeasureTheory MulAction Set
open scoped ComplexConjugate ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompleteSpace E]
  {D : Type*} [Group D] [TopologicalSpace D]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

local instance : LieGroup I 1 G := LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Translation along a one-parameter subgroup -/

/-- The derivative of `conj f * f'` along the curve `s ↦ x exp(sX)` at `s = 0`. -/
private theorem hasDerivAt_conj_mul [T2Space G] (f f' : adelicSmoothFunctions I G D)
    (X : GroupLieAlgebra I G) (x : G × D) :
    HasDerivAt (fun s : ℝ ↦
        conj (f.val (x * (mulInvariantExp (I := I) (G := G) (s • X), 1))) *
          f'.val (x * (mulInvariantExp (I := I) (G := G) (s • X), 1)))
      (conj ((derivedAction I G D (1 ⊗ₜ[ℝ] X) f).val x) * f'.val x +
        conj (f.val x) * (derivedAction I G D (1 ⊗ₜ[ℝ] X) f').val x) 0 := by
  have h := hasDerivAt_apply_mul_mulInvariantExp_smul_zero X f x.1 x.2
  have h' := hasDerivAt_apply_mul_mulInvariantExp_smul_zero X f' x.1 x.2
  simpa only [Prod.mul_def, mul_one, starRingEnd_apply, zero_smul, mulInvariantExp_zero] using
    h.star.fun_mul h'

/-- Right translation by `exp(tX)`, as a flow on the orbit space. -/
private def expFlow [T2Space G] (Δ : Subgroup (G × D)) [ContinuousConstSMul Δ (G × D)]
    (X : GroupLieAlgebra I G) : Flow ℝ (orbitRel.Quotient Δ (G × D)) where
  toFun t q := MulOpposite.op ((mulInvariantExp (I := I) (G := G) (t • X), 1) : G × D) • q
  cont' := by
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    have h := GroupLieAlgebra.continuous_mulInvariantExp_smul (I := I) (G := G) X
    have h' : Continuous fun p : ℝ × (G × D) ↦
        MulOpposite.op ((mulInvariantExp (I := I) (G := G) (p.1 • X), 1) : G × D) • p.2 := by
      simp only [op_smul_eq_mul, Prod.mul_def, mul_one]
      exact ((continuous_fst.comp continuous_snd).mul (h.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)
    rw [← (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_quotientMk (Γ := Δ) (T := G × D))).continuous_comp_iff]
    exact (continuous_quot_mk.comp h').congr fun p ↦ (orbitRel.Quotient.smul_mk (K := Δ)
      (MulOpposite.op ((mulInvariantExp (I := I) (G := G) (p.1 • X), 1) : G × D)) p.2).symm
  map_add' s t q := by
    rw [smul_smul, ← MulOpposite.op_mul, Prod.mk_mul_mk, one_mul, ← mulInvariantExp_add_smul,
      add_comm]
  map_zero' q := by
    rw [zero_smul, mulInvariantExp_zero, ← Prod.one_eq_mk, MulOpposite.op_one, one_smul]

private theorem expFlow_apply [T2Space G] (Δ : Subgroup (G × D)) [ContinuousConstSMul Δ (G × D)]
    (X : GroupLieAlgebra I G) (t : ℝ) (q : orbitRel.Quotient Δ (G × D)) :
    expFlow Δ X t q =
      MulOpposite.op ((mulInvariantExp (I := I) (G := G) (t • X), 1) : G × D) • q :=
  rfl

variable {Δ : Subgroup (G × D)} {χ : Δ →* Circle}
  [MeasurableSpace (orbitRel.Quotient Δ (G × D))] [BorelSpace (orbitRel.Quotient Δ (G × D))]
  {ν : Measure (orbitRel.Quotient Δ (G × D))}

/-! ### The form -/

section Form

variable [ContinuousConstSMul D D]

/-- The product `conj f * f'` of two functions in `smoothSquareIntegrable I χ ν` is integrable over
the orbit space. -/
theorem integrable_conj_apply_out_mul_apply_out {f f' : adelicSmoothFunctions I G D}
    (hf : f ∈ smoothSquareIntegrable I χ ν) (hf' : f' ∈ smoothSquareIntegrable I χ ν) :
    Integrable (fun q : orbitRel.Quotient Δ (G × D) ↦ conj (f.val q.out) * f'.val q.out) ν := by
  refine ((memLp_norm_apply_out hf).integrable_mul (memLp_norm_apply_out hf')).mono'
    (continuous_conj_apply_out_mul_apply_out (smoothSquareIntegrable_le_leftEquivariant I χ ν hf)
      (smoothSquareIntegrable_le_leftEquivariant I χ ν hf')).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  simp

variable (I χ ν) in
/-- The **Petersson form** `⟨f, f'⟩ = ∫ conj f * f' dν` over the orbit space `Δ \ (G × D)`, on the
smooth functions with unitary character `χ` under `Δ` that are square integrable with all their
derivatives. It is conjugate linear in the first variable. -/
def peterssonForm : smoothSquareIntegrable I χ ν →ₗ⋆[ℂ] smoothSquareIntegrable I χ ν →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun f f' ↦ ∫ q, conj (f.val.val q.out) * f'.val.val q.out ∂ν)
    (fun f₁ f₂ f' ↦ by
      simpa [add_mul] using integral_add
        (integrable_conj_apply_out_mul_apply_out f₁.property f'.property)
        (integrable_conj_apply_out_mul_apply_out f₂.property f'.property))
    (fun c f f' ↦ by simp [mul_assoc, integral_const_mul])
    (fun f f₁ f₂ ↦ by
      simpa [mul_add] using integral_add
        (integrable_conj_apply_out_mul_apply_out f.property f₁.property)
        (integrable_conj_apply_out_mul_apply_out f.property f₂.property))
    (fun c f f' ↦ by simp [mul_left_comm _ c, integral_const_mul])

@[simp]
theorem peterssonForm_apply (f f' : smoothSquareIntegrable I χ ν) :
    peterssonForm I χ ν f f' = ∫ q, conj (f.val.val q.out) * f'.val.val q.out ∂ν :=
  (rfl)

/-- The Petersson form of a function with itself is `∫ ‖f‖²`. -/
theorem peterssonForm_self (f : smoothSquareIntegrable I χ ν) :
    peterssonForm I χ ν f f = ((∫ q, ‖f.val.val q.out‖ ^ 2 ∂ν : ℝ) : ℂ) := by
  simp only [peterssonForm_apply, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- The Petersson form is hermitian. -/
theorem isSymm_peterssonForm : (peterssonForm I χ ν).IsSymm :=
  LinearMap.isSymm_def.mpr fun f f' ↦ by
    simp only [peterssonForm_apply, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]

omit [LieGroup I ∞ G] [CompleteSpace E] [BorelSpace (orbitRel.Quotient Δ (G × D))] in
/-- The integral of `‖f‖²` over the orbit space is positive for a square-integrable `f ≠ 0` with a
unitary character under `Δ`, if every nonempty open subset has positive measure. -/
theorem integral_norm_sq_apply_out_pos [ν.IsOpenPosMeasure] {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftEquivariant I (Circle.toUnits.comp χ))
    (hL : MemLp (fun q : orbitRel.Quotient Δ (G × D) ↦ ‖f.val q.out‖) 2 ν) (hf0 : f ≠ 0) :
    0 < ∫ q : orbitRel.Quotient Δ (G × D), ‖f.val q.out‖ ^ 2 ∂ν := by
  obtain ⟨x, hx⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra! h
    exact hf0 (Subtype.ext (funext h))
  refine integral_pos_of_integrable_nonneg_ne_zero (x := Quotient.mk _ x)
    ((continuous_norm_apply_out hf).pow 2) hL.integrable_sq (fun _ ↦ sq_nonneg _) ?_
  simpa [norm_apply_out_mk hf] using hx

/-- **The Petersson form is positive definite** if every nonempty open subset of the orbit space has
positive measure. -/
instance isPosDef_peterssonForm [ν.IsOpenPosMeasure] : (peterssonForm I χ ν).IsPosDef where
  isSymm := isSymm_peterssonForm
  re_apply_self_pos f hf := by
    rw [peterssonForm_self, RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact integral_norm_sq_apply_out_pos
      (smoothSquareIntegrable_le_leftEquivariant I χ ν f.property)
      (memLp_norm_apply_out f.property) fun h ↦ hf (Subtype.ext h)

/-- Multiplication by a smooth unitary character preserves the Petersson form. -/
theorem peterssonForm_mulCharacter {θ : smoothCharacters I G D} {χ' : Δ →* Circle}
    (hθ : ∀ x, ‖(θ.val x : ℂ)‖ = 1) (hχ' : ∀ δ : Δ, (χ' δ : ℂ) = θ.val δ * χ δ)
    (f f' : smoothSquareIntegrable I χ ν) :
    peterssonForm I χ' ν ⟨_, mulCharacter_mem_smoothSquareIntegrable hθ hχ' f.property⟩
      ⟨_, mulCharacter_mem_smoothSquareIntegrable hθ hχ' f'.property⟩ =
        peterssonForm I χ ν f f' := by
  have h (x : G × D) : conj (θ.val x : ℂ) * θ.val x = 1 := by
    rw [Complex.conj_mul', hθ, Complex.ofReal_one, one_pow]
  simp only [peterssonForm_apply, mulCharacter_apply, map_mul]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  linear_combination (conj (f.val.val q.out) * f'.val.val q.out) * h q.out

end Form

/-! ### Invariance -/

section Translation

variable [SeparatelyContinuousMul D]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Δ (G × D)) ν]

/-- **The Petersson form is invariant under right translation** if the measure is. -/
theorem isInvariantSesqForm_peterssonForm :
    (smoothSquareIntegrableRepresentation I χ ν).IsInvariantSesqForm (peterssonForm I χ ν) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  refine Representation.isInvariantSesqForm_iff.mpr fun y f f' ↦ ?_
  simpa only [peterssonForm_apply, coe_smoothSquareIntegrableRepresentation, rightTranslate_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Prod.mul_def] using
    integral_smul_out_eq_self ν (f := fun x ↦ conj (f.val.val x) * f'.val.val x)
      (conj_apply_smul_mul_apply_smul (smoothSquareIntegrable_le_leftEquivariant I χ ν f.property)
        (smoothSquareIntegrable_le_leftEquivariant I χ ν f'.property)) (MulOpposite.op y)

omit [CompleteSpace E] in
/-- Let `ν` be invariant under right translation and positive on nonempty open sets, and let `f ≠ 0`
have a unitary character under `Δ` and be square integrable. If a right translate of `f` is a
multiple `c f`, then `‖c‖ = 1`. Nothing is assumed about the derivatives of `f`. -/
theorem norm_eq_one_of_rightTranslate_eq_smul [ν.IsOpenPosMeasure]
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftEquivariant I (Circle.toUnits.comp χ))
    (hL : MemLp (fun q : orbitRel.Quotient Δ (G × D) ↦ ‖f.val q.out‖) 2 ν) (hf0 : f ≠ 0)
    {y : G × D} {c : ℂ} (hc : rightTranslate I G D y f = c • f) : ‖c‖ = 1 := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have hy (x : G × D) : f.val (MulOpposite.op y • x) = c * f.val x := by
    simpa [Prod.mul_def] using congrFun (congrArg Subtype.val hc) x
  have h := integral_smul_out_eq_self ν (f := fun x ↦ ‖f.val x‖ ^ 2)
    (fun δ x ↦ by rw [norm_apply_smul hf]) (MulOpposite.op y)
  simp only [hy, norm_mul, mul_pow, integral_const_mul] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1
    ((mul_eq_right₀ (integral_norm_sq_apply_out_pos hf hL hf0).ne').1 h)

omit [CompleteSpace E] in
/-- **Nonunitary twists are not square integrable.** Let `ν` be invariant under right translation
and positive on nonempty open sets. Let `y` act on `f ≠ 0` by the scalar `c`, and let `θ f` have a
unitary character under `Δ`. If `‖θ y‖ ‖c‖ ≠ 1`, then `θ f` is not square integrable. -/
theorem not_memLp_norm_mulCharacter [ν.IsOpenPosMeasure] {θ : smoothCharacters I G D}
    {f : adelicSmoothFunctions I G D}
    (hf : mulCharacter θ f ∈ leftEquivariant I (Circle.toUnits.comp χ)) (hf0 : f ≠ 0)
    {y : G × D} {c : ℂ} (hc : rightTranslate I G D y f = c • f)
    (hθ : ‖(θ.val y : ℂ)‖ * ‖c‖ ≠ 1) :
    ¬MemLp (fun q : orbitRel.Quotient Δ (G × D) ↦ ‖(mulCharacter θ f).val q.out‖) 2 ν :=
  fun hL ↦ hθ <| by
    rw [← norm_mul]
    refine norm_eq_one_of_rightTranslate_eq_smul hf hL (by simpa using hf0) (y := y) ?_
    rw [rightTranslate_mulCharacter, hc, map_smul, smul_smul]

end Translation

/-! ### The action of the Lie algebra -/

section Lie

variable [ContinuousConstSMul D D]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Δ (G × D)) ν]

/-- **The real Lie algebra acts by skew-adjoint operators for the Petersson form** if the measure is
invariant under right translation: `⟨X f, f'⟩ = -⟨f, X f'⟩`. -/
theorem peterssonForm_lie_one_tmul_left (X : GroupLieAlgebra I G)
    (f f' : smoothSquareIntegrable I χ ν) :
    peterssonForm I χ ν ⁅(1 : ℂ) ⊗ₜ[ℝ] X, f⁆ f' =
      -peterssonForm I χ ν f ⁅(1 : ℂ) ⊗ₜ[ℝ] X, f'⁆ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousConstSMul Δ (G × D) := ⟨fun δ ↦ by
    simp only [Subgroup.smul_def, smul_eq_mul, Prod.mul_def]
    exact (continuous_const.mul continuous_fst).prodMk
      ((continuous_const_smul δ.val.2).comp continuous_snd)⟩
  have hχ := smoothSquareIntegrable_le_leftEquivariant I χ ν f.property
  have hχ' := smoothSquareIntegrable_le_leftEquivariant I χ ν f'.property
  rw [eq_neg_iff_add_eq_zero, peterssonForm_apply, peterssonForm_apply, ← integral_add
    (integrable_conj_apply_out_mul_apply_out (Subtype.property _) f'.property)
    (integrable_conj_apply_out_mul_apply_out f.property (Subtype.property _))]
  -- the integrand is the derivative of `conj f * f'` along the flow `q ↦ q exp(tX)`
  refine (expFlow Δ X).integral_eq_zero_of_hasDerivAt (fun t ↦ ?_)
    (integrable_conj_apply_out_mul_apply_out f.property f'.property) fun q ↦ ?_
  · -- `MeasureTheory.map_smul` needs every right translation to be measurable. Here only those by
    -- `G` are: multiplication on `D` is continuous in one variable only.
    ext s hs
    rw [Measure.map_apply ((expFlow Δ X).continuous_toFun t).measurable hs,
      funext (expFlow_apply Δ X t)]
    exact SMulInvariantMeasure.measure_preimage_smul _ hs
  · simp only [coe_lie_smoothSquareIntegrable]
    refine (hasDerivAt_conj_mul f.val f'.val X q.out).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    beta_reduce
    have hq (y : G × D) : MulOpposite.op y • q = Quotient.mk (orbitRel Δ (G × D)) (q.out * y) := by
      rw [← op_smul_eq_mul, ← orbitRel.Quotient.smul_mk, Quotient.out_eq]
    rw [expFlow_apply, hq, conj_apply_out_mk_mul_apply_out_mk hχ hχ']

/-- **The adjoint of the action of the complexified Lie algebra for the Petersson form**:
if the measure is invariant under right translation, then `⟨Z f, f'⟩ = -⟨f, conj Z f'⟩`, for the
conjugation of `ℂ ⊗ 𝔤` that fixes `𝔤`. -/
theorem peterssonForm_lie_left (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G)
    (f f' : smoothSquareIntegrable I χ ν) :
    peterssonForm I χ ν ⁅Z, f⁆ f' =
      -peterssonForm I χ ν f ⁅tmulConj (GroupLieAlgebra I G) Z, f'⁆ := by
  induction Z using TensorProduct.inductionOn with
  | tmul z X =>
    have h (c : ℂ) (g : smoothSquareIntegrable I χ ν) :
        ⁅c ⊗ₜ[ℝ] X, g⁆ = c • ⁅(1 : ℂ) ⊗ₜ[ℝ] X, g⁆ := by
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      exact smul_lie (L := ℂ ⊗[ℝ] GroupLieAlgebra I G) c _ g
    rw [tmulConj_tmul, h z f, h (conj z) f', LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul,
      peterssonForm_lie_one_tmul_left, smul_neg]
  | add Z W hZ hW =>
    have h (Z W) (g : smoothSquareIntegrable I χ ν) : ⁅Z + W, g⁆ = ⁅Z, g⁆ + ⁅W, g⁆ :=
      add_lie (L := ℂ ⊗[ℝ] GroupLieAlgebra I G) Z W g
    rw [map_add, h, h, map_add, LinearMap.add_apply, map_add, hZ, hW, neg_add]

end Lie

end TauCeti.adelicSmoothFunctions

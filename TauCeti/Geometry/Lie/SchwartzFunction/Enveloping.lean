/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.EnvelopingAlgebra.Complex
public import TauCeti.Geometry.Lie.SchwartzFunction.Operations
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# The enveloping algebra acting on Schwartz functions

Let `G` be a real Lie group with Lie algebra `𝔤` and a height `H`. The left and right actions of the
enveloping algebra `U(ℂ ⊗ 𝔤)` on complex smooth functions preserve the Schwartz functions relative
to `H`, and act on them by continuous linear maps. The seminorms

`f ↦ sup_g H g ^ r * ‖L(u) R(u') f g‖`, for `r : ℕ` and `u`, `u'` in `U(ℂ ⊗ 𝔤)`,

define the same space and the same topology as the seminorms along pairs of words in `𝔤` by which
`TauCeti.LieSchwartzFunction` is defined: a word is a monomial in `U(ℂ ⊗ 𝔤)`, and the monomials
span.

## Main definitions

* `TauCeti.LieSchwartzFunction.leftEnveloping`, `TauCeti.LieSchwartzFunction.rightEnveloping`: the
  actions of `U(ℂ ⊗ 𝔤)` on Schwartz functions, as homomorphisms into the continuous linear maps.
* `TauCeti.LieSchwartzFunction.envelopingSeminorm r u u'`: the seminorm above.

## Main results

* `TauCeti.LieSchwartzFunction.commute_leftEnveloping_rightEnveloping`: the two actions commute.
* `TauCeti.mem_schwartzSubmodule_iff_enveloping`: a smooth function is a Schwartz function if and
  only if `H g ^ r * ‖L(u) R(u') f g‖` is bounded for all `r`, `u` and `u'`.
* `TauCeti.LieSchwartzFunction.withSeminorms_envelopingSeminorm`: the seminorms
  `envelopingSeminorm` define the topology of the space of Schwartz functions.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- As for `Module.End` in `TauCeti.Geometry.Lie.EnvelopingAlgebra.Complex`.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSchwartzFunction

variable (I H) in
/-- Left differentiation `X ↦ -L_X` of Schwartz functions, as a homomorphism of Lie algebras. -/
private def leftDerivLieHom :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ (LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H) where
  toFun X := -leftDeriv X
  map_add' X Y := by rw [leftDeriv_add, neg_add]
  map_smul' c X := by rw [leftDeriv_smul, RingHom.id_apply, smul_neg, Complex.coe_smul]
  map_lie' {X Y} := ContinuousLinearMap.ext fun f ↦ by
    simp [LieRing.of_associative_ring_bracket, leftDeriv_lie]

variable (I H) in
/-- Right differentiation `X ↦ R_X` of Schwartz functions, as a homomorphism of Lie algebras. -/
private def rightDerivLieHom :
    GroupLieAlgebra I G →ₗ⁅ℝ⁆ (LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H) where
  toFun X := rightDeriv X
  map_add' := rightDeriv_add
  map_smul' c X := by rw [rightDeriv_smul, RingHom.id_apply, Complex.coe_smul]
  map_lie' {X Y} := ContinuousLinearMap.ext fun f ↦ by
    simp [LieRing.of_associative_ring_bracket, rightDeriv_lie]

variable (I H) in
/-- **The left action of `U(ℂ ⊗ 𝔤)` on Schwartz functions** by continuous linear maps, the
restriction of `TauCeti.leftEnvelopingAction`. -/
def leftEnveloping : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
    (LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H) :=
  UniversalEnvelopingAlgebra.lift ℂ ((leftDerivLieHom I H).liftBaseChange ℂ)

variable (I H) in
/-- **The right action of `U(ℂ ⊗ 𝔤)` on Schwartz functions** by continuous linear maps, the
restriction of `TauCeti.rightEnvelopingAction`. -/
def rightEnveloping : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
    (LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H) :=
  UniversalEnvelopingAlgebra.lift ℂ ((rightDerivLieHom I H).liftBaseChange ℂ)

/-- The left action of a generator `c ⊗ X` on Schwartz functions is `-c L_X`. -/
theorem leftEnveloping_ι_tmul (c : ℂ) (X : GroupLieAlgebra I G) :
    leftEnveloping I H (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) = -(c • leftDeriv X) := by
  rw [leftEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul,
    ← smul_neg]
  -- `leftDerivLieHom I H X` is `-leftDeriv X` by definition.
  rfl

/-- The right action of a generator `c ⊗ X` on Schwartz functions is `c R_X`. -/
theorem rightEnveloping_ι_tmul (c : ℂ) (X : GroupLieAlgebra I G) :
    rightEnveloping I H (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) = c • rightDeriv X := by
  rw [rightEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul]
  -- `rightDerivLieHom I H X` is `rightDeriv X` by definition.
  rfl

/-- An action `σ` of `U(ℂ ⊗ 𝔤)` on Schwartz functions is the restriction of an action `ρ` on smooth
functions if this holds for the generators. -/
private theorem toContMDiffMap_of_ι_tmul
    {σ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      (LieSchwartzFunction I H →L[ℂ] LieSchwartzFunction I H)}
    {ρ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₐ[ℂ]
      Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : ∀ c X f, toContMDiffMap I H (σ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) f) =
      ρ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) (toContMDiffMap I H f))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    toContMDiffMap I H (σ u f) = ρ u (toContMDiffMap I H f) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing f with
  | ι x =>
    induction x with
    | tmul c X => exact h c X f
    | add x y hx hy => simp only [map_add, add_apply, LinearMap.add_apply, hx, hy]
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => simp only [map_add, add_apply, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

@[simp]
theorem toContMDiffMap_leftEnveloping
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    toContMDiffMap I H (leftEnveloping I H u f) =
      leftEnvelopingAction I G u (toContMDiffMap I H f) :=
  toContMDiffMap_of_ι_tmul (fun c X f ↦ by
    rw [leftEnveloping_ι_tmul, leftEnvelopingAction_ι_tmul]; simp) u f

@[simp]
theorem toContMDiffMap_rightEnveloping
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    toContMDiffMap I H (rightEnveloping I H u f) =
      rightEnvelopingAction I G u (toContMDiffMap I H f) :=
  toContMDiffMap_of_ι_tmul (fun c X f ↦ by
    rw [rightEnveloping_ι_tmul, rightEnvelopingAction_ι_tmul]; simp) u f

@[simp]
theorem coe_leftEnveloping
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    ⇑(leftEnveloping I H u f) = leftEnvelopingAction I G u (toContMDiffMap I H f) := by
  rw [← coe_toContMDiffMap, toContMDiffMap_leftEnveloping]

@[simp]
theorem coe_rightEnveloping
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (f : LieSchwartzFunction I H) :
    ⇑(rightEnveloping I H u f) = rightEnvelopingAction I G u (toContMDiffMap I H f) := by
  rw [← coe_toContMDiffMap, toContMDiffMap_rightEnveloping]

/-- **The left and right actions of `U(ℂ ⊗ 𝔤)` on Schwartz functions commute.** -/
theorem commute_leftEnveloping_rightEnveloping
    (u u' : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    Commute (leftEnveloping I H u) (rightEnveloping I H u') :=
  ContinuousLinearMap.ext fun f ↦ toContMDiffMap_injective <| by
    simpa only [mul_apply_eq_comp, toContMDiffMap_leftEnveloping,
      toContMDiffMap_rightEnveloping] using
      LinearMap.congr_fun (commute_leftEnvelopingAction_rightEnvelopingAction u u').eq
        (toContMDiffMap I H f)

/-! ### The seminorms of pairs of elements of the enveloping algebra -/

/-- The seminorm `f ↦ sup_g H g ^ r * ‖L(u) R(u') f g‖` of an exponent `r` and two elements `u`,
`u'` of the enveloping algebra. -/
def envelopingSeminorm (r : ℕ)
    (u u' : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    Seminorm ℂ (LieSchwartzFunction I H) :=
  (seminorm r [] []).comp (leftEnveloping I H u ∘L rightEnveloping I H u').toLinearMap

theorem envelopingSeminorm_apply (r : ℕ)
    (u u' : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : LieSchwartzFunction I H) :
    envelopingSeminorm r u u' f = ⨆ g, H g ^ r * ‖leftEnvelopingAction I G u
      (rightEnvelopingAction I G u' (toContMDiffMap I H f)) g‖ := by
  rw [envelopingSeminorm, Seminorm.comp_apply, seminorm_apply]
  simp only [invariantDeriv_nil_nil, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    coe_leftEnveloping, toContMDiffMap_rightEnveloping]

theorem continuous_envelopingSeminorm (r : ℕ)
    (u u' : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    Continuous (envelopingSeminorm r u u' : Seminorm ℂ (LieSchwartzFunction I H)) :=
  (continuous_seminorm r [] []).comp (leftEnveloping I H u ∘L rightEnveloping I H u').continuous

end LieSchwartzFunction

/-- The norm of `L(u) R(u') f` for the monomials `u`, `u'` of two words is that of the iterated
invariant derivative `L_w R_v f`. -/
theorem norm_leftEnvelopingAction_prod_rightEnvelopingAction_prod
    (w v : List (GroupLieAlgebra I G)) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (g : G) :
    ‖leftEnvelopingAction I G
        (w.map fun X ↦ UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)).prod
      (rightEnvelopingAction I G
        (v.map fun X ↦ UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)).prod f) g‖ =
      ‖invariantDeriv w v f g‖ := by
  rw [coe_leftEnvelopingAction_prod, coe_rightEnvelopingAction_prod, invariantDeriv_def]
  simp

/-- **Schwartz functions through the enveloping algebra.** A smooth function `f` is a Schwartz
function relative to `H` if and only if `H g ^ r * ‖L(u) R(u') f g‖` is bounded for every `r` and
all elements `u`, `u'` of the enveloping algebra. -/
theorem mem_schwartzSubmodule_iff_enveloping {f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} :
    f ∈ schwartzSubmodule I H ↔
      ∀ (r : ℕ) (u u' : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
        ∃ C : ℝ, ∀ g,
          H g ^ r * ‖leftEnvelopingAction I G u (rightEnvelopingAction I G u' f) g‖ ≤ C := by
  refine ⟨fun hf r u u' ↦ ?_, fun h ↦ mem_schwartzSubmodule.2 fun r w v ↦ ?_⟩
  · let F := LieSchwartzFunction.ofContMDiffMap f hf
    obtain ⟨C, hC⟩ := mem_schwartzSubmodule.1 (LieSchwartzFunction.toContMDiffMap_mem
      (LieSchwartzFunction.leftEnveloping I H u (LieSchwartzFunction.rightEnveloping I H u' F)))
      r [] []
    exact ⟨C, fun g ↦ by simpa [F] using hC g⟩
  · obtain ⟨C, hC⟩ := h r _ _
    exact ⟨C, fun g ↦ by
      rw [← norm_leftEnvelopingAction_prod_rightEnvelopingAction_prod w v f g]
      exact hC g⟩

/-- **The topology through the enveloping algebra.** The seminorms
`f ↦ sup_g H g ^ r * ‖L(u) R(u') f g‖`, for `r : ℕ` and `u`, `u'` in the enveloping algebra, define
the topology of the space of Schwartz functions. -/
theorem LieSchwartzFunction.withSeminorms_envelopingSeminorm :
    WithSeminorms fun i : ℕ × UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) ×
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) ↦
        (envelopingSeminorm i.1 i.2.1 i.2.2 : Seminorm ℂ (LieSchwartzFunction I H)) := by
  refine (withSeminorms I H).congr (fun i ↦ ?_) (Seminorm.IsBounded.of_real fun i ↦ ?_)
  · obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (withSeminorms I H) _
      (continuous_envelopingSeminorm (H := H) i.1 i.2.1 i.2.2)
    exact ⟨s, C, h⟩
  · refine ⟨{(i.1, (i.2.1.map fun X ↦ UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)).prod,
      (i.2.2.map fun X ↦ UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)).prod)}, 1, fun f ↦ ?_⟩
    rw [Finset.sup_singleton, one_mul, envelopingSeminorm_apply, seminormFamily_apply]
    simp only [norm_leftEnvelopingAction_prod_rightEnvelopingAction_prod, coe_toContMDiffMap]
    exact (seminorm_apply i.1 i.2.1 i.2.2 f).le

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Cotangent
public import TauCeti.Algebra.Lie.Current.AdjointLift.SpecialLinear
public import TauCeti.Algebra.Lie.SpecialLinear.BaseChange
public import TauCeti.RingTheory.Derivation.Matrix.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Gauge
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Lie.Current.AdjointLift.Center
import TauCeti.Algebra.Lie.Current.MaurerCartan.Unipotent
import TauCeti.Algebra.Subalgebra.Center.Basic

/-!
# The action of `SLₙ(R⸨t⸩)` on matrix currents

The loop group of `SLₙ` acts on the residue central extension of the currents in the Lie algebra of
the coordinate Hopf algebra of `SLₙ`. This file transports that action to the currents in the Lie
algebra `sl n R` of trace-zero matrices, and computes it in terms of matrices. A current
`u : R⸨t⸩ ⊗ sl n R` has a trace-zero matrix over `R⸨t⸩`, by
`LieAlgebra.SpecialLinear.baseChangeEquiv`. In these terms `g ∈ SLₙ(R⸨t⸩)` acts by `u ↦ g u g⁻¹`,
with logarithmic derivative `(∂ₜ g) g⁻¹`. If `a Φ` is `c` times the trace form, then on the
enveloping algebra at the central value `a`
`g · ι(u) = ι(g u g⁻¹) - c Res tr(g⁻¹ (∂ₜ g) u)`.

Over a field of characteristic zero the action on the completed enveloping algebra fixes the center
pointwise. So it induces an action by twisting on the discrete modules with a fixed central
character, for every character of the center.

## Main definitions

* `TauCeti.CurrentAlgebra.matrixLoopMaurerCartanAction`: the action of `SLₙ(R⸨t⸩)` on currents in
  `sl n R`, with its logarithmic derivative.
* `TauCeti.CurrentAlgebra.matrixLoopDiscreteCentralCharacterMonoidalLeftAction`: the action of
  `SLₙ(K⸨t⸩)` on the discrete modules with a fixed central character.

## Main results

* `TauCeti.CurrentAlgebra.baseChangeEquiv_matrixLoopMaurerCartanAction_toMonoidHom`,
  `TauCeti.CurrentAlgebra.baseChangeEquiv_matrixLoopMaurerCartanAction_logDeriv`: the action and
  the logarithmic derivative as matrices.
* `TauCeti.CurrentAlgebra.envelopingAut_matrixLoopMaurerCartanAction_envelopingι`: the action on the
  generators of the enveloping algebra.
* `completedEnvelopingAut_matrixLoopMaurerCartanAction_apply_eq_self_of_mem_center`:
  the action fixes the center of the completed enveloping algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6 for the action of the loop group on the affine algebra, and §10.1 for the action on the
  categories of modules with a fixed central character.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open CategoryTheory LieAlgebra Matrix MonoidalCategory
open LieAlgebra.SpecialLinear (sl baseChangeEquiv)
open TauCeti.SpecialLinear TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {Φ : LinearMap.BilinForm R (sl (Fin n) R)}

-- The Lie algebra of the coordinate Hopf algebra of `SLₙ`, and its identification with `sl n R`.
local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n))
local notation "σ" => cotangentDualLieEquivSl (R := R) n

omit [Algebra ℚ R] in
/-- The pullback of an invariant form on `sl n R` to the Lie algebra of the coordinate Hopf algebra,
along `cotangentDualLieEquivSl`, is invariant. -/
theorem lieInvariant_compl₁₂_cotangentDualLieEquivSl (hΦ : Φ.lieInvariant (sl (Fin n) R)) :
    LinearMap.BilinForm.lieInvariant 𝔤
      (Φ.compl₁₂ (σ : 𝔤 →ₗ[R] sl (Fin n) R) (σ : 𝔤 →ₗ[R] sl (Fin n) R)) :=
  hΦ.compl₁₂ (σ).toLieHom

/-- **The action of `SLₙ(R⸨t⸩)` on matrix currents**, for an invariant form `Φ` on `sl n R`: the
action of the loop group on the currents in the Lie algebra of the coordinate Hopf algebra,
transported along the identification of that Lie algebra with `sl n R`. -/
def matrixLoopMaurerCartanAction (hΦ : Φ.lieInvariant (sl (Fin n) R)) :
    MaurerCartanAction (SpecialLinearGroup (Fin n) R⸨X⸩) Φ :=
  ((loopMaurerCartanAction R (coordinateHopfAlgebra R n) _).congr σ rfl).comp
    (specialLinearLoopEquiv R (lieInvariant_compl₁₂_cotangentDualLieEquivSl hΦ)).toMonoidHom

variable (hΦ : Φ.lieInvariant (sl (Fin n) R))

/-- The action on matrix currents is the transport of the action on the currents in the Lie algebra
of the coordinate Hopf algebra, restricted along the identification of matrices with loops. -/
theorem matrixLoopMaurerCartanAction_def :
    matrixLoopMaurerCartanAction hΦ =
      ((loopMaurerCartanAction R (coordinateHopfAlgebra R n) _).congr σ rfl).comp
        (specialLinearLoopEquiv R (lieInvariant_compl₁₂_cotangentDualLieEquivSl hΦ)).toMonoidHom :=
  (rfl)

/-- A loop `g` acts on matrix currents by `u ↦ g u g⁻¹`. -/
@[simp]
theorem baseChangeEquiv_matrixLoopMaurerCartanAction_toMonoidHom
    (g : SpecialLinearGroup (Fin n) R⸨X⸩) (u : currentAlgebra R (sl (Fin n) R)) :
    (baseChangeEquiv R R⸨X⸩ (Fin n) ((matrixLoopMaurerCartanAction hΦ).toMonoidHom g u) :
        Matrix (Fin n) (Fin n) R⸨X⸩) =
      g * baseChangeEquiv R R⸨X⸩ (Fin n) u * (g⁻¹ : SpecialLinearGroup (Fin n) R⸨X⸩) := by
  -- In the Lie algebra of the Hopf algebra, `g` acts through the point of `SLₙ` with matrix `g`.
  have h : (matrixLoopMaurerCartanAction hΦ).toMonoidHom g u =
      (σ).baseChange R⸨X⸩ (Derivation.adjointLieAut R _ R⸨X⸩
        ((pointsMulEquiv (R := R) (A := R⸨X⸩) n).symm g) ((σ).symm.baseChange R⸨X⸩ u)) := by
    simp only [matrixLoopMaurerCartanAction, MaurerCartanAction.comp_toMonoidHom,
      MonoidHom.comp_apply, MaurerCartanAction.congr_toMonoidHom_apply,
      loopMaurerCartanAction_toMonoidHom_apply, loopAdjoint_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    rw [coe_specialLinearLoopEquiv]
  rw [h, baseChangeEquiv_baseChange_cotangentDualLieEquivSl, tangentMatrix_adjointLieAut,
    ← baseChangeEquiv_baseChange_cotangentDualLieEquivSl, ← LieEquiv.baseChange_symm,
    LieEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The logarithmic derivative of a loop `g` is the matrix `(∂ₜ g) g⁻¹`. -/
@[simp]
theorem baseChangeEquiv_matrixLoopMaurerCartanAction_logDeriv
    (g : SpecialLinearGroup (Fin n) R⸨X⸩) :
    (baseChangeEquiv R R⸨X⸩ (Fin n) ((matrixLoopMaurerCartanAction hΦ).logDeriv g) :
        Matrix (Fin n) (Fin n) R⸨X⸩) =
      (relativeLaurentSeriesDerivation R R).matrixRightLogDeriv g.toGL := by
  have h : (matrixLoopMaurerCartanAction hΦ).logDeriv g =
      (σ).baseChange R⸨X⸩ (loopLogDeriv R (coordinateHopfAlgebra R n)
        ((pointsMulEquiv (R := R) (A := R⸨X⸩) n).symm g)) := by
    simp only [matrixLoopMaurerCartanAction, MaurerCartanAction.comp_logDeriv,
      MaurerCartanAction.congr_logDeriv, loopMaurerCartanAction_logDeriv,
      MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [coe_specialLinearLoopEquiv]
  rw [h, baseChangeEquiv_baseChange_cotangentDualLieEquivSl,
    tangentScalarExtensionEquiv_loopLogDeriv, tangentMatrix_pointRightLogDeriv, pointsToGL_apply,
    MulEquiv.apply_symm_apply]

/-- The residue product pairing of the trace form is the residue of the trace of the product of
matrix currents. -/
theorem residueProductPairing_traceForm {S : Type*} [CommRing S]
    (u v : currentAlgebra S (sl (Fin n) S)) :
    residueProductPairing S (sl (Fin n) S) (LieAlgebra.SpecialLinear.traceForm S (Fin n)) u v =
      ((baseChangeEquiv S S⸨X⸩ (Fin n) u : Matrix (Fin n) (Fin n) S⸨X⸩) *
        baseChangeEquiv S S⸨X⸩ (Fin n) v).trace.coeff (-1) := by
  rw [residueProductPairing_apply_eq_coeff_baseChange,
    LieAlgebra.SpecialLinear.baseChange_traceForm_apply]

/-- **The action of a loop on the generators of the enveloping algebra**, when `a Φ` is `c` times
the trace form: `g · ι(u) = ι(g u g⁻¹) - c Res tr(g⁻¹ (∂ₜ g) u)`. -/
theorem envelopingAut_matrixLoopMaurerCartanAction_envelopingι (hΦs : Φ.IsSymm) {a c : R}
    (h : a • Φ = c • LieAlgebra.SpecialLinear.traceForm R (Fin n))
    (g : SpecialLinearGroup (Fin n) R⸨X⸩) (u : currentAlgebra R (sl (Fin n) R)) :
    (matrixLoopMaurerCartanAction hΦ).envelopingAut hΦ hΦs a g (envelopingι _ a u) =
      envelopingι _ a ((matrixLoopMaurerCartanAction hΦ).toMonoidHom g u) -
        algebraMap R _ (c * (((g⁻¹ : SpecialLinearGroup (Fin n) R⸨X⸩) *
          (g : Matrix (Fin n) (Fin n) R⸨X⸩).map (relativeLaurentSeriesDerivation R R) *
            (baseChangeEquiv R R⸨X⸩ (Fin n) u : Matrix (Fin n) (Fin n) R⸨X⸩)).trace.coeff
              (-1))) := by
  have hres (v w : currentAlgebra R (sl (Fin n) R)) :
      a * residueProductPairing R _ Φ v w =
        c * residueProductPairing R _ (LieAlgebra.SpecialLinear.traceForm R (Fin n)) v w := by
    simpa only [residueProductPairing_smul, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (residueProductPairing R _ · v w) h
  rw [MaurerCartanAction.envelopingAut_envelopingι, hres, residueProductPairing_traceForm,
    baseChangeEquiv_matrixLoopMaurerCartanAction_logDeriv,
    baseChangeEquiv_matrixLoopMaurerCartanAction_toMonoidHom]
  simpa only [← map_inv, SpecialLinearGroup.coe_GL_coe_matrix] using
    congrArg (fun x ↦ _ - algebraMap R _ (c * x.coeff (-1)))
      ((relativeLaurentSeriesDerivation R R).trace_matrixRightLogDeriv_mul_conj g.toGL
        (baseChangeEquiv R R⸨X⸩ (Fin n) u : Matrix (Fin n) (Fin n) R⸨X⸩))

/-! ### The action on discrete modules with a fixed central character -/

section Center

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {Φ : LinearMap.BilinForm K (sl (Fin n) K)}
  (hΦ : Φ.lieInvariant (sl (Fin n) K)) (hΦs : Φ.IsSymm) (a : K)

/-- **Every loop of `SLₙ` fixes the center** of the completed enveloping algebra of matrix currents
pointwise, over a field of characteristic zero. -/
theorem completedEnvelopingAut_matrixLoopMaurerCartanAction_apply_eq_self_of_mem_center
    (g : SpecialLinearGroup (Fin n) K⸨X⸩) {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    (matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a g z = z := by
  have : IsKilling K (sl (Fin n) K) := isKilling_of_equiv (cotangentDualLieEquivSl n)
  rw [matrixLoopMaurerCartanAction, MaurerCartanAction.completedEnvelopingAut_comp,
    MonoidHom.comp_apply]
  refine MaurerCartanAction.completedEnvelopingAut_apply_eq_self_of_mem_closure _ hΦ hΦs a
    (derivedSeries_one_eq_top_of_isKilling K (sl (Fin n) K))
    (Subgroup.closure_mono ?_ (mem_closure_of_mem_adjointExpSubgroup
      (lieInvariant_compl₁₂_cotangentDualLieEquivSl hΦ) ?_)) hz
  · rintro g ⟨x, hg⟩
    exact ⟨_, MaurerCartanAction.congr_toMonoidHom_apply_eq_exp_ad _ _ rfl hg⟩
  · rw [adjointExpSubgroup_specialLinear_eq_top]
    exact Subgroup.mem_top _

universe v

variable {hΦ hΦs a} (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K)

/-- Every loop of `SLₙ` preserves every character of the center of the completed enveloping algebra
of matrix currents. -/
theorem comp_centerCongr_matrixLoopMaurerCartanAction_symm
    (g : SpecialLinearGroup (Fin n) K⸨X⸩) :
    χ.comp (Subalgebra.centerCongr
      ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ :=
  Subalgebra.comp_centerCongr_symm_of_forall_apply_eq
    (fun z ↦ completedEnvelopingAut_matrixLoopMaurerCartanAction_apply_eq_self_of_mem_center
      hΦ hΦs a g z.property) χ

/-- **The loop group action on discrete modules with a fixed central character.** The group
`SLₙ(K⸨t⸩)` acts coherently on the discrete modules over the completed enveloping algebra of matrix
currents on which the center acts through `χ`, by twisting. -/
abbrev matrixLoopDiscreteCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete (SpecialLinearGroup (Fin n) K⸨X⸩))
      (discreteCentralCharacterModules.{v} χ).FullSubcategory :=
  ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs a
    ).discreteCentralCharacterMonoidalLeftAction χ
      ((matrixLoopMaurerCartanAction hΦ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
      (comp_centerCongr_matrixLoopMaurerCartanAction_symm χ)

end Center

end TauCeti.CurrentAlgebra

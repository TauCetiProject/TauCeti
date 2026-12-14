/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.Dual
public import TauCeti.Algebra.Module.Involution.FormDual

/-!
# Transporting coefficient duality to the opposite ring

Write `P* = Hom_R(P, R)` for the ordinary right dual of a left module and
`D P = Hom_R(P, M)` for the left dual with coefficients in a module with involution `J` on
`M`, as in `TauCeti.Algebra.Module.Involution.FormDual`.

For an invertible coefficient and finite projective `P`, the ordinary right dual transports
this duality to the duality with coefficient `M*` over the opposite ring. The comparison
`(D P)* ≃ D' (P*)` uses the involution on `M*` from
`TauCeti.ModuleWithInvolution.dual`. Its compatibility with evaluation is what allows
transport of symmetric forms. We use the dual basis lemma `TauCeti.exists_sum_dual_smul_eq`
and full faithfulness of the ordinary dual `TauCeti.opDual_lcomp_bijective`.

## Main results

* `oppositeDualityEquiv` compares the two orders of dualization. The comparison is natural
  and respects evaluation (`oppositeDualityComparison_formDual`).
* `transportFormEquiv` takes a pairing on `P` and `Q` to a pairing on `(D P)*` and `(D Q)*`.
  Transport respects pullback and transposition and preserves nonsingular pairings.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups
  of rings*, Definition R.1 and Remark R.11.
-/

public section

namespace TauCeti.ModuleWithInvolution

open MulOpposite

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (J : ModuleWithInvolution R M)

variable {P Q U : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid U] [Module R U]

open FormDual

/-! ### Comparison with the dual coefficient -/

variable (h : Function.Bijective J.secondAction)

/-- Scaling the ordinary functional on the right acts on the input by the second action. -/
theorem formDualRankOne_smul (r : Rᵐᵒᵖ) (ψ : Module.Dual R P) :
    J.formDualRankOne (r • ψ) = J.formDualRankOne ψ ∘ₗ J.secondAction r.unop := by
  ext
  simp [smul_eq_mul_unop, mul_smul]

/-- Compare the ordinary dual of the coefficient dual with the coefficient dual of the
ordinary dual over the opposite semiring. At `ψ : P*` this restricts a functional to the
rank-one family defined by `ψ` and applies the dual involution. -/
noncomputable def oppositeDualityComparison (P : Type*) [AddCommMonoid P] [Module R P] :
    Module.Dual R (J.FormDual P) →ₗ[Rᵐᵒᵖ] (J.dual h).FormDual (Module.Dual R P) where
  toFun f := ofLinearMap (J.dual h)
    { toFun ψ := J.dual h (f ∘ₗ J.formDualRankOne ψ)
      map_add' _ _ := by simp [LinearMap.comp_add]
      map_smul' r ψ := by
        ext m
        simp [formDualRankOne_smul, ← LinearMap.comp_assoc, smul_eq_mul_unop] }
  map_add' f g := by
    apply FormDual.ext
    intro ψ
    simp [LinearMap.add_comp]
  map_smul' r f := by
    apply FormDual.ext
    intro ψ
    simp [LinearMap.smul_comp]

@[simp]
theorem oppositeDualityComparison_apply (f : Module.Dual R (J.FormDual P))
    (ψ : Module.Dual R P) :
    J.oppositeDualityComparison h P f ψ = J.dual h (f ∘ₗ J.formDualRankOne ψ) := by
  simp [oppositeDualityComparison]

/-- Naturality in the left module. Both sides are covariant, with two dualizations. -/
theorem oppositeDualityComparison_naturality (u : P →ₗ[R] Q) :
    J.oppositeDualityComparison h Q ∘ₗ (J.formDualMap u).lcomp Rᵐᵒᵖ R =
      (J.dual h).formDualMap (u.lcomp Rᵐᵒᵖ R) ∘ₗ J.oppositeDualityComparison h P := by
  refine LinearMap.ext fun f ↦ FormDual.ext fun ψ ↦ ?_
  simp [LinearMap.lcomp_apply', LinearMap.comp_assoc]

variable [Module.Finite R P] [Module.Projective R P]

/-- **Opposite-ring comparison on finite projectives.** The comparison is bijective, with
no finiteness assumption on the coefficient. -/
theorem oppositeDualityComparison_bijective :
    Function.Bijective (J.oppositeDualityComparison h P) := by
  constructor
  · intro f g e
    apply J.formDual_hom_ext
    intro ψ m
    have eq := DFunLike.congr_fun e ψ
    rw [oppositeDualityComparison_apply, oppositeDualityComparison_apply, apply_inj] at eq
    exact LinearMap.congr_fun eq m
  · intro F
    obtain ⟨n, b, ψ, hb⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
    let f : Module.Dual R (J.FormDual P) :=
      ∑ i, J.dual h (F (ψ i)) ∘ₗ (ofLinearMap J).symm (J.formDualEval P (b i))
    refine ⟨f, FormDual.ext fun φ ↦ ?_⟩
    have hφ : ∑ i, op (φ (b i)) • ψ i = φ := by
      ext x
      simpa [smul_eq_mul_unop] using congrArg φ (hb x)
    have key : f ∘ₗ J.formDualRankOne φ = J.dual h (F φ) := by
      conv_rhs => rw [← hφ, map_sum, map_sum]
      ext m
      simp [f]
    rw [oppositeDualityComparison_apply, key, apply_apply]

/-- The natural identification `(D P)* ≃ D' (P*)` between the two orders of dualization. -/
noncomputable def oppositeDualityEquiv :
    Module.Dual R (J.FormDual P) ≃ₗ[Rᵐᵒᵖ] (J.dual h).FormDual (Module.Dual R P) :=
  LinearEquiv.ofBijective _ (J.oppositeDualityComparison_bijective h)

@[simp]
theorem oppositeDualityEquiv_apply (f : Module.Dual R (J.FormDual P)) :
    J.oppositeDualityEquiv h f = J.oppositeDualityComparison h P f := (rfl)

/-- The inverse comparison restricts on a rank-one family to the dual involution. -/
@[simp]
theorem oppositeDualityEquiv_symm_apply_comp_formDualRankOne
    (F : (J.dual h).FormDual (Module.Dual R P)) (ψ : Module.Dual R P) :
    (J.oppositeDualityEquiv h).symm F ∘ₗ J.formDualRankOne ψ = J.dual h (F ψ) := by
  apply (J.dual h).apply_injective
  simpa only [oppositeDualityEquiv_apply, oppositeDualityComparison_apply, apply_apply] using
    DFunLike.congr_fun ((J.oppositeDualityEquiv h).apply_symm_apply F) ψ

@[simp]
theorem oppositeDualityEquiv_symm_apply_formDualRankOne
    (F : (J.dual h).FormDual (Module.Dual R P)) (ψ : Module.Dual R P) (m : M) :
    (J.oppositeDualityEquiv h).symm F (J.formDualRankOne ψ m) = J.dual h (F ψ) m :=
  LinearMap.congr_fun (J.oppositeDualityEquiv_symm_apply_comp_formDualRankOne h F ψ) m

/-- The vector corresponding by biduality to the rank-one functional `g ↦ f g • J m`
represents the functional `ψ ↦ (oppositeDualityComparison f ψ) m` on the right dual. -/
theorem oppositeDualityComparison_apply_apply (f : Module.Dual R (J.FormDual P))
    (ψ : Module.Dual R P) (m : M) :
    J.oppositeDualityComparison h P f ψ m =
      ψ ((J.formDualEvalEquiv h).symm (J.formDualRankOne f m)) := by
  rw [oppositeDualityComparison_apply, dual_apply]
  apply smulRightPairing_eq_iff.mpr
  rw [secondAction_apply_formDualEvalEquiv_symm]
  ext; simp

/-- **Compatibility with biduality.** Writing `α` for the comparison and `e`, `e'` for the
two evaluation maps, `α_(D P) = D'(α_P) ∘ e'_(P*) ∘ (e_P)*`. This fixes the involution in
the comparison, including the sign of the transported forms. -/
theorem oppositeDualityComparison_formDual :
    J.oppositeDualityComparison h (J.FormDual P) =
      (J.dual h).formDualMap (J.oppositeDualityComparison h P) ∘ₗ
        (J.dual h).formDualEval (Module.Dual R P) ∘ₗ (J.formDualEval P).lcomp Rᵐᵒᵖ R := by
  refine LinearMap.ext fun φ ↦ FormDual.ext fun f ↦ ?_
  simp only [LinearMap.comp_apply, formDualMap_apply, formDualEval_apply]
  rw [oppositeDualityComparison_apply, apply_inj]
  ext m
  simp [oppositeDualityComparison_apply_apply, LinearMap.lcomp_apply',
    -oppositeDualityComparison_apply]

/-! ### Transport of forms -/

section Forms

omit [Module.Finite R P] [Module.Projective R P]

/-- Transport a coefficient pairing to the right modules `(D P)*` and `(D Q)*`.
It is the comparison `(D P)* → D' (P*)` followed by precomposition with `B*`. -/
noncomputable def transportForm :
    (P →ₗ[R] J.FormDual Q) →+
      (Module.Dual R (J.FormDual P) →ₗ[Rᵐᵒᵖ]
        (J.dual h).FormDual (Module.Dual R (J.FormDual Q))) where
  toFun B := (J.dual h).formDualMap (B.lcomp Rᵐᵒᵖ R) ∘ₗ J.oppositeDualityComparison h P
  map_zero' := by
    refine LinearMap.ext fun f ↦ FormDual.ext fun g ↦ ?_
    simp [LinearMap.lcomp_apply', -oppositeDualityComparison_apply]
  map_add' _ _ := by
    refine LinearMap.ext fun f ↦ FormDual.ext fun g ↦ ?_
    simp [LinearMap.lcomp_apply', LinearMap.comp_add, -oppositeDualityComparison_apply]

@[simp]
theorem transportForm_apply (B : P →ₗ[R] J.FormDual Q)
    (f : Module.Dual R (J.FormDual P)) (g : Module.Dual R (J.FormDual Q)) :
    J.transportForm h B f g = J.oppositeDualityComparison h P f (g ∘ₗ B) := by
  simp [transportForm, LinearMap.lcomp_apply']

/-- Transport commutes with pulling back a pairing along maps in both variables.
The induced map on a transported module is the ordinary dual of the coefficient dual map. -/
theorem transportForm_comp {V : Type*} [AddCommMonoid V] [Module R V]
    (B : Q →ₗ[R] J.FormDual V) (u : P →ₗ[R] Q) (v : U →ₗ[R] V) :
    J.transportForm h (J.formDualMap v ∘ₗ B ∘ₗ u) =
      (J.dual h).formDualMap ((J.formDualMap v).lcomp Rᵐᵒᵖ R) ∘ₗ
        J.transportForm h B ∘ₗ (J.formDualMap u).lcomp Rᵐᵒᵖ R := by
  refine LinearMap.ext fun f ↦ FormDual.ext fun g ↦ ?_
  have hn := DFunLike.congr_fun
    (LinearMap.congr_fun (J.oppositeDualityComparison_naturality h u) f)
    ((g ∘ₗ J.formDualMap v) ∘ₗ B)
  simpa only [LinearMap.comp_apply, formDualMap_apply, LinearMap.lcomp_apply',
    LinearMap.comp_assoc, transportForm_apply] using hn.symm

end Forms

/-- Nonsingular forms remain nonsingular after transport. -/
theorem transportForm_bijective_of_bijective {B : P →ₗ[R] J.FormDual Q}
    (hB : Function.Bijective B) :
    Function.Bijective (J.transportForm h B) := by
  let e := (LinearEquiv.ofBijective B hB).symm.congrLeft R Rᵐᵒᵖ
  have he : B.lcomp Rᵐᵒᵖ R = e.toLinearMap := by
    ext
    simp [e]
  have hb : Function.Bijective (B.lcomp Rᵐᵒᵖ R) := by
    rw [he, LinearEquiv.coe_toLinearMap]
    exact e.bijective
  have hcomp : J.transportForm h B =
      (J.dual h).formDualMap (B.lcomp Rᵐᵒᵖ R) ∘ₗ J.oppositeDualityComparison h P := by
    refine LinearMap.ext fun f ↦ FormDual.ext fun g ↦ ?_
    simp [LinearMap.lcomp_apply']
  rw [hcomp, LinearMap.coe_comp]
  exact ((J.dual h).formDualMap_bijective_of_bijective hb).comp
    (J.oppositeDualityComparison_bijective h)

omit [Module.Finite R P] [Module.Projective R P] in
/-- **Transport respects transposition.** In particular, symmetric forms transport to
symmetric forms for the dual involution. -/
@[simp]
theorem transportForm_formTranspose [Module.Finite R Q] [Module.Projective R Q]
    (B : P →ₗ[R] J.FormDual Q) :
    J.transportForm h (J.formTranspose B) = (J.dual h).formTranspose (J.transportForm h B) := by
  refine LinearMap.ext fun g ↦ FormDual.ext fun f ↦ ?_
  have hn := DFunLike.congr_fun
    (LinearMap.congr_fun (J.oppositeDualityComparison_naturality h B) f) g
  rw [J.oppositeDualityComparison_formDual h] at hn
  simpa [LinearMap.lcomp_apply', formTranspose_def, LinearMap.comp_assoc,
    -oppositeDualityComparison_apply] using congrArg (J.dual h) hn

variable [Module.Finite R Q] [Module.Projective R Q] (hJ : J.IsInvertible)

/-- **Transport of pairings to the opposite ring.** For an invertible coefficient this
identifies all pairings on finite projectives with pairings on their transported modules,
including degenerate ones. The identification commutes with the transpose by
`transportForm_formTranspose`. -/
noncomputable def transportFormEquiv :
    (P →ₗ[R] J.FormDual Q) ≃+
      (Module.Dual R (J.FormDual P) →ₗ[Rᵐᵒᵖ]
        (J.dual hJ.bijective_secondAction).FormDual (Module.Dual R (J.FormDual Q))) := by
  have := hJ.finite
  have := hJ.projective
  let K := J.dual hJ.bijective_secondAction
  have hK := J.isInvertible_dual hJ
  -- First dualize the pairing with the ordinary right dual, then with the dual coefficient.
  have h₁ := opDual_lcomp_bijective R (J.FormDual Q) (Q := P)
  have h₂ := K.formDualMap_bijective (P := Module.Dual R (J.FormDual Q))
    (K.formDualEval_bijective (P := Module.Dual R P) hK.bijective_secondAction)
  -- Precompose with the comparison on P.
  let e : Module.Dual R (J.FormDual P) ≃ₗ[Rᵐᵒᵖ] K.FormDual (Module.Dual R P) :=
    J.oppositeDualityEquiv hJ.bijective_secondAction
  let a : (K.FormDual (Module.Dual R P) →ₗ[Rᵐᵒᵖ] K.FormDual (Module.Dual R (J.FormDual Q))) ≃+
      (Module.Dual R (J.FormDual P) →ₗ[Rᵐᵒᵖ] K.FormDual (Module.Dual R (J.FormDual Q))) :=
    e.symm.arrowCongrAddEquiv (LinearEquiv.refl _ _)
  have ha (B : P →ₗ[R] J.FormDual Q) :
      J.transportForm hJ.bijective_secondAction B = a (K.formDualMap (B.lcomp Rᵐᵒᵖ R)) := by
    refine LinearMap.ext fun f ↦ FormDual.ext fun g ↦ ?_
    simp [a, e, K, LinearMap.lcomp_apply']
  refine AddEquiv.ofBijective (J.transportForm hJ.bijective_secondAction) ?_
  rw [funext ha]
  exact a.bijective.comp (h₂.comp h₁)

@[simp]
theorem transportFormEquiv_apply (B : P →ₗ[R] J.FormDual Q) :
    J.transportFormEquiv hJ B = J.transportForm hJ.bijective_secondAction B := (rfl)

/-- Recover the original pairing at `x` by undoing the comparison, transposing back through
coefficient biduality, and applying ordinary biduality on `D Q`. -/
theorem transportFormEquiv_symm_apply
    (C : Module.Dual R (J.FormDual P) →ₗ[Rᵐᵒᵖ]
      (J.dual hJ.bijective_secondAction).FormDual (Module.Dual R (J.FormDual Q))) (x : P) :
    (J.transportFormEquiv hJ).symm C x =
      letI := hJ.finite
      letI := hJ.projective
      let K := J.dual hJ.bijective_secondAction
      (opDualEvalEquiv R (J.FormDual Q)).symm
        (opDualEval R P x ∘ₗ
          (K.formDualEvalEquiv (J.isInvertible_dual hJ).bijective_secondAction).symm.toLinearMap ∘ₗ
          K.formTranspose
            (C ∘ₗ (J.oppositeDualityEquiv hJ.bijective_secondAction).symm.toLinearMap)) := by
  have := hJ.finite
  have := hJ.projective
  obtain ⟨B, rfl⟩ := (J.transportFormEquiv hJ).surjective C
  rw [AddEquiv.symm_apply_apply]
  have ht (g : Module.Dual R (J.FormDual Q)) :
      ((J.dual hJ.bijective_secondAction).formDualEvalEquiv
        (J.isInvertible_dual hJ).bijective_secondAction).symm
          ((J.dual hJ.bijective_secondAction).formTranspose
            (J.transportForm hJ.bijective_secondAction B ∘ₗ
              (J.oppositeDualityEquiv hJ.bijective_secondAction).symm.toLinearMap) g) = g ∘ₗ B := by
    rw [LinearEquiv.symm_apply_eq]
    refine FormDual.ext fun F ↦ ?_
    simp
  apply (opDualEvalEquiv R (J.FormDual Q)).eq_symm_apply.mpr
  ext g
  simp [ht]

end TauCeti.ModuleWithInvolution

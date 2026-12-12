/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.Dual

/-!
# Transporting coefficient duality to the opposite ring

Write `P* = Hom_R(P, R)` for the ordinary right dual of a left module and
`D P = Hom_R(P, M)` for the left dual with coefficients in a module with involution `J` on
`M`. The two actions on `M` play different roles. The first defines linearity of a functional
and the second defines scalar multiplication on `D P`. Evaluation into `D (D P)` therefore
applies `J` to the value of a functional.

For an invertible coefficient and finite projective `P`, the ordinary right dual transports
this duality to the duality with coefficient `M*` over the opposite ring. The comparison
`(D P)* ≃ D' (P*)` uses the involution on `M*` from
`TauCeti.ModuleWithInvolution.dual`. Its compatibility with evaluation is what allows
transport of symmetric forms. We use the dual basis lemma `TauCeti.exists_sum_dual_smul_eq`
and full faithfulness of the ordinary dual `TauCeti.opDual_lcomp_bijective`.

## Main results

* `formDualEvalEquiv` identifies a finite projective with its coefficient bidual.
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

-- The compiler needs the type synonym exposed to reuse the linear map instances.
-- The index selects the scalar action even though the underlying additive monoid ignores it.
/-- The coefficient dual `Hom_R(P, M)`, a left module via the second action on `M`. -/
@[expose] def FormDual (_J : ModuleWithInvolution R M) (P : Type*) [AddCommMonoid P] [Module R P] :=
  P →ₗ[R] M

variable {P Q U : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid U] [Module R U]

namespace FormDual

instance : AddCommMonoid (J.FormDual P) := inferInstanceAs (AddCommMonoid (P →ₗ[R] M))

instance {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N) :
    AddCommGroup (K.FormDual P) := inferInstanceAs (AddCommGroup (P →ₗ[R] N))

instance : Module R (J.FormDual P) :=
  Module.compHom (P →ₗ[R] M) J.secondAction

instance : FunLike (J.FormDual P) P M := inferInstanceAs (FunLike (P →ₗ[R] M) P M)

instance : LinearMapClass (J.FormDual P) R P M :=
  inferInstanceAs (LinearMapClass (P →ₗ[R] M) R P M)

variable {J}

@[ext]
theorem ext {f g : J.FormDual P} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

variable (J) in
/-- Regard an ordinary linear map into `M` as a member of the coefficient dual. -/
def ofLinearMap : (P →ₗ[R] M) ≃+ J.FormDual P := AddEquiv.refl _

@[simp]
theorem ofLinearMap_apply (f : P →ₗ[R] M) (x : P) : ofLinearMap J f x = f x :=
  (rfl)

@[simp]
theorem ofLinearMap_symm_apply (f : J.FormDual P) (x : P) : (ofLinearMap J).symm f x = f x :=
  (rfl)

instance : IsZeroApply (J.FormDual P) where
instance : IsAddApply (J.FormDual P) where

instance {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N) :
    IsNegApply (K.FormDual P) where

instance {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N) :
    IsSubApply (K.FormDual P) where

@[simp]
theorem smul_apply (r : R) (f : J.FormDual P) (x : P) :
    (r • f) x = J.secondAction r (f x) := (rfl)

end FormDual

open FormDual

/-- Precomposition on the coefficient dual. -/
def formDualMap (u : P →ₗ[R] Q) : J.FormDual Q →ₗ[R] J.FormDual P where
  toFun f := ofLinearMap J (((ofLinearMap J).symm f).comp u)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem formDualMap_apply (u : P →ₗ[R] Q) (f : J.FormDual Q) (x : P) :
    J.formDualMap u f x = f (u x) := (rfl)

@[simp]
theorem formDualMap_id : J.formDualMap (LinearMap.id : P →ₗ[R] P) = LinearMap.id := by
  ext; simp

@[simp]
theorem formDualMap_comp (v : Q →ₗ[R] U) (u : P →ₗ[R] Q) :
    J.formDualMap (v ∘ₗ u) = J.formDualMap u ∘ₗ J.formDualMap v := by
  ext; simp

/-- Evaluation into the coefficient bidual, with the involution interchanging the actions. -/
def formDualEval (P : Type*) [AddCommMonoid P] [Module R P] :
    P →ₗ[R] J.FormDual (J.FormDual P) where
  toFun x := ofLinearMap J
    { toFun f := J (f x)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem formDualEval_apply (x : P) (f : J.FormDual P) :
    J.formDualEval P x f = J (f x) := (rfl)

/-- Evaluation commutes with dualizing twice. -/
theorem formDualEval_naturality (u : P →ₗ[R] Q) :
    J.formDualEval Q ∘ₗ u = J.formDualMap (J.formDualMap u) ∘ₗ J.formDualEval P := by
  ext; simp

/-- The triangle identity for coefficient duality. -/
@[simp]
theorem formDualMap_formDualEval_comp_formDualEval :
    J.formDualMap (J.formDualEval P) ∘ₗ J.formDualEval (J.FormDual P) = LinearMap.id := by
  ext; simp

/-- An ordinary functional `ψ` gives a linear family of rank-one coefficient functionals
`m ↦ (x ↦ ψ x • J m)`. -/
def formDualRankOne (ψ : Module.Dual R P) : M →ₗ[R] J.FormDual P where
  toFun m := ofLinearMap J (ψ.smulRight (J m))
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' _ _ := by ext; simp

@[simp]
theorem formDualRankOne_apply (ψ : Module.Dual R P) (m : M) (x : P) :
    J.formDualRankOne ψ m x = ψ x • J m := (rfl)

section FiniteProjective

variable {n : ℕ} {b : Fin n → P} {ψ : Fin n → Module.Dual R P}

/-- A dual basis for `P` expands every coefficient functional into rank-one terms. -/
theorem sum_formDualRankOne_eq (hb : ∀ x, ∑ i, ψ i x • b i = x) (f : J.FormDual P) :
    ∑ i, J.formDualRankOne (ψ i) (J (f (b i))) = f := by
  ext x
  simpa using congrArg f (hb x)

variable [Module.Finite R P] [Module.Projective R P]

/-- Linear maps out of a finite projective module's coefficient dual are determined on
rank-one functionals. -/
theorem formDual_hom_ext {u v : J.FormDual P →ₗ[R] Q}
    (h : ∀ (φ : Module.Dual R P) (m : M), u (J.formDualRankOne φ m) = v (J.formDualRankOne φ m)) :
    u = v := by
  obtain ⟨_, _, _, hb⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  ext f
  conv_lhs => rw [← J.sum_formDualRankOne_eq hb f, map_sum]
  simp_rw [h, ← map_sum, J.sum_formDualRankOne_eq hb]

private theorem exists_formDual_retract :
    ∃ (n : ℕ) (i : J.FormDual P →ₗ[R] (Fin n → M)) (p : (Fin n → M) →ₗ[R] J.FormDual P),
      p ∘ₗ i = LinearMap.id := by
  obtain ⟨n, b, ψ, hb⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  refine ⟨n, LinearMap.pi fun j ↦ (ofLinearMap J).symm (J.formDualEval P (b j)),
    ∑ j, J.formDualRankOne (ψ j) ∘ₗ LinearMap.proj j, ?_⟩
  apply LinearMap.ext
  intro f
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, ofLinearMap_symm_apply, formDualEval_apply, LinearMap.id_apply]
    using J.sum_formDualRankOne_eq hb f

-- The compiler needs the type synonym exposed to reuse the linear map instances.
-- The index selects the scalar action even though the underlying additive monoid ignores it.
/-- The coefficient dual of a finite projective is finite for any finite coefficient. -/
instance FormDual.finite [Module.Finite R M] : Module.Finite R (J.FormDual P) :=
  have ⟨_, i, p, hp⟩ := J.exists_formDual_retract (P := P)
  .of_surjective p (LinearMap.surjective_of_comp_eq_id i p hp)

-- The compiler needs the type synonym exposed to reuse the linear map instances.
-- The index selects the scalar action even though the underlying additive monoid ignores it.
/-- The coefficient dual of a finite projective is projective for any projective coefficient. -/
instance FormDual.projective [Module.Projective R M] : Module.Projective R (J.FormDual P) :=
  have ⟨_, i, p, hp⟩ := J.exists_formDual_retract (P := P)
  .of_split i p hp

/-- **Coefficient biduality.** For finite projective `P`, evaluation into the coefficient
bidual is bijective as soon as the second action identifies `R` with `End_R(M)`. -/
theorem formDualEval_bijective (h : Function.Bijective J.secondAction) :
    Function.Bijective (J.formDualEval P) := by
  obtain ⟨n, b, ψ, hb⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  constructor
  · intro x y e
    have he (i : Fin n) : ψ i x = ψ i y := by
      apply h.injective
      ext m
      simpa using DFunLike.congr_fun e (J.formDualRankOne (ψ i) m)
    rw [← hb x, ← hb y]
    simp_rw [he]
  · intro F
    choose r hr using fun i ↦ h.surjective
      ((ofLinearMap J).symm F ∘ₗ J.formDualRankOne (ψ i))
    refine ⟨∑ i, r i • b i, ?_⟩
    ext f
    have hf := congrArg F (J.sum_formDualRankOne_eq hb f)
    simp only [map_sum] at hf
    rw [← hf]
    simp [hr]

/-- Evaluation identifies a finite projective with its coefficient bidual. -/
noncomputable def formDualEvalEquiv (h : Function.Bijective J.secondAction) :
    P ≃ₗ[R] J.FormDual (J.FormDual P) :=
  LinearEquiv.ofBijective (J.formDualEval P) (J.formDualEval_bijective h)

@[simp]
theorem formDualEvalEquiv_apply (h : Function.Bijective J.secondAction) (x : P) :
    J.formDualEvalEquiv h x = J.formDualEval P x := (rfl)

end FiniteProjective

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
      map_add' ψ χ := by
        have ha : J.formDualRankOne (ψ + χ) = J.formDualRankOne ψ + J.formDualRankOne χ := by
          ext; simp [add_smul]
        simp [ha, LinearMap.comp_add]
      map_smul' r ψ := by
        rw [J.formDualRankOne_smul, ← LinearMap.comp_assoc, ← secondAction_dual_apply
          (h := h) (r := r), apply_secondAction, RingHom.id_apply] }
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
    J.oppositeDualityComparison h P f ψ = J.dual h (f ∘ₗ J.formDualRankOne ψ) := (rfl)

/-- Naturality in the left module. Both sides are covariant, with two dualizations. -/
theorem oppositeDualityComparison_naturality (u : P →ₗ[R] Q) :
    J.oppositeDualityComparison h Q ∘ₗ (J.formDualMap u).lcomp Rᵐᵒᵖ R =
      (J.dual h).formDualMap (u.lcomp Rᵐᵒᵖ R) ∘ₗ J.oppositeDualityComparison h P := by
  apply LinearMap.ext
  intro f
  apply FormDual.ext
  intro ψ
  simp only [LinearMap.comp_apply, oppositeDualityComparison_apply, formDualMap_apply]
  congr 1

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
      simp only [f, LinearMap.comp_apply, LinearMap.sum_apply, ofLinearMap_symm_apply,
        formDualEval_apply, formDualRankOne_apply, map_smul, apply_smul, apply_apply,
        secondAction_dual_apply, unop_op]
    rw [oppositeDualityComparison_apply, key, apply_apply]

/-- The natural identification `(D P)* ≃ D' (P*)` between the two orders of dualization. -/
noncomputable def oppositeDualityEquiv :
    Module.Dual R (J.FormDual P) ≃ₗ[Rᵐᵒᵖ] (J.dual h).FormDual (Module.Dual R P) :=
  LinearEquiv.ofBijective _ (J.oppositeDualityComparison_bijective h)

@[simp]
theorem oppositeDualityEquiv_apply (f : Module.Dual R (J.FormDual P)) :
    J.oppositeDualityEquiv h f = J.oppositeDualityComparison h P f := (rfl)

/-- The vector corresponding by biduality to the rank-one functional `g ↦ f g • J m`
represents the functional `ψ ↦ (oppositeDualityComparison f ψ) m` on the right dual. -/
theorem oppositeDualityComparison_apply_apply (f : Module.Dual R (J.FormDual P))
    (ψ : Module.Dual R P) (m : M) :
    J.oppositeDualityComparison h P f ψ m =
      ψ ((J.formDualEvalEquiv h).symm (J.formDualRankOne f m)) := by
  obtain ⟨x, hx⟩ := (J.formDualEval_bijective h (P := P)).surjective (J.formDualRankOne f m)
  rw [← hx, ← formDualEvalEquiv_apply J h, LinearEquiv.symm_apply_apply,
    oppositeDualityComparison_apply, dual_apply]
  apply smulRightPairing_eq_iff.mpr
  ext y
  simpa using DFunLike.congr_fun hx (J.formDualRankOne ψ y)

/-- **Compatibility with biduality.** Writing `α` for the comparison and `e`, `e'` for the
two evaluation maps, `α_(D P) = D'(α_P) ∘ e'_(P*) ∘ (e_P)*`. This fixes the involution in
the comparison, including the sign of the transported forms. -/
theorem oppositeDualityComparison_formDual :
    J.oppositeDualityComparison h (J.FormDual P) =
      (J.dual h).formDualMap (J.oppositeDualityComparison h P) ∘ₗ
        (J.dual h).formDualEval (Module.Dual R P) ∘ₗ (J.formDualEval P).lcomp Rᵐᵒᵖ R := by
  apply LinearMap.ext
  intro φ
  apply FormDual.ext
  intro f
  rw [oppositeDualityComparison_apply, LinearMap.comp_apply, formDualMap_apply,
    LinearMap.comp_apply, formDualEval_apply, apply_inj]
  ext m
  simp only [oppositeDualityComparison_apply_apply, LinearMap.lcomp_apply', LinearMap.comp_apply,
    ← formDualEvalEquiv_apply J h, LinearEquiv.apply_symm_apply]

/-! ### Transport of forms -/

section Forms

omit [Module.Finite R P] [Module.Projective R P]

/-- Transpose a coefficient pairing by exchanging its arguments and applying the involution. -/
def formTranspose : (P →ₗ[R] J.FormDual Q) ≃+ (Q →ₗ[R] J.FormDual P) where
  toFun B := J.formDualMap B ∘ₗ J.formDualEval Q
  invFun B := J.formDualMap B ∘ₗ J.formDualEval P
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp

theorem formTranspose_def (B : P →ₗ[R] J.FormDual Q) :
    J.formTranspose B = J.formDualMap B ∘ₗ J.formDualEval Q := (rfl)

@[simp]
theorem formTranspose_apply (B : P →ₗ[R] J.FormDual Q) (y : Q) (x : P) :
    J.formTranspose B y x = J (B x y) := (rfl)

@[simp]
theorem formTranspose_symm :
    (J.formTranspose (P := P) (Q := Q)).symm = J.formTranspose := (rfl)

@[simp]
theorem formTranspose_formTranspose (B : P →ₗ[R] J.FormDual Q) :
    J.formTranspose (J.formTranspose B) = B := by
  ext; simp

/-- Full faithfulness of coefficient duality on maps into a reflexive module. -/
theorem formDualMap_bijective (he : Function.Bijective (J.formDualEval Q)) :
    Function.Bijective (J.formDualMap (P := P) (Q := Q)) := by
  let e := LinearEquiv.ofBijective _ he
  let a : (P →ₗ[R] Q) ≃+ (P →ₗ[R] J.FormDual (J.FormDual Q)) :=
    (LinearEquiv.refl R P).arrowCongrAddEquiv e
  have ha (u : P →ₗ[R] Q) : J.formDualMap u = J.formTranspose (a u) := by
    ext
    simp [a, e]
  rw [funext ha]
  exact J.formTranspose.bijective.comp a.bijective

/-- Dualizing an isomorphism gives an isomorphism, for any coefficient. -/
theorem formDualMap_bijective_of_bijective {u : P →ₗ[R] Q} (hu : Function.Bijective u) :
    Function.Bijective (J.formDualMap u) := by
  let e := LinearEquiv.ofBijective u hu
  let a : (Q →ₗ[R] M) ≃+ (P →ₗ[R] M) := e.symm.arrowCongrAddEquiv (LinearEquiv.refl R M)
  exact (ofLinearMap J).bijective.comp (a.bijective.comp (ofLinearMap J).symm.bijective)

/-- Transport a coefficient pairing to the right modules `(D P)*` and `(D Q)*`.
It is the comparison `(D P)* → D' (P*)` followed by precomposition with `B*`. -/
noncomputable def transportForm :
    (P →ₗ[R] J.FormDual Q) →+
      (Module.Dual R (J.FormDual P) →ₗ[Rᵐᵒᵖ]
        (J.dual h).FormDual (Module.Dual R (J.FormDual Q))) where
  toFun B := (J.dual h).formDualMap (B.lcomp Rᵐᵒᵖ R) ∘ₗ J.oppositeDualityComparison h P
  map_zero' := by
    refine LinearMap.ext fun f ↦ FormDual.ext fun g ↦ ?_
    simp only [LinearMap.comp_apply, formDualMap_apply, LinearMap.lcomp_apply',
      LinearMap.comp_zero, map_zero, LinearMap.zero_apply, zero_apply]
  map_add' _ _ := by
    apply LinearMap.ext
    intro f
    apply FormDual.ext
    intro g
    simp only [LinearMap.comp_apply, formDualMap_apply, LinearMap.lcomp_apply',
      LinearMap.add_apply, add_apply, LinearMap.comp_add, map_add]

@[simp]
theorem transportForm_apply (B : P →ₗ[R] J.FormDual Q)
    (f : Module.Dual R (J.FormDual P)) (g : Module.Dual R (J.FormDual Q)) :
    J.transportForm h B f g = J.oppositeDualityComparison h P f (g ∘ₗ B) := (rfl)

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
theorem bijective_transportForm_of_bijective {B : P →ₗ[R] J.FormDual Q}
    (hB : Function.Bijective B) :
    Function.Bijective (J.transportForm h B) := by
  have hb : Function.Bijective (B.lcomp Rᵐᵒᵖ R) :=
    ((LinearEquiv.ofBijective B hB).symm.congrLeft R Rᵐᵒᵖ).bijective
  exact ((J.dual h).formDualMap_bijective_of_bijective hb).comp
    (J.oppositeDualityComparison_bijective h)

omit [Module.Finite R P] [Module.Projective R P] in
/-- **Transport respects transposition.** In particular, symmetric forms transport to
symmetric forms for the dual involution. -/
@[simp]
theorem transportForm_formTranspose [Module.Finite R Q] [Module.Projective R Q]
    (B : P →ₗ[R] J.FormDual Q) :
    J.transportForm h (J.formTranspose B) = (J.dual h).formTranspose (J.transportForm h B) := by
  apply LinearMap.ext
  intro g
  apply FormDual.ext
  intro f
  have hn := DFunLike.congr_fun
    (LinearMap.congr_fun (J.oppositeDualityComparison_naturality h B) f) g
  rw [J.oppositeDualityComparison_formDual h] at hn
  simp only [LinearMap.comp_apply, formDualMap_apply, formDualEval_apply,
    LinearMap.lcomp_apply'] at hn
  rw [transportForm_apply, formTranspose_apply, transportForm_apply]
  rw [← hn, apply_apply, formTranspose_def, LinearMap.comp_assoc]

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
  exact AddEquiv.ofBijective (J.transportForm hJ.bijective_secondAction)
    (a.bijective.comp (h₂.comp h₁))

@[simp]
theorem transportFormEquiv_apply (B : P →ₗ[R] J.FormDual Q) :
    J.transportFormEquiv hJ B = J.transportForm hJ.bijective_secondAction B := (rfl)

end TauCeti.ModuleWithInvolution

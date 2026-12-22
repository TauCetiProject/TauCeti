/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution
public import TauCeti.LinearAlgebra.Dual.Opposite.Basic

/-!
# The dual of a module with involution

The dual `M^∨ = Hom_R(M, R)` of a module with involution `M` over `R` is a module over `Rᵐᵒᵖ`,
with scalars acting on the values on the right. When the second action `R → End_R(M)` is
bijective, as it is for an invertible `M`, the dual is again a module with involution, over
`Rᵐᵒᵖ`, and it is invertible when `M` is. It is the coefficient that appears when the duality
`Hom_R(-, M)` on finitely generated projective left modules is transported to right modules along
`Hom_R(-, R)`, which is how Poincaré structures pass to the opposite ring (Calmès et al. III,
Remark R.11).

The involution of the dual comes from a pairing. For a linear form `f` and `m ∈ M`, the rank one
map `m' ↦ f m' • m` is `R`-linear, so when the second action is bijective it is the second action
of a unique scalar `⟪f, m⟫` (`TauCeti.ModuleWithInvolution.smulRightPairing`). The dual involution
sends `f` to the form `m ↦ ⟪f, J m⟫`, and its second action is precomposition with the second
action of `M`. When `M` is finitely generated projective, precomposition identifies `End_R(M)`
with the endomorphisms of the dual (`TauCeti.opDual_lcomp_bijective`), so the dual of an
invertible module with involution is invertible. Evaluation `m ↦ (φ ↦ op (φ m))` into the dual of
the dual, a module over `Rᵐᵒᵖᵐᵒᵖ` (`TauCeti.opDualDualEval`), carries the involution of `M` to
that of the double dual; for a finitely generated projective `M` it is an equivalence
(`TauCeti.opDualDualEquiv`), so `M` is its own double dual, compatibly with the involutions. For
an antistructure on `R`, the dual of `R(ε)` is `Rᵐᵒᵖ` with the opposite antistructure.

## Main definitions

* `TauCeti.ModuleWithInvolution.smulRightPairing`: the scalar `⟪f, m⟫` whose second action is
  the rank one map `m' ↦ f m' • m`.
* `TauCeti.ModuleWithInvolution.dual`: the dual `M^∨`, a module with involution over `Rᵐᵒᵖ` with
  involution `f ↦ (m ↦ ⟪f, J m⟫)`.
* `TauCeti.ModuleWithInvolution.Equiv.dualMap`: the equivalence of duals induced by an
  equivalence of modules with involution.
* `TauCeti.Antistructure.dualEquiv`: the dual of `R(ε)` is `Rᵐᵒᵖ(ε⁻¹)` for the opposite
  antistructure `TauCeti.Antistructure.op`.

## Main results

* `TauCeti.ModuleWithInvolution.secondAction_dual_apply`: the second action of the dual is
  precomposition with the second action of `M`.
* `TauCeti.ModuleWithInvolution.isInvertible_dual`: the dual of an invertible module with
  involution is invertible.
* `TauCeti.ModuleWithInvolution.dual_dual_opDualDualEval`: evaluation into the double dual
  carries the involution of `M` to the involution of the double dual.
* `TauCeti.ModuleWithInvolution.dual_neg`: the dual of the sign twist is the sign twist of the
  dual.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Example R.2 and Remark R.11.
-/

public section

namespace TauCeti.ModuleWithInvolution

open MulOpposite

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (J : ModuleWithInvolution R M)
  (h : Function.Bijective J.secondAction)

/-- For a module with involution whose second action is bijective, the pairing `⟪f, m⟫` of a
linear form `f` with `m ∈ M`: the unique scalar whose second action is the rank one map
`m' ↦ f m' • m` (`TauCeti.ModuleWithInvolution.secondAction_smulRightPairing`). -/
noncomputable def smulRightPairing (f : Module.Dual R M) (m : M) : R :=
  (RingEquiv.ofBijective J.secondAction h).symm (f.smulRight m)

variable {J h}

/-- The pairing `⟪f, m⟫` is the scalar whose second action is the rank one map
`m' ↦ f m' • m`. -/
theorem smulRightPairing_eq_iff {f : Module.Dual R M} {m : M} {s : R} :
    J.smulRightPairing h f m = s ↔ J.secondAction s = f.smulRight m := by
  rw [smulRightPairing, RingEquiv.symm_apply_eq, RingEquiv.ofBijective_apply, eq_comm]

variable (J h) in
/-- The second action of `⟪f, m⟫` is the rank one map `m' ↦ f m' • m`. -/
@[simp]
theorem secondAction_smulRightPairing (f : Module.Dual R M) (m : M) :
    J.secondAction (J.smulRightPairing h f m) = f.smulRight m :=
  smulRightPairing_eq_iff.1 rfl

/-- The pairing is additive in the form. -/
@[simp]
theorem smulRightPairing_add_left (f g : Module.Dual R M) (m : M) :
    J.smulRightPairing h (f + g) m = J.smulRightPairing h f m + J.smulRightPairing h g m :=
  smulRightPairing_eq_iff.2 <| by ext; simp [add_smul]

/-- The pairing vanishes on the zero form. -/
@[simp]
theorem smulRightPairing_zero_left (m : M) : J.smulRightPairing h 0 m = 0 :=
  smulRightPairing_eq_iff.2 <| by ext; simp

/-- The pairing is additive in the vector. -/
@[simp]
theorem smulRightPairing_add_right (f : Module.Dual R M) (m n : M) :
    J.smulRightPairing h f (m + n) = J.smulRightPairing h f m + J.smulRightPairing h f n :=
  smulRightPairing_eq_iff.2 <| by ext; simp

/-- The pairing vanishes on the zero vector. -/
@[simp]
theorem smulRightPairing_zero_right (f : Module.Dual R M) : J.smulRightPairing h f 0 = 0 :=
  smulRightPairing_eq_iff.2 <| by ext; simp

/-- The pairing is linear for the second action in its second argument. -/
@[simp]
theorem smulRightPairing_secondAction (f : Module.Dual R M) (s : R) (m : M) :
    J.smulRightPairing h f (J.secondAction s m) = s * J.smulRightPairing h f m :=
  smulRightPairing_eq_iff.2 <| by ext; simp

/-- The pairing is balanced: scaling the values of the form on the right by `r` is acting by `r`
on the second argument. -/
theorem smulRightPairing_smul_left (r : Rᵐᵒᵖ) (f : Module.Dual R M) (m : M) :
    J.smulRightPairing h (r • f) m = J.smulRightPairing h f (r.unop • m) :=
  smulRightPairing_eq_iff.2 <| by ext; simp [smul_eq_mul_unop, mul_smul]

/-- Precomposing the form with the second action of `s` multiplies the pairing by `s` on the
right. -/
@[simp]
theorem smulRightPairing_comp_secondAction (f : Module.Dual R M) (s : R) (m : M) :
    J.smulRightPairing h (f ∘ₗ J.secondAction s) m = J.smulRightPairing h f m * s :=
  smulRightPairing_eq_iff.2 <| by ext; simp

-- The two axioms of the dual, stated for any additive map given by the formula of the dual
-- involution, so that `dual` below can discharge them without unfolding its own structure.
private theorem dual_involutive {T : Module.Dual R M →+ Module.Dual R M}
    (hT : ∀ f m, T f m = J.smulRightPairing h f (J m)) : Function.Involutive T :=
  fun f ↦ LinearMap.ext fun m ↦ by
    rw [hT]
    refine smulRightPairing_eq_iff.2 (LinearMap.ext fun m' ↦ ?_)
    -- `⟪f, J m'⟫ • J m = J (⟪f, J m'⟫ ⋆ m) = J (f m • J m') = f m ⋆ m'`
    rw [LinearMap.smulRight_apply, hT, ← apply_secondAction, secondAction_smulRightPairing,
      LinearMap.smulRight_apply, apply_smul, apply_apply]

private theorem dual_smul_comm {T : Module.Dual R M →+ Module.Dual R M}
    (hT : ∀ f m, T f m = J.smulRightPairing h f (J m)) (r s : Rᵐᵒᵖ) (f : Module.Dual R M) :
    T (s • T (r • f)) = r • T (s • T f) := by
  -- `T` turns scaling the values by `r` into precomposition with the second action of `r`.
  have key (g : Module.Dual R M) : T (r • g) = T g ∘ₗ J.secondAction r.unop := by
    ext m
    simp [hT, smulRightPairing_smul_left]
  ext m
  simp [hT, key, smulRightPairing_smul_left, smul_eq_mul_unop]

variable (J h) in
/-- **The dual of a module with involution.** For a module with involution `M` over `R` whose
second action is bijective, the dual `Hom_R(M, R)`, a module over `Rᵐᵒᵖ`, with the involution
sending `f` to `m ↦ ⟪f, J m⟫`. Its second action is precomposition with the second action of `M`
(`TauCeti.ModuleWithInvolution.secondAction_dual_apply`). -/
noncomputable def dual : ModuleWithInvolution Rᵐᵒᵖ (Module.Dual R M) where
  toAddMonoidHom :=
    { toFun f :=
        { toFun m := J.smulRightPairing h f (J m)
          map_add' m n := by simp
          map_smul' r m := by simp }
      map_zero' := by ext; simp
      map_add' f g := by ext; simp }
  involutive' := dual_involutive fun _ _ ↦ rfl
  smul_comm' := dual_smul_comm fun _ _ ↦ rfl

/-- The dual involution sends `f` to the form `m ↦ ⟪f, J m⟫`. -/
@[simp]
theorem dual_apply (f : Module.Dual R M) (m : M) :
    J.dual h f m = J.smulRightPairing h f (J m) := by
  simp [dual]

/-- The pairing of the dual involution of `f` with `m` is `f (J m)`. -/
@[simp]
theorem smulRightPairing_dual (f : Module.Dual R M) (m : M) :
    J.smulRightPairing h (J.dual h f) m = f (J m) := by
  have := LinearMap.congr_fun ((J.dual h).apply_apply f) (J m)
  rwa [dual_apply, apply_apply] at this

/-- The second action of the dual is precomposition with the second action of `M`. -/
@[simp]
theorem secondAction_dual_apply (r : Rᵐᵒᵖ) (f : Module.Dual R M) :
    (J.dual h).secondAction r f = f ∘ₗ J.secondAction r.unop := by
  ext m
  simp [secondAction_apply, smulRightPairing_smul_left, -apply_smul]

variable (J) in
/-- **The dual of an invertible module with involution is invertible**, as a module with
involution over `Rᵐᵒᵖ`. -/
theorem isInvertible_dual (hJ : J.IsInvertible) :
    (J.dual hJ.bijective_secondAction).IsInvertible := by
  have := hJ.finite
  have := hJ.projective
  refine ⟨inferInstance, inferInstance, ?_⟩
  have : ⇑(J.dual hJ.bijective_secondAction).secondAction =
      (fun φ : Module.End R M ↦ φ.lcomp Rᵐᵒᵖ R) ∘ J.secondAction ∘ unop := by
    ext r f m
    simp
  rw [this]
  exact (opDual_lcomp_bijective R M).comp (hJ.bijective_secondAction.comp unop_bijective)

/-- The pairing of the dual pairs the evaluation `φ ↦ op (φ m)` at `m ∈ M` with a linear form
`φ` to `op ⟪φ, m⟫`. -/
@[simp]
theorem smulRightPairing_dual_opDualDualEval {h' : Function.Bijective (J.dual h).secondAction}
    (m : M) (φ : Module.Dual R M) :
    (J.dual h).smulRightPairing h' (opDualDualEval R M m) φ = op (J.smulRightPairing h φ m) :=
  smulRightPairing_eq_iff.2 <| by ext; simp [smul_eq_mul_unop]

/-- **The double dual.** Evaluation `m ↦ (φ ↦ op (φ m))` from `M` to the dual of its dual
carries the involution of `M` to the involution of the double dual. For a finitely generated
projective `M`, for instance an invertible one, evaluation is the equivalence
`TauCeti.opDualDualEquiv`. -/
@[simp]
theorem dual_dual_opDualDualEval {h' : Function.Bijective (J.dual h).secondAction} (m : M) :
    (J.dual h).dual h' (opDualDualEval R M m) = opDualDualEval R M (J m) := by
  ext φ
  simp

section Equiv

variable {N : Type*} [AddCommMonoid N] [Module R N] {K : ModuleWithInvolution R N}
  {hK : Function.Bijective K.secondAction}

/-- Equivalences of modules with involution preserve the pairing. -/
theorem smulRightPairing_comp_equiv (e : J.Equiv K) (f : Module.Dual R N) (m : M) :
    J.smulRightPairing h (f ∘ₗ e.toLinearEquiv.toLinearMap) m = K.smulRightPairing hK f (e m) :=
  smulRightPairing_eq_iff.2 <| LinearMap.ext fun m' ↦ EquivLike.injective e <| by simp

/-- An equivalence of modules with involution induces an equivalence of their duals, by
precomposition. -/
def Equiv.dualMap (e : J.Equiv K) (h : Function.Bijective J.secondAction)
    (hK : Function.Bijective K.secondAction) : (K.dual hK).Equiv (J.dual h) where
  toLinearEquiv := e.toLinearEquiv.symm.congrLeft R Rᵐᵒᵖ
  map_involution' f := LinearMap.ext fun m ↦ by simp [smulRightPairing_comp_equiv (hK := hK)]

/-- The equivalence of duals induced by `e` is precomposition with `e`. -/
@[simp]
theorem Equiv.dualMap_apply (e : J.Equiv K) (f : Module.Dual R N) :
    e.dualMap h hK f = f ∘ₗ e.toLinearEquiv.toLinearMap := by
  simp [Equiv.dualMap, ← coe_toLinearEquiv]

/-- The identity induces the identity of the dual. -/
@[simp]
theorem Equiv.dualMap_refl : (Equiv.refl J).dualMap h h = Equiv.refl (J.dual h) := by
  ext f m
  simp

/-- The inverse of the equivalence of duals induced by `e` is induced by the inverse of `e`. -/
@[simp]
theorem Equiv.dualMap_symm (e : J.Equiv K) : (e.dualMap h hK).symm = e.symm.dualMap hK h := by
  ext f : 1
  rw [← toLinearEquiv_symm_apply, LinearEquiv.symm_apply_eq]
  ext m
  simp

/-- A composite induces the composite of the equivalences of duals, in the opposite order. -/
@[simp]
theorem Equiv.dualMap_trans {P : Type*} [AddCommMonoid P] [Module R P]
    {L : ModuleWithInvolution R P} {hL : Function.Bijective L.secondAction} (e : J.Equiv K)
    (e' : K.Equiv L) : (e.trans e').dualMap h hL = (e'.dualMap hK hL).trans (e.dualMap h hK) := by
  ext f m
  simp

end Equiv

end Semiring

section AddCommGroup

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {J : ModuleWithInvolution R M}

/-- The sign twist has the same pairing. -/
@[simp]
theorem smulRightPairing_neg {h : Function.Bijective (-J).secondAction} (f : Module.Dual R M)
    (m : M) : (-J).smulRightPairing h f m = J.smulRightPairing (J.secondAction_neg ▸ h) f m :=
  smulRightPairing_eq_iff.2 <| by simp

end AddCommGroup

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {J : ModuleWithInvolution R M}
  {h : Function.Bijective J.secondAction}

/-- The pairing commutes with negating the form. -/
@[simp]
theorem smulRightPairing_neg_left (f : Module.Dual R M) (m : M) :
    J.smulRightPairing h (-f) m = -J.smulRightPairing h f m :=
  smulRightPairing_eq_iff.2 <| by ext; simp [neg_smul]

/-- The pairing commutes with negating the vector. -/
@[simp]
theorem smulRightPairing_neg_right (f : Module.Dual R M) (m : M) :
    J.smulRightPairing h f (-m) = -J.smulRightPairing h f m :=
  smulRightPairing_eq_iff.2 <| by ext; simp

/-- **The dual of the sign twist is the sign twist of the dual.** -/
@[simp]
theorem dual_neg {h' : Function.Bijective (-J).secondAction} :
    (-J).dual h' = -J.dual (J.secondAction_neg ▸ h') := by
  ext f m
  simp

end Ring

end TauCeti.ModuleWithInvolution

namespace TauCeti.Antistructure

open MulOpposite

variable {R : Type*} [Semiring R] (A : Antistructure R)

/-- **The dual of `R(ε)`.** The dual of the module with involution `R(ε)` of an antistructure is
`Rᵐᵒᵖ(ε⁻¹)`, the module with involution of the opposite antistructure `TauCeti.Antistructure.op`,
by `f ↦ op (f 1)`. -/
def dualEquiv :
    (A.toModuleWithInvolution.dual
      A.isInvertible_toModuleWithInvolution.bijective_secondAction).Equiv
      A.op.toModuleWithInvolution where
  toLinearEquiv := (LinearMap.ringLmapEquivSelf R Rᵐᵒᵖ R).trans (opLinearEquiv Rᵐᵒᵖ)
  map_involution' f := by
    have key : A.toModuleWithInvolution.smulRightPairing
        A.isInvertible_toModuleWithInvolution.bijective_secondAction f ↑A.unit⁻¹ =
          A.conj (f 1) * A.unit := by
      refine ModuleWithInvolution.smulRightPairing_eq_iff.2 (LinearMap.ext fun n ↦ ?_)
      have hn : f n = n * f 1 := by simpa using f.map_smul n 1
      simp [hn, mul_assoc]
    simp [key]

/-- The identification of the dual of `R(ε)` with `Rᵐᵒᵖ(ε⁻¹)` is evaluation at `1`. -/
@[simp]
theorem dualEquiv_apply (f : Module.Dual R R) : A.dualEquiv f = op (f 1) := by
  simp [dualEquiv, ← ModuleWithInvolution.Equiv.coe_toLinearEquiv]

/-- The form attached to `x ∈ Rᵐᵒᵖ` by the inverse identification is right multiplication by
`unop x`. -/
@[simp]
theorem dualEquiv_symm_apply (x : Rᵐᵒᵖ) (n : R) : A.dualEquiv.symm x n = n * x.unop := by
  obtain ⟨f, rfl⟩ := EquivLike.surjective A.dualEquiv x
  rw [ModuleWithInvolution.Equiv.symm_apply_apply]
  simpa using f.map_smul n 1

end TauCeti.Antistructure

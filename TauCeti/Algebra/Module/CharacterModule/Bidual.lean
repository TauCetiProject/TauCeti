/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.Algebra.Module.CharacterModule.Torsion
public import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.Algebra.Module.Torsion.Powers

/-!
# Adic and discrete character biduality

For an ideal `I`, the dual of an adic module `M` is the `I`-power torsion
`I.primaryComponent (CharacterModule M)` of its additive character module. In the opposite
direction we take all additive characters of a discrete module. These are the underlying
modules in the compact/discrete coefficient duality of Mazur and Rubin, *Kolyvagin systems*,
§0.5 and Chapter 1. There is no group action or Tate twist here.

* `TauCeti.CharacterModule.adicEvalEquiv` recovers an adically complete module from its dual when
  the reductions are finite. Evaluation at each finite level uses
  `TauCeti.CharacterModule.eval_bijective`.
* For a finitely generated ideal `I` over an `I`-adically precomplete ring,
  `Ideal.FG.finite_characterModule_of_primaryComponent_eq_top` proves finite generation
  of the dual of an `I`-power torsion module with finite `I`-torsion.
* `Ideal.FG.discreteEvalEquiv` recovers the discrete module by evaluation when
  the ideal is finitely generated and the first torsion layer is finite.
-/

public section

open Submodule CharacterModule TauCeti.CharacterModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Transport of a character evaluates by precomposition with the inverse equivalence. -/
@[simp] theorem CharacterModule.congr_apply {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (c : CharacterModule M) (b : N) :
    CharacterModule.congr e c b = c (e.symm b) := rfl

/-- Inverse transport of a character evaluates by precomposition with the equivalence. -/
@[simp] theorem CharacterModule.congr_symm_apply {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (c : CharacterModule N) (a : M) :
    (CharacterModule.congr e).symm c a = c (e a) := rfl

/-- The ideal torsion in the adic dual is finite whenever the reduction is finite. -/
instance Ideal.finite_torsionBySet_primaryComponent_characterModule (I J : Ideal R)
    [Finite (M ⧸ (J • ⊤ : Submodule R M))] :
    Finite (torsionBySet R (I.primaryComponent (CharacterModule M)) J) := by
  have := Finite.of_equiv _ (quotientSMulTopDualEquiv M J).toEquiv
  let f := (I.primaryComponent (CharacterModule M)).subtype
  refine Finite.of_injective (f.torsionByIdeal J) ?_
  rw [LinearMap.injective_torsionByIdeal_iff, ker_subtype]
  exact disjoint_bot_right

variable (M) in
/-- Evaluation of the characters killed by powers of `I`. -/
def TauCeti.CharacterModule.adicEval
    (I : Ideal R) : M →ₗ[R] CharacterModule (I.primaryComponent (CharacterModule M)) where
  toFun x := (I.primaryComponent (CharacterModule M)).subtype.toAddMonoidHom.flip x
  map_add' x y := DFunLike.ext _ _ fun χ ↦ map_add χ.val x y
  map_smul' _ _ := rfl

/-- Evaluate the adic bidual map on a character. -/
@[simp]
theorem Ideal.adicEval_apply (I : Ideal R) (x : M) (χ : I.primaryComponent (CharacterModule M)) :
    adicEval M I x χ = χ.val x :=
  (rfl)

/-- The adic characters separate points precisely when the module is separated. -/
theorem Ideal.adicEval_injective_iff (I : Ideal R) :
    Function.Injective (adicEval M I) ↔ IsHausdorff I M := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ h ?_⟩
    ext χ
    obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp χ.property
    exact (Ideal.smodEq_iff_forall_torsionBySet _).mp (hx n) _ hn
  · intro h x y hxy
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    exact (Ideal.smodEq_iff_forall_torsionBySet _).mpr fun χ hχ ↦
      DFunLike.congr_fun hxy ⟨χ, (I.primaryComponent_mem _ _).mpr ⟨n, hχ⟩⟩

private theorem exists_eval_mod (I : Ideal R) (n : ℕ)
    [Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))]
    (ψ : CharacterModule (I.primaryComponent (CharacterModule M))) :
    ∃ x : M, ∀ χ : I.primaryComponent (CharacterModule M),
      χ.val ∈ torsionBySet R (CharacterModule M) ↑(I ^ n) → χ.val x = ψ χ := by
  let Q := (I ^ n • ⊤ : Submodule R M)
  let e := quotientSMulTopDualEquiv M (I ^ n)
  let i : torsionBySet R (CharacterModule M) ↑(I ^ n) →ₗ[R]
      I.primaryComponent (CharacterModule M) :=
    inclusion fun χ hχ ↦ (I.primaryComponent_mem _ _).mpr ⟨n, hχ⟩
  obtain ⟨q, hq⟩ := (i ∘ₗ e.toLinearMap).toAddMonoidHom.exists_eval_pullback ψ
  obtain ⟨x, rfl⟩ := Q.mkQ_surjective q
  refine ⟨x, fun χ hχ ↦ ?_⟩
  simpa only [e, i, inclusion_apply, mkQ_apply, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    Ideal.quotientSMulTopDualEquiv_symm_apply_mk] using hq (e.symm ⟨χ.val, hχ⟩)

/-- If all reductions are finite, adic precompleteness suffices for every character
of the adic dual to be evaluation at a point. -/
theorem Ideal.adicEval_surjective (I : Ideal R) [IsPrecomplete I M]
    [∀ n : ℕ, Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))] :
    Function.Surjective (adicEval M I) := by
  intro ψ
  choose x hx using fun n ↦ exists_eval_mod I n ψ
  have hc : ∀ {m n}, m ≤ n → x m ≡ x n [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n h
    apply (Ideal.smodEq_iff_forall_torsionBySet _).mpr
    intro χ hχ
    let η : I.primaryComponent (CharacterModule M) :=
      ⟨χ, (I.primaryComponent_mem _ _).mpr ⟨m, hχ⟩⟩
    exact (hx m η hχ).trans (hx n η (torsionBySet_le_torsionBySet_pow m n h I hχ)).symm
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' x hc
  refine ⟨y, ?_⟩
  ext χ
  obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp χ.property
  exact ((Ideal.smodEq_iff_forall_torsionBySet _).mp (hy n) _ hn).symm.trans (hx n χ hn)

section Complete

variable (M) (I : Ideal R) [IsAdicComplete I M]
  [∀ n : ℕ, Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))]

/-- **Adic character biduality.** A complete module with finite reductions is the
full additive dual of its ideal-power torsion characters. -/
noncomputable def TauCeti.CharacterModule.adicEvalEquiv :
    M ≃ₗ[R] CharacterModule (I.primaryComponent (CharacterModule M)) :=
  LinearEquiv.ofBijective (adicEval M I)
    ⟨I.adicEval_injective_iff.mpr inferInstance, I.adicEval_surjective⟩

/-- The biduality isomorphism pairs a point with a character by evaluation. -/
@[simp]
theorem TauCeti.CharacterModule.adicEvalEquiv_apply (x : M) :
    adicEvalEquiv M I x = adicEval M I x :=
  (rfl)

/-- The linear map underlying adic biduality is evaluation. -/
@[simp]
theorem TauCeti.CharacterModule.adicEvalEquiv_toLinearMap :
    (adicEvalEquiv M I).toLinearMap = adicEval M I :=
  (rfl)

variable {M I} in
/-- Evaluating a character at the point recovered by adic biduality. -/
@[simp]
theorem CharacterModule.apply_adicEvalEquiv_symm
    (ψ : CharacterModule (I.primaryComponent (CharacterModule M)))
    (χ : I.primaryComponent (CharacterModule M)) :
    χ.val ((adicEvalEquiv M I).symm ψ) = ψ χ :=
  DFunLike.congr_fun ((adicEvalEquiv M I).apply_symm_apply ψ) χ

end Complete

variable {I : Ideal R}

/-- Evaluation on a discrete ideal-power torsion module takes values in the adic dual
of the full character module. -/
def TauCeti.CharacterModule.discreteEval (hM : I.primaryComponent M = ⊤) :
    M →ₗ[R] I.primaryComponent (CharacterModule (CharacterModule M)) :=
  (evalLinearMap R M).codRestrict _ fun x ↦
    I.primaryComponent_map_mem (evalLinearMap R M) ⟨x, hM ▸ mem_top⟩

/-- Evaluation on the full character module. -/
@[simp]
theorem CharacterModule.discreteEval_apply (χ : CharacterModule M)
    (hM : I.primaryComponent M = ⊤) (x : M) :
    (discreteEval hM x).val χ = χ x :=
  evalLinearMap_apply_apply R x χ

namespace TauCeti.CharacterModule

/-- Pulling back along discrete evaluation undoes adic evaluation on the full dual. -/
@[simp]
theorem dual_discreteEval_comp_adicEval (hM : I.primaryComponent M = ⊤) :
    dual (discreteEval hM) ∘ₗ adicEval (CharacterModule M) I = LinearMap.id := by
  ext χ x
  exact CharacterModule.discreteEval_apply χ hM x

/-- Discrete evaluation is injective since all characters are available. -/
theorem discreteEval_injective (hM : I.primaryComponent M = ⊤) :
    Function.Injective (discreteEval hM) :=
  (LinearMap.injective_codRestrict_iff _).mpr (coe_evalLinearMap R M ▸ eval_injective M)

/-- The full character module of an ideal-power torsion module is adically separated. -/
theorem isHausdorff_of_primaryComponent_eq_top (hM : I.primaryComponent M = ⊤) :
    IsHausdorff I (CharacterModule M) :=
  I.adicEval_injective_iff.mp
    (LinearMap.injective_of_comp_eq_id _ _ (dual_discreteEval_comp_adicEval hM))

end TauCeti.CharacterModule

namespace Ideal.FG

variable {I : Ideal R}

/-- **Finite generation of the dual of a discrete module of cofinite type.**
For a finitely generated ideal `I` over an `I`-adically precomplete ring, only the
torsion killed by the first power of `I` needs to be finite. -/
theorem finite_characterModule_of_primaryComponent_eq_top (hI : I.FG) [IsPrecomplete I R]
    (hM : I.primaryComponent M = ⊤) [Finite (torsionBySet R M I)] :
    Module.Finite R (CharacterModule M) := by
  have := isHausdorff_of_primaryComponent_eq_top hM
  have := Finite.of_equiv _ (torsionBySetDualEquiv M hI).symm.toEquiv
  exact Module.Finite.of_finite_quotient_smul_top I _

variable [Finite (torsionBySet R M I)]

/-- **Discrete character biduality.** A module killed elementwise by powers of a finitely
generated ideal, with finite ideal torsion, is the adic dual of its full character module.
The ring need not be complete. -/
noncomputable def discreteEvalEquiv (hI : I.FG) (hM : I.primaryComponent M = ⊤) :
    M ≃ₗ[R] I.primaryComponent (CharacterModule (CharacterModule M)) := by
  refine LinearEquiv.ofBijective (discreteEval hM) ⟨discreteEval_injective hM, fun ψ ↦ ?_⟩
  obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp ψ.property
  -- Descend ψ to the reduction of the dual and transport it to a character of M[Iⁿ]⁺.
  let e := torsionBySetDualEquiv M (I := I ^ n) hI.pow
  let φ := (quotientSMulTopDualEquiv (CharacterModule M) (I ^ n)).symm ⟨ψ.val, hn⟩
  have := hI.finite_torsionBySet_pow (M := M) n
  obtain ⟨x, hx⟩ := e.symm.toLinearMap.toAddMonoidHom.exists_eval_pullback φ
  refine ⟨x.val, ?_⟩
  ext χ
  simpa only [e, φ, CharacterModule.discreteEval_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, torsionBySetDualEquiv_apply_mk,
    Ideal.quotientSMulTopDualEquiv_symm_apply_mk] using hx (e (Submodule.Quotient.mk χ))

/-- The discrete biduality isomorphism is evaluation, without any choice of trace. -/
@[simp]
theorem discreteEvalEquiv_apply (hI : I.FG) (hM : I.primaryComponent M = ⊤)
    (x : M) :
    discreteEvalEquiv hI hM x = discreteEval hM x :=
  (rfl)

/-- The linear map underlying discrete biduality is evaluation. -/
@[simp]
theorem discreteEvalEquiv_toLinearMap (hI : I.FG) (hM : I.primaryComponent M = ⊤) :
    (hI.discreteEvalEquiv hM).toLinearMap = discreteEval hM :=
  (rfl)

/-- Evaluating a character at the point recovered by discrete biduality. -/
@[simp]
theorem apply_discreteEvalEquiv_symm (hI : I.FG) (hM : I.primaryComponent M = ⊤)
    (ψ : I.primaryComponent (CharacterModule (CharacterModule M))) (χ : CharacterModule M) :
    χ ((hI.discreteEvalEquiv hM).symm ψ) = ψ.val χ :=
  (CharacterModule.discreteEval_apply χ hM _).symm.trans <|
    DFunLike.congr_fun (congrArg Subtype.val ((hI.discreteEvalEquiv hM).apply_symm_apply ψ)) χ

end Ideal.FG

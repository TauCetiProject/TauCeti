/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Torsion
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.Algebra.Module.Torsion.Powers

/-!
# Finite, adic and discrete character biduality

For an ideal `I`, the dual of an adic module `M` is the `I`-power torsion
`I.primaryComponent (CharacterModule M)` of its additive character module. In the opposite
direction we take all additive characters of a discrete module. These are the underlying
modules in the compact/discrete coefficient duality of Mazur and Rubin, *Kolyvagin systems*,
§0.5 and Chapter 1. There is no group action or Tate twist here.

* `CharacterModule.adicEvalEquiv` recovers an adically complete module from its dual when
  the reductions are finite. Evaluation at each finite level uses
  `TauCeti.CharacterModule.eval_injective` and `TauCeti.natCard_characterModule`.
* `CharacterModule.finite_of_primaryComponent_eq_top` proves finite generation of the
  dual of an ideal-power torsion module with finite ideal torsion over a precomplete ring.
* `CharacterModule.discreteEvalEquiv` recovers the discrete module by evaluation when
  the ideal is finitely generated and the first torsion layer is finite.
-/

public section

open Submodule

/-- Every character of the character module of a finite abelian group is evaluation
at a unique point. -/
theorem TauCeti.CharacterModule.eval_bijective (M : Type*) [AddCommGroup M] [Finite M] :
    Function.Bijective (AddMonoidHom.eval : M →+ CharacterModule (CharacterModule M)) :=
  (TauCeti.CharacterModule.eval_injective M).bijective_of_nat_card_le
    ((TauCeti.natCard_characterModule (CharacterModule M)).trans
      (TauCeti.natCard_characterModule M)).le

namespace CharacterModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Congruence modulo `IM` can be tested against the characters killed by `I`. -/
theorem smodEq_iff_forall_torsionBySet (I : Ideal R) {x y : M} :
    x ≡ y [SMOD (I • ⊤ : Submodule R M)] ↔
      ∀ χ ∈ torsionBySet R (CharacterModule M) I, χ x = χ y := by
  constructor
  · intro h χ hχ
    rw [← sub_eq_zero, ← map_sub]
    exact (mem_torsionBySet_iff_forall χ I).mp hχ _ (SModEq.sub_mem.mp h)
  · intro h
    rw [SModEq.def]
    apply TauCeti.CharacterModule.eval_injective
    ext χ
    have he := h _ (quotientSMulTopEquiv M I χ).property
    exact (quotientSMulTopEquiv_apply I χ x).symm.trans
      (he.trans (quotientSMulTopEquiv_apply I χ y))

/-- The ideal torsion in the adic dual is finite whenever the reduction is finite. -/
theorem finite_torsionBySet_primaryComponent (I J : Ideal R)
    [Finite (M ⧸ (J • ⊤ : Submodule R M))] :
    Finite (torsionBySet R (I.primaryComponent (CharacterModule M)) J) := by
  have := Finite.of_equiv _ (quotientSMulTopEquiv M J).toEquiv
  let f := (I.primaryComponent (CharacterModule M)).subtype
  refine Finite.of_injective (f.torsionByIdeal J) ?_
  rw [LinearMap.injective_torsionByIdeal_iff, ker_subtype]
  exact disjoint_bot_right

variable (M) in
/-- Evaluation of the characters killed by powers of `I`. -/
def adicEval (I : Ideal R) : M →ₗ[R] CharacterModule (I.primaryComponent (CharacterModule M)) where
  toFun x := (I.primaryComponent (CharacterModule M)).subtype.toAddMonoidHom.flip x
  map_add' x y := DFunLike.ext _ _ fun χ ↦ map_add χ.val x y
  map_smul' _ _ := rfl

/-- Evaluate the adic bidual map on a character. -/
@[simp]
theorem adicEval_apply (I : Ideal R) (x : M) (χ : I.primaryComponent (CharacterModule M)) :
    adicEval M I x χ = χ.val x :=
  (rfl)

/-- The adic characters separate points precisely when the module is separated. -/
theorem adicEval_injective_iff (I : Ideal R) :
    Function.Injective (adicEval M I) ↔ IsHausdorff I M := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ h ?_⟩
    ext χ
    obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp χ.property
    exact (smodEq_iff_forall_torsionBySet _).mp (hx n) _ hn
  · intro h x y hxy
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    exact (smodEq_iff_forall_torsionBySet _).mpr fun χ hχ ↦
      DFunLike.congr_fun hxy ⟨χ, (I.primaryComponent_mem _ _).mpr ⟨n, hχ⟩⟩

private theorem exists_eval_mod (I : Ideal R) (n : ℕ)
    [Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))]
    (ψ : CharacterModule (I.primaryComponent (CharacterModule M))) :
    ∃ x : M, ∀ χ : I.primaryComponent (CharacterModule M),
      χ.val ∈ torsionBySet R (CharacterModule M) ↑(I ^ n) → χ.val x = ψ χ := by
  let Q := (I ^ n • ⊤ : Submodule R M)
  let e := quotientSMulTopEquiv M (I ^ n)
  let i : torsionBySet R (CharacterModule M) ↑(I ^ n) →ₗ[R]
      I.primaryComponent (CharacterModule M) :=
    inclusion fun χ hχ ↦ (I.primaryComponent_mem _ _).mpr ⟨n, hχ⟩
  obtain ⟨q, hq⟩ := (TauCeti.CharacterModule.eval_bijective (M ⧸ Q)).surjective
    (dual (i ∘ₗ e.toLinearMap) ψ)
  obtain ⟨x, rfl⟩ := Q.mkQ_surjective q
  refine ⟨x, fun χ hχ ↦ ?_⟩
  have he : e.symm ⟨χ.val, hχ⟩ (Submodule.Quotient.mk x) = ψ (i (e (e.symm ⟨χ.val, hχ⟩))) :=
    DFunLike.congr_fun hq (e.symm ⟨χ.val, hχ⟩)
  rw [LinearEquiv.apply_symm_apply, quotientSMulTopEquiv_symm_apply_mk] at he
  exact he

/-- If all reductions are finite, adic precompleteness suffices for every character
of the adic dual to be evaluation at a point. -/
theorem adicEval_surjective (I : Ideal R) [IsPrecomplete I M]
    [∀ n : ℕ, Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))] :
    Function.Surjective (adicEval M I) := by
  intro ψ
  choose x hx using fun n ↦ exists_eval_mod I n ψ
  have hc : ∀ {m n}, m ≤ n → x m ≡ x n [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n h
    apply (smodEq_iff_forall_torsionBySet _).mpr
    intro χ hχ
    let η : I.primaryComponent (CharacterModule M) :=
      ⟨χ, (I.primaryComponent_mem _ _).mpr ⟨m, hχ⟩⟩
    exact (hx m η hχ).trans (hx n η (torsionBySet_le_torsionBySet_pow m n h I hχ)).symm
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' x hc
  refine ⟨y, ?_⟩
  ext χ
  obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp χ.property
  exact ((smodEq_iff_forall_torsionBySet _).mp (hy n) _ hn).symm.trans (hx n χ hn)

section Complete

variable (M) (I : Ideal R) [IsAdicComplete I M]
  [∀ n : ℕ, Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))]

/-- **Adic character biduality.** A complete module with finite reductions is the
full additive dual of its ideal-power torsion characters. -/
noncomputable def adicEvalEquiv :
    M ≃ₗ[R] CharacterModule (I.primaryComponent (CharacterModule M)) :=
  LinearEquiv.ofBijective (adicEval M I)
    ⟨(adicEval_injective_iff I).mpr inferInstance, adicEval_surjective I⟩

/-- The biduality isomorphism pairs a point with a character by evaluation. -/
@[simp]
theorem adicEvalEquiv_apply (x : M) :
    adicEvalEquiv M I x = adicEval M I x :=
  (rfl)

end Complete

section Discrete

variable {I : Ideal R}

/-- Evaluation on a discrete ideal-power torsion module takes values in the adic dual
of the full character module. -/
def discreteEval (hM : I.primaryComponent M = ⊤) :
    M →ₗ[R] I.primaryComponent (CharacterModule (CharacterModule M)) where
  toFun x := ⟨AddMonoidHom.eval x, by
    obtain ⟨n, hn⟩ := (I.primaryComponent_mem M x).mp (hM ▸ mem_top)
    refine (I.primaryComponent_mem _ _).mpr ⟨n, (mem_torsionBySet_iff _ _).mpr fun a ↦ ?_⟩
    ext χ
    exact (congrArg χ ((mem_torsionBySet_iff _ _).mp hn a)).trans (map_zero χ)⟩
  map_add' x y := Subtype.ext (map_add (AddMonoidHom.eval) x y)
  map_smul' _ _ := rfl

/-- Evaluation on the full character module. -/
@[simp]
theorem discreteEval_apply (hM : I.primaryComponent M = ⊤) (x : M) (χ : CharacterModule M) :
    (discreteEval hM x).val χ = χ x :=
  (rfl)

/-- Pulling back along discrete evaluation undoes adic evaluation on the full dual. -/
@[simp]
theorem dual_discreteEval_comp_adicEval (hM : I.primaryComponent M = ⊤) :
    dual (discreteEval hM) ∘ₗ adicEval (CharacterModule M) I = LinearMap.id :=
  (rfl)

/-- Discrete evaluation is injective since all characters are available. -/
theorem discreteEval_injective (hM : I.primaryComponent M = ⊤) :
    Function.Injective (discreteEval hM) :=
  fun _ _ h ↦ TauCeti.CharacterModule.eval_injective M (congrArg Subtype.val h)

/-- The full character module of an ideal-power torsion module is adically separated. -/
theorem isHausdorff_of_primaryComponent_eq_top (hM : I.primaryComponent M = ⊤) :
    IsHausdorff I (CharacterModule M) := by
  refine ⟨fun χ hχ ↦ ?_⟩
  ext x
  obtain ⟨n, hn⟩ := (I.primaryComponent_mem _ _).mp (discreteEval hM x).property
  exact (smodEq_iff_forall_torsionBySet _).mp (hχ n) _ hn

/-- **Finite generation of the dual of a discrete module of cofinite type.**
Only the torsion killed by the first power of the ideal needs to be finite. -/
theorem finite_of_primaryComponent_eq_top (hI : I.FG) [IsPrecomplete I R]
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
  let φ := (quotientSMulTopEquiv (CharacterModule M) (I ^ n)).symm ⟨ψ.val, hn⟩
  have := finite_torsionBySet_pow (M := M) hI n
  obtain ⟨x, hx⟩ := (TauCeti.CharacterModule.eval_bijective
    (torsionBySet R M ↑(I ^ n))).surjective (dual e.symm.toLinearMap φ)
  refine ⟨x.val, ?_⟩
  ext χ
  have he : e (Submodule.Quotient.mk χ) x = φ (e.symm (e (Submodule.Quotient.mk χ))) :=
    DFunLike.congr_fun hx (e (Submodule.Quotient.mk χ))
  rw [LinearEquiv.symm_apply_apply, torsionBySetDualEquiv_apply_mk] at he
  exact he.trans (quotientSMulTopEquiv_symm_apply_mk _ ⟨ψ.val, hn⟩ χ)

/-- The discrete biduality isomorphism is evaluation, without any choice of trace. -/
@[simp]
theorem discreteEvalEquiv_apply (hI : I.FG) (hM : I.primaryComponent M = ⊤)
    (x : M) :
    discreteEvalEquiv hI hM x = discreteEval hM x :=
  (rfl)

end Discrete

end CharacterModule

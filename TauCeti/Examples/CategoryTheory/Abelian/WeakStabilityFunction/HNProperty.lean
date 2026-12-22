/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.HNFiltration
public import TauCeti.Examples.CategoryTheory.Abelian.WeakStabilityFunction
import TauCeti.Algebra.Category.FGModuleCat.Exact
import TauCeti.Algebra.Category.FGModuleCat.Noetherian
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.Noetherian

/-!
# Checks: Harder–Narasimhan filtrations for weak stability functions

* On finitely generated `k[x]`-modules, the weak stability function `Z = i·rank` has the
  Harder–Narasimhan property (`hasHNProperty_rank`). When the torsion submodule `M_tors` of `M` is
  neither `0` nor `M`, the Harder–Narasimhan filtration of `M` is `0 ⊂ M_tors ⊂ M`, with slopes
  `+∞ > 0` (`hnFiltration_rank_of_torsion_ne`).
* On the opposite category, with `Z = i·rank` (`rankOp`), every slope is `0` or `+∞`
  (`slope_rankOp_mem`), so there is no infinite chain of subobjects with strictly increasing slopes
  (`wellFounded_subobject_rankOp`) and no infinite chain of quotients with strictly decreasing
  slopes (`wellFounded_quotient_rankOp`). Yet `k[x]` has no Harder–Narasimhan filtration
  (`isEmpty_hnFiltration_rankOp_polynomialModule`): no subobject of charge zero contains all the
  subobjects `k[x]/(p)`, whose charge is zero. So the Noetherian hypothesis of
  `CategoryTheory.WeakStabilityFunction.hasHNProperty_of_isNoetherianObject` cannot be replaced by
  these two chain conditions.
-/

public section

noncomputable section

open CategoryTheory Limits Polynomial

namespace TauCeti.Examples.WeakStabilityFunction

universe u

variable (k : Type u) [Field k]

/-! ### The Harder–Narasimhan filtration `0 ⊂ M_tors ⊂ M` -/

/-- **`Z = i·rank` has the Harder–Narasimhan property**: finitely generated `k[x]`-modules are
Noetherian objects, and the imaginary parts of the central charges are natural numbers. -/
theorem hasHNProperty_rank : (rank k).HasHNProperty := by
  have hN : (Set.range ((↑) : ℕ → ℝ)).IsWF := by
    rw [← Set.image_univ]
    exact ((Set.IsPWO.of_linearOrder Set.univ).image_of_monotone Nat.mono_cast).isWF
  refine (rank k).hasHNProperty_of_isNoetherianObject fun E ↦ hN.mono
    (Set.range_subset_iff.2 fun A ↦ ⟨Module.finrank k[X] (A : FGModuleCat.{u} k[X]), ?_⟩)
  simp [rank_centralCharge_of]

/-- The modules of slope `+∞` are the torsion modules. -/
theorem slope_rank_eq_top_iff {M : FGModuleCat.{u} k[X]} :
    (rank k).slope M = ⊤ ↔ Module.IsTorsion k[X] M := by
  rw [(rank k).slope_eq_top_iff, ← Module.finrank_eq_zero_iff_isTorsion]
  simp [rank_centralCharge_of]

/-- A nonzero torsion-free module has slope `0`. -/
theorem slope_rank_of_isTorsionFree {N : FGModuleCat.{u} k[X]} [Module.IsTorsionFree k[X] N]
    (hN : ¬ IsZero N) : (rank k).slope N = 0 := by
  have : Nontrivial N :=
    not_subsingleton_iff_nontrivial.1 (mt FGModuleCat.isZero_iff_subsingleton.2 hN)
  exact slope_rank_of_finrank_ne_zero k Module.finrank_pos.ne'

/-- A nonzero torsion-free module is semistable. -/
theorem isSemistable_rank_of_isTorsionFree {N : FGModuleCat.{u} k[X]} [Module.IsTorsionFree k[X] N]
    (hN : ¬ IsZero N) : (rank k).IsSemistable N :=
  WeakStabilityFunction.isSemistable_iff.2 ⟨hN, fun Y i _ hY ↦ by
    have : Module.IsTorsionFree k[X] Y :=
      ((FGModuleCat.mono_iff_injective i).1 inferInstance).moduleIsTorsionFree
        i.hom.hom (map_smul _)
    rw [slope_rank_of_isTorsionFree k hY, slope_rank_of_isTorsionFree k hN]⟩

section Torsion

variable {k} (M : FGModuleCat.{u} k[X])

/-- The short complex `0 → M_tors → M → M/M_tors → 0`, with `M_tors` the torsion submodule. -/
abbrev torsionSequence : ShortComplex (FGModuleCat.{u} k[X]) where
  X₁ := FGModuleCat.of k[X] (Submodule.torsion k[X] M)
  X₂ := M
  X₃ := FGModuleCat.of k[X] (M ⧸ Submodule.torsion k[X] M)
  f := FGModuleCat.ofHom (Submodule.torsion k[X] M).subtype
  g := FGModuleCat.ofHom (Submodule.torsion k[X] M).mkQ
  zero := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.property

/-- The sequence `0 → M_tors → M → M/M_tors → 0` is short exact. -/
theorem torsionSequence_shortExact : (torsionSequence M).ShortExact :=
  (shortExact_map_isFG_ι_iff _).1 <| ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_mkQ _) (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)

instance : Mono (torsionSequence M).f :=
  (torsionSequence_shortExact M).mono_f

/-- **The Harder–Narasimhan filtration of `M` is `0 ⊂ M_tors ⊂ M`, with slopes `+∞ > 0`**, for
`Z = i·rank` and `M` with `M_tors` neither `0` nor `M`. -/
theorem hnFiltration_rank_of_torsion_ne (h₀ : Submodule.torsion k[X] M ≠ ⊥)
    (h₁ : Submodule.torsion k[X] M ≠ ⊤) (F : (rank k).HNFiltration M) :
    F.n = 2 ∧ F.chain 1 = Subobject.mk (torsionSequence M).f ∧
      (rank k).slope (F.factor 0) = ⊤ ∧ (rank k).slope (F.factor 1) = 0 := by
  have hT₀ : (rank k).zeroCharge (torsionSequence M).X₁ :=
    (zeroCharge_rank_iff k).2 Submodule.torsion_isTorsion
  have hT : (rank k).IsSemistable (torsionSequence M).X₁ :=
    WeakStabilityFunction.isSemistable_of_zeroCharge (fun h ↦ h₀
      (Submodule.subsingleton_iff_eq_bot.1 (FGModuleCat.isZero_iff_subsingleton.1 h))) hT₀
  have : Module.IsTorsionFree k[X] (torsionSequence M).X₃ :=
    Submodule.QuotientTorsion.instIsTorsionFree
  have hQ₀ : ¬ IsZero (torsionSequence M).X₃ := fun h ↦ h₁
    (Submodule.Quotient.subsingleton_iff.1 (FGModuleCat.isZero_iff_subsingleton.1 h))
  have hQ := isSemistable_rank_of_isTorsionFree k hQ₀
  let A : (rank k).HNFiltration (torsionSequence M).X₁ := .single hT
  let B : (rank k).HNFiltration (torsionSequence M).X₃ := .single hQ
  have hA {i : ℕ} (hi : i < A.n) : (rank k).slope (A.factor i) = ⊤ :=
    (A.phase_factor_eq_of_isSemistable hT hi).trans ((rank k).slope_eq_top_of_zeroCharge hT₀)
  have hB {j : ℕ} (hj : j < B.n) : (rank k).slope (B.factor j) = 0 :=
    (B.phase_factor_eq_of_isSemistable hQ hj).trans (slope_rank_of_isTorsionFree k hQ₀)
  have h (i : ℕ) (hi : i < A.n) (j : ℕ) (hj : j < B.n) :
      (rank k).slope (B.factor j) < (rank k).slope (A.factor i) := by
    rw [hA hi, hB hj]
    exact WithTop.top_pos
  have hS := torsionSequence_shortExact M
  have hφ := ObjectProperty.HomVanishing.phase_eq_of_iso (P := (rank k).IsSemistable) (rank k).slope
  obtain rfl := Subsingleton.elim F (.ofShortExact hS A B hφ h)
  refine ⟨by simp [A, B], ?_, ?_, ?_⟩
  · rw [Abelian.HNFiltration.ofShortExact_chain_of_le hS A B hφ h (by simp [A]),
      Abelian.HNFiltration.single_chain_succ, Subobject.map_top]
  · exact (Abelian.HNFiltration.phase_factor_ofShortExact_of_lt hS A B hφ h (by simp [A])).trans
      (hA (by simp [A]))
  · exact (Abelian.HNFiltration.phase_factor_ofShortExact_add hS A B hφ h (i := 1) (j := 0)
      (by simp [A]) (by simp [B])).trans (hB (by simp [B]))

end Torsion

/-! ### The opposite category -/

/-- The finitely generated `k[x]`-module `k[x]/(p)`. -/
abbrev quotientModule (p : k[X]) : FGModuleCat.{u} k[X] :=
  FGModuleCat.of k[X] (k[X] ⧸ Ideal.span {p})

/-- The quotient map `k[x] → k[x]/(p)`. -/
abbrev quotientπ (p : k[X]) : polynomialModule k ⟶ quotientModule k p :=
  FGModuleCat.ofHom (Ideal.span {p}).mkQ

instance (p : k[X]) : Epi (quotientπ k p) :=
  ConcreteCategory.epi_of_surjective _ (Submodule.mkQ_surjective _)

/-- The quotient map `k[x] → k[x]/(p)` kills exactly the multiples of `p`. -/
theorem quotientπ_eq_zero_iff {p q : k[X]} : (quotientπ k p).hom.hom q = 0 ↔ p ∣ q := by
  rw [FGModuleCat.hom_hom_ofHom, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton]

/-- `Z = i·rank` on the opposite of the category of finitely generated `k[x]`-modules. -/
abbrev rankOp : WeakStabilityFunction.{u} (FGModuleCat.{u} k[X])ᵒᵖ :=
  (rank k).op

/-- **Every slope is `0` or `+∞`** for `Z = i·rank` on the opposite category. -/
theorem slope_rankOp_mem (M : (FGModuleCat.{u} k[X])ᵒᵖ) :
    (rankOp k).slope M ∈ ({0, ⊤} : Set (WithTop ℝ)) := by
  rw [WeakStabilityFunction.slope_op]
  by_cases h : Module.finrank k[X] M.unop = 0
  · simp [slope_rank_of_finrank_eq_zero k h]
  · simp [slope_rank_of_finrank_ne_zero k h]

/-- A relation along which the slope for `Z = i·rank` on the opposite category changes strictly, in
either direction, is well-founded: there are only two slopes. -/
private theorem wellFounded_onFun_slope_rankOp {α : Type*} (f : α → (FGModuleCat.{u} k[X])ᵒᵖ)
    (r : WithTop ℝ → WithTop ℝ → Prop) [IsStrictOrder (WithTop ℝ) r] :
    WellFounded fun a b ↦ r ((rankOp k).slope (f a)) ((rankOp k).slope (f b)) :=
  Set.wellFoundedOn_range.1 ((Set.toFinite {0, ⊤}).subset
    (Set.range_subset_iff.2 fun a ↦ slope_rankOp_mem k (f a))).wellFoundedOn

/-- **The chain condition on subobjects holds** for `Z = i·rank` on the opposite category: there is
no infinite chain of subobjects `⋯ ⊂ E₂ ⊂ E₁` with strictly increasing slopes. -/
theorem wellFounded_subobject_rankOp (E : (FGModuleCat.{u} k[X])ᵒᵖ) :
    WellFounded fun A B : Subobject E ↦
      A < B ∧ (rankOp k).slope (B : (FGModuleCat.{u} k[X])ᵒᵖ) <
        (rankOp k).slope (A : (FGModuleCat.{u} k[X])ᵒᵖ) :=
  Subrelation.wf (fun h ↦ h.2)
    (wellFounded_onFun_slope_rankOp k
      (fun A : Subobject E ↦ (A : (FGModuleCat.{u} k[X])ᵒᵖ)) (· > ·))

/-- **The chain condition on quotients holds** for `Z = i·rank` on the opposite category: there is
no infinite chain of quotients `E₁ ↠ E₂ ↠ ⋯` with strictly decreasing slopes, stated through their
kernels. -/
theorem wellFounded_quotient_rankOp (E : (FGModuleCat.{u} k[X])ᵒᵖ) :
    WellFounded fun A B : Subobject E ↦
      B < A ∧ (rankOp k).slope (cokernel A.arrow) < (rankOp k).slope (cokernel B.arrow) :=
  Subrelation.wf (fun h ↦ h.2)
    (wellFounded_onFun_slope_rankOp k (fun A : Subobject E ↦ cokernel A.arrow) (· < ·))

/-- In the opposite category, `k[x]/(p)` has slope `+∞` for `p ≠ 0`. -/
theorem slope_rankOp_quotientModule {p : k[X]} (hp : p ≠ 0) :
    (rankOp k).slope (.op (quotientModule k p)) = ⊤ := by
  rw [WeakStabilityFunction.slope_op]
  exact (slope_rank_eq_top_iff k).2 (Ideal.isTorsion_quotient_of_mem
    (Ideal.mem_span_singleton_self p) (mem_nonZeroDivisors_of_ne_zero hp))

/-- **`k[x]` has no Harder–Narasimhan filtration** for `Z = i·rank` on the opposite category,
although both chain conditions hold. So in
`CategoryTheory.WeakStabilityFunction.hasHNProperty_of_isNoetherianObject` the Noetherian
hypothesis cannot be replaced by the chain conditions `wellFounded_subobject_rankOp` and
`wellFounded_quotient_rankOp`. -/
theorem isEmpty_hnFiltration_rankOp_polynomialModule :
    IsEmpty ((rankOp k).HNFiltration (.op (polynomialModule k))) := by
  refine ⟨fun F ↦ ?_⟩
  have hn : 0 < F.n := Nat.pos_of_ne_zero fun h ↦
    not_isZero_of_finrank_ne_zero k (by simp) (F.n_eq_zero_iff.1 h).unop
  -- `k[x]/(x)` is semistable of slope `+∞`, so the first step of `F` has slope `+∞`.
  have hX : (rankOp k).IsSemistable (.op (residueModule k)) :=
    WeakStabilityFunction.isSemistable_of_im_eq_zero (fun h ↦ not_isZero_residueModule k h.unop)
      ((rankOp k).slope_eq_top_iff.1 (slope_rankOp_quotientModule k X_ne_zero))
  have h₁ : (rankOp k).slope (F.chain 1 : (FGModuleCat.{u} k[X])ᵒᵖ) = ⊤ := by
    rw [WeakStabilityFunction.slope_chain_one]
    exact top_le_iff.1 ((F.isGreatest_phase_factor_zero hn).2 ⟨_, (quotientπ k X).op, hX,
      fun h ↦ hX.not_isZero (.of_mono_eq_zero _ h), slope_rankOp_quotientModule k X_ne_zero⟩)
  -- So the first step is a torsion quotient of `k[x]`, killed by some `p ≠ 0`.
  have hF : Module.IsTorsion k[X] (F.chain 1 : (FGModuleCat.{u} k[X])ᵒᵖ).unop :=
    (slope_rank_eq_top_iff k).1 ((WeakStabilityFunction.slope_op _ _).symm.trans h₁)
  obtain ⟨⟨p, hp⟩, hpv⟩ := @hF ((F.chain 1).arrow.unop.hom.hom (1 : k[X]))
  have hp₀ : p ≠ 0 := nonZeroDivisors.ne_zero hp
  -- `k[x] → k[x]/(x * p)` factors through this quotient, so it kills `p`.
  have hpv' : (F.chain 1).arrow.unop.hom.hom p = 0 := by
    rw [← mul_one p, ← smul_eq_mul, map_smul, ← hpv, Submonoid.smul_def]
  have h : (quotientπ k (X * p)).hom.hom p = 0 := by
    rw [← Quiver.Hom.unop_op (quotientπ k _), ← (F.chain 1).factorThru_arrow
      (quotientπ k (X * p)).op ((rankOp k).factors_chain_one_of_slope_eq_top F
        (slope_rankOp_quotientModule k (mul_ne_zero X_ne_zero hp₀)) _), unop_comp]
    simp [hpv']
  exact not_isUnit_X ((mul_dvd_right_iff_isUnit hp₀).1 ((quotientπ_eq_zero_iff k).1 h))

end TauCeti.Examples.WeakStabilityFunction

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Weighted
public import TauCeti.Analysis.Sobolev.Conformal.Rellich
public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Analysis.Fredholm.CommonCore
import TauCeti.Analysis.Fredholm.SemiFredholm
import TauCeti.Analysis.Sobolev.Conformal.JetComparison
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The Fredholm index of a Cauchy–Riemann operator does not depend on the exponent

Let `ρ` be a conformal weight of bounded geometry with a height function on an open set `U` of the
plane, for instance the metric of a punctured plane with cylindrical ends, and let `M` be a
Cauchy–Riemann field on `U` with values in a finite-dimensional space `V`
(`TauCeti.ConformalSobolev.IsCauchyRiemannField`). This file proves that if its first-order operator
`D₂ : W^{1,2}_0(U, V) → L²(U, V)` is Fredholm, then `D_p : W^{1,p}_0(U, V) → Lᵖ(U, V)` is Fredholm
for every `2 ≤ p < ∞`, and has the same index
(`TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq`). The hypothesis can be
checked on either realization of `W^{1,2}_0`, by orthonormal jets in `L²(ρ ds dt)`
(`TauCeti.ConformalSobolev.W1p`) or by conformal jets in `L²(ds dt)`
(`TauCeti.ConformalSobolev.H1`), as the two operators are conjugate by isometries.

**Proof.** The kernel of `D₂` is finite-dimensional and its range is closed, and for large `n`
restriction to the set `K_n = {|τ| ≤ n}` is injective on the kernel. So there is an estimate
`‖h‖₂ ≤ C (‖D₂ h‖₂ + ‖ξ‖_{L²(K_n)})`. By the exponential weights along `τ` it holds with `p` in
place of `2`, and Rellich's theorem on the compact set `K_n` shows that `D_p` has closed range. Both
operators restrict to the operator from `W^{1,2}_0 ∩ W^{1,p}_0` to `L² ∩ Lᵖ`, which is dense in `L²`
and in `Lᵖ`. A jet in `W^{1,2}_0` whose image lies in `Lᵖ` lies in `W^{1,p}_0`, and conversely, by
the regularity theorems which change the exponent. So the theorem on Fredholm operators with a
common core (`ContinuousLinearMap.IsFredholm.isFredholm_and_index_eq_of_commonCore`) applies.

## Main results

* `TauCeti.ConformalSobolev.IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue`: the a priori
  estimate for an operator with closed range and finite-dimensional kernel.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq`: the Fredholm index on
  `W^{1,p}` is the index on `W^{1,2}`.
* `TauCeti.ConformalSobolev.isFredholm_jetOperator_W1p_two_iff_H1`: the comparison of the two
  realizations of `W^{1,2}_0`.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.isFredholm_and_index_eq_of_H1`: the main theorem
  from the realization by conformal jets.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on the Fredholm index of real linear Cauchy–Riemann operators on `W^{1,p}`.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ} {p : ℝ≥0∞}

/-! ### The estimate of a Fredholm operator on `W^{1,2}` -/

section Estimate

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- An element of `W^{1,p}_0(U, V)` whose restricted values vanish on the sublevel sets of a height
function vanishes. -/
private theorem eq_zero_of_forall_restrictValue_eq_zero [Fact (1 ≤ p)] (hρ : IsWeight U ρ)
    {x : W1p V U ρ p}
    (h : ∀ n : ℕ, restrictValue V U ρ p {z ∈ U | |τ z| ≤ n} (x : Lp (V × V × V) p _) = 0) :
    x = 0 := by
  have h₁ (n : ℕ) : ∀ᵐ z ∂(areaMeasure U ρ).restrict {z ∈ U | |τ z| ≤ n},
      ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = 0 := by
    have h₂ := coeFn_restrictValue (V := V) (U := U) (ρ := ρ) (p := p) {z ∈ U | |τ z| ≤ n}
      (x : Lp (V × V × V) p (areaMeasure U ρ))
    rw [h n] at h₂
    filter_upwards [h₂, Lp.coeFn_zero V p ((areaMeasure U ρ).restrict {z ∈ U | |τ z| ≤ n})]
      with z hz hz'
    rw [← hz, hz']
    rfl
  have hcov : U = ⋃ n : ℕ, {z ∈ U | |τ z| ≤ n} := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset fun n ↦ sep_subset _ _)
    obtain ⟨n, hn⟩ := exists_nat_ge |τ z|
    exact mem_iUnion.2 ⟨n, hz, hn⟩
  have h₂ := (ae_restrict_iUnion_iff _ _).2 h₁
  rw [← hcov] at h₂
  have h₃ : ∀ᵐ z ∂volume.restrict U, ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = 0 := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_areaMeasure_mem hρ.isOpen.measurableSet)] at h₂
    exact hρ.volume_restrict_absolutelyContinuous.ae_le h₂
  have h₄ := (isWeakJet_of_mem_W1p hρ x).ae_eq_zero hρ h₃
  exact Subtype.ext (Lp.ext ((areaMeasure_absolutelyContinuous.ae_eq h₄).trans
    (Lp.coeFn_zero _ _ _).symm))

/-- **The a priori estimate of a semi-Fredholm operator.** Let `D` be a bounded operator on
`W^{1,p}_0(U, V)` with closed range and finite-dimensional kernel. On a domain with a height
function there are a compact subset `K` of `U` and a constant `C` with
`‖x‖ ≤ C (‖D x‖ + ‖ξ‖_{Lᵖ(K)})` for the elements `x = (ξ, ξ_s, ξ_t)`. -/
theorem IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue [Fact (1 ≤ p)]
    (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {D : W1p V U ρ p →L[ℝ] F} (hker : FiniteDimensional ℝ D.ker)
    (hcl : IsClosed (D.range : Set F)) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ C > 0, ∀ x, ‖x‖ ≤
      C * (‖D x‖ + ‖restrictValue V U ρ p K (x : Lp (V × V × V) p (areaMeasure U ρ))‖) := by
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦ {z ∈ U | |τ z| ≤ n}
  let R (n : ℕ) : W1p V U ρ p →L[ℝ] Lp V p ((areaMeasure U ρ).restrict (K n)) :=
    (restrictValue V U ρ p (K n)).comp (W1p V U ρ p).subtypeL
  have hKmono {m n : ℕ} (hmn : m ≤ n) : K m ⊆ K n := fun z hz ↦
    ⟨hz.1, hz.2.trans (by exact_mod_cast hmn)⟩
  -- the kernels of the restrictions decrease, hence stabilize on the finite-dimensional kernel
  have hRmono {m n : ℕ} (hmn : m ≤ n) : (R n).ker ≤ (R m).ker := fun x hx ↦ by
    refine Lp.ext ?_
    have h₁ := ae_restrict_of_ae_restrict_of_subset (hKmono hmn) (coeFn_restrictValue (V := V)
      (U := U) (ρ := ρ) (p := p) (K n) (x : Lp (V × V × V) p (areaMeasure U ρ)))
    have h₂ := ae_restrict_of_ae_restrict_of_subset (hKmono hmn) (Lp.ext_iff.1
      (show R n x = 0 from hx))
    have h₀ := ae_restrict_of_ae_restrict_of_subset (hKmono hmn)
      (Lp.coeFn_zero V p ((areaMeasure U ρ).restrict (K n)))
    filter_upwards [h₁, h₂, h₀, coeFn_restrictValue (V := V) (U := U) (ρ := ρ) (p := p) (K m)
      (x : Lp (V × V × V) p (areaMeasure U ρ)),
      Lp.coeFn_zero V p ((areaMeasure U ρ).restrict (K m))] with z hz₁ hz₂ hz₀ hz₃ hz₄
    exact (hz₃.trans hz₁.symm).trans ((hz₂.trans hz₀).trans hz₄.symm)
  let f : ℕ →o (Submodule ℝ D.ker)ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual ((R n).ker.comap D.ker.subtype), fun m n hmn ↦
      Submodule.comap_mono (hRmono hmn)⟩
  have : IsArtinian ℝ D.ker := isArtinian_of_fg_of_artinian' (R := ℝ) (M := D.ker)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  have hdisj : Disjoint D.ker (R n).ker := by
    rw [Submodule.disjoint_def]
    intro x hxD hx
    refine eq_zero_of_forall_restrictValue_eq_zero (τ := τ) hρ fun m ↦ ?_
    rcases le_total n m with h | h
    · have h₁ : (⟨x, hxD⟩ : D.ker) ∈ (R n).ker.comap D.ker.subtype := hx
      have h₂ : (R n).ker.comap D.ker.subtype = (R m).ker.comap D.ker.subtype := hn m h
      rw [h₂] at h₁
      exact h₁
    · exact hRmono h hx
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_mul_norm_add_norm_of_disjoint_ker hcl (R n) hdisj
  exact ⟨K n, sep_subset _ _, hτ.isCompact_abs_le n, C, hC, hCb⟩

/-- The estimate of
`TauCeti.ConformalSobolev.IsHeight.exists_norm_le_mul_norm_add_norm_restrictValue` for a first-order
operator, in terms of weak jets. -/
private theorem IsHeight.exists_eLpNorm_le_of_isFredholm [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ) {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : MemLp M ∞ (areaMeasure U ρ))
    (hF : IsFredholm ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL)) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : ℝ × ℝ → V × V × V,
      IsWeakJet hρ.isOpen ρ h → MemLp h p (areaMeasure U ρ) →
        eLpNorm h p (areaMeasure U ρ) ≤ C * (eLpNorm (fun z ↦ M z (h z)) p (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) p ((areaMeasure U ρ).restrict K)) := by
  obtain ⟨K, hKU, hK, C, hC, hCb⟩ := hτ.exists_norm_le_mul_norm_add_norm_restrictValue hρ
    hF.finite_ker hF.isClosed_range
  refine ⟨K, hKU, hK, ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun h hh hhp ↦ ?_⟩
  let x : W1p V U ρ p := ⟨hhp.toLp h, hh.toLp_mem_W1p hρ hτ hpt hhp⟩
  have hx := hhp.coeFn_toLp
  have h₀ := ENNReal.ofReal_le_ofReal (hCb x)
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm,
    ofReal_norm, ofReal_norm] at h₀
  convert h₀ using 2
  · exact (Lp.eNorm_toLp hhp).symm
  · congr 1
    · refine (eLpNorm_congr_ae ?_).trans (Lp.eNorm_def _).symm
      filter_upwards [coeFn_jetOperator hM (hhp.toLp h), hx] with z h₁ h₂
      rw [← h₂]
      exact h₁.symm
    · refine (eLpNorm_congr_ae ?_).trans (Lp.eNorm_def _).symm
      filter_upwards [coeFn_restrictValue (V := V) (U := U) (ρ := ρ) (p := p) K (hhp.toLp h),
        ae_restrict_of_ae hx] with z h₁ h₂
      rw [← h₂]
      exact h₁.symm

end Estimate

/-! ### Pairs of classes of the same function -/

section Pairs

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {a b : ℝ≥0∞}

variable (E a b μ) in
/-- The intersection of `L^a` and `L^b`, as the space of pairs of classes of the same function. -/
private def interLp : Submodule ℝ (Lp E a μ × Lp E b μ) where
  carrier := {x | (x.1 : α → E) =ᵐ[μ] x.2}
  zero_mem' := (Lp.coeFn_zero E a μ).trans (Lp.coeFn_zero E b μ).symm
  add_mem' {x y} hx hy := by
    refine (Lp.coeFn_add x.1 y.1).trans (EventuallyEq.trans ?_ (Lp.coeFn_add x.2 y.2).symm)
    exact hx.add hy
  smul_mem' c x hx := by
    refine (Lp.coeFn_smul c x.1).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c x.2).symm)
    exact hx.const_smul c

private theorem mem_interLp {x : Lp E a μ × Lp E b μ} :
    x ∈ interLp E μ a b ↔ (x.1 : α → E) =ᵐ[μ] x.2 := Iff.rfl

variable (E a b μ) in
/-- The class in `L^a` of a function in `L^a` and `L^b`. -/
private def interLpFst : interLp E μ a b →ₗ[ℝ] Lp E a μ :=
  LinearMap.fst ℝ (Lp E a μ) (Lp E b μ) ∘ₗ (interLp E μ a b).subtype

variable (E a b μ) in
/-- The class in `L^b` of a function in `L^a` and `L^b`. -/
private def interLpSnd : interLp E μ a b →ₗ[ℝ] Lp E b μ :=
  LinearMap.snd ℝ (Lp E a μ) (Lp E b μ) ∘ₗ (interLp E μ a b).subtype

private theorem interLpFst_ae_eq (x : interLp E μ a b) :
    (interLpFst E μ a b x : α → E) =ᵐ[μ] interLpSnd E μ a b x := x.property

omit [NormedSpace ℝ E] in
private theorem exists_ae_eq_simpleFunc (ha : a ≠ ∞) (hb : b ≠ ∞)
    (s : Lp.simpleFunc E a μ) : ∃ y : Lp E b μ, ((s : Lp E a μ) : α → E) =ᵐ[μ] y := by
  have h : MemLp (Lp.simpleFunc.toSimpleFunc s) b μ :=
    (SimpleFunc.memLp_iff hb).2 ((SimpleFunc.memLp_iff ha).1 (Lp.simpleFunc.memLp s))
  exact ⟨h.toLp _, (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm.trans h.coeFn_toLp.symm⟩

private theorem denseRange_fst_interLp [Fact (1 ≤ a)] (ha : a ≠ ∞) (hb : b ≠ ∞) :
    DenseRange (interLpFst E μ a b) := by
  refine (Lp.simpleFunc.dense ha).mono fun s hs ↦ ?_
  obtain ⟨y, hy⟩ := exists_ae_eq_simpleFunc ha hb (⟨s, hs⟩ : Lp.simpleFunc E a μ)
  exact ⟨⟨(s, y), hy⟩, rfl⟩

private theorem denseRange_snd_interLp [Fact (1 ≤ b)] (ha : a ≠ ∞) (hb : b ≠ ∞) :
    DenseRange (interLpSnd E μ a b) := by
  refine (Lp.simpleFunc.dense hb).mono fun s hs ↦ ?_
  obtain ⟨y, hy⟩ := exists_ae_eq_simpleFunc hb ha (⟨s, hs⟩ : Lp.simpleFunc E b μ)
  exact ⟨⟨(y, s), hy.symm⟩, rfl⟩

private theorem injective_fst_interLp :
    Function.Injective (interLpFst E μ a b) :=
  fun x y h ↦ Subtype.ext (Prod.ext h (Lp.ext (((mem_interLp.1 x.property).symm.trans
    (Lp.ext_iff.1 h)).trans (mem_interLp.1 y.property))))

private theorem injective_snd_interLp :
    Function.Injective (interLpSnd E μ a b) :=
  fun x y h ↦ Subtype.ext (Prod.ext (Lp.ext (((mem_interLp.1 x.property).trans
    (Lp.ext_iff.1 h)).trans (mem_interLp.1 y.property).symm)) h)

end Pairs

/-! ### The operator on `W^{1,2}` and on `W^{1,p}` -/

section CauchyRiemann

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V}
  {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- The jets common to `W^{1,2}_0(U, V)` and `W^{1,p}_0(U, V)`, as pairs of classes. -/
private def commonW1p [Fact (1 ≤ p)] : Submodule ℝ (W1p V U ρ 2 × W1p V U ρ p) :=
  (interLp (V × V × V) (areaMeasure U ρ) 2 p).comap
    ((W1p V U ρ 2).subtype.prodMap (W1p V U ρ p).subtype)

variable (V U ρ p) in
/-- The type of the jets common to `W^{1,2}_0(U, V)` and `W^{1,p}_0(U, V)`. It is a definition
rather than a coercion so that its module structure is found without unfolding the pairs. -/
private def CommonW1p [Fact (1 ≤ p)] : Type _ := commonW1p (V := V) (U := U) (ρ := ρ) (p := p)

private instance [Fact (1 ≤ p)] : AddCommGroup (CommonW1p V U ρ p) :=
  inferInstanceAs (AddCommGroup (commonW1p (V := V) (U := U) (ρ := ρ) (p := p)))

private instance [Fact (1 ≤ p)] : Module ℝ (CommonW1p V U ρ p) :=
  inferInstanceAs (Module ℝ (commonW1p (V := V) (U := U) (ρ := ρ) (p := p)))

/-- The class in `W^{1,2}_0(U, V)` of a common jet. -/
private def commonFst [Fact (1 ≤ p)] : CommonW1p V U ρ p →ₗ[ℝ] W1p V U ρ 2 :=
  LinearMap.fst ℝ (W1p V U ρ 2) (W1p V U ρ p) ∘ₗ commonW1p.subtype

/-- The class in `W^{1,p}_0(U, V)` of a common jet. -/
private def commonSnd [Fact (1 ≤ p)] : CommonW1p V U ρ p →ₗ[ℝ] W1p V U ρ p :=
  LinearMap.snd ℝ (W1p V U ρ 2) (W1p V U ρ p) ∘ₗ commonW1p.subtype

omit [FiniteDimensional ℝ V] in
private theorem ae_eq_of_commonW1p [Fact (1 ≤ p)]
    (x : CommonW1p V U ρ p) :
    (commonFst x : Lp (V × V × V) 2 (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      (commonSnd x : Lp (V × V × V) p (areaMeasure U ρ)) := x.property

omit [FiniteDimensional ℝ V] in
private theorem injective_commonFst [Fact (1 ≤ p)] :
    Function.Injective (commonFst (V := V) (U := U) (ρ := ρ) (p := p)) := fun x y h ↦ by
  refine Subtype.ext (Prod.ext h (Subtype.ext (Lp.ext ((ae_eq_of_commonW1p x).symm.trans ?_))))
  rw [h]
  exact ae_eq_of_commonW1p y

omit [FiniteDimensional ℝ V] in
private theorem injective_commonSnd [Fact (1 ≤ p)] :
    Function.Injective (commonSnd (V := V) (U := U) (ρ := ρ) (p := p)) := fun x y h ↦ by
  refine Subtype.ext (Prod.ext (Subtype.ext (Lp.ext ((ae_eq_of_commonW1p x).trans ?_))) h)
  rw [h]
  exact (ae_eq_of_commonW1p y).symm

/-- The first-order operator of an essentially bounded coefficient field on common jets. -/
private def commonOperator [Fact (1 ≤ p)] (hM : MemLp M ∞ (areaMeasure U ρ)) :
    CommonW1p V U ρ p →ₗ[ℝ] interLp V (areaMeasure U ρ) 2 p :=
  LinearMap.restrict
    (((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL : _ →ₗ[ℝ] _).prodMap
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL : _ →ₗ[ℝ] _))
    fun x hx ↦ mem_interLp.2 (by
      have hx' := mem_interLp.1 (Submodule.mem_comap.1 hx)
      filter_upwards [coeFn_jetOperator hM (x.1 : Lp (V × V × V) 2 (areaMeasure U ρ)),
        coeFn_jetOperator hM (x.2 : Lp (V × V × V) p (areaMeasure U ρ)), hx'] with z h₁ h₂ h₃
      exact h₁.trans ((congrArg (M z) h₃).trans h₂.symm))

/-- The a priori estimate gives the closed range on `W^{1,p}`. -/
private theorem IsCauchyRiemannField.isClosed_range (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)] {K : Set (ℝ × ℝ)} (hKU : K ⊆ U) (hK : IsCompact K) {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hE : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isWeight.isOpen ρ h →
      MemLp h 2 (areaMeasure U ρ) → eLpNorm h 2 (areaMeasure U ρ) ≤
        C₂ * (eLpNorm (fun z ↦ M z (h z)) 2 (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) 2 ((areaMeasure U ρ).restrict K))) :
    IsClosed (((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).range :
      Set (Lp V p (areaMeasure U ρ))) := by
  obtain ⟨C, hC, hCb⟩ := hM.exists_eLpNorm_le hρ hτ hC₂ hE hp hpt
  refine W1p.isClosed_range_of_estimate hρ.isWeight hpt hK hKU _ (C := C.toReal) fun ξ ↦ ?_
  set x := toW1p p hρ.isWeight ξ
  have h := hCb _ (isWeakJet_of_mem_W1p hρ.isWeight x) (Lp.memLp _)
  have h₁ : eLpNorm (fun z ↦ M z ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) p
      (areaMeasure U ρ) = ‖(jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL x‖ₑ :=
    (eLpNorm_congr_ae (coeFn_jetOperator hM.memLp _)).symm.trans (Lp.eNorm_def _).symm
  have h₂ : eLpNorm (fun z ↦ ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1) p
      ((areaMeasure U ρ).restrict K) =
        ‖restrictValue V U ρ p K (x : Lp (V × V × V) p (areaMeasure U ρ))‖ₑ :=
    (eLpNorm_congr_ae (coeFn_restrictValue K _)).symm.trans (Lp.eNorm_def _).symm
  rw [h₁, h₂, ← Lp.eNorm_def] at h
  have h₃ := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness), toReal_eNorm,
    toReal_eNorm, toReal_eNorm, Submodule.norm_coe,
    show (x : Lp (V × V × V) p (areaMeasure U ρ)) = jetLp p hρ.isWeight ξ from
      coe_toW1p p hρ.isWeight ξ] at h₃
  exact h₃

/-- A jet in `W^{1,2}` with image in `Lᵖ` is a common jet. -/
private theorem IsCauchyRiemannField.exists_commonFst_eq (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)] (x : W1p V U ρ 2) (y : interLp V (areaMeasure U ρ) 2 p)
    (h : (jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL x =
      interLpFst V (areaMeasure U ρ) 2 p y) : ∃ x₀, commonFst (p := p) x₀ = x := by
  have hx := isWeakJet_of_mem_W1p hρ.isWeight x
  have hg : (fun z ↦ M z ((x : Lp (V × V × V) 2 (areaMeasure U ρ)) z)) =ᵐ[areaMeasure U ρ]
      interLpSnd V (areaMeasure U ρ) 2 p y :=
    ((coeFn_jetOperator hM.memLp _).symm.trans (Lp.ext_iff.1 h)).trans (interLpFst_ae_eq y)
  have hxp := hM.memLp_of_memLp_two hρ hp hpt hx (Lp.memLp _) ((memLp_congr_ae hg).2 (Lp.memLp _))
  exact ⟨⟨(x, ⟨hxp.toLp _, hx.toLp_mem_W1p hρ.isWeight hτ hpt hxp⟩), hxp.coeFn_toLp.symm⟩, rfl⟩

/-- A jet in `W^{1,p}` with image in `L²` is a common jet. -/
private theorem exists_commonSnd_eq (hρ : IsWeight U ρ) (hM : MemLp M ∞ (areaMeasure U ρ))
    (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) [Fact (1 ≤ p)] {K : Set (ℝ × ℝ)} (hKU : K ⊆ U)
    (hK : IsCompact K) {C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ∞)
    (hE : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isOpen ρ h →
      MemLp h 2 (areaMeasure U ρ) → eLpNorm h 2 (areaMeasure U ρ) ≤
        C₂ * (eLpNorm (fun z ↦ M z (h z)) 2 (areaMeasure U ρ) +
          eLpNorm (fun z ↦ (h z).1) 2 ((areaMeasure U ρ).restrict K)))
    (x : W1p V U ρ p) (y : interLp V (areaMeasure U ρ) 2 p)
    (h : (jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL x =
      interLpSnd V (areaMeasure U ρ) 2 p y) : ∃ x₀, commonSnd (p := p) x₀ = x := by
  have hx := isWeakJet_of_mem_W1p hρ x
  have hg : (fun z ↦ M z ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) =ᵐ[areaMeasure U ρ]
      interLpFst V (areaMeasure U ρ) 2 p y :=
    ((coeFn_jetOperator hM _).symm.trans (Lp.ext_iff.1 h)).trans (interLpFst_ae_eq y).symm
  have hx2 := hx.memLp_two_of_memLp hρ hτ hM hC₂ hK hKU hE hp (Lp.memLp _)
    ((memLp_congr_ae hg).2 (Lp.memLp _))
  exact ⟨⟨(⟨hx2.toLp _, hx.toLp_mem_W1p hρ hτ ENNReal.ofNat_ne_top hx2⟩, x), hx2.coeFn_toLp⟩, rfl⟩

/-- **The Fredholm index does not depend on the exponent.** Let `M` be a Cauchy–Riemann field over a
weight `ρ` of bounded geometry with a height function, and `2 ≤ p < ∞`. If the first-order operator
of `M` is Fredholm from `W^{1,2}_0(U, V)` to `L²(U, V)`, for the norms of the metric
`ρ (ds² + dt²)`, then it is Fredholm from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)`, with the same index. -/
theorem IsCauchyRiemannField.isFredholm_and_index_eq (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL)) :
    IsFredholm ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL) ∧
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).index =
        ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).index := by
  have hw := hρ.isWeight
  obtain ⟨K, hKU, hK, C₂, hC₂, hE⟩ :=
    hτ.exists_eLpNorm_le_of_isFredholm ENNReal.ofNat_ne_top hw hM.memLp hF
  have hcl := hM.isClosed_range hρ hτ hp hpt hKU hK hC₂ hE
  exact hF.isFredholm_and_index_eq_of_commonCore (T₀ := commonOperator (p := p) hM.memLp)
    (i₁ := commonFst) (i₂ := commonSnd) (j₁ := interLpFst V (areaMeasure U ρ) 2 p)
    (j₂ := interLpSnd V (areaMeasure U ρ) 2 p) hcl (fun _ ↦ rfl) injective_commonFst
    injective_fst_interLp (denseRange_fst_interLp ENNReal.ofNat_ne_top hpt)
    (hM.exists_commonFst_eq hρ hτ hp hpt) (fun _ ↦ rfl) injective_commonSnd
    injective_snd_interLp (denseRange_snd_interLp ENNReal.ofNat_ne_top hpt)
    (exists_commonSnd_eq hw hM.memLp hτ hp hKU hK hC₂ hE)

end CauchyRiemann

/-! ### Comparison with the conformal realization of `W^{1,2}` -/

section H1

variable [NormedSpace ℝ V]

/-- Multiplication by `√ρ` is an isometry from `L²` for the area measure to `L²` for Lebesgue
measure on `U`. -/
private theorem exists_sqrtWeightEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : IsWeight U ρ) :
    ∃ e : Lp E 2 (areaMeasure U ρ) ≃ₗᵢ[ℝ] Lp E 2 (volume.restrict U),
      ∀ f, e f =ᵐ[volume.restrict U] fun z ↦ √(ρ z) • f z := by
  rw [areaMeasure_def]
  exact ⟨weightL2Isometry ℝ (volume.restrict U) ρ
    ((ae_restrict_mem hρ.isOpen.measurableSet).mono hρ.pos)
    (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet),
    coeFn_weightL2Isometry ℝ (volume.restrict U) ρ _ _⟩

/-- Multiplication by `√ρ` carries the closure of the orthonormal jets onto the closure of the
conformal jets. -/
private theorem map_W1p_two_eq_H1 (hρ : IsWeight U ρ)
    (e : Lp (V × V × V) 2 (areaMeasure U ρ) ≃ₗᵢ[ℝ] Lp (V × V × V) 2 (volume.restrict U))
    (he : ∀ f, e f =ᵐ[volume.restrict U] fun z ↦ √(ρ z) • f z) :
    (W1p V U ρ 2).map (e.toLinearEquiv : _ →ₗ[ℝ] _) = H1 V U ρ := by
  refine SetLike.coe_injective ?_
  rw [Submodule.map_coe, coe_W1p 2 hρ, H1_def, Submodule.topologicalClosure_coe]
  refine (e.toHomeomorph.image_closure _).trans (congrArg _ ?_)
  have h (ξ : testSection V U) : e (jetLp 2 hρ ξ) =ᵐ[volume.restrict U] jet ρ (ξ : ℝ × ℝ → V) := by
    filter_upwards [he (jetLp 2 hρ ξ),
      hρ.volume_restrict_absolutelyContinuous.ae_eq (coeFn_jetLp 2 hρ ξ),
      ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ hz
    rw [h₁, h₂, jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz)]
  ext f
  constructor
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩
    exact mem_jetSubmodule_iff.2 ⟨ξ, ξ.property, h ξ⟩
  · intro hf
    obtain ⟨ξ, hξ, hfξ⟩ := mem_jetSubmodule_iff.1 hf
    exact ⟨_, ⟨⟨ξ, hξ⟩, rfl⟩, Lp.ext ((h ⟨ξ, hξ⟩).trans hfξ.symm)⟩

/-- **The two realizations of the operator on `W^{1,2}`.** A first-order operator with an
essentially bounded coefficient field is Fredholm on the closure `TauCeti.ConformalSobolev.H1` of
the conformal jets if and only if it is on the closure `TauCeti.ConformalSobolev.W1p` of the
orthonormal jets, and the two operators have the same index. -/
theorem isFredholm_jetOperator_W1p_two_iff_H1 (hρ : IsWeight U ρ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] V} (hM : MemLp M ∞ (areaMeasure U ρ)) :
    (IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL) ↔
      IsFredholm ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL)) ∧
    ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).index =
      ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).index := by
  have hM' : MemLp M ∞ (volume.restrict U) :=
    MeasureTheory.MemLp.mono_ac_top hM hρ.volume_restrict_absolutelyContinuous
  obtain ⟨e, he⟩ := exists_sqrtWeightEquiv (V × V × V) hρ
  obtain ⟨e', he'⟩ := exists_sqrtWeightEquiv V hρ
  let Φ : W1p V U ρ 2 ≃ₗᵢ[ℝ] H1 V U ρ :=
    (e.submoduleMap (W1p V U ρ 2)).trans (LinearIsometryEquiv.ofEq _ _ (map_W1p_two_eq_H1 hρ e he))
  have h : (e'.toContinuousLinearEquiv : _ →L[ℝ] _).comp
      ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL) =
        ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).comp
          (Φ.toContinuousLinearEquiv : W1p V U ρ 2 →L[ℝ] H1 V U ρ) := by
    refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
    filter_upwards [he' (jetOperator 2 (areaMeasure U ρ) M
        (x : Lp (V × V × V) 2 (areaMeasure U ρ))),
      hρ.volume_restrict_absolutelyContinuous.ae_eq (coeFn_jetOperator hM
        (x : Lp (V × V × V) 2 (areaMeasure U ρ))),
      coeFn_jetOperator hM' (e (x : Lp (V × V × V) 2 (areaMeasure U ρ))),
      he (x : Lp (V × V × V) 2 (areaMeasure U ρ))] with z h₁ h₂ h₃ h₄
    refine h₁.trans (Eq.trans ?_ h₃.symm)
    rw [h₂, h₄, map_smul]
  refine ⟨isFredholm_iff_of_comp_eq _ _ h, ?_⟩
  have hi := congrArg ContinuousLinearMap.index h
  rwa [index_equiv_comp, index_comp_equiv] at hi

end H1

/-- **The Fredholm index does not depend on the exponent**, from the conformal realization of
`W^{1,2}`. Let `M` be a Cauchy–Riemann field over a weight `ρ` of bounded geometry with a height
function, and `2 ≤ p < ∞`. If the first-order operator of `M` is Fredholm on the closure
`TauCeti.ConformalSobolev.H1` of the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` in `L²(U)`, then it is
Fredholm from `W^{1,p}_0(U, V)` to `Lᵖ(U, V)`, for the norms of the metric `ρ (ds² + dt²)`, with the
same index. -/
theorem IsCauchyRiemannField.isFredholm_and_index_eq_of_H1 [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : IsCauchyRiemannField U ρ J M) (hρ : HasBoundedGeometry U ρ) (hτ : IsHeight U ρ τ)
    (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : IsFredholm ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL)) :
    IsFredholm ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL) ∧
      ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).index =
        ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).index := by
  obtain ⟨h, hi⟩ := isFredholm_jetOperator_W1p_two_iff_H1 hρ.isWeight hM.memLp
  obtain ⟨h₁, h₂⟩ := hM.isFredholm_and_index_eq hρ hτ hp hpt (h.2 hF)
  exact ⟨h₁, h₂.trans hi⟩

end TauCeti.ConformalSobolev

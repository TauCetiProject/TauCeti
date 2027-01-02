/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.CommonRestriction
import TauCeti.Analysis.Sobolev.Cylinder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.JetOperator.Couple
import TauCeti.Analysis.Sobolev.Strip.LowerExponent

/-!
# The kernel and cokernel of an elliptic operator on the cylinder do not depend on the exponent

Let `V` be a finite-dimensional real normed space and let `M` be an essentially bounded coefficient
field on jets. For every exponent `p` it defines a first-order operator
`D_M : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, W)`, the operator `TauCeti.jetOperator p` restricted to
`TauCeti.CylinderSobolev.W1p V p`. This file compares these operators at two exponents
`1 ≤ p ≤ q < ∞` with `1 / p ≤ 1 / q + 1 / 2`; the last condition holds for all `p ≥ 2`.

The comparison needs a second field `G` with the principal part of `M`, that is, with
`M z (0, a, b) = G z (0, a, b)`, whose operator is an isomorphism from `W^{1,p}` onto `Lᵖ` and
surjective from `W^{1,q}` onto `L^q`; such a field is essentially bounded
(`TauCeti.memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite`). It plays the role of an elliptic
estimate for `D_M`. Its use is that `D_M - D_G` has order zero.

* **Raising the exponent** (`TauCeti.CylinderSobolev.exists_mem_W1p_ae_eq_of_isInvertible`). If
  `x ∈ W^{1,p}` and `D_M x ∈ L^q`, then `x ∈ W^{1,q}`: by the Sobolev embedding
  (`TauCeti.CylinderSobolev.exists_eLpNorm_valueL_le`) `x` is in `L^q`, so `D_G x` is in `L^q`, and
  `x` is the solution in `W^{1,q}` of the equation with this right-hand side.
* **Lowering the exponent.** If `D_M` is strict with finite-dimensional kernel at `p`, for instance
  Fredholm, `x ∈ W^{1,q}` and `D_M x ∈ Lᵖ`, then `x ∈ W^{1,p}`
  (`TauCeti.StripSobolev.exists_mem_jetClosure_ae_eq_of_isStrictMap`).

So both inclusions of `W^{1,p} ∩ W^{1,q}`, the intersection of the restriction
`TauCeti.CompatibleCouple.restrict` of the Lebesgue couple to these subspaces, have the regularity
property of `LinearMap.kerEquivOfRegularity` and
`ContinuousLinearMap.IsFredholm.cokerEquivOfRegularity`. Since
`Lᵖ ∩ L^q`, the intersection of the Lebesgue couple `TauCeti.CompatibleCouple.lebesgue`, is dense
in `Lᵖ` and in `L^q` (`TauCeti.CompatibleCouple.isRegular_lebesgue`), the kernels and the cokernels
of `D_M` on `W^{1,p}` and on `W^{1,q}` are those of `D_M` on `W^{1,p} ∩ W^{1,q}`:

* `TauCeti.CylinderSobolev.exists_ker_jetOperator_linearEquiv`: the two kernels consist of the same
  sections;
* `TauCeti.CylinderSobolev.exists_coker_jetOperator_linearEquiv`: the classes in `Lᵖ` and in `L^q`
  of a function in `Lᵖ ∩ L^q` correspond under an isomorphism of the cokernels, when `D_M` is
  Fredholm at `p` and has closed range at `q`;
* `TauCeti.CylinderSobolev.finrank_ker_jetOperator_eq_of_isInvertible`,
  `TauCeti.CylinderSobolev.surjective_jetOperator_iff_of_isInvertible` and
  `TauCeti.CylinderSobolev.index_jetOperator_eq_of_isInvertible`: the dimension of the kernel,
  surjectivity and the Fredholm index do not depend on the exponent.

If `D_M`, extended by a normed space of parameters `Λ`, is onto at `p` and has closed range at `q`,
it is onto at `q` (`TauCeti.CylinderSobolev.surjective_coprod_jetOperator_of_isInvertible`). The
closed range at `q` holds for instance when `Λ` is finite-dimensional and `D_M` itself has closed
range at `q`.

## References

* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann.
  Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open CompatibleCouple (mem_lebesgue_restrict_inter_iff)

open StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {M G : ℝ × ℝ → V × V × V →L[ℝ] W}

/-! ### Raising the exponent -/

/-- **Raising the exponent.** Let `1 ≤ p ≤ q < ∞` with `1 / p ≤ 1 / q + 1 / 2`, let `M` be an
essentially bounded coefficient field, and let `G` be a coefficient field with the same principal
part whose operator is an isomorphism from `W^{1,p}` onto `Lᵖ` and surjective from `W^{1,q}` onto
`L^q`. If
`x ∈ W^{1,p}(ℝ × S¹, V)` and the operator of `M` maps `x` into `L^q`, then
`x ∈ W^{1,q}(ℝ × S¹, V)`. -/
theorem exists_mem_W1p_ae_eq_of_isInvertible (hle : p ≤ q) (hq : q ≠ ∞)
    (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) (hM : MemLp M ∞ stripMeasure)
    (hGp : ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL).IsInvertible)
    (hGq : Function.Surjective ((jetOperator q stripMeasure G).comp (W1p V q).subtypeL))
    (hMG : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = G z (0, a, b))
    (x : W1p V p) (hx : MemLp (jetOperator p stripMeasure M
      (x : Lp (V × V × V) p stripMeasure)) q stripMeasure) :
    ∃ y : W1p V q, (y : Lp (V × V × V) q stripMeasure) =ᵐ[stripMeasure]
      (x : Lp (V × V × V) p stripMeasure) := by
  have hG : MemLp G ∞ stripMeasure :=
    memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite hGp.self_comp_inverse
  -- The value of `x` lies in `L^q` by the Sobolev embedding, and so does `D_G x`.
  obtain ⟨C, hC⟩ := exists_eLpNorm_valueL_le (V := V) hle hq hpq
  have hv : MemLp (valueL p x) q stripMeasure :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((hC x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))
  have hinl : MemLp (fun z ↦ (valueL p x z, (0 : V × V))) q stripMeasure :=
    (ContinuousLinearMap.inl ℝ V (V × V)).comp_memLp' hv
  have hGx : MemLp (jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure)) q
      stripMeasure := by
    refine (hx.add ((Lp.memLp (jetOperator q stripMeasure (G - M) (hinl.toLp _))))).ae_eq ?_
    filter_upwards [coeFn_jetOperator hM (x : Lp (V × V × V) p stripMeasure),
      coeFn_jetOperator hG (x : Lp (V × V × V) p stripMeasure),
      coeFn_jetOperator (hG.sub hM) (hinl.toLp _), hinl.coeFn_toLp, coeFn_valueL x, hMG]
      with z h₁ h₂ h₃ h₄ h₅ h₆
    have h (L : V × V × V →L[ℝ] W) (v : V × V × V) : L v = L (v.1, 0) + L (0, v.2.1, v.2.2) := by
      rw [← map_add]; simp
    rw [Pi.add_apply, h₁, h₂, h₃, h₄, h₅, Pi.sub_apply, sub_apply, h (M z) (_ : V × V × V),
      h (G z) ((x : Lp (V × V × V) p stripMeasure) z), h₆]
    abel
  -- Solve `D_G y = D_G x` in `W^{1,q}`; by the regularity of `D_G`, `y` lies in `W^{1,p}`.
  obtain ⟨y, hy⟩ := hGq (hGx.toLp _)
  have hy' : (jetOperator q stripMeasure G (y : Lp (V × V × V) q stripMeasure)) =ᵐ[stripMeasure]
      jetOperator p stripMeasure G (x : Lp (V × V × V) p stripMeasure) :=
    (Filter.EventuallyEq.of_eq (congrArg (⇑) hy)).trans hGx.coeFn_toLp
  have := hGp.isFredholm.finite_ker
  obtain ⟨y', hyy'⟩ := exists_mem_jetClosure_ae_eq_of_isStrictMap hle
    (ne_top_of_le_ne_top hq hle) hG hGp.isFredholm.isStrictMap y ((Lp.memLp _).ae_eq hy'.symm)
  have hxy : y' = x := hGp.injective (Lp.ext (by
    refine EventuallyEq.trans ?_ hy'
    exact jetOperator_ae_eq_of_ae_eq G hyy'))
  exact ⟨y, hyy'.symm.trans (by rw [hxy])⟩

/-! ### Comparison of the operators at two exponents -/

section Common

variable (hle : p ≤ q) (hq : q ≠ ∞) (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) (hM : MemLp M ∞ stripMeasure)
  (hGp : ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL).IsInvertible)
  (hGq : Function.Surjective ((jetOperator q stripMeasure G).comp (W1p V q).subtypeL))
  (hMG : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = G z (0, a, b))
  (hMs : IsStrictMap ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL))
  (hMk : FiniteDimensional ℝ ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).ker)
  (hMp : ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).IsFredholm)
  (hMq : IsClosed (((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).range :
    Set (Lp W q stripMeasure)))

include hle hq hpq hM hGp hGq hMG in
/-- The regularity property of the inclusion of `W^{1,p} ∩ W^{1,q}` in `W^{1,p}`: this is
raising the exponent. -/
private theorem exists_interFst_eq (x : W1p V p)
    (y : (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (hxy : ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap x =
      (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst y) :
    ∃ x', ((CompatibleCouple.lebesgue ℝ (V × V × V) stripMeasure p q).restrict
      (W1p V p) (W1p V q)).interFst x' = x := by
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hxy
  obtain ⟨x', hx'⟩ := exists_mem_W1p_ae_eq_of_isInvertible hle hq hpq hM hGp hGq hMG x
    ((CompatibleCouple.mem_range_lebesgue_interFst_iff (𝕜 := ℝ)).1 ⟨y, hxy.symm⟩)
  exact ⟨⟨(x, x'), mem_lebesgue_restrict_inter_iff.2 hx'.symm⟩, CompatibleCouple.interFst_apply _ _⟩

omit [FiniteDimensional ℝ V] in
include hle hq hM hMs hMk in
/-- The regularity property of the inclusion of `W^{1,p} ∩ W^{1,q}` in `W^{1,q}`: this is
lowering the exponent. -/
private theorem exists_interSnd_eq (x : W1p V q)
    (y : (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (hxy : ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap x =
      (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd y) :
    ∃ x', ((CompatibleCouple.lebesgue ℝ (V × V × V) stripMeasure p q).restrict
      (W1p V p) (W1p V q)).interSnd x' = x := by
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hxy
  obtain ⟨x', hx'⟩ := exists_mem_jetClosure_ae_eq_of_isStrictMap hle (ne_top_of_le_ne_top hq hle)
    hM hMs x ((CompatibleCouple.mem_range_lebesgue_interSnd_iff (𝕜 := ℝ)).1 ⟨y, hxy.symm⟩)
  exact ⟨⟨(x', x), mem_lebesgue_restrict_inter_iff.2 hx'⟩, CompatibleCouple.interSnd_apply _ _⟩

include hle hq hpq hM hGp hGq hMG hMs hMk in
/-- **The kernel does not depend on the exponent.** Let `1 ≤ p ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / 2`, let `M` be an essentially bounded coefficient field, and let `G` be a
coefficient field with the same principal part whose operator is an isomorphism from `W^{1,p}` onto
`Lᵖ` and surjective from `W^{1,q}` onto `L^q`. If the operator of `M` on `W^{1,p}` is strict
(`Topology.IsStrictMap`) with finite-dimensional kernel, for instance Fredholm, then its kernels on
`W^{1,p}` and on `W^{1,q}` consist of the same sections: there is a linear equivalence between them
under which corresponding elements agree almost everywhere. -/
theorem exists_ker_jetOperator_linearEquiv :
    ∃ e : ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).ker ≃ₗ[ℝ]
        ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).ker,
      ∀ x, (((e x : W1p V q) : Lp (V × V × V) q stripMeasure)) =ᵐ[stripMeasure]
        ((x : W1p V p) : Lp (V × V × V) p stripMeasure) := by
  let D := (CompatibleCouple.lebesgue ℝ (V × V × V) stripMeasure p q).restrict (W1p V p) (W1p V q)
  let e₁ := LinearMap.kerEquivOfRegularity (R := ℝ) (M := W1p V p)
    (M' := D.inter) (N := Lp W p stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := D.interFst.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst.toLinearMap)
    (f := ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap)
    (f' := (jetOperatorInter (W1p V p) (W1p V q) M).toLinearMap)
    (jetOperator_comp_subtypeL_interFst M)
    (CompatibleCouple.interFst_injective _) (CompatibleCouple.interFst_injective _)
    (exists_interFst_eq hle hq hpq hM hGp hGq hMG)
  let e₂ := LinearMap.kerEquivOfRegularity (R := ℝ) (M := W1p V q)
    (M' := D.inter) (N := Lp W q stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := D.interSnd.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd.toLinearMap)
    (f := ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap)
    (f' := (jetOperatorInter (W1p V p) (W1p V q) M).toLinearMap)
    (jetOperator_comp_subtypeL_interSnd M)
    (CompatibleCouple.interSnd_injective _) (CompatibleCouple.interSnd_injective _)
    (exists_interSnd_eq hle hq hM hMs hMk)
  refine ⟨e₁.symm.trans e₂, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := e₁.surjective x
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.coe_kerEquivOfRegularity_apply, LinearMap.coe_kerEquivOfRegularity_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, CompatibleCouple.interFst_apply,
    CompatibleCouple.interSnd_apply]
  exact (mem_lebesgue_restrict_inter_iff.1 (y : D.inter).property).symm

include hle hq hpq hM hGp hGq hMG hMp hMq in
/-- **The cokernel does not depend on the exponent.** Let `1 ≤ p ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / 2`, let `M` be an essentially bounded coefficient field, and let `G` be a
coefficient field with the same principal part whose operator is an isomorphism from `W^{1,p}` onto
`Lᵖ` and surjective from `W^{1,q}` onto `L^q`. If the operator of `M` is Fredholm on `W^{1,p}` and
has closed range in `L^q`, there is a linear equivalence between its cokernels in `Lᵖ` and in
`L^q` under which the classes of a function in `Lᵖ ∩ L^q` correspond. -/
theorem exists_coker_jetOperator_linearEquiv :
    ∃ e : (Lp W p stripMeasure ⧸ ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).range)
        ≃ₗ[ℝ] Lp W q stripMeasure ⧸ ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).range,
      ∀ (f : Lp W p stripMeasure) (g : Lp W q stripMeasure), f =ᵐ[stripMeasure] g →
        e (Submodule.Quotient.mk f) = Submodule.Quotient.mk g := by
  have hd := CompatibleCouple.isRegular_lebesgue (𝕜 := ℝ) (E := W) (μ := stripMeasure)
    (ne_top_of_le_ne_top hq hle) hq
  -- Both cokernels are that of the operator on `W^{1,p} ∩ W^{1,q}`.
  let e := hMp.cokerEquivOfRegularity hMq
    (T₀ := (jetOperatorInter (W1p V p) (W1p V q) M).toLinearMap)
    (jetOperator_comp_subtypeL_interFst M) (CompatibleCouple.interFst_injective _)
    hd.denseRange_interFst (exists_interFst_eq hle hq hpq hM hGp hGq hMG)
    (jetOperator_comp_subtypeL_interSnd M) (CompatibleCouple.interSnd_injective _)
    hd.denseRange_interSnd (exists_interSnd_eq hle hq hM hMp.isStrictMap hMp.finite_ker)
  refine ⟨e, fun f g hfg ↦ ?_⟩
  let y : (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter :=
    ⟨(f, g), CompatibleCouple.mem_lebesgue_inter_iff.2 hfg⟩
  have hy : e (Submodule.Quotient.mk
      ((CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst.toLinearMap y)) =
        Submodule.Quotient.mk
          ((CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd.toLinearMap y) :=
    hMp.cokerEquivOfRegularity_mk hMq _ _ _ _ _ _ _ _ y
  rwa [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, CompatibleCouple.interFst_apply,
    CompatibleCouple.interSnd_apply] at hy

include hle hq hpq hM hGp hGq hMG hMs hMk in
/-- **The dimension of the kernel does not depend on the exponent**, under the hypotheses of
`TauCeti.CylinderSobolev.exists_ker_jetOperator_linearEquiv`. -/
theorem finrank_ker_jetOperator_eq_of_isInvertible :
    finrank ℝ ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).ker =
      finrank ℝ ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).ker :=
  (exists_ker_jetOperator_linearEquiv hle hq hpq hM hGp hGq hMG hMs hMk).choose.finrank_eq

include hle hq hpq hM hGp hGq hMG hMp hMq in
/-- **Surjectivity does not depend on the exponent**, under the hypotheses of
`TauCeti.CylinderSobolev.exists_coker_jetOperator_linearEquiv`. -/
theorem surjective_jetOperator_iff_of_isInvertible :
    Function.Surjective ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL) ↔
      Function.Surjective ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL) := by
  obtain ⟨e, -⟩ := exists_coker_jetOperator_linearEquiv hle hq hpq hM hGp hGq hMG hMp hMq
  have h := e.toEquiv.subsingleton_congr
  rwa [Submodule.Quotient.subsingleton_iff, Submodule.Quotient.subsingleton_iff,
    LinearMap.range_eq_top, LinearMap.range_eq_top] at h

include hle hq hpq hM hGp hGq hMG hMp hMq in
/-- **The Fredholm index does not depend on the exponent**, under the hypotheses of
`TauCeti.CylinderSobolev.exists_coker_jetOperator_linearEquiv`. -/
theorem index_jetOperator_eq_of_isInvertible :
    ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).index =
      ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).index := by
  rw [ContinuousLinearMap.index_def, ContinuousLinearMap.index_def,
    LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    finrank_ker_jetOperator_eq_of_isInvertible hle hq hpq hM hGp hGq hMG hMp.isStrictMap
      hMp.finite_ker,
    (exists_coker_jetOperator_linearEquiv hle hq hpq hM hGp hGq hMG hMp hMq).choose.finrank_eq]

end Common

/-- **Surjectivity of an extended operator passes to larger exponents.** Let `1 ≤ p ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / 2`, let `M` be an essentially bounded coefficient field, and let `G` be a
coefficient field with the same principal part whose operator is an isomorphism from `W^{1,p}` onto
`Lᵖ` and surjective from `W^{1,q}` onto `L^q`. Let `S_p : Λ → Lᵖ` and `S_q : Λ → L^q` be given by
the same functions. If `(μ, x) ↦ S_p μ + D_M x` is onto on `Λ × W^{1,p}`, and the range of
`(μ, x) ↦ S_q μ + D_M x` on `Λ × W^{1,q}` is closed, the latter is onto too. -/
theorem surjective_coprod_jetOperator_of_isInvertible {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (hle : p ≤ q) (hq : q ≠ ∞) (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹)
    (hM : MemLp M ∞ stripMeasure)
    (hGp : ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL).IsInvertible)
    (hGq : Function.Surjective ((jetOperator q stripMeasure G).comp (W1p V q).subtypeL))
    (hMG : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = G z (0, a, b))
    {Sp : Λ →L[ℝ] Lp W p stripMeasure} {Sq : Λ →L[ℝ] Lp W q stripMeasure}
    (hS : ∀ μ, Sp μ =ᵐ[stripMeasure] Sq μ)
    (hsurj : Function.Surjective
      (Sp.coprod ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL)))
    (hcl : IsClosed (range (Sq.coprod ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL)))) :
    Function.Surjective (Sq.coprod ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL)) := by
  have hd := (CompatibleCouple.isRegular_lebesgue (𝕜 := ℝ) (E := W) (μ := stripMeasure)
    (ne_top_of_le_ne_top hq hle) hq).denseRange_interSnd
  -- It is enough to solve the equation for right-hand sides in `Lᵖ ∩ L^q`.
  refine range_eq_univ.1 (hcl.closure_eq ▸ (hd.mono ?_).closure_eq)
  rintro _ ⟨y, rfl⟩
  have hy := CompatibleCouple.mem_lebesgue_inter_iff.1 y.property
  obtain ⟨⟨μ, x⟩, hx⟩ := hsurj y.val.1
  rw [ContinuousLinearMap.coprod_apply, ← eq_sub_iff_add_eq'] at hx
  have hx' : jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      (y.val.2 - Sq μ : Lp W q stripMeasure) := by
    refine (Filter.EventuallyEq.of_eq (congrArg (⇑) hx)).trans ?_
    filter_upwards [Lp.coeFn_sub y.val.1 (Sp μ), Lp.coeFn_sub y.val.2 (Sq μ), hy, hS μ]
      with z h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄]
  obtain ⟨x', hxx'⟩ := exists_mem_W1p_ae_eq_of_isInvertible hle hq hpq hM hGp hGq hMG x
    ((Lp.memLp _).ae_eq hx'.symm)
  refine ⟨(μ, x'), ?_⟩
  rw [ContinuousLinearMap.coprod_apply, ← eq_sub_iff_add_eq', CompatibleCouple.interSnd_apply]
  exact Lp.ext ((jetOperator_ae_eq_of_ae_eq M hxx').trans hx')

end TauCeti.CylinderSobolev

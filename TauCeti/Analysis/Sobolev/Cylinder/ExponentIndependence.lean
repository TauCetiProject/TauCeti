/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Strip.LowerExponent
import TauCeti.Analysis.Normed.Interpolation.Lebesgue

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
* **Lowering the exponent.** If `D_M` is Fredholm at `p`, `x ∈ W^{1,q}` and `D_M x ∈ Lᵖ`, then
  `x ∈ W^{1,p}` (`TauCeti.StripSobolev.exists_mem_jetClosure_ae_eq_of_isFredholm`).

So both inclusions of `W^{1,p} ∩ W^{1,q}` have the regularity property of
`LinearMap.kerEquivOfRegularity` and `LinearMap.cokerEquivOfRegularity`. Since `Lᵖ ∩ L^q`, the
intersection of the Lebesgue couple `TauCeti.CompatibleCouple.lebesgue`, is dense in `Lᵖ` and in
`L^q` (`TauCeti.CompatibleCouple.isRegular_lebesgue`), the kernels and the cokernels of `D_M` on
`W^{1,p}` and on `W^{1,q}` are those of `D_M` on `W^{1,p} ∩ W^{1,q}`:

* `TauCeti.CylinderSobolev.exists_ker_jetOperator_linearEquiv`: the two kernels consist of the same
  sections;
* `TauCeti.CylinderSobolev.exists_coker_jetOperator_linearEquiv`: the classes in `Lᵖ` and in `L^q`
  of a function in `Lᵖ ∩ L^q` correspond under an isomorphism of the cokernels;
* `TauCeti.CylinderSobolev.finrank_ker_jetOperator_eq_of_isInvertible`,
  `TauCeti.CylinderSobolev.surjective_jetOperator_iff_of_isInvertible` and
  `TauCeti.CylinderSobolev.index_jetOperator_eq_of_isInvertible`: the dimension of the kernel,
  surjectivity and the Fredholm index do not depend on the exponent.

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
  obtain ⟨y', hyy'⟩ := exists_mem_jetClosure_ae_eq_of_isFredholm hle
    (ne_top_of_le_ne_top hq hle) hG hGp.isFredholm y ((Lp.memLp _).ae_eq hy'.symm)
  have hxy : y' = x := hGp.injective (Lp.ext (by
    refine EventuallyEq.trans ?_ hy'
    exact jetOperator_ae_eq_of_ae_eq G hyy'))
  exact ⟨y, hyy'.symm.trans (by rw [hxy])⟩

/-! ### Comparison of the operators at two exponents -/

section Common

variable (V p q) in
/-- The couple `(W^{1,p}, W^{1,q})`, both embedded in `L¹ + L^∞` through their jets. Its
intersection consists of the pairs of an element of `W^{1,p}` and an element of `W^{1,q}` with the
same jet, that is, `W^{1,p} ∩ W^{1,q}`. -/
private def w1pCouple :
    CompatibleCouple ℝ (W1p V p) (W1p V q) (L1AddLinfty ℝ (V × V × V) stripMeasure) where
  embed₀ := L1AddLinfty.ofLp.comp (W1p V p).subtypeL
  embed₁ := L1AddLinfty.ofLp.comp (W1p V q).subtypeL
  embed₀_injective := L1AddLinfty.ofLp_injective.comp Subtype.val_injective
  embed₁_injective := L1AddLinfty.ofLp_injective.comp Subtype.val_injective

omit [FiniteDimensional ℝ V] in
private theorem mem_w1pCouple_inter_iff {x : W1p V p × W1p V q} :
    x ∈ (w1pCouple V p q).inter ↔ (x.1 : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      (x.2 : Lp (V × V × V) q stripMeasure) :=
  (CompatibleCouple.mem_inter_iff _).trans L1AddLinfty.ofLp_eq_ofLp_iff

variable (p q M) in
/-- The operator of `M` on `W^{1,p} ∩ W^{1,q}`, with values in `Lᵖ ∩ L^q`. -/
private def commonOperator :
    (w1pCouple V p q).inter →ₗ[ℝ] (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter :=
  (((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap.prodMap
    ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap).restrict
      fun _ hx ↦ CompatibleCouple.mem_lebesgue_inter_iff.2
        (jetOperator_ae_eq_of_ae_eq M (mem_w1pCouple_inter_iff.1 hx))

omit [FiniteDimensional ℝ V] in
private theorem coe_commonOperator_apply (x : (w1pCouple V p q).inter) :
    (commonOperator p q M x : Lp W p stripMeasure × Lp W q stripMeasure) =
      (jetOperator p stripMeasure M (x.val.1 : Lp (V × V × V) p stripMeasure),
        jetOperator q stripMeasure M (x.val.2 : Lp (V × V × V) q stripMeasure)) := rfl

variable (hle : p ≤ q) (hq : q ≠ ∞) (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) (hM : MemLp M ∞ stripMeasure)
  (hGp : ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL).IsInvertible)
  (hGq : Function.Surjective ((jetOperator q stripMeasure G).comp (W1p V q).subtypeL))
  (hMG : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = G z (0, a, b))
  (hMp : ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).IsFredholm)
  (hMq : ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).IsFredholm)

omit [FiniteDimensional ℝ V] in
/-- The operator on `W^{1,p} ∩ W^{1,q}` is the restriction of the one on `W^{1,p}`. -/
private theorem comm_fst (x : (w1pCouple V p q).inter) :
    ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap
        ((w1pCouple V p q).interFst x) =
      (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst (commonOperator p q M x) := by
  rw [CompatibleCouple.interFst_apply, CompatibleCouple.interFst_apply, coe_commonOperator_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

omit [FiniteDimensional ℝ V] in
/-- The operator on `W^{1,p} ∩ W^{1,q}` is the restriction of the one on `W^{1,q}`. -/
private theorem comm_snd (x : (w1pCouple V p q).inter) :
    ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap
        ((w1pCouple V p q).interSnd x) =
      (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd (commonOperator p q M x) := by
  rw [CompatibleCouple.interSnd_apply, CompatibleCouple.interSnd_apply, coe_commonOperator_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

include hle hq hpq hM hGp hGq hMG in
/-- The regularity property of the inclusion of `W^{1,p} ∩ W^{1,q}` in `W^{1,p}`: this is
raising the exponent. -/
private theorem exists_interFst_eq (x : W1p V p)
    (y : (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (hxy : ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap x =
      (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst y) :
    ∃ x' : (w1pCouple V p q).inter, (w1pCouple V p q).interFst x' = x := by
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    CompatibleCouple.interFst_apply] at hxy
  have hy := CompatibleCouple.mem_lebesgue_inter_iff.1 y.property
  rw [← hxy] at hy
  obtain ⟨x', hx'⟩ := exists_mem_W1p_ae_eq_of_isInvertible hle hq hpq hM hGp hGq hMG x
    ((Lp.memLp y.val.2).ae_eq hy.symm)
  exact ⟨⟨(x, x'), mem_w1pCouple_inter_iff.2 hx'.symm⟩, CompatibleCouple.interFst_apply _ _⟩

omit [FiniteDimensional ℝ V] in
include hle hq hM hMp in
/-- The regularity property of the inclusion of `W^{1,p} ∩ W^{1,q}` in `W^{1,q}`: this is
lowering the exponent. -/
private theorem exists_interSnd_eq (x : W1p V q)
    (y : (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (hxy : ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap x =
      (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd y) :
    ∃ x' : (w1pCouple V p q).inter, (w1pCouple V p q).interSnd x' = x := by
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    CompatibleCouple.interSnd_apply] at hxy
  have hy := CompatibleCouple.mem_lebesgue_inter_iff.1 y.property
  rw [← hxy] at hy
  obtain ⟨x', hx'⟩ := exists_mem_jetClosure_ae_eq_of_isFredholm hle (ne_top_of_le_ne_top hq hle)
    hM hMp x ((Lp.memLp y.val.1).ae_eq hy)
  exact ⟨⟨(x', x), mem_w1pCouple_inter_iff.2 hx'⟩, CompatibleCouple.interSnd_apply _ _⟩

include hle hq hpq hM hGp hGq hMG hMp in
/-- **The kernel does not depend on the exponent.** Let `1 ≤ p ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / 2`, let `M` be an essentially bounded coefficient field, and let `G` be a
coefficient field with the same principal part whose operator is an isomorphism from `W^{1,p}` onto
`Lᵖ` and surjective from `W^{1,q}` onto `L^q`. If the
operator of `M` is Fredholm on `W^{1,p}`, then its kernels on `W^{1,p}` and on `W^{1,q}` consist of
the same sections: there is a linear equivalence between them under which corresponding elements
agree almost everywhere. -/
theorem exists_ker_jetOperator_linearEquiv :
    ∃ e : ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).ker ≃ₗ[ℝ]
        ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).ker,
      ∀ x, (((e x : W1p V q) : Lp (V × V × V) q stripMeasure)) =ᵐ[stripMeasure]
        ((x : W1p V p) : Lp (V × V × V) p stripMeasure) := by
  let e₁ := LinearMap.kerEquivOfRegularity (R := ℝ) (M := W1p V p)
    (M' := (w1pCouple V p q).inter) (N := Lp W p stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := (w1pCouple V p q).interFst.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst.toLinearMap)
    (f := ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap)
    (f' := commonOperator p q M) (comm_fst (M := M))
    (CompatibleCouple.interFst_injective _) (CompatibleCouple.interFst_injective _)
    (exists_interFst_eq hle hq hpq hM hGp hGq hMG)
  let e₂ := LinearMap.kerEquivOfRegularity (R := ℝ) (M := W1p V q)
    (M' := (w1pCouple V p q).inter) (N := Lp W q stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := (w1pCouple V p q).interSnd.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd.toLinearMap)
    (f := ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap)
    (f' := commonOperator p q M) (comm_snd (M := M))
    (CompatibleCouple.interSnd_injective _) (CompatibleCouple.interSnd_injective _)
    (exists_interSnd_eq hle hq hM hMp)
  refine ⟨e₁.symm.trans e₂, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := e₁.surjective x
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.coe_kerEquivOfRegularity_apply, LinearMap.coe_kerEquivOfRegularity_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, CompatibleCouple.interFst_apply,
    CompatibleCouple.interSnd_apply]
  exact (mem_w1pCouple_inter_iff.1 (y : (w1pCouple V p q).inter).property).symm

include hle hq hpq hM hGp hGq hMG hMp hMq in
/-- **The cokernel does not depend on the exponent.** Let `1 ≤ p ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / 2`, let `M` be an essentially bounded coefficient field, and let `G` be a
coefficient field with the same principal part whose operator is an isomorphism from `W^{1,p}` onto
`Lᵖ` and surjective from `W^{1,q}` onto `L^q`. If the
operator of `M` is Fredholm at both exponents, there is a linear equivalence between its cokernels
in `Lᵖ` and in `L^q` under which the classes of a function in `Lᵖ ∩ L^q` correspond. -/
theorem exists_coker_jetOperator_linearEquiv :
    ∃ e : (Lp W p stripMeasure ⧸ ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).range)
        ≃ₗ[ℝ] Lp W q stripMeasure ⧸ ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).range,
      ∀ (f : Lp W p stripMeasure) (g : Lp W q stripMeasure), f =ᵐ[stripMeasure] g →
        e (Submodule.Quotient.mk f) = Submodule.Quotient.mk g := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hle
  let e₁ := LinearMap.cokerEquivOfRegularity (R := ℝ) (M := W1p V p)
    (M' := (w1pCouple V p q).inter) (N := Lp W p stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := (w1pCouple V p q).interFst.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst.toLinearMap)
    (f := ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap)
    (f' := commonOperator p q M) (comm_fst (M := M))
    (CompatibleCouple.interFst_injective _) (exists_interFst_eq hle hq hpq hM hGp hGq hMG)
    (hMp.range_sup_range_eq_top (CompatibleCouple.isRegular_lebesgue hp hq).denseRange_interFst)
  let e₂ := LinearMap.cokerEquivOfRegularity (R := ℝ) (M := W1p V q)
    (M' := (w1pCouple V p q).inter) (N := Lp W q stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := (w1pCouple V p q).interSnd.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd.toLinearMap)
    (f := ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap)
    (f' := commonOperator p q M) (comm_snd (M := M))
    (CompatibleCouple.interSnd_injective _) (exists_interSnd_eq hle hq hM hMp)
    (hMq.range_sup_range_eq_top (CompatibleCouple.isRegular_lebesgue hp hq).denseRange_interSnd)
  refine ⟨e₁.symm.trans e₂, fun f g hfg ↦ ?_⟩
  set y : (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter :=
    ⟨(f, g), CompatibleCouple.mem_lebesgue_inter_iff.2 hfg⟩
  have h₁ : e₁ (Submodule.Quotient.mk y) = Submodule.Quotient.mk f := by
    rw [LinearMap.cokerEquivOfRegularity_mk, ContinuousLinearMap.coe_coe,
      CompatibleCouple.interFst_apply]
  rw [← h₁, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.cokerEquivOfRegularity_mk, ContinuousLinearMap.coe_coe,
    CompatibleCouple.interSnd_apply]

include hle hq hpq hM hGp hGq hMG hMp in
/-- **The dimension of the kernel does not depend on the exponent**, under the hypotheses of
`TauCeti.CylinderSobolev.exists_ker_jetOperator_linearEquiv`. -/
theorem finrank_ker_jetOperator_eq_of_isInvertible :
    finrank ℝ ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).ker =
      finrank ℝ ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).ker :=
  (exists_ker_jetOperator_linearEquiv hle hq hpq hM hGp hGq hMG hMp).choose.finrank_eq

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
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hle
  rw [ContinuousLinearMap.index_def, ContinuousLinearMap.index_def]
  refine (LinearMap.index_eq_of_regularity (R := ℝ) (M := W1p V p)
    (M' := (w1pCouple V p q).inter) (N := Lp W p stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := (w1pCouple V p q).interFst.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interFst.toLinearMap)
    (f := ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).toLinearMap)
    (f' := commonOperator p q M) (comm_fst (M := M))
    (CompatibleCouple.interFst_injective _) (CompatibleCouple.interFst_injective _)
    (exists_interFst_eq hle hq hpq hM hGp hGq hMG)
    (hMp.range_sup_range_eq_top (CompatibleCouple.isRegular_lebesgue hp hq).denseRange_interFst)
    ).symm.trans ?_
  exact LinearMap.index_eq_of_regularity (R := ℝ) (M := W1p V q)
    (M' := (w1pCouple V p q).inter) (N := Lp W q stripMeasure)
    (N' := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).inter)
    (i := (w1pCouple V p q).interSnd.toLinearMap)
    (j := (CompatibleCouple.lebesgue ℝ W stripMeasure p q).interSnd.toLinearMap)
    (f := ((jetOperator q stripMeasure M).comp (W1p V q).subtypeL).toLinearMap)
    (f' := commonOperator p q M) (comm_snd (M := M))
    (CompatibleCouple.interSnd_injective _) (CompatibleCouple.interSnd_injective _)
    (exists_interSnd_eq hle hq hM hMp)
    (hMq.range_sup_range_eq_top (CompatibleCouple.isRegular_lebesgue hp hq).denseRange_interSnd)

end Common

end TauCeti.CylinderSobolev

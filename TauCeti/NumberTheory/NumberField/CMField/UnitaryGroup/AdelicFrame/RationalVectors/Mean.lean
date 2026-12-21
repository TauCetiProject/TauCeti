/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.FundamentalDomain.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.FundamentalDomain
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Means over the quotients by the standard rational vectors

For a CM field `E` and a finite type `p`, the standard rational vectors `E^p` form a cocompact
subgroup of `𝔸^p = (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])`. This file computes means of
continuous periodic functions over `𝔸^p / E^p`, against invariant probability measures on the
quotients, in two ways: in stages along `𝔸^{p ⊕ q} ≃ 𝔸^p × 𝔸^q`, and through a rational matrix with
a right inverse. It also computes the mean over `𝔸^{q × n} / E^{q × n}` through the map `u ↦ c u*`
from the adelic `n × p` matrices, for a rational `q × p` matrix `c` with a right inverse.

## Main results

* `TauCeti.integral_out_adelicSplitEquiv`: the mean over `𝔸^{p ⊕ q} / E^{p ⊕ q}` is the mean over
  `𝔸^q / E^q` of the mean over `𝔸^p / E^p`.
* `TauCeti.integral_out_adelicMulVec`: the mean over `𝔸^p / E^p` can be computed over `𝔸^q / E^q`
  through a rational matrix `C : E^q → E^p` with a right inverse.
* `TauCeti.quotientMean_adelicUncurry_map_mul_conjTranspose`: the mean over `𝔸^{q × n} / E^{q × n}`
  is the mean over `u ∈ M_{n × p}(𝔸) / M_{n × p}(E)` of the values at the matrices `c u*`.
* `TauCeti.exists_isProbabilityMeasure_integral_add_eq_integral_out`: a probability measure `κ` on
  `𝔸^p` averages every translate of a continuous periodic function to its mean over `𝔸^p / E^p`.

## References

Adapted from the uses of `New.quotMean_quotMean` and `New.quotMean_comp`
(`src/Lib/Adelic/QuotientMeasure/Basic.lean`) in `New.Space.Splitting.zeroTerm_comp` and
`New.Space.Splitting.zeroTerm_congr` (`src/Lib/Weil/MixedModel/ZeroTerm.lean`), and from the
substitution `y ↦ ξ y*` in `New.Exchange.constTermAt_smul_k`
(`src/Lib/SiegelWeil/Tower/ConstantTerm.lean`), of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {p q : Type*} [Fintype p]
  [DecidableEq p] [Fintype q] [DecidableEq q]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open GlobalNumberFields in
omit [DecidableEq p] in
/-- **Change of variables `u ↦ c u*` in a mean over adelic matrices.** Let `c` be a rational
`q × p` matrix with a right inverse. For `G` continuous on the adelic vectors indexed by `q × n` and
invariant under the rational vectors, the mean over `u ∈ M_{n × p}(𝔸) / M_{n × p}(E)` of `G` at the
matrix `c u*` is the mean of `G` over `𝔸^{q × n} / E^{q × n}`. -/
theorem quotientMean_adelicUncurry_map_mul_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] {c : Matrix q p E} {d : Matrix p q E} (hcd : c * d = 1)
    {G : (q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E]) → F}
    (hG : ∀ u, ∀ v ∈ (FramedHermitianSpace.standard E (q × n)).rationalVectors.range,
      G (u + v) = G u) (hG_cont : Continuous G) :
    (principalMatrixProdSubgroup E n p).quotientMean (fun u ↦ G (adelicUncurry E q n
        (c.map (algebraMap E _) * u.1ᴴ, c.map (algebraMap E _) * u.2ᴴ))) =
      (FramedHermitianSpace.standard E (q × n)).rationalVectors.range.quotientMean G := by
  let φ : (Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E]) →+
      ((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) :=
    { toFun u := adelicUncurry E q n
        (c.map (algebraMap E _) * u.1ᴴ, c.map (algebraMap E _) * u.2ᴴ)
      map_zero' := by simp
      map_add' u v := by
        rw [← map_add]
        simp [Matrix.mul_add, conjTranspose_add] }
  have hφ (u : Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E]) : φ u = adelicUncurry E q n
      (c.map (algebraMap E _) * u.1ᴴ, c.map (algebraMap E _) * u.2ᴴ) := rfl
  simp only [← hφ]
  refine AddSubgroup.quotientMean_comp_addMonoidHom _ _ ?_ (fun v ↦ ?_) (fun u hu ↦ ?_) hG hG_cont
  · -- Each entry of `c u*` is continuous in `u`.
    have h₁ : Continuous fun u : Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E] ↦
        c.map (algebraMap E (InfiniteAdeleRing E)) * u.1ᴴ := by fun_prop
    have h₂ : Continuous fun u : Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E] ↦
        c.map (algebraMap E 𝔸ᶠ[E]) * u.2ᴴ := by fun_prop
    simp only [funext hφ, adelicUncurry_apply]
    refine .prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · simp only [vec, transpose_apply]
      exact h₁.matrix_elem _ _
    · simp only [vec, transpose_apply]
      exact h₂.matrix_elem _ _
  · -- `c (d Z)** = Z`.
    obtain ⟨⟨Z₁, Z₂⟩, rfl⟩ := (adelicUncurry E q n).surjective v
    refine ⟨((d.map (algebraMap E _) * Z₁)ᴴ, (d.map (algebraMap E _) * Z₂)ᴴ), ?_⟩
    simp only [hφ, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.map_mul, hcd]
    simp
  · obtain ⟨r, rfl⟩ := (mem_principalMatrixProdSubgroup E).1 hu
    refine ⟨vec (c * rᴴ)ᵀ, ?_⟩
    rw [FramedHermitianSpace.rationalVectors_standard, ← adelicUncurry_map]
    simp only [hφ, Matrix.map_mul, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]

variable (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  (μ' : Measure (((q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E q).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant]

/-- **Means in stages**: for a continuous function `G` on `𝔸^{p ⊕ q}` periodic under `E^{p ⊕ q}`,
the mean of `G` over `𝔸^{p ⊕ q} / E^{p ⊕ q}` is the mean over `b' ∈ 𝔸^q / E^q` of the mean over
`b ∈ 𝔸^p / E^p` of `G(b, b')`, for the invariant probability measures. -/
theorem integral_out_adelicSplitEquiv
    (μ'' : Measure (((p ⊕ q → InfiniteAdeleRing E) × (p ⊕ q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors.range))
    [IsProbabilityMeasure μ''] [μ''.IsAddRightInvariant]
    {G : (p ⊕ q → InfiniteAdeleRing E) × (p ⊕ q → 𝔸ᶠ[E]) → F} (hG : Continuous G)
    (hper : ∀ c, ∀ γ ∈ (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors.range,
      G (c + γ) = G c) :
    ∫ r, G (Quotient.out r) ∂μ'' =
      ∫ r', ∫ r, G (adelicSplitEquiv E (Equiv.refl _) (Quotient.out r, Quotient.out r'))
        ∂μ ∂μ' := by
  set σ := adelicSplitEquiv E (Equiv.refl (p ⊕ q))
  have h_rat (γ : p → E) (γ' : q → E) :
      σ ((FramedHermitianSpace.standard E p).rationalVectors γ,
        (FramedHermitianSpace.standard E q).rationalVectors γ') =
        (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors (Sum.elim γ γ') := by
    simp only [σ, adelicSplitEquiv_apply, FramedHermitianSpace.rationalVectors_standard,
      Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, ← Sum.comp_elim]
  -- The map `(b, b') ↦ (b, b')` of the quotients, through the inclusions of the two blocks.
  let ι₁ := QuotientAddGroup.map (FramedHermitianSpace.standard E p).rationalVectors.range
    (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors.range
    (σ.toAddMonoidHom.comp (AddMonoidHom.inl _ _)) (by
      rintro _ ⟨γ, rfl⟩
      exact ⟨Sum.elim γ 0, by simpa using (h_rat γ 0).symm⟩)
  let ι₂ := QuotientAddGroup.map (FramedHermitianSpace.standard E q).rationalVectors.range
    (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors.range
    (σ.toAddMonoidHom.comp (AddMonoidHom.inr _ _)) (by
      rintro _ ⟨γ', rfl⟩
      exact ⟨Sum.elim 0 γ', by simpa using (h_rat 0 γ').symm⟩)
  let π := ι₁.coprod ι₂
  have hπ (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
      (b : (q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) :
      π (QuotientAddGroup.mk a, QuotientAddGroup.mk b) = QuotientAddGroup.mk (σ (a, b)) := by
    rw [AddMonoidHom.coprod_apply, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk,
      ← QuotientAddGroup.mk_add]
    congr 1
    simpa using (map_add σ (a, 0) (0, b)).symm
  have hι₁ : Continuous ι₁ := QuotientAddGroup.continuous_map _ _ _
    ((map_continuous σ).comp (continuous_id.prodMk continuous_const)) _
  have hι₂ : Continuous ι₂ := QuotientAddGroup.continuous_map _ _ _
    ((map_continuous σ).comp (continuous_const.prodMk continuous_id)) _
  have hπ_cont : Continuous π := (hι₁.comp continuous_fst).add (hι₂.comp continuous_snd)
  have hπ_surj : Function.Surjective π := by
    intro r
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective r
    exact ⟨(QuotientAddGroup.mk (σ.symm c).1, QuotientAddGroup.mk (σ.symm c).2), by
      rw [hπ, Prod.mk.eta, σ.apply_symm_apply]⟩
  have hG_out := QuotientAddGroup.continuous_apply_out hG hper
  rw [← Measure.integral_comp_eq_of_isAddRightInvariant (μ.prod μ') μ'' π hπ_cont.measurable hπ_surj
      hG_out.aestronglyMeasurable,
    integral_prod_symm (fun x ↦ G (Quotient.out (π x))) (integrableOn_univ.1
      ((hG_out.comp hπ_cont).continuousOn.integrableOn_compact isCompact_univ))]
  refine integral_congr_ae (.of_forall fun r' ↦ integral_congr_ae (.of_forall fun r ↦ ?_))
  dsimp only
  conv_lhs => rw [← QuotientAddGroup.out_eq' r, ← QuotientAddGroup.out_eq' r', hπ]
  exact QuotientAddGroup.apply_out_mk hper _

/-- **Means through a rational matrix**: let `C : E^q → E^p` have a right inverse. For a continuous
function `G` on `𝔸^p` periodic under `E^p`, the mean of `G` over `𝔸^p / E^p` is the mean of
`b ↦ G(C b)` over `𝔸^q / E^q`, for the invariant probability measures. -/
theorem integral_out_adelicMulVec {C : Matrix p q E} {C' : Matrix q p E} (hC : C * C' = 1)
    {G : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → F} (hG : Continuous G)
    (hper : ∀ c, ∀ γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range,
      G (c + γ) = G c) :
    ∫ r, G (Prod.adelicMulVec (C.map (algebraMap E _), C.map (algebraMap E _)) (Quotient.out r))
        ∂μ' =
      ∫ r, G (Quotient.out r) ∂μ := by
  set M :=
    Prod.adelicMulVec (C.map (algebraMap E (InfiniteAdeleRing E)), C.map (algebraMap E 𝔸ᶠ[E]))
  have h_rat (γ : q → E) : M ((FramedHermitianSpace.standard E q).rationalVectors γ) =
      (FramedHermitianSpace.standard E p).rationalVectors (C *ᵥ γ) :=
    FramedHermitianSpace.adelicMulVec_map_rationalVectors_standard C γ
  have hM (c : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      M (Prod.adelicMulVec (C'.map (algebraMap E _), C'.map (algebraMap E _)) c) = c := by
    simp only [M, Prod.adelicMulVec_apply, mulVec_mulVec, ← Matrix.map_mul, hC,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  let π := QuotientAddGroup.map (FramedHermitianSpace.standard E q).rationalVectors.range
    (FramedHermitianSpace.standard E p).rationalVectors.range M.toAddMonoidHom (by
      rintro _ ⟨γ, rfl⟩
      exact ⟨C *ᵥ γ, (h_rat γ).symm⟩)
  -- `π` is onto, as `M` has the right inverse given by `C'`.
  have hπ_surj : Function.Surjective π := by
    intro r
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective r
    refine ⟨QuotientAddGroup.mk
      (Prod.adelicMulVec (C'.map (algebraMap E _), C'.map (algebraMap E _)) c), ?_⟩
    rw [QuotientAddGroup.map_mk]
    -- The coercion of `M.toAddMonoidHom` is that of `M`.
    exact congrArg _ (hM c)
  have hG_out := QuotientAddGroup.continuous_apply_out hG hper
  rw [← Measure.integral_comp_eq_of_isAddRightInvariant μ' μ π
    (QuotientAddGroup.continuous_map _ _ _ (map_continuous M) _).measurable hπ_surj
    hG_out.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  conv_rhs => rw [← QuotientAddGroup.out_eq' r, QuotientAddGroup.map_mk]
  exact (QuotientAddGroup.apply_out_mk hper _).symm

/-- **An averaging probability measure on `𝔸^p`.** There is a probability measure `κ` on `𝔸^p` such
that, for every continuous function `G` on `𝔸^p` periodic under `E^p` and every `c ∈ 𝔸^p`, the
translate `b ↦ G (b + c)` is `κ`-integrable with integral the mean of `G` over `𝔸^p / E^p`, for
the invariant probability measure `μ`. -/
theorem exists_isProbabilityMeasure_integral_add_eq_integral_out :
    ∃ κ : Measure ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])), IsProbabilityMeasure κ ∧
      ∀ {G : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → F}, Continuous G →
        (∀ c, ∀ γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range,
          G (c + γ) = G c) →
        ∀ c, Integrable (fun b ↦ G (b + c)) κ ∧ ∫ b, G (b + c) ∂κ = ∫ r, G (Quotient.out r) ∂μ := by
  -- `κ` is a Haar measure restricted to a fundamental domain `𝓕` of `E^p`, normalised.
  let ν : Measure ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) := Measure.addHaar
  obtain ⟨𝓕, -, h𝓕⟩ :=
    (FramedHermitianSpace.standard E p).exists_isAddFundamentalDomain_range_rationalVectors ν
  have : Countable (FramedHermitianSpace.standard E p).rationalVectors.range :=
    (Set.countable_range _).to_subtype
  have h𝓕_top : ν 𝓕 ≠ ⊤ := h𝓕.measure_lt_top_of_compactSpace_quotientAddGroup.ne
  have h𝓕_zero : ν 𝓕 ≠ 0 := h𝓕.measure_ne_zero (NeZero.ne ν)
  have hκ : IsProbabilityMeasure ((ν 𝓕)⁻¹ • ν.restrict 𝓕) :=
    ⟨by simp [ENNReal.inv_mul_cancel h𝓕_zero h𝓕_top]⟩
  refine ⟨(ν 𝓕)⁻¹ • ν.restrict 𝓕, hκ, fun {G} hG hper c ↦ ?_⟩
  have hπc : Continuous (QuotientAddGroup.mk : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) →
      _ ⧸ (FramedHermitianSpace.standard E p).rationalVectors.range) :=
    continuous_quotient_mk'
  have hπ := hπc.measurable
  -- The image of `κ` in `𝔸^p / E^p` is an invariant probability measure, so it is `μ`.
  have := h𝓕.isAddLeftInvariant_addQuotientMeasure
  have : (((ν 𝓕)⁻¹ • ν.restrict 𝓕).map (QuotientAddGroup.mk : _ → _ ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range)).IsAddLeftInvariant := by
    rw [Measure.map_smul]
    exacts [inferInstance, hπ.aemeasurable]
  -- The translate of `G` by `c` is periodic, so it is a continuous function on the quotient.
  have hper_c : ∀ b, ∀ γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range,
      G (b + γ + c) = G (b + c) := fun b γ hγ ↦ by
    rw [add_right_comm, hper _ γ hγ]
  have hGc : Continuous fun r : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range ↦ G (Quotient.out r + c) :=
    QuotientAddGroup.continuous_apply_out (g := fun b ↦ G (b + c)) (by fun_prop) hper_c
  have h_out (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      G (Quotient.out (QuotientAddGroup.mk b :
        _ ⧸ (FramedHermitianSpace.standard E p).rationalVectors.range) + c) = G (b + c) :=
    QuotientAddGroup.apply_out_mk (f := fun b ↦ G (b + c)) hper_c b
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, h_out] using
      (integrable_map_measure hGc.aestronglyMeasurable hπ.aemeasurable).1
        (integrableOn_univ.1 (hGc.continuousOn.integrableOn_compact isCompact_univ))
  calc ∫ b, G (b + c) ∂((ν 𝓕)⁻¹ • ν.restrict 𝓕)
      = ∫ b, G (Quotient.out (QuotientAddGroup.mk b :
          _ ⧸ (FramedHermitianSpace.standard E p).rationalVectors.range) + c)
          ∂((ν 𝓕)⁻¹ • ν.restrict 𝓕) := by
        simp only [h_out]
    _ = ∫ r, G (Quotient.out r + c) ∂μ := by
        rw [← integral_map hπ.aemeasurable hGc.aestronglyMeasurable]
        exact Measure.integral_comp_eq_of_isAddRightInvariant _ μ (AddMonoidHom.id _)
          measurable_id Function.surjective_id hGc.aestronglyMeasurable
    _ = ∫ r, G (Quotient.out (r + QuotientAddGroup.mk c)) ∂μ := by
        refine integral_congr_ae (.of_forall fun r ↦ ?_)
        dsimp only
        rw [QuotientAddGroup.add_mk_eq_mk_out_add, QuotientAddGroup.apply_out_mk hper]
    _ = ∫ r, G (Quotient.out r) ∂μ :=
        integral_add_right_eq_self (μ := μ) (fun r ↦ G (Quotient.out r)) _

end TauCeti

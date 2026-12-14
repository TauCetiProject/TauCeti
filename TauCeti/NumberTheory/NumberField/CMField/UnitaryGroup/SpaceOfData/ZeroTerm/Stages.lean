/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
import TauCeti.MeasureTheory.Measure.Haar.CompactImage
import TauCeti.Topology.Algebra.Group.Quotient.Map
import TauCeti.Topology.Algebra.Group.Quotient.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero terms in stages and along another frame

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, and `D'` a
splitting of `V₀` over `V₁` along `q`. The zero term of the composite splitting `D ∘ D'` of `V`
over `V₁` along `p ⊕ q` is `ev_{D'} ∘ ev_D`
(`TauCeti.IsotropicSplitting.zeroTerm_comp`): the mean over `𝔸^{p ⊕ q} / E^{p ⊕ q}` is the mean
over `𝔸^q / E^q` of the mean over `𝔸^p / E^p`. The zero term depends only on the core embedding
`ι` and on the span of the frame `k`: a splitting `D'` of `V` over `V₀` along `q` with the same `ι`
and `kᴴ J k' = 0` has the same zero term (`TauCeti.IsotropicSplitting.zeroTerm_eq_of_ι_eq`), since
then `k' = kC` for a rational matrix `C` with a right inverse, and the mean over `𝔸^p / E^p` can be
computed on `𝔸^q / E^q` through `C`. All means are taken against the invariant probability measures
of the quotients.

## Main results

* `TauCeti.IsotropicSplitting.integral_out_adelicSplitEquiv`,
  `TauCeti.IsotropicSplitting.integral_out_adelicMulVec`: means of periodic functions over
  `𝔸^{p ⊕ q} / E^{p ⊕ q}` in stages, and over `𝔸^p / E^p` through a rational matrix.
* `TauCeti.IsotropicSplitting.zeroTerm_comp`: zero terms can be taken in stages.
* `TauCeti.IsotropicSplitting.zeroTerm_eq_of_ι_eq`: the zero term depends only on `ι` and the
  span of `k`.

## References

Ported from `New.Space.Splitting.zeroTerm_comp` and `New.Space.Splitting.zeroTerm_congr` in
`src/Lib/Weil/MixedModel/ZeroTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n₁ p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype p]
  [DecidableEq p] [Fintype q] [DecidableEq q] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀} {V₁ : FramedHermitianSpace E s₁}

/-! ### Means over the rational quotients -/

section Means

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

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
      (FramedHermitianSpace.standard E p).rationalVectors (C *ᵥ γ) := by
    simp only [M, Prod.adelicMulVec_apply, FramedHermitianSpace.rationalVectors_standard]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      exact (RingHom.map_mulVec _ C γ i).symm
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

end Means

/-! ### Zero terms in stages and along another frame -/

section ZeroTerm

open ReproducingModel WeilData

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  (μ' : Measure (((q → InfiniteAdeleRing E) × (q → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E q).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)

section Integrand

variable (D : IsotropicSplitting V.gram V₀.gram p) (f : W.spaceOfData s)
  (y : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E]))

include hθ in
/-- For a form `θ` invariant under the rational vectors of `V`, the theta values
`b ↦ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f)` are periodic under `E^p`. -/
theorem apply_dataHeisenbergRep_coreVec_add_kVec_add_of_mem
    (c : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) {γ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])}
    (hγ : γ ∈ (FramedHermitianSpace.standard E p).rationalVectors.range) :
    θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec (c + γ)) f) =
      θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec c) f) := by
  simp only [D.dataHeisenbergRep_coreVec_add_kVec W]
  exact (W.dataHeisenbergRep s).apply_map_add_of_mem (D.adelicHeisenbergDatum_kVec_kVec _ _)
    (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) _ c hγ

/-- The theta values `b ↦ θ(ϱ(x⁻¹ ι x₀ y + x⁻¹ k b) f)` are continuous. -/
theorem continuous_apply_dataHeisenbergRep_coreVec_add_kVec :
    Continuous fun c ↦ θ (W.dataHeisenbergRep s (D.coreVec y + D.kVec c) f) :=
  θ.continuous.comp ((W.dataHeisenbergRep s).continuous_apply_apply
    (continuous_const.add (map_continuous D.kVec)) continuous_const)

end Integrand

variable {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)
  {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ}
  {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸ V₁.rationalVectors.range)}
  [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)

include hθ h₄ h₇ hθ₀ hθ₁ in
/-- **Zero terms in stages**: for splittings `D` of `V` over `V₀` and `D'` of `V₀` over `V₁`, the
zero term of the composite splitting is `ev_{D'} ∘ ev_D`. Here `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `V`, `θ₀` and `θ₁` are
theta functionals of `V₀` and `V₁` for right-invariant probability measures on their core
quotients, and the means are taken against right-invariant probability measures `μ`, `μ'`, `μ''`
on `𝔸^p / E^p`, `𝔸^q / E^q` and `𝔸^{p ⊕ q} / E^{p ⊕ q}`. -/
theorem zeroTerm_comp (D : IsotropicSplitting V.gram V₀.gram p)
    (D' : IsotropicSplitting V₀.gram V₁.gram q)
    (μ'' : Measure (((p ⊕ q → InfiniteAdeleRing E) × (p ⊕ q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (p ⊕ q)).rationalVectors.range))
    [IsProbabilityMeasure μ''] [μ''.IsAddRightInvariant] :
    (D.comp D').zeroTerm W μ'' θ θ₁ = D'.zeroTerm W μ' θ₀ θ₁ ∘L D.zeroTerm W μ θ θ₀ := by
  refine ((D.comp D').eq_zeroTerm W μ'' hθ₁ ((hasZeroTermValues_iff _ _ _).2 fun f y ↦ ?_)).symm
  rw [ContinuousLinearMap.comp_apply,
    D'.apply_dataHeisenbergRep_zeroTerm W μ' hθ₀.isLatticeInvariant h₄ h₇ hθ₁,
    integral_out_adelicSplitEquiv μ μ' μ''
      ((D.comp D').continuous_apply_dataHeisenbergRep_coreVec_add_kVec W f y)
      fun c _ hγ ↦ (D.comp D').apply_dataHeisenbergRep_coreVec_add_kVec_add_of_mem W hθ f y c hγ]
  refine integral_congr_ae (.of_forall fun r' ↦ ?_)
  dsimp only
  rw [D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [coreVec_comp, kVec_comp, map_add, add_right_comm, add_assoc]

include hθ h₄ h₇ hθ₀ in
/-- **The zero term depends only on `ι` and the span of `k`**: a splitting `D'` of `V` over `V₀`
along `q` with the same core embedding as `D` and `kᴴ J k' = 0` has the same zero term. Here `E`
contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational vectors
of `V`, `θ₀` is a theta functional of `V₀` for a right-invariant probability measure on the core
quotient, and the means are taken against right-invariant probability measures `μ` on
`𝔸^p / E^p` and `μ'` on `𝔸^q / E^q`. -/
theorem zeroTerm_eq_of_ι_eq (D : IsotropicSplitting V.gram V₀.gram p)
    {D' : IsotropicSplitting V.gram V₀.gram q} (hι : D'.ι = D.ι)
    (hk : D.kᴴ * V.gram * D'.k = 0) :
    D'.zeroTerm W μ' θ θ₀ = D.zeroTerm W μ θ θ₀ := by
  -- `k' = k C` and `k = k' C'` with `C C' = 1`.
  have hk' : D'.kᴴ * V.gram * D.k = 0 := by
    have h := congrArg conjTranspose hk
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, D.isHermitian.eq,
      conjTranspose_zero, ← Matrix.mul_assoc] at h
  have hC : (D.kCoord * D'.k) * (D'.kCoord * D.k) = 1 := by
    rw [Matrix.mul_assoc, D'.k_mul_kCoord_mul_eq_of_ι_eq hι.symm hk', kCoord_def, D.gram_lk]
  refine D.eq_zeroTerm W μ hθ₀ ((hasZeroTermValues_iff _ _ _).2 fun f y ↦ ?_)
  rw [D'.apply_dataHeisenbergRep_zeroTerm W μ' hθ h₄ h₇ hθ₀, coreVec_eq_of_ι_eq D hι]
  simp_rw [kVec_eq_kVec_adelicMulVec D (D.k_mul_kCoord_mul_eq_of_ι_eq hι hk).symm]
  exact integral_out_adelicMulVec μ μ' hC
    (D.continuous_apply_dataHeisenbergRep_coreVec_add_kVec W f y)
    fun c _ hγ ↦ D.apply_dataHeisenbergRep_coreVec_add_kVec_add_of_mem W hθ f y c hγ

end ZeroTerm

end IsotropicSplitting

end TauCeti

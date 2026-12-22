/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.RationalParabolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Splitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Scalar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.OrbitCutoff.Iwasawa
import TauCeti.MeasureTheory.Group.OrbitCutoff.Prod
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Unimodular
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicIwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.LeviConj

/-!
# Integration modulo the stabilizer of an isotropic line in Iwasawa coordinates

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, and let
`D` be a rational isotropic splitting of `V` over `V₀` along one isotropic line. The Levi factor of
the parabolic subgroup of the line is `𝔸_E^× × G(s₀)`, embedded in the adelic unitary group `G(s)`
by `(u, h) ↦ m(u⁻¹, h)`. By the Iwasawa decomposition every element of `G(s)` is `n m(u⁻¹, h) κ`
with `n` in the unipotent radical `N` and `κ` in the maximal compact subgroup `K`.

For a function `F` on `G(s)` left invariant under `N` and under the rational parabolic subgroup
`P_D(E)`, the integral over `P_D(E) \ G(s)` is computed in these coordinates: it is a constant
multiple of the integral of `|u| ^ (|n₀| + 1) F(m(u⁻¹, h) κ)` over `u ∈ E^× \ 𝔸_E^×`,
`h ∈ Γ_{V₀} \ G(s₀)` and `κ ∈ K`. The weight is the factor by which conjugation by `m(u⁻¹, h)`
scales the Haar measure of `N`.

## Main definitions

* `TauCeti.IsotropicSplitting.adelicLineLevi`: the homomorphism `(u, h) ↦ m(u⁻¹, h)`.

## Main results

* `TauCeti.IsotropicSplitting.exists_integral_cutoffMeasure_rationalParabolic`: the integral over
  `P_D(E) \ G(s)` in Iwasawa coordinates.

## Attribution

Adapted from `New.Exchange.lineLevi` and `New.Exchange.exists_integral_lineStabilizer` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields Topology
open scoped ENNReal NNReal NumberField.AdeleRing Pointwise

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram Unit)

/-- The **Levi homomorphism of an isotropic line**: `(u, h) ↦ m(u⁻¹, h)` for an idele `u` and
`h ∈ G(s₀)`. -/
def adelicLineLevi : IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀ →* adelicUnitaryGroup E s :=
  D.adelicLevi.comp (((ideleScalar (𝓞 E) E Unit).comp invMonoidHom).prodMap (MonoidHom.id _))

/-- The Levi element of `(u, h)` is the adelic Levi element of the scalar matrix of `u⁻¹` and of
`h`. -/
theorem adelicLineLevi_apply (m : IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀) :
    D.adelicLineLevi m = D.adelicLevi (ideleScalar (𝓞 E) E Unit m.1⁻¹, m.2) :=
  (rfl)

/-- The Levi homomorphism of an isotropic line is continuous. -/
theorem continuous_adelicLineLevi : Continuous D.adelicLineLevi :=
  D.continuous_adelicLevi.comp
    ((continuous_ideleScalar.comp continuous_inv).prodMap continuous_id)

/-- For `u` principal and `h` a rational point, the Levi element lies in `P_D(E)`. -/
theorem adelicLineLevi_mem_rationalParabolic {u : IdeleGroup (𝓞 E) E}
    (hu : u ∈ IdeleGroup.principalSubgroup (𝓞 E) E) {h : adelicUnitaryGroup E s₀}
    (hh : h ∈ V₀.rationalPoints) : D.adelicLineLevi (u, h) ∈ D.rationalParabolic := by
  obtain ⟨x, rfl⟩ := hu
  rw [adelicLineLevi_apply, ← map_inv, ideleScalar_unitEmbedding]
  exact D.adelicLevi_mem_rationalParabolic _ hh

/-- **The Levi decomposition of `P_D(E)`**: every element of `P_D(E)` is moved into the unipotent
radical by the Levi element of a principal idele and a rational point. -/
theorem exists_mul_adelicLineLevi_mem_adelicUnipotentRadical {j : Eˣ} (hj : star (j : E) = -j)
    {γ : adelicUnitaryGroup E s} (hγ : γ ∈ D.rationalParabolic) :
    ∃ d : IdeleGroup.principalSubgroup (𝓞 E) E × V₀.rationalPoints,
      γ * D.adelicLineLevi (d.1, d.2) ∈ adelicUnipotentRadical s D.adelicK := by
  obtain ⟨a, g₀, hg₀, c, b, h_eq⟩ := D.exists_mul_adelicLevi_eq_adelicUnipotent hj hγ
  refine ⟨(⟨_, (GeneralLinearGroup.det a)⁻¹, rfl⟩, ⟨g₀, hg₀⟩), ?_⟩
  rw [adelicLineLevi_apply, ← map_inv, inv_inv, ideleScalar_unitEmbedding,
    ← GeneralLinearGroup.eq_scalar_det, h_eq]
  exact D.adelicUnipotent_mem_adelicUnipotentRadical hj _ _

/-- The Levi factor meets the unipotent radical only in the identity. -/
private theorem eq_one_of_adelicLineLevi_mem {j : Eˣ} (hj : star (j : E) = -j)
    {m : IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀}
    (hm : D.adelicLineLevi m ∈ adelicUnipotentRadical s D.adelicK) : m = 1 := by
  obtain ⟨c, b, h⟩ := (D.mem_adelicUnipotentRadical_adelicK_iff hj).1 hm
  have h_one : (ideleScalar (𝓞 E) E Unit m.1⁻¹, m.2) = 1 :=
    D.eq_one_of_adelicLevi_eq_adelicUnipotent hj h.symm
  rw [Prod.mk_eq_one] at h_one
  have hu := ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar (p := Unit) m.1⁻¹
  rw [h_one.1] at hu
  exact Prod.ext (inv_eq_one.1 (by simpa using hu.symm)) h_one.2

/-- **The rational points of the unipotent radical lie in `P_D(E)`**: they fix the frame of the
isotropic line. -/
theorem mem_rationalParabolic_of_mem_adelicUnipotentRadical {g : adelicUnitaryGroup E s}
    (hg : g ∈ V.rationalPoints) (hgN : g ∈ adelicUnipotentRadical s D.adelicK) :
    g ∈ D.rationalParabolic := by
  rw [FramedHermitianSpace.rationalPoints_def, MonoidHom.mem_range] at hg
  obtain ⟨γ, rfl⟩ := hg
  rw [rationalEmbedding_mem_rationalParabolic_iff, mem_parabolic_iff]
  refine ⟨1, ?_⟩
  -- The archimedean component `x⁻¹ γ x` fixes `x⁻¹ k`, so `γ k = k` over `E_∞`, hence over `E`.
  have h_fix := (mem_unipotentRadical_iff.1 (mem_adelicUnipotentRadical_iff.1 hgN).1).2.1
  rw [map_fst_adelicK, infiniteSplitting_k, FramedHermitianSpace.coe_rationalEmbedding] at h_fix
  have h_mul := congrArg (fun A ↦ (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) * A) h_fix
  have h_det : IsUnit (V.frame.1 : Matrix n n (InfiniteAdeleRing E)).det :=
    (isUnit_iff_isUnit_det _).1 V.frame.1.isUnit
  simp only [Units.val_mul, GeneralLinearGroup.coe_inv, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h_det] at h_mul
  refine Matrix.map_injective (algebraMap E (InfiniteAdeleRing E)).injective ?_
  simpa [Matrix.map_mul] using h_mul

/-- `P_D(E) ∩ N` is cocompact in the unipotent radical `N`. -/
private theorem exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ :
    ∃ C : Set (adelicUnipotentRadical s D.adelicK), IsCompact C ∧
      (D.rationalParabolic.subgroupOf (adelicUnipotentRadical s D.adelicK) :
        Set (adelicUnipotentRadical s D.adelicK)) * C = Set.univ := by
  obtain ⟨C, hC, h_univ⟩ := D.exists_isCompact_rationalPoints_subgroupOf_mul_eq_univ
  refine ⟨C, hC, Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := Set.mem_mul.1 (h_univ.symm.subset (Set.mem_univ x))
  exact Set.mul_mem_mul (D.mem_rationalParabolic_of_mem_adelicUnipotentRadical hγ γ.property) hy

/-- Conjugation by `m(u⁻¹, h)` multiplies integrals over `N` by `|u| ^ (|n₀| + 1)`. -/
theorem lintegral_adelicUnipotentRadical_conj_adelicLineLevi
    (lam : Measure (adelicUnipotentRadical s D.adelicK)) [lam.IsHaarMeasure]
    (m : IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀) {f : adelicUnitaryGroup E s → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x : adelicUnipotentRadical s D.adelicK,
        f (D.adelicLineLevi m * x * (D.adelicLineLevi m)⁻¹) ∂lam =
      .ofReal ((ideleNorm m.1 : ℝ≥0) ^ (Fintype.card n₀ + 1) : ℝ) *
        ∫⁻ x : adelicUnipotentRadical s D.adelicK, f x ∂lam := by
  rw [adelicLineLevi_apply, D.lintegral_adelicUnipotentRadical_conj_adelicLevi lam _ hf,
    ofInfiniteIdele_det_mul_ofFiniteIdele_det_ideleScalar, Fintype.card_unit, pow_one, map_inv,
    Units.val_inv_eq_inv_val, inv_inv, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]

/-- **Integration over `P_D(E) \ G(s)` in Iwasawa coordinates.** Let `E` contain a primitive fourth
and a primitive seventh root of unity, let `D` be a rational splitting of `V` over `V₀` along one
isotropic line, with unipotent radical `N`, and let `μ`, `μ₀`, `ν` and `κ` be Haar measures on
`G(s)`, `G(s₀)`, the ideles and the maximal compact subgroup `K`. There is `c ≠ 0` such that for
every measurable `F` on `G(s)` with values in a real normed space, left invariant under `N` and
under `P_D(E)`, for which `((u, h), k) ↦ |u| ^ (|n₀| + 1) F(m(u⁻¹, h) k)` is integrable over
`(E^× \ 𝔸_E^× × Γ_{V₀} \ G(s₀)) × K`, the function `F` is integrable over `P_D(E) \ G(s)` and its
integral is `c` times that of the weighted function. -/
theorem exists_integral_cutoffMeasure_rationalParabolic {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure (adelicUnitaryGroup E s)) [μ.IsHaarMeasure]
    (μ₀ : Measure (adelicUnitaryGroup E s₀)) [μ₀.IsHaarMeasure]
    (ν : Measure (IdeleGroup (𝓞 E) E)) [ν.IsHaarMeasure]
    (κ : Measure (adelicUnitaryGroup.maxCompact E s)) [κ.IsHaarMeasure] :
    ∃ c ≠ (0 : ℝ), ∀ F : adelicUnitaryGroup E s → B, Measurable F →
      (∀ x ∈ adelicUnipotentRadical s D.adelicK, ∀ g, F (x * g) = F g) →
      (∀ γ ∈ D.rationalParabolic, ∀ g, F (γ * g) = F g) →
      let Θ : (IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀) × adelicUnitaryGroup.maxCompact E s →
          B := fun p ↦
        ((ideleNorm p.1.1 : ℝ≥0) ^ (Fintype.card n₀ + 1) : ℝ) •
          F (D.adelicLineLevi p.1 * p.2)
      let α := (((IdeleGroup.principalSubgroup (𝓞 E) E).cutoffMeasure ν).prod
        (V₀.rationalPoints.cutoffMeasure μ₀)).prod κ
      Integrable Θ α → Integrable F (D.rationalParabolic.cutoffMeasure μ) ∧
        ∫ g, F g ∂D.rationalParabolic.cutoffMeasure μ = c • ∫ p, Θ p ∂α := by
  -- The unipotent elements are written with a purely imaginary unit, which every CM field has.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  have hN : IsClosed (adelicUnipotentRadical s D.adelicK : Set (adelicUnitaryGroup E s)) :=
    isClosed_adelicUnipotentRadical
  have := hN.locallyCompactSpace
  have : BorelSpace (IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀) := Prod.borelSpace
  have : Countable V₀.rationalPoints := V₀.rationalPoints.countable_of_discreteTopology
  obtain ⟨C, hC, hΓC⟩ := D.exists_isCompact_rationalParabolic_subgroupOf_mul_eq_univ
  have h_dec (g : adelicUnitaryGroup E s) : ∃ (x : adelicUnipotentRadical s D.adelicK)
      (m : IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀) (k : adelicUnitaryGroup.maxCompact E s),
      g = x * D.adelicLineLevi m * k := by
    obtain ⟨k, hk, a, -, -, c, z, g₀, h_eq⟩ :=
      exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi h₄ h₇ D hj id g
    obtain ⟨u, rfl⟩ := ideleScalar_surjective a
    refine ⟨⟨_, D.adelicUnipotent_mem_adelicUnipotentRadical hj c z⟩, (u⁻¹, g₀), ⟨k, hk⟩⁻¹, ?_⟩
    rw [adelicLineLevi_apply, inv_inv, ← h_eq, Subgroup.coe_inv, mul_inv_cancel_right]
  have hw : Continuous fun m : IdeleGroup (𝓞 E) E × adelicUnitaryGroup E s₀ ↦
      ((ideleNorm m.1 : ℝ≥0) ^ (Fintype.card n₀ + 1) : ℝ) :=
    (continuous_coe_ideleNorm.comp continuous_fst).pow _
  exact exists_integral_cutoffMeasure_iwasawa (ν := ν.prod μ₀) (κ := κ)
    (lam := Measure.haar) (i := D.adelicLineLevi) μ hN hw.measurable
    (fun m ↦ pow_pos (NNReal.coe_pos.2 (Units.ne_zero _).bot_lt) _) D.continuous_adelicLineLevi
    h_dec (fun m f hf ↦ D.lintegral_adelicUnipotentRadical_conj_adelicLineLevi _ m hf)
    (fun m ↦ D.eq_one_of_adelicLineLevi_mem hj)
    (Subtype.val_injective.prodMap Subtype.val_injective) _
    (fun f hf ↦ (Subgroup.lintegral_prod_cutoffMeasure_tsum _ _ ν μ₀ hf.aemeasurable).symm)
    (fun d ↦ D.adelicLineLevi_mem_rationalParabolic d.1.property d.2.property)
    (fun g hg ↦ D.exists_mul_adelicLineLevi_mem_adelicUnipotentRadical hj hg) hC hΓC

end IsotropicSplitting

end TauCeti

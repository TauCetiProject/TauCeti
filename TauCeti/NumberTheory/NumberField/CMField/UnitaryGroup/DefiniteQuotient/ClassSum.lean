/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Product
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact

/-!
# Integrals over a definite quotient as class sums

Let `V` be a hermitian space over a CM field with an adelic frame of signs `(1, …, 1)`, with
rational points `Γ_V ⊂ G = G_∞ × G_f` and their image `Γ_{V,f} ⊂ G_f`. Integrate over `Γ_V \ G`
against `Γ_V.cutoffMeasure (ν × vol)`, for a Haar measure `ν` on `G_∞`. If `F` is continuous and
left `Γ_V`-invariant, and `f g = ∫_{G_∞} F (z, g) dν(z)` is fixed by a level `K`, then
`∫_{Γ_V \ G} F = [K₀ : K]⁻¹ S_{Γ_{V,f},K}(f)`.

## Main definitions and results

* `TauCeti.FramedHermitianSpace.integral_cutoffMeasure_eq_doubleCosetClassSum`: the integral over
  `Γ_V \ G` as a class sum.
* `TauCeti.standardGenusMass E n`: the mass `S_{Γ_{I_n,f},K₀}(1)` of the standard genus.

## Attribution

The statements and the proof follow `New.Space.integral_quotMeasure_integral` and
`New.Space.integral_quotMeasure_eq_classSum` of
grh-lean (commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean
and `standardGenusMass` follows `New.mass` of
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/Defs.lean
-/

public section
noncomputable section

open MeasureTheory Measure NumberField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The bijection `Γ_V ≃ Γ_{V,f}`, `γ ↦ γ_f`: both are images of `U(J)(E⁺)` under injective
embeddings. -/
def rationalPointsEquivFinite : V.rationalPoints ≃* V.finiteRationalPoints :=
  (MulEquiv.subgroupCongr V.rationalPoints_def).trans <|
    (MonoidHom.ofInjective V.rationalEmbedding_injective).symm.trans <|
      (MonoidHom.ofInjective V.finiteRationalEmbedding_injective).trans
        (MulEquiv.subgroupCongr V.finiteRationalPoints_def).symm

/-- `rationalPointsEquivFinite` is the finite component. -/
@[simp]
theorem coe_rationalPointsEquivFinite (γ : V.rationalPoints) :
    (V.rationalPointsEquivFinite γ : finiteAdelicUnitaryGroup E ι) = finitePart E s γ := by
  set a := (MonoidHom.ofInjective V.rationalEmbedding_injective).symm
    (MulEquiv.subgroupCongr V.rationalPoints_def γ)
  have ha : V.rationalEmbedding a = γ :=
    congrArg Subtype.val ((MonoidHom.ofInjective V.rationalEmbedding_injective).apply_symm_apply _)
  calc _ = V.finiteRationalEmbedding a := rfl
    _ = _ := by rw [← finitePart_rationalEmbedding, ha]

variable {W : Type*} [NormedAddCommGroup W]

/-- **Counting the rational points moving `g` into `G_∞ × u K`.** For `F` left
`Γ_V`-invariant, the sum over `γ ∈ Γ_V` of `F (γ g)` restricted to the `γ g` with finite part in
`u K` is the number of `k ∈ Γ_{V,f}` with `u⁻¹ k g_f ∈ K`, times `F g`. -/
private theorem tsum_indicator_rationalPoints_mul {F : adelicUnitaryGroup E s → W}
    (hF : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (u : finiteAdelicUnitaryGroup E ι)
    (g : adelicUnitaryGroup E s) :
    ∑' γ : V.rationalPoints, {x | u⁻¹ * finitePart E s x ∈ K}.indicator F (γ * g) =
      Nat.card {k : V.finiteRationalPoints // u⁻¹ * k * finitePart E s g ∈ K} • F g := by
  have h_ind : (fun γ : V.rationalPoints ↦ {x | u⁻¹ * finitePart E s x ∈ K}.indicator F (γ * g)) =
      {γ : V.rationalPoints | u⁻¹ * finitePart E s γ * finitePart E s g ∈ K}.indicator
        fun _ ↦ F g := by
    classical
    ext γ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, map_mul, mul_assoc, hF _ γ.prop]
  rw [h_ind, ← tsum_subtype, tsum_const]
  congr 1
  exact Nat.card_congr (V.rationalPointsEquivFinite.toEquiv.subtypeEquiv fun γ ↦ by
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, coe_rationalPointsEquivFinite]; rfl)

variable [NormedSpace ℝ W]

open Classical in
/-- **Each class picks out its own points.** Let `(Γ_{V,f}, K)` have finite type and `F` be left
`Γ_V`-invariant. For the representative `u` of a class `q`, the unfolded sum of the restriction of
`F` to the `g` with `g_f ∈ u K`, divided by `#(Γ_{V,f} ∩ u K u⁻¹)`, is `F g` if `g_f` lies in `q`
and `0` otherwise. -/
private theorem inv_natCard_smul_tsum_indicator_eq_ite {F : adelicUnitaryGroup E s → W}
    (hF : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : HasFiniteType V.finiteRationalPoints K)
    (q : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K)
    (g : adelicUnitaryGroup E s) :
    (Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) : ℝ)⁻¹ •
        ∑' γ : V.rationalPoints, {x | q.out⁻¹ * finitePart E s x ∈ K}.indicator F (γ * g) =
      if q = DoubleCoset.mk V.finiteRationalPoints K (finitePart E s g) then F g else 0 := by
  have := hK.finite_mackeySubgroup q.out
  rw [V.tsum_indicator_rationalPoints_mul hF, natCard_inv_mul_mul_mem_eq_ite,
    DoubleCoset.out_eq', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  split_ifs
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]
  · rw [Nat.cast_zero, mul_zero, zero_smul]

/-- **Integrals over a definite quotient as class sums.** Let `V` have signs `(1, …, 1)`, let `ν`
be a Haar measure on `G_∞`, and integrate over `Γ_V \ G` against `Γ_V.cutoffMeasure (ν × vol)`.
Let `F` be continuous and left `Γ_V`-invariant on `G`, let `f g = ∫_{G_∞} F (z, g) dν(z)`, and
let the level `K` fix `f` under right translation. Then
`∫_{Γ_V \ G} F = [K₀ : K]⁻¹ S_{Γ_{V,f},K}(f)`. -/
theorem integral_cutoffMeasure_eq_doubleCosetClassSum [Module ℚ W]
    (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (ν : Measure (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ))) [ν.IsHaarMeasure]
    {F : adelicUnitaryGroup E (1 : ι → ℤˣ) → W} (hF : Continuous F)
    (hF_left : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    {f : finiteAdelicUnitaryGroup E ι → W}
    (hf : ∀ g, ∫ z, F ((prodEquiv E 1).symm (z, g)) ∂ν = f g)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (hfK : K ≤ rightTranslationStabilizer f) :
    ∫ g, F g ∂V.rationalPoints.cutoffMeasure (prodHaar E 1 ν) =
      (K.relIndex (integralAdelicUnitaryGroup E ι) : ℝ)⁻¹ •
        doubleCosetClassSum V.finiteRationalPoints K f := by
  classical
  by_cases hW : CompleteSpace W
  swap
  · -- Bochner integrals into an incomplete space vanish, and then so does `f`.
    obtain rfl : f = 0 := funext fun g ↦ by rw [← hf g, integral_of_not_completeSpace hW]; rfl
    simp only [integral_of_not_completeSpace hW, doubleCosetClassSum_def, Pi.zero_apply,
      smul_zero, finsum_zero]
  have hfin := hK.hasFiniteType_finiteRationalPoints V
  have := hfin.finite_doubleCoset
  let := Fintype.ofFinite
    (DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K)
  -- Cut `F` along the classes `Γ_{V,f} u K` and unfold each piece.
  let Φ (u : finiteAdelicUnitaryGroup E ι) := {x | u⁻¹ * finitePart E 1 x ∈ K}.indicator F
  let w (q : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
    K) : ℝ := (Nat.card (mackeySubgroup q.out K V.finiteRationalPoints) : ℝ)⁻¹
  have h_unfold (u) := V.rationalPoints.integral_cutoffMeasure_tsum
    (integrable_prodHaar_indicator ν hF hK u)
  have h_sum (g) : F g = ∑ q, w q • ∑' γ : V.rationalPoints, Φ q.out (γ * g) := by
    simp only [Φ, w, V.inv_natCard_smul_tsum_indicator_eq_ite hF_left hfin, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  calc ∫ g, F g ∂V.rationalPoints.cutoffMeasure (prodHaar E 1 ν)
      = ∑ q, ∫ g, w q • ∑' γ : V.rationalPoints, Φ q.out (γ * g)
          ∂V.rationalPoints.cutoffMeasure (prodHaar E 1 ν) := by
        rw [funext h_sum]
        exact integral_finsetSum _ fun q _ ↦ (h_unfold q.out).1.smul (w q)
    _ = ∑ q, w q • ((K.relIndex (integralAdelicUnitaryGroup E ι) : ℝ)⁻¹ • f q.out) := by
        simp only [integral_smul]
        exact Finset.sum_congr rfl fun q _ ↦ congrArg (w q • ·)
          ((h_unfold q.out).2.trans (integral_prodHaar_indicator ν hF hf hK hfK q.out))
    _ = _ := by
        rw [doubleCosetClassSum_def, finsum_eq_sum_of_fintype, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [w]
        rw [smul_comm]
        exact congrArg _ (inv_natCast_smul_eq ℝ ℚ _ _)

end FramedHermitianSpace

variable (E) in
/-- **The mass of the standard genus** `mass(n) = S_{Γ_{I_n,f},K₀}(1)`: the sum of
`1 / #(Γ ∩ g K₀ g⁻¹)` over the classes `Γ g K₀` in `G_f`, where `Γ` is the image in `G_f` of the
rational unitary group of the standard space `I_n` and `K₀ = G_f ∩ GL_n(Ô)`. Mathematically, the
classes are the lattices in the genus of `𝓞_E^n` and `Γ ∩ g K₀ g⁻¹` is the automorphism group of
the lattice of `g`; this file does not prove these facts. -/
def standardGenusMass (n : ℕ) : ℚ :=
  doubleCosetClassSum (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints
    (integralAdelicUnitaryGroup E (Fin n)) fun _ ↦ (1 : ℚ)

/-- Unfolds `standardGenusMass` as a class sum. -/
theorem standardGenusMass_def (n : ℕ) :
    standardGenusMass E n =
      doubleCosetClassSum (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints
        (integralAdelicUnitaryGroup E (Fin n)) fun _ ↦ (1 : ℚ) :=
  (rfl)

/-- The mass of the standard genus is the mass of the orbits of `K₀` on `G_f ⧸ Γ`. -/
theorem standardGenusMass_eq_orbitMass (n : ℕ) :
    standardGenusMass E n = orbitMass (integralAdelicUnitaryGroup E (Fin n))
      (finiteAdelicUnitaryGroup E (Fin n) ⧸
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints) :=
  doubleCosetClassSum_one

end TauCeti

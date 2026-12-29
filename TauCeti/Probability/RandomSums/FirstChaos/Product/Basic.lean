/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.Basic
public import TauCeti.MeasureTheory.Function.Lp.Curry

/-!
# Products of coefficient spaces

For two scalar families `a` and `b`, the closed span of the products
`(s, t) ↦ a i s * b j t` with coefficients in `E` is isometric to the coefficient
space of `a` with coefficients in `firstChaos b E`. Thus one can study double random
sums by applying single-sum estimates twice. The coordinates may be dependent or
even vanish, and the index sets can be arbitrary.

`TauCeti.firstChaos.prodEquiv` restricts the inverse of `MeasureTheory.Lp.curryEquiv`
to these spaces. Its action on elementary tensors and its almost-everywhere formula
identify the equivalence both on finite sums and on their limits.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§7.4–7.5, pp. 118–121, 141–142.
-/

public noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace TauCeti.firstChaos

variable {Ω Ω' ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω} {ν : Measure Ω'} [SigmaFinite ν]
  (a : ι → Lp 𝕜 p μ) (b : κ → Lp 𝕜 p ν) (hp : p ≠ ∞)

variable (E) in
private def uncurry : firstChaos a (firstChaos b E) →ₗᵢ[𝕜] Lp E p (μ.prod ν) :=
  (Lp.curryEquiv 𝕜 E μ ν hp).symm.toLinearIsometry.comp
    (((firstChaos b E).subtypeₗᵢ.compLpₗᵢ p μ).comp (firstChaos a (firstChaos b E)).subtypeₗᵢ)

private theorem uncurry_apply (f : firstChaos a (firstChaos b E)) :
    uncurry E a b hp f =
      (Lp.curryEquiv 𝕜 E μ ν hp).symm ((firstChaos b E).subtypeₗᵢ.compLpₗᵢ p μ f.val) :=
  rfl

private theorem uncurry_chaosTerm (i : ι) (j : κ) (x : E) :
    uncurry E a b hp (chaosTerm a i (chaosTerm b j x)) =
      (toSpanSingleton 𝕜 x).compLp (Lp.prodMul (a i) (b j)) := by
  apply (Lp.curryₗᵢ 𝕜 E μ ν hp).injective
  rw [uncurry_apply, Lp.curryₗᵢ_curryEquiv_symm, coe_chaosTerm]
  refine Lp.ext ?_
  -- Compare the outer classes first, then compare their sections in the inner space.
  filter_upwards [(firstChaos b E).subtypeₗᵢ.coeFn_compLpₗᵢ
      ((toSpanSingleton 𝕜 (chaosTerm b j x)).compLp (a i)),
    (toSpanSingleton 𝕜 (chaosTerm b j x)).coeFn_compLp (a i),
    Lp.ae_ae_curryₗᵢ_apply 𝕜 hp ((toSpanSingleton 𝕜 x).compLp (Lp.prodMul (a i) (b j))),
    Measure.ae_ae_of_ae_prod ((toSpanSingleton 𝕜 x).coeFn_compLp (Lp.prodMul (a i) (b j))),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_prodMul (a i) (b j))]
    with s hsub ha hsection htensor hprod
  rw [hsub, ha, toSpanSingleton_apply, map_smul]
  rw [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, coe_chaosTerm]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (a i s) ((toSpanSingleton 𝕜 x).compLp (b j)),
    (toSpanSingleton 𝕜 x).coeFn_compLp (b j), hsection, htensor, hprod]
    with t hsmul hb hsection htensor hprod
  simp only [hsmul, Pi.smul_apply, hb, hsection, htensor, toSpanSingleton_apply, hprod, mul_smul]

private theorem range_uncurry :
    (uncurry E a b hp).toLinearMap.range =
      firstChaos (fun ij : ι × κ ↦ Lp.prodMul (a ij.1) (b ij.2)) E := by
  let W := firstChaos (fun ij : ι × κ ↦ Lp.prodMul (a ij.1) (b ij.2)) E
  have hW : IsClosed (W : Set (Lp E p (μ.prod ν))) := isClosed_firstChaos _
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [LinearIsometry.coe_toLinearMap]
    induction f using firstChaos.induction_on with
    | zero => rw [map_zero]; exact W.zero_mem
    | add f g hf hg => rw [map_add]; exact W.add_mem hf hg
    | closed => exact hW.preimage (uncurry E a b hp).continuous
    | term i g =>
      induction g using firstChaos.induction_on with
      | zero => rw [map_zero, map_zero]; exact W.zero_mem
      | add f g hf hg => rw [map_add, map_add]; exact W.add_mem hf hg
      | closed =>
        exact hW.preimage ((uncurry E a b hp).continuous.comp (chaosTerm a i).continuous)
      | term j x =>
        rw [uncurry_chaosTerm]
        exact compLp_toSpanSingleton_mem_firstChaos
          (fun ij : ι × κ ↦ Lp.prodMul (a ij.1) (b ij.2)) (i, j) x
  · refine (firstChaos_le_iff _ _ ?_).mpr fun ⟨i, j⟩ x ↦
      ⟨chaosTerm a i (chaosTerm b j x), uncurry_chaosTerm a b hp i j x⟩
    exact (uncurry E a b hp).isometry.isClosedEmbedding.isClosed_range

variable (E) in
/-- **Fubini for coefficient spaces.** Iterating two closed coefficient spaces is
isometrically equivalent to taking the closed span of all pairwise products on the
product measure space. Only the inner measure needs to be σ-finite. -/
def prodEquiv : firstChaos a (firstChaos b E) ≃ₗᵢ[𝕜]
    firstChaos (fun ij : ι × κ ↦ Lp.prodMul (a ij.1) (b ij.2)) E :=
  (uncurry E a b hp).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (range_uncurry (E := E) a b hp))

/-- The ambient class of the product equivalence is given by inverse Fubini after
including the inner coefficient space into its ambient `Lp`. -/
@[simp]
theorem coe_prodEquiv_apply (f : firstChaos a (firstChaos b E)) :
    (prodEquiv E a b hp f : Lp E p (μ.prod ν)) =
      (Lp.curryEquiv 𝕜 E μ ν hp).symm ((firstChaos b E).subtypeₗᵢ.compLpₗᵢ p μ f.val) := by
  rw [prodEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_ofEq_apply,
    LinearIsometry.equivRange_apply_coe, uncurry_apply]

/-- An iterated elementary tensor becomes the elementary tensor of the product coordinate. -/
@[simp]
theorem prodEquiv_chaosTerm (i : ι) (j : κ) (x : E) :
    prodEquiv E a b hp (chaosTerm a i (chaosTerm b j x)) =
      chaosTerm (fun ij : ι × κ ↦ Lp.prodMul (a ij.1) (b ij.2)) (i, j) x := by
  apply Subtype.ext
  rw [coe_prodEquiv_apply, ← uncurry_apply, coe_chaosTerm]
  exact uncurry_chaosTerm a b hp i j x

/-- The inverse equivalence separates the two coordinates of a product tensor. -/
@[simp]
theorem prodEquiv_symm_chaosTerm (ij : ι × κ) (x : E) :
    (prodEquiv E a b hp).symm
        (chaosTerm (fun ij : ι × κ ↦ Lp.prodMul (a ij.1) (b ij.2)) ij x) =
      chaosTerm a ij.1 (chaosTerm b ij.2 x) := by
  rw [LinearIsometryEquiv.symm_apply_eq, prodEquiv_chaosTerm]

/-- Almost every section of the image represents the corresponding inner coefficient sum. -/
theorem ae_ae_prodEquiv_apply (f : firstChaos a (firstChaos b E)) :
    ∀ᵐ s ∂μ, ∀ᵐ t ∂ν, (prodEquiv E a b hp f).val (s, t) = (f.val s).val t := by
  rw [coe_prodEquiv_apply]
  filter_upwards [Lp.ae_ae_curryEquiv_symm_apply 𝕜 hp
    ((firstChaos b E).subtypeₗᵢ.compLpₗᵢ p μ f.val),
    (firstChaos b E).subtypeₗᵢ.coeFn_compLpₗᵢ f.val] with s hs h
  rw [h] at hs
  exact hs.mono fun _ ht ↦ ht.symm

end TauCeti.firstChaos

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Bilinear complex interpolation

Let `(X₀, X₁)`, `(Y₀, Y₁)` and `(Z₀, Z₁)` be Banach couples and `0 ≤ θ ≤ 1`. Calderón's bilinear
interpolation theorem (Bergh–Löfström, Theorem 4.4.1) says that a bilinear map `T` defined on the
intersections, with values in the intersection `Z₀ ∩ Z₁` and with the two endpoint bounds

`‖T x y‖_{Z₀} ≤ M₀ ‖x‖_{X₀} ‖y‖_{Y₀}`, `‖T x y‖_{Z₁} ≤ M₁ ‖x‖_{X₁} ‖y‖_{Y₁}`,

extends to a bounded bilinear map `[X₀, X₁]_θ × [Y₀, Y₁]_θ → [Z₀, Z₁]_θ` of norm at most
`M₀ ^ (1 - θ) * M₁ ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_bilin_of_forall_inter`).

The typical application is to pointwise products. Pointwise multiplication is bounded
`H^{k,p} × H^{k,p} → H^{k,p}` on the Bessel-potential spaces of integer order `k` with `k p > n`;
interpolating two such endpoints `(k₀, p₀)` and `(k₁, p₁)` through the identification
`[H^{k₀,p₀}, H^{k₁,p₁}]_θ = H^{s,p}` gives the product on the spaces `H^{s,p}` of fractional order
in between.

The extension is described by a bilinear map `β` on the sum spaces `X₀ + X₁` and `Y₀ + Y₁`, with
values in the ambient space of `(Z₀, Z₁)` and continuous in each variable, which restricts to `T`
on the intersections. For products this is the product of the bounded continuous functions in the
sum spaces. It determines the extension: its value at `u`, `v` is `β u v`.

## Main results

* `TauCeti.CompatibleCouple.ComplexMethodSpace.exists_bilin_of_forall_inter`: **Calderón's bilinear
  interpolation theorem.**

## The argument

For elementary admissible functions `F` of `(X₀, X₁)` and `G` of `(Y₀, Y₁)`, finite sums of
functions `exp (δ z² + ω z) x` with `x` in the intersection, which are entire functions with values
in the intersections (`TauCeti.CompatibleCouple.exists_inter_of_mem_elementaryStripTraces`), the
function `z ↦ T (F z) (G z)` is an admissible function of `(Z₀, Z₁)`, and on the boundary line
`re z = j` its norm in `Z_j` is at most `M_j ‖F (j + i t)‖_{X_j} ‖G (j + i t)‖_{Y_j}`. After
multiplication by the scalar function `TauCeti.Complex.HadamardThreeLines.scaleFactor M₀ M₁`, of
modulus `M_j⁻¹` on the line `re z = j`, both boundary bounds become `‖F‖ ‖G‖`. For a fixed
elementary `G` this gives, by Calderón's density lemma, a map `[X₀, X₁]_θ → [Z₀, Z₁]_θ` of norm at
most `‖G‖`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_map_of_forall_elementaryStripTraces`). It is
linear in `G`, so it extends by density to all admissible functions of `(Y₀, Y₁)`, and it only
depends on the value `G θ`, since `β` is continuous in its second variable.

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190 (multilinear interpolation).
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, Theorem 4.4.1.
-/

public noncomputable section

open Complex Complex.HadamardThreeLines TauCeti.Complex.HadamardThreeLines
open Set
open scoped ZeroAtInfty BoundedContinuousFunction

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V]
  {C : CompatibleCouple ℂ X₀ X₁ V}

/-! ### Bilinear maps on the intersections -/

variable {Y₀ Y₁ W Z₀ Z₁ U : Type*}
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W]
  [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [NormedAddCommGroup Z₁] [NormedSpace ℂ Z₁]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [ContinuousAdd U]
  {D : CompatibleCouple ℂ Y₀ Y₁ W} {E : CompatibleCouple ℂ Z₀ Z₁ U}

/-- The inclusion of the intersection into the ambient space, which is injective. -/
private def interEmbed (E : CompatibleCouple ℂ Z₀ Z₁ U) : E.inter →L[ℂ] U :=
  E.sumSpaceEmbed ∘L E.fstToSum ∘L E.interFst

private theorem interEmbed_apply (z : E.inter) :
    interEmbed E z = E.sumSpaceEmbed (E.fstToSum (E.interFst z)) :=
  (rfl)

private theorem interEmbed_injective : Function.Injective (interEmbed E) :=
  E.sumSpaceEmbed_injective.comp (E.fstToSum_injective.comp E.interFst_injective)

/-- The hypothesis of the bilinear interpolation theorem: `β` sends the intersections to the
intersection, with the endpoint bounds `M₀` and `M₁`. -/
private abbrev InterBound (β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U) (E : CompatibleCouple ℂ Z₀ Z₁ U)
    (M₀ M₁ : ℝ) : Prop :=
  ∀ (x : C.inter) (y : D.inter), ∃ z : E.inter,
    interEmbed E z = β (C.fstToSum (C.interFst x)) (D.fstToSum (D.interFst y)) ∧
      ‖E.interFst z‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖) ∧
      ‖E.interSnd z‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖)

private theorem interEmbed_choose {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U} {M₀ M₁ : ℝ}
    (h : InterBound β E M₀ M₁) (x : C.inter) (y : D.inter) :
    interEmbed E (h x y).choose = β (C.fstToSum (C.interFst x)) (D.fstToSum (D.interFst y)) :=
  (h x y).choose_spec.1

/-- The bilinear map of the intersections given by `β`. -/
private def interBilin {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U} {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (h : InterBound β E M₀ M₁) :
    C.inter →L[ℂ] D.inter →L[ℂ] E.inter :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (fun x y ↦ (h x y).choose)
    (fun x x' y ↦ interEmbed_injective <| by
      rw [map_add (interEmbed E), interEmbed_choose, interEmbed_choose, interEmbed_choose]
      simp only [map_add, LinearMap.add_apply])
    (fun c x y ↦ interEmbed_injective <| by
      rw [map_smul (interEmbed E), interEmbed_choose, interEmbed_choose]
      simp only [map_smul, LinearMap.smul_apply])
    (fun x y y' ↦ interEmbed_injective <| by
      rw [map_add (interEmbed E), interEmbed_choose, interEmbed_choose, interEmbed_choose]
      simp only [map_add])
    (fun c x y ↦ interEmbed_injective <| by
      rw [map_smul (interEmbed E), interEmbed_choose, interEmbed_choose]
      simp only [map_smul]))
    (max M₀ M₁) fun x y ↦ by
      obtain ⟨-, h₀, h₁⟩ := (h x y).choose_spec
      simp only [LinearMap.mk₂_apply]
      rw [norm_inter, ← E.interFst_apply, ← E.interSnd_apply, max_le_iff, mul_assoc]
      exact ⟨h₀.trans (mul_le_mul (le_max_left _ _) (mul_le_mul (C.norm_interFst_le x)
          (D.norm_interFst_le y) (norm_nonneg _) (norm_nonneg _)) (by positivity)
          (hM₀.trans (le_max_left _ _))),
        h₁.trans (mul_le_mul (le_max_right _ _) (mul_le_mul (C.norm_interSnd_le x)
          (D.norm_interSnd_le y) (norm_nonneg _) (norm_nonneg _)) (by positivity)
          (hM₀.trans (le_max_left _ _)))⟩

private theorem interBilin_apply {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U} {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (h : InterBound β E M₀ M₁) (x : C.inter) (y : D.inter) :
    interBilin hM₀ h x y = (h x y).choose :=
  (rfl)

private theorem interEmbed_interBilin {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U} {M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (h : InterBound β E M₀ M₁) (x : C.inter) (y : D.inter) :
    interEmbed E (interBilin hM₀ h x y) =
      β (C.fstToSum (C.interFst x)) (D.fstToSum (D.interFst y)) := by
  rw [interBilin_apply]
  exact (h x y).choose_spec.1

private theorem norm_interFst_interBilin_le {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U}
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (h : InterBound β E M₀ M₁) (x : C.inter) (y : D.inter) :
    ‖E.interFst (interBilin hM₀ h x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖) := by
  rw [interBilin_apply]
  exact (h x y).choose_spec.2.1

private theorem norm_interSnd_interBilin_le {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U}
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (h : InterBound β E M₀ M₁) (x : C.inter) (y : D.inter) :
    ‖E.interSnd (interBilin hM₀ h x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖) := by
  rw [interBilin_apply]
  exact (h x y).choose_spec.2.2

/-- On the line `re z = 0`, the factor `scaleFactor M₀ M₁`, of modulus `M₀⁻¹`, cancels the endpoint
bound `M₀`. -/
private theorem norm_scaleFactor_smul_interFst_interBilin_le
    {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U} {M₀ M₁ : ℝ} (hM₀ : 0 < M₀)
    (h : InterBound β E M₀ M₁) (t : ℝ) (x : C.inter) (y : D.inter) :
    ‖scaleFactor M₀ M₁ (t * I) • E.interFst (interBilin hM₀.le h x y)‖ ≤
      ‖C.interFst x‖ * ‖D.interFst y‖ := by
  rw [norm_smul, norm_scaleFactor_mul_I hM₀, inv_mul_le_iff₀ hM₀]
  exact norm_interFst_interBilin_le hM₀.le h x y

/-- On the line `re z = 1`, the factor `scaleFactor M₀ M₁`, of modulus `M₁⁻¹`, cancels the endpoint
bound `M₁`. -/
private theorem norm_scaleFactor_smul_interSnd_interBilin_le
    {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U} {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h : InterBound β E M₀ M₁) (t : ℝ) (x : C.inter) (y : D.inter) :
    ‖scaleFactor M₀ M₁ (1 + t * I) • E.interSnd (interBilin hM₀.le h x y)‖ ≤
      ‖C.interSnd x‖ * ‖D.interSnd y‖ := by
  rw [norm_smul, norm_scaleFactor_one_add_mul_I hM₁, inv_mul_le_iff₀ hM₁]
  exact norm_interSnd_interBilin_le hM₀.le h x y

variable [T1Space V] [T1Space W] [T2Space U]

/-- **The strip function of a product of elementary admissible functions.** For elementary
admissible functions `G` of `(X₀, X₁)` and `H` of `(Y₀, Y₁)`, with intersection-valued forms `F`
and `K`, the function `z ↦ scaleFactor M₀ M₁ z • T (F z) (K z)` is a bounded-boundary strip function
of `(Z₀, Z₁)` whose traces have norm at most `‖H‖ * ‖G‖`. -/
private theorem exists_isBoundedStripFunction_interBilin
    {β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U} {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h : InterBound β E M₀ M₁) {θ : ℝ} (hθ : θ ∈ Icc 0 1) {G : C.stripTraces}
    (hG : G ∈ C.elementaryStripTraces) {H : D.stripTraces} (hH : H ∈ D.elementaryStripTraces) :
    ∃ (Ψ : ℂ → E.SumSpace) (g : (ℝ →ᵇ Z₀) × (ℝ →ᵇ Z₁)), E.IsBoundedStripFunction Ψ g ∧
      E.sumSpaceEmbed (Ψ θ) = β (scaleFactor M₀ M₁ θ • C.stripEval θ G) (D.stripEval θ H) ∧
      ‖g‖ ≤ ‖H‖ * ‖G‖ := by
  obtain ⟨F, hF, hFb, hF₀, hF₁, hFG⟩ := C.exists_inter_of_mem_elementaryStripTraces hG
  obtain ⟨K, hK, hKb, hK₀, hK₁, hKH⟩ := D.exists_inter_of_mem_elementaryStripTraces hH
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hFb
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.1 hKb
  set T := interBilin hM₀.le h
  set s := scaleFactor M₀ M₁
  have hs := differentiable_scaleFactor M₀ M₁
  -- the product `Φ z = T (F z) (K z)`, an entire function with values in the intersection
  set Φ : ℂ → E.inter := fun z ↦ T (F z) (K z)
  have hΦ : Differentiable ℂ Φ := by
    simpa [Φ, Function.comp_def] using (T.differentiable.comp hF).clm_apply hK
  have hc₀ : Continuous fun t : ℝ ↦ s (t * I) • E.interFst (Φ (t * I)) :=
    (hs.continuous.comp (by fun_prop)).smul
      (E.interFst.continuous.comp (hΦ.continuous.comp (by fun_prop)))
  have hc₁ : Continuous fun t : ℝ ↦ s (1 + t * I) • E.interSnd (Φ (1 + t * I)) :=
    (hs.continuous.comp (by fun_prop)).smul
      (E.interSnd.continuous.comp (hΦ.continuous.comp (by fun_prop)))
  have hb₀ (t : ℝ) : ‖s (t * I) • E.interFst (Φ (t * I))‖ ≤ ‖H‖ * ‖G‖ := by
    refine (norm_scaleFactor_smul_interFst_interBilin_le hM₀ h t _ _).trans ?_
    rw [hF₀, hK₀, mul_comm]
    exact mul_le_mul (D.norm_stripTraces_fst_apply_le H t) (C.norm_stripTraces_fst_apply_le G t)
      (norm_nonneg _) (norm_nonneg _)
  have hb₁ (t : ℝ) : ‖s (1 + t * I) • E.interSnd (Φ (1 + t * I))‖ ≤ ‖H‖ * ‖G‖ := by
    refine (norm_scaleFactor_smul_interSnd_interBilin_le hM₀ hM₁ h t _ _).trans ?_
    rw [hF₁, hK₁, mul_comm]
    exact mul_le_mul (D.norm_stripTraces_snd_apply_le H t) (C.norm_stripTraces_snd_apply_le G t)
      (norm_nonneg _) (norm_nonneg _)
  have hΦM : ∀ z ∈ verticalClosedStrip 0 1, ‖E.fstToSum (E.interFst (Φ z))‖ ≤ M₀ * (M * N) :=
    fun z hz ↦ ((E.norm_fstToSum_le _).trans (norm_interFst_interBilin_le hM₀.le h _ _)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul ((C.norm_interFst_le _).trans
        (hM _ (mem_image_of_mem _ hz))) ((D.norm_interFst_le _).trans
        (hN _ (mem_image_of_mem _ hz))) (norm_nonneg _)
        ((norm_nonneg _).trans (hM _ (mem_image_of_mem _ hz)))) hM₀.le)
  refine ⟨fun z ↦ s z • E.fstToSum (E.interFst (Φ z)),
    (.ofNormedAddCommGroup _ hc₀ _ hb₀, .ofNormedAddCommGroup _ hc₁ _ hb₁),
    ⟨(hs.smul ((E.fstToSum ∘L E.interFst).differentiable.comp hΦ)).diffContOnCl,
      isBounded_iff_forall_norm_le.2 ⟨Real.exp (|Real.log M₀| + |Real.log M₁|) * (M₀ * (M * N)),
        ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩, ?_,
    norm_prod_le_iff.2
      ⟨BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₀ (by positivity) hb₀,
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₁ (by positivity) hb₁⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [norm_smul]
    exact mul_le_mul (norm_scaleFactor_le hz) (hΦM z hz) (norm_nonneg _) (by positivity)
  · rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_smul]
  · rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_smul, E.fstToSum_interFst]
  · have hθ' : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by simpa using hθ
    beta_reduce
    rw [map_smul, ← interEmbed_apply, interEmbed_interBilin, hFG θ hθ', hKH θ hθ', map_smul,
      LinearMap.smul_apply]

/-! ### Calderón's bilinear interpolation theorem -/

namespace ComplexMethodSpace

/-- Bilinear maps into `[Z₀, Z₁]_θ` are determined by their values in the ambient space. -/
private theorem bilin_ext {θ : ℝ} {T T' : C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ →L[ℂ]
      E.ComplexMethodSpace θ}
    (h : ∀ u v, E.sumSpaceEmbed (toSum (T u v)) = E.sumSpaceEmbed (toSum (T' u v))) : T = T' :=
  ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦
    toSum_injective (E.sumSpaceEmbed_injective (h u v))

variable [CompleteSpace X₀] [CompleteSpace X₁] [CompleteSpace Y₀] [CompleteSpace Y₁]
  [CompleteSpace Z₀] [CompleteSpace Z₁]

/-- `ComplexMethodSpace.exists_bilin_of_forall_inter` for strictly positive bounds. -/
private theorem exists_bilin_of_pos {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U) (hβl : ∀ y, Continuous fun x ↦ β x y)
    (hβr : ∀ x, Continuous (β x)) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h : InterBound β E M₀ M₁) :
    ∃ T : C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ,
      ‖T‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ ∧
        ∀ u v, E.sumSpaceEmbed (toSum (T u v)) = β (toSum u) (toSum v) := by
  set c := scaleFactor M₀ M₁ θ
  set S := D.elementaryStripTraces
  -- for elementary `H`, the map `u ↦ β (c u) (H θ)` of `[X₀, X₁]_θ` into `[Z₀, Z₁]_θ`
  have hex (H : S) : ∃ A : C.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ,
      ‖A‖ ≤ ‖H‖ ∧ ∀ u, E.sumSpaceEmbed (toSum (A u)) = β (c • toSum u) (D.stripEval θ H) :=
    exists_map_of_forall_elementaryStripTraces hθ
      ⟨β.flip (D.stripEval θ H) ∘ₗ (c • LinearMap.id), (hβl _).comp (continuous_const_smul c)⟩
      (norm_nonneg H) fun _ hG ↦ exists_isBoundedStripFunction_interBilin hM₀ hM₁ h hθ hG H.property
  choose φ hφn hφ using hex
  have hJ (A A' : C.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ)
      (hA : ∀ u, E.sumSpaceEmbed (toSum (A u)) = E.sumSpaceEmbed (toSum (A' u))) : A = A' :=
    ContinuousLinearMap.ext fun u ↦ toSum_injective (E.sumSpaceEmbed_injective (hA u))
  -- `φ` is linear in `H`; extend it from the dense subspace `S` by continuity
  have hdense : DenseRange (Subtype.val : S → D.stripTraces) := by
    simpa [DenseRange] using D.dense_elementaryStripTraces
  set Φ := LinearMap.extendOfNorm (𝕜 := ℂ) (σ₁₂ := RingHom.id ℂ) (E := S)
    (Eₗ := D.stripTraces) (F := C.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ)
    ⟨⟨φ, fun H H' ↦ hJ _ _ fun u ↦ by simp [hφ]⟩, fun a H ↦ hJ _ _ fun u ↦ by simp [hφ]⟩
    ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hΦ (H : S) : Φ H = φ H :=
    LinearMap.extendOfNorm_eq hdense ⟨1, fun H ↦ by rw [one_mul]; exact hφn H⟩ H
  have hΦn (g : D.stripTraces) : ‖Φ g‖ ≤ 1 * ‖g‖ :=
    LinearMap.norm_extendOfNorm_apply_le hdense 1 (fun H ↦ by rw [one_mul]; exact hφn H) g
  -- the extension only depends on the value at `θ`, since `β` is continuous in its second variable
  have hΦβ (g : D.stripTraces) (u : C.ComplexMethodSpace θ) :
      E.sumSpaceEmbed (toSum (Φ g u)) = β (c • toSum u) (D.stripEval θ g) :=
    hdense.induction_on g (isClosed_eq (E.sumSpaceEmbed.continuous.comp (toSum.continuous.comp
      ((ContinuousLinearMap.apply ℂ _ u).continuous.comp Φ.continuous)))
      ((hβr _).comp (D.stripEval θ).continuous)) fun H ↦ by rw [hΦ]; exact hφ H u
  have hlift (g : D.stripTraces) (hg : D.stripEval θ g = 0) : Φ g = 0 := hJ _ _ fun u ↦ by
    rw [hΦβ, hg, map_zero]
    simp
  have hΦ'n : ‖lift Φ hlift‖ ≤ 1 := opNorm_le_of_norm_apply_mk_le zero_le_one fun g ↦ by
    rw [lift_mk]; exact hΦn g
  refine ⟨(c⁻¹ • lift Φ hlift).flip, ?_, fun u v ↦ ?_⟩
  · rw [ContinuousLinearMap.opNorm_flip]
    refine (ContinuousLinearMap.opNorm_smul_le c⁻¹ (lift Φ hlift)).trans ?_
    rw [norm_inv, ← inv_eq_of_mul_eq_one_right (norm_scaleFactor_mul_rpow hM₀ hM₁ θ)]
    exact mul_le_of_le_one_right (by positivity) hΦ'n
  · obtain ⟨g, rfl⟩ := mk_surjective v
    have hc : c ≠ 0 := scaleFactor_ne_zero M₀ M₁ θ
    simp only [ContinuousLinearMap.flip_apply, FunLike.coe_smul, Pi.smul_apply, lift_mk, map_smul,
      hΦβ, toSum_mk, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Calderón's bilinear interpolation theorem** (Bergh–Löfström, Theorem 4.4.1). Let
`(X₀, X₁)`, `(Y₀, Y₁)` and `(Z₀, Z₁)` be Banach couples, the third in a Hausdorff ambient space
`U`, and `0 ≤ θ ≤ 1`. Let `β : (X₀ + X₁) × (Y₀ + Y₁) → U` be bilinear and continuous in each
variable, and suppose that for `x ∈ X₀ ∩ X₁` and `y ∈ Y₀ ∩ Y₁` the value `β x y` lies in
`Z₀ ∩ Z₁`, with

`‖β x y‖_{Z₀} ≤ M₀ ‖x‖_{X₀} ‖y‖_{Y₀}` and `‖β x y‖_{Z₁} ≤ M₁ ‖x‖_{X₁} ‖y‖_{Y₁}`.

Then `β` restricts to a bounded bilinear map `[X₀, X₁]_θ × [Y₀, Y₁]_θ → [Z₀, Z₁]_θ` of norm at
most `M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem exists_bilin_of_forall_inter {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (β : C.SumSpace →ₗ[ℂ] D.SumSpace →ₗ[ℂ] U) (hβl : ∀ y, Continuous fun x ↦ β x y)
    (hβr : ∀ x, Continuous (β x)) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h : ∀ (x : C.inter) (y : D.inter), ∃ z : E.inter,
      E.sumSpaceEmbed (E.fstToSum (E.interFst z)) =
          β (C.fstToSum (C.interFst x)) (D.fstToSum (D.interFst y)) ∧
        ‖E.interFst z‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖) ∧
        ‖E.interSnd z‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖)) :
    ∃ T : C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ,
      ‖T‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ ∧
        ∀ u v, E.sumSpaceEmbed (toSum (T u v)) = β (toSum u) (toSum v) := by
  -- the bounds `M₀ + ε` and `M₁ + ε` are strictly positive for `ε > 0`
  have hε (ε : ℝ) (hε : 0 < ε) : InterBound β E (M₀ + ε) (M₁ + ε) := fun x y ↦ by
    obtain ⟨z, hz, h₀, h₁⟩ := h x y
    exact ⟨z, (interEmbed_apply z).trans hz, h₀.trans (by gcongr; linarith),
      h₁.trans (by gcongr; linarith)⟩
  obtain ⟨T, -, hT⟩ := exists_bilin_of_pos hθ β hβl hβr (by linarith) (by linarith) (hε 1 one_pos)
  -- every positive pair of bounds gives the same map, which is determined by `β`
  refine ⟨T, ?_, hT⟩
  simpa using le_rpow_mul_rpow_mul_of_forall_pos (C := 1) hθ fun ε hε' ↦ by
    obtain ⟨T', hT'n, hT'⟩ :=
      exists_bilin_of_pos hθ β hβl hβr (by linarith) (by linarith) (hε ε hε')
    rw [bilin_ext (T := T) (T' := T') fun u v ↦ by rw [hT, hT'], mul_one]
    exact hT'n

end ComplexMethodSpace

end TauCeti.CompatibleCouple

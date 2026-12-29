/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.Topology.Algebra.Group.Height

/-!
# Functions of uniform moderate growth

Let `G` be the archimedean group, `D` the group of finite adelic points and `H` a height on
`G × D`. A smooth function `f` of finite level has *uniform moderate growth* if a single
exponent `N` bounds all its derivatives: for every `u` in the enveloping algebra `U(𝔤)` of the
complexified Lie algebra there is a constant `C` with `‖R(u) f x‖ ≤ C * H x ^ N` for all `x`.
Moderate growth of `f` alone does not bound its derivatives, and moderate growth of each `R(u) f`
separately does not give a common exponent.

For a subgroup `Γ` of `G × D`, the functions of uniform moderate growth which are left invariant
under `Γ` form the space `uniformModerateGrowth I H Γ`. If `Γ` is the group of rational points of a
reductive group this is the space `𝒯([G])` of Beuzart-Plessis, Chaudouard and Zydor. It is the
union of the subspaces `uniformGrowthStage I H Γ J N` of functions with a fixed level `J` and a
fixed exponent `N`. The exponents are arbitrary real numbers; a negative exponent is a condition
of decay.

## Main definitions

* `TauCeti.adelicSmoothFunctions.uniformGrowth H N`: the functions all of whose derivatives are
  bounded by multiples of `H ^ N`.
* `TauCeti.adelicSmoothFunctions.uniformGrowthStage I H Γ J N`: those of level `J` which are left
  invariant under `Γ`.
* `TauCeti.adelicSmoothFunctions.uniformModerateGrowth I H Γ`: the functions of uniform moderate
  growth which are left invariant under `Γ`.

## Main results

* `TauCeti.adelicSmoothFunctions.representation_mem_uniformModerateGrowth`,
  `TauCeti.adelicSmoothFunctions.rightTranslate_mem_uniformModerateGrowth`: the space is stable
  under the enveloping algebra and under right translation.
* `TauCeti.adelicSmoothFunctions.uniformModerateGrowth_congr`: polynomially equivalent heights
  define the same space.
* `TauCeti.adelicSmoothFunctions.mem_uniformGrowth_of_span_eq_top`: it suffices to bound the
  derivatives along a spanning family of the enveloping algebra.
* `TauCeti.adelicSmoothFunctions.algebraMap_mem_uniformModerateGrowth`: constants have uniform
  moderate growth.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8, p. 18.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H H' : G × D → ℝ} {N N' : ℝ} {Γ Γ' : Subgroup (G × D)} {J J' : Subgroup D}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### A common exponent for all derivatives -/

variable (I) in
/-- The smooth functions `f` of finite level all of whose derivatives `R(u) f`, for `u` in the
enveloping algebra, are bounded by multiples of `H ^ N`. The multiple may depend on `u`, but the
exponent does not. -/
def uniformGrowth (H : G × D → ℝ) (N : ℝ) : Submodule ℂ (adelicSmoothFunctions I G D) where
  carrier := {f | ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G), ∃ C : ℝ,
    ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u f).val x‖ ≤ C * H x ^ N}
  add_mem' {f g} hf hg u := by
    obtain ⟨C, hC⟩ := hf u
    obtain ⟨C', hC'⟩ := hg u
    refine ⟨C + C', fun x ↦ ?_⟩
    rw [map_add, Subalgebra.coe_add, Pi.add_apply, add_mul]
    exact norm_add_le_of_le (hC x) (hC' x)
  zero_mem' u := ⟨0, fun x ↦ by simp⟩
  smul_mem' c f hf u := by
    obtain ⟨C, hC⟩ := hf u
    refine ⟨‖c‖ * C, fun x ↦ ?_⟩
    rw [map_smul, Subalgebra.coe_smul, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

theorem mem_uniformGrowth {f : adelicSmoothFunctions I G D} :
    f ∈ uniformGrowth I H N ↔
      ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G), ∃ C : ℝ,
        ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u f).val x‖ ≤ C * H x ^ N :=
  Iff.rfl

/-- It suffices to bound the derivatives along a family spanning the enveloping algebra, for
instance along the monomials in a basis of the Lie algebra. -/
theorem mem_uniformGrowth_of_span_eq_top {κ : Type*}
    {v : κ → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)}
    (hv : Submodule.span ℂ (Set.range v) = ⊤) {f : adelicSmoothFunctions I G D}
    (hf : ∀ k, ∃ C : ℝ,
      ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) (v k) f).val x‖ ≤ C * H x ^ N) :
    f ∈ uniformGrowth I H N := fun u ↦ by
  induction hv.ge (Submodule.mem_top (x := u)) using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    exact hf k
  | zero => exact ⟨0, fun x ↦ by simp⟩
  | add u w _ _ hu hw =>
    obtain ⟨C, hC⟩ := hu
    obtain ⟨C', hC'⟩ := hw
    refine ⟨C + C', fun x ↦ ?_⟩
    rw [map_add, LinearMap.add_apply, Subalgebra.coe_add, Pi.add_apply, add_mul]
    exact norm_add_le_of_le (hC x) (hC' x)
  | smul c u _ hu =>
    obtain ⟨C, hC⟩ := hu
    refine ⟨‖c‖ * C, fun x ↦ ?_⟩
    rw [map_smul, LinearMap.smul_apply, Subalgebra.coe_smul, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- If a power of `H` is bounded by a multiple of a power of `H'`, uniform growth with respect to
the first implies uniform growth with respect to the second. -/
theorem uniformGrowth_le (hH : ∀ x, 0 ≤ H x) {C : ℝ} (h : ∀ x, H x ^ N ≤ C * H' x ^ N') :
    uniformGrowth I H N ≤ uniformGrowth (D := D) I H' N' := fun f hf u ↦ by
  obtain ⟨B, hB⟩ := hf u
  refine ⟨max B 0 * C, fun x ↦ (hB x).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.rpow_nonneg (hH x) N)).trans
    (mul_le_mul_of_nonneg_left (h x) (le_max_right B 0))

/-- For a height at least one, the condition is weaker for a larger exponent. -/
theorem uniformGrowth_mono (hH : ∀ x, 1 ≤ H x) : Monotone (uniformGrowth (D := D) I H) :=
  fun _ _ h ↦ uniformGrowth_le (fun x ↦ zero_le_one.trans (hH x)) (C := 1) fun x ↦ by
    simpa using Real.rpow_le_rpow_of_exponent_le (hH x) h

/-- All derivatives of a function in `uniformGrowth I H N` satisfy the same growth condition. -/
theorem representation_mem_uniformGrowth {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowth I H N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ uniformGrowth I H N := fun v ↦ by
  simpa only [map_mul, mul_apply_eq_comp] using hf (v * u)

/-- A derivative of a function in `uniformGrowth I H N` has moderate growth. -/
theorem hasModerateGrowth_representation (hH : ∀ x, 1 ≤ H x) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowth I H N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    HasModerateGrowth H (representation ℂ _ (adelicSmoothFunctions I G D) u f).val := by
  obtain ⟨C, hC⟩ := uniformGrowth_mono hH (le_max_left N 0) hf u
  refine hasModerateGrowth_iff.2
    ⟨max N 0, le_max_right _ _, max C 0, le_max_right _ _, fun x ↦ (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (zero_le_one.trans (hH x)) _)

/-- Constants lie in `uniformGrowth I H N` if `H ^ N` is bounded below by a positive constant, for
instance if `1 ≤ H` and `0 ≤ N`. -/
theorem algebraMap_mem_uniformGrowth {C : ℝ} (h : ∀ x, 1 ≤ C * H x ^ N) (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ uniformGrowth I H N := fun u ↦ by
  rw [representation_algebraMap]
  refine ⟨‖UniversalEnvelopingAlgebra.lift ℂ
    (0 : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ ℂ) u • c‖ * C, fun x ↦ ?_⟩
  rw [Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Pi.smul_apply, Pi.algebraMap_apply,
    Algebra.algebraMap_self_apply, mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _) (h x)

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

/-- Right translation by `y` preserves uniform growth if it changes the powers of the height by a
bounded factor. -/
theorem rightTranslate_mem_uniformGrowth (hH : ∀ x, 0 ≤ H x) (y : G × D) {C : ℝ}
    (hy : ∀ x, H (x * y) ^ N ≤ C * H' x ^ N') {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowth I H N) : rightTranslate I G D y f ∈ uniformGrowth I H' N' := fun u ↦ by
  obtain ⟨B, hB⟩ := hf (UniversalEnvelopingAlgebra.map ℂ
    ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u)
  refine ⟨max B 0 * C, fun x ↦ ?_⟩
  rw [representation_rightTranslate, rightTranslate_apply, mul_assoc]
  exact (hB (x * y)).trans <| (mul_le_mul_of_nonneg_right (le_max_left B 0)
    (Real.rpow_nonneg (hH _) N)).trans (mul_le_mul_of_nonneg_left (hy x) (le_max_right B 0))

end Translation

/-! ### Fixed level and exponent -/

variable (I) in
/-- The smooth functions on `G × D` of level `J` which are left invariant under `Γ` and all of
whose derivatives are bounded by multiples of `H ^ N`. -/
def uniformGrowthStage (H : G × D → ℝ) (Γ : Subgroup (G × D)) (J : Subgroup D) (N : ℝ) :
    Submodule ℂ (adelicSmoothFunctions I G D) :=
  (level I G J).toSubmodule.comap (adelicSmoothFunctions I G D).val.toLinearMap ⊓
    (leftInvariant I Γ ⊓ uniformGrowth I H N)

theorem mem_uniformGrowthStage {f : adelicSmoothFunctions I G D} :
    f ∈ uniformGrowthStage I H Γ J N ↔
      f.val ∈ level I G J ∧ f ∈ leftInvariant I Γ ∧ f ∈ uniformGrowth I H N :=
  Iff.rfl

/-- The stages increase if the level or the group `Γ` shrinks, or if the weight `H ^ N` grows up
to a constant factor. -/
theorem uniformGrowthStage_le (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J) (hH : ∀ x, 0 ≤ H x) {C : ℝ}
    (h : ∀ x, H x ^ N ≤ C * H' x ^ N') :
    uniformGrowthStage I H Γ J N ≤ uniformGrowthStage I H' Γ' J' N' := fun _ hf ↦
  ⟨level_antitone hJ hf.1, mem_leftInvariant_iff.2 fun γ hγ ↦
    mem_leftInvariant_iff.1 hf.2.1 γ (hΓ hγ), uniformGrowth_le hH h hf.2.2⟩

/-- The stages are stable under the enveloping algebra. -/
theorem representation_mem_uniformGrowthStage {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowthStage I H Γ J N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ uniformGrowthStage I H Γ J N :=
  ⟨representation_mem_level hf.1 u, representation_mem_leftInvariant hf.2.1 u,
    representation_mem_uniformGrowth hf.2.2 u⟩

/-- Right translation by `y` maps the stage of level `J` to that of level `y_f J y_f⁻¹`, where
`y_f` is the finite component. -/
theorem rightTranslate_mem_uniformGrowthStage [ContinuousConstSMul (ConjAct D) D]
    (hH : ∀ x, 0 ≤ H x) (y : G × D) {C : ℝ} (hy : ∀ x, H (x * y) ^ N ≤ C * H' x ^ N')
    {f : adelicSmoothFunctions I G D} (hf : f ∈ uniformGrowthStage I H Γ J N) :
    rightTranslate I G D y f ∈ uniformGrowthStage I H' Γ (MulAut.conj y.2 • J) N' :=
  ⟨rightTranslate_mem_level hf.1 y, rightTranslate_mem_leftInvariant hf.2.1 y,
    rightTranslate_mem_uniformGrowth hH y hy hf.2.2⟩

/-! ### Uniform moderate growth -/

variable (I) in
/-- The functions of **uniform moderate growth** which are left invariant under `Γ`: smooth
functions `f` of finite level such that one exponent `N` bounds all derivatives `R(u) f` by
multiples of `H ^ N`. -/
def uniformModerateGrowth (H : G × D → ℝ) (Γ : Subgroup (G × D)) :
    Submodule ℂ (adelicSmoothFunctions I G D) :=
  leftInvariant I Γ ⊓ ⨆ N : ℝ, uniformGrowth I H N

theorem mem_uniformModerateGrowth (hH : ∀ x, 1 ≤ H x) {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowth I H Γ ↔ f ∈ leftInvariant I Γ ∧ ∃ N : ℝ, f ∈ uniformGrowth I H N := by
  rw [uniformModerateGrowth, Submodule.mem_inf,
    Submodule.mem_iSup_of_directed _ (uniformGrowth_mono hH).directed_le]

/-- Uniform moderate growth can be tested with natural exponents. -/
theorem mem_uniformModerateGrowth_iff_nat (hH : ∀ x, 1 ≤ H x) {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowth I H Γ ↔
      f ∈ leftInvariant I Γ ∧ ∃ N : ℕ, f ∈ uniformGrowth I H N := by
  rw [mem_uniformModerateGrowth hH]
  refine and_congr_right fun _ ↦ ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨N, hN⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge N
  exact ⟨n, uniformGrowth_mono hH hn hN⟩

/-- **The space of functions of uniform moderate growth is the union of its stages.** -/
theorem mem_uniformModerateGrowth_iff_exists_stage (hH : ∀ x, 1 ≤ H x)
    {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowth I H Γ ↔
      ∃ (J : OpenSubgroup D) (N : ℝ), f ∈ uniformGrowthStage I H Γ J.toSubgroup N := by
  rw [mem_uniformModerateGrowth hH]
  constructor
  · rintro ⟨hΓ, N, hN⟩
    obtain ⟨J, hJ⟩ := mem_iff.1 f.property
    exact ⟨J, N, hJ, hΓ, hN⟩
  · rintro ⟨J, N, -, hΓ, hN⟩
    exact ⟨hΓ, N, hN⟩

theorem uniformGrowthStage_le_uniformModerateGrowth :
    uniformGrowthStage I H Γ J N ≤ uniformModerateGrowth I H Γ := fun _ hf ↦
  ⟨hf.2.1, le_iSup (uniformGrowth I H) N hf.2.2⟩

/-- Every derivative of a function of uniform moderate growth has moderate growth. -/
theorem hasModerateGrowth_of_mem_uniformModerateGrowth (hH : ∀ x, 1 ≤ H x)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ uniformModerateGrowth I H Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    HasModerateGrowth H (representation ℂ _ (adelicSmoothFunctions I G D) u f).val := by
  obtain ⟨-, N, hN⟩ := (mem_uniformModerateGrowth hH).1 hf
  exact hasModerateGrowth_representation hH hN u

/-- Constants have uniform moderate growth. -/
theorem algebraMap_mem_uniformModerateGrowth (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ uniformModerateGrowth I H Γ :=
  ⟨algebraMap_mem_leftInvariant Γ c, Submodule.mem_iSup_of_mem 0 <|
    algebraMap_mem_uniformGrowth (C := 1) (fun x ↦ by simp) c⟩

/-- The enveloping algebra preserves uniform moderate growth, without a change of the exponent. -/
theorem representation_mem_uniformModerateGrowth {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformModerateGrowth I H Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ uniformModerateGrowth I H Γ := by
  have h : ⨆ N : ℝ, uniformGrowth I H N ≤ (⨆ N : ℝ, uniformGrowth I H N).comap
      (representation ℂ _ (adelicSmoothFunctions I G D) u) :=
    iSup_le fun N _ hg ↦ Submodule.mem_iSup_of_mem N (representation_mem_uniformGrowth hg u)
  exact ⟨representation_mem_leftInvariant hf.1 u, h hf.2⟩

/-- If `H` is polynomially bounded by `H'`, a function of uniform moderate growth with respect to
`H` has uniform moderate growth with respect to `H'`. -/
theorem uniformModerateGrowth_le_of_hasModerateGrowth (hH : ∀ x, 1 ≤ H x) (hH' : ∀ x, 0 ≤ H' x)
    (h : HasModerateGrowth H' H) :
    uniformModerateGrowth I H Γ ≤ uniformModerateGrowth I H' Γ := fun f hf ↦ by
  obtain ⟨hΓ, N, hN⟩ := (mem_uniformModerateGrowth hH).1 hf
  obtain ⟨n, -, C, hC, hn⟩ := hasModerateGrowth_iff.1 h
  have h₀ x := zero_le_one.trans (hH x)
  refine ⟨hΓ, Submodule.mem_iSup_of_mem (n * max N 0) <| uniformGrowth_le h₀
    (C := C ^ max N 0) (fun x ↦ ?_) (uniformGrowth_mono hH (le_max_left N 0) hN)⟩
  rw [Real.rpow_mul (hH' x), ← Real.mul_rpow hC (Real.rpow_nonneg (hH' x) n)]
  exact Real.rpow_le_rpow (h₀ x) ((Real.le_norm_self _).trans (hn x)) (le_max_right N 0)

/-- **Polynomially equivalent heights define the same functions of uniform moderate growth.** -/
theorem uniformModerateGrowth_congr (hH : ∀ x, 1 ≤ H x) (hH' : ∀ x, 1 ≤ H' x)
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    uniformModerateGrowth I H Γ = uniformModerateGrowth I H' Γ :=
  le_antisymm
    (uniformModerateGrowth_le_of_hasModerateGrowth hH (fun x ↦ zero_le_one.trans (hH' x)) h)
    (uniformModerateGrowth_le_of_hasModerateGrowth hH' (fun x ↦ zero_le_one.trans (hH x)) h')

/-- Right translation preserves uniform moderate growth. -/
theorem rightTranslate_mem_uniformModerateGrowth [ContinuousConstSMul (ConjAct D) D]
    (H : GroupHeight (G × D)) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformModerateGrowth I H Γ) (y : G × D) :
    rightTranslate I G D y f ∈ uniformModerateGrowth I H Γ := by
  obtain ⟨hΓ, N, hN⟩ := (mem_uniformModerateGrowth H.one_le).1 hf
  obtain ⟨C, -, hC⟩ := H.exists_rpow_mul_le N y
  exact (mem_uniformModerateGrowth H.one_le).2 ⟨rightTranslate_mem_leftInvariant hΓ y, N,
    rightTranslate_mem_uniformGrowth H.nonneg y hC hN⟩

end TauCeti.adelicSmoothFunctions

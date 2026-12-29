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

/-- The functions bounded in norm by a multiple of the weight `w`. -/
private def boundedBy {X : Type*} (w : X → ℝ) : Submodule ℂ (X → ℂ) where
  carrier := {g | ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C * w x}
  add_mem' := by
    rintro g g' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun x ↦ ?_⟩
    rw [Pi.add_apply, add_mul]
    exact norm_add_le_of_le (hC x) (hC' x)
  zero_mem' := ⟨0, fun x ↦ by simp⟩
  smul_mem' := by
    rintro c g ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun x ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

private theorem mem_boundedBy {X : Type*} {w : X → ℝ} {g : X → ℂ} :
    g ∈ boundedBy w ↔ ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C * w x :=
  Iff.rfl

/-- A bound by a multiple of a nonnegative weight `a` gives one by a multiple of `b` if `a` is
bounded by a multiple of `b`. -/
private theorem exists_norm_le_mul_of_le {X : Type*} {g : X → ℂ} {a b : X → ℝ}
    (ha : ∀ x, 0 ≤ a x) {C : ℝ} (hab : ∀ x, a x ≤ C * b x) (hg : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B * a x) :
    ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B * b x := by
  obtain ⟨B, hB⟩ := hg
  refine ⟨max B 0 * C, fun x ↦ (hB x).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_max_left B 0) (ha x)).trans
    (mul_le_mul_of_nonneg_left (hab x) (le_max_right B 0))

variable (I) in
/-- The smooth functions `f` of finite level all of whose derivatives `R(u) f`, for `u` in the
enveloping algebra, are bounded by multiples of `H ^ N`. The multiple may depend on `u`, but the
exponent does not. -/
def uniformGrowth (H : G × D → ℝ) (N : ℝ) : Submodule ℂ (adelicSmoothFunctions I G D) :=
  ⨅ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
    (boundedBy fun x ↦ H x ^ N).comap ((adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ
      representation ℂ _ (adelicSmoothFunctions I G D) u)

theorem mem_uniformGrowth {f : adelicSmoothFunctions I G D} :
    f ∈ uniformGrowth I H N ↔
      ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G), ∃ C : ℝ,
        ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u f).val x‖ ≤ C * H x ^ N := by
  simp [uniformGrowth, Submodule.mem_iInf, mem_boundedBy]

/-- It suffices to bound the derivatives along a family spanning the enveloping algebra, for
instance along the monomials in a basis of the Lie algebra. -/
theorem mem_uniformGrowth_of_span_eq_top {κ : Type*}
    {v : κ → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)}
    (hv : Submodule.span ℂ (Set.range v) = ⊤) {f : adelicSmoothFunctions I G D}
    (hf : ∀ k, ∃ C : ℝ,
      ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) (v k) f).val x‖ ≤ C * H x ^ N) :
    f ∈ uniformGrowth I H N := by
  -- The elements `u` for which `R(u) f` is bounded by a multiple of `H ^ N` form a subspace.
  let S := (boundedBy fun x ↦ H x ^ N).comap ((adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ
    LinearMap.applyₗ f ∘ₗ
      (representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D)).toLinearMap)
  have hS : Submodule.span ℂ (Set.range v) ≤ S :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun k ↦ by simpa [S, mem_boundedBy] using hf k
  refine mem_uniformGrowth.2 fun u ↦ ?_
  simpa [S, mem_boundedBy] using hS (hv.ge (Submodule.mem_top (x := u)))

/-- If a power of `H` is bounded by a multiple of a power of `H'`, uniform growth with respect to
the first implies uniform growth with respect to the second. -/
theorem uniformGrowth_le (hH : ∀ x, 0 ≤ H x) {C : ℝ} (h : ∀ x, H x ^ N ≤ C * H' x ^ N') :
    uniformGrowth I H N ≤ uniformGrowth (D := D) I H' N' := fun _ hf ↦
  mem_uniformGrowth.2 fun u ↦ exists_norm_le_mul_of_le (fun x ↦ Real.rpow_nonneg (hH x) N) h
    (mem_uniformGrowth.1 hf u)

/-- For a height at least one, the condition is weaker for a larger exponent. -/
theorem uniformGrowth_mono (hH : ∀ x, 1 ≤ H x) : Monotone (uniformGrowth (D := D) I H) :=
  fun _ _ h ↦ uniformGrowth_le (fun x ↦ zero_le_one.trans (hH x)) (C := 1) fun x ↦ by
    simpa using Real.rpow_le_rpow_of_exponent_le (hH x) h

/-- All derivatives of a function in `uniformGrowth I H N` satisfy the same growth condition. -/
theorem representation_mem_uniformGrowth {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowth I H N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ uniformGrowth I H N :=
  mem_uniformGrowth.2 fun v ↦ by
    simpa only [map_mul, mul_apply_eq_comp] using mem_uniformGrowth.1 hf (v * u)

/-- A derivative of a function in `uniformGrowth I H N` has moderate growth. -/
theorem hasModerateGrowth_representation (hH : ∀ x, 1 ≤ H x) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowth I H N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    HasModerateGrowth H (representation ℂ _ (adelicSmoothFunctions I G D) u f).val := by
  obtain ⟨C, hC⟩ := mem_uniformGrowth.1 (uniformGrowth_mono hH (le_max_left N 0) hf) u
  refine hasModerateGrowth_iff.2
    ⟨max N 0, le_max_right _ _, max C 0, le_max_right _ _, fun x ↦ (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (zero_le_one.trans (hH x)) _)

/-- Constants lie in `uniformGrowth I H N` if `H ^ N` is bounded below by a positive constant, for
instance if `1 ≤ H` and `0 ≤ N`. -/
theorem algebraMap_mem_uniformGrowth {C : ℝ} (h : ∀ x, 1 ≤ C * H x ^ N) (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ uniformGrowth I H N := by
  refine mem_uniformGrowth.2 fun u ↦ ⟨‖Coalgebra.counit (R := ℂ) u • c‖ * C, fun x ↦ ?_⟩
  rw [representation_algebraMap]
  rw [Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Pi.smul_apply, Pi.algebraMap_apply,
    Algebra.algebraMap_self_apply, mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _) (h x)

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

/-- Right translation by `y` preserves uniform growth if it changes the powers of the height by a
bounded factor. -/
theorem rightTranslate_mem_uniformGrowth (hH : ∀ x, 0 ≤ H x) (y : G × D) {C : ℝ}
    (hy : ∀ x, H (x * y) ^ N ≤ C * H' x ^ N') {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowth I H N) : rightTranslate I G D y f ∈ uniformGrowth I H' N' := by
  refine mem_uniformGrowth.2 fun u ↦
    exists_norm_le_mul_of_le (fun x ↦ Real.rpow_nonneg (hH (x * y)) N) hy ?_
  obtain ⟨B, hB⟩ := mem_uniformGrowth.1 hf (UniversalEnvelopingAlgebra.map ℂ
    ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u)
  refine ⟨B, fun x ↦ ?_⟩
  rw [representation_rightTranslate, rightTranslate_apply]
  exact hB (x * y)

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

/-- For a height at least one, the stages increase if the level or the group `Γ` shrinks, or if the
exponent grows. -/
theorem uniformGrowthStage_mono (hH : ∀ x, 1 ≤ H x) (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J) (hN : N ≤ N') :
    uniformGrowthStage I H Γ J N ≤ uniformGrowthStage I H Γ' J' N' := fun _ hf ↦
  uniformGrowthStage_le hΓ hJ (fun x ↦ zero_le_one.trans (hH x)) (C := 1)
    (fun x ↦ by simpa using Real.rpow_le_rpow_of_exponent_le (hH x) hN) hf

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
/-- The functions of **uniform moderate growth** which are left invariant under `Γ`: the left
`Γ`-invariant functions in the span of the spaces `uniformGrowth I H N`, for all real exponents `N`.
If `1 ≤ H`, in particular if `H` is a height, these are the left `Γ`-invariant smooth functions `f`
of finite level such that one exponent `N` bounds all derivatives `R(u) f` by multiples of `H ^ N`
(`mem_uniformModerateGrowth`). For other `H` a sum of functions with different exponents need not
have a common one. -/
def uniformModerateGrowth (H : G × D → ℝ) (Γ : Subgroup (G × D)) :
    Submodule ℂ (adelicSmoothFunctions I G D) :=
  leftInvariant I Γ ⊓ ⨆ N : ℝ, uniformGrowth I H N

/-- For a height at least one, a function has uniform moderate growth if and only if one exponent
bounds all its derivatives. -/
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
theorem hasModerateGrowth_representation_of_mem_uniformModerateGrowth (hH : ∀ x, 1 ≤ H x)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ uniformModerateGrowth I H Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    HasModerateGrowth H (representation ℂ _ (adelicSmoothFunctions I G D) u f).val := by
  obtain ⟨-, N, hN⟩ := (mem_uniformModerateGrowth hH).1 hf
  exact hasModerateGrowth_representation hH hN u

/-- Constants have uniform moderate growth. -/
@[simp]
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
  obtain ⟨C, -, hC⟩ := H.exists_mul_rpow_le N y
  exact (mem_uniformModerateGrowth H.one_le).2 ⟨rightTranslate_mem_leftInvariant hΓ y, N,
    rightTranslate_mem_uniformGrowth H.nonneg y hC hN⟩

end TauCeti.adelicSmoothFunctions

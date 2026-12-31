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
reductive group and `H` is polynomially equivalent to the height of Beuzart-Plessis, Chaudouard and
Zydor, this is their space `𝒯([G])`; polynomially equivalent heights define the same space
(`uniformModerateGrowth_congr`). For a height `H` it is the union of the subspaces
`uniformGrowthStage I H Γ J N` of functions with a fixed level `J` and a fixed exponent `N`. The
exponents are arbitrary real numbers. Without the invariance a negative exponent is a condition of
decay; with it the stages of negative exponent are zero as soon as `H` is unbounded on every orbit
`Γ x`.

## Main definitions

* `TauCeti.adelicSmoothFunctions.uniformGrowth I H N`: the functions all of whose derivatives are
  `O(H ^ N)` on `G × D`; for `0 ≤ H` this means bounded by multiples of `H ^ N`.
* `TauCeti.adelicSmoothFunctions.uniformGrowthStage I H Γ J N`: those of level `J` which are left
  invariant under `Γ`.
* `TauCeti.adelicSmoothFunctions.uniformModerateGrowth I H Γ`: the functions of uniform moderate
  growth which are left invariant under `Γ`.
* `TauCeti.adelicSmoothFunctions.uniformModerateGrowthSubrepresentation I Γ K`,
  `TauCeti.adelicSmoothFunctions.uniformModerateGrowthFiniteSubrepresentation I Γ K`: the same
  space for a height `K`, as a representation of `G × D` and of `D` by right translation.

## Main results

* `TauCeti.adelicSmoothFunctions.representation_mem_uniformModerateGrowth`,
  `TauCeti.adelicSmoothFunctions.rightTranslate_mem_uniformModerateGrowth`: the space is stable
  under the enveloping algebra and, for a height, under right translation.
* `TauCeti.adelicSmoothFunctions.uniformModerateGrowth_congr`: polynomially equivalent heights
  define the same space.
* `TauCeti.adelicSmoothFunctions.mem_uniformGrowth_of_span_eq_top`: it suffices to bound the
  derivatives along a spanning family of the enveloping algebra.
* `TauCeti.adelicSmoothFunctions.algebraMap_mem_uniformModerateGrowth`: constants have uniform
  moderate growth.
* `TauCeti.adelicSmoothFunctions.exists_norm_derivedAction_pow_le`: the iterated derivatives of `f`
  along `X` are bounded by multiples of `‖X‖ ^ n * H ^ N`, with constants that do not depend on `X`.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §§2.5.7–2.5.8, p. 18.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.adelicSmoothFunctions

open Asymptotics Filter TauCeti.UniversalEnvelopingAlgebra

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
enveloping algebra, are `O(H ^ N)` on the whole of `G × D`. The implied constant may depend on `u`,
but the exponent does not. -/
def uniformGrowth (H : G × D → ℝ) (N : ℝ) : Submodule ℂ (adelicSmoothFunctions I G D) where
  carrier := {f | ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
    (representation ℂ _ (adelicSmoothFunctions I G D) u f).val =O[⊤] fun x ↦ H x ^ N}
  add_mem' hf hg u := by simpa using (hf u).add (hg u)
  zero_mem' u := by simpa using isBigO_zero (E' := ℂ) (fun x ↦ H x ^ N) ⊤
  smul_mem' c f hf u := by simpa using (hf u).const_smul_left c

theorem mem_uniformGrowth {f : adelicSmoothFunctions I G D} :
    f ∈ uniformGrowth I H N ↔
      ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
        (representation ℂ _ (adelicSmoothFunctions I G D) u f).val =O[⊤] fun x ↦ H x ^ N :=
  Iff.rfl

/-- For a nonnegative height, uniform growth means that every derivative is bounded by a multiple of
`H ^ N`. -/
theorem mem_uniformGrowth_iff_exists_norm_le (hH : ∀ x, 0 ≤ H x) {f : adelicSmoothFunctions I G D} :
    f ∈ uniformGrowth I H N ↔
      ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G), ∃ C : ℝ,
        ∀ x, ‖(representation ℂ _ (adelicSmoothFunctions I G D) u f).val x‖ ≤ C * H x ^ N := by
  simp only [mem_uniformGrowth, isBigO_top, Real.norm_of_nonneg (Real.rpow_nonneg (hH _) N)]

/-- It suffices to bound the derivatives along a family spanning the enveloping algebra, for
instance along the monomials in a basis of the Lie algebra. -/
theorem mem_uniformGrowth_of_span_eq_top {κ : Type*}
    {v : κ → UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)}
    (hv : Submodule.span ℂ (Set.range v) = ⊤) {f : adelicSmoothFunctions I G D}
    (hf : ∀ k, (representation ℂ _ (adelicSmoothFunctions I G D) (v k) f).val =O[⊤]
      fun x ↦ H x ^ N) :
    f ∈ uniformGrowth I H N := mem_uniformGrowth.2 fun u ↦ by
  induction hv.ge (Submodule.mem_top (x := u)) using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, rfl⟩ := hu
    exact hf k
  | zero => simpa using isBigO_zero (E' := ℂ) (fun x ↦ H x ^ N) ⊤
  | add u w _ _ hu hw => simpa using hu.add hw
  | smul c u _ hu => simpa using hu.const_smul_left c

/-- If `H ^ N` is `O(H' ^ N')`, uniform growth with respect to the first implies uniform growth with
respect to the second. -/
theorem uniformGrowth_le (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') :
    uniformGrowth I H N ≤ uniformGrowth (D := D) I H' N' := fun _ hf ↦
  mem_uniformGrowth.2 fun u ↦ (mem_uniformGrowth.1 hf u).trans h

/-- For a height at least one, the condition is weaker for a larger exponent. -/
theorem uniformGrowth_monotone (hH : ∀ x, 1 ≤ H x) : Monotone (uniformGrowth (D := D) I H) :=
  fun _ _ h ↦ uniformGrowth_le <| (isBigO_refl _ _).rpow_right_of_le (.of_forall hH) h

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
    HasModerateGrowth H (representation ℂ _ (adelicSmoothFunctions I G D) u f).val :=
  (HasModerateGrowth.iff_isBigO fun x ↦ zero_le_one.trans (hH x)).2 ⟨max N 0,
    le_max_right _ _, mem_uniformGrowth.1 (uniformGrowth_monotone hH (le_max_left N 0) hf) u⟩

/-- The derived action of an element of the real Lie algebra, expanded in a real basis. -/
private theorem derivedAction_one_tmul_eq_sum {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) :
    derivedAction I G D (1 ⊗ₜ[ℝ] X) f = ∑ i, ((b.repr X i : ℝ) : ℂ) •
      representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D)
        (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b i)) f := by
  conv_lhs => rw [← (b.baseChange ℂ).sum_repr (1 ⊗ₜ[ℝ] X), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [representation_ι_apply, lie_eq_derivedAction, Module.Basis.baseChange_repr_tmul,
    Module.Basis.baseChange_apply, map_smul, LinearMap.smul_apply, Complex.real_smul, mul_one]

/-- **Iterated derivatives, uniformly in the direction.** If `f` lies in `uniformGrowth I H N` for a
nonnegative height, then the `n`-th iterated derivative of `f` along an element `X` of the Lie
algebra is bounded by `C * ‖X‖ ^ n * H ^ N`, with a constant `C` that does not depend on `X`. The
Lie algebra is definitionally the model space `E`, and the norm is the one of `E`. -/
theorem exists_norm_derivedAction_pow_le [FiniteDimensional ℝ E] (hH : ∀ x, 0 ≤ H x) (n : ℕ)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ uniformGrowth I H N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (x : G × D),
      ‖(((derivedAction I G D (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra I G))) ^ n) f).val x‖ ≤
        C * ‖X‖ ^ n * H x ^ N := by
  classical
  induction n generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := (mem_uniformGrowth_iff_exists_norm_le hH).1 hf 1
    refine ⟨|C|, abs_nonneg _, fun X x ↦ ?_⟩
    simpa using (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg (hH x) N))
  | succ n ih =>
    let b := Module.finBasis ℝ E
    have hb i := representation_mem_uniformGrowth hf (UniversalEnvelopingAlgebra.ι ℂ
      ((1 : ℂ) ⊗ₜ[ℝ] (b i : GroupLieAlgebra I G)))
    choose C hC₀ hC using fun i ↦ ih (hb i)
    obtain ⟨c, hc₀, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : E) i, |b.repr X i| ≤ c * ‖X‖ := by
      let L := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
      exact ⟨‖L‖, norm_nonneg _, fun X i ↦ (norm_le_pi_norm (L X) i).trans (L.le_opNorm X)⟩
    refine ⟨∑ i, c * C i, Finset.sum_nonneg fun i _ ↦ mul_nonneg hc₀ (hC₀ i), fun X x ↦ ?_⟩
    have hX : derivedAction I G D (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra I G)) f =
        ∑ i, ((b.repr X i : ℝ) : ℂ) • representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
            (adelicSmoothFunctions I G D)
          (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (b i : GroupLieAlgebra I G))) f :=
      -- `b` and `X` are used in the Lie algebra of `G`, which is definitionally `E`
      derivedAction_one_tmul_eq_sum (I := I) (G := G) b X f
    rw [pow_succ, mul_apply_eq_comp, hX, map_sum]
    have hsum (g : Fin (Module.finrank ℝ E) → adelicSmoothFunctions I G D) :
        (∑ i, g i).val x = ∑ i, (g i).val x := by simp
    rw [hsum, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [map_smul]
    calc _ = |b.repr X i| * ‖(((derivedAction I G D
          (1 ⊗ₜ[ℝ] (X : GroupLieAlgebra I G))) ^ n) (representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)
            (adelicSmoothFunctions I G D) (UniversalEnvelopingAlgebra.ι ℂ
              ((1 : ℂ) ⊗ₜ[ℝ] (b i : GroupLieAlgebra I G))) f)).val x‖ := by simp
      _ ≤ (c * ‖X‖) * (C i * ‖X‖ ^ n * H x ^ N) :=
          mul_le_mul (hc X i) (hC i X x) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Constants lie in `uniformGrowth I H N` if `1` is `O(H ^ N)`, for instance if `1 ≤ H` and
`0 ≤ N`. -/
theorem algebraMap_mem_uniformGrowth (h : (fun _ ↦ (1 : ℝ)) =O[⊤] fun x ↦ H x ^ N) (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ uniformGrowth I H N :=
  mem_uniformGrowth.2 fun u ↦ by
    rw [representation_algebraMap]
    exact ((isBigO_const_one ℝ c ⊤).const_smul_left _).trans h

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

/-- Right translation by `y` maps `uniformGrowth I H N` to `uniformGrowth I H' N'` if the translate
of `H ^ N` by `y` is `O(H' ^ N')`. -/
theorem rightTranslate_mem_uniformGrowth (y : G × D)
    (hy : (fun x ↦ H (x * y) ^ N) =O[⊤] fun x ↦ H' x ^ N') {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowth I H N) : rightTranslate I G D y f ∈ uniformGrowth I H' N' := by
  refine mem_uniformGrowth.2 fun u ↦ ?_
  have h := (mem_uniformGrowth.1 hf (UniversalEnvelopingAlgebra.map ℂ
    ((Lie.tangentAd (I := I) y.1⁻¹).baseChange ℂ).toLieHom u)).comp_tendsto
      (tendsto_top (f := fun x ↦ x * y) (l := ⊤))
  refine IsBigO.trans (h.congr_left fun x ↦ ?_) hy
  rw [representation_rightTranslate, rightTranslate_apply, Function.comp_apply, Prod.mul_def]

end Translation

/-! ### Fixed level and exponent -/

variable (I) in
/-- The smooth functions on `G × D` of level `J` which are left invariant under `Γ` and all of
whose derivatives are `O(H ^ N)` on `G × D`. -/
def uniformGrowthStage (H : G × D → ℝ) (Γ : Subgroup (G × D)) (J : Subgroup D) (N : ℝ) :
    Submodule ℂ (adelicSmoothFunctions I G D) :=
  leftInvariantLevel I Γ J ⊓ uniformGrowth I H N

theorem mem_uniformGrowthStage {f : adelicSmoothFunctions I G D} :
    f ∈ uniformGrowthStage I H Γ J N ↔
      f.val ∈ level I G J ∧ f ∈ leftInvariant I Γ ∧ f ∈ uniformGrowth I H N := by
  rw [uniformGrowthStage, Submodule.mem_inf, mem_leftInvariantLevel_iff, and_comm (a := f ∈ _),
    and_assoc]

/-- The stages increase if the level or the group `Γ` shrinks, or if the weight `H ^ N` grows up
to a constant factor. -/
theorem uniformGrowthStage_le (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') :
    uniformGrowthStage I H Γ J N ≤ uniformGrowthStage I H' Γ' J' N' :=
  inf_le_inf (leftInvariantLevel_anti hΓ hJ) (uniformGrowth_le h)

/-- For a height at least one, the stages increase if the level or the group `Γ` shrinks, or if the
exponent grows. -/
theorem uniformGrowthStage_mono (hH : ∀ x, 1 ≤ H x) (hΓ : Γ' ≤ Γ) (hJ : J' ≤ J) (hN : N ≤ N') :
    uniformGrowthStage I H Γ J N ≤ uniformGrowthStage I H Γ' J' N' :=
  uniformGrowthStage_le hΓ hJ <| (isBigO_refl _ _).rpow_right_of_le (.of_forall hH) hN

/-- The stages are stable under the enveloping algebra. -/
theorem representation_mem_uniformGrowthStage {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformGrowthStage I H Γ J N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ uniformGrowthStage I H Γ J N :=
  Submodule.mem_inf.2 ⟨representation_mem_leftInvariantLevel (Submodule.mem_inf.1 hf).1 u,
    representation_mem_uniformGrowth (Submodule.mem_inf.1 hf).2 u⟩

/-- If the translate of `H ^ N` by `y` is `O(H' ^ N')`, right translation by `y` maps the stage of
level `J` for the weight `H ^ N` to the stage of level `y_f J y_f⁻¹` for the weight `H' ^ N'`, where
`y_f` is the finite component of `y`. -/
theorem rightTranslate_mem_uniformGrowthStage [ContinuousConstSMul (ConjAct D) D]
    (y : G × D) (hy : (fun x ↦ H (x * y) ^ N) =O[⊤] fun x ↦ H' x ^ N')
    {f : adelicSmoothFunctions I G D} (hf : f ∈ uniformGrowthStage I H Γ J N) :
    rightTranslate I G D y f ∈ uniformGrowthStage I H' Γ (MulAut.conj y.2 • J) N' :=
  Submodule.mem_inf.2 ⟨rightTranslate_mem_leftInvariantLevel (Submodule.mem_inf.1 hf).1 y,
    rightTranslate_mem_uniformGrowth y hy (Submodule.mem_inf.1 hf).2⟩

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

/-- Uniform moderate growth for an arbitrary `H`, without a common exponent. For a height use
`mem_uniformModerateGrowth`. -/
theorem mem_uniformModerateGrowth_iff_mem_iSup {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowth I H Γ ↔ f ∈ leftInvariant I Γ ∧ f ∈ ⨆ N : ℝ, uniformGrowth I H N :=
  Iff.rfl

/-- For a height at least one, a function has uniform moderate growth if and only if one exponent
bounds all its derivatives. -/
theorem mem_uniformModerateGrowth (hH : ∀ x, 1 ≤ H x) {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowth I H Γ ↔ f ∈ leftInvariant I Γ ∧ ∃ N : ℝ, f ∈ uniformGrowth I H N := by
  rw [mem_uniformModerateGrowth_iff_mem_iSup,
    Submodule.mem_iSup_of_directed _ (uniformGrowth_monotone hH).directed_le]

/-- Uniform moderate growth can be tested with natural exponents. -/
theorem mem_uniformModerateGrowth_iff_nat (hH : ∀ x, 1 ≤ H x) {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowth I H Γ ↔
      f ∈ leftInvariant I Γ ∧ ∃ N : ℕ, f ∈ uniformGrowth I H N := by
  rw [mem_uniformModerateGrowth hH]
  refine and_congr_right fun _ ↦ ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨N, hN⟩ ↦ ⟨N, hN⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge N
  exact ⟨n, uniformGrowth_monotone hH hn hN⟩

/-- **The space of functions of uniform moderate growth is the union of its stages.** -/
theorem mem_uniformModerateGrowth_iff_exists_stage (hH : ∀ x, 1 ≤ H x)
    {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowth I H Γ ↔
      ∃ (J : OpenSubgroup D) (N : ℝ), f ∈ uniformGrowthStage I H Γ J.toSubgroup N := by
  rw [mem_uniformModerateGrowth hH]
  constructor
  · rintro ⟨hΓ, N, hN⟩
    obtain ⟨J, hJ⟩ := mem_iff.1 f.property
    exact ⟨J, N, mem_uniformGrowthStage.2 ⟨hJ, hΓ, hN⟩⟩
  · rintro ⟨J, N, hf⟩
    obtain ⟨-, hΓ, hN⟩ := mem_uniformGrowthStage.1 hf
    exact ⟨hΓ, N, hN⟩

theorem uniformGrowthStage_le_uniformModerateGrowth :
    uniformGrowthStage I H Γ J N ≤ uniformModerateGrowth I H Γ := fun _ hf ↦ by
  obtain ⟨-, hΓ, hN⟩ := mem_uniformGrowthStage.1 hf
  exact mem_uniformModerateGrowth_iff_mem_iSup.2 ⟨hΓ, Submodule.mem_iSup_of_mem N hN⟩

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
  mem_uniformModerateGrowth_iff_mem_iSup.2 ⟨algebraMap_mem_leftInvariant Γ c,
    Submodule.mem_iSup_of_mem 0 <|
      algebraMap_mem_uniformGrowth (by simpa using isBigO_refl (fun _ ↦ (1 : ℝ)) ⊤) c⟩

/-- The enveloping algebra preserves uniform moderate growth. -/
theorem representation_mem_uniformModerateGrowth {f : adelicSmoothFunctions I G D}
    (hf : f ∈ uniformModerateGrowth I H Γ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ (adelicSmoothFunctions I G D) u f ∈ uniformModerateGrowth I H Γ := by
  have h : ⨆ N : ℝ, uniformGrowth I H N ≤ (⨆ N : ℝ, uniformGrowth I H N).comap
      (representation ℂ _ (adelicSmoothFunctions I G D) u) :=
    iSup_le fun N _ hg ↦ Submodule.mem_iSup_of_mem N (representation_mem_uniformGrowth hg u)
  obtain ⟨hΓ, hN⟩ := mem_uniformModerateGrowth_iff_mem_iSup.1 hf
  exact mem_uniformModerateGrowth_iff_mem_iSup.2 ⟨representation_mem_leftInvariant hΓ u, h hN⟩

/-- If `H` is polynomially bounded by `H'`, a function of uniform moderate growth with respect to
`H` has uniform moderate growth with respect to `H'`. -/
theorem uniformModerateGrowth_le_of_hasModerateGrowth (hH : ∀ x, 1 ≤ H x)
    (h : HasModerateGrowth H' H) :
    uniformModerateGrowth I H Γ ≤ uniformModerateGrowth I H' Γ := fun f hf ↦ by
  obtain ⟨hΓ, N, hN⟩ := (mem_uniformModerateGrowth hH).1 hf
  obtain ⟨n, hn, C, hC, h⟩ := hasModerateGrowth_iff.1 h
  -- An even integer exponent for `H'` does not see the sign of `H'`.
  obtain ⟨j, k, hNj, hj, hk⟩ : ∃ (j : ℝ) (k : ℕ), N ≤ j ∧ 0 ≤ j ∧ n * j = (2 * k : ℕ) := by
    rcases hn.eq_or_lt with rfl | hn
    · exact ⟨max N 0, 0, le_max_left _ _, le_max_right _ _, by simp⟩
    · obtain ⟨k, hk⟩ := exists_nat_ge (N * n)
      refine ⟨2 * k / n, k, (le_div_iff₀ hn).2 ?_, by positivity, ?_⟩
      · linarith [k.cast_nonneg (α := ℝ)]
      push_cast
      field_simp
  have hO : H =O[⊤] fun x ↦ |H' x| ^ n := isBigO_of_le' ⊤ (c := C) fun x ↦ (h x).trans <|
    mul_le_mul_of_nonneg_left (((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _)).trans
      (Real.le_norm_self _)) hC
  refine mem_uniformModerateGrowth_iff_mem_iSup.2 ⟨hΓ, Submodule.mem_iSup_of_mem
    ((2 * k : ℕ) : ℝ) <| uniformGrowth_le ?_ (uniformGrowth_monotone hH hNj hN)⟩
  have := (isBigO_refl (fun x ↦ H x ^ j) ⊤).comp_rpow (φ := id) hj tendsto_top hO
    (.of_forall fun x ↦ abs_nonneg _)
  simpa only [Function.comp_id, hk, Real.rpow_natCast, (even_two_mul k).pow_abs] using this

/-- **Polynomially equivalent heights define the same functions of uniform moderate growth.** -/
theorem uniformModerateGrowth_congr (hH : ∀ x, 1 ≤ H x) (hH' : ∀ x, 1 ≤ H' x)
    (h : HasModerateGrowth H' H) (h' : HasModerateGrowth H H') :
    uniformModerateGrowth I H Γ = uniformModerateGrowth I H' Γ :=
  le_antisymm (uniformModerateGrowth_le_of_hasModerateGrowth hH h)
    (uniformModerateGrowth_le_of_hasModerateGrowth hH' h')

/-- **Right translation by `y` preserves uniform moderate growth** if `1 ≤ H` and the translate of
`H` by `y` is polynomially bounded by `H`. A height `H` satisfies both, the second by
`GroupHeight.isBigO_rpow_comp_mul_right` with the exponent `1`. -/
theorem rightTranslate_mem_uniformModerateGrowth [ContinuousConstSMul (ConjAct D) D]
    (hH : ∀ x, 1 ≤ H x) (y : G × D) (hy : HasModerateGrowth H fun x ↦ H (x * y))
    {f : adelicSmoothFunctions I G D} (hf : f ∈ uniformModerateGrowth I H Γ) :
    rightTranslate I G D y f ∈ uniformModerateGrowth I H Γ := by
  obtain ⟨hΓ, N, hN⟩ := (mem_uniformModerateGrowth hH).1 hf
  obtain ⟨n, -, C, -, h⟩ := hasModerateGrowth_iff.1 hy
  refine (mem_uniformModerateGrowth hH).2 ⟨rightTranslate_mem_leftInvariant hΓ y, n * max N 0,
    rightTranslate_mem_uniformGrowth y ?_ (uniformGrowth_monotone hH (le_max_left N 0) hN)⟩
  exact (isBigO_refl _ _).comp_mul_right_rpow_of_le (le_max_right N 0)
    (fun x ↦ zero_le_one.trans (hH x)) y fun x ↦ (Real.le_norm_self _).trans (h x)

section Subrepresentation

variable [ContinuousConstSMul (ConjAct D) D]

variable (I Γ) in
/-- The functions of uniform moderate growth for a height `K` which are left invariant under `Γ`, as
a subrepresentation of the right translations by `G × D`. -/
def uniformModerateGrowthSubrepresentation (K : GroupHeight (G × D)) :
    Subrepresentation (rightTranslate I G D) where
  toSubmodule := uniformModerateGrowth I K Γ
  apply_mem_toSubmodule y _ := rightTranslate_mem_uniformModerateGrowth K.one_le y
    ((HasModerateGrowth.iff_isBigO K.nonneg).2
      ⟨1, zero_le_one, by simpa using K.isBigO_rpow_comp_mul_right 1 y⟩)

@[simp]
theorem uniformModerateGrowthSubrepresentation_toSubmodule (K : GroupHeight (G × D)) :
    (uniformModerateGrowthSubrepresentation I Γ K).toSubmodule = uniformModerateGrowth I K Γ :=
  (rfl)

@[simp]
theorem mem_uniformModerateGrowthSubrepresentation {K : GroupHeight (G × D)}
    {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowthSubrepresentation I Γ K ↔ f ∈ uniformModerateGrowth I K Γ :=
  Iff.rfl

variable (I Γ) in
/-- The restriction of `uniformModerateGrowthSubrepresentation` to the right translations by `D`. -/
def uniformModerateGrowthFiniteSubrepresentation (K : GroupHeight (G × D)) :
    Subrepresentation (finiteRightTranslate I G D) where
  toSubmodule := (uniformModerateGrowthSubrepresentation I Γ K).toSubmodule
  apply_mem_toSubmodule t f hf := by
    simpa only [rightTranslate_one_mk] using
      (uniformModerateGrowthSubrepresentation I Γ K).apply_mem_toSubmodule (1, t) hf

@[simp]
theorem uniformModerateGrowthFiniteSubrepresentation_toSubmodule (K : GroupHeight (G × D)) :
    (uniformModerateGrowthFiniteSubrepresentation I Γ K).toSubmodule =
      uniformModerateGrowth I K Γ :=
  (rfl)

@[simp]
theorem mem_uniformModerateGrowthFiniteSubrepresentation {K : GroupHeight (G × D)}
    {f : adelicSmoothFunctions I G D} :
    f ∈ uniformModerateGrowthFiniteSubrepresentation I Γ K ↔ f ∈ uniformModerateGrowth I K Γ :=
  Iff.rfl

end Subrepresentation

end TauCeti.adelicSmoothFunctions

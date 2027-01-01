/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.ToFunction
public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.Stage
public import TauCeti.RepresentationTheory.HeckeAlgebra.HeckeRing

/-!
# The Hecke ring of double cosets on functions of finite level

Let `G` be a real Lie group and `D` a topological group, for instance the archimedean and the finite
adelic points of a reductive group. Let `J₁` and `J₂` be subgroups of `D` and `Δ` a submonoid of `D`
such that `(J₁, Δ, J₂)` is a Hecke triple: each double coset `J₁ g J₂` with `g ∈ Δ` is a finite
union `⊔ᵢ tᵢ J₂`. The action of double cosets on invariant vectors of a representation
(`HeckeCoset.invariantsHecke`), applied to right translation by `D` on the smooth functions of
finite level on `G × D`, sends a function `f` of level `J₂` to the function

`(x, s) ↦ ∑ᵢ f (x, s tᵢ)`

of level `J₁`. In the opposite convention `J₁ g J₂ = ⊔ᵢ J₁ aᵢ` sends a function `f` of level `J₁` to
the function `(x, s) ↦ ∑ᵢ f (x, s aᵢ⁻¹)` of level `J₂`.

This file proves that these operators are continuous on the spaces `UniformGrowthStage I H Γ J N` of
functions of uniform growth, with the same exponent `N`, and that the product of double cosets
`HeckeCosetModule.mul` acts by composition. So the Hecke ring `𝕋 Δ J ℂ` acts on the space of level
`J` by continuous operators. In contrast to the integral operators
`TauCeti.UniformGrowthStage.finiteHecke`, no Haar measure is chosen, and the monoid `Δ` allows one
to restrict to double cosets which are, for instance, trivial at a given set of places.

For `Δ = D` the Hecke ring is the convolution algebra of Hecke functions, and the two actions agree.
If `J₂` is compact and open, the test function which takes the value `c_C` on each double coset `C`
acts by `ν(J₂)` times the action of `∑ c_C [C]`.

## Main definitions

* `TauCeti.UniformGrowthStage.toInvariants`: a function of level `J` as a vector fixed by `J`.
* `TauCeti.UniformGrowthStage.heckeCosetAction`: the action of `HeckeCosetModule Δ J₁ J₂ ℂ` by
  continuous linear maps from the space of level `J₂` to the space of level `J₁`.
* `TauCeti.UniformGrowthStage.heckeRingAction`: the action of the Hecke ring `𝕋 Δ J ℂ` on the space
  of level `J`.

## Main results

* `TauCeti.adelicSmoothFunctions.val_invariantsHecke_apply`,
  `TauCeti.adelicSmoothFunctions.val_invariantsHeckeOpposite_apply`: the values of the two kinds of
  Hecke operators as sums over cosets.
* `TauCeti.UniformGrowthStage.heckeCosetAction_mul`: the product acts by composition, at mixed
  levels.
* `TauCeti.UniformGrowthStage.seminorm_heckeCosetAction_single_le`: the seminorms of the operator of
  a double coset `⊔ᵢ tᵢ J₂` are bounded by `∑ᵢ H (1, tᵢ) ^ k`.
* `TauCeti.UniformGrowthStage.heckeCosetAction_single_mk_one`: for `J' ≤ J` the double coset
  `J' 1 J` acts as the inclusion of the functions of level `J` in those of level `J'`.
* `TauCeti.UniformGrowthStage.heckeRingAction_toHeckeRingAlgEquiv`: the comparison with the
  convolution algebra of Hecke functions.
* `TauCeti.UniformGrowthStage.finiteHecke_eq_smul_heckeCosetAction`: the comparison with the
  integral operators of test functions.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.4.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §3.4, p. 18.
-/

public section

noncomputable section

open Asymptotics DoubleCoset Function LocallyConstant Representation
open scoped ContDiff HeckeCosetModule Manifold Pointwise TensorProduct

namespace TauCeti

/-! ### The values of the operators -/

namespace adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {Δ : Submonoid D} {J₁ J₂ : Subgroup D}

/-- **The Hecke operator of a double coset.** If `C = ⊔ᵢ tᵢ J₂`, then `C` sends a function `f` of
level `J₂` to `(x, s) ↦ ∑ᵢ f (x, s tᵢ)`. -/
theorem val_invariantsHecke_apply (C : HeckeCoset Δ J₁ J₂) {ι : Type*} [Fintype ι] {t : ι → D}
    (ht : J₁.IsCosetSystem J₂ (C.rep : D) t)
    (f : invariants ((finiteRightTranslate I G D).comp J₂.subtype)) (p : G × D) :
    (C.invariantsHecke (finiteRightTranslate I G D) f : adelicSmoothFunctions I G D).val p =
      ∑ i, f.val.val (p.1, p.2 * t i) := by
  simp [C.invariantsHecke_eq_sum_of_isCosetSystem _ ht]

/-- **The Hecke operator of a double coset in the opposite convention.** If `C` is the disjoint
union of the right cosets `J₁ aᵢ`, then `C` sends a function `f` of level `J₁` to
`(x, s) ↦ ∑ᵢ f (x, s aᵢ⁻¹)`. -/
theorem val_invariantsHeckeOpposite_apply (C : HeckeCoset Δ J₁ J₂) {ι : Type*} [Fintype ι]
    {a : ι → D}
    (hcover : doubleCoset (C.rep : D) J₁ J₂ = ⋃ i, MulOpposite.op (a i) • (J₁ : Set D))
    (hinj : Injective fun i ↦ MulOpposite.op (a i) • (J₁ : Set D))
    (f : invariants ((finiteRightTranslate I G D).comp J₁.subtype)) (p : G × D) :
    (C.invariantsHeckeOpposite (finiteRightTranslate I G D) f :
      adelicSmoothFunctions I G D).val p = ∑ i, f.val.val (p.1, p.2 * (a i)⁻¹) := by
  simp [C.invariantsHeckeOpposite_eq_sum_of_rightCosets _ hcover hinj]

/-- A double coset acts on the constant functions by its degree, the number of cosets of `J₂` in
it. If there are infinitely many, the operator and the degree are both `0`. -/
theorem invariantsHecke_eq_degree_smul (C : HeckeCoset Δ J₁ J₂) (c : ℂ)
    {f : invariants ((finiteRightTranslate I G D).comp J₂.subtype)}
    (hf : f.val = algebraMap ℂ (adelicSmoothFunctions I G D) c) :
    (C.invariantsHecke (finiteRightTranslate I G D) f : adelicSmoothFunctions I G D) =
      C.degree • f.val := by
  by_cases hfin : (QuotientGroup.mk '' doubleCoset (C.rep : D) J₁ J₂ : Set (D ⧸ J₂)).Finite
  · obtain ⟨n, t, ht⟩ : ∃ n, ∃ t : Fin n → D, J₁.IsCosetSystem J₂ (C.rep : D) t :=
      ⟨_, Subgroup.exists_isCosetSystem_fin_of_finite hfin⟩
    refine Subtype.ext (funext fun p ↦ ?_)
    rw [val_invariantsHecke_apply C ht, hf, ← ht.natCard_eq_degree]
    simp
  · have h := Subgroup.isCosetSystem_out_mul J₁ J₂ (C.rep : D)
    have := not_finite_iff_infinite.1 (h.finite_iff.not.2 hfin)
    have hJ : ∀ x ∈ doubleCoset (C.rep : D) J₁ J₂, ∀ k ∈ J₂,
        x * k ∈ doubleCoset (C.rep : D) J₁ J₂ :=
      fun _ hx _ hk ↦ mul_mem_doubleCoset_of_mem_right hx hk
    rw [HeckeCoset.coe_invariantsHecke, heckeOperator_indicator_eq_zero_of_infinite hJ hfin,
      ← h.natCard_eq_degree]
    simp

end adelicSmoothFunctions

/-! ### The action on the spaces of uniform growth -/

namespace UniformGrowthStage

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H H' : GroupHeight (G × D)} {Γ Γ' : Subgroup (G × D)} {J J' J₁ J₂ J₃ : Subgroup D} {N N' : ℝ}
  {Δ : Submonoid D}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable (I H Γ J N) in
/-- A function of uniform growth of level `J`, as a vector fixed by the right translations by
`J`. -/
def toInvariants : UniformGrowthStage I H Γ J N →ₗ[ℂ]
    invariants ((finiteRightTranslate I G D).comp J.subtype) :=
  (toSmooth I H Γ J N).codRestrict _ fun f ↦
    mem_invariants_finiteRightTranslate_iff.2 (mem_uniformGrowthStage.1 (toSmooth_mem f)).1

@[simp]
theorem coe_toInvariants (f : UniformGrowthStage I H Γ J N) :
    (toInvariants I H Γ J N f : adelicSmoothFunctions I G D) = toSmooth I H Γ J N f :=
  (rfl)

section Mixed

variable [IsHeckeTriple Δ J₁ J₂]

/-- The operator of an element of the Hecke coset module, from which `heckeCosetAction` is
defined. -/
private def heckeCosetCLM (T : HeckeCosetModule Δ J₁ J₂ ℂ) :
    UniformGrowthStage I H Γ J₂ N →L[ℂ] UniformGrowthStage I H Γ J₁ N :=
  heckeOperatorL
    (fun k hk t ↦ by simpa using HeckeCosetModule.toFunction_mul_mul T hk (one_mem J₂) t)
    fun t _ hk ↦ HeckeCosetModule.toFunction_mul_right T t hk

private theorem toSmooth_heckeCosetCLM (T : HeckeCosetModule Δ J₁ J₂ ℂ)
    (f : UniformGrowthStage I H Γ J₂ N) :
    toSmooth I H Γ J₁ N (heckeCosetCLM T f) =
      HeckeCosetModule.invariantsActionLinearMap (finiteRightTranslate I G D) T
        (toInvariants I H Γ J₂ N f) := by
  rw [heckeCosetCLM, toSmooth_heckeOperatorL,
    HeckeCosetModule.coe_invariantsActionLinearMap_eq_heckeOperator, coe_toInvariants]

variable (I H Γ J₁ J₂ N Δ) in
/-- **Double cosets act continuously between the spaces of uniform growth.** The double coset
`J₁ g J₂ = ⊔ᵢ tᵢ J₂` acts from the functions of level `J₂` to those of level `J₁` by
`f ↦ ∑ᵢ f (x, s tᵢ)`. The growth exponent `N` does not change. -/
def heckeCosetAction : HeckeCosetModule Δ J₁ J₂ ℂ →ₗ[ℂ]
    UniformGrowthStage I H Γ J₂ N →L[ℂ] UniformGrowthStage I H Γ J₁ N where
  toFun := heckeCosetCLM
  map_add' S T := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_heckeCosetCLM]
  map_smul' c T := ContinuousLinearMap.ext fun f ↦ ext <| by simp [toSmooth_heckeCosetCLM]

/-- On the underlying smooth functions, the action on the spaces of uniform growth is the action on
the invariant vectors of right translation. -/
@[simp]
theorem toSmooth_heckeCosetAction (T : HeckeCosetModule Δ J₁ J₂ ℂ)
    (f : UniformGrowthStage I H Γ J₂ N) :
    toSmooth I H Γ J₁ N (heckeCosetAction I H Γ J₁ J₂ N Δ T f) =
      HeckeCosetModule.invariantsActionLinearMap (finiteRightTranslate I G D) T
        (toInvariants I H Γ J₂ N f) :=
  toSmooth_heckeCosetCLM T f

/-- The action on the spaces of uniform growth is the action on invariant vectors. -/
@[simp]
theorem toInvariants_heckeCosetAction (T : HeckeCosetModule Δ J₁ J₂ ℂ)
    (f : UniformGrowthStage I H Γ J₂ N) :
    toInvariants I H Γ J₁ N (heckeCosetAction I H Γ J₁ J₂ N Δ T f) =
      HeckeCosetModule.invariantsActionLinearMap (finiteRightTranslate I G D) T
        (toInvariants I H Γ J₂ N f) :=
  Subtype.ext (toSmooth_heckeCosetAction T f)

/-- The values of the operator of a double coset `⊔ᵢ tᵢ J₂`. -/
theorem val_toSmooth_heckeCosetAction_single (C : HeckeCoset Δ J₁ J₂) (c : ℂ) {ι : Type*}
    [Fintype ι] {t : ι → D} (ht : J₁.IsCosetSystem J₂ (C.rep : D) t)
    (f : UniformGrowthStage I H Γ J₂ N) (p : G × D) :
    (toSmooth I H Γ J₁ N (heckeCosetAction I H Γ J₁ J₂ N Δ (.single ℂ C c) f)).val p =
      c * ∑ i, (toSmooth I H Γ J₂ N f).val (p.1, p.2 * t i) := by
  have h := val_invariantsHecke_apply C ht (toInvariants I H Γ J₂ N f) p
  rw [coe_toInvariants] at h
  simp [← h]

variable (I H Γ N) in
/-- The operator of an element of the Hecke coset module is bounded, by one constant for the
seminorms of all elements of the enveloping algebra. -/
theorem exists_forall_seminorm_heckeCosetAction_le (T : HeckeCosetModule Δ J₁ J₂ ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (f : UniformGrowthStage I H Γ J₂ N),
      seminorm u (heckeCosetAction I H Γ J₁ J₂ N Δ T f) ≤ C * seminorm u f :=
  exists_forall_seminorm_heckeOperatorL_le I H Γ N _ _

/-- The action of double cosets commutes with the enveloping algebra. -/
theorem heckeCosetAction_representation (T : HeckeCosetModule Δ J₁ J₂ ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J₂ N) :
    heckeCosetAction I H Γ J₁ J₂ N Δ T (UniformGrowthStage.representation I H Γ J₂ N u f) =
      UniformGrowthStage.representation I H Γ J₁ N u (heckeCosetAction I H Γ J₁ J₂ N Δ T f) :=
  heckeOperatorL_representation _ _ u f

/-- The action of double cosets commutes with the inclusions which shrink the group `Γ` and enlarge
the growth condition. -/
theorem heckeCosetAction_inclusion (T : HeckeCosetModule Δ J₁ J₂ ℂ) (hΓ : Γ' ≤ Γ)
    (h : (fun x ↦ H x ^ N) =O[⊤] fun x ↦ H' x ^ N') (f : UniformGrowthStage I H Γ J₂ N) :
    heckeCosetAction I H' Γ' J₁ J₂ N' Δ T (inclusion hΓ le_rfl h f) =
      inclusion hΓ le_rfl h (heckeCosetAction I H Γ J₁ J₂ N Δ T f) :=
  heckeOperatorL_inclusion _ _ hΓ h f

/-- The action of double cosets commutes with right translation by the archimedean group. The
inclusions identify the levels `1 J₁ 1⁻¹` and `1 J₂ 1⁻¹` of the translates with `J₁` and `J₂`. -/
theorem heckeCosetAction_rightTranslate (T : HeckeCosetModule Δ J₁ J₂ ℂ) (g : G)
    (f : UniformGrowthStage I H Γ J₂ N) :
    heckeCosetAction I H Γ J₁ J₂ N Δ T (inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) f)) =
      inclusion le_rfl (by simp) (isBigO_refl _ _)
        (UniformGrowthStage.rightTranslate (g, 1) (heckeCosetAction I H Γ J₁ J₂ N Δ T f)) :=
  heckeOperatorL_rightTranslate _ _ g f

/-- **The bound by the heights of the representatives.** Let `C = ⊔ᵢ tᵢ J₂` and suppose that
`H (x tᵢ) ^ N ≤ A * (H x ^ N * H (1, tᵢ) ^ k)`. Then the operator of `C` satisfies
`p_u(C f) ≤ A * (∑ᵢ H (1, tᵢ) ^ k) * p_u(f)`. By `GroupHeight.exists_mul_rpow_le` every height has
such `A` and `k`, which depend only on `H` and `N`. -/
theorem seminorm_heckeCosetAction_single_le (C : HeckeCoset Δ J₁ J₂) {ι : Type*} [Fintype ι]
    {t : ι → D} (ht : J₁.IsCosetSystem J₂ (C.rep : D) t) {A k : ℝ}
    (hH : ∀ x i, H (x * (1, t i)) ^ N ≤ A * (H x ^ N * H (1, t i) ^ k))
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : UniformGrowthStage I H Γ J₂ N) :
    seminorm u (heckeCosetAction I H Γ J₁ J₂ N Δ (.single ℂ C 1) f) ≤
      A * (∑ i, H (1, t i) ^ k) * seminorm u f := by
  refine (seminorm_le_iff _ _).2 fun x ↦ ?_
  rw [← toSmooth_representation, ← heckeCosetAction_representation,
    val_toSmooth_heckeCosetAction_single C 1 ht, one_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  have hx : H (x.1, x.2 * t i) ^ N ≤ A * (H x ^ N * H (1, t i) ^ k) := by
    simpa [Prod.mul_def] using hH x i
  rw [toSmooth_representation]
  calc _ ≤ seminorm u f * H (x.1, x.2 * t i) ^ N := norm_representation_le u f _
    _ ≤ seminorm u f * (A * (H x ^ N * H (1, t i) ^ k)) := by gcongr
    _ = _ := by ring

end Mixed

/-- **The product of double cosets acts by composition**, at mixed levels. -/
theorem heckeCosetAction_mul [IsHeckeTriple Δ J₁ J₂] [IsHeckeTriple Δ J₂ J₃]
    [IsHeckeTriple Δ J₁ J₃] (S : HeckeCosetModule Δ J₁ J₂ ℂ) (T : HeckeCosetModule Δ J₂ J₃ ℂ) :
    heckeCosetAction I H Γ J₁ J₃ N Δ (.mul ℂ S T) =
      (heckeCosetAction I H Γ J₁ J₂ N Δ S).comp (heckeCosetAction I H Γ J₂ J₃ N Δ T) :=
  ContinuousLinearMap.ext fun f ↦ ext <| by
    simp [HeckeCosetModule.invariantsActionLinearMap_mul]

/-- **Change of level as a Hecke operator.** For `J' ≤ J` the double coset `J' 1 J = J` acts as the
inclusion of the functions of level `J` in those of level `J'`. -/
theorem heckeCosetAction_single_mk_one [IsHeckeTriple Δ J' J] (hJ : J' ≤ J) :
    heckeCosetAction I H Γ J' J N Δ (.single ℂ (HeckeCoset.mk J' J 1) 1) =
      inclusion le_rfl hJ (isBigO_refl _ _) := by
  have ht : J'.IsCosetSystem J ((HeckeCoset.mk J' J (1 : Δ)).rep : D) fun _ : Unit ↦ (1 : D) :=
    (Subgroup.isCosetSystem_congr_of_mem (HeckeCoset.rep_mk_mem_doubleCoset 1)).2 <|
      Subgroup.isCosetSystem_one_of_le hJ
  refine ContinuousLinearMap.ext fun f ↦ ext <| Subtype.ext <| funext fun p ↦ ?_
  rw [val_toSmooth_heckeCosetAction_single _ 1 ht]
  simp

/-! ### The Hecke ring of one level -/

section Ring

variable [IsHeckeTriple Δ J J]

variable (I H Γ J N Δ) in
/-- **The Hecke ring acts continuously on the functions of uniform growth of level `J`.** The double
coset `J g J = ⊔ᵢ tᵢ J` acts by `f ↦ ∑ᵢ f (x, s tᵢ)`. -/
def heckeRingAction :
    𝕋 Δ J ℂ →ₐ[ℂ] (UniformGrowthStage I H Γ J N →L[ℂ] UniformGrowthStage I H Γ J N) :=
  AlgHom.ofLinearMap (heckeCosetAction I H Γ J J N Δ)
    (by
      rw [HeckeCosetModule.one_def]
      refine (heckeCosetAction_single_mk_one le_rfl).trans ?_
      exact ContinuousLinearMap.ext fun f ↦ ext <| by simp)
    heckeCosetAction_mul

@[simp]
theorem toLinearMap_heckeRingAction :
    (heckeRingAction I H Γ J N Δ).toLinearMap = heckeCosetAction I H Γ J J N Δ :=
  AlgHom.toLinearMap_ofLinearMap _ _ _

theorem heckeRingAction_apply (T : 𝕋 Δ J ℂ) :
    heckeRingAction I H Γ J N Δ T = heckeCosetAction I H Γ J J N Δ T :=
  (rfl)

/-- The action on the spaces of uniform growth is the action of the Hecke ring on the invariant
vectors of right translation. -/
@[simp]
theorem toInvariants_heckeRingAction (T : 𝕋 Δ J ℂ) (f : UniformGrowthStage I H Γ J N) :
    toInvariants I H Γ J N (heckeRingAction I H Γ J N Δ T f) = T • toInvariants I H Γ J N f := by
  rw [heckeRingAction_apply, toInvariants_heckeCosetAction, HeckeCosetModule.smul_invariants_def,
    ← HeckeCosetModule.toLinearMap_invariantsAction, AlgHom.toLinearMap_apply]

@[simp]
theorem toSmooth_heckeRingAction (T : 𝕋 Δ J ℂ) (f : UniformGrowthStage I H Γ J N) :
    toSmooth I H Γ J N (heckeRingAction I H Γ J N Δ T f) =
      (T • toInvariants I H Γ J N f :
        invariants ((finiteRightTranslate I G D).comp J.subtype)) := by
  rw [← toInvariants_heckeRingAction, coe_toInvariants]

end Ring

/-- **The Hecke ring and the algebra of Hecke functions act in the same way.** -/
@[simp]
theorem heckeRingAction_toHeckeRingAlgEquiv [IsHeckeTriple (⊤ : Submonoid D) J J]
    (b : J.HeckeFunctionAlgebra ℂ) :
    heckeRingAction I H Γ J N ⊤ (Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv J ℂ b) =
      heckeAction I H Γ J N b := by
  refine ContinuousLinearMap.ext fun f ↦ ext ?_
  have hb : HeckeCosetModule.toFunction (Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv J ℂ b) =
      ⇑b := funext fun g ↦
    (HeckeCosetModule.toFunction_coe _ (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid D))).trans
      (Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv_apply_mk b g)
  rw [heckeRingAction_apply, toSmooth_heckeCosetAction,
    HeckeCosetModule.coe_invariantsActionLinearMap_eq_heckeOperator, hb, coe_toInvariants,
    toSmooth_heckeAction, heckeOperator_apply_eq_heckeOp _ b.isHeckeFunction.finite_support]

/-- **Integrals over `D` and the Hecke coset module.** Let `J` be a compact open subgroup and let
`a` be the test function with the values of `T = ∑ c_C [C]`, that is, the value `c_C` on each
double coset `C`. On the functions of level `J` the operator `R(a)` is `ν(J)` times the action
of `T`. -/
theorem finiteHecke_eq_smul_heckeCosetAction [IsTopologicalGroup D] [T2Space D]
    (ν : HaarMeasureWithValues ℂ D) {J : OpenSubgroup D} (hJ : IsCompact (J : Set D))
    [IsHeckeTriple Δ J' J.toSubgroup] {a : compactlySupported ℂ D ℂ}
    (ha : J' ≤ (compactlySupportedRep ℂ D D ℂ).stabilizer a)
    {T : HeckeCosetModule Δ J' J.toSubgroup ℂ} (hT : ⇑a.val = HeckeCosetModule.toFunction T) :
    finiteHecke ν ha =
      ν (J.toCompactOpens hJ) • heckeCosetAction I H Γ J' J.toSubgroup N Δ T := by
  refine (finiteHecke_eq_smul_heckeOperatorL ν hJ ha
    (fun k hk t ↦ by simpa [hT] using HeckeCosetModule.toFunction_mul_mul T hk (one_mem _) t)
    fun t _ hk ↦ by simpa only [hT] using HeckeCosetModule.toFunction_mul_right T t hk).trans ?_
  congr 1
  refine ContinuousLinearMap.ext fun f ↦ ext ?_
  rw [toSmooth_heckeOperatorL, toSmooth_heckeCosetAction,
    HeckeCosetModule.coe_invariantsActionLinearMap_eq_heckeOperator, hT, coe_toInvariants]

end UniformGrowthStage

end TauCeti

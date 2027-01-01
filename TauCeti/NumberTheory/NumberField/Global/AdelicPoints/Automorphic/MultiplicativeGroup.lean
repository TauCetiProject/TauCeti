/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Smooth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Character
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.MultiplicativeGroup
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ExponentialPolynomial
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
import TauCeti.RepresentationTheory.Automorphic.OneDimensional
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Automorphic forms on `GL₁`

Let `K` be a number field. The adelic points of `𝔾ₘ = GL₁` are the ideles, and an automorphic form
on `GL₁` is a function on the idele class group of `K`. This file proves that the automorphic forms
on `GL₁` are exactly the finite sums

`x ↦ ∑ χ, χ(x) P_χ(log |x|)`

with Hecke characters `χ` and polynomials `P_χ`, and that the polynomials `P_χ` are unique. In
particular not every automorphic form on `GL₁` is a sum of characters: `log |x|` is not.

An automorphic form `f` is finite under `K_∞` and under the centre of the enveloping algebra. Since
`K_∞` meets every connected component of `∏_w K_wˣ`, and the principal ideles have finite index
modulo every open subgroup of the finite ideles, `f` is finite under translation by all ideles. So
it is a translation-finite continuous function on the idele class group, hence an exponential
polynomial. Conversely `log |x|` is smooth of finite level and of moderate growth, and the
finiteness conditions follow from finiteness under translation.

## Main definitions

* `TauCeti.AdelicPoints.toIdeleClass K`: the idele class of an adelic point of `𝔾ₘ`, in the
  coordinates for automorphic forms.
* `TauCeti.AdelicPoints.logIdeleNorm K`: the function `log |x|`.
* `TauCeti.AdelicPoints.heckeExponentialPolynomial K`: the smooth function `∑ χ, χ(x) P_χ(log |x|)`.
* `TauCeti.AdelicPoints.AutomorphicData.generalizedCharacterExpansion`: the linear equivalence of
  the finitely supported families of polynomials `P_χ` with the automorphic forms on `GL₁`.

## Main results

* `TauCeti.AdelicPoints.connectedComponentOfOne_sup_eq_top_of_maximal_isCompact`: a maximal compact
  subgroup of `∏_w 𝔾ₘ(K_w)` meets every connected component.
* `TauCeti.AdelicPoints.finiteIndex_map_snd_rationalSubgroupOfInfinitePlacesFinite_sup`: the
  rational points of `𝔾ₘ` have finite index modulo every open subgroup of the finite adelic points.
* `TauCeti.AdelicPoints.AutomorphicData.isGFinite_rightTranslate_of_mem_automorphicForms`: an
  automorphic form on `GL₁` is finite under translation by all adelic points.
* `TauCeti.AdelicPoints.AutomorphicData.aeval_logIdeleNorm_mem_automorphicForms`: polynomials in
  `log |x|` are automorphic forms.
* `generalizedCharacterExpansion_apply_symm_pointsMulEquiv`, in the namespace
  `TauCeti.AdelicPoints.AutomorphicData`: the value of the form with polynomials `P_χ` at an idele.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields TauCeti.MultiplicativeGroup
open Polynomial (aeval aeval_algHom_apply coe_aeval_eq_eval)
open scoped Polynomial
open scoped NumberField ContDiff Manifold NNReal LaurentPolynomial
open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology

section

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The idele class of an adelic point of `𝔾ₘ`, in the coordinates for automorphic forms. -/
def toIdeleClass : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ×
    FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹] →ₜ* IdeleClassGroup (𝓞 K) K where
  toMonoidHom := (QuotientGroup.mk' _).comp
    ((pointsContinuousMulEquiv K (AdeleRing (𝓞 K) K)).toMonoidHom.comp
      (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm.toMonoidHom)
  continuous_toFun := QuotientGroup.continuous_mk.comp <|
    (pointsContinuousMulEquiv K (AdeleRing (𝓞 K) K)).continuous.comp
      (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm.continuous

theorem toIdeleClass_apply
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    toIdeleClass K p = (pointsMulEquiv
      ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm p) :
        IdeleGroup (𝓞 K) K) :=
  congrArg _ (pointsContinuousMulEquiv_apply _)

@[simp]
theorem toIdeleClass_infinitePlacesFiniteContinuousMulEquiv
    (x : AdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    toIdeleClass K (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹] x) =
      (pointsMulEquiv x : IdeleGroup (𝓞 K) K) := by
  rw [toIdeleClass_apply, ContinuousMulEquiv.symm_apply_apply]

variable (K) in
/-- The idele class group carries the quotient topology from the adelic points of `𝔾ₘ`. -/
theorem isQuotientMap_toIdeleClass : Topology.IsQuotientMap (toIdeleClass K) :=
  (QuotientGroup.isQuotientMap_mk _).comp <|
    (pointsContinuousMulEquiv K (AdeleRing (𝓞 K) K)).toHomeomorph.isQuotientMap.comp
      (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm.toHomeomorph.isQuotientMap

/-- The idele class of an adelic point of `𝔾ₘ` is trivial exactly when the point is rational. -/
theorem toIdeleClass_eq_one_iff
    {p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]} :
    toIdeleClass K p = 1 ↔ p ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹] := by
  rw [toIdeleClass_apply, QuotientGroup.eq_one_iff, IdeleGroup.principalSubgroup,
    MonoidHom.mem_range, ← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite,
    ← Set.range_comp, Set.mem_range, (pointsMulEquiv (R := K) (A := K)).surjective.exists]
  refine exists_congr fun γ ↦ ?_
  rw [← pointsMulEquiv_diagonal, pointsMulEquiv.injective.eq_iff, Function.comp_apply,
    ← (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).injective.eq_iff,
    ContinuousMulEquiv.apply_symm_apply]

variable (K) in
/-- **The rational points of `𝔾ₘ` have finite index modulo every open subgroup** of the finite
adelic points, by the finiteness of the class group. -/
theorem finiteIndex_map_snd_rationalSubgroupOfInfinitePlacesFinite_sup
    (J : OpenSubgroup (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])) :
    ((rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹]).map (MonoidHom.snd _ _) ⊔
      J).FiniteIndex := by
  let e := pointsContinuousMulEquiv K (FiniteAdeleRing (𝓞 K) K)
  set H := (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹]).map (MonoidHom.snd _ _) ⊔
      J.toSubgroup
  have hH : IsOpen (H : Set (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])) :=
    Subgroup.isOpen_mono le_sup_right J.isOpen
  have : (H.comap e.symm.toMonoidHom).FiniteIndex :=
    finiteIndex_of_isOpen_of_totallyPositiveUnits_le (hH.preimage e.symm.continuous)
      fun x _ ↦ Subgroup.mem_sup_left <|
        ⟨_, infinitePlacesFiniteContinuousMulEquiv_diagonal_mem (pointsMulEquiv.symm x),
          e.injective <| by
            rw [MonoidHom.coe_snd, infinitePlacesFiniteContinuousMulEquiv_diagonal,
              pointsContinuousMulEquiv_apply, pointsMulEquiv_finiteDiagonal,
              MulEquiv.apply_symm_apply]
            exact (e.apply_symm_apply _).symm⟩
  have h : H = (H.comap e.symm.toMonoidHom).comap e.toMonoidHom := by
    ext x
    simp
  rw [h]
  infer_instance

variable {U : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)}

omit [NumberField K] in
/-- A maximal compact subgroup of `∏_w 𝔾ₘ(K_w)` contains all families of elements of absolute value
one. -/
theorem mem_of_maximal_isCompact_of_forall_norm_eq_one
    (hU : Maximal (fun U : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ↦
      IsCompact (U : Set (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w))) U)
    {y : ∀ w, InfiniteLocalPoints K K[T;T⁻¹] w}
    (hy : ∀ w, ‖(pointsMulEquiv (y w) : w.Completion)‖ = 1) : y ∈ U := by
  -- The family `y` lies in a compact subgroup `P`, and `U ⊔ P` is compact, so it is `U`.
  let P : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) :=
    Subgroup.pi Set.univ fun w ↦ (Subgroup.zpowers (y w)).topologicalClosure
  have hP : IsCompact (P : Set (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)) := by
    rw [Subgroup.coe_pi]
    exact isCompact_univ_pi fun w ↦ (isCompact_closure_zpowers_iff_norm_eq_one (y w)).2 (hy w)
  have hUP : IsCompact ((U ⊔ P : Subgroup _) : Set (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)) := by
    rw [Subgroup.mul_normal]
    exact hU.1.mul hP
  exact hU.2 hUP le_sup_left <| Subgroup.mem_sup_right <|
    (Subgroup.mem_pi _).2 fun w _ ↦ subset_closure (Subgroup.mem_zpowers (y w))

omit [NumberField K] in
/-- **A maximal compact subgroup of `∏_w 𝔾ₘ(K_w)` meets every connected component**: every family is
the product of a family of positive real numbers, which form a connected subgroup, and a family of
elements of absolute value one. -/
theorem connectedComponentOfOne_sup_eq_top_of_maximal_isCompact
    (hU : Maximal (fun U : Subgroup (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ↦
      IsCompact (U : Set (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w))) U) :
    Subgroup.connectedComponentOfOne (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) ⊔ U = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  -- The path `t ↦ c t` leads through the positive real numbers from `1` to the absolute values
  -- of `x`.
  let r (t : ℝ) (w : InfinitePlace K) : ℝˣ :=
    Units.mk0 (Real.exp (t * Real.log ‖(pointsMulEquiv (x w) : w.Completion)‖)) (Real.exp_ne_zero _)
  let c (t : ℝ) (w : InfinitePlace K) : InfiniteLocalPoints K K[T;T⁻¹] w :=
    (pointsContinuousMulEquiv K w.Completion).symm (Units.map (algebraMap ℝ w.Completion) (r t w))
  have hc : Continuous c := by
    refine continuous_pi fun w ↦ (pointsContinuousMulEquiv K w.Completion).symm.continuous.comp ?_
    refine (Units.continuous_map (continuous_algebraMap ℝ w.Completion)).comp ?_
    exact Units.isEmbedding_val₀.continuous_iff.2
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  have hc0 : c 0 = 1 := by
    ext1 w
    have h : r 0 w = 1 := Units.ext (by simp [r])
    simp only [c, h, map_one, Pi.one_apply]
  have hc1 : c 1 ∈ Subgroup.connectedComponentOfOne (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) :=
    (isPreconnected_range hc).subset_connectedComponent ⟨0, hc0⟩ ⟨1, rfl⟩
  have hx : (c 1)⁻¹ * x ∈ U := mem_of_maximal_isCompact_of_forall_norm_eq_one hU fun w ↦ by
    have h0 : ‖(pointsMulEquiv (x w) : w.Completion)‖ ≠ 0 := norm_ne_zero_iff.2 (Units.ne_zero _)
    have hcw : pointsMulEquiv (c 1 w) = Units.map (algebraMap ℝ w.Completion) (r 1 w) :=
      (pointsContinuousMulEquiv_apply _).symm.trans (ContinuousMulEquiv.apply_symm_apply _ _)
    rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, hcw, Units.val_mul, norm_mul,
      Units.val_inv_eq_inv_val, norm_inv, Units.coe_map, MonoidHom.coe_ofClass, norm_algebraMap',
      Units.val_mk0, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_log (norm_pos_iff.2 (Units.ne_zero _)), inv_mul_cancel₀ h0]
  simpa using Subgroup.mul_mem_sup hc1 hx

/-! ### The logarithm of the idele norm -/

variable (K) in
/-- The logarithm of the idele norm on the adelic points of `𝔾ₘ`, as a smooth function of finite
level. -/
def logIdeleNorm : smoothFunctions K K[T;T⁻¹] :=
  ⟨fun p ↦ (Real.log (ideleClassNorm (toIdeleClass K p) : ℝ≥0) : ℂ),
    adelicSmoothFunctions.ofReal_comp_mem_of_map_mul_eq_add
      (fun p q ↦ by rw [map_mul, log_ideleClassNorm_mul])
      (continuous_log_ideleClassNorm.comp (toIdeleClass K).continuous)⟩

theorem logIdeleNorm_apply
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    (logIdeleNorm K).val p = Real.log (ideleClassNorm (toIdeleClass K p) : ℝ≥0) :=
  (rfl)

/-! ### Exponential polynomials as smooth functions -/

variable (K) in
/-- The exponential polynomial `∑ χ, χ(x) P_χ(log |x|)` on the adelic points of `𝔾ₘ`, as a smooth
function of finite level, for a finitely supported family of polynomials `P_χ` indexed by the Hecke
characters `χ`. -/
def heckeExponentialPolynomial : (HeckeCharacter K →₀ ℂ[X]) →ₗ[ℂ] smoothFunctions K K[T;T⁻¹] :=
  Finsupp.lsum ℂ fun χ ↦ (adelicSmoothFunctions.mulCharacter
    ((groupLikeT K).heckeCharacterComp χ)).toLinearMap ∘ₗ (aeval (logIdeleNorm K)).toLinearMap

theorem heckeExponentialPolynomial_single (χ : HeckeCharacter K) (P : ℂ[X]) :
    heckeExponentialPolynomial K (.single χ P) = adelicSmoothFunctions.mulCharacter
      ((groupLikeT K).heckeCharacterComp χ) (aeval (logIdeleNorm K) P) := by
  simp [heckeExponentialPolynomial]

private theorem aeval_logIdeleNorm_apply (P : ℂ[X])
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    (aeval (logIdeleNorm K) P).val p =
      P.eval (Real.log (ideleClassNorm (toIdeleClass K p) : ℝ≥0) : ℂ) := by
  have h := aeval_algHom_apply ((Pi.evalAlgHom ℂ _ p).comp (smoothFunctions K K[T;T⁻¹]).val)
    (logIdeleNorm K) P
  rw [← logIdeleNorm_apply, ← coe_aeval_eq_eval]
  exact h.symm

/-- The smooth function of a family of polynomials is the pullback of an exponential polynomial on
the idele class group. -/
theorem heckeExponentialPolynomial_apply (c : HeckeCharacter K →₀ ℂ[X])
    (p : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    (heckeExponentialPolynomial K c).val p =
      exponentialPolynomial (fun c ↦ Real.log (ideleClassNorm c : ℝ≥0)) c (toIdeleClass K p) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, Pi.add_apply, ← h, ← h']; rfl
  | single χ P =>
    rw [heckeExponentialPolynomial_single, exponentialPolynomial_single,
      adelicSmoothFunctions.mulCharacter_apply, aeval_logIdeleNorm_apply,
      GroupLike.heckeCharacterComp_apply, characterValue_groupLikeT, toIdeleClass_apply]

/-- A smooth function that is the pullback of a function `g` on the idele class group is finite
under right translation exactly when `g` is. -/
theorem isGFinite_rightTranslate_iff_of_forall_apply_eq {f : smoothFunctions K K[T;T⁻¹]}
    {g : IdeleClassGroup (𝓞 K) K → ℂ} (h : ∀ p, f.val p = g (toIdeleClass K p)) :
    (adelicSmoothFunctions.rightTranslate (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)
      (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])).IsGFinite f ↔
        (Representation.rightRegular ℂ (IdeleClassGroup (𝓞 K) K) ℂ).IsGFinite g := by
  let κ : (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w) × FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹] →*
    IdeleClassGroup (𝓞 K) K := (toIdeleClass K).toMonoidHom
  have hκ : Function.Surjective κ := (isQuotientMap_toIdeleClass K).surjective
  -- Both representations embed in the functions on the adelic points.
  let v : (adelicSmoothFunctions.rightTranslate (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)
      (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])).IntertwiningMap (Representation.rightRegular ℂ _ ℂ) :=
    ⟨(smoothFunctions K K[T;T⁻¹]).val.toLinearMap, fun y ↦ LinearMap.ext fun f ↦ funext fun p ↦ by
      simp [Prod.mul_def]⟩
  let q : Representation.IntertwiningMap
      ((Representation.rightRegular ℂ (IdeleClassGroup (𝓞 K) K) ℂ).comp κ)
      (Representation.rightRegular ℂ _ ℂ) :=
    ⟨LinearMap.funLeft ℂ ℂ κ, fun y ↦ LinearMap.ext fun f ↦ funext fun p ↦ by
      simp [LinearMap.funLeft_apply]⟩
  have hvq : v f = q g := funext h
  have hq : Function.Injective q := LinearMap.funLeft_injective_of_surjective ℂ ℂ κ hκ
  have hv : Function.Injective v := Subtype.val_injective
  rw [show (Representation.rightRegular ℂ (IdeleClassGroup (𝓞 K) K) ℂ).IsGFinite g ↔
      Representation.IsGFinite ((Representation.rightRegular ℂ _ ℂ).comp κ) g by
    rw [Representation.isGFinite_iff, Representation.isGFinite_iff, ← hκ.range_comp]; rfl]
  exact ⟨fun hf ↦ .of_injective q hq (hvq ▸ hf.map v),
    fun hg ↦ .of_injective v hv (hvq ▸ hg.map q)⟩

end

namespace AutomorphicData

universe u
variable {K : Type u} [Field K] [NumberField K] (d : AutomorphicData K K[T;T⁻¹])

/-- The logarithm of the idele norm has moderate growth. -/
theorem hasModerateGrowth_logIdeleNorm :
    HasModerateGrowth d.height (logIdeleNorm K).val := by
  have key (ψ : GroupLike K K[T;T⁻¹]) : HasModerateGrowth d.height fun p ↦
      ((ideleNorm (ψ.characterValue (AdeleRing (𝓞 K) K)
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm p)) : ℝ≥0) : ℝ) :=
    d.hasModerateGrowth_comp_infinitePlacesFiniteContinuousMulEquiv_iff.1 <| by
      simpa only [ContinuousMulEquiv.symm_apply_apply] using
        hasModerateGrowth_ideleNorm_characterValue d.embedding.surjective ψ
  refine ((key (groupLikeT K)).add (key (groupLikeT K)⁻¹) d.one_le_height).of_norm_le fun p ↦ ?_
  rw [logIdeleNorm_apply, Complex.norm_real, toIdeleClass_apply, ideleClassNorm_mk, Pi.add_apply,
    GroupLike.characterValue_inv, map_inv, characterValue_groupLikeT, Units.val_inv_eq_inv_val,
    NNReal.coe_inv]
  have h0 := coe_ideleNorm_pos (K := K) (pointsMulEquiv
    ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm p))
  set t : ℝ := ((ideleNorm (K := K) (pointsMulEquiv
    ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹]).symm p)) : ℝ≥0) : ℝ)
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at h2
  have h3 := inv_pos.2 h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_abs_self _)

/-- **Polynomials in the logarithm of the idele norm are automorphic forms** on `GL₁`. Except for
the constants, they have no central character. -/
theorem aeval_logIdeleNorm_mem_automorphicForms (P : ℂ[X]) :
    aeval (logIdeleNorm K) P ∈ d.automorphicForms := by
  have hgr : HasModerateGrowth d.height (aeval (logIdeleNorm K) P).val := by
    have h₀ x := zero_le_one.trans (d.one_le_height x)
    induction P using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.aeval_C]
      exact .const a
    | add p q hp hq => simpa using hp.add hq d.one_le_height
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
      exact h.mul d.hasModerateGrowth_logIdeleNorm h₀
  have hfin := (isGFinite_rightTranslate_iff_of_forall_apply_eq (f := aeval (logIdeleNorm K) P)
    fun p ↦ by rw [aeval_logIdeleNorm_apply, exponentialPolynomial_single]; simp).2
      (mem_range_exponentialPolynomial_log_ideleClassNorm_iff.1 ⟨.single 1 P, rfl⟩).2
  refine mem_automorphicForms.2 ⟨adelicSmoothFunctions.mem_leftInvariant_iff.2 fun γ hγ x ↦ ?_,
    hfin.comp _, adelicSmoothFunctions.isCenterFinite_of_isGFinite_rightTranslate (hfin.comp _),
    hgr⟩
  have h : toIdeleClass K (γ * x) = toIdeleClass K x := by
    rw [map_mul, toIdeleClass_eq_one_iff.2 hγ]
    exact one_mul (toIdeleClass K x)
  rw [aeval_logIdeleNorm_apply, aeval_logIdeleNorm_apply, h]

/-- The exponential polynomials `∑ χ, χ(x) P_χ(log |x|)` are automorphic forms on `GL₁`. -/
theorem heckeExponentialPolynomial_mem_automorphicForms (c : HeckeCharacter K →₀ ℂ[X]) :
    heckeExponentialPolynomial K c ∈ d.automorphicForms := by
  rw [← c.sum_single, Finsupp.sum, map_sum]
  refine sum_mem fun χ _ ↦ ?_
  rw [heckeExponentialPolynomial_single, mulCharacter_heckeCharacterComp_mem_automorphicForms_iff]
  exact d.aeval_logIdeleNorm_mem_automorphicForms _

variable {d} in
/-- Every automorphic form on `GL₁` is finite under right translation by all adelic points. -/
theorem isGFinite_rightTranslate_of_mem_automorphicForms {f : smoothFunctions K K[T;T⁻¹]}
    (hf : f ∈ d.automorphicForms) :
    (adelicSmoothFunctions.rightTranslate (infinitePointsModel K K[T;T⁻¹])
      (∀ w, InfiniteLocalPoints K K[T;T⁻¹] w)
      (FiniteAdelicPoints (𝓞 K) K K[T;T⁻¹])).IsGFinite f := by
  have h := mem_automorphicForms.1 hf
  refine adelicSmoothFunctions.isGFinite_rightTranslate_of_isCenterFinite
    (j := d.compactSubgroupAtInfinity.subtype) ?_
    (finiteIndex_map_snd_rationalSubgroupOfInfinitePlacesFinite_sup K) h.compactFinite
    h.centerFinite h.left
  rw [Subgroup.range_subtype]
  exact connectedComponentOfOne_sup_eq_top_of_maximal_isCompact
    d.maximal_isCompact_compactSubgroupAtInfinity

variable {d} in
/-- Every automorphic form on `GL₁` is an exponential polynomial `∑ χ, χ(x) P_χ(log |x|)`. -/
theorem exists_heckeExponentialPolynomial_eq {f : smoothFunctions K K[T;T⁻¹]}
    (hf : f ∈ d.automorphicForms) : ∃ c, heckeExponentialPolynomial K c = f := by
  -- `f` is the pullback of a function `g` on the idele class group.
  have hfac : f.val.FactorsThrough (toIdeleClass K) := fun p q h ↦ by
    have hγ : q * p⁻¹ ∈ rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K K[T;T⁻¹] :=
      toIdeleClass_eq_one_iff.1 (by rw [map_mul, map_inv, h, mul_inv_cancel])
    simpa using (adelicSmoothFunctions.mem_leftInvariant_iff.1
      (mem_automorphicForms.1 hf).left _ hγ p).symm
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).1 hfac
  have hgc : Continuous g := (isQuotientMap_toIdeleClass K).continuous_iff.2
    (hg ▸ adelicSmoothFunctions.continuous f)
  obtain ⟨c, hc⟩ := mem_range_exponentialPolynomial_log_ideleClassNorm_iff.2 ⟨hgc,
    (isGFinite_rightTranslate_iff_of_forall_apply_eq (congrFun hg)).1
      (isGFinite_rightTranslate_of_mem_automorphicForms hf)⟩
  exact ⟨c, Subtype.ext <| funext fun p ↦ by
    rw [heckeExponentialPolynomial_apply, hc, hg, Function.comp_apply]⟩

/-- **The generalized character expansion** (Borel–Jacquet, §4.3). The automorphic forms on `GL₁`
over a number field `K` are the finite sums `∑ χ, χ(x) P_χ(log |x|)` with Hecke characters `χ` and
polynomials `P_χ`, and the polynomials are unique. -/
def generalizedCharacterExpansion : (HeckeCharacter K →₀ ℂ[X]) ≃ₗ[ℂ] d.automorphicForms :=
  .ofBijective ((heckeExponentialPolynomial K).codRestrict _
    d.heckeExponentialPolynomial_mem_automorphicForms) <| by
    refine ⟨fun c c' h ↦ exponentialPolynomial_log_ideleClassNorm_injective <| funext fun a ↦ ?_,
      fun f ↦ (exists_heckeExponentialPolynomial_eq f.property).imp fun _ h ↦ Subtype.ext h⟩
    obtain ⟨p, rfl⟩ := (isQuotientMap_toIdeleClass K).surjective a
    rw [← heckeExponentialPolynomial_apply, ← heckeExponentialPolynomial_apply]
    exact congrArg (fun f : d.automorphicForms ↦ f.val.val p) h

@[simp]
theorem coe_generalizedCharacterExpansion (c : HeckeCharacter K →₀ ℂ[X]) :
    (d.generalizedCharacterExpansion c : smoothFunctions K K[T;T⁻¹]) =
      heckeExponentialPolynomial K c :=
  (rfl)

/-- The automorphic form of a family of polynomials `P_χ` has the value `∑ χ, χ(x) P_χ(log |x|)` at
the adelic point of `𝔾ₘ` with idele `x`. -/
theorem generalizedCharacterExpansion_apply_symm_pointsMulEquiv (c : HeckeCharacter K →₀ ℂ[X])
    (x : IdeleGroup (𝓞 K) K) :
    (d.generalizedCharacterExpansion c).val.val
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K K[T;T⁻¹] (pointsMulEquiv.symm x)) =
      c.sum fun χ P ↦ (χ x : ℂ) * P.eval (Real.log (ideleNorm x : ℝ≥0) : ℂ) := by
  rw [coe_generalizedCharacterExpansion, heckeExponentialPolynomial_apply,
    toIdeleClass_infinitePlacesFiniteContinuousMulEquiv, MulEquiv.apply_symm_apply,
    exponentialPolynomial_apply, ideleClassNorm_mk]

end AutomorphicData

end TauCeti.AdelicPoints

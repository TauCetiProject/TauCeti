/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Contact.Gray.Relative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Contact.Interpolation
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Distribution.Annihilator
import TauCeti.Geometry.Manifold.Distribution.Complement
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Contact structures which agree to first order along a set

Let `ξ₀` be a contact structure on a manifold `M` (`TauCeti.IsContactDistribution`), given by its
hyperplanes alone, and let `ξ₁` be a smooth hyperplane field. Suppose that `ξ₀` and `ξ₁` agree to
first order along a set `K`: at every `x ∈ K` the hyperplanes agree, `ξ₁ x = ξ₀ x`, and so do their
Levi forms, with values in the common contact line `T_x M ⧸ ξ₀ x`. This file proves that `ξ₀` and
`ξ₁` are then related near `K` by a contactomorphism fixing `K`
(`IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq`, in
the namespace `TauCeti`): a smooth partial diffeomorphism `φ` of `M`, whose source and target are
open neighbourhoods of `K`, which fixes every point of `K` and whose differential carries `ξ₀` onto
`ξ₁` on its source. Neither hyperplane field needs to be the kernel of a global one-form or to be
coorientable, and neither `K` nor `M` needs to be compact.

This is the version for contact structures of the comparison of contact forms which agree to
first order along a set
(`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_of_apply_eq`), the step of the
Legendrian and isotropic neighbourhood theorems which compares two contact structures once their
first-order data along the submanifold have been identified. Without global defining forms the
linear interpolation of forms is replaced by an interpolation of hyperplanes.

* **The interpolation.** Choose a smooth line field `ℓ` complementary to `ξ₀`
  (`TauCeti.IsContMDiffDistribution.exists_isCompl`, which uses a Riemannian metric; this is why
  `M` is assumed Hausdorff and σ-compact). At each point `x`, the linear map which fixes `ξ₀ x` and
  multiplies `ℓ x` by `s` carries `ξ₁ x` to a subspace `ξ_s x`. Then `ξ_1 = ξ₁`, `ξ_0 = ξ₀` wherever
  `ℓ` is transverse to `ξ₁`, and `ξ_s x = ξ₀ x` for every `s` at the points `x` of `K`.
* **Local defining forms.** If `α₀` and `α₁` define `ξ₀` and `ξ₁` near `x`, and `R` spans `ℓ` near
  `x` with `α₁(R) ≠ 0`, then `ξ_s` is the kernel of `(1 - s) α₁(R) α₀ + s α₀(R) α₁` near `x`. At a
  point of `K` the forms `α₁(R) α₀` and `α₀(R) α₁` have the same value and, since the Levi form of
  a distribution computes the exterior derivative of its defining forms on it
  (`TauCeti.RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm`), the same exterior
  derivative on the contact hyperplane. So all of their interpolations with `s ∈ [0, 1]` are
  contact near `x` (`TauCeti.SmoothForm.exists_isOpen_forall_isContactFormAt_add_smul_sub`).
* **Gray stability.** On the open set `W` covered by these neighbourhoods, `s ↦ ξ_s`, reparametrized
  by a smooth step function, is a smooth family of contact structures
  (`TauCeti.IsContactDistributionFamily`) which does not move along `K`. Relative Gray stability
  (`TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq`) on `W` gives the
  partial diffeomorphism, which is then read in `M`.

## Main results

* `IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq`, in
  the namespace `TauCeti`: a contact structure and a hyperplane field which agree to first order
  along a set are related near it by a partial diffeomorphism fixing it.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (the Legendrian and isotropic
  neighbourhood theorems, whose proofs compare two contact structures agreeing to first order
  along the submanifold).
-/

public section

noncomputable section

open Set Filter TopologicalSpace Module
open scoped Manifold Topology ContDiff

namespace TauCeti

/-! ### Linear algebra of the interpolation -/

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : Submodule ℝ V}

/-- For complementary subspaces `p` and `q`, the linear map `v ↦ v - (1 - s) π v`, where `π` is
the projection onto `q` along `p`. It fixes `p` and multiplies `q` by `s`. -/
private def interpolationMap (hpq : IsCompl p q) (s : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id - (1 - s) • q.projection p hpq.symm

private theorem interpolationMap_apply (hpq : IsCompl p q) (s : ℝ) (v : V) :
    interpolationMap hpq s v = v - (1 - s) • q.projection p hpq.symm v :=
  rfl

private theorem interpolationMap_apply_of_mem (hpq : IsCompl p q) (s : ℝ) {v : V} (hv : v ∈ p) :
    interpolationMap hpq s v = v := by
  rw [interpolationMap_apply, q.projection_apply_right hpq.symm ⟨v, hv⟩, smul_zero, sub_zero]

/-- The interpolation map fixes `p`, so it maps `p` onto itself. -/
private theorem map_interpolationMap_self (hpq : IsCompl p q) (s : ℝ) :
    p.map (interpolationMap hpq s) = p := by
  ext v
  refine ⟨?_, fun hv ↦ ⟨v, hv, interpolationMap_apply_of_mem hpq s hv⟩⟩
  rintro ⟨w, hw, rfl⟩
  rwa [interpolationMap_apply_of_mem hpq s hw]

/-- At `s = 1` the interpolation map is the identity. -/
private theorem interpolationMap_one (hpq : IsCompl p q) :
    interpolationMap hpq 1 = LinearMap.id := by
  simp [interpolationMap]

/-- For `V = p ⊕ ℝ r`, the projection onto `ℝ r` along `p` sends `w` to `c r` for some `c`, and a
linear form with kernel `p` takes the value `c f₀(r)` at `w`. -/
private theorem exists_projection_eq_smul (hpq : IsCompl p q) {f₀ : V →ₗ[ℝ] ℝ}
    (hf₀ : LinearMap.ker f₀ = p) {r : V} (hq : q = ℝ ∙ r) (w : V) :
    ∃ c : ℝ, q.projection p hpq.symm w = c • r ∧ f₀ w = c * f₀ r := by
  have hmem : q.projection p hpq.symm w ∈ ℝ ∙ r := by
    rw [← hq]
    exact q.projection_apply_mem hpq.symm w
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hp : w - q.projection p hpq.symm w ∈ LinearMap.ker f₀ :=
    hf₀ ▸ q.sub_projection_mem hpq.symm w
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hp
  exact ⟨c, hc.symm, by rw [hp, ← hc, map_smul, smul_eq_mul]⟩

/-- **The kernel of the interpolated covector.** Let `V = p ⊕ ℝ r`, let `f₀` be a linear form with
kernel `p` and let `f₁` be a linear form with `f₁ r ≠ 0`. Then the image of `ker f₁` under the
interpolation map at `s` is the kernel of `(1 - s) f₁(r) f₀ + s f₀(r) f₁`. For `s = 0` it is `p`,
and for `s = 1` it is `ker f₁`. -/
private theorem mem_map_interpolationMap_iff (hpq : IsCompl p q) {f₀ f₁ : V →ₗ[ℝ] ℝ}
    (hf₀ : LinearMap.ker f₀ = p) {r : V} (hq : q = ℝ ∙ r) (hr₁ : f₁ r ≠ 0) (s : ℝ) {v : V} :
    v ∈ (LinearMap.ker f₁).map (interpolationMap hpq s) ↔
      (1 - s) * (f₁ r * f₀ v) + s * (f₀ r * f₁ v) = 0 := by
  -- Write `P` for the projection `q.projection p hpq.symm` onto `q` along `p`.
  have hrq : r ∈ q := hq ▸ Submodule.mem_span_singleton_self r
  have hPr : q.projection p hpq.symm r = r := q.projection_apply_left hpq.symm ⟨r, hrq⟩
  have hP := exists_projection_eq_smul hpq hf₀ hq
  have hr₀ : f₀ r ≠ 0 := fun h ↦ by
    have hr : r ∈ p ⊓ q := ⟨hf₀ ▸ LinearMap.mem_ker.2 h, hrq⟩
    rw [hpq.inf_eq_bot, Submodule.mem_bot] at hr
    exact hr₁ (by rw [hr, map_zero])
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨c, hcw, hfw⟩ := hP w
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hw
    rw [interpolationMap_apply, hcw, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw, hfw]
    ring
  · intro h
    obtain ⟨c, hcv, hfv⟩ := hP v
    rw [hfv] at h
    rcases eq_or_ne s 0 with rfl | hs
    · -- At `s = 0`, `v ∈ p`, and it is the image of `v - (f₁ v / f₁ r) r ∈ ker f₁`.
      have hc : c = 0 := by
        have h' : f₁ r * f₀ r * c = 0 := by linear_combination h
        simpa [hr₁, hr₀] using h'
      refine ⟨v - (f₁ v / f₁ r) • r, ?_, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hr₁, sub_self]
      · rw [interpolationMap_apply, map_sub, map_smul, hcv, hc, hPr]
        module
    · -- For `s ≠ 0` the interpolation map is invertible: `v` is the image of
      -- `v + ((1 - s) / s) P v`.
      have h' : f₀ r * (s * f₁ v + (1 - s) * (c * f₁ r)) = 0 := by linear_combination h
      have h'' : s * f₁ v + (1 - s) * (c * f₁ r) = 0 := (mul_eq_zero.1 h').resolve_left hr₀
      refine ⟨v + ((1 - s) / s) • q.projection p hpq.symm v, ?_, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, hcv, map_smul, smul_eq_mul,
          smul_eq_mul]
        field_simp
        linear_combination h''
      · have key : (1 - s) / s * c - (1 - s) * (c + (1 - s) / s * c) = 0 := by
          field_simp
          ring
        rw [interpolationMap_apply, map_add, map_smul, hcv, map_smul, hPr]
        calc _ = v + ((1 - s) / s * c - (1 - s) * (c + (1 - s) / s * c)) • r := by module
          _ = v := by rw [key, zero_smul, add_zero]

/-- If `ker f₀ ≤ ker f₁`, then `f₁` is a multiple of `f₀`, so `f₀ r f₁ = f₁ r f₀`. -/
private theorem mul_apply_eq_mul_apply_of_ker_le {f₀ f₁ : V →ₗ[ℝ] ℝ}
    (h : LinearMap.ker f₀ ≤ LinearMap.ker f₁) (r v : V) : f₀ r * f₁ v = f₁ r * f₀ v := by
  have hf : f₁ ∈ Submodule.span ℝ (range fun _ : Unit ↦ f₀) :=
    mem_span_of_iInf_ker_le_ker (by simpa using h)
  rw [range_const, Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

end LinearAlgebra

/-! ### The interpolated hyperplane field -/

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ξ₀ ξ₁ ℓ : Π x : M, Submodule ℝ (TangentSpace I x)}

variable (ξ₁) in
/-- The hyperplanes interpolating between `ξ₀` and `ξ₁` along a line field `ℓ` complementary to
`ξ₀`: at `x`, the image of `ξ₁ x` under the map which fixes `ξ₀ x` and multiplies `ℓ x` by `s`. -/
private def interpolation (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) (s : ℝ) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  (ξ₁ x).map (interpolationMap (hc x) s)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At `s = 1` the interpolation is `ξ₁`. -/
private theorem interpolation_one (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) (x : M) :
    interpolation ξ₁ hc 1 x = ξ₁ x := by
  rw [interpolation, interpolationMap_one, Submodule.map_id]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Where `ξ₁` and `ξ₀` agree, every interpolation agrees with them. -/
private theorem interpolation_of_eq (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) {x : M}
    (hx : ξ₁ x = ξ₀ x) (s : ℝ) : interpolation ξ₁ hc s x = ξ₀ x := by
  rw [interpolation, hx, map_interpolationMap_self]

omit [FiniteDimensional ℝ E] in
/-- A line field of rank one is spanned near each point by a single vector field, smooth there and
nonzero. -/
private theorem exists_span_singleton_eq (hℓ : IsContMDiffDistribution I ∞ 1 ℓ) (x : M) :
    ∃ C : Set M, IsOpen C ∧ x ∈ C ∧ ∃ R : Π y : M, TangentSpace I y,
      (∀ y ∈ C, ContMDiffAt I I.tangent ∞ (T% R) y) ∧ ∀ y ∈ C, ℓ y = ℝ ∙ R y ∧ R y ≠ 0 := by
  obtain ⟨C, hC, hxC, X, hX⟩ := isContMDiffDistribution_iff.1 hℓ x
  refine ⟨C, hC, hxC, X 0, fun y hy ↦ (hX.contMDiffOn 0).contMDiffAt (hC.mem_nhds hy),
    fun y hy ↦ ⟨?_, (hX.linearIndependent hy).ne_zero 0⟩⟩
  rw [← hX.span_eq hy, Set.range_unique]
  rfl

/-- **Defining forms of hyperplane fields with the same first-order data at a point.** Let `α₀`
and `α₁` be local defining forms of smooth hyperplane fields `ξ₀` and `ξ₁` near `x`, where the
hyperplanes and the Levi forms of `ξ₀` and `ξ₁` agree. For every vector `r` at `x`, the forms
`α₁(r) α₀` and `α₀(r) α₁` have the same value at `x` and the same exterior derivative on the
hyperplane. -/
private theorem apply_eq_and_mextDeriv_eq
    (hξ₀ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) {x : M} (hx : ξ₁ x = ξ₀ x)
    (hL : ∀ u v : ξ₀ x, distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge u)
      (Submodule.inclusion hx.ge v) = Submodule.factor hx.ge (distributionLeviForm ξ₀ x u v))
    {α₀ α₁ : SmoothForm I M ℝ 1} (hα₀ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₀.val y = ξ₀ y)
    (hα₁ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₁.val y = ξ₁ y) (r : TangentSpace I x) :
    α₀.val x ![r] • α₁.val x = α₁.val x ![r] • α₀.val x ∧
      ∀ v ∈ ξ₀ x, ∀ w ∈ ξ₀ x, α₀.val x ![r] * mextDeriv α₁.val x ![v, w] =
        α₁.val x ![r] * mextDeriv α₀.val x ![v, w] := by
  have hker : LinearMap.ker (RoughForm.eval α₀.val x) ≤ LinearMap.ker (RoughForm.eval α₁.val x) :=
    by rw [← RoughForm.ker_eq_ker_eval, ← RoughForm.ker_eq_ker_eval, hα₀.self_of_nhds,
      hα₁.self_of_nhds, hx]
  have hmul (w : TangentSpace I x) : α₀.val x ![r] * α₁.val x ![w] =
      α₁.val x ![r] * α₀.val x ![w] := by
    simpa only [RoughForm.eval_apply] using
      mul_apply_eq_mul_apply_of_ker_le hker r w
  refine ⟨ContinuousAlternatingMap.ext fun w ↦ ?_, fun v hv w hw ↦ ?_⟩
  · have hw : ![w 0] = w := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    simpa only [smul_apply, smul_eq_mul, hw] using hmul (w 0)
  -- A representative `w'` of the common Levi bracket of `v` and `w`.
  obtain ⟨w', hw'⟩ := Submodule.mkQ_surjective (ξ₀ x) (distributionLeviForm ξ₀ x ⟨v, hv⟩ ⟨w, hw⟩)
  have hw'₁ : (ξ₁ x).mkQ w' = distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge ⟨v, hv⟩)
      (Submodule.inclusion hx.ge ⟨w, hw⟩) := by
    rw [hL, ← hw', Submodule.factor_mk]
  obtain ⟨U₀, hU₀, hxU₀, X₀, hX₀⟩ := isContMDiffDistribution_iff.1 hξ₀ x
  obtain ⟨U₁, hU₁, hxU₁, X₁, hX₁⟩ := isContMDiffDistribution_iff.1 hξ₁ x
  have e₀ := RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm (hX₀.of_le (by simp))
    (hU₀.mem_nhds hxU₀) (α₀.mdifferentiableAt x) (hα₀.mono fun _ h ↦ h.ge) hw'
  have e₁ : α₁.val x ![w'] = mextDeriv α₁.val x ![v, w] :=
    RoughForm.apply_eq_mextDeriv_of_mkQ_eq_distributionLeviForm (hX₁.of_le (by simp))
      (hU₁.mem_nhds hxU₁) (α₁.mdifferentiableAt x) (hα₁.mono fun _ h ↦ h.ge) hw'₁
  rw [← e₀, ← e₁]
  exact hmul w'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **Membership in the interpolation, read in local defining forms.** Let `α₀` and `α₁` be
one-forms whose kernels at `y` are `ξ₀ y` and `ξ₁ y`, and let `ℓ y` be spanned by a vector `r` with
`α₁(r) ≠ 0`. Then a vector `v` lies in the interpolation at `s` exactly when
`(1 - s) α₁(r) α₀(v) + s α₀(r) α₁(v) = 0`. -/
private theorem mem_interpolation_iff (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) {y : M}
    {α₀ α₁ : RoughForm I M ℝ 1} (h₀ : α₀.ker y = ξ₀ y) (h₁ : α₁.ker y = ξ₁ y)
    {r : TangentSpace I y} (hr : ℓ y = ℝ ∙ r) (hr₁ : α₁ y ![r] ≠ 0) (s : ℝ)
    (v : TangentSpace I y) :
    v ∈ interpolation ξ₁ hc s y ↔
      (1 - s) * (α₁ y ![r] * α₀ y ![v]) + s * (α₀ y ![r] * α₁ y ![v]) = 0 := by
  rw [interpolation, ← h₁, RoughForm.ker_eq_ker_eval,
    mem_map_interpolationMap_iff (hc y) ((RoughForm.ker_eq_ker_eval _ _).symm.trans h₀) hr
      (by rwa [RoughForm.eval_apply])]
  simp only [RoughForm.eval_apply]

/-- **The interpolation between rescaled local defining forms is contact near `x`.** Let the
hyperplanes and the Levi forms of the contact structure `ξ₀` and of the hyperplane field `ξ₁`
agree at `x`, let `α₀` be a local defining form of `ξ₀` which is contact at `x`, `α₁` a local
defining form of `ξ₁`, and `r` a vector at `x`. If the smooth functions `a` and `b` take the values
`α₀(r)` and `α₁(r) ≠ 0` at `x`, then the forms `b α₀ + s (a α₁ - b α₀)`, `s ∈ [0, 1]`, are contact
on a neighbourhood of `x`: the forms `b α₀` and `a α₁` agree to first order at `x`. -/
private theorem exists_isOpen_forall_isContactFormAt_interpolation
    (hξ₀ : IsContactDistribution I ∞ ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) {x : M} (hx : ξ₁ x = ξ₀ x)
    (hL : ∀ u v : ξ₀ x, distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge u)
      (Submodule.inclusion hx.ge v) = Submodule.factor hx.ge (distributionLeviForm ξ₀ x u v))
    {α₀ α₁ : SmoothForm I M ℝ 1} (hα₀ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₀.val y = ξ₀ y)
    (hα₀x : IsContactFormAt α₀.val x) (hα₁ : ∀ᶠ y in 𝓝 x, RoughForm.ker α₁.val y = ξ₁ y)
    {r : TangentSpace I x} {a b : C^∞⟮I, M; ℝ⟯}
    (ha : a x = α₀.val x ![r]) (hb : b x = α₁.val x ![r]) (hb₀ : b x ≠ 0) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ s ∈ Icc (0 : ℝ) 1, IsContactFormAt
      (SmoothForm.funSMulₗ b α₀ + s • (SmoothForm.funSMulₗ a α₁ - SmoothForm.funSMulₗ b α₀)).val
        y := by
  obtain ⟨hval, hd⟩ :=
    apply_eq_and_mextDeriv_eq hξ₀.isContMDiffDistribution hξ₁ hx hL hα₀ hα₁ r
  have hmd {h : C^∞⟮I, M; ℝ⟯} : MDifferentiableAt I 𝓘(ℝ) h x :=
    h.contMDiff.mdifferentiableAt (by simp)
  have hker {v : TangentSpace I x} (hv : v ∈ RoughForm.ker (SmoothForm.funSMulₗ b α₀).val x) :
      α₀.val x ![v] = 0 ∧ α₁.val x ![v] = 0 := by
    rw [SmoothForm.coe_funSMulₗ, RoughForm.ker_fun_smul hb₀, hα₀.self_of_nhds] at hv
    exact ⟨RoughForm.mem_ker.1 (hα₀.self_of_nhds ▸ hv),
      RoughForm.mem_ker.1 (hα₁.self_of_nhds ▸ hx ▸ hv)⟩
  obtain ⟨N, hN, hxN, hcN⟩ := SmoothForm.exists_isOpen_forall_isContactFormAt_add_smul_sub
    (α₀ := SmoothForm.funSMulₗ b α₀) (α₁ := SmoothForm.funSMulₗ a α₁) (K := {x})
    (by
      simp only [Set.mem_singleton_iff, forall_eq, SmoothForm.coe_funSMulₗ]
      exact (isContactFormAt_fun_smul_iff hmd (α₀.mdifferentiableAt _) hb₀).2 hα₀x)
    (by
      simp only [Set.mem_singleton_iff, forall_eq, SmoothForm.coe_funSMulₗ, ha, hb]
      exact hval)
    (by
      simp only [Set.mem_singleton_iff, forall_eq]
      intro v hv w hw
      rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
        mextDeriv_fun_smul_apply hmd (α₁.mdifferentiableAt x),
        mextDeriv_fun_smul_apply hmd (α₀.mdifferentiableAt x), (hker hv).1, (hker hv).2,
        (hker hw).1, (hker hw).2, ha, hb]
      simp only [mul_zero, sub_zero, zero_add]
      refine hd v ?_ w ?_ <;> rw [← hα₀.self_of_nhds] <;> exact RoughForm.mem_ker.2 (hker ‹_›).1)
  exact ⟨N, hN, hxN rfl, hcN⟩

variable [T2Space M]

/-- **Local defining families of the interpolation.** Let the hyperplanes and the Levi forms of
the contact structure `ξ₀` and of the hyperplane field `ξ₁` agree at `x`. Then on an open
neighbourhood of `x` the interpolation at `0` is `ξ₀`, and the interpolations reparametrized by
the smooth step function are the kernels of the slices of a smooth family of one-forms on `M`,
which are contact there. The family interpolates linearly between local defining forms `α₀` of
`ξ₀` and `α₁` of `ξ₁`, rescaled to agree on a local generator `R` of `ℓ`: between `α₁(R) α₀` and
`α₀(R) α₁`. -/
private theorem exists_isOpen_isContactFormAt_kerDistribution_eq
    (hξ₀ : IsContactDistribution I ∞ ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁)
    (hℓ : IsContMDiffDistribution I ∞ 1 ℓ) (hc : ∀ x, IsCompl (ξ₀ x) (ℓ x)) {x : M}
    (hx : ξ₁ x = ξ₀ x)
    (hL : ∀ u v : ξ₀ x, distributionLeviForm ξ₁ x (Submodule.inclusion hx.ge u)
      (Submodule.inclusion hx.ge v) = Submodule.factor hx.ge (distributionLeviForm ξ₀ x u v)) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, interpolation ξ₁ hc 0 y = ξ₀ y) ∧
      ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1, ∀ t, ∀ y ∈ U,
        IsContactFormAt
            (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val y ∧
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
            α).kerDistribution y = interpolation ξ₁ hc (Real.smoothTransition t) y := by
  have : Nonempty M := ⟨x⟩
  -- Local defining forms `α₀` of `ξ₀` and `α₁` of `ξ₁`, and a local generator `R` of `ℓ`.
  obtain ⟨A, hA, hxA, α₀, hα₀⟩ := hξ₀.exists_smoothForm_ker_eq_isContactFormAt x
  obtain ⟨B, hB, hxB, β, hβ, hβB⟩ := hξ₁.exists_isSmoothForm_ker_eq hξ₀.finrank_sub_one_add_one x
  set α₁ : SmoothForm I M ℝ 1 := ⟨β, hβ.mem_smoothBundleForms⟩
  obtain ⟨C, hC, hxC, R, hR, hRℓ⟩ := exists_span_singleton_eq hℓ x
  -- `R x` is a nonzero vector of `ℓ x`, so it lies outside `ξ₀ x = ξ₁ x`.
  have hRx {S : Submodule ℝ (TangentSpace I x)} (hS : S = ξ₀ x) : R x ∉ S := fun hRS ↦ by
    have hmem : R x ∈ ξ₀ x ⊓ ℓ x := ⟨hS ▸ hRS, (hRℓ x hxC).1 ▸ Submodule.mem_span_singleton_self _⟩
    rw [(hc x).inf_eq_bot, Submodule.mem_bot] at hmem
    exact (hRℓ x hxC).2 hmem
  -- The functions `α₀(R)` and `α₁(R)` are smooth on `C`, and agree near `x` with smooth functions
  -- `a` and `b` on `M`.
  have hf : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ α₀.val y ![R y]) C := fun y hy ↦
    (α₀.contMDiffAt_apply_vectorField (hR y hy)).contMDiffWithinAt
  have hg : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ α₁.val y ![R y]) C := fun y hy ↦
    (α₁.contMDiffAt_apply_vectorField (hR y hy)).contMDiffWithinAt
  obtain ⟨a, ha⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := ⊤) hf (hC.mem_nhds hxC)
  obtain ⟨b, hb⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := ⊤) hg (hC.mem_nhds hxC)
  have hgx : α₁.val x ![R x] ≠ 0 := fun h ↦
    hRx ((hβB x hxB).2.trans hx) (RoughForm.mem_ker.2 h)
  have hbx : b x ≠ 0 := by rw [hb.self_of_nhds]; exact hgx
  obtain ⟨N, hN, hxN, hcN⟩ := exists_isOpen_forall_isContactFormAt_interpolation hξ₀ hξ₁ hx hL
    (eventually_of_mem (hA.mem_nhds hxA) fun y hy ↦ (hα₀ y hy).1) (hα₀ x hxA).2
    (eventually_of_mem (hB.mem_nhds hxB) fun y hy ↦ (hβB y hy).2)
    ha.self_of_nhds hb.self_of_nhds hbx
  -- An open neighbourhood `U` of `x` on which all these descriptions hold and `α₁(R) ≠ 0`.
  have hO : IsOpen (A ∩ B ∩ N ∩ (C ∩ (fun y ↦ α₁.val y ![R y]) ⁻¹' {0}ᶜ)) :=
    ((hA.inter hB).inter hN).inter (hg.continuousOn.isOpen_inter_preimage hC
      isOpen_compl_singleton)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp ((ha.and hb).and
    (hO.mem_nhds ⟨⟨⟨hxA, hxB⟩, hxN⟩, hxC, hgx⟩))
  refine ⟨U, hU, hxU, fun y hy ↦ ?_, SmoothForm.lineMapFamily (SmoothForm.funSMulₗ b α₀)
    (SmoothForm.funSMulₗ a α₁) (Real.smoothTransition.contDiff (n := ⊤)), fun t y hy ↦ ?_⟩ <;>
  obtain ⟨⟨hay, hby⟩, ⟨⟨hyA, hyB⟩, hyN⟩, hyC, hgy⟩ := hUsub hy <;>
  have hmem := mem_interpolation_iff hc (α₁ := α₁.val) (hα₀ y hyA).1 (hβB y hyB).2
    (hRℓ y hyC).1 hgy
  · -- At `s = 0` the interpolation is `ξ₀`, since `α₁(R) ≠ 0` at `y`.
    ext v
    rw [hmem, ← (hα₀ y hyA).1, RoughForm.mem_ker]
    simp only [sub_zero, one_mul, zero_mul, add_zero, mul_eq_zero]
    exact or_iff_right hgy
  rw [SmoothForm.mpullback_prodMk_lineMapFamily]
  refine ⟨hcN y hyN _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, ?_⟩
  ext v
  rw [SmoothForm.mem_kerDistribution, hmem]
  simp only [Submodule.coe_add, SetLike.val_smul, AddSubgroupClass.coe_sub,
    SmoothForm.coe_funSMulₗ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_apply, smul_apply,
    sub_apply, smul_eq_mul, hay, hby]
  constructor <;> intro h <;> linear_combination h

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Restricting a time-dependent hyperplane field to an open set.** If near every point of an
open set `W` the hyperplanes `ξ_t` are, at all times, the kernels of the slices of a smooth family
of one-forms on `M` which are contact there, then the restriction of `ξ` to `W` is a smooth family
of contact structures on `W`. -/
private theorem isContactDistributionFamily_restrict
    {ξ : ℝ → Π x : M, Submodule ℝ (TangentSpace I x)} {W : Opens M}
    (h : ∀ x ∈ W, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1, ∀ t, ∀ y ∈ U,
        IsContactFormAt
            (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val y ∧
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
            α).kerDistribution y = ξ t y) :
    IsContactDistributionFamily (I := I) (fun t (y : W) ↦ ξ t y) := by
  refine isContactDistributionFamily_iff.2 fun t y ↦ ?_
  obtain ⟨U, hU, hyU, α, hα⟩ := h y y.property
  let U' : Opens W := ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtypeVal⟩
  let αW : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × W) ℝ 1 := SmoothForm.mpullback
    (Prod.map id (Subtype.val : W → M)) (contMDiff_id.prodMap contMDiff_subtypeVal) α
  refine ⟨U', hyU, SmoothForm.mpullback (Prod.map id (Subtype.val : U' → W))
    (contMDiff_id.prodMap contMDiff_subtypeVal) αW,
    isLocalContactFormFamily_iff.2 (Filter.Eventually.of_forall fun t' ↦ ?_)⟩
  rw [SmoothForm.mpullback_prodMk_mpullback_prodMap _ contMDiff_subtypeVal,
    SmoothForm.mpullback_prodMk_mpullback_prodMap _ contMDiff_subtypeVal]
  refine ⟨SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun z ↦
    (SmoothForm.isContactFormAt_mpullback_subtype_val_iff _ z).2
      ((SmoothForm.isContactFormAt_mpullback_subtype_val_iff _ (z : W)).2 (hα t' _ z.property).1),
    fun z ↦ ?_⟩
  rw [SmoothForm.kerDistribution_mpullback, SmoothForm.kerDistribution_mpullback,
    (hα t' _ z.property).2, Submodule.comap_mfderiv_subtype_val,
    Submodule.comap_mfderiv_subtype_val]
  -- The tangent spaces of `U'`, `W` and `M` are the same, so this is the identity of `ξ t' z`.
  exact (Submodule.comap_mfderiv_subtype_val (U := U') (x := z) (ξ t' z)).symm

/-! ### Relative Gray stability for contact structures agreeing to first order -/

variable [SigmaCompactSpace M] [I.Boundaryless]

/-- **Contact structures agreeing to first order along a set are related by a contactomorphism
fixing it.** Let `ξ₀` be a contact structure and `ξ₁` a smooth hyperplane field on a Hausdorff
σ-compact boundaryless manifold, and let `K` be a set at each point `x` of which the hyperplanes
agree, `ξ₁ x = ξ₀ x`, and so do the Levi forms, read in the common contact line
`T_x M ⧸ ξ₀ x`. Then there is a smooth partial diffeomorphism `φ` of `M`, whose source and target
are open neighbourhoods of `K`, which fixes every point of `K` and whose differential carries `ξ₀`
onto `ξ₁` at every point of its source. No contact form, coorientation or compactness is
assumed. -/
theorem IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_of_distributionLeviForm_eq
    (hξ₀ : IsContactDistribution I ∞ ξ₀)
    (hξ₁ : IsContMDiffDistribution I ∞ (finrank ℝ E - 1) ξ₁) {K : Set M}
    (hK : ∀ x ∈ K, ξ₁ x = ξ₀ x)
    (hL : ∀ x (hx : x ∈ K) (u v : ξ₀ x),
      distributionLeviForm ξ₁ x (Submodule.inclusion (hK x hx).ge u)
          (Submodule.inclusion (hK x hx).ge v) =
        Submodule.factor (hK x hx).ge (distributionLeviForm ξ₀ x u v)) :
    ∃ φ : PartialDiffeomorph I I M M ∞, K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ x ∈ K, φ x = x) ∧
      ∀ x ∈ φ.source, (ξ₀ x).map (mfderiv I I φ x).toLinearMap = ξ₁ (φ x) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨(Diffeomorph.refl I M ∞).toPartialDiffeomorph.restrOpen ∅ isOpen_empty, by simp,
      by simp, by simp, fun x hx ↦ by simp at hx⟩
  have : Nonempty M := ⟨x₀⟩
  -- A line field `ℓ` complementary to `ξ₀`, along which the hyperplanes are interpolated.
  obtain ⟨ℓ, hℓ, hc⟩ := hξ₀.isContMDiffDistribution.exists_isCompl
  rw [show finrank ℝ E - (finrank ℝ E - 1) = 1 by
    have := hξ₀.finrank_sub_one_add_one; omega] at hℓ
  -- Near each point of `K` the interpolations are kernels of contact forms; let `W` be the union
  -- of these neighbourhoods.
  choose U hU hxU h0 α hα using fun x (hx : x ∈ K) ↦
    exists_isOpen_isContactFormAt_kerDistribution_eq hξ₀ hξ₁ hℓ hc (hK x hx) (hL x hx)
  let W : Opens M := ⟨⋃ x, ⋃ hx : x ∈ K, U x hx, isOpen_iUnion fun x ↦ isOpen_iUnion (hU x)⟩
  have hKW : K ⊆ W := fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, hxU x hx⟩
  have hW : Nonempty W := ⟨⟨x₀, hKW hx₀⟩⟩
  -- On `W` the reparametrized interpolations form a smooth family of contact structures, which
  -- does not move along `K`.
  have hfam : IsContactDistributionFamily (I := I)
      (fun t (y : W) ↦ interpolation ξ₁ hc (Real.smoothTransition t) y) :=
    isContactDistributionFamily_restrict fun y hy ↦ by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      exact ⟨U x hx, hU x hx, hyx, α x hx, hα x hx⟩
  obtain ⟨Ψ, hsrc, htgt, hfix, hΨ⟩ := hfam.exists_partialDiffeomorph_map_mfderiv_eq
    (K := Subtype.val ⁻¹' K) (fun y hy u ↦ (interpolation_of_eq hc (hK y hy) _).trans
      (interpolation_of_eq hc (hK y hy) _).symm) 0 1
  -- Read `Ψ` in `M`: on `W` its lift has the values and the differentials of `Ψ`.
  refine ⟨Ψ.liftOpens hW hW, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [PartialDiffeomorph.liftOpens_source]
    exact ⟨⟨x, hKW hx⟩, hsrc hx, rfl⟩
  · rw [PartialDiffeomorph.liftOpens_target]
    exact ⟨⟨x, hKW hx⟩, htgt hx, rfl⟩
  · exact (Ψ.liftOpens_apply_coe hW hW ⟨x, hKW hx⟩).trans
      (congrArg Subtype.val (hfix ⟨x, hKW hx⟩ hx))
  rw [PartialDiffeomorph.liftOpens_source] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  -- At time `0` the interpolation is `ξ₀` on `W`, and at time `1` it is `ξ₁`.
  obtain ⟨x, hxK, hyx⟩ := mem_iUnion₂.1 y.property
  have h := hΨ y hy
  rw [Real.smoothTransition.zero, Real.smoothTransition.one, h0 x hxK y hyx,
    interpolation_one] at h
  rw [Ψ.liftOpens_apply_coe hW hW y, ← h]
  exact Submodule.ext fun w ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    Iff.of_eq (congrArg (· = w) (Ψ.mfderiv_liftOpens_apply_coe hW hW y u))

end Manifold

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.Quotient
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Levi form of a distribution

Let `D` be a `C¹` distribution on a manifold `M`. Its **Levi form** at a point `x` is the bilinear
map

`L_D x : D x × D x → T_x M ⧸ D x`, `L_D x (V x, W x) = -[V, W] x mod D x`,

where `V` and `W` are any vector fields that are differentiable at `x` and tangent to `D` near `x`.
The class of `[V, W] x` modulo `D x` depends only on the values `V x` and `W x`: in a local frame
of `D`, a vector field tangent to `D` and vanishing at `x` has coefficients vanishing at `x`, and
the product rule for the Lie bracket then puts its bracket with any vector field in `D x`. The
Levi form is antisymmetric, and it vanishes identically exactly when `D` is involutive. A
hyperplane field is a contact structure when its Levi form is nondegenerate. The sign is the one
for which, when `D = ker α`, the isomorphism `T_x M ⧸ D x ≃ 𝕜` induced by `α` carries the Levi form
to the restriction of `dα` to `D`.

The Levi form is natural: a `C²` local diffeomorphism whose differential carries `D` onto a `C¹`
distribution `D'` near `x` carries the Levi form of `D` at `x` to that of `D'`, since it relates
extensions of tangent vectors of `D` to extensions of their images, and the Lie bracket of related
vector fields is related. This is what makes the Levi form, and the conformal symplectic normal
spaces of isotropic submanifolds built from it, invariants of contactomorphisms.

A second form of naturality (`TauCeti.distributionLeviForm_restrict_mfderiv`) asks only for a `C²`
map with invertible differential at `x`, mapping `D x` into `D' (f x)`, whose inverse differentials
map `D'` into `D` near `x`, for `C¹` distributions `D` and `D'`. It follows from the naturality of
the Lie bracket under pullback of vector fields, and is stated with the induced map of quotients.

The Levi form takes values in the quotient bundle `TM ⧸ D`
(`TauCeti.IsContMDiffDistribution.quotientPrebundle`), and it is a smooth section of it along
smooth sections of `D`: for `C^(m+1)` sections `U` and `V` of a `C^n` distribution `D`, with
`1 ≤ n` and `m ≤ n`, the section `x ↦ L_D(U x, V x) = -[U, V] x mod D x` of `TM ⧸ D` is `C^m`,
being the image of the `C^m` vector field `[V, U]` under the `C^n` quotient map `TM → TM ⧸ D`.

**The Levi condition along a segment.** If `A₀` and `A₁` both map `D x` into `D' y` and carry the
Levi form of `D` at `x` to that of `D'` at `y` through the same map of normal spaces, and the Levi
form of `D'` vanishes on the values of `A₁ - A₀` on `D x`, then every combination
`(1 - b) A₀ + b A₁` also carries the Levi form of `D` to that of `D'` through the same map
(`TauCeti.distributionLeviForm_one_sub_smul_add_smul_apply`). This is the convexity step for
gluing first-order data along isotropic submanifolds of contact manifolds by partitions of unity.

## Main definitions

* `TauCeti.distributionLeviForm D x`: the Levi form of `D` at `x`, computed from a `C¹` local frame
  near `x`, and zero when there is none.

## Main results

* `TauCeti.IsDistributionFrameOn.mlieBracket_mem_of_apply_eq_zero`: the Lie bracket at `x` of a
  vector field tangent to `D` near `x` and vanishing at `x` with any vector field lies in `D x`.
* `TauCeti.IsDistributionFrameOn.mlieBracket_sub_mlieBracket_mem`: modulo `D x`, the Lie bracket at
  `x` of two vector fields tangent to `D` depends only on their values at `x`.
* `TauCeti.IsDistributionFrameOn.distributionLeviForm_apply` and
  `TauCeti.distributionLeviForm_apply`: the Levi form is the negated Lie bracket modulo `D`, for
  any extensions, given a `C¹` local frame near `x` or a global `C¹` distribution structure.
* `TauCeti.IsDistributionFrameOn.distributionLeviForm_apply_eq_zero_iff` and
  `TauCeti.distributionLeviForm_apply_eq_zero_iff`: the Levi form vanishes on two values exactly
  when the Lie bracket of their extensions is tangent to `D`.
* `TauCeti.distributionLeviForm_mfderivRestrictEquiv`: the Levi form is natural under local
  diffeomorphisms: if `f` pulls a `C¹` distribution `D'` back to `D` near `x`, then `df_x` carries
  the Levi form of `D` at `x` to that of `D'` at `f x`, through the isomorphism of normal spaces
  `T_x M ⧸ D x ≃ T_(f x) N ⧸ D' (f x)` it induces (`IsLocalDiffeomorphAt.mfderivQuotientEquiv`).
* `TauCeti.bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt`: nondegeneracy of the Levi
  form is invariant under local diffeomorphisms.
* `TauCeti.IsContMDiffDistribution.contMDiffOn_totalSpace_distributionLeviForm` and
  `TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_distributionLeviForm`: along `C^(m+1)`
  sections of `D`, the Levi form is a `C^m` section of the quotient bundle `TM ⧸ D`.
* `TauCeti.distributionLeviForm_swap` and `TauCeti.distributionLeviForm_self`: the Levi form is
  antisymmetric and alternating.
* `TauCeti.distributionLeviForm_one_sub_smul_add_smul_apply`: the Levi condition on first-order
  data holds along a segment whose direction takes isotropic values.
* `TauCeti.distributionLeviForm_eq_zero_iff`: vanishing at a point can be tested on local
  regular tangent fields.
* `TauCeti.isInvolutiveDistribution_iff_distributionLeviForm_eq_zero`: a `C¹` distribution is
  involutive exactly when its Levi form vanishes at every point.
* `TauCeti.distributionLeviForm_restrict_mfderiv`: naturality, for a `C²` map whose differentials
  carry `D` onto `D'` near a point: the differential carries the Levi form of `D` to that of `D'`,
  up to the induced map `T_x M ⧸ D x → T_(f x) M' ⧸ D' (f x)` of quotients.
* `PartialDiffeomorph.distributionLeviForm_restrict_mfderiv`: a partial diffeomorphism whose
  differentials carry `D` onto `D'` preserves Levi forms.
* `PartialDiffeomorph.distributionLeviForm_comap_mfderiv_comp_subtypeVal`: on the source of a
  partial diffeomorphism `Ψ`, the restriction of `D` and the pullback of `D'` along `Ψ` have the
  same Levi form at each point where `dΨ` carries the first-order data of `D` to those of `D'`.
* `TauCeti.distributionLeviForm_standardContactDistribution_apply` and
  `TauCeti.distributionLeviForm_standardContactDistribution_ne_zero`: the Levi form of the standard
  contact distribution `ker (dz - x dy)` on `ℝ³` sends its frame `∂_x`, `∂_y + x ∂_z` to
  `-∂_z mod ker (dz - x dy)`, so it is nonzero at every point.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Chapter 1 (contact structures as maximally non-integrable hyperplane fields).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 19
  (local frames of distributions and involutivity).
-/

public section

noncomputable section

open Set Filter Function Module VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {n : ℕ∞ω} {k : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {x : M}

namespace IsDistributionFrameOn

variable {ι : Type*} {X : ι → Π y : M, TangentSpace I y} {U : Set M}
  {V V' W W' : Π y : M, TangentSpace I y}

private theorem mdifferentiableAt_extend (hX : IsDistributionFrameOn I n D X U) (hn : 1 ≤ n)
    (hU : U ∈ 𝓝 x) (u : D x) :
    MDiffAt (T% (hX.isSubbundleFrameOn.extend (mem_of_mem_nhds hU) u)) x :=
  ((hX.isSubbundleFrameOn.contMDiffOn_extend hX.contMDiffOn _ u).contMDiffAt hU).mdifferentiableAt
    (zero_lt_one.trans_le hn).ne'

variable [CompleteSpace E]

/-- The Levi form at `x` computed from a `C¹` frame on a neighbourhood of `x`, using the
constant-coefficient extensions of vectors of `D x`. -/
private def leviForm (hX : IsDistributionFrameOn I 1 D X U) (hU : U ∈ 𝓝 x) :
    D x →ₗ[𝕜] D x →ₗ[𝕜] TangentSpace I x ⧸ D x :=
  have hd := hX.mdifferentiableAt_extend le_rfl hU
  let hF := hX.isSubbundleFrameOn
  LinearMap.mk₂ 𝕜
    (fun u v ↦ -(D x).mkQ (mlieBracket I (hF.extend (mem_of_mem_nhds hU) u)
      (hF.extend (mem_of_mem_nhds hU) v) x))
    (fun u u' v ↦ by rw [hF.extend_add, mlieBracket_add_left (hd u) (hd u'), map_add, neg_add])
    (fun c u v ↦ by rw [hF.extend_smul, mlieBracket_const_smul_left (hd u), map_smul, smul_neg])
    (fun u v v' ↦ by rw [hF.extend_add, mlieBracket_add_right (hd v) (hd v'), map_add, neg_add])
    (fun c u v ↦ by rw [hF.extend_smul, mlieBracket_const_smul_right (hd v), map_smul, smul_neg])

variable [IsRCLikeNormedField 𝕜]

/-- The Lie bracket at `x` of a vector field `V` with any vector field `W` lies in `D x` when `V`
is differentiable at `x`, tangent to `D` near `x` and zero at `x`, provided `D` has a `C^n` local
frame near `x` with `1 ≤ n`. -/
theorem mlieBracket_mem_of_apply_eq_zero [Finite ι] (hX : IsDistributionFrameOn I n D X U)
    (hn : 1 ≤ n) (hU : U ∈ 𝓝 x) (hV : MDiffAt (T% V) x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y)
    (hVx : V x = 0) (W : Π y : M, TangentSpace I y) : mlieBracket I V W x ∈ D x := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc, hVc⟩ := hX.exists_mdifferentiableAt_coeff hn hU hV hVD
  have hXd (i : ι) : MDiffAt (T% (X i)) x :=
    ((hX.contMDiffOn i).contMDiffAt hU).mdifferentiableAt (zero_lt_one.trans_le hn).ne'
  -- The coefficients vanish at `x`, since the frame is linearly independent there.
  have hc0 : ∀ i, c i x = 0 :=
    Fintype.linearIndependent_iff.mp (hX.linearIndependent (mem_of_mem_nhds hU)) _
      (hVc.self_of_nhds ▸ hVx)
  have hsum (s : Finset ι) : MDiffAt (T% (∑ i ∈ s, c i • X i)) x := by
    rw [Finset.sum_fn]
    exact MDifferentiableAt.sum_section fun i _ ↦ (hc i).smul_section (hXd i)
  -- By the product rule, each term `c i • X i` contributes `-(dc i (W x)) • X i x ∈ D x`.
  have key (s : Finset ι) : mlieBracket I (∑ i ∈ s, c i • X i) W x ∈ D x := by
    induction s using Finset.induction_on with
    | empty => simp [mlieBracket_zero_left]
    | insert a s has ih =>
      rw [Finset.sum_insert has, mlieBracket_add_left ((hc a).smul_section (hXd a)) (hsum s),
        mlieBracket_smul_left (hc a) (hXd a), hc0 a, zero_smul, add_zero]
      exact (D x).add_mem
        ((D x).smul_mem _ (hX.isSubbundleFrameOn.apply_mem a (mem_of_mem_nhds hU))) ih
  have hVc' : V =ᶠ[𝓝 x] ∑ i, c i • X i := hVc.mono fun y hy ↦
    hy.trans (Finset.sum_apply y Finset.univ fun i ↦ c i • X i).symm
  rw [hVc'.mlieBracket_vectorField_eq (EventuallyEq.refl _ W)]
  exact key Finset.univ

/-- **Tensoriality of the Lie bracket modulo a distribution.** If `D` has a `C^n` local frame near
`x` with `1 ≤ n`, and the vector fields `V, V', W, W'` are differentiable at `x` and tangent to `D`
near `x`, with `V x = V' x` and `W x = W' x`, then `[V, W] x - [V', W'] x ∈ D x`. -/
theorem mlieBracket_sub_mlieBracket_mem [Finite ι] (hX : IsDistributionFrameOn I n D X U)
    (hn : 1 ≤ n)
    (hU : U ∈ 𝓝 x) (hV : MDiffAt (T% V) x) (hV' : MDiffAt (T% V') x) (hW : MDiffAt (T% W) x)
    (hW' : MDiffAt (T% W') x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y) (hV'D : ∀ᶠ y in 𝓝 x, V' y ∈ D y)
    (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) (hW'D : ∀ᶠ y in 𝓝 x, W' y ∈ D y) (hVx : V x = V' x)
    (hWx : W x = W' x) : mlieBracket I V W x - mlieBracket I V' W' x ∈ D x := by
  have hVV' := mdifferentiableAt_sub_section hV hV'
  have hWW' := mdifferentiableAt_sub_section hW hW'
  have h₁ := hX.mlieBracket_mem_of_apply_eq_zero hn hU hVV'
    (by filter_upwards [hVD, hV'D] with y h h' using (D y).sub_mem h h') (sub_eq_zero.mpr hVx) W
  have h₂ := hX.mlieBracket_mem_of_apply_eq_zero hn hU hWW'
    (by filter_upwards [hWD, hW'D] with y h h' using (D y).sub_mem h h') (sub_eq_zero.mpr hWx) V'
  have e₁ : mlieBracket I V W x = mlieBracket I V' W x + mlieBracket I (V - V') W x := by
    rw [← mlieBracket_add_left hV' hVV', add_sub_cancel]
  have e₂ : mlieBracket I V' W x = mlieBracket I V' W' x - mlieBracket I (W - W') V' x := by
    rw [mlieBracket_swap_apply (V := W - W'), sub_neg_eq_add,
      ← mlieBracket_add_right hW' hWW', add_sub_cancel]
  rw [e₁, e₂]
  convert (D x).sub_mem h₁ h₂ using 1
  abel

private theorem leviForm_apply [Finite ι] (hX : IsDistributionFrameOn I 1 D X U) (hU : U ∈ 𝓝 x)
    {V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y) (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) :
    hX.leviForm hU ⟨V x, hVD.self_of_nhds⟩ ⟨W x, hWD.self_of_nhds⟩ =
      -(D x).mkQ (mlieBracket I V W x) := by
  have hx := mem_of_mem_nhds hU
  let hF := hX.isSubbundleFrameOn
  have hext (u : D x) : ∀ᶠ y in 𝓝 x, hF.extend hx u y ∈ D y :=
    eventually_of_mem hU fun _ hy ↦ hF.extend_mem hx u hy
  let u : D x := ⟨V x, hVD.self_of_nhds⟩
  let v : D x := ⟨W x, hWD.self_of_nhds⟩
  have h := hX.mlieBracket_sub_mlieBracket_mem le_rfl hU (hX.mdifferentiableAt_extend le_rfl hU u)
    hV (hX.mdifferentiableAt_extend le_rfl hU v) hW (hext u) hVD (hext v) hWD
    (hF.extend_apply_self hx u) (hF.extend_apply_self hx v)
  simp only [leviForm, LinearMap.mk₂_apply, neg_inj]
  exact (Submodule.Quotient.eq (D x)).mpr h

end IsDistributionFrameOn

variable [CompleteSpace E]

open scoped Classical in
variable (D x) in
/-- The **Levi form** of a distribution `D` at `x`: the bilinear map
`D x × D x → T_x M ⧸ D x` sending `(V x, W x)` to the class of `-[V, W] x`, for vector fields `V`
and `W` differentiable at `x` and tangent to `D` near `x` (`TauCeti.distributionLeviForm_apply`).
It is computed from a `C¹` local frame of `D` on a neighbourhood of `x`, and is defined to be zero
when there is no such frame. -/
def distributionLeviForm : D x →ₗ[𝕜] D x →ₗ[𝕜] TangentSpace I x ⧸ D x :=
  if h : ∃ (m : ℕ) (X : Fin m → Π y : M, TangentSpace I y) (U : Set M),
      U ∈ 𝓝 x ∧ IsDistributionFrameOn I 1 D X U then
    h.choose_spec.choose_spec.choose_spec.2.leviForm h.choose_spec.choose_spec.choose_spec.1
  else 0

/-- The Levi form of a distribution is antisymmetric. -/
theorem distributionLeviForm_swap (u v : D x) :
    distributionLeviForm D x v u = -distributionLeviForm D x u v := by
  unfold distributionLeviForm
  split_ifs with h
  · simp only [IsDistributionFrameOn.leviForm, LinearMap.mk₂_apply, neg_neg]
    rw [mlieBracket_swap_apply, map_neg, neg_neg]
  · simp

/-- The Levi form of a distribution is alternating: it vanishes on the diagonal. -/
@[simp]
theorem distributionLeviForm_self (u : D x) : distributionLeviForm D x u u = 0 := by
  unfold distributionLeviForm
  split_ifs with h
  · simp [IsDistributionFrameOn.leviForm]
  · simp

/-- The Levi form of a distribution is an alternating bilinear map. -/
theorem isAlt_distributionLeviForm : (distributionLeviForm D x).IsAlt :=
  distributionLeviForm_self

/-! ### The Levi condition along a segment -/

section Segment

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {D' : Π y : N, Submodule 𝕜 (TangentSpace J y)}

/-- **The Levi condition is affine when the difference is isotropic.** Let `A₀` and `A₁` be linear
maps `T_x M → T_y N` mapping `D x` into `D' y` and carrying the Levi form of `D` at `x` to that of
`D'` at `y` through a linear map `c` of normal spaces. If the Levi form of `D'` vanishes on the
values of `A₁ - A₀` on `D x`, then every combination `(1 - b) A₀ + b A₁` carries the Levi form in
the same way. -/
theorem distributionLeviForm_one_sub_smul_add_smul_apply
    {y : N} {c : (TangentSpace I x ⧸ D x) →ₗ[𝕜] TangentSpace J y ⧸ D' y}
    {A₀ A₁ : TangentSpace I x →ₗ[𝕜] TangentSpace J y}
    (h₀ : ∀ w : D x, A₀ w ∈ D' y) (h₁ : ∀ w : D x, A₁ w ∈ D' y)
    (hL₀ : ∀ (u v : D x) (hu : A₀ u ∈ D' y) (hv : A₀ v ∈ D' y),
      distributionLeviForm D' y ⟨A₀ u, hu⟩ ⟨A₀ v, hv⟩ = c (distributionLeviForm D x u v))
    (hL₁ : ∀ (u v : D x) (hu : A₁ u ∈ D' y) (hv : A₁ v ∈ D' y),
      distributionLeviForm D' y ⟨A₁ u, hu⟩ ⟨A₁ v, hv⟩ = c (distributionLeviForm D x u v))
    (hd : ∀ (u v : D x) (hu : A₁ u - A₀ u ∈ D' y) (hv : A₁ v - A₀ v ∈ D' y),
      distributionLeviForm D' y ⟨A₁ u - A₀ u, hu⟩ ⟨A₁ v - A₀ v, hv⟩ = 0)
    (b : 𝕜) (u v : D x) (hu : ((1 - b) • A₀ + b • A₁) u ∈ D' y)
    (hv : ((1 - b) • A₀ + b • A₁) v ∈ D' y) :
    distributionLeviForm D' y ⟨((1 - b) • A₀ + b • A₁) u, hu⟩ ⟨((1 - b) • A₀ + b • A₁) v, hv⟩ =
      c (distributionLeviForm D x u v) := by
  have hm (w : D x) : A₁ w - A₀ w ∈ D' y := sub_mem (h₁ w) (h₀ w)
  -- Write `A₁ w = A₀ w + (A₁ w - A₀ w)` and `A w = A₀ w + b (A₁ w - A₀ w)`.
  have e₁ (w : D x) : (⟨A₁ w, h₁ w⟩ : D' y) = ⟨A₀ w, h₀ w⟩ + ⟨A₁ w - A₀ w, hm w⟩ :=
    Subtype.ext (by simp)
  have e (w : D x) (hw : ((1 - b) • A₀ + b • A₁) w ∈ D' y) :
      (⟨((1 - b) • A₀ + b • A₁) w, hw⟩ : D' y) = ⟨A₀ w, h₀ w⟩ + b • ⟨A₁ w - A₀ w, hm w⟩ :=
    Subtype.ext (by
      simp only [Submodule.coe_add, Submodule.coe_smul, LinearMap.add_apply, LinearMap.smul_apply]
      module)
  -- Expanding the Levi form on `A₀ + b (A₁ - A₀)`, the quadratic term in `b` vanishes by `hd`,
  -- and the Levi condition for `A₁` (the case `b = 1`) makes the linear term vanish.
  have h := hL₁ u v (h₁ u) (h₁ v)
  rw [e₁ u, e₁ v, ← hL₀ u v (h₀ u) (h₀ v)] at h
  simp only [map_add, LinearMap.add_apply, hd, add_zero, add_assoc] at h
  rw [e u hu, e v hv, ← hL₀ u v (h₀ u) (h₀ v)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hd, smul_zero,
    add_zero]
  rw [add_assoc, ← smul_add, add_eq_left.1 h, smul_zero, add_zero]

end Segment

variable [IsRCLikeNormedField 𝕜]

/-- **The Levi form is the Lie bracket modulo the distribution.** If `D` has a `C^n` local frame
on a neighbourhood of `x`, with `1 ≤ n`, and the vector fields `V` and `W` are differentiable at
`x` and tangent to `D` near `x`, then the Levi form of `D` at `x` sends `(V x, W x)` to the class
of `-[V, W] x` modulo `D x`. -/
theorem IsDistributionFrameOn.distributionLeviForm_apply {ι : Type*} [Finite ι]
    {X : ι → Π y : M, TangentSpace I y} {U : Set M} (hX : IsDistributionFrameOn I n D X U)
    (hn : 1 ≤ n) (hU : U ∈ 𝓝 x) {V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (hW : MDiffAt (T% W) x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y) (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) :
    distributionLeviForm D x ⟨V x, hVD.self_of_nhds⟩ ⟨W x, hWD.self_of_nhds⟩ =
      -(D x).mkQ (mlieBracket I V W x) := by
  -- Reindex the frame by `Fin m` to witness the existence of a frame in the definition.
  have h : ∃ (m : ℕ) (X : Fin m → Π y : M, TangentSpace I y) (U : Set M),
      U ∈ 𝓝 x ∧ IsDistributionFrameOn I 1 D X U := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine ⟨m, fun j ↦ X (e.symm j), U, hU, fun j ↦ (hX.of_le hn).contMDiffOn _,
      fun hy ↦ (hX.linearIndependent hy).comp _ e.symm.injective, fun hy ↦ ?_⟩
    rw [← hX.span_eq hy, ← e.symm.surjective.range_comp (X · _)]
    rfl
  rw [distributionLeviForm, dite_eq_left h]
  exact IsDistributionFrameOn.leviForm_apply _ _ hV hW hVD hWD

/-- The Levi form of `D` vanishes on `(V x, W x)` exactly when the Lie bracket `[V, W] x` is
tangent to `D`, for vector fields `V` and `W` differentiable at `x` and tangent to `D` near `x`,
provided `D` has a `C^n` local frame on a neighbourhood of `x`, with `1 ≤ n`. -/
theorem IsDistributionFrameOn.distributionLeviForm_apply_eq_zero_iff {ι : Type*} [Finite ι]
    {X : ι → Π y : M, TangentSpace I y} {U : Set M} (hX : IsDistributionFrameOn I n D X U)
    (hn : 1 ≤ n) (hU : U ∈ 𝓝 x) {V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (hW : MDiffAt (T% W) x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y) (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) :
    distributionLeviForm D x ⟨V x, hVD.self_of_nhds⟩ ⟨W x, hWD.self_of_nhds⟩ = 0 ↔
      mlieBracket I V W x ∈ D x := by
  rw [hX.distributionLeviForm_apply hn hU hV hW hVD hWD, neg_eq_zero, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

/-- **The Levi form is the Lie bracket modulo the distribution.** For a `C^n` distribution `D` with
`1 ≤ n`, and vector fields `V` and `W` differentiable at `x` and tangent to `D` near `x`, the Levi
form of `D` at `x` sends `(V x, W x)` to the class of `-[V, W] x` modulo `D x`. -/
theorem distributionLeviForm_apply (hD : IsContMDiffDistribution I n k D) (hn : 1 ≤ n)
    {V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y) (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) :
    distributionLeviForm D x ⟨V x, hVD.self_of_nhds⟩ ⟨W x, hWD.self_of_nhds⟩ =
      -(D x).mkQ (mlieBracket I V W x) := by
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.mp hD x
  exact hX.distributionLeviForm_apply hn (hU.mem_nhds hxU) hV hW hVD hWD

/-- The Levi form of `D` vanishes on `(V x, W x)` exactly when the Lie bracket `[V, W] x` is
tangent to `D`, for vector fields `V` and `W` differentiable at `x` and tangent to `D` near `x`. -/
theorem distributionLeviForm_apply_eq_zero_iff (hD : IsContMDiffDistribution I n k D) (hn : 1 ≤ n)
    {V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y) (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) :
    distributionLeviForm D x ⟨V x, hVD.self_of_nhds⟩ ⟨W x, hWD.self_of_nhds⟩ = 0 ↔
      mlieBracket I V W x ∈ D x := by
  obtain ⟨U, hU, hxU, X, hX⟩ := isContMDiffDistribution_iff.mp hD x
  exact hX.distributionLeviForm_apply_eq_zero_iff hn (hU.mem_nhds hxU) hV hW hVD hWD

/-- The Levi form vanishes at a point exactly when brackets of `C^n` local tangent fields
belong to the distribution there, for a `C^n` distribution with `1 ≤ n`. The fields are only
required to be regular and tangent on an open neighbourhood of the point. -/
theorem distributionLeviForm_eq_zero_iff (hD : IsContMDiffDistribution I n k D) (hn : 1 ≤ n) :
    distributionLeviForm D x = 0 ↔
      ∀ ⦃U : Set M⦄, IsOpen U → x ∈ U → ∀ ⦃V W : Π y : M, TangentSpace I y⦄,
        CMDiff[U] n (T% V) → CMDiff[U] n (T% W) → (∀ y ∈ U, V y ∈ D y) →
          (∀ y ∈ U, W y ∈ D y) → mlieBracket I V W x ∈ D x := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  constructor
  · intro hzero U hU hxU V W hV hW hVD hWD
    apply (distributionLeviForm_apply_eq_zero_iff hD hn
      ((hV.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hn0)
      ((hW.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hn0)
      (eventually_of_mem (hU.mem_nhds hxU) hVD)
      (eventually_of_mem (hU.mem_nhds hxU) hWD)).mp
    rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]
  · intro h
    ext u v
    obtain ⟨U, hU, hxU, V, hV, hVD, hVx⟩ := hD.exists_contMDiffOn_apply_eq u
    obtain ⟨U', hU', hxU', W, hW, hWD, hWx⟩ := hD.exists_contMDiffOn_apply_eq v
    have hmem := h (hU.inter hU') ⟨hxU, hxU'⟩ (hV.mono inter_subset_left)
      (hW.mono inter_subset_right) (fun y hy ↦ hVD y hy.1) (fun y hy ↦ hWD y hy.2)
    rw [show u = ⟨V x, hVD x hxU⟩ from Subtype.ext hVx.symm,
      show v = ⟨W x, hWD x hxU'⟩ from Subtype.ext hWx.symm,
      LinearMap.zero_apply, LinearMap.zero_apply]
    exact (distributionLeviForm_apply_eq_zero_iff hD hn
      ((hV.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hn0)
      ((hW.contMDiffAt (hU'.mem_nhds hxU')).mdifferentiableAt hn0)
      (eventually_of_mem (hU.mem_nhds hxU) hVD)
      (eventually_of_mem (hU'.mem_nhds hxU') hWD)).mpr hmem

/-- **The Levi form of an involutive distribution vanishes.** No regularity of `D` is needed: the
form is zero by definition at points without a `C¹` local frame, and is computed by brackets of
tangent fields elsewhere. -/
theorem IsInvolutiveDistribution.distributionLeviForm_eq_zero
    (hinv : IsInvolutiveDistribution I D) (x : M) : distributionLeviForm D x = 0 := by
  by_cases hframe : ∃ (m : ℕ) (X : Fin m → Π y : M, TangentSpace I y) (U : Set M),
      U ∈ 𝓝 x ∧ IsDistributionFrameOn I 1 D X U
  · obtain ⟨m, X, U, hU, hX⟩ := hframe
    have hx := mem_of_mem_nhds hU
    have hxU := mem_interior_iff_mem_nhds.2 hU
    let hF := hX.isSubbundleFrameOn
    have hd (w : D x) : MDiff[interior U] (T% (hF.extend hx w)) :=
      ((hF.contMDiffOn_extend hX.contMDiffOn hx w).mono interior_subset).mdifferentiableOn (by simp)
    have hda (w : D x) : MDiffAt (T% (hF.extend hx w)) x :=
      ((hF.contMDiffOn_extend hX.contMDiffOn hx w).contMDiffAt hU).mdifferentiableAt (by simp)
    have hev (w : D x) : ∀ᶠ y in 𝓝 x, hF.extend hx w y ∈ D y :=
      eventually_of_mem hU fun _ hy ↦ hF.extend_mem hx w hy
    ext u v
    have hmem := hinv.mlieBracket_mem isOpen_interior (hd u) (hd v)
      (fun y hy ↦ hF.extend_mem hx u (interior_subset hy))
      (fun y hy ↦ hF.extend_mem hx v (interior_subset hy)) hxU
    have key := (hX.distributionLeviForm_apply_eq_zero_iff le_rfl hU (hda u) (hda v) (hev u)
      (hev v)).2 hmem
    have e (w : D x) : (⟨hF.extend hx w x, (hev w).self_of_nhds⟩ : D x) = w :=
      Subtype.ext (hF.extend_apply_self hx w)
    rw [e u, e v] at key
    simpa using key
  · unfold distributionLeviForm
    rw [dite_eq_right hframe]

/-- **A `C¹` distribution is involutive exactly when its Levi form vanishes.** -/
theorem isInvolutiveDistribution_iff_distributionLeviForm_eq_zero
    (hD : IsContMDiffDistribution I n k D) (hn : 1 ≤ n) :
    IsInvolutiveDistribution I D ↔ ∀ x, distributionLeviForm D x = 0 := by
  refine ⟨fun hinv x ↦ hinv.distributionLeviForm_eq_zero x, fun h ↦
    isInvolutiveDistribution_iff.mpr fun U hU V W hV hW hVD hWD x hx ↦ ?_⟩
  have hUx := hU.mem_nhds hx
  refine (distributionLeviForm_apply_eq_zero_iff hD hn (hV.mdifferentiableAt hUx)
    (hW.mdifferentiableAt hUx) (eventually_of_mem hUx hVD) (eventually_of_mem hUx hWD)).mp ?_
  rw [h x, LinearMap.zero_apply, LinearMap.zero_apply]

/-! ### Naturality under local diffeomorphisms -/

section Naturality

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {D' : Π y : N, Submodule 𝕜 (TangentSpace J y)} {f : M → N} {m : ℕ∞ω}

omit [IsRCLikeNormedField 𝕜] [CompleteSpace F] in
/-- Every vector `u` of `D x` extends to a vector field `V` tangent to `D` near `x` and
differentiable at `x`, which is `f`-related near `x` to a vector field `V'` tangent to `D'` near
`f x` and differentiable at `f x`. -/
private theorem exists_related_extension (hD' : IsContMDiffDistribution J n k D') (hn : 1 ≤ n)
    (hf : IsLocalDiffeomorphAt I J m f x) (hm : 2 ≤ m)
    (hDf : ∀ᶠ z in 𝓝 x, D z = (D' (f z)).comap (mfderiv I J f z).toLinearMap) (u : D x) :
    ∃ (V : Π y : M, TangentSpace I y) (V' : Π y : N, TangentSpace J y),
      MDiffAt (T% V) x ∧ MDiffAt (T% V') (f x) ∧ (∀ᶠ z in 𝓝 x, V z ∈ D z) ∧
        (∀ᶠ z in 𝓝 (f x), V' z ∈ D' z) ∧
        (∀ᶠ z in 𝓝 x, mfderiv I J f z (V z) = V' (f z)) ∧ V x = u := by
  have hm0 : m ≠ 0 := (zero_lt_two.trans_le hm).ne'
  have hfu : mfderiv I J f x u ∈ D' (f x) := Submodule.mem_comap.1 (hDf.self_of_nhds.le u.property)
  obtain ⟨U', hU', hxU', V', hV', hV'D, hV'x⟩ := hD'.exists_contMDiffOn_apply_eq ⟨_, hfu⟩
  have hV'd : MDiffAt (T% V') (f x) :=
    ((hV'.contMDiffAt (hU'.mem_nhds hxU')).mdifferentiableAt (zero_lt_one.trans_le hn).ne')
  have hinv : ∀ᶠ z in 𝓝 x, (mfderiv I J f z).IsInvertible :=
    hf.eventually.mono fun z hz ↦ hz.isInvertible_mfderiv hm0
  -- The pullback of `V'` is `f`-related to `V'` wherever the differential is invertible.
  have hrel : ∀ᶠ z in 𝓝 x, mfderiv I J f z (mpullback I J f V' z) = V' (f z) :=
    hinv.mono fun z hz ↦ by rw [mpullback_apply, hz.self_apply_inverse]
  refine ⟨mpullback I J f V', V', hV'd.mpullback_vectorField hf.contMDiffAt hinv.self_of_nhds hm,
    hV'd, ?_, eventually_of_mem (hU'.mem_nhds hxU') hV'D, hrel, ?_⟩
  · filter_upwards [hDf, hrel, hf.contMDiffAt.continuousAt.preimage_mem_nhds
      (hU'.mem_nhds hxU')] with z hz hzrel hzU
    rw [hz, Submodule.mem_comap, ContinuousLinearMap.coe_coe, hzrel]
    exact hV'D _ hzU
  · apply hinv.self_of_nhds.injective
    rw [hrel.self_of_nhds, hV'x]

/-- **The Levi form is natural under local diffeomorphisms.** Let `f : M → N` be a `C²` local
diffeomorphism at `x` and let `D'` be a `C¹` distribution on `N` whose preimage under the
differential of `f` is `D` near `x`. Then `df_x` carries the Levi form of `D` at `x` to the Levi
form of `D'` at `f x`: for `u, v ∈ D x`, `L_D' (df u, df v)` is the image of `L_D (u, v)` under the
isomorphism `T_x M ⧸ D x ≃ T_(f x) N ⧸ D' (f x)` induced by `df_x`. -/
theorem distributionLeviForm_mfderivRestrictEquiv (hD' : IsContMDiffDistribution J n k D')
    (hn : 1 ≤ n) (hf : IsLocalDiffeomorphAt I J m f x) (hm : 2 ≤ m)
    (hDf : ∀ᶠ z in 𝓝 x, D z = (D' (f z)).comap (mfderiv I J f z).toLinearMap) (u v : D x) :
    distributionLeviForm D' (f x)
        (hf.mfderivRestrictEquiv (zero_lt_two.trans_le hm).ne' hDf.self_of_nhds u)
        (hf.mfderivRestrictEquiv (zero_lt_two.trans_le hm).ne' hDf.self_of_nhds v) =
      hf.mfderivQuotientEquiv (zero_lt_two.trans_le hm).ne' hDf.self_of_nhds
        (distributionLeviForm D x u v) := by
  have : IsManifold I (minSmoothness 𝕜 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold J (minSmoothness 𝕜 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  obtain ⟨U, hU, X, hX⟩ := (hD'.of_le hn).exists_isDistributionFrameOn_of_eventually_eq_comap hf
    (by simpa [one_add_one_eq_two] using hm) hDf
  obtain ⟨V, V', hV, hV', hVD, hV'D, hVV', hVx⟩ := exists_related_extension hD' hn hf hm hDf u
  obtain ⟨W, W', hW, hW', hWD, hW'D, hWW', hWx⟩ := exists_related_extension hD' hn hf hm hDf v
  obtain rfl : u = ⟨V x, hVD.self_of_nhds⟩ := Subtype.ext hVx.symm
  obtain rfl : v = ⟨W x, hWD.self_of_nhds⟩ := Subtype.ext hWx.symm
  -- Read both Levi forms on these extensions and compare the brackets by naturality.
  have hres (Y : Π y : M, TangentSpace I y) (Y' : Π y : N, TangentSpace J y)
      (hYY' : ∀ᶠ z in 𝓝 x, mfderiv I J f z (Y z) = Y' (f z)) (hY : Y x ∈ D x) :
      hf.mfderivRestrictEquiv (zero_lt_two.trans_le hm).ne' hDf.self_of_nhds ⟨Y x, hY⟩ =
        ⟨Y' (f x), hYY'.self_of_nhds ▸ hDf.self_of_nhds.le hY⟩ :=
    Subtype.ext <| (hf.coe_mfderivRestrictEquiv_apply _ _ _).trans hYY'.self_of_nhds
  rw [hres V V' hVV', hres W W' hWW', hX.distributionLeviForm_apply le_rfl hU hV hW hVD hWD,
    distributionLeviForm_apply hD' hn hV' hW' hV'D hW'D,
    ← mfderiv_mlieBracket_of_eventually_related hf.contMDiffAt
      (by rwa [minSmoothness_of_isRCLikeNormedField]) hV hW hV' hW' hVV' hWW']
  simp

/-- **Nondegeneracy of the Levi form is invariant under local diffeomorphisms.** If a `C²` local
diffeomorphism `f` at `x` pulls a `C¹` distribution `D'` back to `D` near `x`, then the Levi form
of `D'` at `f x` is nondegenerate, in the sense that `u ↦ L_D' (u, ·)` is bijective, exactly when
that of `D` at `x` is. -/
theorem bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt
    (hD' : IsContMDiffDistribution J n k D') (hn : 1 ≤ n) (hf : IsLocalDiffeomorphAt I J m f x)
    (hm : 2 ≤ m) (hDf : ∀ᶠ z in 𝓝 x, D z = (D' (f z)).comap (mfderiv I J f z).toLinearMap) :
    Bijective (distributionLeviForm D' (f x)) ↔ Bijective (distributionLeviForm D x) := by
  set e := hf.mfderivRestrictEquiv (zero_lt_two.trans_le hm).ne' hDf.self_of_nhds
  set q := hf.mfderivQuotientEquiv (zero_lt_two.trans_le hm).ne' hDf.self_of_nhds
  -- `L_D' = Φ ∘ L_D ∘ e⁻¹`, where `Φ` transports linear maps `D x → T_x M ⧸ D x` along `e`, `q`.
  have h : ⇑(distributionLeviForm D' (f x)) =
      ⇑(e.arrowCongr q) ∘ ⇑(distributionLeviForm D x) ∘ ⇑e.symm := by
    ext u v
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.arrowCongr_apply,
      ← distributionLeviForm_mfderivRestrictEquiv hD' hn hf hm hDf, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [h, EquivLike.comp_bijective, EquivLike.bijective_comp]

end Naturality

/-! ### Naturality under maps with invertible differential -/

section NaturalityInvertible

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M'] {k' : ℕ} {D' : Π y : M', Submodule 𝕜 (TangentSpace I' y)} {f : M → M'}

omit [CompleteSpace E] [IsRCLikeNormedField 𝕜] [IsManifold I 2 M] [CompleteSpace E'] in
/-- Every vector `u` of `D x` is the value at `x` of the pullback along `f` of a vector field `V'`
which is differentiable at `f x`, tangent to `D'` near `f x` and equal to `df_x u` at `f x`, when
`f` is continuous at `x` with invertible differential there and its inverse differentials map
`D' (f y)` into `D y` near `x`. That pullback is then tangent to `D` near `x`. -/
private theorem exists_mpullback_apply_eq (hD' : IsContMDiffDistribution I' 1 k' D')
    (hf : ContinuousAt f x) (hfx : (mfderiv I I' f x).IsInvertible)
    (hfD : ∀ u ∈ D x, mfderiv I I' f x u ∈ D' (f x))
    (hfD' : ∀ᶠ y in 𝓝 x, ∀ v ∈ D' (f y), (mfderiv I I' f y).inverse v ∈ D y) (u : D x) :
    ∃ V' : Π z : M', TangentSpace I' z, MDiffAt (T% V') (f x) ∧
      ∃ hV'D : ∀ᶠ z in 𝓝 (f x), V' z ∈ D' z,
        (⟨V' (f x), hV'D.self_of_nhds⟩ : D' (f x)) = (mfderiv I I' f x).toLinearMap.restrict hfD u ∧
        ∃ hVD : ∀ᶠ y in 𝓝 x, mpullback I I' f V' y ∈ D y,
          (⟨mpullback I I' f V' x, hVD.self_of_nhds⟩ : D x) = u := by
  obtain ⟨U, hU, hxU, V', hV', hV'D, hV'x⟩ :=
    hD'.exists_contMDiffOn_apply_eq ((mfderiv I I' f x).toLinearMap.restrict hfD u)
  have hVD : ∀ᶠ y in 𝓝 x, mpullback I I' f V' y ∈ D y := by
    filter_upwards [hfD', hf.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy hyU
    exact hy _ (hV'D _ hyU)
  have hu : mpullback I I' f V' x = u := by
    simp [mpullback_apply, hV'x, hfx.inverse_apply_self]
  exact ⟨V', (hV'.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt one_ne_zero,
    eventually_of_mem (hU.mem_nhds hxU) hV'D, Subtype.ext hV'x, hVD, Subtype.ext hu⟩

/-- **Naturality of the Levi form.** Let `f : M → M'` be `C²` at `x` with invertible differential
there, and let `D`, `D'` be `C¹` distributions such that `df_x` maps `D x` into `D' (f x)`, while
near `x` the inverse differentials map `D' (f y)` into `D y`. Then `df_x` carries the Levi form of
`D` at `x` to that of `D'` at `f x`: `L_D' (df u, df v)` is the image of `L_D (u, v)` under the map
`T_x M ⧸ D x → T_(f x) M' ⧸ D' (f x)` induced by `df_x`.

The hypotheses hold at every point for a diffeomorphism whose differentials carry `D` onto `D'`,
such as a contactomorphism of contact structures. -/
theorem distributionLeviForm_restrict_mfderiv (hD : IsContMDiffDistribution I 1 k D)
    (hD' : IsContMDiffDistribution I' 1 k' D') (hf : ContMDiffAt I I' n f x) (hn : 2 ≤ n)
    (hfx : (mfderiv I I' f x).IsInvertible) (hfD : ∀ u ∈ D x, mfderiv I I' f x u ∈ D' (f x))
    (hfD' : ∀ᶠ y in 𝓝 x, ∀ v ∈ D' (f y), (mfderiv I I' f y).inverse v ∈ D y) (u v : D x) :
    distributionLeviForm D' (f x) ((mfderiv I I' f x).toLinearMap.restrict hfD u)
        ((mfderiv I I' f x).toLinearMap.restrict hfD v) =
      (D x).mapQ (D' (f x)) (mfderiv I I' f x).toLinearMap hfD (distributionLeviForm D x u v) := by
  have : IsManifold I (minSmoothness 𝕜 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I' (minSmoothness 𝕜 2) M' := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  -- Extend the images of `u` and `v` to vector fields tangent to `D'` near `f x` whose pullbacks
  -- along `f` are tangent to `D` near `x` with values `u` and `v` at `x`.
  obtain ⟨V', hV'd, hV'D, hV'x, hVD, rfl⟩ :=
    exists_mpullback_apply_eq hD' hf.continuousAt hfx hfD hfD' u
  obtain ⟨W', hW'd, hW'D, hW'x, hWD, rfl⟩ :=
    exists_mpullback_apply_eq hD' hf.continuousAt hfx hfD hfD' v
  -- The Lie bracket is natural: `[V', W'] (f x) = df_x [f^* V', f^* W'] x`.
  have hbracket : mlieBracket I' V' W' (f x) =
      mfderiv I I' f x (mlieBracket I (mpullback I I' f V') (mpullback I I' f W') x) := by
    rw [← mpullback_mlieBracket hV'd hW'd hf (by rwa [minSmoothness_of_isRCLikeNormedField]),
      mpullback_apply, hfx.self_apply_inverse]
  rw [← hV'x, ← hW'x, distributionLeviForm_apply hD' le_rfl hV'd hW'd hV'D hW'D,
    distributionLeviForm_apply hD le_rfl (hV'd.mpullback_vectorField hf hfx hn)
      (hW'd.mpullback_vectorField hf hfx hn) hVD hWD]
  simp [hbracket]

/-- **A partial diffeomorphism carrying `D` onto `D'` preserves Levi forms.** The differential of a
`C²` partial diffeomorphism `φ` whose differentials carry `D` onto `D'` at every point of its source
carries the Levi form of `D` at a point `x` of its source to that of `D'` at `φ x`, through the map
of quotients it induces. The target point is read as any `y` equal to `φ x`, to avoid transporting
tangent spaces along the equality. -/
theorem _root_.PartialDiffeomorph.distributionLeviForm_restrict_mfderiv
    (φ : PartialDiffeomorph I I' M M' n) (hD : IsContMDiffDistribution I 1 k D)
    (hD' : IsContMDiffDistribution I' 1 k' D') (hn : 2 ≤ n)
    (hφ : ∀ x ∈ φ.source, (D x).map (mfderiv I I' φ x).toLinearMap = D' (φ x)) {x : M}
    (hx : x ∈ φ.source) {y : M'} (hy : φ x = y)
    (hle : D x ≤ (D' y).comap (mfderiv I I' φ x).toLinearMap) (u v : D x) :
    distributionLeviForm D' y ((mfderiv I I' φ x).toLinearMap.restrict hle u)
        ((mfderiv I I' φ x).toLinearMap.restrict hle v) =
      (D x).mapQ (D' y) (mfderiv I I' φ x).toLinearMap hle (distributionLeviForm D x u v) := by
  subst hy
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by norm_num) hn).ne'
  refine TauCeti.distributionLeviForm_restrict_mfderiv hD hD'
    ((φ.contMDiffOn _ hx).contMDiffAt (φ.open_source.mem_nhds hx)) hn
    (φ.isInvertible_mfderiv hn0 hx) _ ?_ u v
  filter_upwards [φ.open_source.mem_nhds hx] with z hz w hw
  rw [(φ.isLocalDiffeomorphAt I I' n hz).eq_comap_mfderiv_of_map_mfderiv_eq hn0 (hφ z hz),
    Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    (φ.isInvertible_mfderiv hn0 hz).self_apply_inverse]
  exact hw

/-- **Levi forms on the source of a partial diffeomorphism.** Let `U` be the source of `Ψ`, with
inclusion `ι`, and let `z ∈ U` be a point at which `D z` is the preimage of `D' (Ψ z)` under
`dΨ_z` and `dΨ_z` carries the Levi form of `D` to that of `D'`. Then the restriction of `D` to `U`
and the pullback of `D'` along `Ψ ∘ ι`, which agree at `z`
(`TauCeti.comap_mfderiv_comp_subtypeVal_eq`), have the same Levi form there, read in the common
quotient. -/
theorem _root_.PartialDiffeomorph.distributionLeviForm_comap_mfderiv_comp_subtypeVal
    (Ψ : PartialDiffeomorph I I' M M' n) (hD : IsContMDiffDistribution I 1 k D)
    (hD' : IsContMDiffDistribution I' 1 k' D') (hn : 2 ≤ n)
    {z : (⟨Ψ.source, Ψ.open_source⟩ : TopologicalSpace.Opens M)}
    (hz : D z = (D' (Ψ z)).comap (mfderiv I I' Ψ z).toLinearMap)
    (hΨL : ∀ u v : D z,
      distributionLeviForm D' (Ψ z) ((mfderiv I I' Ψ z).toLinearMap.restrict hz.le u)
          ((mfderiv I I' Ψ z).toLinearMap.restrict hz.le v) =
        (D z).mapQ (D' (Ψ z)) (mfderiv I I' Ψ z).toLinearMap hz.le (distributionLeviForm D z u v))
    (u v : (D z).comap (mfderiv I I Subtype.val z).toLinearMap) :
    distributionLeviForm (fun y : (⟨Ψ.source, Ψ.open_source⟩ : TopologicalSpace.Opens M) ↦
        (D' ((Ψ ∘ Subtype.val) y)).comap (mfderiv I I' (Ψ ∘ Subtype.val) y).toLinearMap) z
        (Submodule.inclusion (comap_mfderiv_comp_subtypeVal_eq hz).ge u)
        (Submodule.inclusion (comap_mfderiv_comp_subtypeVal_eq hz).ge v) =
      Submodule.factor (comap_mfderiv_comp_subtypeVal_eq hz).ge (distributionLeviForm
        (fun y : (⟨Ψ.source, Ψ.open_source⟩ : TopologicalSpace.Opens M) ↦
          (D y).comap (mfderiv I I Subtype.val y).toLinearMap) z u v) := by
  have hK := comap_mfderiv_comp_subtypeVal_eq hz
  let U : TopologicalSpace.Opens M := ⟨Ψ.source, Ψ.open_source⟩
  let D₀ : Π y : U, Submodule 𝕜 (TangentSpace I y) :=
    fun y ↦ (D y).comap (mfderiv I I Subtype.val y).toLinearMap
  let D₁ : Π y : U, Submodule 𝕜 (TangentSpace I y) :=
    fun y ↦ (D' ((Ψ ∘ Subtype.val) y)).comap (mfderiv I I' (Ψ ∘ Subtype.val) y).toLinearMap
  have hι := isLocalDiffeomorph_subtype_val (I := I) (n := n) (U := U) z
  have hf := hι.comp (hg := Ψ.isLocalDiffeomorphAt I I' n z.property)
  have hn0 : n ≠ 0 := (zero_lt_two.trans_le hn).ne'
  -- Naturality of the Levi form under `Ψ ∘ ι` and under `ι`.
  have h₁ := distributionLeviForm_mfderivRestrictEquiv hD' le_rfl hf hn (D := D₁)
    (.of_forall fun _ ↦ rfl) (Submodule.inclusion hK.ge u) (Submodule.inclusion hK.ge v)
  have h₀ := distributionLeviForm_mfderivRestrictEquiv hD le_rfl hι hn (D := D₀)
    (.of_forall fun _ ↦ rfl) u v
  set eι := hι.mfderivRestrictEquiv (D := D₀) (D' := D) hn0 rfl
  -- Through `ι`, the vectors of the pullback at `z` are those of `D z`, and `d(Ψ ∘ ι)_z` is `dΨ_z`.
  have he (w : (D z).comap (mfderiv I I Subtype.val z).toLinearMap) :
      hf.mfderivRestrictEquiv (D := D₁) (D' := D') hn0 rfl (Submodule.inclusion hK.ge w) =
        (mfderiv I I' Ψ z).toLinearMap.restrict hz.le (eι w) := by
    refine Subtype.ext ?_
    rw [IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, LinearMap.coe_restrict_apply,
      IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, ContinuousLinearMap.coe_coe,
      Manifold.mfderiv_subtype_val_apply, Submodule.coe_inclusion,
      Manifold.mfderiv_comp_subtype_val_apply]
  have hq (a : TangentSpace I z ⧸ (D z).comap (mfderiv I I Subtype.val z).toLinearMap) :
      hf.mfderivQuotientEquiv (D := D₁) (D' := D') hn0 rfl (Submodule.factor hK.ge a) =
        (D z).mapQ (D' (Ψ z)) (mfderiv I I' Ψ z).toLinearMap hz.le
          (hι.mfderivQuotientEquiv (D := D₀) (D' := D) hn0 rfl a) := by
    induction a using Submodule.Quotient.induction_on with
    | H w =>
      have h := Submodule.factor_mk hK.ge w
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at h
      rw [h, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk,
        IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, Submodule.mapQ_apply,
        ContinuousLinearMap.coe_coe, Manifold.mfderiv_subtype_val_apply,
        Manifold.mfderiv_comp_subtype_val_apply]
  refine (hf.mfderivQuotientEquiv (D := D₁) (D' := D') hn0 rfl).injective (h₁.symm.trans ?_)
  rw [he, he]
  refine (hΨL (eι u) (eι v)).trans ?_
  rw [h₀, hq]

end NaturalityInvertible

/-! ### The Levi form as a section of the quotient bundle -/

section QuotientBundle

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [IsManifold I (n + 1) M] {r : ℕ}
  {m : ℕ∞} [IsManifold I (m + 1 + 1) M]

/-- **The Levi form is a `C^m` section of `TM ⧸ D`.** Let `D` be a `C^n` distribution of rank `k`
with `1 ≤ n`, on a manifold of dimension `k + r`, and let `U` and `V` be sections of `D` which are
`C^(m+1)` on an open set `W`, with `m ≤ n`. Then `x ↦ L_D(U x, V x)` is a `C^m` section on `W` of
the quotient bundle `TM ⧸ D` (`TauCeti.IsContMDiffDistribution.quotientPrebundle`); it is the
section `x ↦ -[U, V] x mod D x` (`TauCeti.distributionLeviForm_apply`). -/
theorem IsContMDiffDistribution.contMDiffOn_totalSpace_distributionLeviForm
    (hD : IsContMDiffDistribution I n k D) (hr : k + r = finrank 𝕜 E) (hn : 1 ≤ n)
    (hm : (m : ℕ∞ω) ≤ n) {W : Set M} (hW : IsOpen W) {U V : Π x : M, D x}
    (hU : CMDiff[W] (m + 1) (T% fun x ↦ (U x : TangentSpace I x)))
    (hV : CMDiff[W] (m + 1) (T% fun x ↦ (V x : TangentSpace I x))) :
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    ContMDiffOn I (I.prod 𝓘(𝕜, Fin r → 𝕜)) m (fun x ↦ Bundle.TotalSpace.mk' (Fin r → 𝕜)
      (E := fun x ↦ TangentSpace I x ⧸ D x) x (distributionLeviForm D x (U x) (V x))) W := by
  let := (hD.quotientPrebundle hr).totalSpaceTopology
  let := (hD.quotientPrebundle hr).toFiberBundle
  have : IsManifold I (minSmoothness 𝕜 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I (((m + 1 : ℕ∞) : ℕ∞ω) + 1) M :=
    IsManifold.of_le (n := (m : ℕ∞ω) + 1 + 1) (by push_cast; exact le_rfl)
  -- The Lie bracket `[V, U] = -[U, V]` of the two sections is `C^m` on `W`.
  have hb : CMDiff[W] m (T% (mlieBracket I (fun x ↦ (V x : TangentSpace I x))
      (fun x ↦ (U x : TangentSpace I x)))) :=
    (ContMDiffOn.mlieBracketWithin_vectorField (n := m + 1) (by exact_mod_cast hV)
      (by exact_mod_cast hU) hW.uniqueMDiffOn
      (by simp [minSmoothness_of_isRCLikeNormedField])).congr
      fun x hx ↦ by rw [mlieBracketWithin_of_isOpen hW hx]
  refine (((hD.contMDiff_totalSpace_mkQ hr).of_le hm).comp_contMDiffOn hb).congr
    fun x hx ↦ ?_
  have hd {Y : Π x : M, D x} (hY : CMDiff[W] (m + 1) (T% fun x ↦ (Y x : TangentSpace I x))) :
      MDiffAt (T% fun x ↦ (Y x : TangentSpace I x)) x :=
    (hY.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := distributionLeviForm_apply hD hn (hd hU) (hd hV)
    (Eventually.of_forall fun y ↦ (U y).property) (Eventually.of_forall fun y ↦ (V y).property)
  simp only [Subtype.coe_eta] at h
  simp [h, mlieBracket_swap_apply (V := fun x ↦ (U x : TangentSpace I x))]

/-- **The Levi form is a `C^m` section of `TM ⧸ D`.** For a `C^n` distribution `D` with `1 ≤ n` and
`C^(m+1)` sections `U` and `V` of `D`, with `m ≤ n`, the section `x ↦ L_D(U x, V x)` of the quotient
bundle `TM ⧸ D` is `C^m`. -/
theorem IsContMDiffDistribution.contMDiff_totalSpace_distributionLeviForm
    (hD : IsContMDiffDistribution I n k D) (hr : k + r = finrank 𝕜 E) (hn : 1 ≤ n)
    (hm : (m : ℕ∞ω) ≤ n) {U V : Π x : M, D x}
    (hU : CMDiff (m + 1) (T% fun x ↦ (U x : TangentSpace I x)))
    (hV : CMDiff (m + 1) (T% fun x ↦ (V x : TangentSpace I x))) :
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    ContMDiff I (I.prod 𝓘(𝕜, Fin r → 𝕜)) m (fun x ↦ Bundle.TotalSpace.mk' (Fin r → 𝕜)
      (E := fun x ↦ TangentSpace I x ⧸ D x) x (distributionLeviForm D x (U x) (V x))) := by
  let := (hD.quotientPrebundle hr).totalSpaceTopology
  let := (hD.quotientPrebundle hr).toFiberBundle
  exact contMDiffOn_univ.1 (hD.contMDiffOn_totalSpace_distributionLeviForm hr hn hm isOpen_univ
    (contMDiffOn_univ.2 hU) (contMDiffOn_univ.2 hV))

end QuotientBundle

/-- **The Levi form of the standard contact distribution on its frame.** At every point
`p = (x, y, z)` of `ℝ³`, the Levi form of `ξ = ker (dz - x dy)` sends the values `(1, 0, 0)` and
`(0, 1, x)` of the frame fields `∂_x` and `∂_y + x ∂_z` of `ξ` to the class of `-(0, 0, 1)` modulo
`ξ_p`, since the Lie bracket of these two fields is `∂_z`. -/
theorem distributionLeviForm_standardContactDistribution_apply (p : ℝ × ℝ × ℝ) :
    distributionLeviForm (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (standardContactDistribution ℝ) p
        ⟨((1, 0, 0) : ℝ × ℝ × ℝ), mem_standardContactDistribution.mpr (by simp)⟩
        ⟨((0, 1, p.1) : ℝ × ℝ × ℝ), mem_standardContactDistribution.mpr (by simp)⟩ =
      -Submodule.mkQ _ (((0, 0, 1) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) := by
  let V : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun _ ↦ ((1, 0, 0) : ℝ × ℝ × ℝ)
  let W : Π q : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun q ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ)
  have hW : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ ((0, 1, q.1) : ℝ × ℝ × ℝ)) p := by fun_prop
  have hbracket : mlieBracket 𝓘(ℝ, ℝ × ℝ × ℝ) V W p = ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    rw [mlieBracket_eq_lieBracket]
    exact lieBracket_standardContactFrame p
  rw [← hbracket]
  exact distributionLeviForm_apply (isContMDiffDistribution_standardContactDistribution 1) le_rfl
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (V := V).mpr (differentiableAt_const _))
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (V := W).mpr hW)
    (Eventually.of_forall fun q ↦ mem_standardContactDistribution.mpr (by simp [V]))
    (Eventually.of_forall fun q ↦ mem_standardContactDistribution.mpr (by simp [W]))

/-- The Levi form of the standard contact distribution `ker (dz - x dy)` on `ℝ³` is nonzero at
every point: it sends the values of the tangent fields `(1, 0, 0)` and `(0, 1, x)` to the class of
`-(0, 0, 1)`, which is not tangent to the distribution. -/
theorem distributionLeviForm_standardContactDistribution_ne_zero (p : ℝ × ℝ × ℝ) :
    distributionLeviForm (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (standardContactDistribution ℝ) p ≠ 0 := by
  intro h
  have h001 := distributionLeviForm_standardContactDistribution_apply p
  rw [h] at h001
  -- `h001` says that the class of `-(0, 0, 1)` is the value `0` of the zero bilinear map.
  have hmem : ((0, 0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) ∈ standardContactDistribution ℝ p :=
    (Submodule.Quotient.mk_eq_zero _).mp (neg_eq_zero.mp (h001.symm.trans rfl))
  simpa using mem_standardContactDistribution.mp hmem

end TauCeti

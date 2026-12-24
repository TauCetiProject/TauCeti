/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousLinearEquiv
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Horizontal lifts of vector fields along an Ehresmann connection

Let `D` be an Ehresmann connection on a map `f : P → B` (`TauCeti.IsEhresmannConnection`), so
that at every point `x` of `P` the derivative `df_x` restricts to an isomorphism from the
horizontal space `D x` onto `T_(f x) B`, with inverse the horizontal lift
`TauCeti.IsEhresmannConnection.horizontalLift`. A vector field `X` on `B` then lifts to the vector
field

`X^h (x) = horizontalLift x (X (f x))`

on `P` (`TauCeti.IsEhresmannConnection.horizontalLiftField`). It is the unique vector field on `P`
which is horizontal and `f`-related to `X`
(`TauCeti.IsEhresmannConnection.eq_horizontalLiftField_iff`), and the lift is linear over the
functions on `B`.

The lift is as regular as the data: if the connection is `C^n`, the map `f` is `C^(n+1)` and `X`
is `C^n`, then `X^h` is `C^n` (`TauCeti.IsEhresmannConnection.contMDiffAt_horizontalLiftField`).
Near a point `x₀`, take a `C^n` frame `Y₁, …, Y_k` of `D` and read the tangent bundle of `B` in
the trivialization at `f x₀`. The vectors `df_y (Y_i y)` then have `C^n` coordinates `u_i y`, and
`c ↦ ∑ i, c i • u_i y` is a `C^n` family of linear isomorphisms `𝕜^k ≃ F`, because the frame is a
basis of `D y` and `df_y` maps `D y` isomorphically onto `T_(f y) B`. Solving
`∑ i, c i • u_i y = X (f y)` by the inverse of this family, which is `C^n` as inversion of linear
isomorphisms is smooth, gives `C^n` coefficients with `X^h y = ∑ i, c_i y • Y_i y`.

Differentiability needs less: along a `C¹` connection on a map `C²` at `x`, the lift of a field
differentiable at `f x` is differentiable at `x`
(`TauCeti.IsEhresmannConnection.mdifferentiableAt_horizontalLiftField`). Expanding `X` in a local
frame of the tangent bundle of `B` writes `X^h` as a combination of the `C¹` lifts of the frame
fields, with coefficients differentiable at `x`.

Horizontal lifts of vector fields are the infinitesimal form of the transport of the fibres of
`f` by a connection: over a proper submersion, the flows of the lifts move fibres onto fibres
(`TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Flow`).

## Main definitions

* `TauCeti.IsEhresmannConnection.horizontalLiftField`: the horizontal lift of a vector field.

## Main results

* `TauCeti.IsEhresmannConnection.mfderiv_horizontalLiftField`: the lift is `f`-related to `X`.
* `TauCeti.IsEhresmannConnection.horizontalLiftField_mem`: the lift is horizontal.
* `TauCeti.IsEhresmannConnection.eq_horizontalLiftField_iff`: these two properties characterize
  the lift.
* `TauCeti.IsEhresmannConnection.contMDiffAt_horizontalLiftField`,
  `TauCeti.IsEhresmannConnection.contMDiff_horizontalLiftField`: the lift of a `C^n` field
  along a `C^n` connection on a `C^(n+1)` map is `C^n`.
* `TauCeti.IsEhresmannConnection.mdifferentiableAt_horizontalLiftField`: the lift of a field
  differentiable at `f x`, along a `C¹` connection on a map `C²` at `x`, is differentiable at `x`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.3 and §9.6 (horizontal lifts of vector fields along a connection on a fibred
  manifold).
-/

public section

noncomputable section

open Set Function Module Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.IsEhresmannConnection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

section Lift

/-- The **horizontal lift** `X^h` of a vector field `X` on the base: at `x`, the horizontal
vector projecting to `X (f x)`. -/
def horizontalLiftField (X : Π b : B, TangentSpace J b) (x : P) : TangentSpace I x :=
  hD.horizontalLift x (X (f x))

theorem horizontalLiftField_apply (X : Π b : B, TangentSpace J b) (x : P) :
    hD.horizontalLiftField X x = hD.horizontalLift x (X (f x)) :=
  (rfl)

/-- The horizontal lift of `X` is `f`-related to `X`. -/
@[simp]
theorem mfderiv_horizontalLiftField (X : Π b : B, TangentSpace J b) (x : P) :
    mfderiv I J f x (hD.horizontalLiftField X x) = X (f x) :=
  hD.mfderiv_horizontalLift x (X (f x))

/-- The horizontal lift of a vector field is horizontal. -/
theorem horizontalLiftField_mem (X : Π b : B, TangentSpace J b) (x : P) :
    hD.horizontalLiftField X x ∈ D x :=
  (hD.horizontalLift x (X (f x))).property

/-- The horizontal lift of `X` is the unique vector field on `P` which is horizontal and
`f`-related to `X`. -/
theorem eq_horizontalLiftField_iff {X : Π b : B, TangentSpace J b} {Y : Π x : P, TangentSpace I x} :
    Y = hD.horizontalLiftField X ↔ ∀ x, Y x ∈ D x ∧ mfderiv I J f x (Y x) = X (f x) := by
  refine ⟨?_, fun h ↦ funext fun x ↦ ?_⟩
  · rintro rfl x
    exact ⟨hD.horizontalLiftField_mem X x, hD.mfderiv_horizontalLiftField X x⟩
  · exact congrArg Subtype.val ((hD.eq_horizontalLift_iff (w := ⟨Y x, (h x).1⟩)).2 (h x).2)

/-- Lowering the regularity certificate does not change the horizontal lift of a field. -/
theorem horizontalLiftField_of_le {m : ℕ∞ω} (hmn : m ≤ n)
    (X : Π b : B, TangentSpace J b) :
    (hD.of_le hmn).horizontalLiftField X = hD.horizontalLiftField X :=
  hD.eq_horizontalLiftField_iff.2 fun x ↦
    ⟨(hD.of_le hmn).horizontalLiftField_mem X x,
      (hD.of_le hmn).mfderiv_horizontalLiftField X x⟩

@[simp]
theorem horizontalLiftField_zero : hD.horizontalLiftField (0 : Π b : B, TangentSpace J b) = 0 := by
  funext x
  simp [horizontalLiftField]

@[simp]
theorem horizontalLiftField_add (X Y : Π b : B, TangentSpace J b) :
    hD.horizontalLiftField (X + Y) = hD.horizontalLiftField X + hD.horizontalLiftField Y := by
  funext x
  simp [horizontalLiftField]

@[simp]
theorem horizontalLiftField_neg (X : Π b : B, TangentSpace J b) :
    hD.horizontalLiftField (-X) = -hD.horizontalLiftField X := by
  funext x
  simp [horizontalLiftField]

@[simp]
theorem horizontalLiftField_sub (X Y : Π b : B, TangentSpace J b) :
    hD.horizontalLiftField (X - Y) = hD.horizontalLiftField X - hD.horizontalLiftField Y := by
  funext x
  simp [horizontalLiftField]

@[simp]
theorem horizontalLiftField_const_smul (c : 𝕜) (X : Π b : B, TangentSpace J b) :
    hD.horizontalLiftField (c • X) = c • hD.horizontalLiftField X := by
  funext x
  simp [horizontalLiftField]

/-- The horizontal lift is linear over the functions on the base: the lift of `g • X` is the lift
of `X` multiplied by the pullback `g ∘ f`. -/
@[simp]
theorem horizontalLiftField_smul (g : B → 𝕜) (X : Π b : B, TangentSpace J b) :
    hD.horizontalLiftField (g • X) = (g ∘ f) • hD.horizontalLiftField X := by
  funext x
  simp [horizontalLiftField]

end Lift

section Regularity

variable [CompleteSpace 𝕜] [IsManifold J 1 B] {k : ℕ} {U : Set P}
  {Y : Fin k → Π x : P, TangentSpace I x}

include hD

/-- At a point `y` where the frame `Y` of the horizontal distribution is defined and `f y` lies in
the base set of a trivialization `e` of the tangent bundle of `B`, the coordinates in `e` of the
vectors `df_y (Y i y)` are the columns of a linear isomorphism `𝕜^k ≃ F`. -/
private theorem exists_continuousLinearEquiv_eq_sum (hY : IsDistributionFrameOn I n D Y U)
    {y : P} (hy : y ∈ U) {b₀ : B}
    (hb : f y ∈ (trivializationAt F (TangentSpace J) b₀).baseSet) :
    ∃ L : (Fin k → 𝕜) ≃L[𝕜] F, (L : (Fin k → 𝕜) →L[𝕜] F) =
      ∑ i, (ContinuousLinearMap.proj i : (Fin k → 𝕜) →L[𝕜] 𝕜).smulRight
        (trivializationAt F (TangentSpace J) b₀ ⟨f y, mfderiv I J f y (Y i y)⟩).2 := by
  set e := trivializationAt F (TangentSpace J) b₀
  refine ⟨(((hY.isSubbundleFrameOn.basis hy).equivFun.symm.trans
    (hD.horizontalLift y).symm).trans (e.linearEquivAt 𝕜 (f y) hb)).toContinuousLinearEquiv, ?_⟩
  ext1 c
  simp only [ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.trans_apply, horizontalLift_symm_apply,
    IsSubbundleFrameOn.coe_basis_equivFun_symm, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    map_sum, map_smul]
  simp only [Trivialization.linearEquivAt_apply]

/-- Near a point where the frame `Y` of the horizontal distribution is defined, the horizontal
lift of `X` is the combination of the frame whose coefficients solve the linear system given by
the coordinates of `df (Y i)` and of `X ∘ f` in a trivialization of the tangent bundle of `B`. -/
private theorem horizontalLiftField_eq_sum (hY : IsDistributionFrameOn I n D Y U)
    (X : Π b : B, TangentSpace J b) {y : P} (hy : y ∈ U) {b₀ : B}
    (hb : f y ∈ (trivializationAt F (TangentSpace J) b₀).baseSet) :
    hD.horizontalLiftField X y = ∑ i, ContinuousLinearMap.inverse
      (∑ j, (ContinuousLinearMap.proj j : (Fin k → 𝕜) →L[𝕜] 𝕜).smulRight
        (trivializationAt F (TangentSpace J) b₀ ⟨f y, mfderiv I J f y (Y j y)⟩).2)
      (trivializationAt F (TangentSpace J) b₀ ⟨f y, X (f y)⟩).2 i • Y i y := by
  set e := trivializationAt F (TangentSpace J) b₀
  obtain ⟨L, hL⟩ := hD.exists_continuousLinearEquiv_eq_sum hY hy hb
  rw [← hL, ContinuousLinearMap.inverse_equiv]
  set c := L.symm (e ⟨f y, X (f y)⟩).2
  have hmem : ∑ i, c i • Y i y ∈ D y :=
    Submodule.sum_mem _ fun i _ ↦ (D y).smul_mem _ (hY.isSubbundleFrameOn.apply_mem i hy)
  -- `L c` is the coordinate of `df (∑ i, c i • Y i y)`, and also that of `X (f y)`.
  have hLc : (e.linearEquivAt 𝕜 (f y) hb) (mfderiv I J f y (∑ i, c i • Y i y)) =
      (e.linearEquivAt 𝕜 (f y) hb) (X (f y)) := by
    have h := congrArg (fun T : (Fin k → 𝕜) →L[𝕜] F ↦ T c) hL
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, c,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply] at h
    simp only [map_sum, map_smul, Trivialization.linearEquivAt_apply, c]
    exact h.symm
  have hX := (hD.eq_horizontalLift_iff (w := ⟨_, hmem⟩)).2
    ((e.linearEquivAt 𝕜 (f y) hb).injective hLc)
  exact (congrArg Subtype.val hX).symm

/-- **Regularity of horizontal lifts.** The horizontal lift of a vector field `C^n` at `f x`, along
a `C^n` Ehresmann connection on a map `C^m` at `x` with `n + 1 ≤ m`, is `C^n` at `x`. -/
theorem contMDiffAt_horizontalLiftField {m : ℕ∞ω} {X : Π b : B, TangentSpace J b} {x : P}
    (hf : ContMDiffAt I J m f x) (hnm : n + 1 ≤ m) (hX : CMDiffAt n (T% X) (f x)) :
    CMDiffAt n (T% (hD.horizontalLiftField X)) x := by
  obtain ⟨U, hU, hxU, Y, hY⟩ := isContMDiffDistribution_iff.1 hD.isContMDiffDistribution x
  set e := trivializationAt F (TangentSpace J) (f x)
  have hfn : ContMDiffAt I J n f x := hf.of_le (le_self_add.trans hnm)
  -- the coordinates of `df (Y i)` and of `X ∘ f` in `e` are `C^n` at `x`
  have hu (i : Fin (finrank 𝕜 F)) : CMDiffAt n (fun y ↦ (e ⟨f y, mfderiv I J f y (Y i y)⟩).2) x :=
    (contMDiffAt_totalSpace_iff.1 (hf.mfderiv_apply_sectionAlong (b := id)
      ((hY.contMDiffOn i).contMDiffAt (hU.mem_nhds hxU)) hnm)).2
  have hw : CMDiffAt n (fun y ↦ (e ⟨f y, X (f y)⟩).2) x :=
    ((contMDiffAt_section_iff (f x)).1 hX).comp x hfn
  set L : P → (Fin (finrank 𝕜 F) → 𝕜) →L[𝕜] F := fun y ↦
    ∑ i, (ContinuousLinearMap.proj i : (Fin (finrank 𝕜 F) → 𝕜) →L[𝕜] 𝕜).smulRight
      (e ⟨f y, mfderiv I J f y (Y i y)⟩).2
  have hL : ContMDiffAt I 𝓘(𝕜, (Fin (finrank 𝕜 F) → 𝕜) →L[𝕜] F) n L x := by
    refine contMDiffAt_finsetSum fun i _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 (Fin (finrank 𝕜 F) → 𝕜) F
      (ContinuousLinearMap.proj i)).contMDiff.contMDiffAt.comp x (hu i)
  have hbx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x)
  obtain ⟨L₀, hL₀⟩ := hD.exists_continuousLinearEquiv_eq_sum hY hxU hbx
  -- the coefficients `c y = (L y)⁻¹ (X (f y))` are `C^n` at `x`
  have hc : ContMDiffAt I 𝓘(𝕜, Fin (finrank 𝕜 F) → 𝕜) n
      (fun y ↦ ContinuousLinearMap.inverse (L y) (e ⟨f y, X (f y)⟩).2) x := by
    refine ContMDiffAt.clm_apply ?_ hw
    exact contMDiffWithinAt_univ.1 (hL.contMDiffWithinAt.clm_inverse ⟨L₀, hL₀⟩)
  have hsum : CMDiffAt n (T% (fun y ↦ ∑ i,
      ContinuousLinearMap.inverse (L y) (e ⟨f y, X (f y)⟩).2 i • Y i y)) x :=
    ContMDiffAt.sum_section fun i _ ↦ (contMDiffAt_pi_module_iff.1 hc i).smul_section
      ((hY.contMDiffOn i).contMDiffAt (hU.mem_nhds hxU))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU, hfn.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hbx)] with y hy hby
  rw [hD.horizontalLiftField_eq_sum hY X hy hby]

/-- **Regularity of horizontal lifts.** The horizontal lift of a `C^n` vector field along a `C^n`
Ehresmann connection on a `C^m` map, with `n + 1 ≤ m`, is `C^n`. -/
theorem contMDiff_horizontalLiftField {m : ℕ∞ω} {X : Π b : B, TangentSpace J b}
    (hf : ContMDiff I J m f) (hnm : n + 1 ≤ m) (hX : CMDiff n (T% X)) :
    CMDiff n (T% (hD.horizontalLiftField X)) := fun x ↦
  hD.contMDiffAt_horizontalLiftField (hf x) hnm (hX (f x))

end Regularity

section Differentiability

variable [CompleteSpace 𝕜] [IsManifold J 2 B]

/-- **Differentiability of horizontal lifts.** Along a connection of class at least `C¹` on a map
`C²` at `x`, the horizontal lift of a vector field differentiable at `f x` is differentiable
at `x`. -/
theorem mdifferentiableAt_horizontalLiftField {x : P} {X : Π b : B, TangentSpace J b}
    (hf : ContMDiffAt I J 2 f x) (hn : 1 ≤ n) (hX : MDiffAt (T% X) (f x)) :
    MDiffAt (T% (hD.horizontalLiftField X)) x := by
  have := hD.finiteDimensional x
  have : FiniteDimensional 𝕜 F := (hD.horizontalLift x).symm.finiteDimensional
  have : IsManifold J 1 B := .of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have : IsManifold J (1 + 1) B := by rw [one_add_one_eq_two]; infer_instance
  have : ContMDiffVectorBundle 1 F (TangentSpace J : B → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  -- Expand `X` near `f x` in the local frame induced by a trivialization `e`.
  set e := trivializationAt F (TangentSpace J) (f x)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x)
  let b := Module.Basis.ofVectorSpace 𝕜 F
  have hs (i) : CMDiffAt 1 (T% (hD.horizontalLiftField (e.localFrame b i))) x := by
    have := (hD.of_le hn).contMDiffAt_horizontalLiftField hf (by norm_num)
      (contMDiffAt_localFrame_of_mem 1 e b i hx)
    rwa [hD.horizontalLiftField_of_le hn] at this
  have hc (i) : MDiffAt (LinearMap.piApply (e.localFrameCoeff J b i) X) (f x) :=
    mdifferentiableAt_localFrameCoeff b hx hX i
  have hsum : MDiffAt (T% (fun y ↦ ∑ i, LinearMap.piApply (e.localFrameCoeff J b i) X (f y) •
      hD.horizontalLiftField (e.localFrame b i) y)) x :=
    MDifferentiableAt.sum_section fun i _ ↦
      ((hc i).comp x (hD.mdifferentiable x)).smul_section ((hs i).mdifferentiableAt one_ne_zero)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  simp only [horizontalLiftField_apply]
  rw [e.eq_sum_localFrameCoeff_smul (I := J) (s := X) (b := b) hy]
  simp [map_sum, map_smul]

end Differentiability

end TauCeti.IsEhresmannConnection

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous.Basic
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity
import TauCeti.Topology.LimUnder

/-!
# The boundary profile of a function homogeneous at infinity

Let `Z` be the Liouville field of a completion `M` of a Liouville domain, with flow `ψ` and skeleton
`𝔠`, and let `ι : S → M` be a section of the flow (`TauCeti.IsLiouvilleSection`), with `S`
boundaryless, such as the boundary of the domain. The flow-out `(t, s) ↦ ψₜ(ι s)` identifies `ℝ × S`
with `M \ 𝔠`. In these coordinates `Z = ∂_t`, so a function `F` with `Z F = d F` near infinity
(`TauCeti.IsHomogeneousAtInfinity`) which is differentiable outside a compact set is `e^{d t} f(s)`
for large `t`, with `r = eᵗ` the function `r^d f(s)`. This file constructs the coefficient `f`, the
**boundary profile** of `F`, as the limit of `e^{-d t} F(ψₜ(ι s))`
(`TauCeti.liouvilleBoundaryProfile`), and shows that `F ↦ f` is a bijection from the smooth
functions homogeneous of degree `d` at infinity, up to equality outside a compact set, onto the
smooth functions on `S`:

* if `F` is differentiable outside a compact set, it agrees outside a compact set with the function
  `e^{d c} f ∘ π`, for the crossing time `c` and the projection `π` of the section
  (`TauCeti.IsLiouvilleSection.homogeneousExtension`,
  `TauCeti.IsHomogeneousAtInfinity.eventuallyEq_homogeneousExtension`);
* the profile of a function smooth near infinity is smooth
  (`TauCeti.IsHomogeneousAtInfinity.contMDiff_liouvilleBoundaryProfile`);
* every smooth function on `S` is the profile of a function which is smooth on all of `M`
  (`TauCeti.IsLiouvilleSection.exists_contMDiff_liouvilleBoundaryProfile_eq`);
* two functions homogeneous of the same degree and differentiable outside a compact set have the
  same profile exactly when they agree outside a compact set
  (`TauCeti.IsHomogeneousAtInfinity.liouvilleBoundaryProfile_eq_iff`).

The profile is linear in such functions
(`TauCeti.IsHomogeneousAtInfinity.liouvilleBoundaryProfile_add`,
`TauCeti.IsHomogeneousAtInfinity.liouvilleBoundaryProfile_const_smul`). The differentiability cannot
be dropped: `Z F` is read through the junk value `0` of the derivative, so for `d = 0` every nowhere
differentiable function satisfies `Z F = d F`, whether or not it has a profile.

For `d = 1` the smooth such functions are the functions linear at infinity of Ganatra, Pardon and
Shende.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 2.4 and Section 2.3.
-/

public section

open Filter Function Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
  {d : ℝ} {f : S → ℝ} {F G : M → ℝ}

/-! ### The homogeneous extension of a function on a section -/

namespace IsLiouvilleSection

section Extension

variable (hσ : IsLiouvilleSection J Z ι)

open scoped Classical in
/-- The **homogeneous extension** of degree `d` of a function `f` on a section `ι : S → M` of the
flow of `Z`: the function `e^{d c} f ∘ π` off the skeleton, for the crossing time `c` and the
projection `π` of the section, extended by `0` to the skeleton. For a complete `C¹` field its value
at `ψₜ(ι s)` is `e^{d t} f(s)` (`TauCeti.IsLiouvilleSection.homogeneousExtension_flowOf`). -/
noncomputable def homogeneousExtension (d : ℝ) (f : S → ℝ) (x : M) : ℝ :=
  if hx : x ∈ liouvilleSkeleton Z then 0
  else Real.exp (d * hσ.crossingTime ⟨x, hx⟩) * f (hσ.projection ⟨x, hx⟩)

/-- The homogeneous extension vanishes on the skeleton. -/
@[simp]
theorem homogeneousExtension_of_mem {x : M} (hx : x ∈ liouvilleSkeleton Z) :
    hσ.homogeneousExtension d f x = 0 :=
  dite_eq_left hx

/-- The homogeneous extension is `e^{d c} f ∘ π` off the skeleton. -/
theorem homogeneousExtension_of_notMem {x : M} (hx : x ∉ liouvilleSkeleton Z) :
    hσ.homogeneousExtension d f x =
      Real.exp (d * hσ.crossingTime ⟨x, hx⟩) * f (hσ.projection ⟨x, hx⟩) :=
  dite_eq_right hx

/-- The homogeneous extension of the zero function is zero. -/
@[simp]
theorem homogeneousExtension_zero : hσ.homogeneousExtension d (0 : S → ℝ) = 0 := by
  funext x
  by_cases hx : x ∈ liouvilleSkeleton Z <;>
    simp [hx, homogeneousExtension_of_notMem]

/-- The homogeneous extension of a sum is the sum of the homogeneous extensions. -/
@[simp]
theorem homogeneousExtension_add (f g : S → ℝ) : hσ.homogeneousExtension d (f + g) =
    hσ.homogeneousExtension d f + hσ.homogeneousExtension d g := by
  funext x
  by_cases hx : x ∈ liouvilleSkeleton Z <;>
    simp [hx, homogeneousExtension_of_notMem, mul_add]

/-- The homogeneous extension of `-f` is minus the homogeneous extension of `f`. -/
@[simp]
theorem homogeneousExtension_neg (f : S → ℝ) :
    hσ.homogeneousExtension d (-f) = -hσ.homogeneousExtension d f := by
  funext x
  by_cases hx : x ∈ liouvilleSkeleton Z <;>
    simp [hx, homogeneousExtension_of_notMem]

/-- The homogeneous extension of `c • f` is `c` times the homogeneous extension of `f`. -/
@[simp]
theorem homogeneousExtension_const_smul (c : ℝ) (f : S → ℝ) :
    hσ.homogeneousExtension d (c • f) = c • hσ.homogeneousExtension d f := by
  funext x
  by_cases hx : x ∈ liouvilleSkeleton Z <;>
    simp [hx, homogeneousExtension_of_notMem, mul_left_comm]

section Flow

variable [IsManifold I 1 M] [T2Space M] (hZ : ContMDiff I I.tangent 1 (T% Z))
  (hc : IsCompleteVectorField Z)
include hZ hc

-- Not a `simp` lemma: `flowOf_apply` rewrites the left-hand side.
/-- In the coordinates `(t, s) ↦ ψₜ(ι s)` the homogeneous extension is `e^{d t} f(s)`. -/
theorem homogeneousExtension_flowOf (t : ℝ) (s : S) :
    hσ.homogeneousExtension d f (flowOf Z t (ι s)) = Real.exp (d * t) * f s := by
  have hx := (flowOf_mem_liouvilleSkeleton_iff hZ t).not.2 (hσ.notMem_liouvilleSkeleton s)
  obtain ⟨h1, h2⟩ := (hσ.flowOf_eq_iff hZ hc (x := ⟨_, hx⟩) (t := t) (s := s)).1 rfl
  rw [hσ.homogeneousExtension_of_notMem hx, h1, h2]

/-- The homogeneous extension of `f` restricts to `f` on the section. -/
theorem homogeneousExtension_apply (s : S) : hσ.homogeneousExtension d f (ι s) = f s := by
  simpa only [flowOf_zero, mul_zero, Real.exp_zero, one_mul] using
    hσ.homogeneousExtension_flowOf (d := d) (f := f) hZ hc 0 s

/-- The homogeneous extension scales by `e^{d t}` along the flow, at every point. -/
theorem homogeneousExtension_flowOf_eq_exp_mul (t : ℝ) (x : M) :
    hσ.homogeneousExtension d f (flowOf Z t x) =
      Real.exp (d * t) * hσ.homogeneousExtension d f x := by
  by_cases hx : x ∈ liouvilleSkeleton Z
  · rw [hσ.homogeneousExtension_of_mem hx, mul_zero,
      hσ.homogeneousExtension_of_mem ((flowOf_mem_liouvilleSkeleton_iff hZ t).2 hx)]
  · obtain ⟨⟨u, s⟩, rfl⟩ := (hσ.range_flowOf_comp hZ).ge hx
    dsimp only
    rw [flowOf_flowOf hZ hc, hσ.homogeneousExtension_flowOf hZ hc,
      hσ.homogeneousExtension_flowOf hZ hc, mul_add, Real.exp_add, mul_assoc]

/-- The homogeneous extension does not depend on the parametrization of the section. -/
theorem homogeneousExtension_comp_diffeomorph {H₁ S₁ : Type*} [TopologicalSpace H₁]
    {J₁ : ModelWithCorners ℝ E' H₁} [TopologicalSpace S₁] [ChartedSpace H₁ S₁]
    (e : S₁ ≃ₘ^(⊤ : ℕ∞)⟮J₁, J⟯ S) :
    (hσ.comp_diffeomorph e).homogeneousExtension d (f ∘ e) = hσ.homogeneousExtension d f := by
  funext x
  by_cases hx : x ∈ liouvilleSkeleton Z
  · rw [homogeneousExtension_of_mem _ hx, homogeneousExtension_of_mem _ hx]
  · rw [homogeneousExtension_of_notMem _ hx, homogeneousExtension_of_notMem _ hx,
      hσ.crossingTime_comp_diffeomorph e hZ hc, projection_comp_diffeomorph, comp_apply,
      Diffeomorph.apply_symm_apply]

end Flow

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
  (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z)) (hc : IsCompleteVectorField Z)
include hZ hc

/-- For a boundaryless section, the homogeneous extension of `f` is `C^m` at a point `x` off the
skeleton if `f` is `C^m` at the projection of `x`. -/
theorem contMDiffAt_homogeneousExtension {m : ℕ∞} {x : M} (hx : x ∉ liouvilleSkeleton Z)
    (hf : ContMDiffAt J 𝓘(ℝ) m f (hσ.projection ⟨x, hx⟩)) :
    ContMDiffAt I 𝓘(ℝ) m (hσ.homogeneousExtension d f) x := by
  let U : TopologicalSpace.Opens M := ⟨_, hσ.isOpen_compl_liouvilleSkeleton hZ hc⟩
  have hU : ContMDiff I I m (Subtype.val : U → M) := contMDiff_subtypeVal
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 ?_
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (.of_forall fun y ↦ hσ.homogeneousExtension_of_notMem y.property)
  exact (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul
    (hσ.contMDiff_crossingTime_comp hZ hc hU fun y ↦ y.property))).contMDiffAt.mul
      (hf.comp ⟨x, hx⟩
        (hσ.contMDiff_projection_comp hZ hc hU fun y ↦ y.property).contMDiffAt)

/-- For a boundaryless section, the homogeneous extension of `f` is differentiable at a point `x`
off the skeleton if `f` is differentiable at the projection of `x`. -/
theorem mdifferentiableAt_homogeneousExtension {x : M} (hx : x ∉ liouvilleSkeleton Z)
    (hf : MDifferentiableAt J 𝓘(ℝ) f (hσ.projection ⟨x, hx⟩)) :
    MDifferentiableAt I 𝓘(ℝ) (hσ.homogeneousExtension d f) x := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  obtain ⟨p, rfl⟩ := (hσ.range_flowOf_comp hZ1).ge hx
  rw [((hσ.flowOf_eq_iff hZ1 hc (x := ⟨_, hx⟩) (t := p.1) (s := p.2)).1 rfl).2] at hf
  -- In the coordinates `(t, s)` the extension is the differentiable function `e^{d t} f(s)`.
  refine ((hσ.isLocalDiffeomorph_flowOf_comp hZ hc p).mdifferentiableAt_comp_iff (by simp)).1 ?_
  refine MDifferentiableAt.congr_of_eventuallyEq ?_
    (.of_forall fun q ↦ hσ.homogeneousExtension_flowOf hZ1 hc q.1 q.2)
  exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
    contMDiff_fst).mdifferentiableAt one_ne_zero).mul (hf.comp p mdifferentiableAt_snd)

/-- **The homogeneous extension satisfies `Z F = d F` off the skeleton**, for a boundaryless
section, over the points at which `f` is differentiable. -/
theorem mvfderiv_homogeneousExtension {x : M} (hx : x ∉ liouvilleSkeleton Z)
    (hf : MDifferentiableAt J 𝓘(ℝ) f (hσ.projection ⟨x, hx⟩)) :
    mvfderiv I (hσ.homogeneousExtension d f) x (Z x) = d * hσ.homogeneousExtension d f x :=
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZ.of_le (by simp)
  ((hc.isMIntegralCurve_flowOf hZ1 x).isMIntegralCurveAt 0)
    |>.mvfderiv_apply_eq_of_comp_flowOf_eventuallyEq
      (hσ.mdifferentiableAt_homogeneousExtension hZ hc hx hf)
      (.of_forall fun t ↦ hσ.homogeneousExtension_flowOf_eq_exp_mul hZ1 hc t x)

end Extension

end IsLiouvilleSection

/-! ### The boundary profile -/

/-- The **boundary profile** of degree `d` of a function `F : M → ℝ` along a map `ι : S → M`, for
the flow `ψ` of a vector field `Z`: the limit of `e^{-d t} F(ψₜ(ι s))` as `t → ∞`. For a
boundaryless section `ι` of the Liouville flow of a completion and a function `F` homogeneous of
degree `d` at infinity and differentiable outside a compact set, the expression is constant for
large `t`, uniformly in `s`
(`TauCeti.IsHomogeneousAtInfinity.eventually_forall_apply_flowOf_eq`). Where the limit does not
exist the value is arbitrary. -/
noncomputable def liouvilleBoundaryProfile (Z : (x : M) → TangentSpace I x) (ι : S → M) (d : ℝ)
    (F : M → ℝ) (s : S) : ℝ :=
  limUnder atTop fun t : ℝ ↦ Real.exp (-(d * t)) * F (flowOf Z t (ι s))

omit [TopologicalSpace S] in
/-- The boundary profile is the limit of `e^{-d t} F(ψₜ(ι s))` as `t → ∞`. -/
theorem liouvilleBoundaryProfile_def (Z : (x : M) → TangentSpace I x) (ι : S → M) (d : ℝ)
    (F : M → ℝ) (s : S) : liouvilleBoundaryProfile Z ι d F s =
      limUnder atTop fun t : ℝ ↦ Real.exp (-(d * t)) * F (flowOf Z t (ι s)) :=
  (rfl)

omit [TopologicalSpace S] in
/-- If `e^{-d t} F(ψₜ(ι s))` tends to `a` as `t → ∞`, then the boundary profile of `F` at `s` is
`a`. -/
theorem liouvilleBoundaryProfile_eq_of_tendsto {a : ℝ} {s : S}
    (h : Tendsto (fun t : ℝ ↦ Real.exp (-(d * t)) * F (flowOf Z t (ι s))) atTop (𝓝 a)) :
    liouvilleBoundaryProfile Z ι d F s = a :=
  (liouvilleBoundaryProfile_def ..).trans h.limUnder_eq

omit [TopologicalSpace S] in
/-- The boundary profile along a reparametrized map `ι ∘ g` is the boundary profile along `ι`, read
in the new parameter. -/
@[simp]
theorem liouvilleBoundaryProfile_comp {S₁ : Type*} (g : S₁ → S) :
    liouvilleBoundaryProfile Z (ι ∘ g) d F = liouvilleBoundaryProfile Z ι d F ∘ g := by
  funext s
  simp only [liouvilleBoundaryProfile_def, comp_apply]

omit [TopologicalSpace S] in
/-- The boundary profile of the zero function is zero. -/
@[simp]
theorem liouvilleBoundaryProfile_zero : liouvilleBoundaryProfile Z ι d (0 : M → ℝ) = 0 :=
  funext fun s ↦ liouvilleBoundaryProfile_eq_of_tendsto (by simp)

omit [TopologicalSpace S] in
/-- If `F(ψₜ(ι s)) = e^{d t} a` for all large `t`, then the boundary profile of `F` at `s` is
`a`. -/
theorem liouvilleBoundaryProfile_eq_of_eventually {a : ℝ} {s : S}
    (h : ∀ᶠ t in atTop, F (flowOf Z t (ι s)) = Real.exp (d * t) * a) :
    liouvilleBoundaryProfile Z ι d F s = a :=
  liouvilleBoundaryProfile_eq_of_tendsto <| tendsto_const_nhds.congr' <| h.mono fun t ht ↦ by
    dsimp only
    rw [ht, Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_ne_zero _)]

/-- **The boundary profile of a homogeneous extension is the function.** -/
@[simp]
theorem IsLiouvilleSection.liouvilleBoundaryProfile_homogeneousExtension [IsManifold I 1 M]
    [T2Space M] (hσ : IsLiouvilleSection J Z ι) (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) :
    liouvilleBoundaryProfile Z ι d (hσ.homogeneousExtension d f) = f :=
  funext fun s ↦ liouvilleBoundaryProfile_eq_of_eventually
    (.of_forall fun t ↦ hσ.homogeneousExtension_flowOf hZ hc t s)

section Completion

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  (hσ : IsLiouvilleSection J Z ι) (h : IsLiouvilleCompletion ω α W)
  (hZα : RoughForm.interior Z ω.val = α.val)

include h hZα

omit [TopologicalSpace S] in
/-- Functions on a completion which agree outside a compact set have the same boundary profiles
along a map which avoids the skeleton. -/
theorem _root_.Filter.EventuallyEq.liouvilleBoundaryProfile_eq (hFG : F =ᶠ[cocompact M] G)
    (hι : ∀ s, ι s ∉ liouvilleSkeleton Z) :
    liouvilleBoundaryProfile Z ι d F = liouvilleBoundaryProfile Z ι d G := by
  funext s
  rw [liouvilleBoundaryProfile_def, liouvilleBoundaryProfile_def]
  exact limUnder_congr <|
    (((h.notMem_liouvilleSkeleton_iff hZα).1 (hι s)).eventually hFG).mono fun t ht ↦ by
      simp only [ht]

namespace IsHomogeneousAtInfinity

variable (hF : IsHomogeneousAtInfinity Z d F)
include hF

/-- **A function homogeneous at infinity and differentiable outside a compact set scales along the
forward Liouville flow of a completion**: outside a compact set, `F(ψₜ(x)) = e^{d t} F(x)` for all
`t ≥ 0`. -/
theorem eventually_forall_apply_flowOf_eq_exp_mul
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    ∀ᶠ x in cocompact M, ∀ t, 0 ≤ t → F (flowOf Z t x) = Real.exp (d * t) * F x := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact .of_forall isEmptyElim
  have := h.finiteDimensional x₀
  have : IsManifold I 1 M := .of_le (n := (⊤ : ℕ∞)) (by simp)
  have hc := h.isCompleteVectorField hZα
  obtain ⟨K, hK, hKF⟩ := hF.exists_isCompact_apply_flowOf_eq hc
    (.of_forall ((h.contMDiff_of_interior_eq hZα).of_le (by simp))) hFd
  obtain ⟨T, hT⟩ := (h.eventually_image_flowOf_neg_subset hZα hK
    (subset_interior_iff_mem_nhdsSet.1 (h.liouvilleSkeleton_subset_interior hZα))).exists
  filter_upwards [(h.preimage_flowOf hZα hc (-T)).isCompact.compl_mem_cocompact] with x hx t ht
  -- The backward flow preserves `ψ_T(W) = ψ_{-T}⁻¹(W)`, which contains `K`, so the forward
  -- trajectory of `x` avoids `K`.
  refine hKF x t fun u hu huK ↦ hx (mem_preimage.2 ?_)
  rw [uIcc_of_le ht] at hu
  have huT := hT (mem_image_of_mem _ huK)
  rw [h.flowOf_flowOf hZα, ← sub_eq_neg_add, ← neg_sub] at huT
  exact h.flowOf_neg_mem_of_le hZα huT (sub_le_self T hu.1)

section Linear

omit [TopologicalSpace S]

/-- **The boundary profile is a limit**: if `F` is homogeneous of degree `d` at infinity and
differentiable outside a compact set, then `e^{-d t} F(ψₜ(ι s))` tends to the boundary profile of
`F` at `s` as `t → ∞`, for every `s` with `ι s` off the skeleton. -/
theorem tendsto_liouvilleBoundaryProfile
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) {s : S}
    (hs : ι s ∉ liouvilleSkeleton Z) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(d * t)) * F (flowOf Z t (ι s))) atTop
      (𝓝 (liouvilleBoundaryProfile Z ι d F s)) := by
  obtain ⟨T, hT⟩ := (((h.notMem_liouvilleSkeleton_iff hZα).1 hs).eventually
    (hF.eventually_forall_apply_flowOf_eq_exp_mul h hZα hFd)).exists
  -- The expression is constant from the time `T` on.
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(d * t)) * F (flowOf Z t (ι s))) atTop
      (𝓝 (Real.exp (-(d * T)) * F (flowOf Z T (ι s)))) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
    have := hT (t - T) (sub_nonneg.2 ht)
    rw [h.flowOf_flowOf hZα, sub_add_cancel] at this
    dsimp only
    rw [this, ← mul_assoc, ← Real.exp_add, mul_sub, neg_add_eq_sub, sub_sub_cancel_left]
  rwa [liouvilleBoundaryProfile_eq_of_tendsto hlim]

/-- **The boundary profile is additive** along a map which avoids the skeleton, on functions
homogeneous of degree `d` at infinity and differentiable outside a compact set. -/
theorem liouvilleBoundaryProfile_add (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x)
    (hG : IsHomogeneousAtInfinity Z d G)
    (hGd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) G x)
    (hι : ∀ s, ι s ∉ liouvilleSkeleton Z) :
    liouvilleBoundaryProfile Z ι d (F + G) =
      liouvilleBoundaryProfile Z ι d F + liouvilleBoundaryProfile Z ι d G :=
  funext fun s ↦ liouvilleBoundaryProfile_eq_of_tendsto <| by
    simpa only [Pi.add_apply, mul_add] using
      (hF.tendsto_liouvilleBoundaryProfile h hZα hFd (hι s)).add
        (hG.tendsto_liouvilleBoundaryProfile h hZα hGd (hι s))

/-- Along a map which avoids the skeleton, the boundary profile of `c • F` is `c` times the boundary
profile of `F`, for `F` homogeneous of degree `d` at infinity and differentiable outside a compact
set. -/
theorem liouvilleBoundaryProfile_const_smul
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x)
    (hι : ∀ s, ι s ∉ liouvilleSkeleton Z) (c : ℝ) :
    liouvilleBoundaryProfile Z ι d (c • F) = c • liouvilleBoundaryProfile Z ι d F :=
  funext fun s ↦ liouvilleBoundaryProfile_eq_of_tendsto <| by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using
      (hF.tendsto_liouvilleBoundaryProfile h hZα hFd (hι s)).const_mul c

/-- Along a map which avoids the skeleton, the boundary profile of `-F` is minus the boundary
profile of `F`, for `F` homogeneous of degree `d` at infinity and differentiable outside a compact
set. -/
theorem liouvilleBoundaryProfile_neg (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x)
    (hι : ∀ s, ι s ∉ liouvilleSkeleton Z) :
    liouvilleBoundaryProfile Z ι d (-F) = -liouvilleBoundaryProfile Z ι d F := by
  simpa only [neg_one_smul] using hF.liouvilleBoundaryProfile_const_smul h hZα hFd hι (-1)

end Linear

/-- **A function homogeneous at infinity and differentiable outside a compact set agrees outside a
compact set with the homogeneous extension of its boundary profile.** -/
theorem eventuallyEq_homogeneousExtension
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    F =ᶠ[cocompact M] hσ.homogeneousExtension d (liouvilleBoundaryProfile Z ι d F) := by
  filter_upwards [hF.eventually_forall_apply_flowOf_eq_exp_mul h hZα hFd,
    (h.isCompact_liouvilleSkeleton hZα).compl_mem_cocompact] with x hx hxZ
  rw [hσ.homogeneousExtension_of_notMem hxZ]
  set c := hσ.crossingTime ⟨x, hxZ⟩
  have hxe (t : ℝ) : flowOf Z (t - c) x = flowOf Z t (ι (hσ.projection ⟨x, hxZ⟩)) := by
    conv_lhs => rw [← show flowOf Z c _ = x from hσ.flowOf_crossingTime_projection ⟨x, hxZ⟩]
    rw [h.flowOf_flowOf hZα, sub_add_cancel]
  -- After the crossing time the trajectory of `ι (π x)` is the forward trajectory of `x`.
  have hprofile : liouvilleBoundaryProfile Z ι d F (hσ.projection ⟨x, hxZ⟩) =
      Real.exp (-(d * c)) * F x :=
    liouvilleBoundaryProfile_eq_of_eventually <| (eventually_ge_atTop c).mono fun t ht ↦ by
      rw [← hxe, hx _ (sub_nonneg.2 ht), mul_sub, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [hprofile, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]

include hσ

/-- **The boundary profile determines a function homogeneous at infinity outside a compact set**:
two functions homogeneous of degree `d` at infinity, both differentiable outside a compact set, have
the same boundary profile exactly when they agree outside a compact set. -/
theorem liouvilleBoundaryProfile_eq_iff
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) (hG : IsHomogeneousAtInfinity Z d G)
    (hGd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) G x) :
    liouvilleBoundaryProfile Z ι d F = liouvilleBoundaryProfile Z ι d G ↔ F =ᶠ[cocompact M] G := by
  refine ⟨fun hFG ↦ ?_, fun hFG ↦ hFG.liouvilleBoundaryProfile_eq h hZα
    hσ.notMem_liouvilleSkeleton⟩
  have hG' := hG.eventuallyEq_homogeneousExtension hσ h hZα hGd
  rw [← hFG] at hG'
  exact (hF.eventuallyEq_homogeneousExtension hσ h hZα hFd).trans hG'.symm

/-- **A function homogeneous at infinity and differentiable outside a compact set is `e^{d t} f(s)`
on the end**, for its boundary profile `f`: if the section is boundaryless, there is a time after
which `F(ψₜ(ι s)) = e^{d t} f(s)` for every point `s` of the section. -/
theorem eventually_forall_apply_flowOf_eq [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    ∀ᶠ t in atTop, ∀ s, F (flowOf Z t (ι s)) =
      Real.exp (d * t) * liouvilleBoundaryProfile Z ι d F s := by
  have : IsManifold I 1 M := .of_le (n := (⊤ : ℕ∞)) (by simp)
  filter_upwards [(hσ.eventually_cocompact_iff h hZα).1
    (hF.eventuallyEq_homogeneousExtension hσ h hZα hFd)] with t ht s
  rw [ht, hσ.homogeneousExtension_flowOf ((h.contMDiff_of_interior_eq hZα).of_le (by simp))
    (h.isCompleteVectorField hZα)]

/-- Near a point `s₀` of the section, the boundary profile is `e^{-d t} F(ψₜ(ι s))` for a fixed time
`t`, at which `ψₜ(ι s₀)` can be taken to have a given property which holds near infinity. -/
private theorem exists_liouvilleBoundaryProfile_eventuallyEq
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) {p : M → Prop}
    (hp : ∀ᶠ x in cocompact M, p x) (s₀ : S) :
    ∃ t, p (flowOf Z t (ι s₀)) ∧ ContMDiff J I (⊤ : ℕ∞) (fun s ↦ flowOf Z t (ι s)) ∧
      liouvilleBoundaryProfile Z ι d F =ᶠ[𝓝 s₀]
        fun s ↦ Real.exp (-(d * t)) * F (flowOf Z t (ι s)) := by
  have := hσ.finiteDimensional
  have : IsManifold I 1 M := .of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨K, hK, hKF⟩ := hasBasis_cocompact.eventually_iff.1
    (hF.eventuallyEq_homogeneousExtension hσ h hZα hFd)
  obtain ⟨t, htp, htK⟩ := (((h.notMem_liouvilleSkeleton_iff hZα).1
    (hσ.notMem_liouvilleSkeleton s₀)).eventually (hp.and hK.compl_mem_cocompact)).exists
  have hψ : ContMDiff J I (⊤ : ℕ∞) fun s ↦ flowOf Z t (ι s) := by
    rw [h.flowOf_eq_globalFlowDiffeomorph hZα]
    exact (globalFlowDiffeomorph _ _ _ t).contMDiff.comp hσ.contMDiff
  refine ⟨t, htp, hψ, ?_⟩
  filter_upwards [hψ.continuous.continuousAt.preimage_mem_nhds
    (hK.isClosed.isOpen_compl.mem_nhds htK)] with s hs
  rw [hKF hs, hσ.homogeneousExtension_flowOf ((h.contMDiff_of_interior_eq hZα).of_le (by simp))
    (h.isCompleteVectorField hZα), Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_ne_zero _)]

/-- The boundary profile of a function homogeneous at infinity which is differentiable outside a
compact set is differentiable. -/
theorem mdifferentiable_liouvilleBoundaryProfile
    (hFd : ∀ᶠ x in cocompact M, MDifferentiableAt I 𝓘(ℝ) F x) :
    MDifferentiable J 𝓘(ℝ) (liouvilleBoundaryProfile Z ι d F) := fun s₀ ↦ by
  obtain ⟨t, ht, hψ, hev⟩ := hF.exists_liouvilleBoundaryProfile_eventuallyEq hσ h hZα hFd hFd s₀
  exact (mdifferentiableAt_const.mul
    (ht.comp s₀ (hψ.mdifferentiableAt (by simp)))).congr_of_eventuallyEq hev

/-- **The boundary profile is smooth**: if a function homogeneous at infinity is `C^m` outside a
compact set, `m ≥ 1`, then its boundary profile is `C^m`. -/
theorem contMDiff_liouvilleBoundaryProfile {m : ℕ∞} (hm : m ≠ 0)
    (hFm : ∀ᶠ x in cocompact M, ContMDiffAt I 𝓘(ℝ) m F x) :
    ContMDiff J 𝓘(ℝ) m (liouvilleBoundaryProfile Z ι d F) := fun s₀ ↦ by
  obtain ⟨t, ht, hψ, hev⟩ := hF.exists_liouvilleBoundaryProfile_eventuallyEq hσ h hZα
    (hFm.mono fun x hx ↦ hx.mdifferentiableAt (by exact_mod_cast hm)) hFm s₀
  exact (contMDiffAt_const.mul (ht.comp s₀
    (hψ.contMDiffAt.of_le (by exact_mod_cast le_top)))).congr_of_eventuallyEq hev

end IsHomogeneousAtInfinity

variable [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]
include hσ

/-- **The homogeneous extension of a differentiable function on a boundaryless section is
homogeneous at infinity.** -/
theorem IsLiouvilleSection.isHomogeneousAtInfinity_homogeneousExtension
    (hf : MDifferentiable J 𝓘(ℝ) f) :
    IsHomogeneousAtInfinity Z d (hσ.homogeneousExtension d f) := by
  refine isHomogeneousAtInfinity_def.2 ?_
  filter_upwards [(h.isCompact_liouvilleSkeleton hZα).compl_mem_cocompact] with x hx
  exact hσ.mvfderiv_homogeneousExtension (h.contMDiff_of_interior_eq hZα)
    (h.isCompleteVectorField hZα) hx (hf _)

/-- **Every `C^m` function on a boundaryless section is a boundary profile**: for `m ≥ 1`, it is the
boundary profile of degree `d` of a function which is `C^m` on the whole completion and homogeneous
of degree `d` at infinity. -/
theorem IsLiouvilleSection.exists_contMDiff_liouvilleBoundaryProfile_eq {m : ℕ∞} (hm : m ≠ 0)
    (d : ℝ) (hf : ContMDiff J 𝓘(ℝ) m f) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) m F ∧ IsHomogeneousAtInfinity Z d F ∧
      liouvilleBoundaryProfile Z ι d F = f := by
  have := hσ.finiteDimensional
  have := h.sigmaCompactSpace
  have : IsManifold I 1 M := .of_le (n := (⊤ : ℕ∞)) (by simp)
  have hZ := h.contMDiff_of_interior_eq hZα
  have hc := h.isCompleteVectorField hZα
  -- Extend the restriction of the homogeneous extension to the closed set `M \ int W`.
  have hsub : (interior W)ᶜ ⊆ (liouvilleSkeleton Z)ᶜ :=
    compl_subset_compl.2 (h.liouvilleSkeleton_subset_interior hZα)
  obtain ⟨F, hF, -⟩ := isOpen_interior.isClosed_compl.exists_contMDiffMap_eqOn (I := I) (n := m)
    (g := hσ.homogeneousExtension d f) isOpen_univ (subset_univ _) fun x hx ↦
      ⟨_, (hσ.isOpen_compl_liouvilleSkeleton hZ hc).mem_nhds (hsub hx), _, fun y hy ↦
        (hσ.contMDiffAt_homogeneousExtension hZ hc hy (hf _)).contMDiffWithinAt, fun _ _ ↦ rfl⟩
  have hev : hσ.homogeneousExtension d f =ᶠ[cocompact M] F :=
    mem_of_superset h.isCompact.compl_mem_cocompact fun x hx ↦
      (hF fun hx' ↦ hx (interior_subset hx')).symm
  refine ⟨F, F.contMDiff, ?_, ?_⟩
  · exact (hσ.isHomogeneousAtInfinity_homogeneousExtension h hZα
      (hf.mdifferentiable (by exact_mod_cast hm))).congr hev
  · rw [← hev.liouvilleBoundaryProfile_eq h hZα hσ.notMem_liouvilleSkeleton,
      hσ.liouvilleBoundaryProfile_homogeneousExtension (hZ.of_le (by simp)) hc]

end Completion

end TauCeti

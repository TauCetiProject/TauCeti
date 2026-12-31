/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The inverse function theorem with a `C^n` inverse on a whole open set

Mathlib's `ContDiffAt.toOpenPartialHomeomorph` turns a `C^n` map with invertible derivative at a
point into an `OpenPartialHomeomorph`, but `ContDiffAt.to_localInverse` only produces a `C^n`
inverse *at the image point*: `OpenPartialHomeomorph.contDiffAt_symm` needs an invertible
derivative at the point one inverts around, and invertibility is assumed at the base point alone.
Building a partial diffeomorphism of manifolds, or comparing two implicit-function charts of a
level set, needs more: the inverse has to be `C^n` on the whole target.

The invertibility does in fact persist. Mathlib's construction goes through
`ApproximatesLinearOn`: the source of the homeomorphism is an open set on which the map
approximates its derivative `L` at the base point with a constant `c` strictly below `‖L⁻¹‖⁻¹`.
On such a set every Fréchet derivative of the map is within `c` of `L` in norm, hence is still
invertible by `ContinuousLinearMap.isInvertible_of_norm_sub_le_half`. This file extracts that
estimate and runs Mathlib's smooth inverse function theorem at every point of the target.

Two forms are given. The first is about Mathlib's own homeomorphism, over an arbitrary
nontrivially normed field: strict differentiability alone makes derivative invertibility persist,
while inverse `C^n` regularity also assumes the corresponding `C^n` regularity of the map. It is
the form a consumer that cannot choose its homeomorphism — such as the implicit-function chart of
a level set — needs. The second packages the classical statement over `ℝ` or `ℂ`: a `C^n` map with
invertible derivative at a point of an open set `s` restricts to an `OpenPartialHomeomorph` inside
`s` whose inverse is `C^n` on its target.

## Main results

* `ApproximatesLinearOn.norm_sub_le_of_hasFDerivAt`: on a set where `f` approximates `L` with
  constant `c`, every derivative of `f` at an interior point is within `c` of `L`.
* `HasStrictFDerivAt.exists_mem_nhds_injOn`: a map with an invertible strict derivative at a point
  is injective near it, without completeness.
* `ContDiffAt.exists_mem_nhds_injOn`: hence a `C¹` map over `ℝ` or `ℂ` with invertible derivative
  at a point is injective near it.
* `HasStrictFDerivAt.map_nhds_eq_of_hasRightInverse`: a map into a complete space whose strict
  derivative at a point has a continuous right inverse is open there, without completeness of the
  source.
* `HasStrictFDerivAt.approximatesLinearOn_toOpenPartialHomeomorph_source`: the source of the
  inverse function theorem's homeomorphism carries the approximation estimate its construction
  chose.
* `HasStrictFDerivAt.isInvertible_of_mem_toOpenPartialHomeomorph_source`: hence the derivative of
  `f` is invertible at every point of that source, not only at the base point.
* `HasStrictFDerivAt.exists_isOpen_injOn_and_image_mem_nhds`: such a map is injective, with image a
  neighbourhood, on an open neighbourhood of the point inside any prescribed neighbourhood.
* `HasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm` and
  `HasStrictFDerivAt.contDiffOn_toOpenPartialHomeomorph_symm`: the local inverse is `C^n` at every
  point of the target, and hence on the target.
* `OpenPartialHomeomorph.contDiffOn_symm_inter_preimage`: inverse regularity on the part of the
  target corresponding to an open portion of the source.
* `OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv`: a `C^n` open partial
  homeomorphism from a complete normed space whose derivative is invertible on its source has a
  `C^n` inverse on its target.
* `ApproximatesLinearOn.contDiffOn_toOpenPartialHomeomorph_symm`: the same for the homeomorphism
  of a `C^n` map approximating `L` on an open set with a constant less than `‖L⁻¹‖⁻¹`.
* `TauCeti.ContDiffOn.exists_openPartialHomeomorph`: a `C^n` map (`1 ≤ n`) on an open set with
  invertible derivative at a point restricts to an `OpenPartialHomeomorph` around that point whose
  inverse is `C^n` on the whole target.
* `ContDiffOn.exists_openPartialHomeomorph_prodMk`: the same for a fibre-preserving map
  `(p, z) ↦ (p, φ p z)` whose partial derivative in the fibre is invertible at a point.
* `ContDiffOn.exists_openPartialHomeomorph_fderiv_symm_apply_eq`: the same local inverse
  carries differential identities `dg_z (u i) = v i (g z)` over to `d(g⁻¹)_y (v i y) = u i`.
* `ContDiffOn.exists_openPartialHomeomorph_comp_fderiv_eq`: the local normal form of an
  immersion. A `C^n` map `f` whose derivative `A` at a point has a continuous left inverse is
  `Θ ∘ A` for a `C^n` change of variables `Θ` with `C^n` inverse and derivative the identity at
  the image point of `A`.
* `ContDiffAt.exists_openPartialHomeomorph_comp_eq`: the same normal form for a map that is `C^n`
  at the point only, with `Θ` and its inverse `C^n` at the corresponding points.
* `Set.MapsTo.interior_of_contDiffOn`: a `C¹` map with invertible derivative on the interior of
  `s` and mapping `s` into `t` maps `interior s` into `interior t`.
* `TauCeti.exists_contDiffAt_graph_of_isInvertible`: a disc `z ↦ (a z, b z)` whose second
  component has invertible derivative at `z₀` is, near `z₀`, the graph of a map `C^n` at `b z₀`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix A.3.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

section Approximation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- On a set on which `f` approximates the continuous linear map `L` with constant `c`, every
Fréchet derivative of `f` at an interior point is within `c` of `L` in operator norm. -/
theorem ApproximatesLinearOn.norm_sub_le_of_hasFDerivAt {f : E → F} {L A : E →L[𝕜] F} {s : Set E}
    {c : ℝ≥0} (hf : ApproximatesLinearOn f L s c) {x : E} (hs : s ∈ 𝓝 x)
    (hA : HasFDerivAt f A x) : ‖A - L‖ ≤ c := by
  exact (hA.sub L.hasFDerivAt).le_of_lipschitzOn hs hf.lipschitzOnWith

namespace HasStrictFDerivAt

/-- **Local injectivity from a strict derivative.** A map whose strict derivative at `a` is a
continuous linear equivalence is injective on a neighbourhood of `a`; no completeness is needed,
since `ApproximatesLinearOn.injOn` only uses the approximation estimate. -/
theorem exists_mem_nhds_injOn {f : E → F} {L : E ≃L[𝕜] F} {a : E}
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) : ∃ s ∈ 𝓝 a, InjOn f s := by
  obtain ⟨s, has, hso, happ⟩ := hf.approximates_deriv_on_open_nhds
  exact ⟨s, hso.mem_nhds has, happ.injOn (L.subsingleton_or_nnNorm_symm_pos.imp id
    fun h => NNReal.half_lt_self (inv_pos.2 h).ne')⟩

/-- **Openness from a split strict derivative.** A map into a complete space whose strict derivative
at `a` has a continuous right inverse sends the neighbourhoods of `a` onto the neighbourhoods of its
value. Unlike in `HasStrictFDerivAt.map_nhds_eq_of_surj`, the source need not be complete. -/
theorem map_nhds_eq_of_hasRightInverse [CompleteSpace F] {f : E → F} {f' : E →L[𝕜] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (h : f'.HasRightInverse) : map f (𝓝 a) = 𝓝 (f a) := by
  obtain ⟨g, hg⟩ := h
  refine le_antisymm hf.continuousAt ?_
  -- Apply the inverse function theorem to the restriction of `f` to an affine section, a map from
  -- `F` to itself.
  have ha : a + g 0 = a := by rw [map_zero, add_zero]
  have hs : HasStrictFDerivAt (fun y ↦ a + g y) g 0 := g.hasStrictFDerivAt.const_add a
  have hid : f' ∘L g = (ContinuousLinearEquiv.refl 𝕜 F : F →L[𝕜] F) :=
    ContinuousLinearMap.ext fun y ↦ by simp [hg y]
  have hfs := HasStrictFDerivAt.comp (0 : F) (by rwa [ha]) hs
  rw [hid] at hfs
  have hmap := hfs.map_nhds_eq_of_equiv
  rw [ha] at hmap
  have ht : Tendsto (fun y ↦ a + g y) (𝓝 0) (𝓝 a) := by
    simpa only [ContinuousAt, ha] using hs.continuousAt
  calc 𝓝 (f a) = map (f ∘ fun y ↦ a + g y) (𝓝 0) := hmap.symm
    _ = map f (map (fun y ↦ a + g y) (𝓝 0)) := map_map.symm
    _ ≤ map f (𝓝 a) := map_mono ht

variable [CompleteSpace E] {f : E → F} {L : E ≃L[𝕜] F} {a : E}

/-- On the source of the homeomorphism built by the inverse function theorem, `f` approximates its
derivative at the base point with the constant `‖L⁻¹‖⁻¹ / 2` that the construction chose. -/
theorem approximatesLinearOn_toOpenPartialHomeomorph_source
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) :
    ApproximatesLinearOn f (L : E →L[𝕜] F) (hf.toOpenPartialHomeomorph f).source
      (‖(L.symm : F →L[𝕜] E)‖₊⁻¹ / 2) := by
  have h := (Classical.choose_spec hf.approximates_deriv_on_open_nhds).2.2
  convert h using 1
  exact ApproximatesLinearOn.toOpenPartialHomeomorph_source ..

/-- **The derivative of `f` is invertible throughout the inverse-function neighbourhood.**
Invertibility of the derivative is assumed at the base point only, but it propagates to every
point of the source of `HasStrictFDerivAt.toOpenPartialHomeomorph`. -/
theorem isInvertible_of_mem_toOpenPartialHomeomorph_source
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) {x : E}
    (hx : x ∈ (hf.toOpenPartialHomeomorph f).source) {A : E →L[𝕜] F} (hA : HasFDerivAt f A x) :
    A.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_of_norm_sub_le_half L ?_
  have hbound := hf.approximatesLinearOn_toOpenPartialHomeomorph_source.norm_sub_le_of_hasFDerivAt
    ((hf.toOpenPartialHomeomorph f).open_source.mem_nhds hx) hA
  rwa [← NNReal.coe_le_coe, coe_nnNorm]

/-- **The local inverse of the inverse function theorem is `C^n` at every point of its target.**
The original inverse-function hypotheses provide an invertible derivative only at the base point.
Here we prove the missing invertibility throughout the constructed source, then apply Mathlib's
`OpenPartialHomeomorph.contDiffAt_symm` pointwise on the target. -/
theorem contDiffAt_toOpenPartialHomeomorph_symm {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a) {y : F}
    (hy : y ∈ (hf.toOpenPartialHomeomorph f).target)
    (hcont : ContDiffAt 𝕜 n f ((hf.toOpenPartialHomeomorph f).symm y)) :
    ContDiffAt 𝕜 n (hf.toOpenPartialHomeomorph f).symm y := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffAt_zero.2 ⟨_, (hf.toOpenPartialHomeomorph f).open_target.mem_nhds hy,
      (hf.toOpenPartialHomeomorph f).continuousOn_symm⟩
  set x := (hf.toOpenPartialHomeomorph f).symm y with _
  have hxs : x ∈ (hf.toOpenPartialHomeomorph f).source :=
    (hf.toOpenPartialHomeomorph f).map_target hy
  have hA : HasFDerivAt f (fderiv 𝕜 f x) x := (hcont.differentiableAt hn).hasFDerivAt
  obtain ⟨A, hA'⟩ := hf.isInvertible_of_mem_toOpenPartialHomeomorph_source hxs hA
  refine (hf.toOpenPartialHomeomorph f).contDiffAt_symm (f₀' := A) hy ?_ ?_
  · simpa [hA'] using hA
  · simpa using hcont

/-- **The inverse function theorem produces a `C^n` inverse.** If `f` is `C^n` on the source of the
homeomorphism built by the inverse function theorem, then the inverse is `C^n` on the target. -/
theorem contDiffOn_toOpenPartialHomeomorph_symm {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a)
    (hcont : ContDiffOn 𝕜 n f (hf.toOpenPartialHomeomorph f).source) :
    ContDiffOn 𝕜 n (hf.toOpenPartialHomeomorph f).symm (hf.toOpenPartialHomeomorph f).target := by
  intro y hy
  refine (hf.contDiffAt_toOpenPartialHomeomorph_symm hy ?_).contDiffWithinAt
  exact hcont.contDiffAt ((hf.toOpenPartialHomeomorph f).open_source.mem_nhds
    ((hf.toOpenPartialHomeomorph f).map_target hy))

/-- **Local injectivity and openness inside a prescribed neighbourhood.** A map with an invertible
strict derivative at `a` is injective, with image a neighbourhood of `f a`, on some open
neighbourhood of `a` inside any prescribed neighbourhood of `a`. -/
theorem exists_isOpen_injOn_and_image_mem_nhds (hf : HasStrictFDerivAt f (L : E →L[𝕜] F) a)
    {O : Set E} (hO : O ∈ 𝓝 a) :
    ∃ P : Set E, IsOpen P ∧ a ∈ P ∧ P ⊆ O ∧ InjOn f P ∧ f '' P ∈ 𝓝 (f a) := by
  set e := hf.toOpenPartialHomeomorph f
  have hea : a ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  obtain ⟨P, hPsub, hP, haP⟩ := mem_nhds_iff.1 (inter_mem hO (e.open_source.mem_nhds hea))
  refine ⟨P, hP, haP, fun v hv ↦ (hPsub hv).1, e.injOn.mono fun v hv ↦ (hPsub hv).2, ?_⟩
  exact (e.isOpen_image_of_subset_source hP fun v hv ↦ (hPsub hv).2).mem_nhds
    (mem_image_of_mem _ haP)

end HasStrictFDerivAt

end Approximation

section LocalInjectivity

variable {𝕂 E F : Type*} [RCLike 𝕂] [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-- **Local injectivity of a `C¹` map.** A map that is `C^n`, `n ≠ 0`, at `a` over `ℝ` or `ℂ`,
with invertible derivative at `a`, is injective on a neighbourhood of `a`. -/
theorem ContDiffAt.exists_mem_nhds_injOn {n : WithTop ℕ∞} {f : E → F} {a : E}
    (hf : ContDiffAt 𝕂 n f a) (hn : n ≠ 0) (hf' : (fderiv 𝕂 f a).IsInvertible) :
    ∃ s ∈ 𝓝 a, InjOn f s := by
  obtain ⟨L, hL⟩ := hf'
  exact (hL ▸ hf.hasStrictFDerivAt_fderiv hn).exists_mem_nhds_injOn

end LocalInjectivity

section ContDiffInverse

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A `C^n` open partial homeomorphism of a complete normed space whose derivative is invertible at
every point of its source has a `C^n` inverse on its target. -/
theorem OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv [CompleteSpace E] {n : ℕ∞ω}
    (ψ : OpenPartialHomeomorph E F) (hψ : ContDiffOn 𝕜 n ψ ψ.source)
    (hinv : ∀ x ∈ ψ.source, (fderiv 𝕜 ψ x).IsInvertible) :
    ContDiffOn 𝕜 n ψ.symm ψ.target := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffOn_zero.2 ψ.continuousOn_symm
  intro y hy
  have hx := ψ.map_target hy
  have hat : ContDiffAt 𝕜 n ψ (ψ.symm y) :=
    (hψ _ hx).contDiffAt (ψ.open_source.mem_nhds hx)
  obtain ⟨e, he⟩ := hinv _ hx
  refine (ψ.contDiffAt_symm hy (f₀' := e) ?_ hat).contDiffWithinAt
  rw [he]
  exact (hat.differentiableAt hn).hasFDerivAt

/-- Regularity and invertibility on a local part of the source give inverse regularity on
the corresponding part of the target. -/
theorem OpenPartialHomeomorph.contDiffOn_symm_inter_preimage [CompleteSpace E] {n : ℕ∞ω}
    (ψ : OpenPartialHomeomorph E F) {s : Set E} (hs : IsOpen s)
    (hψ : ContDiffOn 𝕜 n ψ (ψ.source ∩ s))
    (hinv : ∀ x ∈ ψ.source ∩ s, (fderiv 𝕜 ψ x).IsInvertible) :
    ContDiffOn 𝕜 n ψ.symm (ψ.target ∩ ψ.symm ⁻¹' s) := by
  have hcoe : ⇑(ψ.restr s) = ψ := ψ.restr_apply s
  have hsource : (ψ.restr s).source = ψ.source ∩ s := ψ.restr_source' s hs
  have hC : ContDiffOn 𝕜 n (ψ.restr s) (ψ.restr s).source := by
    simpa only [hcoe, hsource] using hψ
  have hInv : ∀ x ∈ (ψ.restr s).source, (fderiv 𝕜 (ψ.restr s) x).IsInvertible := by
    simpa only [hcoe, hsource] using hinv
  simpa only [ψ.restr_symm_apply, ψ.restr_target, hs.interior_eq] using
    (ψ.restr s).contDiffOn_symm_of_isInvertible_fderiv hC hInv

/-- A map that is `C^n` on an open set `s` and approximates a continuous linear equivalence `L`
there with a constant less than `‖L⁻¹‖⁻¹` restricts to an open partial homeomorphism with source
`s` whose inverse is `C^n` on its target. -/
theorem ApproximatesLinearOn.contDiffOn_toOpenPartialHomeomorph_symm [CompleteSpace E]
    {n : ℕ∞ω} {f : E → F} {L : E ≃L[𝕜] F} {s : Set E} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f (L : E →L[𝕜] F) s c)
    (hc : Subsingleton E ∨ c < ‖(L.symm : F →L[𝕜] E)‖₊⁻¹) (hs : IsOpen s)
    (hcont : ContDiffOn 𝕜 n f s) :
    ContDiffOn 𝕜 n (hf.toOpenPartialHomeomorph f s hc hs).symm
      (hf.toOpenPartialHomeomorph f s hc hs).target := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffOn_zero.2 (hf.toOpenPartialHomeomorph f s hc hs).continuousOn_symm
  refine (hf.toOpenPartialHomeomorph f s hc hs).contDiffOn_symm_of_isInvertible_fderiv
    (by simpa using hcont) fun x hx ↦ ?_
  simp only [toOpenPartialHomeomorph_source, toOpenPartialHomeomorph_coe] at hx ⊢
  rcases hc with hE | hc
  · exact ⟨L, by ext x; simp [Subsingleton.elim x 0]⟩
  refine ContinuousLinearMap.isInvertible_of_norm_sub_lt L (lt_of_le_of_lt ?_ hc)
  have h := hf.norm_sub_le_of_hasFDerivAt (hs.mem_nhds hx)
    ((hcont.contDiffAt (hs.mem_nhds hx)).differentiableAt hn).hasFDerivAt
  rwa [← NNReal.coe_le_coe, coe_nnNorm]

end ContDiffInverse

namespace TauCeti

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {n : WithTop ℕ∞} {g : E → F} {s : Set E} {a : E}

/-- **The inverse function theorem, with a `C^n` inverse on the whole target.** A map which is
`C^n` on an open set `s`, with `1 ≤ n`, and whose derivative at `a ∈ s` is a continuous linear
equivalence, coincides on a neighbourhood of `a` with an `OpenPartialHomeomorph` whose source is
contained in `s` and whose inverse is `C^n` on its target. -/
theorem ContDiffOn.exists_openPartialHomeomorph
    (hg : ContDiffOn 𝕂 n g s) (hs : IsOpen s) (ha : a ∈ s) (hn : 1 ≤ n)
    {e : E ≃L[𝕂] F} (he : (e : E →L[𝕂] F) = fderiv 𝕂 g a) :
    ∃ Θ : OpenPartialHomeomorph E F, (Θ : E → F) = g ∧ a ∈ Θ.source ∧ Θ.source ⊆ s ∧
      ContDiffOn 𝕂 n Θ.symm Θ.target := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hgAt : ∀ y ∈ s, ContDiffAt 𝕂 n g y := fun y hy => hg.contDiffAt (hs.mem_nhds hy)
  have he₀ : HasFDerivAt g (e : E →L[𝕂] F) a :=
    he ▸ ((hg.differentiableOn hn0).differentiableAt (hs.mem_nhds ha)).hasFDerivAt
  have hstrict := (hgAt a ha).hasStrictFDerivAt he₀ hn0
  refine ⟨((hgAt a ha).toOpenPartialHomeomorph g he₀ hn0).restrOpen s hs, rfl,
    ⟨(hgAt a ha).mem_toOpenPartialHomeomorph_source he₀ hn0, ha⟩, fun y hy => hy.2, ?_⟩
  intro w hw
  exact (hstrict.contDiffAt_toOpenPartialHomeomorph_symm hw.1 (hgAt _ hw.2)).contDiffWithinAt

/-- **The inverse function theorem for a fibre-preserving map.** If `uncurry φ` is `C^n`, with
`1 ≤ n`, on an open set `S ∋ (t, y)` and the partial derivative `∂_y φ (t, y)` is a continuous
linear equivalence, then `(p, z) ↦ (p, φ p z)` restricts to an `OpenPartialHomeomorph` around
`(t, y)` with source contained in `S`, which is `C^n` on its source and whose inverse is `C^n` on
its target. -/
theorem _root_.ContDiffOn.exists_openPartialHomeomorph_prodMk {P : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕂 P] [CompleteSpace P] {φ : P → E → F} {S : Set (P × E)} {t : P} {y : E}
    (hφ : ContDiffOn 𝕂 n (Function.uncurry φ) S) (hS : IsOpen S) (htS : (t, y) ∈ S)
    (hn : 1 ≤ n) {e : E ≃L[𝕂] F} (he : (e : E →L[𝕂] F) = fderiv 𝕂 (φ t) y) :
    ∃ Θ : OpenPartialHomeomorph (P × E) (P × F), (∀ q, Θ q = (q.1, φ q.1 q.2)) ∧
      (t, y) ∈ Θ.source ∧ Θ.source ⊆ S ∧ ContDiffOn 𝕂 n Θ Θ.source ∧
      ContDiffOn 𝕂 n Θ.symm Θ.target := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hΦ : ContDiffOn 𝕂 n (fun q : P × E ↦ (q.1, φ q.1 q.2)) S := contDiffOn_fst.prodMk hφ
  set D := fderiv 𝕂 (Function.uncurry φ) (t, y)
  have hd : HasFDerivAt (Function.uncurry φ) D (t, y) :=
    ((hφ.differentiableOn hn0).differentiableAt (hS.mem_nhds htS)).hasFDerivAt
  -- The partial derivative in the fibre is `D ∘ inr`.
  have hDr : D ∘L ContinuousLinearMap.inr 𝕂 P E = e := by
    rw [he]
    exact (TauCeti.fderiv_slice_right hd.differentiableAt).symm
  -- The derivative `(u, w) ↦ (u, D (u, w))` of the map preserves the first coordinate, and its
  -- diagonal block `D ∘ inr = e` is invertible.
  have hD : HasFDerivAt (fun q : P × E ↦ (q.1, φ q.1 q.2))
      ((ContinuousLinearMap.fst 𝕂 P E).prod D) (t, y) :=
    hasFDerivAt_fst.prodMk hd
  obtain ⟨A, hA⟩ : (fderiv 𝕂 (fun q : P × E ↦ (q.1, φ q.1 q.2)) (t, y)).IsInvertible := by
    rw [hD.fderiv,
      ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq (ContinuousLinearMap.fst_comp_prod _ _),
      ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.snd_comp_prod, hDr]
    exact ⟨e, rfl⟩
  obtain ⟨Θ, hΘ, htΘ, hΘS, hΘinv⟩ := ContDiffOn.exists_openPartialHomeomorph hΦ hS htS hn hA
  exact ⟨Θ, fun q ↦ by rw [hΘ], htΘ, hΘS, hΘ ▸ hΦ.mono hΘS, hΘinv⟩

/-- **Local inversion transports differential identities.** In the setting of
`TauCeti.ContDiffOn.exists_openPartialHomeomorph`, if for each index `i` the derivative of `g` at
every point `z ∈ s` sends a fixed vector `u i` to `v i (g z)`, then the `C^n` local inverse can be
chosen so that its derivative at every point `y` of its target sends each `v i y` back to `u i`. -/
theorem _root_.ContDiffOn.exists_openPartialHomeomorph_fderiv_symm_apply_eq
    (hg : ContDiffOn 𝕂 n g s) (hs : IsOpen s) (ha : a ∈ s) (hn : 1 ≤ n)
    {e : E ≃L[𝕂] F} (he : (e : E →L[𝕂] F) = fderiv 𝕂 g a) {ι : Type*} {v : ι → F → F}
    {u : ι → E} (hgu : ∀ z ∈ s, ∀ i, fderiv 𝕂 g z (u i) = v i (g z)) :
    ∃ Θ : OpenPartialHomeomorph E F, (Θ : E → F) = g ∧ a ∈ Θ.source ∧ Θ.source ⊆ s ∧
      ContDiffOn 𝕂 n Θ.symm Θ.target ∧ ∀ y ∈ Θ.target, ∀ i, fderiv 𝕂 Θ.symm y (v i y) = u i := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  obtain ⟨Θ, hΘ, haΘ, hΘs, hΘc⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hg hs ha hn he
  refine ⟨Θ, hΘ, haΘ, hΘs, hΘc, fun y hy i ↦ ?_⟩
  -- Differentiate `Θ.symm ∘ g = id`, valid near `Θ.symm y`, at `Θ.symm y`.
  have hz := Θ.map_target hy
  have hgy : g (Θ.symm y) = y := hΘ ▸ Θ.right_inv hy
  have hd : HasFDerivAt (Θ.symm ∘ g) ((fderiv 𝕂 Θ.symm y).comp (fderiv 𝕂 g (Θ.symm y)))
      (Θ.symm y) := by
    refine HasFDerivAt.comp _ ?_
      ((hg.differentiableOn hn0).differentiableAt (hs.mem_nhds (hΘs hz))).hasFDerivAt
    rw [hgy]
    exact ((hΘc.contDiffAt (Θ.open_target.mem_nhds hy)).differentiableAt hn0).hasFDerivAt
  have hid : Θ.symm ∘ g =ᶠ[𝓝 (Θ.symm y)] id :=
    eventually_of_mem (Θ.open_source.mem_nhds hz) fun x hx ↦ by
      rw [Function.comp_apply, ← hΘ, Θ.left_inv hx, id]
  have h := congrArg (fun L : E →L[𝕂] E ↦ L (u i))
    ((hd.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _))
  simpa only [ContinuousLinearMap.comp_apply, hgu _ (hΘs hz) i, hgy,
    ContinuousLinearMap.id_apply] using h

omit [CompleteSpace E] in
/-- The change of variables `z ↦ f (L z) + (z - A (L z))` of the local normal form of an immersion
`f` with derivative `A` at `a`, for a left inverse `L` of `A`, has derivative the identity at
`A a`. -/
private theorem hasFDerivAt_add_sub_comp_leftInverse {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕂 G] {f : G → E} {A : G →L[𝕂] E} {L : E →L[𝕂] G} {a : G}
    (hL : Function.LeftInverse L A) (hf : HasFDerivAt f A a) :
    HasFDerivAt (fun z ↦ f (L z) + (z - A (L z))) (ContinuousLinearMap.id 𝕂 E) (A a) := by
  have hfd : HasFDerivAt f A (L (A a)) := by rwa [hL a]
  have h := (hfd.comp (A a) L.hasFDerivAt).add ((hasFDerivAt_id (A a)).sub (A.comp L).hasFDerivAt)
  rwa [show A.comp L + (ContinuousLinearMap.id 𝕂 E - A.comp L) =
    ContinuousLinearMap.id 𝕂 E by abel] at h

/-- **Local normal form of an immersion.** Let `f : G → E` be `C^n`, `1 ≤ n`, on an open set `s`,
and let its derivative `A` at `a ∈ s` have a continuous left inverse, as for an injective derivative
into a finite-dimensional space. Then `f = Θ ∘ A` for a `C^n` change of variables `Θ` of `E` near
`A a`, with `C^n` inverse and with derivative the identity at `A a`. -/
theorem _root_.ContDiffOn.exists_openPartialHomeomorph_comp_fderiv_eq {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕂 G] {f : G → E} {s : Set G} {a : G}
    (hf : ContDiffOn 𝕂 n f s) (hs : IsOpen s) (ha : a ∈ s) (hn : 1 ≤ n)
    (hA : (fderiv 𝕂 f a).HasLeftInverse) :
    ∃ Θ : OpenPartialHomeomorph E E, fderiv 𝕂 f a a ∈ Θ.source ∧
      (∀ x, Θ (fderiv 𝕂 f a x) = f x) ∧
      HasFDerivAt Θ (ContinuousLinearMap.id 𝕂 E) (fderiv 𝕂 f a a) ∧
      ContDiffOn 𝕂 n Θ Θ.source ∧ ContDiffOn 𝕂 n Θ.symm Θ.target := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  set A := fderiv 𝕂 f a
  obtain ⟨L, hL⟩ := hA
  -- The map `Θ z = f (L z) + (z - A (L z))` satisfies `Θ (A x) = f x`.
  set Θ : E → E := fun z ↦ f (L z) + (z - A (L z))
  have hΘA (x : G) : Θ (A x) = f x := by simp [Θ, hL x]
  have ht : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  have hat : A a ∈ L ⁻¹' s := by simpa [Set.mem_preimage, hL a] using ha
  have hΘt : ContDiffOn 𝕂 n Θ (L ⁻¹' s) :=
    (hf.comp L.contDiff.contDiffOn fun _ hz ↦ hz).add
      (contDiffOn_id.sub (A.contDiff.comp L.contDiff).contDiffOn)
  -- Its derivative at `A a` is `A L + (1 - A L) = 1`.
  have hΘd : HasFDerivAt Θ (ContinuousLinearMap.id 𝕂 E) (A a) :=
    hasFDerivAt_add_sub_comp_leftInverse hL
      ((hf.differentiableOn hn0).differentiableAt (hs.mem_nhds ha)).hasFDerivAt
  obtain ⟨Θ', hΘ', haΘ', hΘ't, hΘ'c⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hΘt ht hat
    hn (e := ContinuousLinearEquiv.refl 𝕂 E) (by rw [hΘd.fderiv, ContinuousLinearEquiv.coe_refl])
  exact ⟨Θ', haΘ', fun x ↦ by rw [hΘ', hΘA], hΘ' ▸ hΘd, hΘ' ▸ hΘt.mono hΘ't, hΘ'c⟩

/-- **Local normal form of an immersion, at a point.** Let `f : G → E` be `C^n` at `a`, `n ≠ 0`,
with derivative `A` at `a` having a continuous left inverse. Then `f = Θ ∘ A` for a local
homeomorphism `Θ` of `E` around `A a`, which is `C^n` at `A a` with derivative the identity there
and whose inverse is `C^n` at `f a`. Unlike
`ContDiffOn.exists_openPartialHomeomorph_comp_fderiv_eq`, only `C^n` regularity at `a` is
assumed, and `Θ` and `Θ⁻¹` are `C^n` at the base points rather than on its source and target. -/
theorem _root_.ContDiffAt.exists_openPartialHomeomorph_comp_eq {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕂 G] {f : G → E} {a : G} {A : G →L[𝕂] E}
    (hf : ContDiffAt 𝕂 n f a) (hfA : HasFDerivAt f A a) (hA : A.HasLeftInverse) (hn : n ≠ 0) :
    ∃ Θ : OpenPartialHomeomorph E E, A a ∈ Θ.source ∧ (∀ x, Θ (A x) = f x) ∧
      HasFDerivAt Θ (ContinuousLinearMap.id 𝕂 E) (A a) ∧ ContDiffAt 𝕂 n Θ (A a) ∧
      ContDiffAt 𝕂 n Θ.symm (f a) := by
  obtain ⟨L, hL⟩ := hA
  -- The same change of variables as in `ContDiffOn.exists_openPartialHomeomorph_comp_fderiv_eq`.
  set Θ : E → E := fun z ↦ f (L z) + (z - A (L z))
  have hΘA (x : G) : Θ (A x) = f x := by simp [Θ, hL x]
  have hΘ : ContDiffAt 𝕂 n Θ (A a) :=
    (ContDiffAt.comp (g := f) (A a) (by rwa [hL a]) L.contDiff.contDiffAt).add
      (contDiffAt_id.sub (A.comp L).contDiff.contDiffAt)
  have hΘd : HasFDerivAt Θ ((ContinuousLinearEquiv.refl 𝕂 E : E ≃L[𝕂] E) : E →L[𝕂] E) (A a) :=
    hasFDerivAt_add_sub_comp_leftInverse hL hfA
  refine ⟨hΘ.toOpenPartialHomeomorph Θ hΘd hn, hΘ.mem_toOpenPartialHomeomorph_source hΘd hn,
    hΘA, hΘd, hΘ, ?_⟩
  rw [← hΘA a]
  exact hΘ.to_localInverse hΘd hn

/-- **Invariance of the interior.** A map which is `C^n` on `s`, with `1 ≤ n`, has invertible
derivative at every interior point of `s` and maps `s` into `t` also maps `interior s` into
`interior t`: by the inverse function theorem it carries neighbourhoods to neighbourhoods. -/
theorem _root_.Set.MapsTo.interior_of_contDiffOn {t : Set F} (h : MapsTo g s t)
    (hg : ContDiffOn 𝕂 n g s) (hn : 1 ≤ n)
    (hinv : ∀ x ∈ interior s, (fderiv 𝕂 g x).IsInvertible) :
    MapsTo g (interior s) (interior t) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  intro x hx
  have hs : s ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  have hat : ContDiffAt 𝕂 n g x := hg.contDiffAt hs
  obtain ⟨e, he⟩ := hinv x hx
  have hd : HasFDerivAt g (e : E →L[𝕂] F) x := he ▸ (hat.differentiableAt hn0).hasFDerivAt
  rw [mem_interior_iff_mem_nhds, ← (hat.hasStrictFDerivAt hd hn0).map_nhds_eq_of_equiv]
  exact mem_map.2 (mem_of_superset hs fun y hy => h hy)

/-- **A transverse disc is a graph.** Let `z ↦ (a z, b z)` be a disc, `C^n` at `z₀` with
`n ≠ 0`, whose second component `b` has invertible derivative at `z₀`. Then there is a map `g`,
`C^n` at `b z₀`, with `g (b z₀) = a z₀` whose graph near `b z₀` is covered by the part of the disc
over any prescribed neighbourhood `U` of `z₀`: every `w` near `b z₀` is `b z` for some `z ∈ U`
with `a z = g w`.

The map `g` is `a ∘ b⁻¹` for the local inverse of `b` given by the inverse function theorem. -/
theorem exists_contDiffAt_graph_of_isInvertible {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕂 G] {a : E → G} {b : E → F} {b' : E →L[𝕂] F} {z₀ : E}
    (ha : ContDiffAt 𝕂 n a z₀) (hb : ContDiffAt 𝕂 n b z₀) (hb' : HasFDerivAt b b' z₀)
    (hb'i : b'.IsInvertible) (hn : n ≠ 0) {U : Set E} (hU : U ∈ 𝓝 z₀) :
    ∃ g : F → G, ContDiffAt 𝕂 n g (b z₀) ∧ g (b z₀) = a z₀ ∧
      ∀ᶠ w in 𝓝 (b z₀), ∃ z ∈ U, a z = g w ∧ b z = w := by
  obtain ⟨e, rfl⟩ := hb'i
  have hσ₀ := hb.localInverse_apply_image hb' hn
  have hσ := hb.to_localInverse hb' hn
  refine ⟨a ∘ hb.localInverse hb' hn, (hσ₀ ▸ ha).comp _ hσ, by simp [hσ₀], ?_⟩
  filter_upwards [(hb.hasStrictFDerivAt hb' hn).eventually_right_inverse,
    hσ.continuousAt.preimage_mem_nhds (hσ₀ ▸ hU)] with w hw hwU
  exact ⟨_, hwU, rfl, hw⟩

end TauCeti

end

end

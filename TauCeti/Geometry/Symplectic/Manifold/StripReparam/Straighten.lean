/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.StripReparam.Straighten
public import TauCeti.Geometry.Symplectic.Manifold.StripReparam

/-!
# Straightening keeps the pulled-back symplectic form positive on the coordinate planes

Let `σ` be a two-form on a surface `M`, let `κ` be a two-form on a manifold `X`, and let `c` be a
partial diffeomorphism from `M × M` to `X`, defined on the strips `M × U` and `U × M` over an open
set `U ⊆ M`, with `c^* κ = σ ⊕ σ` on the strips. Let `F : M × M → X` be a diffeomorphism with the
same strip leaves as `c` (`TauCeti.SameStripLeaves`), and suppose that `F^* κ` is positive on both
coordinate planes `T_z M × 0` and `0 × T_w M` at every point, for the orientation of `M` given by
`σ`. When `M` is a sphere, this holds if `F` maps the horizontal and the vertical spheres of `M × M`
diffeomorphically onto two families of embedded pseudoholomorphic spheres, for an almost complex
structure tamed by `κ`, and each of these maps preserves orientation: the horizontal and the
vertical spheres are oriented by `σ`, and the pseudoholomorphic spheres by the almost complex
structure.

The straightened map `F' = F ∘ G` of `TauCeti.SameStripLeaves.straighten` equals `c` on the
strips over a set `D` collapsed by `ρ` to a point `x₀`, provided `F = c` on the two leaves through
`x₀` (`TauCeti.SameStripLeaves.apply_straighten_of_mem`). This file proves that `F'^* κ` is still
positive on both coordinate planes at every point
(`TauCeti.SameStripLeaves.eval₂_mpullback_straighten_pos`), under two further hypotheses:

* on the horizontal strip the transition map is `(z, w) ↦ (φ (z, w), w)`, and `φ (z, ·)` is
  holomorphic on `U` for an almost complex structure tamed by `σ`; symmetrically, on the vertical
  strip it is `(z, w) ↦ (z, θ (z, w))` with `θ (·, w)` holomorphic on `U`;
* `ρ` has nonnegative Jacobian.

Near every point off the strips `F'` equals `F`. On the strips `F' = c ∘ stripReparam U ρ e` for the
transition map `e`, so `F'^* κ` is the pullback of `σ ⊕ σ` along the strip reparametrization of
`e`, and the pointwise computation of `TauCeti.Geometry.Symplectic.Manifold.StripReparam` applies.
That the leaf maps `φ (·, w)` and `θ (z, ·)` preserve the orientation of `σ`, as that computation
requires, is not a hypothesis: it is the positivity of `F^* κ` read through `c`.

## Main results

* `TauCeti.SameStripLeaves.eval₂_mpullback_straighten_pos`: the straightened diffeomorphism pulls
  `κ` back to a form positive on both coordinate planes.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (ii).
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {σ : SmoothTwoForm I M} {κ : SmoothTwoForm I' X} {U K : Set M} {ρ : M → M}
  {c : PartialDiffeomorph (I.prod I) I' (M × M) X ∞}

/-- If `c` pulls `κ` back to the product form at `g p`, and `f` agrees with `c ∘ g` near `p`, then
`f` pulls `κ` back at `p` to the pullback of the product form along `g`. -/
private theorem eval₂_mfderiv_of_eventuallyEq_comp {f : M × M → X} {g : M × M → M × M} {p : M × M}
    (hfg : f =ᶠ[𝓝 p] c ∘ g) (hgp : g p ∈ c.source)
    (hg : MDifferentiableAt (I.prod I) (I.prod I) g p)
    (hcκ : ∀ v w, κ.eval₂ (c (g p)) (mfderiv (I.prod I) I' c (g p) v)
      (mfderiv (I.prod I) I' c (g p) w) = (σ.prod σ).eval₂ (g p) v w)
    (hf : ContMDiff (I.prod I) I' ∞ f) (v w : TangentSpace (I.prod I) p) :
    (SmoothForm.mpullback f hf κ).eval₂ p v w =
      (σ.prod σ).eval₂ (g p) (mfderiv (I.prod I) (I.prod I) g p v)
        (mfderiv (I.prod I) (I.prod I) g p w) := by
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback, hfg.mpullback_eq κ.val,
    mpullback_comp_at hg (c.mdifferentiableAt (by simp) hgp), mpullback_apply_pair,
    mpullback_apply_pair, ← SmoothBundleForm.eval₂_apply, hcκ]

namespace SameStripLeaves

variable {F : (M × M) ≃ₘ⟮I.prod I, I'⟯ X} (h : SameStripLeaves U c F.toPartialDiffeomorph)
  (hc : univ ×ˢ U ∪ U ×ˢ univ ⊆ c.source) (hU : IsOpen U)
  (hcκ : ∀ p ∈ univ ×ˢ U ∪ U ×ˢ univ, ∀ v w, κ.eval₂ (c p) (mfderiv (I.prod I) I' c p v)
    (mfderiv (I.prod I) I' c p w) = (σ.prod σ).eval₂ p v w)

include h hc hU

omit [IsManifold I ∞ M] [IsManifold I' ∞ X] in
/-- The transition map is differentiable at the points of the strips. -/
private theorem mdifferentiableAt_stripTransition {p : M × M}
    (hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ) :
    MDifferentiableAt (I.prod I) (I.prod I) (stripTransition U c F.toPartialDiffeomorph) p :=
  ((h.contMDiffOn_stripTransition hc (by simp)).contMDiffAt
    (((isOpen_univ.prod hU).union (hU.prod isOpen_univ)).mem_nhds hp)).mdifferentiableAt (by simp)

include hcκ

/-- On the strips, `F^* κ` is the pullback of the product form along the transition map. -/
private theorem eval₂_mpullback_eq_stripTransition {p : M × M}
    (hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ) (v w : TangentSpace (I.prod I) p) :
    (SmoothForm.mpullback F F.contMDiff κ).eval₂ p v w =
      (σ.prod σ).eval₂ (stripTransition U c F.toPartialDiffeomorph p)
        (mfderiv (I.prod I) (I.prod I) (stripTransition U c F.toPartialDiffeomorph) p v)
        (mfderiv (I.prod I) (I.prod I) (stripTransition U c F.toPartialDiffeomorph) p w) := by
  have hq := h.mapsTo_stripTransition hc hp
  refine eval₂_mfderiv_of_eventuallyEq_comp ?_ (hc hq)
    (h.mdifferentiableAt_stripTransition hc hU hp) (hcκ _ hq) _ v w
  filter_upwards [((isOpen_univ.prod hU).union (hU.prod isOpen_univ)).mem_nhds hp] with q hq
  rw [comp_apply, h.apply_stripTransition hc hq, Diffeomorph.coe_toPartialDiffeomorph]

/-- **The horizontal leaf maps preserve the orientation.** If `F^* κ` is positive on the first
coordinate plane at `(z, w)`, `w ∈ U`, then the first component of the transition map, restricted
to `M × {w}`, preserves the orientation of `σ` at `z`. -/
private theorem eval₂_mfderiv_stripTransition_pos_right {z w : M} (hw : w ∈ U)
    {v v' : TangentSpace I z}
    (hF : 0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ (z, w) (v, 0) (v', 0)) :
    0 < σ.eval₂ (stripTransition U c F.toPartialDiffeomorph (z, w)).1
      (mfderiv I I (fun z' ↦ (stripTransition U c F.toPartialDiffeomorph (z', w)).1) z v)
      (mfderiv I I (fun z' ↦ (stripTransition U c F.toPartialDiffeomorph (z', w)).1) z v') := by
  have hp : (z, w) ∈ univ ×ˢ U ∪ U ×ˢ univ := Or.inl ⟨mem_univ z, hw⟩
  have key := eval₂_prod_mfderiv_stripReparam_inl_of_mem_right (σ := σ) (ρ := id) hU hw
    (h.mdifferentiableAt_stripTransition hc hU hp) mdifferentiableAt_id v v'
  rw [stripReparam_id (h.preservesStripLeaves_stripTransition hc)] at key
  exact hF.trans_eq ((h.eval₂_mpullback_eq_stripTransition hc hU hcκ hp _ _).trans key)

/-- **The vertical leaf maps preserve the orientation**, the counterpart of
`eval₂_mfderiv_stripTransition_pos_right` on the vertical strip. -/
private theorem eval₂_mfderiv_stripTransition_pos_left {z w : M} (hz : z ∈ U)
    {b b' : TangentSpace I w}
    (hF : 0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ (z, w) (0, b) (0, b')) :
    0 < σ.eval₂ (stripTransition U c F.toPartialDiffeomorph (z, w)).2
      (mfderiv I I (fun w' ↦ (stripTransition U c F.toPartialDiffeomorph (z, w')).2) w b)
      (mfderiv I I (fun w' ↦ (stripTransition U c F.toPartialDiffeomorph (z, w')).2) w b') := by
  have hp : (z, w) ∈ univ ×ˢ U ∪ U ×ˢ univ := Or.inr ⟨hz, mem_univ w⟩
  have hleaf := h.preservesStripLeaves_stripTransition hc
  have key := eval₂_prod_mfderiv_stripReparam_inr_of_mem_left (σ := σ) (ρ := id) hleaf hU hz
    (h.mdifferentiableAt_stripTransition hc hU hp) mdifferentiableAt_id b b'
  rw [stripReparam_id hleaf] at key
  exact hF.trans_eq ((h.eval₂_mpullback_eq_stripTransition hc hU hcκ hp _ _).trans key)

variable (hK : IsClosed K) (hKU : K ⊆ U) (hρ : ContMDiff I I ∞ ρ) (hρK : ∀ x ∉ K, ρ x = x)
  (hρU : MapsTo ρ U U)

include hK hKU hρ hρK hρU

/-- On the strips, the straightened map pulls `κ` back to the pullback of the product form along
the strip reparametrization of the transition map. -/
private theorem eval₂_mpullback_straighten_of_mem {p : M × M}
    (hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ) (v w : TangentSpace (I.prod I) p) :
    (SmoothForm.mpullback _
      ((h.straighten hc (by simp) hU hK hKU hρ hρK hρU).trans F).contMDiff κ).eval₂ p v w =
      (σ.prod σ).eval₂ (stripReparam U ρ (stripTransition U c F.toPartialDiffeomorph) p)
        (mfderiv (I.prod I) (I.prod I)
          (stripReparam U ρ (stripTransition U c F.toPartialDiffeomorph)) p v)
        (mfderiv (I.prod I) (I.prod I)
          (stripReparam U ρ (stripTransition U c F.toPartialDiffeomorph)) p w) := by
  have hleaf := h.preservesStripLeaves_stripTransition hc
  have hS := ((isOpen_univ.prod hU).union (hU.prod isOpen_univ)).mem_nhds hp
  have hq := hleaf.stripReparam (ρ := ρ).mapsTo_strips hp
  refine eval₂_mfderiv_of_eventuallyEq_comp ?_ (hc hq) ?_ (hcκ _ hq) _ v w
  · filter_upwards [hS] with q hq
    rw [Diffeomorph.coe_trans, comp_apply, comp_apply,
      ← h.apply_straighten hc (by simp) hU hK hKU hρ hρK hρU hq,
      Diffeomorph.coe_toPartialDiffeomorph]
  · exact (((h.contMDiffOn_stripTransition hc (by simp)).stripReparam hleaf hU
      hρ.contMDiffOn hρU).contMDiffAt hS).mdifferentiableAt (by simp)

omit hcκ in
/-- Off the strips, the straightened map and `F` pull `κ` back to the same values, since they agree
nearby. -/
private theorem eval₂_mpullback_straighten_of_notMem {p : M × M}
    (hp : p ∉ univ ×ˢ U ∪ U ×ˢ univ) (v w : TangentSpace (I.prod I) p) :
    (SmoothForm.mpullback _
      ((h.straighten hc (by simp) hU hK hKU hρ hρK hρU).trans F).contMDiff κ).eval₂ p v w =
      (SmoothForm.mpullback F F.contMDiff κ).eval₂ p v w := by
  have hloc : (h.straighten hc (by simp) hU hK hKU hρ hρK hρU).trans F =ᶠ[𝓝 p] F := by
    filter_upwards [(hK.isOpen_compl.preimage continuous_fst).mem_nhds
        (fun hk ↦ hp (Or.inr ⟨hKU hk, mem_univ _⟩)),
      (hK.isOpen_compl.preimage continuous_snd).mem_nhds
        (fun hk ↦ hp (Or.inl ⟨mem_univ _, hKU hk⟩))] with q hq₁ hq₂
    exact congrArg F
      (h.straighten_of_apply_eq hc (by simp) hU hK hKU hρ hρK hρU (hρK _ hq₁) (hρK _ hq₂))
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback,
    SmoothForm.coe_mpullback, hloc.mpullback_eq κ.val]

/-- **The straightened diffeomorphism keeps both coordinate planes positive.** Let `σ` be a
two-form on a surface `M` taming an almost complex structure `J`, let `c` pull the two-form `κ` on
`X` back to `σ ⊕ σ` on the strips over the open set `U`, and let `F : M × M → X` be a diffeomorphism
with the same strip leaves as `c` whose pullback `F^* κ` is positive on both coordinate planes.
Suppose that on the strips the transition map `e = c⁻¹ ∘ F` is holomorphic in the parameter of the
leaves: `w ↦ (e (z, w)).1` is holomorphic on `U` for every `z`, and `z ↦ (e (z, w)).2` is
holomorphic on `U` for every `w`. Let `ρ` map `U` into itself, fix every point outside a closed
subset `K` of `U`, and have nonnegative Jacobian. Then the straightened map
`F ∘ straighten` pulls `κ` back to a form positive on both coordinate planes at every point. -/
theorem eval₂_mpullback_straighten_pos {J : SmoothAlmostComplexStructure I M} (hσ : σ.Tames J)
    (hE : Module.finrank ℝ E = 2)
    (hF₁ : ∀ (p : M × M) (v v' : TangentSpace I p.1), 0 < σ.eval₂ p.1 v v' →
      0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ p (v, 0) (v', 0))
    (hF₂ : ∀ (p : M × M) (b b' : TangentSpace I p.2), 0 < σ.eval₂ p.2 b b' →
      0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ p (0, b) (0, b'))
    (hφ : ∀ z, ∀ w ∈ U, IsPseudoholomorphicAt J J
      (fun w' ↦ (stripTransition U c F.toPartialDiffeomorph (z, w')).1) w)
    (hθ : ∀ w, ∀ z ∈ U, IsPseudoholomorphicAt J J
      (fun z' ↦ (stripTransition U c F.toPartialDiffeomorph (z', w)).2) z)
    (hρσ : ∀ (x : M) (b b' : TangentSpace I x), 0 < σ.eval₂ x b b' →
      0 ≤ σ.eval₂ (ρ x) (mfderiv I I ρ x b) (mfderiv I I ρ x b')) (p : M × M) :
    (∀ v v' : TangentSpace I p.1, 0 < σ.eval₂ p.1 v v' →
      0 < (SmoothForm.mpullback _
        ((h.straighten hc (by simp) hU hK hKU hρ hρK hρU).trans F).contMDiff κ).eval₂ p
          (v, 0) (v', 0)) ∧
    ∀ b b' : TangentSpace I p.2, 0 < σ.eval₂ p.2 b b' →
      0 < (SmoothForm.mpullback _
        ((h.straighten hc (by simp) hU hK hKU hρ hρK hρU).trans F).contMDiff κ).eval₂ p
          (0, b) (0, b') := by
  have hleaf := h.preservesStripLeaves_stripTransition hc
  have hρd (x : M) : MDifferentiableAt I I ρ x := hρ.mdifferentiableAt (by simp)
  by_cases hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ
  · have hpull := h.eval₂_mpullback_straighten_of_mem hc hU hcκ hK hKU hρ hρK hρU hp
    obtain ⟨z, w⟩ := p
    rcases hp with ⟨-, hw⟩ | ⟨hz, -⟩
    · refine (eval₂_prod_mfderiv_stripReparam_pos_of_mem_right hσ hE hU hw
        (h.mdifferentiableAt_stripTransition hc hU (Or.inl ⟨mem_univ z, hρU hw⟩)) (hρd w)
        (fun v v' hv ↦ h.eval₂_mfderiv_stripTransition_pos_right hc hU hcκ (hρU hw)
          (hF₁ (z, ρ w) v v' hv))
        (hφ z _ (hρU hw)).mfderiv_apply_commute (hρσ w)).imp
        (fun H v v' hv ↦ (H v v' hv).trans_eq (hpull _ _).symm)
        fun H b b' hb ↦ (H b b' hb).trans_eq (hpull _ _).symm
    · refine (eval₂_prod_mfderiv_stripReparam_pos_of_mem_left hσ hE hleaf hU hz
        (h.mdifferentiableAt_stripTransition hc hU (Or.inr ⟨hρU hz, mem_univ w⟩)) (hρd z)
        (hθ w _ (hρU hz)).mfderiv_apply_commute
        (fun b b' hb ↦ h.eval₂_mfderiv_stripTransition_pos_left hc hU hcκ (hρU hz)
          (hF₂ (ρ z, w) b b' hb)) (hρσ z)).imp
        (fun H v v' hv ↦ (H v v' hv).trans_eq (hpull _ _).symm)
        fun H b b' hb ↦ (H b b' hb).trans_eq (hpull _ _).symm
  · have hpull := h.eval₂_mpullback_straighten_of_notMem (κ := κ) hc hU hK hKU hρ hρK hρU hp
    exact ⟨fun v v' hv ↦ (hF₁ p v v' hv).trans_eq (hpull _ _).symm,
      fun b b' hb ↦ (hF₂ p b b' hb).trans_eq (hpull _ _).symm⟩

end SameStripLeaves

end TauCeti

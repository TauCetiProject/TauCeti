/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Moser.Path
public import TauCeti.Geometry.Symplectic.Manifold.Volume
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Moser's theorem for area forms on closed surfaces

On a surface, a symplectic form is an area form: a two-form that vanishes nowhere. Every two-form
on a surface is closed, since its exterior derivative is a three-form, and the two-forms are the
top-degree forms. This file proves Moser's theorem in this setting.

**The segment.** Two nondegenerate two-forms `σ₀`, `σ₁` on a surface with the same symplectic
orientation have values of the same sign on every tangent basis, so every form
`σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, on the segment between them is nondegenerate
(`TauCeti.SmoothTwoForm.isNondegenerate_add_smul_sub_of_volumeOrientation_eq`), and symplectic
(`TauCeti.SmoothTwoForm.isSymplectic_add_smul_sub_of_volumeOrientation_eq`). In higher dimensions
a convex combination of symplectic forms inducing the same orientation can be degenerate; this is
special to surfaces.

**Equal areas.** On a compact connected surface, a nondegenerate two-form has nonzero integral,
positive for its own symplectic orientation. So two nondegenerate two-forms with the same integral,
for any orientation of the surface, have the same symplectic orientation
(`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_of_integralTopForm_eq`). Their
difference is exact, because a top form on a compact connected manifold is exact exactly when its
integral vanishes (`TauCeti.sub_mem_exactForms_iff_integralTopForm_eq`). Moser's theorem along
the segment (`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`) then
gives **Moser's theorem for area forms**: two area forms with the same total area on a compact
connected surface are related by a diffeomorphism isotopic to the identity
(`TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_eq_of_integralTopForm_eq`, with the
isotopy in `exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq`).
Connectedness cannot be dropped: on two disjoint spheres of area `1` for `σ₀`, the form `σ₁`
equal to `-σ₀` on one sphere and to `3 σ₀` on the other has the same total integral `2`, but no
diffeomorphism pulls it back to `σ₀`, since the second sphere has area `3` for `σ₁`.

**The canonical primitive.** On a compact oriented Riemannian surface without boundary, the
primitive selector `S = d* ∘ G` of the top degree (`TauCeti.primitiveSelectorTop`) is a linear right
inverse of `d` on the exact two-forms, and it chooses the primitive `S (σ₁ - σ₀)` of the
difference. The Moser isotopy of the segment with this primitive
(`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph`) is then a definite function of `(σ₀, σ₁)`. It
pulls the forms of the segment back to `σ₀`
(`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_primitiveSelectorTop`), it is the
identity when `σ₁ = σ₀`
(`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_primitiveSelectorTop_self`), and it is the Moser
isotopy of every coexact primitive of `σ₁ - σ₀`
(`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph_eq_of_mem_coexactForms_top`). This is the
two-dimensional case of `TauCeti.Geometry.Symplectic.Manifold.Moser.Cohomologous`, whose primitive
selector is defined only in intermediate degrees and so needs dimension at least three.

## Main results

* `TauCeti.SmoothTwoForm.isNondegenerate_add_smul_sub_of_volumeOrientation_eq`: on a surface, the
  segment between two nondegenerate two-forms with the same symplectic orientation is
  nondegenerate.
* `TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_of_integralTopForm_eq`: on a compact
  connected surface, nondegenerate two-forms with the same integral have the same symplectic
  orientation.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_eq_of_integralTopForm_eq`: Moser's theorem
  for area forms with the same total area on a compact connected surface, with its isotopy form
  `exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq`.
* `TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_primitiveSelectorTop`: Moser's theorem
  along an exact segment on a surface, with the coexact primitive.

## References

* J. Moser, *On the volume elements on a manifold*, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

/-! ### The segment between two area forms -/

section Segment

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ₀ σ₁ : SmoothTwoForm I M}

/-- On a surface, two nondegenerate two-forms with the same symplectic orientation are positive
on the same tangent bases. -/
private theorem pos_apply_iff_of_volumeOrientation_eq (hn : finrank ℝ E = 2)
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate)
    (ho : h₁.volumeOrientation (n := 1) hn = h₀.volumeOrientation (n := 1) hn) {x : M}
    (b : Basis (Fin 2) ℝ (TangentSpace I x)) :
    0 < σ₀.val x b ↔ 0 < σ₁.val x b := by
  have e₀ := h₀.orientation_eq_orientationAt_volumeOrientation_iff (n := 1) hn b
  have e₁ := h₁.orientation_eq_orientationAt_volumeOrientation_iff (n := 1) hn b
  rw [ho] at e₁
  rw [volumeForm_one] at e₀ e₁
  exact e₀.symm.trans e₁

/-- **The segment between two area forms is nondegenerate.** On a surface, if `σ₀` and `σ₁` are
nondegenerate two-forms with the same symplectic orientation, then every form
`σ₀ + s (σ₁ - σ₀)` with `s ∈ [0, 1]` is nondegenerate. -/
theorem isNondegenerate_add_smul_sub_of_volumeOrientation_eq (hn : finrank ℝ E = 2)
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate)
    (ho : h₁.volumeOrientation (n := 1) hn = h₀.volumeOrientation (n := 1) hn) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (σ₀ + s • (σ₁ - σ₀)).IsNondegenerate := by
  rw [isNondegenerate_iff_volumeForm_apply_ne_zero (n := 1) hn]
  intro x
  rw [volumeForm_one]
  -- On a tangent basis `b`, the values of `σ₀` and `σ₁` are nonzero and of the same sign, so the
  -- value `(1 - s) σ₀(b) + s σ₁(b)` of the segment is nonzero.
  let b : Basis (Fin 2) ℝ (TangentSpace I x) := Module.finBasisOfFinrankEq ℝ E hn
  have hne (σ : SmoothTwoForm I M) (h : σ.IsNondegenerate) : σ.val x b ≠ 0 := by
    have h' := h.volumeForm_apply_ne_zero (n := 1) hn x
    rw [volumeForm_one] at h'
    exact ((σ.val x).map_basis_ne_zero_iff b).mpr h'
  have h₀b := hne σ₀ h₀
  have h₁b := hne σ₁ h₁
  have hsign := pos_apply_iff_of_volumeOrientation_eq hn h₀ h₁ ho b
  intro h
  have hb : (σ₀ + s • (σ₁ - σ₀)).val x b = 0 := by rw [h]; rfl
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, add_apply, smul_apply, sub_apply, smul_eq_mul] at hb
  -- The value `a + s (c - a)` lies between `a = σ₀(b)` and `c = σ₁(b)`.
  obtain ⟨hs₀, hs₁⟩ := hs
  rcases h₀b.lt_or_gt with hneg | hpos
  · have hneg₁ : σ₁.val x b < 0 :=
      h₁b.lt_or_gt.resolve_right fun hpos₁ ↦ hneg.not_gt (hsign.2 hpos₁)
    rcases le_total (σ₀.val x b) (σ₁.val x b) with hac | hca
    · nlinarith [mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 hac)]
    · nlinarith [mul_nonneg hs₀ (sub_nonneg.2 hca)]
  · have hpos₁ := hsign.1 hpos
    rcases le_total (σ₀.val x b) (σ₁.val x b) with hac | hca
    · nlinarith [mul_nonneg hs₀ (sub_nonneg.2 hac)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 hca)]

/-- **The segment between two area forms is symplectic.** On a surface, if `σ₀` and `σ₁` are
nondegenerate two-forms with the same symplectic orientation, then every form
`σ₀ + s (σ₁ - σ₀)` with `s ∈ [0, 1]` is symplectic: it is nondegenerate, and every two-form on a
surface is closed. -/
theorem isSymplectic_add_smul_sub_of_volumeOrientation_eq (hn : finrank ℝ E = 2)
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate)
    (ho : h₁.volumeOrientation (n := 1) hn = h₀.volumeOrientation (n := 1) hn) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (σ₀ + s • (σ₁ - σ₀)).IsSymplectic :=
  ⟨SmoothForm.mem_closedForms_iff_isClosed.1 (mem_closedForms_of_finrank_le I hn.le _),
    isNondegenerate_add_smul_sub_of_volumeOrientation_eq hn h₀ h₁ ho hs⟩

/-- **A nondegenerate two-form on a compact surface has positive area** for its symplectic
orientation. -/
private theorem IsNondegenerate.integralTopForm_volumeOrientation_pos [CompactSpace M] [Nonempty M]
    (hn : finrank ℝ E = 2) (h : σ₀.IsNondegenerate) :
    0 < integralTopForm (h.volumeOrientation (n := 1) hn) σ₀.val := by
  -- The symplectic orientation is the orientation of the volume form `σ₀¹ / 1! = σ₀`.
  rw [h.volumeOrientation_eq_ofTopForm (n := 1) hn]
  have : NeZero (2 * 1) := ⟨by norm_num⟩
  convert integralTopForm_ofTopForm_pos (k := 2 * 1) hn
    ((σ₀.volumeForm 1).isSmoothForm.of_le bot_le) (h.volumeForm_apply_ne_zero (n := 1) hn) using 2
  exact (congrArg Subtype.val (volumeForm_one σ₀)).symm

/-- **Area forms with equal areas induce the same orientation.** On a compact connected surface,
two nondegenerate two-forms with the same integral, for any orientation `o` of the surface, have
the same symplectic orientation. -/
theorem IsNondegenerate.volumeOrientation_eq_of_integralTopForm_eq [CompactSpace M]
    [PreconnectedSpace M] (hn : finrank ℝ E = 2) (h₀ : σ₀.IsNondegenerate)
    (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    h₁.volumeOrientation (n := 1) hn = h₀.volumeOrientation (n := 1) hn := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact Manifold.Orientation.ext fun x ↦ isEmptyElim x
  -- Both forms have positive area for their own orientations, and the orientations agree up to
  -- sign; the sign is fixed by the equality of the integrals for `o`.
  have p₀ := h₀.integralTopForm_volumeOrientation_pos hn
  have p₁ := h₁.integralTopForm_volumeOrientation_pos hn
  refine ((h₁.volumeOrientation (n := 1) hn).eq_or_eq_neg _).resolve_right fun hneg ↦ ?_
  have hneg' : h₀.volumeOrientation (n := 1) hn = -h₁.volumeOrientation (n := 1) hn := by
    rw [hneg, neg_neg]
  rw [hneg', integralTopForm_neg] at p₀
  rcases o.eq_or_eq_neg (h₁.volumeOrientation (n := 1) hn) with rfl | rfl
  · linarith
  · rw [integralTopForm_neg, integralTopForm_neg] at h
    linarith

/-- **The segment between two area forms with equal areas is symplectic.** On a compact connected
surface, if `σ₀` and `σ₁` are nondegenerate two-forms with the same integral for an orientation
`o`, then every form `σ₀ + s (σ₁ - σ₀)` with `s ∈ [0, 1]` is symplectic. -/
theorem isSymplectic_add_smul_sub_of_integralTopForm_eq [CompactSpace M] [PreconnectedSpace M]
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (σ₀ + s • (σ₁ - σ₀)).IsSymplectic := by
  have hn : finrank ℝ E = 2 := by simpa using o.card_eq.symm
  exact isSymplectic_add_smul_sub_of_volumeOrientation_eq hn h₀ h₁
    (h₀.volumeOrientation_eq_of_integralTopForm_eq hn h₁ o h) hs

end Segment

/-! ### Moser's theorem for area forms -/

section Moser

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {σ₀ σ₁ : SmoothTwoForm I M}

/-- **Moser's theorem for area forms.** Let `σ₀` and `σ₁` be nondegenerate two-forms on a compact
connected surface without boundary with the same integral for an orientation `o`. Then there is
an isotopy `ψ_t`, jointly smooth in `(t, x)`, with `ψ_0 = id` and
`ψ_t^* (σ₀ + c(t) • (σ₁ - σ₀)) = σ₀` for every `t`, where `c = Real.smoothTransition` runs from
`0` for `t ≤ 0` to `1` for `t ≥ 1`. -/
theorem exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq
    (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧
      ∀ t, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
          (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ := by
  -- The difference of two top forms with the same integral is exact.
  obtain ⟨β, hβ⟩ := (exactForms_succ I 1).le ((sub_mem_exactForms_iff_integralTopForm_eq o).2 h)
  obtain ⟨ψ, hψ, h0, -, hpull⟩ := exists_isotopy_mpullback_add_smoothTransition_smul_eq σ₀ σ₁ β
    (by rw [← hβ, mextDerivₗ_apply])
    fun s hs ↦ isSymplectic_add_smul_sub_of_integralTopForm_eq h₀ h₁ o h hs
  exact ⟨ψ, hψ, h0, hpull⟩

/-- **Moser's theorem for area forms, at time one.** Let `σ₀` and `σ₁` be nondegenerate two-forms
on a compact connected surface without boundary with the same integral for an orientation `o`.
Then there is a diffeomorphism `φ` of the surface with `φ^* σ₁ = σ₀`. -/
theorem exists_diffeomorph_mpullback_eq_of_integralTopForm_eq (h₀ : σ₀.IsNondegenerate)
    (h₁ : σ₁.IsNondegenerate) (o : Manifold.Orientation I M (Fin 2))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, SmoothForm.mpullback φ φ.contMDiff σ₁ = σ₀ := by
  obtain ⟨ψ, -, -, hψ⟩ :=
    exists_isotopy_mpullback_add_smoothTransition_smul_eq_of_integralTopForm_eq h₀ h₁ o h
  refine ⟨ψ 1, ?_⟩
  simpa [Real.smoothTransition.one] using hψ 1

end Moser

/-! ### The Moser isotopy with the coexact primitive -/

section PrimitiveSelector

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M]
  {m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hk : 1 + 1 + 0 = m)
  {σ₀ σ₁ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}
  (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)))

/-- **Moser's theorem along an exact segment on a surface, with the coexact primitive.** Let
`σ₁ - σ₀` be exact, and the segment `σ₀ + s (σ₁ - σ₀)` nondegenerate for `s ∈ [0, 1]`. Then the
Moser isotopy `ψ_t` of the segment with the primitive `S (σ₁ - σ₀)` pulls
`σ₀ + c(t) (σ₁ - σ₀)` back to `σ₀`, where `c = Real.smoothTransition`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelectorTop
    (hex : σ₁ - σ₀ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M 2) (t : ℝ) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ t)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ t).contMDiff
        (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ :=
  mpullback_segmentMoserDiffeomorph hσ
    (SmoothForm.mem_closedForms_iff_isClosed.1 (mem_closedForms_top o hk.ge σ₀))
    (by rw [← mextDerivₗ_apply, mextDerivₗ_primitiveSelectorTop_of_mem_exactForms o hk hex]) t

/-- **Moser's theorem for cohomologous forms on a surface, with the coexact primitive.** Let
`σ₁ - σ₀` be exact, and the segment `σ₀ + s (σ₁ - σ₀)` nondegenerate for `s ∈ [0, 1]`. Then the
time-one map of the Moser isotopy of the segment with the primitive `S (σ₁ - σ₀)` pulls `σ₁` back
to `σ₀`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelectorTop_one
    (hex : σ₁ - σ₀ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M 2) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ 1)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ 1).contMDiff
        σ₁ = σ₀ := by
  simpa using mpullback_segmentMoserDiffeomorph_primitiveSelectorTop o hk hσ hex 1

/-- **A coexact primitive gives the canonical Moser isotopy on a surface.** If `β` is a coexact
primitive of `σ₁ - σ₀`, then the Moser isotopy of the segment with the primitive `β` is the one
with the primitive `S (σ₁ - σ₀)`. -/
theorem segmentMoserDiffeomorph_eq_of_mem_coexactForms_top (hk' : 1 + (0 + 1) = m)
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1} (hβ : β ∈ coexactForms o hk')
    (hdβ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 1 β = σ₁ - σ₀) (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ t =
      segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o hk (σ₁ - σ₀)) hσ t := by
  rw [primitiveSelectorTop_eq_of_mem_coexactForms o hk hk' hβ hdβ]

variable {σ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}

/-- **The canonical Moser isotopy from an area form to itself is the identity.** For a form `σ`,
the Moser isotopy of the constant segment from `σ` to `σ` with the primitive `S (σ - σ) = S 0 = 0`
is the identity. -/
theorem segmentMoserDiffeomorph_primitiveSelectorTop_self
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ + s • (σ - σ))) (t : ℝ) :
    segmentMoserDiffeomorph σ σ (primitiveSelectorTop o hk (σ - σ)) hσ t =
      Diffeomorph.refl 𝓘(ℝ, CoordinateSpace n) M ∞ := by
  have h : primitiveSelectorTop o hk (σ - σ) = 0 := by rw [sub_self, map_zero]
  rw [h, segmentMoserDiffeomorph_zero_primitive]

end PrimitiveSelector

/-! ### Equal areas and the coexact primitive -/

section Area

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {σ₀ σ₁ : SmoothTwoForm 𝓘(ℝ, CoordinateSpace n) M}

/-- **Moser's theorem for area forms with the coexact primitive.** On a compact connected oriented
Riemannian surface without boundary, let `σ₀` and `σ₁` have the same integral, and the segment
`σ₀ + s (σ₁ - σ₀)` be nondegenerate for `s ∈ [0, 1]`; for nondegenerate `σ₀` and `σ₁` the latter
follows from the former (`TauCeti.SmoothTwoForm.isSymplectic_add_smul_sub_of_integralTopForm_eq`).
Then the time-one map of the Moser isotopy of the segment with the primitive `S (σ₁ - σ₀)` pulls
`σ₁` back to `σ₀`. -/
theorem mpullback_segmentMoserDiffeomorph_primitiveSelectorTop_one_of_integralTopForm_eq
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 2))
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)))
    (h : integralTopForm o σ₁.val = integralTopForm o σ₀.val) :
    SmoothForm.mpullback
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o rfl (σ₁ - σ₀)) hσ 1)
        (segmentMoserDiffeomorph σ₀ σ₁ (primitiveSelectorTop o rfl (σ₁ - σ₀)) hσ 1).contMDiff
        σ₁ = σ₀ :=
  mpullback_segmentMoserDiffeomorph_primitiveSelectorTop_one o rfl hσ
    ((sub_mem_exactForms_iff_integralTopForm_eq o).2 h)

end Area

end SmoothTwoForm

end TauCeti

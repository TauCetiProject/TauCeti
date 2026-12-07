/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Relative.Primitive
public import TauCeti.Geometry.Symplectic.Manifold.Moser.Isotopy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moser's theorem along an exact path

Let `σ₀` and `σ₁` be smooth two-forms on a compact boundaryless manifold `M` whose difference is
exact, `σ₁ - σ₀ = dβ` for a smooth one-form `β`, and such that every form
`σ_s = σ₀ + s (σ₁ - σ₀)` on the segment between them, `s ∈ [0, 1]`, is symplectic. Moser's
theorem gives a smooth isotopy `ψ_t` of `M`, starting at the identity, which pulls the forms of
the segment back to `σ₀`.

Moser's argument is run on a family of two-forms parametrized by the whole real line. The segment
is nondegenerate only for `s ∈ [0, 1]` in general, so it is traversed along the smooth step
`c = Real.smoothTransition`, which is `0` for `t ≤ 0`, `1` for `t ≥ 1` and takes every value of
`[0, 1]`. The family `σ_{c(t)}` (`TauCeti.SmoothForm.lineMapFamily`) is nondegenerate at every
time, and its velocity `c'(t) (σ₁ - σ₀) = d (c'(t) β)` is exact with the smooth family of
primitives `c'(t) β`. The flow of its Moser vector field from time `0` to time `t`
(`TauCeti.SmoothTwoForm.moserDiffeomorph`) is the **Moser isotopy of the segment**
`TauCeti.SmoothTwoForm.segmentMoserDiffeomorph σ₀ σ₁ β`, a definite function of `(σ₀, σ₁, β)`.
When `σ₀` is closed it satisfies `ψ_t^* σ_{c(t)} = σ₀` for every `t`
(`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph`), and it is the identity when `β = 0`.
So there is an isotopy with `ψ_t^* σ_{c(t)} = σ₀`
(`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`), and every form
`σ_s` with `s ∈ [0, 1]` is pulled back to `σ₀` by one of its maps
(`TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_add_smul_eq`). The Moser vector field vanishes
wherever the primitive does, so these maps fix every zero of `β`: when `β` vanishes near a set,
Moser's theorem along the path is relative to that set. If `σ₁ = σ₀` on an open set `U` without
first de Rham cohomology, then `β` is closed on `U`, and subtracting the differential of a cut-off
primitive (`TauCeti.exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero`) makes it
vanish near any closed `K ⊆ U` without changing `dβ`; so `σ₁` is pulled back to `σ₀` by a
diffeomorphism fixing every point near `K`
(`TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq`).

The primitive `β` is part of the data. Equal de Rham classes of `σ₀` and `σ₁` provide one; the
hypotheses here ask for it explicitly.

## Main definitions

* `TauCeti.SmoothTwoForm.segmentMoserDiffeomorph`: the Moser isotopy of the segment from `σ₀` to
  `σ₁` with the primitive `β` of `σ₁ - σ₀`.

## Main results

* `TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph`,
  `TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph_one`: it pulls the forms of the segment
  back to `σ₀`.
* `TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`: the Moser
  isotopy along the segment, traversed by the smooth step `Real.smoothTransition`.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_mpullback_add_smul_eq`: each form of the segment is
  diffeomorphic to `σ₀`, by a diffeomorphism fixing the zeros of `β`.
* `TauCeti.SmoothTwoForm.exists_diffeomorph_eventually_fix_mpullback_eq`: Moser's theorem along
  the path, relative to a closed subset of an open set without first cohomology on which
  `σ₁ = σ₀`.

## References

* J. Moser, *On the volume elements on a manifold*, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy).
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]

/-! ### The Moser isotopy of a segment -/

section Segment

variable {σ₀ σ₁ : SmoothTwoForm I M}

/-- The segment `σ₀ + c(t) (σ₁ - σ₀)`, with `c = Real.smoothTransition`, as a form on `ℝ × M`. -/
private abbrev segmentFamily (σ₀ σ₁ : SmoothTwoForm I M) :
    SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2 :=
  SmoothForm.lineMapFamily σ₀ σ₁ Real.smoothTransition.contDiff

/-- The primitives `c'(t) β` of the velocity of the segment, as a form on `ℝ × M`. -/
private abbrev segmentPrimitive (β : SmoothForm I M ℝ 1) :
    SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 :=
  SmoothForm.lineMapFamily 0 β (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The slices of the segment family are nondegenerate when the segment is, for `s ∈ [0, 1]`. -/
private theorem isNondegenerate_segmentFamily
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀))) (t : ℝ) :
    IsNondegenerate (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      (segmentFamily σ₀ σ₁)) := by
  rw [SmoothForm.mpullback_prodMk_lineMapFamily]
  exact hσ _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

variable (σ₀ σ₁) (β : SmoothForm I M ℝ 1)
  (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)))
include hσ

/-- **The Moser isotopy of a segment.** For two-forms `σ₀`, `σ₁` on a compact manifold without
boundary, nondegenerate along the segment `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, and a one-form `β`,
the Moser isotopy from time `0` to time `t` of the family `σ₀ + c(t) (σ₁ - σ₀)`, with
`c = Real.smoothTransition`, and the primitives `c'(t) β`. When `σ₀` is closed and
`σ₁ - σ₀ = dβ`, it pulls `σ₀ + c(t) (σ₁ - σ₀)` back to `σ₀`
(`TauCeti.SmoothTwoForm.mpullback_segmentMoserDiffeomorph`). -/
def segmentMoserDiffeomorph (t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  moserDiffeomorph (isNondegenerate_segmentFamily hσ) (segmentPrimitive β) 0 t

/-- The Moser isotopy of a segment is the Moser isotopy, from time `0`, of the family
`σ₀ + c(t) (σ₁ - σ₀)` with the primitives `c'(t) β`, where `c = Real.smoothTransition`. The
nondegeneracy of the slices is passed as `hσ'`. -/
theorem segmentMoserDiffeomorph_eq
    (hσ' : ∀ t, IsNondegenerate (SmoothForm.mpullback (Prod.mk t)
      (contMDiff_const.prodMk contMDiff_id)
      (SmoothForm.lineMapFamily σ₀ σ₁ Real.smoothTransition.contDiff)))
    (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ t =
      moserDiffeomorph hσ' (SmoothForm.lineMapFamily 0 β
        (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2) 0 t :=
  (rfl)

/-- The Moser isotopy of a segment depends smoothly on the time and the point. -/
theorem contMDiff_segmentMoserDiffeomorph :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ segmentMoserDiffeomorph σ₀ σ₁ β hσ p.1 p.2) :=
  (contMDiff_moserDiffeomorph _ _).comp
    ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)

/-- The Moser isotopy of a segment starts at the identity. -/
@[simp]
theorem segmentMoserDiffeomorph_zero :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ 0 = Diffeomorph.refl I M ∞ :=
  moserDiffeomorph_self _ _ 0

/-- The Moser isotopy of a segment fixes every zero of the primitive `β`. -/
theorem segmentMoserDiffeomorph_apply_eq_self_of_eq_zero {x : M} (hx : β.val x = 0) (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ β hσ t x = x :=
  moserDiffeomorph_apply_eq_self_of_forall_eq_zero _ _ (fun u ↦ by
    rw [SmoothForm.mpullback_prodMk_lineMapFamily, zero_add, sub_zero, Submodule.coe_smul,
      Pi.smul_apply, hx, smul_zero]) 0 t

/-- The Moser isotopy of a segment with the zero primitive is the identity. -/
@[simp]
theorem segmentMoserDiffeomorph_zero_primitive (t : ℝ) :
    segmentMoserDiffeomorph σ₀ σ₁ 0 hσ t = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun _ ↦ segmentMoserDiffeomorph_apply_eq_self_of_eq_zero σ₀ σ₁ 0 hσ (by simp) t

variable {σ₀ σ₁ β}

/-- **Moser's theorem along an exact segment.** Let `σ₀` be closed with `σ₁ - σ₀ = dβ`, and let the
segment `σ₀ + s (σ₁ - σ₀)` be nondegenerate for `s ∈ [0, 1]`. Then the Moser isotopy `ψ_t` of the
segment pulls `σ₀ + c(t) (σ₁ - σ₀)` back to `σ₀`, where `c = Real.smoothTransition`. -/
theorem mpullback_segmentMoserDiffeomorph (hσ₀ : σ₀.IsClosed)
    (hβ : (σ₁ - σ₀).val = mextDeriv β.val) (t : ℝ) :
    SmoothForm.mpullback (segmentMoserDiffeomorph σ₀ σ₁ β hσ t)
        (segmentMoserDiffeomorph σ₀ σ₁ β hσ t).contMDiff
        (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- The slices `σ₀ + c(u) (σ₁ - σ₀)` are closed, since `σ₀` is and `σ₁ - σ₀ = dβ` is exact.
  have hσ₁ : σ₁.IsClosed := hσ₀.of_mextDeriv_eq_sub hβ.symm
  have hcl (u : ℝ) : SmoothForm.IsClosed (SmoothForm.mpullback (Prod.mk u)
      (contMDiff_const.prodMk contMDiff_id) (segmentFamily σ₀ σ₁)) := by
    rw [SmoothForm.mpullback_prodMk_lineMapFamily]
    exact hσ₀.add ((hσ₁.sub hσ₀).smul _)
  -- The velocity `c'(u) (σ₁ - σ₀)` is the differential of the primitive `c'(u) β`.
  have hα (u : ℝ) : TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk u)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (segmentFamily σ₀ σ₁).val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
        (segmentPrimitive β)).val := by
    have h := congrArg Subtype.val
      (SmoothForm.mpullback_prodMk_timeDeriv_lineMapFamily σ₀ σ₁ hc u)
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_timeDeriv] at h
    rw [h, SmoothForm.mpullback_prodMk_lineMapFamily]
    simp [hβ]
  have h := mpullback_moserDiffeomorph (isNondegenerate_segmentFamily hσ) hcl hα 0 t
  rwa [SmoothForm.mpullback_prodMk_lineMapFamily, SmoothForm.mpullback_prodMk_lineMapFamily,
    Real.smoothTransition.zero, zero_smul, add_zero] at h

/-- **Moser's theorem along an exact segment, at time one.** Let `σ₀` be closed with
`σ₁ - σ₀ = dβ`, and let the segment `σ₀ + s (σ₁ - σ₀)` be nondegenerate for `s ∈ [0, 1]`. Then the
time-one map of the Moser isotopy of the segment pulls `σ₁` back to `σ₀`. -/
theorem mpullback_segmentMoserDiffeomorph_one (hσ₀ : σ₀.IsClosed)
    (hβ : (σ₁ - σ₀).val = mextDeriv β.val) :
    SmoothForm.mpullback (segmentMoserDiffeomorph σ₀ σ₁ β hσ 1)
        (segmentMoserDiffeomorph σ₀ σ₁ β hσ 1).contMDiff σ₁ = σ₀ := by
  have h := mpullback_segmentMoserDiffeomorph hσ hσ₀ hβ 1
  rwa [Real.smoothTransition.one, one_smul, add_sub_cancel] at h

end Segment

/-- **Moser's theorem along an exact path.** Let `σ₀` and `σ₁` be smooth two-forms on a compact
boundaryless manifold with `σ₁ - σ₀ = dβ`, such that every `σ₀ + s • (σ₁ - σ₀)` with `s ∈ [0, 1]`
is symplectic. Then there is an isotopy `ψ_t`, jointly smooth in `(t, x)`, with `ψ_0 = id` and
`ψ_t^* (σ₀ + c(t) • (σ₁ - σ₀)) = σ₀` for every `t`, where `c = Real.smoothTransition` runs from
`0` for `t ≤ 0` to `1` for `t ≥ 1`. Every `ψ_t` fixes every zero of `β`. -/
theorem exists_isotopy_mpullback_add_smoothTransition_smul_eq (σ₀ σ₁ : SmoothTwoForm I M)
    (β : SmoothForm I M ℝ 1) (hβ : (σ₁ - σ₀).val = mextDeriv β.val)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsSymplectic (σ₀ + s • (σ₁ - σ₀))) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ t x, β.val x = 0 → ψ t x = x) ∧
      ∀ t, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
          (σ₀ + Real.smoothTransition t • (σ₁ - σ₀)) = σ₀ := by
  -- The Moser isotopy of the segment with the primitive `β` is such an isotopy.
  have hnd : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerate (σ₀ + s • (σ₁ - σ₀)) :=
    fun s hs ↦ (hσ s hs).isNondegenerate
  have hσ₀ : σ₀.IsClosed := by
    simpa using (hσ 0 ⟨le_rfl, zero_le_one⟩).isClosed
  refine ⟨segmentMoserDiffeomorph σ₀ σ₁ β hnd, contMDiff_segmentMoserDiffeomorph σ₀ σ₁ β hnd,
    fun x ↦ ?_, fun t x hx ↦ segmentMoserDiffeomorph_apply_eq_self_of_eq_zero σ₀ σ₁ β hnd hx t,
    mpullback_segmentMoserDiffeomorph hnd hσ₀ hβ⟩
  rw [segmentMoserDiffeomorph_zero, Diffeomorph.coe_refl, id]

/-- **Moser's theorem along an exact path, pointwise.** Under the hypotheses of
`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_add_smoothTransition_smul_eq`, every form
`σ₀ + s • (σ₁ - σ₀)` with `s ∈ [0, 1]` is pulled back to `σ₀` by a diffeomorphism of `M`, one of
the maps of a smooth isotopy starting at the identity, which fixes every zero of `β`. -/
theorem exists_diffeomorph_mpullback_add_smul_eq (σ₀ σ₁ : SmoothTwoForm I M)
    (β : SmoothForm I M ℝ 1) (hβ : (σ₁ - σ₀).val = mextDeriv β.val)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsSymplectic (σ₀ + s • (σ₁ - σ₀))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ x, β.val x = 0 → φ x = x) ∧
      SmoothForm.mpullback φ φ.contMDiff (σ₀ + s • (σ₁ - σ₀)) = σ₀ := by
  obtain ⟨ψ, -, -, hfix, hψ⟩ := exists_isotopy_mpullback_add_smoothTransition_smul_eq σ₀ σ₁ β hβ hσ
  obtain ⟨t, -, rfl⟩ := Real.smoothTransition.surjOn_Icc hs
  exact ⟨ψ t, hfix t, hψ t⟩

/-- **Moser's theorem along an exact path, relative to a set.** Let `σ₀` and `σ₁` be smooth
two-forms on a compact boundaryless manifold with `σ₁ - σ₀ = dα`, such that every
`σ₀ + s • (σ₁ - σ₀)` with `s ∈ [0, 1]` is symplectic. Suppose that `σ₁ = σ₀` on an open set `U`
without first de Rham cohomology, and let `K ⊆ U` be closed. Then there is a diffeomorphism `φ` of
`M` which fixes every point near `K` and pulls `σ₁` back to `σ₀`. -/
theorem exists_diffeomorph_eventually_fix_mpullback_eq (σ₀ σ₁ : SmoothTwoForm I M)
    {α : SmoothForm I M ℝ 1} (hα : (σ₁ - σ₀).val = mextDeriv α.val)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsSymplectic (σ₀ + s • (σ₁ - σ₀))) {U : Opens M}
    (hU : Subsingleton (deRhamCohomology I U 1)) (hσU : ∀ x ∈ U, σ₁.val x = σ₀.val x)
    {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ᶠ x in 𝓝ˢ K, φ x = x) ∧ SmoothForm.mpullback φ φ.contMDiff σ₁ = σ₀ := by
  -- Since `dα = σ₁ - σ₀` vanishes on `U`, `α` is closed there, hence the differential of a
  -- function `μ` near `K`; the primitive `α - dμ` of `σ₁ - σ₀` vanishes near `K`.
  obtain ⟨μ, hμ⟩ := exists_eventuallyEq_mextDerivₗ_of_forall_mem_mextDeriv_eq_zero hU hK hKU
    (η := α) fun x hx ↦ by
      rw [← hα, Submodule.coe_sub, Pi.sub_apply, hσU x hx, sub_self]
  have hα' : (σ₁ - σ₀).val = mextDeriv (α - mextDerivₗ I 0 μ).val := by
    -- `d (α - dμ) = dα - d(dμ) = dα`
    rw [← mextDerivₗ_apply, map_sub]
    simpa using hα
  obtain ⟨φ, hfix, hφ⟩ := exists_diffeomorph_mpullback_add_smul_eq σ₀ σ₁ _ hα' hσ
    (s := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨φ, ?_, by simpa using hφ⟩
  filter_upwards [hμ] with x hx
  exact hfix x (by rw [Submodule.coe_sub, Pi.sub_apply, hx, sub_self])

end SmoothTwoForm

end TauCeti

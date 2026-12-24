/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.CompatiblePart
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Compatible variations with prescribed values along an embedded submanifold

Let `σ` be a two-form on `M` and `J` an almost complex structure compatible with it. The
infinitesimal variations of `J` through compatible structures are the sections `S` of `End(TM)`
which anticommute with `J` and are skew-adjoint for `σ`, that is, which take values in
`SymplecticForm.compatibleTangentSpace`.

This file shows that such a variation can be prescribed on one vector field along a submanifold:
if `f : N → M` is an embedding with closed image, and `u` and `w` are smooth vector fields along `f`
with `u` nowhere zero, there is a compatible variation `S` of `J` on all of `M` with
`S (f x) (u x) = w x` for all `x`
(`TauCeti.SmoothTwoForm.Compatible.exists_contMDiffSection_compatibleTangentSpace_apply_eq`).
There is no condition on `w`: on a single nonzero vector the compatible variations take every value.

**Proof.** The function `c = σ(J u, u)` does not vanish, because `σ` tames `J`. The compatible part
(`TauCeti.SmoothTwoForm.compatiblePart`) of the rank-one endomorphism `σ(J u, ·) z` sends `u` to
`(c z + σ(z, u) J u - σ(z, J u) u) / 4`, and this equation can be solved for `z` in terms of `w`.
Extend `σ(J u, ·) z` from the submanifold to a section of `End(TM)` and take its compatible part.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.2 (the variations of the almost complex structure in the transversality argument).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H M E₀ H₀ N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H₀ N]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

omit [I₀.Boundaryless] in
/-- The rank-one endomorphism `σ(J u, ·) z` whose compatible part sends `u` to a given vector `w`,
when `c = σ(J u, u)` is nonzero. -/
private theorem IsNondegenerate.compatiblePart_smulRight_flat_apply_eq (hσ : σ.IsNondegenerate)
    {x : M} {u : TangentSpace I x} (w : TangentSpace I x)
    (hc : σ.flat x (J.toEndomorphism x u) u ≠ 0) :
    σ.compatiblePart J x ((σ.flat x (J.toEndomorphism x u)).smulRight
      ((4 * (σ.flat x (J.toEndomorphism x u) u)⁻¹) • w +
        ((-2 * (σ.flat x (J.toEndomorphism x u) u)⁻¹ ^ 2 * σ.flat x w u) • J.toEndomorphism x u +
          (2 * (σ.flat x (J.toEndomorphism x u) u)⁻¹ ^ 2 *
            σ.flat x w (J.toEndomorphism x u)) • u))) u = w := by
  have h1 : σ.flat x (J.toEndomorphism x u) (J.toEndomorphism x u) = 0 := by
    linarith [σ.flat_apply_swap x (J.toEndomorphism x u) (J.toEndomorphism x u)]
  have h2 : σ.flat x u u = 0 := by linarith [σ.flat_apply_swap x u u]
  have h3 : σ.flat x u (J.toEndomorphism x u) = -σ.flat x (J.toEndomorphism x u) u :=
    σ.flat_apply_swap _ _ _
  rw [hσ.compatiblePart_smulRight_flat_apply]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, h3]
  match_scalars <;> field_simp <;> ring

/-- **Compatible variations with prescribed values along a submanifold.** Let `J` be compatible with
`σ`, let `f : N → M` be a smooth embedding with closed image, and let `u` and `w` be smooth vector
fields along `f` with `u` nowhere zero. Then there is a smooth section `S` of the endomorphisms of
`TM` anticommuting with `J` and skew-adjoint for `σ` which sends `u x` to `w x` at every `f x`. -/
theorem Compatible.exists_contMDiffSection_compatibleTangentSpace_apply_eq
    [T2Space M] [SigmaCompactSpace M] (h₀ : σ.Compatible J) {f : N → M}
    (hf : Topology.IsEmbedding f) (himm : ∀ x, Manifold.IsImmersionAt I₀ I ∞ f x)
    (hcl : IsClosed (range f)) {u w : ∀ x, TangentSpace I (f x)}
    (hu : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (u x))
    (hw : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (w x)) (hu0 : ∀ x, u x ≠ 0) :
    ∃ S : Cₛ^∞⟮I; E →L[ℝ] E, fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y⟯,
      (∀ y, (S y).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
        (J.almostComplexStructureAt y)) ∧ ∀ x, S (f x) (u x) = w x := by
  have hσ := h₀.isNondegenerate
  have hfs : ContMDiff I₀ I ∞ f := fun x ↦ (contMDiffAt_totalSpace_iff.1 (hu x)).1
  have hJu : ContMDiff I₀ I.tangent ∞ fun x ↦
      TotalSpace.mk' E (f x) (J.toEndomorphism (f x) (u x)) := fun x ↦
    ((J.toEndomorphism.contMDiff.comp hfs) x).clm_bundle_apply (hu x)
  have hσs {v v' : ∀ x, TangentSpace I (f x)}
      (hv : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (v x))
      (hv' : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (v' x)) :
      ContMDiff I₀ 𝓘(ℝ) ∞ fun x ↦ σ.flat (f x) (v x) (v' x) := fun x ↦ by
    simpa [flat_apply] using (contMDiffAt_totalSpace_iff.1 (σ.contMDiffAt_eval₂ (hv x) (hv' x))).2
  -- The function `c = σ(J u, u)` does not vanish.
  set c : N → ℝ := fun x ↦ σ.flat (f x) (J.toEndomorphism (f x) (u x)) (u x)
  have hc : ContMDiff I₀ 𝓘(ℝ) ∞ c := hσs hJu hu
  have hc0 (x : N) : c x ≠ 0 := by
    have h := (hσ.compatible_iff.mp h₀ (f x)).tames (u x) (hu0 x)
    simp only [IsNondegenerate.symplecticFormAt_apply, ← flat_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
    rw [σ.flat_apply_swap] at h
    exact (neg_pos.1 h).ne
  have hci : ContMDiff I₀ 𝓘(ℝ) ∞ fun x ↦ (c x)⁻¹ := fun x ↦ (hc x).inv₀ (hc0 x)
  -- The rank-one endomorphism `σ(J u, ·) z` whose compatible part sends `u` to `w`.
  let z (x : N) : TangentSpace I (f x) := (4 * (c x)⁻¹) • w x +
    ((-2 * (c x)⁻¹ ^ 2 * σ.flat (f x) (w x) (u x)) • J.toEndomorphism (f x) (u x) +
      (2 * (c x)⁻¹ ^ 2 * σ.flat (f x) (w x) (J.toEndomorphism (f x) (u x))) • u x)
  have hz : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (z x) := by
    have h₁ : ContMDiff I₀ I.tangent ∞ fun x ↦
        TotalSpace.mk' E (f x) ((4 * (c x)⁻¹) • w x) :=
      (contMDiff_const.mul hci).smul_totalSpace hw
    have h₂ : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x)
        ((-2 * (c x)⁻¹ ^ 2 * σ.flat (f x) (w x) (u x)) • J.toEndomorphism (f x) (u x)) :=
      ((contMDiff_const.mul (hci.pow 2)).mul (hσs hw hu)).smul_totalSpace
        hJu
    have h₃ : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x)
        ((2 * (c x)⁻¹ ^ 2 * σ.flat (f x) (w x) (J.toEndomorphism (f x) (u x))) • u x) :=
      ((contMDiff_const.mul (hci.pow 2)).mul (hσs hw hJu)).smul_totalSpace hu
    exact h₁.add_sectionAlong (h₂.add_sectionAlong h₃)
  have hT : ContMDiff I₀ (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (f x)
        ((σ.flat (f x) (J.toEndomorphism (f x) (u x))).smulRight (z x)) := fun x ↦
    (((σ.contMDiff_flat.comp hfs) x).clm_bundle_apply (hJu x)).clm_bundle_smulRight (hz x)
  obtain ⟨T, hTf, -⟩ := hf.exists_contMDiffSection_extension (K := univ) (n := ⊤)
    (fun x _ ↦ himm x) (by rwa [image_univ]) isOpen_univ (subset_univ _) _ hT
  refine ⟨⟨fun y ↦ σ.compatiblePart J y (T y), (hσ.contMDiff_compatiblePart J).comp T.contMDiff⟩,
    fun y ↦ hσ.compatiblePart_mem_compatibleTangentSpace (hσ.compatible_iff.mp h₀ y).invariant _,
    fun x ↦ ?_⟩
  -- The value of the section constructed above; the goal differs from it only by `coeFn_mk`.
  change σ.compatiblePart J (f x) (T (f x)) (u x) = w x
  rw [hTf x (mem_univ x)]
  exact hσ.compatiblePart_smulRight_flat_apply_eq (w x) (hc0 x)

end SmoothTwoForm

end TauCeti

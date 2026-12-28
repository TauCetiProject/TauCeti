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

If `u` may have zeros, the same holds with `S (f x) (u x) = c(x)² w x`, for the function
`c = σ(J u, u)`, and with `S (f x) = 0` at the zeros of `u`
(`TauCeti.SmoothTwoForm.Compatible.`
`exists_contMDiffSection_compatibleTangentSpace_apply_eq_sq_smul`).

**Proof.** The compatible part (`TauCeti.SmoothTwoForm.compatiblePart`) of the rank-one endomorphism
`σ(J u, ·) z` sends `u` to `(c z + σ(z, u) J u - σ(z, J u) u) / 4`, and
`z = 4 c w - 2 σ(w, u) J u + 2 σ(w, J u) u` makes this `c² w`. Extend `σ(J u, ·) z` from the
submanifold to a section of `End(TM)` and take its compatible part. Where `u ≠ 0`, the function `c`
is negative, because `σ` tames `J`
(`TauCeti.SmoothTwoForm.Compatible.flat_toEndomorphism_apply_neg`), so `w` can be divided by `c²`.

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
/-- The rank-one endomorphism `σ(J u, ·) z` whose compatible part sends `u` to `c² w`, for
`c = σ(J u, u)`. -/
private theorem IsNondegenerate.compatiblePart_smulRight_flat_apply_eq (hσ : σ.IsNondegenerate)
    {x : M} (u w : TangentSpace I x) :
    σ.compatiblePart J x ((σ.flat x (J.toEndomorphism x u)).smulRight
      ((4 * σ.flat x (J.toEndomorphism x u) u) • w +
        ((-2 * σ.flat x w u) • J.toEndomorphism x u +
          (2 * σ.flat x w (J.toEndomorphism x u)) • u))) u =
      σ.flat x (J.toEndomorphism x u) u ^ 2 • w := by
  have h1 : σ.flat x (J.toEndomorphism x u) (J.toEndomorphism x u) = 0 := by
    rw [flat_apply, SmoothBundleForm.eval₂_self]
  have h2 : σ.flat x u u = 0 := by rw [flat_apply, SmoothBundleForm.eval₂_self]
  have h3 : σ.flat x u (J.toEndomorphism x u) = -σ.flat x (J.toEndomorphism x u) u :=
    σ.flat_apply_swap _ _ _
  rw [hσ.compatiblePart_smulRight_flat_apply]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, h3]
  match_scalars <;> ring

/-- **Compatible variations with values prescribed up to a factor.** Let `J` be compatible with
`σ`, let `f : N → M` be a smooth embedding with closed image, and let `u` and `w` be smooth vector
fields along `f`, where `u` may have zeros. Then there is a smooth section `S` of the endomorphisms
of `TM` anticommuting with `J` and skew-adjoint for `σ` which sends `u x` to `c(x)² w x` at every
`f x`, where `c = σ(J u, u)`, and which vanishes at `f x` when `u x = 0`. The function `c` vanishes
only at the zeros of `u`, since `σ` tames `J`. -/
theorem Compatible.exists_contMDiffSection_compatibleTangentSpace_apply_eq_sq_smul
    [T2Space M] [SigmaCompactSpace M] (h₀ : σ.Compatible J) {f : N → M}
    (hf : Topology.IsEmbedding f) (himm : ∀ x, Manifold.IsImmersionAt I₀ I ∞ f x)
    (hcl : IsClosed (range f)) {u w : ∀ x, TangentSpace I (f x)}
    (hu : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (u x))
    (hw : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (w x)) :
    ∃ S : Cₛ^∞⟮I; E →L[ℝ] E, fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y⟯,
      (∀ y, (S y).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
        (J.almostComplexStructureAt y)) ∧
      (∀ x, S (f x) (u x) = σ.flat (f x) (J.toEndomorphism (f x) (u x)) (u x) ^ 2 • w x) ∧
      ∀ x, u x = 0 → S (f x) = 0 := by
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
  -- The rank-one endomorphism `σ(J u, ·) z` whose compatible part sends `u` to `c² w`.
  let z (x : N) : TangentSpace I (f x) :=
    (4 * σ.flat (f x) (J.toEndomorphism (f x) (u x)) (u x)) • w x +
      ((-2 * σ.flat (f x) (w x) (u x)) • J.toEndomorphism (f x) (u x) +
        (2 * σ.flat (f x) (w x) (J.toEndomorphism (f x) (u x))) • u x)
  have hz : ContMDiff I₀ I.tangent ∞ fun x ↦ TotalSpace.mk' E (f x) (z x) :=
    ((contMDiff_const.mul (hσs hJu hu)).smul_totalSpace hw).add_sectionAlong
      (((contMDiff_const.mul (hσs hw hu)).smul_totalSpace hJu).add_sectionAlong
        ((contMDiff_const.mul (hσs hw hJu)).smul_totalSpace hu))
  have hT : ContMDiff I₀ (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (f x)
        ((σ.flat (f x) (J.toEndomorphism (f x) (u x))).smulRight (z x)) := fun x ↦
    (((σ.contMDiff_flat.comp hfs) x).clm_bundle_apply (hJu x)).clm_bundle_smulRight (hz x)
  obtain ⟨T, hTf, -⟩ := hf.exists_contMDiffSection_extension (K := univ) (n := ⊤)
    (fun x _ ↦ himm x) (by rwa [image_univ]) isOpen_univ (subset_univ _) _ hT
  refine ⟨⟨fun y ↦ σ.compatiblePart J y (T y), (hσ.contMDiff_compatiblePart J).comp T.contMDiff⟩,
    fun y ↦ hσ.compatiblePart_mem_compatibleTangentSpace (hσ.compatible_iff.mp h₀ y).invariant _,
    fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ContMDiffSection.coeFn_mk, hTf x (mem_univ x)]
    exact hσ.compatiblePart_smulRight_flat_apply_eq (u x) (w x)
  · have h0 : (σ.flat (f x) (J.toEndomorphism (f x) (u x))).smulRight (z x) = 0 := by
      rw [hx, map_zero, map_zero]
      ext v
      simp
    rw [ContMDiffSection.coeFn_mk, hTf x (mem_univ x), h0, compatiblePart_zero]

omit [FiniteDimensional ℝ E] in
/-- If `J` is compatible with `σ`, then `σ(J u, u)` is negative for `u ≠ 0`. -/
theorem Compatible.flat_toEndomorphism_apply_neg (h₀ : σ.Compatible J) {x : M}
    {u : TangentSpace I x} (hu : u ≠ 0) : σ.flat x (J.toEndomorphism x u) u < 0 := by
  have hσ := h₀.isNondegenerate
  have h := (hσ.compatible_iff.mp h₀ x).tames u hu
  simp only [IsNondegenerate.symplecticFormAt_apply, ← flat_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  rw [σ.flat_apply_swap] at h
  exact neg_pos.1 h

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
  have hfs : ContMDiff I₀ I ∞ f := fun x ↦ (contMDiffAt_totalSpace_iff.1 (hu x)).1
  have hc0 (x : N) := (h₀.flat_toEndomorphism_apply_neg (hu0 x)).ne
  have hc : ContMDiff I₀ 𝓘(ℝ) ∞ fun x ↦
      σ.flat (f x) (J.toEndomorphism (f x) (u x)) (u x) := fun x ↦ by
    simpa [flat_apply] using (contMDiffAt_totalSpace_iff.1 (σ.contMDiffAt_eval₂
      (((J.toEndomorphism.contMDiff.comp hfs) x).clm_bundle_apply (hu x)) (hu x))).2
  -- Divide `w` by the square of the nowhere vanishing function `σ(J u, u)`.
  obtain ⟨S, hS, hSu, -⟩ :=
    h₀.exists_contMDiffSection_compatibleTangentSpace_apply_eq_sq_smul hf himm hcl hu
      (w := fun x ↦ (σ.flat (f x) (J.toEndomorphism (f x) (u x)) (u x) ^ 2)⁻¹ • w x)
      (ContMDiff.smul_totalSpace (fun x ↦ ((hc.pow 2) x).inv₀ (pow_ne_zero 2 (hc0 x))) hw)
  exact ⟨S, hS, fun x ↦ by rw [hSu, smul_inv_smul₀ (pow_ne_zero 2 (hc0 x))]⟩

end SmoothTwoForm

end TauCeti

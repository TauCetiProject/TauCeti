/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph

/-!
# Pullback of stable Hamiltonian structures

Let `f : M → N` be a smooth map whose differentials are bijective, for instance a local
diffeomorphism. It pulls a stable Hamiltonian structure `(α, τ)` on `N` back to the stable
Hamiltonian structure `(f^* α, f^* τ)` on `M`
(`TauCeti.SmoothForm.IsStableHamiltonian.mpullback`). If `f` is also surjective the converse holds
(`TauCeti.SmoothForm.isStableHamiltonian_mpullback_iff`), so being a stable Hamiltonian structure
can be tested on a cover. This is how structures on a quotient of `M` by a properly discontinuous
action, such as a mapping torus, are recognized from their lifts to `M`.

The differential of `f` carries the characteristic vector field of the pulled-back pair to that of
`(α, τ)` (`TauCeti.SmoothForm.mfderiv_characteristicVectorField_mpullback`). Here `f` need only have
a surjective differential at the point considered, and `α_{f x}` need only be contact for `τ_{f x}`.
For a contact form `α` and `τ = dα`, these are the statements about Reeb fields in
`TauCeti.Geometry.Contact.Pullback`.

No dimension is assumed finite.

## Main results

* `TauCeti.SmoothForm.isContact_mpullback_iff`: where `df_x` is bijective, `(f^* α)_x` is contact
  for `(f^* τ)_x` exactly when `α_{f x}` is contact for `τ_{f x}`.
* `TauCeti.SmoothForm.IsStableHamiltonian.mpullback`,
  `TauCeti.SmoothForm.isStableHamiltonian_mpullback_iff`: stable Hamiltonian structures pull back
  along maps with bijective differentials, and are detected by surjective ones.
* `IsLocalDiffeomorph.isStableHamiltonian_mpullback_iff`: the same for a surjective local
  diffeomorphism.
* `TauCeti.SmoothForm.mfderiv_characteristicVectorField_mpullback`: the differential intertwines
  the characteristic vector fields.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1
  (stable Hamiltonian structures).
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothForm

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {α : SmoothForm J N ℝ 1} {τ : SmoothForm J N ℝ 2} {f : M → N}

/-- The bilinear form of `f^* τ` at `x` is that of `τ` at `f x`, composed with `df_x`. -/
private theorem bilinFormAt_mpullback (hf : ContMDiff I J ∞ f) (τ : SmoothForm J N ℝ 2) (x : M) :
    (mpullback f hf τ).bilinFormAt x = (τ.bilinFormAt (f x)).compl₁₂
      (mfderiv I J f x).toLinearMap (mfderiv I J f x).toLinearMap :=
  LinearMap.ext₂ fun v w ↦ by
    rw [bilinFormAt_apply, eval₂_mpullback]
    exact (bilinFormAt_apply τ (f x) _ _).symm

/-- **The pointwise condition is invariant under pullback.** If `f` is smooth and `df_x` is
bijective, the covector `(f^* α)_x` is contact for `(f^* τ)_x` exactly when `α_{f x}` is contact
for `τ_{f x}`. -/
theorem isContact_mpullback_iff (hf : ContMDiff I J ∞ f) {x : M}
    (hdf : Bijective (mfderiv I J f x)) :
    Module.Dual.IsContact (degreeOneEquiv (mpullback f hf α) x : TangentSpace I x →ₗ[ℝ] ℝ)
        ((mpullback f hf τ).bilinFormAt x) ↔
      Module.Dual.IsContact (degreeOneEquiv α (f x) : TangentSpace J (f x) →ₗ[ℝ] ℝ)
        (τ.bilinFormAt (f x)) := by
  rw [degreeOneEquiv_mpullback, bilinFormAt_mpullback]
  exact Module.Dual.isContact_comp_linearEquiv_compl₁₂_iff
    (.ofBijective (mfderiv I J f x).toLinearMap hdf)

/-- **Naturality of the characteristic vector field.** If `f` is smooth, `df_x` is surjective and
`α_{f x}` is contact for `τ_{f x}`, then `df_x` carries the characteristic vector of
`(f^* α, f^* τ)` at `x` to that of `(α, τ)` at `f x`. -/
theorem mfderiv_characteristicVectorField_mpullback (hf : ContMDiff I J ∞ f) {x : M}
    (hdf : Surjective (mfderiv I J f x))
    (hc : Module.Dual.IsContact (degreeOneEquiv α (f x) : TangentSpace J (f x) →ₗ[ℝ] ℝ)
      (τ.bilinFormAt (f x))) :
    mfderiv I J f x ((mpullback f hf α).characteristicVectorField (mpullback f hf τ) x) =
      α.characteristicVectorField τ (f x) := by
  rw [characteristicVectorField_def, characteristicVectorField_def, degreeOneEquiv_mpullback,
    bilinFormAt_mpullback]
  exact hc.apply_reebVector_comp_compl₁₂ (L := (mfderiv I J f x).toLinearMap) hdf

/-- Where `df_x` is surjective, an inclusion of kernels between two two-forms at `f x` is the same
as the inclusion between the kernels of their pullbacks at `x`: these are the preimages under
`df_x`. -/
private theorem ker_bilinFormAt_mpullback_le_iff (hf : ContMDiff I J ∞ f) {x : M}
    (hdf : Surjective (mfderiv I J f x)) {τ τ' : SmoothForm J N ℝ 2} :
    LinearMap.ker ((mpullback f hf τ).bilinFormAt x) ≤
        LinearMap.ker ((mpullback f hf τ').bilinFormAt x) ↔
      LinearMap.ker (τ.bilinFormAt (f x)) ≤ LinearMap.ker (τ'.bilinFormAt (f x)) := by
  have hker (τ : SmoothForm J N ℝ 2) : LinearMap.ker ((mpullback f hf τ).bilinFormAt x) =
      (LinearMap.ker (τ.bilinFormAt (f x))).comap (mfderiv I J f x).toLinearMap := by
    ext v
    simp only [bilinFormAt_mpullback, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.ext_iff,
      LinearMap.compl₁₂_apply, LinearMap.zero_apply]
    exact ⟨fun h u ↦ by obtain ⟨w, rfl⟩ := hdf u; exact h w, fun h w ↦ h _⟩
  rw [hker, hker]
  exact Submodule.comap_le_comap_iff_of_surjective hdf

/-- **Stable Hamiltonian structures pull back** along smooth maps with bijective differentials. -/
theorem IsStableHamiltonian.mpullback (h : α.IsStableHamiltonian τ) (hf : ContMDiff I J ∞ f)
    (hdf : ∀ x, Bijective (mfderiv I J f x)) :
    (mpullback f hf α).IsStableHamiltonian (mpullback f hf τ) := by
  refine ⟨h.isClosed.mpullback f hf, fun x ↦ (isContact_mpullback_iff hf (hdf x)).2
    (h.isContact _), fun x ↦ ?_⟩
  rw [mextDerivₗ_mpullback]
  exact (ker_bilinFormAt_mpullback_le_iff hf (hdf x).2).2 (h.ker_le_ker (f x))

/-- **Stable Hamiltonian structures are detected on a cover.** Along a surjective smooth map with
bijective differentials, `(f^* α, f^* τ)` is a stable Hamiltonian structure exactly when `(α, τ)`
is. -/
theorem isStableHamiltonian_mpullback_iff (hf : ContMDiff I J ∞ f)
    (hdf : ∀ x, Bijective (mfderiv I J f x)) (hsurj : Surjective f) :
    (mpullback f hf α).IsStableHamiltonian (mpullback f hf τ) ↔ α.IsStableHamiltonian τ := by
  refine ⟨fun h ↦ ⟨(isClosed_mpullback_iff_of_surjective hf hsurj fun x ↦ (hdf x).2).1 h.isClosed,
    hsurj.forall.2 fun x ↦ (isContact_mpullback_iff hf (hdf x)).1 (h.isContact x),
    hsurj.forall.2 fun x ↦ ?_⟩, fun h ↦ h.mpullback hf hdf⟩
  have hker := h.ker_le_ker x
  rw [mextDerivₗ_mpullback] at hker
  exact (ker_bilinFormAt_mpullback_le_iff hf (hdf x).2).1 hker

end SmoothForm

end TauCeti

open TauCeti in
/-- Along a surjective local diffeomorphism `f`, the pair `(f^* α, f^* τ)` is a stable Hamiltonian
structure exactly when `(α, τ)` is. -/
theorem IsLocalDiffeomorph.isStableHamiltonian_mpullback_iff {E H M F H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (hsurj : Surjective f) {α : SmoothForm J N ℝ 1} {τ : SmoothForm J N ℝ 2} :
    (SmoothForm.mpullback f hf.contMDiff α).IsStableHamiltonian
        (SmoothForm.mpullback f hf.contMDiff τ) ↔ α.IsStableHamiltonian τ :=
  SmoothForm.isStableHamiltonian_mpullback_iff hf.contMDiff
    (fun x ↦ (hf.isInvertible_mfderiv (by simp) x).bijective) hsurj

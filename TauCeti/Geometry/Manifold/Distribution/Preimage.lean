/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator

/-!
# Preimages of distributions under transverse maps

Let `D` be a `C^n` distribution of rank `k` on a manifold `M` of dimension `k + r`, and let
`f : M' → M` be a `C^(n+1)` map which is transverse to `D`: at every point `y`, the image of the
differential `df_y` and the subspace `D (f y)` together span `T_(f y) M`. Then the preimages
`(df_y)⁻¹ (D (f y))` form a `C^n` distribution of rank `dim M' - r` on `M'`
(`TauCeti.IsContMDiffDistribution.comap_mfderiv_of_sup_eq_top`).

Near a point, `D` is the common kernel of `r` independent `C^n` covector fields `α₁, …, α_r`
(`TauCeti.IsContMDiffDistribution.exists_local_annihilating_coframe`). The preimage of `D` is
then the kernel of the bundle map `v ↦ (α_j (f y) (df_y v))_j` from `TM'` to the trivial bundle
with fibre `𝕜ʳ`. Its components are the pulled-back covector fields `f^* α_j`, which are `C^n`
(`TauCeti.CotangentBundle.contMDiffAt_mk_comp_mfderiv`), and transversality makes it surjective,
so its kernels have `C^n` local frames (`TauCeti.exists_isSubbundleFrameOn_ker_of_surjective`).

Transversality is needed. Take the horizontal line field `span ∂ₓ` on `ℝ²`, of rank one and
codimension `r = 1`. Its preimage under the zero map `ℝ → ℝ²` is the whole tangent line, of rank
one rather than `1 - r = 0`; its preimage under `t ↦ (t, t²)` is the whole tangent line at `t = 0`
and zero elsewhere, so it does not have constant rank.

This is how distributions are pulled back to fibre products, for instance an Ehresmann
connection along a change of base.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 10.34
  (kernels of constant-rank bundle maps) and Chapter 19 (distributions).
-/

public section

open Bundle Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω} {k r : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {f : M' → M}

/-- Covectors `α_j` at `f y` whose common kernel is `D (f y)` pull back along `df_y` to covectors
whose common kernel is the preimage of `D (f y)`. -/
private theorem ker_pi_comp_mfderiv {y : M'} {α : Fin r → TangentSpace I (f y) →L[𝕜] 𝕜}
    (hα : ∀ v, v ∈ D (f y) ↔ ∀ j, α j v = 0) :
    (ContinuousLinearMap.pi fun j ↦ (α j).comp (mfderiv I' I f y)).ker =
      (D (f y)).comap (mfderiv I' I f y).toLinearMap := by
  ext v
  simp [hα, funext_iff]

/-- If `D (f y)` has codimension `r` and is the common kernel of covectors `α_j`, `j < r`, at
`f y`, and the image of `df_y` spans `T_(f y) M` together with `D (f y)`, then the covectors
pulled back along `df_y` are jointly surjective onto `𝕜ʳ`. -/
private theorem surjective_pi_comp_mfderiv [FiniteDimensional 𝕜 E] {y : M'}
    {α : Fin r → TangentSpace I (f y) →L[𝕜] 𝕜}
    (hr : finrank 𝕜 (D (f y)) + r = finrank 𝕜 E) (hα : ∀ v, v ∈ D (f y) ↔ ∀ j, α j v = 0)
    (htr : (mfderiv I' I f y).range ⊔ D (f y) = ⊤) :
    Surjective (ContinuousLinearMap.pi fun j ↦ (α j).comp (mfderiv I' I f y)) := by
  have : FiniteDimensional 𝕜 (TangentSpace I (f y)) := inferInstanceAs (FiniteDimensional 𝕜 E)
  -- The covectors themselves are jointly surjective: their common kernel `D (f y)` has
  -- codimension `r`.
  let A : TangentSpace I (f y) →ₗ[𝕜] Fin r → 𝕜 := LinearMap.pi fun j ↦ (α j : _ →ₗ[𝕜] 𝕜)
  have hker : LinearMap.ker A = D (f y) := by
    ext v
    simp [A, hα, funext_iff]
  have hA : Surjective A := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have h := LinearMap.finrank_range_add_finrank_ker A
    rw [hker] at h
    rw [finrank_fin_fun]
    -- The tangent space is the model space `E` by definition.
    have : finrank 𝕜 (TangentSpace I (f y)) = finrank 𝕜 E := rfl
    omega
  -- `A` already maps the image of `df_y` onto `𝕜ʳ`, as it vanishes on `D (f y)`.
  intro c
  obtain ⟨w, rfl⟩ := hA c
  have hw : w ∈ (mfderiv I' I f y).range ⊔ D (f y) := htr ▸ Submodule.mem_top
  obtain ⟨_, ⟨v, rfl⟩, d, hd, rfl⟩ := Submodule.mem_sup.1 hw
  refine ⟨v, funext fun j ↦ ?_⟩
  simp [A, (hα d).1 hd j]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E'] [IsManifold I 1 M]
  [IsManifold I' 1 M'] [IsManifold I (n + 1) M] [IsManifold I' (n + 1) M']

/-- **Preimages of distributions under transverse maps.** Let `D` be a `C^n` distribution of rank
`k` on a manifold of dimension `k + r`, and let `f` be a `C^(n+1)` map such that at every point
`y` the image of `df_y` and `D (f y)` span the tangent space at `f y`. Then the preimages
`(df_y)⁻¹ (D (f y))` form a `C^n` distribution of rank `dim M' - r`. -/
theorem IsContMDiffDistribution.comap_mfderiv_of_sup_eq_top (hD : IsContMDiffDistribution I n k D)
    (hk : k + r = finrank 𝕜 E) (hf : ContMDiff I' I (n + 1) f)
    (htr : ∀ y, (mfderiv I' I f y).range ⊔ D (f y) = ⊤) :
    IsContMDiffDistribution I' n (finrank 𝕜 E' - r)
      fun y ↦ (D (f y)).comap (mfderiv I' I f y).toLinearMap := by
  let : ContMDiffVectorBundle n E' (TangentSpace I' : M' → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  refine isContMDiffDistribution_iff.mpr fun y₀ ↦ ?_
  obtain ⟨U, hU, hy₀U, α, hα, hαU⟩ := hD.exists_local_annihilating_coframe hk (f y₀)
  have hS : IsOpen (f ⁻¹' U) := hU.preimage hf.continuous
  -- Near `y₀`, the preimage of `D` is the kernel of `v ↦ (α j (f y) (df_y v))_j`.
  let φ (y : M') : TangentSpace I' y →L[𝕜] Trivial M' (Fin r → 𝕜) y :=
    ContinuousLinearMap.pi fun j ↦ (α j (f y)).comp (mfderiv I' I f y)
  have hφ : ContMDiffOn I' (I'.prod 𝓘(𝕜, E' →L[𝕜] (Fin r → 𝕜))) n
      (fun y ↦ TotalSpace.mk' (E' →L[𝕜] (Fin r → 𝕜))
        (E := fun y ↦ TangentSpace I' y →L[𝕜] Trivial M' (Fin r → 𝕜) y) y (φ y)) (f ⁻¹' U) := by
    intro y hy
    rw [contMDiffWithinAt_hom_bundle]
    refine ⟨contMDiffWithinAt_id, contMDiffWithinAt_clm_apply.mpr fun u ↦
      contMDiffWithinAt_pi_module_iff.mpr fun j ↦ ?_⟩
    -- Each component of the bundle map is the covector field `α j` pulled back along `f`.
    have hΨ : ContMDiffAt I' (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) n
        (fun z ↦ TotalSpace.mk' (E →L[𝕜] 𝕜) (E := fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜)
          (f z) (α j (f z))) y :=
      ((hα j).contMDiffAt (hU.mem_nhds hy)).comp y ((hf y).of_le le_self_add)
    have hpb : ContMDiffAt I' (I'.prod 𝓘(𝕜, E' →L[𝕜] 𝕜)) n
        (fun z ↦ TotalSpace.mk' (E' →L[𝕜] 𝕜) (E := fun x : M' ↦ TangentSpace I' x →L[𝕜] 𝕜) z
          ((α j (f z)).comp (mfderiv I' I f z))) y :=
      CotangentBundle.contMDiffAt_mk_comp_mfderiv (g := fun z ↦ z) (fun _ ↦ rfl) hΨ
        contMDiffAt_id (hf y) le_rfl
    have h := ((contMDiffAt_hom_bundle _).mp hpb).2
    simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, φ] using
      (contMDiffAt_clm_apply.mp h u).contMDiffWithinAt
  obtain ⟨V, hVS, hV, hy₀V, Y, hY, hYn⟩ := exists_isSubbundleFrameOn_ker_of_surjective hS hφ
    (fun y hy ↦ surjective_pi_comp_mfderiv (by rw [hD.finrank_eq, hk]) (hαU _ hy).2 (htr y)) hy₀U
  refine ⟨V, hV, hy₀V, ?_⟩
  rw [← finrank_fin_fun 𝕜 (n := r)]
  exact ⟨Y, ⟨hYn, hY.linearIndependent,
    fun hy ↦ (hY.span_eq hy).trans (ker_pi_comp_mfderiv (hαU _ (hVS hy)).2)⟩⟩

end TauCeti

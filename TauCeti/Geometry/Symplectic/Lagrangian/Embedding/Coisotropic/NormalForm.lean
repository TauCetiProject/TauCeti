/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.CoisotropicModel
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Coisotropic.Neighborhood
import TauCeti.Geometry.Symplectic.Lagrangian.Presymplectic
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Gotay's normal form near a compact coisotropic submanifold

Let `θ` be a symplectic form on a Hausdorff, second-countable manifold `M` and let `i : Q → M` be
an embedding of a compact boundaryless manifold `Q` with coisotropic tangent images. The form
`σ = i^* θ` induced on `Q` is closed, and its kernels have constant dimension `r`, the codimension
of `Q` in `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsCoisotropicMap.finrank_ker_bilinFormAt_mpullback`).
Gotay's coisotropic model of `(Q, σ)` is the total space of the annihilator bundle
`D⁰ ≅ (ker σ)*` of a smooth complement `D` of the kernel distribution of `σ`, with the form
`Ω = π^* σ + ι^* ω` (`TauCeti.CotangentBundle.coisotropicModelForm`), which is symplectic on a
neighbourhood of the zero section
(`TauCeti.CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm`).

This file proves **Gotay's coisotropic normal form**
(`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding`, in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`): a neighbourhood of `i(Q)` in `(M, θ)` is symplectomorphic
to a neighbourhood of the zero section of the model, by a map sending each point `i q` to the zero
covector over `q`. So the germ of a symplectic manifold along a compact coisotropic submanifold
depends only on the presymplectic form induced on the submanifold, and it is the germ of the
model along its zero section.

The zero section of the model is itself a coisotropic embedding of `Q` pulling `Ω` back to `σ`, so
the coisotropic embedding theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap`) compares the germs of
`θ` along `i(Q)` and of `Ω` along the zero section. The model is Hausdorff and second countable
because `Q` is, being embedded in `M`. For a Lagrangian embedding `σ = 0`, the complementary
distribution is `D = 0`, and the model is the whole cotangent bundle `T*Q` with its canonical form
(`TauCeti.CotangentBundle.exists_diffeomorph_coisotropicModelForm_zero`), the model of Weinstein's
Lagrangian neighbourhood theorem
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`).

## Main results

* `exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding`: a compact
  coisotropic embedding has a neighbourhood symplectomorphic to a neighbourhood of the zero
  section of Gotay's coisotropic model of the induced form, each point of the submanifold going
  to the zero covector over it.

## References

* M. J. Gotay, *On coisotropic imbeddings of presymplectic manifolds*, Proceedings of the
  American Mathematical Society 84 (1982), 111–114.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 8.6.
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E F H G Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]

/-- **Gotay's coisotropic normal form.** Let `θ` be a symplectic form on a Hausdorff,
second-countable boundaryless manifold `M`, and let `i : Q → M` be an embedding of a compact
boundaryless manifold `Q` with coisotropic tangent images, of codimension `r`, and let
`k + r = dim Q`. Then there is a smooth distribution `D` of rank `k` on `Q` complementary to the
kernels of the induced form `σ = i^* θ`, and an open neighbourhood `U` of the zero section of the
annihilator bundle `D⁰ ≅ (ker σ)*` on which Gotay's coisotropic model form is symplectic, such
that a neighbourhood `U₀` of `i(Q)` in `M` is symplectomorphic to a neighbourhood `U₁ ⊆ U` of the
zero section by a diffeomorphism `φ : U₀ → U₁` sending each `i q` to the zero covector over `q`. -/
theorem exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding
    [I.Boundaryless] [J.Boundaryless] [CompactSpace Q] [T2Space M] [SecondCountableTopology M]
    {θ : SmoothTwoForm J M} (hθ : θ.IsSymplectic) {i : Q → M}
    (hi : hθ.isNondegenerate.IsCoisotropicEmbedding I i) {k r : ℕ}
    (hr : finrank ℝ E + r = finrank ℝ F) (hk : k + r = finrank ℝ E) :
    ∃ (D : Π x : Q, Submodule ℝ (TangentSpace I x)) (hD : IsContMDiffDistribution I ∞ k D),
      (∀ q, IsCompl (D q) (LinearMap.ker
        ((SmoothForm.mpullback i hi.isImmersion.contMDiff θ).bilinFormAt q))) ∧
      -- `∞ + 1` is definitionally `∞` in `WithTop ℕ∞`, so the smooth structure is reused as is.
      haveI : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
      letI := hD.annihilatorFiberBundle hk
      letI := hD.annihilatorVectorBundle hk
      letI := hD.annihilatorContMDiffVectorBundle hk
      ∃ (U : Opens (TotalSpace (Fin r → ℝ) fun x ↦ CotangentBundle.annihilatorSpace I D x))
        (_ : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → _)
          contMDiff_subtypeVal (CotangentBundle.coisotropicModelForm
            (SmoothForm.mpullback i hi.isImmersion.contMDiff θ)
            (hD.contMDiff_annihilatorInclusion hk))))
        (U₀ : Opens M) (U₁ : Opens U) (φ : U₀ ≃ₘ⟮J, I.prod 𝓘(ℝ, Fin r → ℝ)⟯ U₁),
        (∀ q, ∃ h : i q ∈ U₀, ((φ ⟨i q, h⟩ : U) : TotalSpace (Fin r → ℝ) _) =
          zeroSection (Fin r → ℝ) (fun x ↦ CotangentBundle.annihilatorSpace I D x) q) ∧
        SmoothForm.mpullback φ φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : U₁ → U) contMDiff_subtypeVal
              (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
                (CotangentBundle.coisotropicModelForm
                  (SmoothForm.mpullback i hi.isImmersion.contMDiff θ)
                  (hD.contMDiff_annihilatorInclusion hk)))) =
          SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  have : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
  -- `Q` is Hausdorff and second countable as a subspace of `M`.
  have : T2Space Q := hi.isEmbedding.t2Space
  have : SecondCountableTopology Q := hi.isEmbedding.secondCountableTopology
  set hic := hi.isImmersion.contMDiff
  set σ := SmoothForm.mpullback i hic θ
  -- The induced form is closed, and its kernels have the codimension `r` as dimension.
  have hσ : σ.IsClosed := hθ.isClosed.mpullback i hic
  have hrank (q : Q) : finrank ℝ (LinearMap.ker (σ.bilinFormAt q)) = r := by
    rw [hi.isCoisotropicMap.finrank_ker_bilinFormAt_mpullback hi.isImmersion hic q]
    omega
  obtain ⟨D, hD, hDC, U, hU, z, hz, hzζ, hzc, hzσ⟩ :=
    CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm σ hσ hrank hk
  refine ⟨D, hD, hDC, ?_⟩
  let := hD.annihilatorFiberBundle hk
  let := hD.annihilatorVectorBundle hk
  let := hD.annihilatorContMDiffVectorBundle hk
  -- Both embeddings, bundled, and the equality of the forms they induce on `Q`.
  let i' : SmoothEmbedding I J ∞ Q M := ⟨⟨i, hic⟩, hi.isSmoothEmbedding⟩
  let z' : SmoothEmbedding I (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞ Q U := ⟨⟨z, hz⟩, hzc.isSmoothEmbedding⟩
  obtain ⟨U₀, U₁, φ, hφi, hφ⟩ := SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap
    hθ.isClosed hU.isClosed i' hi.isCoisotropicMap z' hzc.isCoisotropicMap hzσ
  exact ⟨U, hU, U₀, U₁, φ, fun q ↦ (hφi q).imp fun _ h ↦ (congrArg Subtype.val h).trans (hzζ q),
    hφ⟩

end TauCeti.SmoothTwoForm.IsSymplectic

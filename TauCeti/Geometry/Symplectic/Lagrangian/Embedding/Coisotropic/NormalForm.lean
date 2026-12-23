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
# Gotay's normal form near a coisotropic submanifold

Let `θ` be a symplectic form on a Hausdorff, second-countable manifold `M` and let `i : Q → M` be
an embedding of a boundaryless manifold `Q`, compact or not, with coisotropic tangent images. The
form `σ = i^* θ` induced on `Q` is closed, and its kernels have constant dimension `r`, the
codimension of `Q` in `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsCoisotropicMap.finrank_ker_bilinFormAt_mpullback`).
Gotay's coisotropic model of `(Q, σ)` is the total space of the annihilator bundle `D⁰ ≅ (ker σ)*`
of a smooth complement `D` of the kernel distribution of `σ`, with the form `Ω = π^* σ + ι^* ω`
(`TauCeti.CotangentBundle.coisotropicModelForm`), which is symplectic on a neighbourhood of the zero
section (`TauCeti.CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm`).

This file proves **Gotay's coisotropic normal form**
(`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding`, in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`): a neighbourhood of `i(Q)` in `(M, θ)` is symplectomorphic
to a neighbourhood of the zero section of the model, by a map sending each point `i q` to the zero
covector over `q`. So the germ of a symplectic manifold along a coisotropic submanifold
depends only on the presymplectic form induced on the submanifold, and it is the germ of the
model along its zero section. Every complement `D` and every neighbourhood of the zero section on
which the model form is nondegenerate will do
(`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl`).

The same comparison applies to the zero sections of two models. The model is therefore
**independent of the choices** made to build it: for a diffeomorphism `ψ : Q ≃ Q'` with
`ψ^* σ' = σ`, and complements `D` of the kernels of `σ` and `D'` of those of `σ'`, the models of
`(Q, σ)` built from `D` and of `(Q', σ')` built from `D'` are symplectomorphic near their zero
sections, by a map sending the zero covector over `q` to the zero covector over `ψ q`
(`TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq`). In
particular the germ of the model along its zero section does not depend on the complement `D`
(`TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm`), so it is an invariant
of the presymplectic manifold `(Q, σ)`, the coisotropic model of the dual `(ker σ)*` of its kernel
bundle.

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

* `exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding`: a coisotropic
  embedding has a neighbourhood symplectomorphic to a neighbourhood of the zero
  section of Gotay's coisotropic model of the induced form, each point of the submanifold going
  to the zero covector over it.
* `exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl`: the same
  for the model built from any complement of the kernels.
* `TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq`: the
  models of two presymplectic manifolds related by a diffeomorphism are symplectomorphic near
  their zero sections.
* `TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm`: the model is
  independent of the complement of the kernels.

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

section Complement

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {D : Π x : Q, Submodule ℝ (TangentSpace I x)}
  [FiberBundle W fun x ↦ CotangentBundle.annihilatorSpace I D x]
  [VectorBundle ℝ W fun x ↦ CotangentBundle.annihilatorSpace I D x]
  [ContMDiffVectorBundle ∞ W (fun x ↦ CotangentBundle.annihilatorSpace I D x) I]

local notation "Nᴰ" => TotalSpace W fun x ↦ CotangentBundle.annihilatorSpace I D x

/-- **Gotay's coisotropic normal form, for a given complement.** Let `θ` be a symplectic form on a
Hausdorff, second-countable boundaryless manifold `M`, and let `i : Q → M` be an embedding of a
boundaryless manifold `Q` with coisotropic tangent images. Let `D` be any distribution on
`Q` complementary to the kernels of the induced form `σ = i^* θ`, whose annihilator bundle
`D⁰ ≅ (ker σ)*` carries a smooth vector bundle structure with smooth inclusion into `T*Q`, and let
`U` be an open neighbourhood of the zero section of `D⁰` on which Gotay's coisotropic model form is
nondegenerate, hence symplectic since `σ` is closed. Then a neighbourhood `U₀` of `i(Q)` in `M` is
symplectomorphic to a neighbourhood `U₁ ⊆ U` of the zero section by a diffeomorphism
`φ : U₀ → U₁` sending each `i q` to the zero covector over `q`. -/
theorem exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl
    [I.Boundaryless] [J.Boundaryless] [T2Space M] [SecondCountableTopology M]
    {θ : SmoothTwoForm J M} (hθ : θ.IsSymplectic) {i : Q → M}
    (hi : hθ.isNondegenerate.IsCoisotropicEmbedding I i)
    (hι : ContMDiff (I.prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (CotangentBundle.annihilatorInclusion I D W))
    (hDC : ∀ q, IsCompl (D q)
      (LinearMap.ker ((SmoothForm.mpullback i hi.isImmersion.contMDiff θ).bilinFormAt q)))
    {U : Opens Nᴰ}
    (hζU : ∀ q, zeroSection W (fun x ↦ CotangentBundle.annihilatorSpace I D x) q ∈ U)
    (hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → Nᴰ)
      contMDiff_subtypeVal (CotangentBundle.coisotropicModelForm
        (SmoothForm.mpullback i hi.isImmersion.contMDiff θ) hι))) :
    ∃ (U₀ : Opens M) (U₁ : Opens U) (φ : U₀ ≃ₘ⟮J, I.prod 𝓘(ℝ, W)⟯ U₁),
      (∀ q, ∃ h : i q ∈ U₀, ((φ ⟨i q, h⟩ : U) : Nᴰ) =
        zeroSection W (fun x ↦ CotangentBundle.annihilatorSpace I D x) q) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → U) contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
              (CotangentBundle.coisotropicModelForm
                (SmoothForm.mpullback i hi.isImmersion.contMDiff θ) hι))) =
        SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  -- `Q` is Hausdorff and second countable as a subspace of `M`, hence so is the model.
  have : T2Space Q := hi.isEmbedding.t2Space
  have : SecondCountableTopology Q := hi.isEmbedding.secondCountableTopology
  set σ := SmoothForm.mpullback i hi.isImmersion.contMDiff θ
  -- The zero section of the model is a coisotropic embedding pulling the model form back to `σ`,
  -- so the coisotropic embedding theorem compares it with `i`.
  have hz :=
    CotangentBundle.isCoisotropicEmbedding_zeroSection_coisotropicModelForm σ hι hDC hζU hU
  -- The model form is closed because `σ = i^* θ` is.
  have hUc := ((CotangentBundle.isClosed_coisotropicModelForm_iff σ hι).2
    (hθ.isClosed.mpullback _ _)).mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
  let i' : SmoothEmbedding I J ∞ Q M := ⟨⟨i, hi.isImmersion.contMDiff⟩, hi.isSmoothEmbedding⟩
  let z : SmoothEmbedding I (I.prod 𝓘(ℝ, W)) ∞ Q U :=
    ⟨⟨_, hz.isImmersion.contMDiff⟩, hz.isSmoothEmbedding⟩
  obtain ⟨U₀, U₁, φ, hφi, hφ⟩ := SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap
    hθ.isClosed hUc i' hi.isCoisotropicMap z hz.isCoisotropicMap
    (CotangentBundle.mpullback_zeroSection_mpullback_coisotropicModelForm σ hι hζU _)
  exact ⟨U₀, U₁, φ, fun q ↦ (hφi q).imp fun _ h ↦ congrArg Subtype.val h, hφ⟩

end Complement

/-- **Gotay's coisotropic normal form.** Let `θ` be a symplectic form on a Hausdorff,
second-countable boundaryless manifold `M`, and let `i : Q → M` be an embedding of a
boundaryless manifold `Q` with coisotropic tangent images, of codimension `r`, and let
`k + r = dim Q`. Then there is a smooth distribution `D` of rank `k` on `Q` complementary to the
kernels of the induced form `σ = i^* θ`, and an open neighbourhood `U` of the zero section of the
annihilator bundle `D⁰ ≅ (ker σ)*` on which Gotay's coisotropic model form is symplectic, such
that a neighbourhood `U₀` of `i(Q)` in `M` is symplectomorphic to a neighbourhood `U₁ ⊆ U` of the
zero section by a diffeomorphism `φ : U₀ → U₁` sending each `i q` to the zero covector over `q`.
Every such `D` and `U` will do
(`exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl`). -/
theorem exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding
    [I.Boundaryless] [J.Boundaryless] [T2Space M] [SecondCountableTopology M]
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
  -- `Q` is Hausdorff and second countable as a subspace of `M`, hence σ-compact.
  have : T2Space Q := hi.isEmbedding.t2Space
  have : SecondCountableTopology Q := hi.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace H Q
  set σ := SmoothForm.mpullback i hi.isImmersion.contMDiff θ
  -- The induced form is closed, and its kernels have the codimension `r` as dimension.
  have hσ : σ.IsClosed := hθ.isClosed.mpullback i hi.isImmersion.contMDiff
  have hrank (q : Q) : finrank ℝ (LinearMap.ker (σ.bilinFormAt q)) = r := by
    rw [hi.isCoisotropicMap.finrank_ker_bilinFormAt_mpullback hi.isImmersion
      hi.isImmersion.contMDiff q]
    omega
  obtain ⟨D, hD, hDC, U, hU, z, -, hzζ, -, -⟩ :=
    CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm σ hσ hrank hk
  refine ⟨D, hD, hDC, ?_⟩
  let := hD.annihilatorFiberBundle hk
  let := hD.annihilatorVectorBundle hk
  let := hD.annihilatorContMDiffVectorBundle hk
  exact ⟨U, hU, exists_diffeomorph_opens_coisotropicModelForm_of_isCoisotropicEmbedding_of_isCompl
    hθ hi _ hDC (fun q ↦ hzζ q ▸ (z q).property) hU.isNondegenerate⟩

end TauCeti.SmoothTwoForm.IsSymplectic

/-! ### Independence of the model from the choices -/

namespace TauCeti.CotangentBundle

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {D : Π x : Q, Submodule ℝ (TangentSpace I x)}
  [FiberBundle W fun x ↦ annihilatorSpace I D x] [VectorBundle ℝ W fun x ↦ annihilatorSpace I D x]
  [ContMDiffVectorBundle ∞ W (fun x ↦ annihilatorSpace I D x) I]

local notation "Nᴰ" => TotalSpace W fun x ↦ annihilatorSpace I D x

/-- **Gotay's coisotropic model depends only on the presymplectic manifold.** Let
`ψ : Q ≃ Q'` be a diffeomorphism of Hausdorff second-countable boundaryless manifolds
carrying a two-form `σ'` on `Q'` to `σ = ψ^* σ'` on `Q`. Let `D` and `D'` be distributions on `Q`
and `Q'` complementary to the kernels of `σ` and of `σ'`, with smooth annihilator bundles, and let
`U` and `U'` be open neighbourhoods of the zero sections of `D⁰` and `D'⁰` on which the coisotropic
model forms of `σ` and `σ'` are symplectic. Then neighbourhoods `U₀ ⊆ U` and `U₁ ⊆ U'` of the zero
sections are symplectomorphic by a diffeomorphism `φ : U₀ → U₁` sending the zero covector over
each `q` to the zero covector over `ψ q`. -/
theorem exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq [T2Space Q]
    [SecondCountableTopology Q] {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace H Q']
    [IsManifold I ∞ Q'] {D' : Π x : Q', Submodule ℝ (TangentSpace I x)}
    [FiberBundle W' fun x ↦ annihilatorSpace I D' x]
    [VectorBundle ℝ W' fun x ↦ annihilatorSpace I D' x]
    [ContMDiffVectorBundle ∞ W' (fun x ↦ annihilatorSpace I D' x) I]
    {σ : SmoothTwoForm I Q} {σ' : SmoothTwoForm I Q'} (ψ : Q ≃ₘ⟮I, I⟯ Q')
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ' = σ)
    (hι : ContMDiff (I.prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D W))
    (hι' : ContMDiff (I.prod 𝓘(ℝ, W')) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D' W'))
    (hDC : ∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q)))
    (hDC' : ∀ q, IsCompl (D' q) (LinearMap.ker (σ'.bilinFormAt q)))
    {U : Opens Nᴰ} (hζU : ∀ q, zeroSection W (fun x ↦ annihilatorSpace I D x) q ∈ U)
    (hU : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → Nᴰ)
      contMDiff_subtypeVal (coisotropicModelForm σ hι)))
    {U' : Opens (TotalSpace W' fun x ↦ annihilatorSpace I D' x)}
    (hζU' : ∀ q, zeroSection W' (fun x ↦ annihilatorSpace I D' x) q ∈ U')
    (hU' : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U' → _)
      contMDiff_subtypeVal (coisotropicModelForm σ' hι'))) :
    ∃ (U₀ : Opens U) (U₁ : Opens U') (φ : U₀ ≃ₘ⟮I.prod 𝓘(ℝ, W), I.prod 𝓘(ℝ, W')⟯ U₁),
      (∀ q, ∃ h : (⟨zeroSection W (fun x ↦ annihilatorSpace I D x) q, hζU q⟩ : U) ∈ U₀,
        ((φ ⟨_, h⟩ : U') : TotalSpace W' fun x ↦ annihilatorSpace I D' x) =
          zeroSection W' (fun x ↦ annihilatorSpace I D' x) (ψ q)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → U') contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U' → _) contMDiff_subtypeVal
              (coisotropicModelForm σ' hι'))) =
        SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
          (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
            (coisotropicModelForm σ hι)) := by
  -- `Q'` is Hausdorff and second countable, being homeomorphic to `Q`.
  have : T2Space Q' := ψ.toHomeomorph.symm.isEmbedding.t2Space
  have : SecondCountableTopology Q' := ψ.toHomeomorph.symm.isEmbedding.secondCountableTopology
  -- The two zero sections, the second one precomposed with `ψ`, are coisotropic embeddings of `Q`
  -- inducing the same form `σ`, so the coisotropic embedding theorem compares them.
  have hz := isCoisotropicEmbedding_zeroSection_coisotropicModelForm σ hι hDC hζU hU.isNondegenerate
  have hz' :=
    isCoisotropicEmbedding_zeroSection_coisotropicModelForm σ' hι' hDC' hζU' hU'.isNondegenerate
  let z : SmoothEmbedding I (I.prod 𝓘(ℝ, W)) ∞ Q U :=
    ⟨⟨_, hz.isImmersion.contMDiff⟩, hz.isSmoothEmbedding⟩
  let z' : SmoothEmbedding I (I.prod 𝓘(ℝ, W')) ∞ Q U' :=
    ⟨⟨_, hz'.isImmersion.contMDiff.comp ψ.contMDiff⟩,
      isSmoothEmbedding_comp_diffeomorph ψ hz'.isSmoothEmbedding⟩
  have hpull : SmoothForm.mpullback z' z'.contMDiff
      (SmoothForm.mpullback (Subtype.val : U' → _) contMDiff_subtypeVal
        (coisotropicModelForm σ' hι')) =
      SmoothForm.mpullback z z.contMDiff
        (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
          (coisotropicModelForm σ hι)) := by
    -- The bundled embeddings `z'` and `z` are, as maps, the zero section of `U'` after `ψ` and
    -- the zero section of `U`, which pull the model forms back to `σ'` and `σ`.
    refine ((SmoothForm.mpullback_mpullback (ψ : Q → Q') _ ψ.contMDiff hz'.isImmersion.contMDiff
      _).symm.trans ?_).trans
        (mpullback_zeroSection_mpullback_coisotropicModelForm σ hι hζU z.contMDiff).symm
    rw [mpullback_zeroSection_mpullback_coisotropicModelForm σ' hι' hζU', hψ]
  obtain ⟨U₀, U₁, φ, hφz, hφ⟩ := SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap
    hU.isClosed hU'.isClosed z hz.isCoisotropicMap z'
    ((SmoothTwoForm.IsNondegenerate.isCoisotropicMap_comp_diffeomorph_iff ψ (by simp)).2
      hz'.isCoisotropicMap) hpull
  exact ⟨U₀, U₁, φ, fun q ↦ (hφz q).imp fun _ h ↦ congrArg Subtype.val h, hφ⟩

/-- **Gotay's coisotropic model is independent of the complement.** Let `σ` be a two-form on a
Hausdorff second-countable boundaryless manifold `Q`, and let `D` and `D'` be two
distributions complementary to the kernels of `σ`, with smooth annihilator bundles
`D⁰ ≅ (ker σ)* ≅ D'⁰`. Let `U` and `U'` be open neighbourhoods of the zero sections of `D⁰` and
`D'⁰` on which the two coisotropic model forms of `σ` are symplectic. Then neighbourhoods
`U₀ ⊆ U` and `U₁ ⊆ U'` of the zero sections are symplectomorphic by a diffeomorphism
`φ : U₀ → U₁` sending the zero covector over each `q` in `D⁰` to the zero covector over `q` in
`D'⁰`. -/
theorem exists_diffeomorph_opens_coisotropicModelForm [T2Space Q]
    [SecondCountableTopology Q] {D' : Π x : Q, Submodule ℝ (TangentSpace I x)}
    [FiberBundle W' fun x ↦ annihilatorSpace I D' x]
    [VectorBundle ℝ W' fun x ↦ annihilatorSpace I D' x]
    [ContMDiffVectorBundle ∞ W' (fun x ↦ annihilatorSpace I D' x) I] {σ : SmoothTwoForm I Q}
    (hι : ContMDiff (I.prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D W))
    (hι' : ContMDiff (I.prod 𝓘(ℝ, W')) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D' W'))
    (hDC : ∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q)))
    (hDC' : ∀ q, IsCompl (D' q) (LinearMap.ker (σ.bilinFormAt q)))
    {U : Opens Nᴰ} (hζU : ∀ q, zeroSection W (fun x ↦ annihilatorSpace I D x) q ∈ U)
    (hU : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → Nᴰ)
      contMDiff_subtypeVal (coisotropicModelForm σ hι)))
    {U' : Opens (TotalSpace W' fun x ↦ annihilatorSpace I D' x)}
    (hζU' : ∀ q, zeroSection W' (fun x ↦ annihilatorSpace I D' x) q ∈ U')
    (hU' : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U' → _)
      contMDiff_subtypeVal (coisotropicModelForm σ hι'))) :
    ∃ (U₀ : Opens U) (U₁ : Opens U') (φ : U₀ ≃ₘ⟮I.prod 𝓘(ℝ, W), I.prod 𝓘(ℝ, W')⟯ U₁),
      (∀ q, ∃ h : (⟨zeroSection W (fun x ↦ annihilatorSpace I D x) q, hζU q⟩ : U) ∈ U₀,
        ((φ ⟨_, h⟩ : U') : TotalSpace W' fun x ↦ annihilatorSpace I D' x) =
          zeroSection W' (fun x ↦ annihilatorSpace I D' x) q) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → U') contMDiff_subtypeVal
            (SmoothForm.mpullback (Subtype.val : U' → _) contMDiff_subtypeVal
              (coisotropicModelForm σ hι'))) =
        SmoothForm.mpullback (Subtype.val : U₀ → U) contMDiff_subtypeVal
          (SmoothForm.mpullback (Subtype.val : U → Nᴰ) contMDiff_subtypeVal
            (coisotropicModelForm σ hι)) :=
  exists_diffeomorph_opens_coisotropicModelForm_of_mpullback_eq (Diffeomorph.refl I Q ∞)
    (SmoothForm.mpullback_refl σ) hι hι' hDC hDC' hζU hU hζU' hU'

end TauCeti.CotangentBundle

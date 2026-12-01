/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Coisotropic.Neighborhood
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-!
# Weinstein's Lagrangian neighbourhood theorem

Let `σ` be a symplectic form on a Hausdorff, second-countable manifold `M` and let `i : Q → M` be
an embedding of a compact boundaryless manifold `Q` with Lagrangian tangent images. **Weinstein's
Lagrangian neighbourhood theorem**
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`)
says that a neighbourhood of `i(Q)` in `(M, σ)` is symplectomorphic to a neighbourhood of the zero
section in the cotangent bundle `T*Q` with its canonical form `ω = -dλ`, by a map sending each
point `i q` to the zero covector at `q`. So the germ of a symplectic manifold along a compact
Lagrangian submanifold `Q` depends only on `Q`, and every such germ is the cotangent germ: near
`i(Q)`, the pair `(M, i(Q))` looks like `(T*Q, 0_Q)`.

Both `i` and the zero section `0_Q : Q → T*Q` are Lagrangian, so coisotropic, embeddings of `Q`,
and both pull their ambient forms back to zero on `Q`
(`TauCeti.SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero`). The coisotropic
embedding theorem
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap`) therefore compares the
germs of `σ` along `i(Q)` and of `ω` along the zero section. The zero section is a smooth embedding
because the bundle projection is a smooth left inverse, and it is Lagrangian
(`TauCeti.CotangentBundle.isLagrangianMap_zeroSection`); the total space `T*Q` is Hausdorff and
second countable because `Q` is, being embedded in `M`.

The linear content of the theorem, the identification of the normal space
`T_(i q) M ⧸ di_q(T_q Q)` with `T*_q Q` by `[v] ↦ σ(di_q ·, v)`, is
`TauCeti.SmoothEmbedding.normalSpaceEquivOfIsLagrangianMap`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`:
  a compact Lagrangian embedding has a neighbourhood symplectomorphic to a neighbourhood of the
  zero section of its cotangent bundle, each point of the submanifold going to its zero covector.

## References

* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in
  Mathematics 6 (1971), 329–346.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorems 8.4 and 9.3.
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E F H G Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]

/-- **Weinstein's Lagrangian neighbourhood theorem.** Let `σ` be a symplectic form on a Hausdorff,
second-countable boundaryless manifold `M`, and let `i : Q → M` be a Lagrangian embedding of a
compact boundaryless manifold `Q`. Then there are open neighbourhoods `U` of `i(Q)` in `M` and `V`
of the zero section in the cotangent bundle `T*Q`, and a diffeomorphism `φ : U → V` pulling the
canonical symplectic form `ω = -dλ` of `T*Q` back to `σ`, with `φ (i q)` the zero covector at `q`
for every `q`. -/
theorem exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding [I.Boundaryless]
    [J.Boundaryless] [CompactSpace Q] [T2Space M] [SecondCountableTopology M]
    {σ : SmoothTwoForm J M} (hσ : σ.IsSymplectic) {i : Q → M}
    (hi : hσ.isNondegenerate.IsLagrangianEmbedding I i) :
    ∃ (U : Opens M) (V : Opens (CotangentBundle I Q))
      (φ : U ≃ₘ⟮J, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V),
      (∀ q, ∃ h : i q ∈ U,
        (φ ⟨i q, h⟩ : CotangentBundle I Q) =
          zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) q) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I Q) contMDiff_subtypeVal
            (CotangentBundle.symplecticForm I Q)) =
        SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ := by
  -- `Q` is Hausdorff and second countable as a subspace of `M`, hence so is `T*Q`.
  have : T2Space Q := hi.isEmbedding.t2Space
  have : SecondCountableTopology Q := hi.isEmbedding.secondCountableTopology
  -- The Lagrangian embedding `i` and the zero section `j`, as bundled smooth embeddings.
  let i' : SmoothEmbedding I J ∞ Q M := ⟨⟨i, hi.isImmersion.contMDiff⟩, hi.isSmoothEmbedding⟩
  let ζ := zeroSection (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ)
  have hζ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ζ := contMDiff_zeroSection ℝ _
  let j : SmoothEmbedding I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Q (CotangentBundle I Q) :=
    ⟨⟨ζ, hζ⟩, hζ.isSmoothEmbedding_of_leftInverse (by simp)
      ((contMDiff_proj (n := ∞) _).of_le (by simp)) fun q ↦ by simp [ζ]⟩
  have hω := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)
  have hj : hω.isNondegenerate.IsLagrangianMap I j := CotangentBundle.isLagrangianMap_zeroSection
  -- Both embeddings pull their ambient forms back to zero, since they are isotropic.
  have h : SmoothForm.mpullback j j.contMDiff (CotangentBundle.symplecticForm I Q) =
      SmoothForm.mpullback i' i'.contMDiff σ := by
    rw [(hω.isNondegenerate.isIsotropicMap_iff_mpullback_eq_zero j.contMDiff).1 hj.isIsotropicMap,
      (hσ.isNondegenerate.isIsotropicMap_iff_mpullback_eq_zero i'.contMDiff).1
        hi.isLagrangianMap.isIsotropicMap]
  exact SmoothEmbedding.exists_diffeomorph_opens_of_isCoisotropicMap hσ.isClosed hω.isClosed i'
    hi.isLagrangianMap.isCoisotropicMap j hj.isCoisotropicMap h

end TauCeti.SmoothTwoForm.IsSymplectic

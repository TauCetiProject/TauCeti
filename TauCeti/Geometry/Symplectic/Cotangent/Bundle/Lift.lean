/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Cotangent lifts preserve the Liouville and canonical symplectic forms

Let `h : M → N` be a smooth diffeomorphism and `T*h : T*M → T*N` its cotangent lift
`(x, p) ↦ (h x, p ∘ (dh_x)⁻¹)` (`Diffeomorph.cotangent`). The Liouville forms are natural:

`(T*h)^* λ_N = λ_M` (`Diffeomorph.mpullback_cotangent_liouvilleForm`).

Indeed `T*h` covers `h`, so `dπ_N ∘ d(T*h) = dh ∘ dπ_M`, and the lifted covector pairs with
`dh (dπ_M v)` as the original covector pairs with `dπ_M v`. Since exterior differentiation commutes
with pullback, the canonical symplectic forms `ω = -dλ` are preserved as well:

`(T*h)^* ω_N = ω_M` (`Diffeomorph.mpullback_cotangent_symplecticForm`).

So every diffeomorphism of the base gives an exact symplectomorphism of cotangent bundles. The base
may have boundary or corners and need not be finite-dimensional. In particular, cotangent lifts
carry exact Lagrangian maps for `λ_M` to exact Lagrangian maps for `λ_N` with the same primitive
(`Diffeomorph.isExactLagrangianMap_cotangent_comp_iff`).

The same holds for the cotangent map `(x, p) ↦ (f x, p ∘ (df_x)⁻¹)` of a local diffeomorphism
`f` (`IsLocalDiffeomorph.cotangent`), which need not be injective or surjective:
`IsLocalDiffeomorph.mpullback_cotangent_liouvilleForm` and
`IsLocalDiffeomorph.mpullback_cotangent_symplecticForm`. So the cotangent map of a covering map,
such as `ℝ → ℝ / 2πℤ`, is a local symplectomorphism.

More generally it holds for the cotangent map of a map with invertible differentials
(`TauCeti.CotangentBundle.cotangentMap`), such as the inclusion of a codimension-zero submanifold
with boundary, which is not a local diffeomorphism:
`TauCeti.CotangentBundle.mpullback_cotangentMap_liouvilleForm` and
`TauCeti.CotangentBundle.mpullback_cotangentMap_symplecticForm`. Over finite-dimensional manifolds
that cotangent map has invertible differentials again
(`TauCeti.CotangentBundle.isInvertible_mfderiv_cotangentMap`).

In particular, if a group `G` acts on `M` by smooth maps, its cotangent-lifted action on `T*M`
(`TauCeti.CotangentBundle.instMulAction`) preserves `λ` and `ω`
(`TauCeti.CotangentBundle.mpullback_smul_liouvilleForm`,
`TauCeti.CotangentBundle.mpullback_smul_symplecticForm`): it is an action by exact
symplectomorphisms. For a subgroup `K` of `G`, the cotangent lift of the restricted action of `K`
on `M` is the restriction of the cotangent-lifted action of `G`
(`TauCeti.CotangentBundle.subgroup_smul_eq_coe_smul`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N}

/-- **Naturality of the Liouville form under maps with invertible differentials.** If every
differential of `f : M → N` is invertible, then the cotangent map of `f`, when smooth, pulls the
Liouville form of `T*N` back to the Liouville form of `T*M`. It is smooth when `f` is, by
`TauCeti.CotangentBundle.contMDiff_cotangentMap`. -/
theorem mpullback_cotangentMap_liouvilleForm [IsManifold I 2 M] [IsManifold J 2 N]
    (hd : ∀ x, (mfderiv I J f x).IsInvertible)
    (hf : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (cotangentMap I J f)) :
    SmoothForm.mpullback (cotangentMap I J f) hf (liouvilleForm J N) = liouvilleForm I M := by
  apply Subtype.ext
  funext z
  ext v
  rw [mpullback_liouvilleForm_apply_of_proj_apply_eq hf (proj_cotangentMap f) z,
    liouvilleForm_apply]
  exact cotangentMap_snd_apply_mfderiv (hd z.proj) _

/-- **Cotangent maps are symplectic.** If every differential of `f : M → N` is invertible, then the
cotangent map of `f`, when smooth, pulls the canonical symplectic form of `T*N` back to the
canonical symplectic form of `T*M`. -/
theorem mpullback_cotangentMap_symplecticForm [IsManifold I ∞ M] [IsManifold J ∞ N]
    (hd : ∀ x, (mfderiv I J f x).IsInvertible)
    (hf : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (cotangentMap I J f)) :
    SmoothForm.mpullback (cotangentMap I J f) hf (symplecticForm J N) = symplecticForm I M := by
  rw [symplecticForm_eq_neg_mextDerivₗ, symplecticForm_eq_neg_mextDerivₗ, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_cotangentMap_liouvilleForm hd]

/-- **The cotangent map of a map with invertible differentials has invertible differentials**, over
finite-dimensional manifolds: it is symplectic, so its differentials are injective, and `T*M` and
`T*N` have the same dimension. -/
theorem isInvertible_mfderiv_cotangentMap [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [IsManifold J ∞ N] (hd : ∀ x, (mfderiv I J f x).IsInvertible)
    (hf : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (cotangentMap I J f))
    (z : CotangentBundle I M) :
    (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (cotangentMap I J f) z).IsInvertible
    := by
  -- The differential of `f` at the base point identifies the model spaces.
  obtain ⟨e, -⟩ := hd z.proj
  let e' : E ≃L[ℝ] F := e
  have : FiniteDimensional ℝ F := e'.toLinearEquiv.finiteDimensional
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (𝕜 := ℝ)
    (U := E × (E →L[ℝ] ℝ)) (G := F × (F →L[ℝ] ℝ))
    (e'.prodCongr (e'.arrowCongr (.refl ℝ ℝ))).toLinearEquiv.finrank_eq).2 ?_
  exact ((SmoothTwoForm.isSymplecticMap_iff_mpullback_eq hf).2
    (mpullback_cotangentMap_symplecticForm hd hf)).mfderiv_injective
      isSymplectic_symplecticForm.isNondegenerate z

end TauCeti.CotangentBundle

namespace IsLocalDiffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)

/-- **Naturality of the Liouville form under local diffeomorphisms.** The cotangent map of a
smooth local diffeomorphism pulls the Liouville form of `T*N` back to the Liouville form of
`T*M`. -/
@[simp]
theorem mpullback_cotangent_liouvilleForm [IsManifold I 2 M] [IsManifold J 2 N] :
    SmoothForm.mpullback hf.cotangent hf.contMDiff_cotangent (liouvilleForm J N) =
      liouvilleForm I M := by
  convert mpullback_cotangentMap_liouvilleForm (hf.isInvertible_mfderiv (by simp))
    (hf.cotangent_eq_cotangentMap ▸ hf.contMDiff_cotangent) using 3
  exact hf.cotangent_eq_cotangentMap

/-- **Cotangent maps of local diffeomorphisms are symplectic.** The cotangent map of a smooth
local diffeomorphism pulls the canonical symplectic form of `T*N` back to the canonical symplectic
form of `T*M`. -/
@[simp]
theorem mpullback_cotangent_symplecticForm [IsManifold I ∞ M] [IsManifold J ∞ N] :
    SmoothForm.mpullback hf.cotangent hf.contMDiff_cotangent (symplecticForm J N) =
      symplecticForm I M := by
  rw [symplecticForm_eq_neg_mextDerivₗ, symplecticForm_eq_neg_mextDerivₗ, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_cotangent_liouvilleForm]

end IsLocalDiffeomorph

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

section Liouville

variable [IsManifold I 2 M] [IsManifold J 2 N]

/-- **Naturality of the Liouville form.** The cotangent lift of a smooth diffeomorphism
pulls the Liouville form of `T*N` back to the Liouville form of `T*M`. -/
@[simp]
theorem mpullback_cotangent_liouvilleForm (h : M ≃ₘ⟮I, J⟯ N) :
    SmoothForm.mpullback h.cotangent h.cotangent.contMDiff (liouvilleForm J N) =
      liouvilleForm I M := by
  -- The cotangent lift is the cotangent map of `h` as a local diffeomorphism.
  convert h.isLocalDiffeomorph.mpullback_cotangent_liouvilleForm using 3
  exact h.coe_cotangent

end Liouville

section Symplectic

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- **Cotangent lifts are symplectic.** The cotangent lift of a smooth diffeomorphism pulls the
canonical symplectic form of `T*N` back to the canonical symplectic form of `T*M`. -/
@[simp]
theorem mpullback_cotangent_symplecticForm (h : M ≃ₘ⟮I, J⟯ N) :
    SmoothForm.mpullback h.cotangent h.cotangent.contMDiff (symplecticForm J N) =
      symplecticForm I M := by
  -- The cotangent lift is the cotangent map of `h` as a local diffeomorphism.
  convert h.isLocalDiffeomorph.mpullback_cotangent_symplecticForm using 3
  exact h.coe_cotangent

/-- **Cotangent lifts preserve exact Lagrangian maps.** For a smooth diffeomorphism `h : M → N`
and a map `f` into `T*M`, the composite `T*h ∘ f` is an exact Lagrangian map for
the Liouville form of `T*N`, with primitive `u`, exactly when `f` is one for the Liouville form of
`T*M`, with the same primitive. -/
theorem isExactLagrangianMap_cotangent_comp_iff {E'' H'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H'' P] (h : M ≃ₘ⟮I, J⟯ N)
    {f : P → CotangentBundle I M} {u : P → ℝ} :
    (isSymplectic_symplecticForm (I := J) (M := N)).isNondegenerate.IsExactLagrangianMap K
        (liouvilleForm J N) (h.cotangent ∘ f) u ↔
      (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsExactLagrangianMap K
        (liouvilleForm I M) f u :=
  h.cotangent.isExactLagrangianMap_comp_iff_of_mpullback_eq (mpullback_cotangent_symplecticForm h)
    (mpullback_cotangent_liouvilleForm h)

end Symplectic

end Diffeomorph

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]

/-- **The cotangent-lifted action preserves the Liouville form.** For a group acting on `M` by
smooth maps, each element acting on `T*M` by the cotangent-lifted action pulls the Liouville form
back to itself. -/
@[simp]
theorem mpullback_smul_liouvilleForm [IsManifold I 2 M] (g : G) :
    SmoothForm.mpullback (fun z : CotangentBundle I M ↦ g • z) (contMDiff_const_smul g)
      (liouvilleForm I M) = liouvilleForm I M := by
  simp only [smul_def]
  exact (Diffeomorph.constSmul I ∞ g).mpullback_cotangent_liouvilleForm

/-- **The cotangent-lifted action is symplectic.** For a group acting on `M` by smooth maps, each
element acting on `T*M` by the cotangent-lifted action pulls the canonical symplectic form back to
itself. -/
@[simp]
theorem mpullback_smul_symplecticForm [IsManifold I ∞ M] (g : G) :
    SmoothForm.mpullback (fun z : CotangentBundle I M ↦ g • z) (contMDiff_const_smul g)
      (symplecticForm I M) = symplecticForm I M := by
  simp only [smul_def]
  exact (Diffeomorph.constSmul I ∞ g).mpullback_cotangent_symplecticForm

/-- **The cotangent lift of a subgroup action is the restricted cotangent-lifted action.** For a
subgroup `K` of `G` acting on `M` by restriction, the cotangent lift of the action of `k : K` on
`M` is the cotangent-lifted action of `k` as an element of `G`. The left side names the
cotangent-lift instance `TauCeti.CotangentBundle.instSMul` for `K`: `K` also acts on `T*M` by
restricting the action of `G`, and instance search does not identify the two actions. -/
theorem subgroup_smul_eq_coe_smul [IsManifold I 2 M] (K : Subgroup G)
    [ContMDiffConstSMul I ∞ K M] (k : K) (z : CotangentBundle I M) :
    @HSMul.hSMul K (CotangentBundle I M) (CotangentBundle I M) (@instHSMul _ _ instSMul) k z =
      (k : G) • z := by
  -- Both sides are cotangent lifts of the same diffeomorphism `x ↦ k • x` of `M`.
  have h : Diffeomorph.constSmul (M := M) I ∞ k = Diffeomorph.constSmul I ∞ (k : G) :=
    Diffeomorph.ext fun x ↦ by
      rw [Diffeomorph.coe_constSmul, Diffeomorph.coe_constSmul]
      exact Subgroup.smul_def k x
  exact (smul_def k z).trans
    ((congrArg (fun φ ↦ φ.cotangent z) h).trans (smul_def (k : G) z).symm)

end TauCeti.CotangentBundle

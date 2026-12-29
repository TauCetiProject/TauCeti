/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Embedding
public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Symplectic.Liouville.Flow.Basic
import TauCeti.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

/-!
# Inclusions of Liouville sectors

Let `M` and `M'` be Liouville sectors of the same dimension, with Liouville primitives `α` and `α'`.
An **inclusion** `φ : M ↪ M'` of Liouville sectors is a proper map which is a diffeomorphism onto
its image, and which preserves the primitives up to the differential of a compactly supported
function: `φ^* α' = α + dh` (`TauCeti.IsLiouvilleSectorInclusion`). Wrapped Fukaya categories of
Liouville sectors are covariantly functorial for these maps. As for exact embeddings of Liouville
domains (`TauCeti.IsExactLiouvilleEmbedding`), the **primitive** `h` is part of the data.

*Diffeomorphisms onto the image.* The sectors `M` and `M'` have boundary, and the image `φ(M)` may
meet `∂M'` in any way: a boundary point of `M` may be sent to an interior point of `M'`, or to a
boundary point at which `φ(∂M)` is tangent to `∂M'`. So `φ` need not be a local diffeomorphism onto
an open set, nor have a normal form in charts. The condition is stated instead as follows: `φ` is
smooth, its differential is invertible at every point, and it is a closed embedding of topological
spaces. The last condition says that `φ` is proper and injective
(`TauCeti.isLiouvilleSectorInclusion_iff`). Invertibility of the differentials includes that `M`
and `M'` have the same dimension. Conversely, when the dimensions agree it is automatic: `φ` pulls
the symplectic form `dα'` back to the symplectic form `dα`, so its differentials are injective
(`TauCeti.isLiouvilleSectorInclusion_of_isNondegenerate`).

Inclusions compose, with primitives adding along the composition
(`TauCeti.IsLiouvilleSectorInclusion.comp`). Outside a compact set an inclusion preserves the
primitive itself, and hence the Liouville field
(`TauCeti.IsLiouvilleSectorInclusion.eventually_mfderiv_apply_eq`), and so it pulls functions
homogeneous at infinity which are differentiable outside a compact set back to functions homogeneous
at infinity (`TauCeti.IsLiouvilleSectorInclusion.isHomogeneousAtInfinity_comp`).

An inclusion restricts to exact embeddings of Liouville domains lying in the interior of `M`, with
the same primitive (`TauCeti.IsLiouvilleSectorInclusion.isExactLiouvilleEmbedding`): if `M'` is a
completion, then every compact `W` in the interior of `M` is exactly embedded in some Liouville
domain with completion `M'`
(`TauCeti.IsLiouvilleSectorInclusion.exists_isExactLiouvilleEmbedding`).

The definition involves only the one-forms, on manifolds modelled on any models with corners. It is
meant for the primitives of Liouville sectors (`TauCeti.IsLiouvilleSector`).

## Main definitions

* `TauCeti.IsLiouvilleSectorInclusion`: inclusions of Liouville sectors, with a specified
  primitive.

## Main results

* `TauCeti.isLiouvilleSectorInclusion_of_isNondegenerate`: between manifolds of the same finite
  dimension, the invertibility of the differentials follows from the other conditions.
* `TauCeti.isLiouvilleSectorInclusion_id`, `Diffeomorph.isLiouvilleSectorInclusion`,
  `TauCeti.IsLiouvilleSectorInclusion.comp`: the identity, diffeomorphisms preserving the
  primitives, and composites.
* `TauCeti.IsLiouvilleSectorInclusion.mpullback_mextDeriv_eq`: an inclusion pulls `dα'` back to
  `dα`.
* `TauCeti.IsLiouvilleSectorInclusion.eventually_mfderiv_apply_eq`: outside a compact set, an
  inclusion carries the Liouville field to the Liouville field.
* `TauCeti.IsLiouvilleSectorInclusion.exists_isExactLiouvilleEmbedding`: an inclusion into a
  Liouville manifold restricts to exact embeddings of Liouville domains.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.4, the paragraph after Definition 2.4.
-/

public section

open Set Filter Function Topology
open scoped Manifold

namespace TauCeti

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' (⊤ : ℕ∞) M']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' (⊤ : ℕ∞) M'']
  {α : SmoothForm I M ℝ 1} {α' : SmoothForm I' M' ℝ 1} {α'' : SmoothForm I'' M'' ℝ 1}
  {φ : M → M'} {φ' : M' → M''} {h : M → ℝ} {h' : M' → ℝ}

variable (α α') in
/-- A map `φ : M → M'` between manifolds with one-forms `α` and `α'` is an **inclusion of Liouville
sectors** with **primitive** `h : M → ℝ` when it is a proper diffeomorphism onto its image and
`φ^* α' = α + dh`, where `h` is smooth with compact support. Being a proper diffeomorphism onto the
image is expressed by three conditions: `φ` is smooth, its differentials are invertible, and it is a
closed embedding. It is meant for the primitives `α` and `α'` of Liouville sectors
(`TauCeti.IsLiouvilleSector`). -/
structure IsLiouvilleSectorInclusion (φ : M → M') (h : M → ℝ) : Prop where
  /-- An inclusion of Liouville sectors is smooth. -/
  contMDiff : ContMDiff I I' (⊤ : ℕ∞) φ
  /-- The differentials of an inclusion of Liouville sectors are invertible. -/
  isInvertible_mfderiv (x : M) : (mfderiv I I' φ x).IsInvertible
  /-- An inclusion of Liouville sectors is a closed embedding: it is proper and injective. -/
  isClosedEmbedding : IsClosedEmbedding φ
  /-- The primitive of an inclusion of Liouville sectors is smooth. -/
  contMDiff_primitive : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) h
  /-- The primitive of an inclusion of Liouville sectors has compact support. -/
  hasCompactSupport_primitive : HasCompactSupport h
  /-- An inclusion of Liouville sectors pulls `α'` back to `α + dh`. -/
  mpullback_eq : mpullback I I' φ α'.val = α.val + mextDeriv (RoughForm.ofFunction I h)

/-- **Inclusions of Liouville sectors in terms of proper maps**: the condition that `φ` is a closed
embedding says that it is proper and injective. -/
theorem isLiouvilleSectorInclusion_iff : IsLiouvilleSectorInclusion α α' φ h ↔
    ContMDiff I I' (⊤ : ℕ∞) φ ∧ (∀ x, (mfderiv I I' φ x).IsInvertible) ∧ IsProperMap φ ∧
      Injective φ ∧ ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧
      mpullback I I' φ α'.val = α.val + mextDeriv (RoughForm.ofFunction I h) :=
  ⟨fun hφ ↦ ⟨hφ.contMDiff, hφ.isInvertible_mfderiv, hφ.isClosedEmbedding.isProperMap,
      hφ.isClosedEmbedding.injective, hφ.contMDiff_primitive, hφ.hasCompactSupport_primitive,
      hφ.mpullback_eq⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦
      ⟨h₁, h₂, .of_continuous_injective_isClosedMap h₃.continuous h₄ h₃.isClosedMap, h₅, h₆, h₇⟩⟩

/-- A smooth closed embedding with invertible differentials is an inclusion of Liouville sectors for
the pulled-back one-form, with primitive `0`. -/
theorem isLiouvilleSectorInclusion_mpullback (hφ : ContMDiff I I' (⊤ : ℕ∞) φ)
    (hφd : ∀ x, (mfderiv I I' φ x).IsInvertible) (hφc : IsClosedEmbedding φ) :
    IsLiouvilleSectorInclusion (SmoothForm.mpullback φ hφ α') α' φ 0 where
  contMDiff := hφ
  isInvertible_mfderiv := hφd
  isClosedEmbedding := hφc
  contMDiff_primitive := contMDiff_const
  hasCompactSupport_primitive := .zero
  mpullback_eq := by rw [SmoothForm.coe_mpullback, mextDeriv_ofFunction_zero, add_zero]

/-- **Between manifolds of the same dimension, the differentials are automatically invertible.** Let
`α` be a primitive of a nondegenerate form `ω`, and let `M` and `M'` have the same finite dimension.
Then a smooth closed embedding `φ` with `φ^* α' = α + dh`, for a smooth function `h` with compact
support, is an inclusion of Liouville sectors: `φ` pulls `dα'` back to `ω`, so its differentials are
injective. -/
theorem isLiouvilleSectorInclusion_of_isNondegenerate [FiniteDimensional ℝ E']
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hd : mextDeriv α.val = ω.val)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hφ : ContMDiff I I' (⊤ : ℕ∞) φ)
    (hφc : IsClosedEmbedding φ) (hh : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (heq : mpullback I I' φ α'.val = α.val + mextDeriv (RoughForm.ofFunction I h)) :
    IsLiouvilleSectorInclusion α α' φ h where
  contMDiff := hφ
  isInvertible_mfderiv x := by
    have hs : ω.IsSymplecticMap (mextDerivₗ I' 1 α') φ :=
      (SmoothTwoForm.isSymplecticMap_iff_mpullback_eq hφ).2 <| Subtype.ext <| funext fun y ↦ by
        rw [← hd, SmoothForm.coe_mpullback, mextDerivₗ_apply]
        exact mpullback_mextDeriv_apply_of_eventuallyEq (hφ.contMDiffAt.of_le (by simp))
          (isSmoothForm_ofFunction_iff.2 (hh.of_le (by simp))) (.of_forall (congrFun heq))
    exact (isInvertible_mfderiv_iff_injective hdim).2 (hs.mfderiv_injective hω x)
  isClosedEmbedding := hφc
  contMDiff_primitive := hh
  hasCompactSupport_primitive := hhc
  mpullback_eq := heq

/-- **Diffeomorphisms preserving the primitives are inclusions**, with primitive `0`. -/
theorem _root_.Diffeomorph.isLiouvilleSectorInclusion (Φ : M ≃ₘ^(⊤ : ℕ∞)⟮I, I'⟯ M')
    (hΦ : SmoothForm.mpullback Φ Φ.contMDiff α' = α) : IsLiouvilleSectorInclusion α α' Φ 0 :=
  hΦ ▸ isLiouvilleSectorInclusion_mpullback Φ.contMDiff
    (Φ.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) Φ.toHomeomorph.isClosedEmbedding

/-- **The identity is an inclusion of Liouville sectors**, with primitive `0`. -/
theorem isLiouvilleSectorInclusion_id : IsLiouvilleSectorInclusion α α id 0 :=
  (Diffeomorph.refl I M (⊤ : ℕ∞)).isLiouvilleSectorInclusion
    (LinearMap.congr_fun SmoothForm.mpullback_id α)

namespace IsLiouvilleSectorInclusion

/-- **Composition of inclusions.** If `φ : M ↪ M'` is an inclusion of Liouville sectors with
primitive `h`, and `φ' : M' ↪ M''` one with primitive `h'`, then `φ' ∘ φ` is one with primitive
`h + h' ∘ φ`. The function `h' ∘ φ` has compact support because `φ` is proper. -/
theorem comp (hφ' : IsLiouvilleSectorInclusion α' α'' φ' h')
    (hφ : IsLiouvilleSectorInclusion α α' φ h) :
    IsLiouvilleSectorInclusion α α'' (φ' ∘ φ) (h + h' ∘ φ) where
  contMDiff := hφ'.contMDiff.comp hφ.contMDiff
  isInvertible_mfderiv x :=
    isInvertible_mfderiv_comp (hφ'.isInvertible_mfderiv _) (hφ.isInvertible_mfderiv x)
  isClosedEmbedding := hφ'.isClosedEmbedding.comp hφ.isClosedEmbedding
  contMDiff_primitive := hφ.contMDiff_primitive.add (hφ'.contMDiff_primitive.comp hφ.contMDiff)
  hasCompactSupport_primitive := hφ.hasCompactSupport_primitive.add
    (hφ'.hasCompactSupport_primitive.comp_isClosedEmbedding hφ.isClosedEmbedding)
  mpullback_eq := by
    have hφd : MDifferentiable I I' φ := hφ.contMDiff.mdifferentiable (by simp)
    have hhd : MDifferentiable I 𝓘(ℝ) h := hφ.contMDiff_primitive.mdifferentiable (by simp)
    have hh'd : MDifferentiable I' 𝓘(ℝ) h' := hφ'.contMDiff_primitive.mdifferentiable (by simp)
    -- `(φ' ∘ φ)^* α'' = φ^* (α' + dh') = α + dh + d(h' ∘ φ)`.
    rw [mpullback_comp hφd (hφ'.contMDiff.mdifferentiable (by simp)), hφ'.mpullback_eq, map_add,
      hφ.mpullback_eq, mpullback_mextDeriv_ofFunction hφd hh'd, add_assoc,
      mextDeriv_ofFunction_add hhd (hh'd.comp hφd)]

/-- **Inclusions are symplectic.** An inclusion of Liouville sectors pulls `dα'` back to `dα`. For
Liouville sectors, where `dα = ω` and `dα' = ω'`, it pulls the symplectic form `ω'` back to `ω`. -/
theorem mpullback_mextDeriv_eq (hφ : IsLiouvilleSectorInclusion α α' φ h) :
    mpullback I I' φ (mextDeriv α'.val) = mextDeriv α.val :=
  funext fun _ ↦ mpullback_mextDeriv_apply_of_eventuallyEq
    (hφ.contMDiff.contMDiffAt.of_le (by simp))
    (isSmoothForm_ofFunction_iff.2 (hφ.contMDiff_primitive.of_le (by simp)))
    (.of_forall (congrFun hφ.mpullback_eq))

/-- **Inclusions preserve the primitive at infinity**: `φ^* α' = α` outside a compact set. -/
theorem eventually_mpullback_eq (hφ : IsLiouvilleSectorInclusion α α' φ h) :
    ∀ᶠ x in cocompact M, mpullback I I' φ α'.val x = α.val x := by
  filter_upwards [hφ.hasCompactSupport_primitive.isCompact.compl_mem_cocompact] with x hx
  have h0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [hφ.mpullback_eq, Pi.add_apply, mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const h0,
    add_zero]

variable {ω : SmoothTwoForm I M} {ω' : SmoothTwoForm I' M'} {Z : (x : M) → TangentSpace I x}
  {Z' : (y : M') → TangentSpace I' y}

/-- **Inclusions preserve the Liouville field at infinity.** Let `Z` and `Z'` be the Liouville
fields of the primitives `α` and `α'` of symplectic forms `ω` and `ω'`. An inclusion `φ` of
Liouville sectors satisfies `dφ(Z) = Z'` outside a compact set. -/
theorem eventually_mfderiv_apply_eq (hφ : IsLiouvilleSectorInclusion α α' φ h)
    (hω' : ω'.IsNondegenerate) (hd : mextDeriv α.val = ω.val) (hd' : mextDeriv α'.val = ω'.val)
    (hZ : RoughForm.interior Z ω.val = α.val) (hZ' : RoughForm.interior Z' ω'.val = α'.val) :
    ∀ᶠ x in cocompact M, mfderiv I I' φ x (Z x) = Z' (φ x) := by
  filter_upwards [hφ.eventually_mpullback_eq] with x hx
  exact hω'.mfderiv_apply_eq_of_interior_eq (hφ.isInvertible_mfderiv x).surjective
    (by rw [← hd', hφ.mpullback_mextDeriv_eq, hd]) hx (congrFun hZ x) (congrFun hZ' _)

/-- **Homogeneity at infinity pulls back along inclusions.** Let `Z` and `Z'` be the Liouville
fields of the primitives `α` and `α'` of `ω` and `ω'`, with `ω'` nondegenerate. If a function `F` on
`M'` is differentiable and satisfies `Z' F = a F` outside a compact set, then `F ∘ φ` satisfies
`Z (F ∘ φ) = a (F ∘ φ)` outside a compact set of `M`, for every inclusion `φ` of Liouville
sectors. -/
theorem isHomogeneousAtInfinity_comp (hφ : IsLiouvilleSectorInclusion α α' φ h)
    (hω' : ω'.IsNondegenerate) (hd : mextDeriv α.val = ω.val) (hd' : mextDeriv α'.val = ω'.val)
    (hZ : RoughForm.interior Z ω.val = α.val) (hZ' : RoughForm.interior Z' ω'.val = α'.val)
    {a : ℝ} {F : M' → ℝ} (hF : IsHomogeneousAtInfinity Z' a F)
    (hF' : ∀ᶠ y in cocompact M', MDifferentiableAt I' 𝓘(ℝ) F y) :
    IsHomogeneousAtInfinity Z a (F ∘ φ) := by
  have hφc := hφ.isClosedEmbedding.tendsto_cocompact
  rw [isHomogeneousAtInfinity_def] at hF ⊢
  filter_upwards [hφ.eventually_mfderiv_apply_eq hω' hd hd' hZ hZ', hφc.eventually hF,
    hφc.eventually hF'] with x hx hFx hFx'
  rw [mvfderiv_comp_apply x hFx' (hφ.contMDiff.mdifferentiable (by simp) x), hx, hFx,
    comp_apply]

/-- **An inclusion is an exact embedding of the domains.** Let `φ : M ↪ M'` be an inclusion with
primitive `h`. If `W ⊆ M` contains no boundary points of `M`, and `φ` carries `W` into the
topological interior of `W' ⊆ M'`, then `φ` is an exact codimension-zero embedding of `W` into `W'`,
with primitive `h`. For Liouville manifolds `M` and `M'`, which have no boundary, this applies to
Liouville domains `W` and `W'` with completions `M` and `M'`. -/
theorem isExactLiouvilleEmbedding [CompleteSpace E]
    (hφ : IsLiouvilleSectorInclusion α α' φ h) {W : Set M} {W' : Set M'}
    (hWM : W ⊆ I.interior M) (hW : MapsTo φ W (interior W')) :
    IsExactLiouvilleEmbedding α W α' W' φ h where
  contMDiff := hφ.contMDiff
  isLocalDiffeomorphOn x :=
    have ⟨_, he⟩ := hφ.isInvertible_mfderiv x
    isLocalDiffeomorphAt_of_mfderiv_eq hφ.contMDiff.contMDiffOn isOpen_univ (mem_univ _)
      (hWM x.property) (by simp) he
  injOn := hφ.isClosedEmbedding.injective.injOn
  mapsTo_interior := hW
  contMDiff_primitive := hφ.contMDiff_primitive
  eventually_mpullback_eq := .of_forall fun x ↦ congrFun hφ.mpullback_eq x

/-- **An inclusion into a Liouville manifold restricts to exact embeddings of Liouville domains.**
Let `φ : M ↪ M'` be an inclusion with primitive `h`, where `M'` is a completion of a Liouville
domain. Then for every compact `W ⊆ M` containing no boundary points of `M`, such as a Liouville
domain in the interior of a sector `M`, there is a Liouville domain `V ⊆ M'` with completion `M'`
such that `φ` is an exact codimension-zero embedding of `W` into `V`, with primitive `h`. -/
theorem exists_isExactLiouvilleEmbedding [T2Space M'] [I'.Boundaryless]
    (hφ : IsLiouvilleSectorInclusion α α' φ h) {W' : Set M'}
    (hW' : IsLiouvilleCompletion ω' α' W') {W : Set M} (hW : IsCompact W)
    (hWM : W ⊆ I.interior M) :
    ∃ V, IsLiouvilleCompletion ω' α' V ∧ IsExactLiouvilleEmbedding α W α' V φ h := by
  obtain ⟨V, hV, hWV⟩ := hW'.exists_subset_interior (hW.image hφ.contMDiff.continuous)
  refine ⟨V, hV, ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact ⟨hφ.contMDiff, fun x ↦ (hM.false x).elim, hφ.isClosedEmbedding.injective.injOn,
      mapsTo_iff_image_subset.2 hWV, hφ.contMDiff_primitive,
      .of_forall (congrFun hφ.mpullback_eq)⟩
  -- `M'` is finite-dimensional, hence so is `M`: the tangent spaces are the model spaces by
  -- definition.
  have := hV.finiteDimensional (φ x)
  obtain ⟨e, -⟩ : ∃ e : E ≃L[ℝ] E', (e : E →L[ℝ] E') = mfderiv I I' φ x :=
    hφ.isInvertible_mfderiv x
  have : FiniteDimensional ℝ E := e.symm.toLinearEquiv.finiteDimensional
  have := FiniteDimensional.completeSpace ℝ E
  exact hφ.isExactLiouvilleEmbedding hWM (mapsTo_iff_image_subset.2 hWV)

end IsLiouvilleSectorInclusion

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Restricting a distribution, as a vector bundle, to an open subset

Let `D` be a `C^n` distribution of rank `k` on a manifold `M`, and let `U` be an open subset of
`M`, with inclusion `ι : U → M`. The restriction of `D` to `U` is its pullback
`D|_U : x ↦ (dι_x)⁻¹ (D x)`, a `C^n` distribution of the same rank
(`TauCeti.IsContMDiffDistribution.comap_mfderiv_subtypeVal`), so it is a vector bundle over `U` in
its own right (`TauCeti.IsContMDiffDistribution.fiberBundle`). As `dι_x` is the identity of the
common tangent space, it restricts to an identification of each fibre `D|_U x` with `D x`
(`TauCeti.distributionOpensEquiv`), sending a vector to the same vector. This file shows that these
identifications match the smooth structures: the bundle `D|_U` is the part of the bundle `D` over
`U`.

A map into the total space of `D|_U` is `C^n` at a point exactly when the same map, read in the
total space of `D`, is (`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_opens_iff`).
Indeed, a map into the total space of either distribution is `C^n` exactly when it is so as a map
into the tangent bundle (`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_mk` and
`TauCeti.IsContMDiffDistribution.contMDiff_totalSpace_inclusion`), and a map into the tangent
bundle of `U` is `C^n` exactly when it is as a map into that of `M`
(`TauCeti.Manifold.contMDiffAt_tangentBundle_opens_iff`).

Consequently the fibrewise identifications form a `C^n` diffeomorphism from the total space of
`D|_U` onto the open subset of the total space of `D` lying over `U`
(`TauCeti.IsContMDiffDistribution.distributionOpensDiffeomorph`). This is the counterpart, for the
distribution itself, of the restriction of its quotient bundle `TM ⧸ D`
(`TauCeti.IsContMDiffDistribution.quotientOpensDiffeomorph`). The Levi form `D → Hom(D, TM ⧸ D)`
restricts along the same fibre identifications
(`TauCeti.distributionLeviForm_distributionOpensEquiv`).

## Main definitions

* `TauCeti.distributionOpensEquiv D x`: the identification `D|_U x ≃ D x`.
* `TauCeti.IsContMDiffDistribution.distributionOpens`: the part of the total space of `D` over `U`,
  as an open subset.
* `TauCeti.IsContMDiffDistribution.distributionOpensDiffeomorph`: the diffeomorphism from the total
  space of `D|_U` onto the part of the total space of `D` over `U`.

## Main results

* `TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_opens_iff`: a map into the total space
  of `D|_U` is `C^n` exactly when it is as a map into that of `D`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (restrictions of vector bundles) and Chapter 19 (distributions).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

section Fibre

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (D : Π x : M, Submodule 𝕜 (TangentSpace I x)) {U : Opens M}

/-- **The fibres of a restriction.** At a point `x` of an open subset `U` of `M`, the fibre
`(dι_x)⁻¹ (D x)` of the restriction of `D` to `U`, the pullback of `D` along the inclusion
`ι : U → M`, is identified with the fibre `D x` by `dι_x`, which is the identity of the common
tangent space. -/
def distributionOpensEquiv (x : U) :
    (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap ≃ₗ[𝕜] D x :=
  (isLocalDiffeomorph_subtype_val (n := 1) x).mfderivRestrictEquiv one_ne_zero
    (D := fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) (D' := D) rfl

/-- The identification of the fibres of a restriction sends a vector to the same vector. -/
@[simp]
theorem coe_distributionOpensEquiv_apply (x : U)
    (u : (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    (distributionOpensEquiv D x u : TangentSpace I (x : M)) = (u : TangentSpace I x) := by
  rw [distributionOpensEquiv, IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply]
  exact Manifold.mfderiv_subtype_val_apply x (u : TangentSpace I x)

/-- The inverse identification of the fibres of a restriction sends a vector to the same
vector. -/
@[simp]
theorem coe_distributionOpensEquiv_symm_apply (x : U) (u : D x) :
    ((distributionOpensEquiv D x).symm u : TangentSpace I x) = (u : TangentSpace I (x : M)) := by
  conv_rhs => rw [← (distributionOpensEquiv D x).apply_symm_apply u]
  rw [coe_distributionOpensEquiv_apply]

end Fibre

namespace IsContMDiffDistribution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  [IsManifold I (n + 1) M] {k : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsContMDiffDistribution I n k D) (U : Opens M)

section Regularity

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **Regularity in the restriction of a distribution.** For an open subset `U` of `M`, a map
`q ↦ (g q, a q)` into the total space of the restriction `D|_U` of `D` to `U` is `C^n` at a point
exactly when the same map, read in the total space of `D` through the identification of fibres
`TauCeti.distributionOpensEquiv`, is. -/
theorem contMDiffAt_totalSpace_opens_iff {g : N → U}
    {a : Π q, (D (g q)).comap (mfderiv I I (Subtype.val : U → M) (g q)).toLinearMap} {q : N} :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    ContMDiffAt J (I.prod 𝓘(𝕜, Fin k → 𝕜)) n
        (fun q ↦ (⟨g q, a q⟩ : TotalSpace (Fin k → 𝕜) fun x : U ↦
          (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap)) q ↔
      ContMDiffAt J (I.prod 𝓘(𝕜, Fin k → 𝕜)) n
        (fun q ↦ (⟨(g q : M), distributionOpensEquiv D (g q) (a q)⟩ :
          TotalSpace (Fin k → 𝕜) fun x : M ↦ D x)) q := by
  let := (hD.comap_mfderiv_subtypeVal U).fiberBundle
  let := hD.fiberBundle
  -- Both sides are equivalent to the regularity of `q ↦ (g q, a q)` in the tangent bundle, of `U`
  -- or of `M`, which agree by `Manifold.contMDiffAt_tangentBundle_opens_iff`.
  constructor
  · intro h
    have hT := Manifold.contMDiffAt_tangentBundle_opens_iff.1
      ((hD.comap_mfderiv_subtypeVal U).contMDiff_totalSpace_inclusion.contMDiffAt.comp q h)
    refine (hD.contMDiffAt_totalSpace_mk hT
      (fun q ↦ by simpa using (distributionOpensEquiv D (g q) (a q)).property)
      ).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
    exact congrArg (TotalSpace.mk (g q : M)) (Subtype.ext (coe_distributionOpensEquiv_apply D _ _))
  · intro h
    have hT := Manifold.contMDiffAt_tangentBundle_opens_iff.2
      (hD.contMDiff_totalSpace_inclusion.contMDiffAt.comp q h)
    refine ((hD.comap_mfderiv_subtypeVal U).contMDiffAt_totalSpace_mk hT
      (fun q ↦ by simpa using (a q).property)).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
    exact congrArg (TotalSpace.mk (g q)) (Subtype.ext (by simp))

end Regularity

/-! ### The restriction of the bundle -/

section Diffeomorph

/-- The part of the total space of a distribution `D` lying over an open subset `U` of `M`, as an
open subset. -/
def distributionOpens :
    letI := hD.fiberBundle
    Opens (TotalSpace (Fin k → 𝕜) fun x : M ↦ D x) :=
  letI := hD.fiberBundle
  ⟨TotalSpace.proj ⁻¹' (U : Set M), U.isOpen.preimage (FiberBundle.continuous_proj _ _)⟩

omit [IsManifold I (n + 1) M] in
/-- A vector of `D` lies over `U` exactly when its base point does. -/
@[simp]
theorem mem_distributionOpens {p : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x} :
    p ∈ hD.distributionOpens U ↔ p.proj ∈ U :=
  Iff.rfl

/-- **The restriction of a distribution is the restriction of its bundle.** For an open subset `U`
of `M`, the identification of fibres `TauCeti.distributionOpensEquiv` is a `C^n` diffeomorphism from
the total space of the restriction `D|_U` of `D` to `U` onto the part of the total space of `D`
lying over `U`, covering the inclusion of `U`. -/
def distributionOpensDiffeomorph :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    TotalSpace (Fin k → 𝕜) (fun x : U ↦
        (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) ≃ₘ^n⟮
      I.prod 𝓘(𝕜, Fin k → 𝕜), I.prod 𝓘(𝕜, Fin k → 𝕜)⟯ hD.distributionOpens U :=
  letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
  letI := hD.fiberBundle
  { toFun p := ⟨⟨p.proj, distributionOpensEquiv D p.proj p.snd⟩, p.proj.property⟩
    invFun p := ⟨⟨p.val.proj, p.property⟩,
      (distributionOpensEquiv D ⟨p.val.proj, p.property⟩).symm p.val.snd⟩
    left_inv p :=
      congrArg (TotalSpace.mk p.proj) ((distributionOpensEquiv D p.proj).symm_apply_apply _)
    right_inv p := Subtype.ext <| congrArg (TotalSpace.mk p.val.proj)
      ((distributionOpensEquiv D ⟨p.val.proj, p.property⟩).apply_symm_apply _)
    contMDiff_toFun := by
      intro p
      refine (ContMDiffAt.subtypeVal_comp_iff _ _ p).1 ?_
      exact (hD.contMDiffAt_totalSpace_opens_iff U
        (J := I.prod 𝓘(𝕜, Fin k → 𝕜)) (g := TotalSpace.proj) (a := TotalSpace.snd) (q := p)).1
        contMDiffAt_id
    contMDiff_invFun := by
      intro p
      refine (hD.contMDiffAt_totalSpace_opens_iff U).2 ?_
      refine contMDiff_subtypeVal.contMDiffAt.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
      exact congrArg (TotalSpace.mk p.val.proj)
        ((distributionOpensEquiv D ⟨p.val.proj, p.property⟩).apply_symm_apply _) }

variable {hD U}

/-- The diffeomorphism from the total space of `D|_U` onto the part of `D` over `U` covers the
inclusion of `U` and is `TauCeti.distributionOpensEquiv` on each fibre. -/
theorem coe_distributionOpensDiffeomorph_apply
    (p : TotalSpace (Fin k → 𝕜) fun x : U ↦
      (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U p : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x) =
      ⟨p.proj, distributionOpensEquiv D p.proj p.snd⟩ :=
  (rfl)

/-- The diffeomorphism from the total space of `D|_U` onto the part of `D` over `U` covers the
inclusion of `U`. -/
@[simp]
theorem proj_distributionOpensDiffeomorph
    (p : TotalSpace (Fin k → 𝕜) fun x : U ↦
      (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U p : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x).proj =
      p.proj :=
  (rfl)

/-- The inverse of the diffeomorphism from the total space of `D|_U` onto the part of `D` over `U`
is the inverse of `TauCeti.distributionOpensEquiv` on each fibre. -/
theorem distributionOpensDiffeomorph_symm_apply :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    ∀ p : hD.distributionOpens U, (hD.distributionOpensDiffeomorph U).symm p =
      ⟨⟨p.val.proj, (hD.mem_distributionOpens U).1 p.property⟩,
        (distributionOpensEquiv D ⟨p.val.proj, (hD.mem_distributionOpens U).1 p.property⟩).symm
          p.val.snd⟩ :=
  fun _ ↦ rfl

/-- The inverse of the diffeomorphism from the total space of `D|_U` onto the part of `D` over `U`
covers the inverse of the inclusion of `U`. -/
theorem proj_distributionOpensDiffeomorph_symm :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    ∀ p : hD.distributionOpens U,
      ((hD.distributionOpensDiffeomorph U).symm p).proj =
        ⟨p.val.proj, (hD.mem_distributionOpens U).1 p.property⟩ :=
  fun _ ↦ rfl

/-- The diffeomorphism from the total space of `D|_U` onto the part of `D` over `U` sends a vector
`u` of `D|_U` over `x ∈ U` to its image under `TauCeti.distributionOpensEquiv`. -/
@[simp]
theorem coe_distributionOpensDiffeomorph_mk (x : U)
    (u : (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U ⟨x, u⟩ : TotalSpace (Fin k → 𝕜) fun x : M ↦ D x) =
      ⟨x, distributionOpensEquiv D x u⟩ :=
  coe_distributionOpensDiffeomorph_apply _

/-- The inverse of the diffeomorphism from the total space of `D|_U` onto the part of `D` over `U`
sends a vector `u` of `D` over `x ∈ U` to its preimage under `TauCeti.distributionOpensEquiv`. -/
@[simp]
theorem distributionOpensDiffeomorph_symm_mk (x : U) (u : D x) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := hD.fiberBundle
    (hD.distributionOpensDiffeomorph U).symm ⟨⟨x, u⟩, (hD.mem_distributionOpens U).2 x.property⟩ =
      ⟨x, (distributionOpensEquiv D x).symm u⟩ :=
  distributionOpensDiffeomorph_symm_apply _

end Diffeomorph

end IsContMDiffDistribution

end TauCeti

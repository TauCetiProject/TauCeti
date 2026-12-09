/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Levi.Bundle
public import TauCeti.Geometry.Manifold.Distribution.Opens
public import TauCeti.Geometry.Manifold.Distribution.Quotient.Opens
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The Levi form of the restriction of a distribution to an open subset

Let `D` be a `C^n` distribution of rank `k`, with `1 ≤ n`, on a manifold `M`, and let `U` be an
open subset of `M`, with inclusion `ι : U → M`. The restriction of `D` to `U` is its pullback
`D|_U : x ↦ (dι_x)⁻¹ (D x)` (`TauCeti.IsContMDiffDistribution.comap_mfderiv_subtypeVal`). Its fibres
and normal spaces are identified with those of `D` by `dι_x`, the identity of the common tangent
space: `D|_U x ≃ D x` (`TauCeti.distributionOpensEquiv`) and `T_x U ⧸ D|_U x ≃ T_x M ⧸ D x`
(`TauCeti.quotientOpensEquiv`). These identifications are smooth in `x`: they are the
diffeomorphisms of total spaces `TauCeti.IsContMDiffDistribution.distributionOpensDiffeomorph` and
`TauCeti.IsContMDiffDistribution.quotientOpensDiffeomorph`, which exhibit the bundles `D|_U` and
`TU ⧸ D|_U` as the parts of `D` and `TM ⧸ D` over `U`.

This file shows that the Levi form `L_D x : D x × D x → T_x M ⧸ D x`
(`TauCeti.distributionLeviForm`) restricts along these identifications: the Levi form of `D|_U` at
`x ∈ U` is the Levi form of `D` at `x`
(`TauCeti.distributionLeviForm_distributionOpensEquiv`). This is the naturality of the Levi form
under local diffeomorphisms (`TauCeti.distributionLeviForm_mfderivRestrictEquiv`) for the inclusion
`ι`. Hence the line-valued Levi form of a contact structure on `M` restricts to that of its
restriction to `U`, which is again a contact structure
(`TauCeti.IsContactDistribution.comap_mfderiv_subtypeVal`).

At the level of bundles, the Levi form of `D|_U` is a `C^n` isomorphism of vector bundles
`D|_U ≅ Hom(D|_U, TU ⧸ D|_U)` exactly when the Levi form of `D` is nondegenerate at every point of
`U` (`TauCeti.exists_bundleDiffeomorph_distributionLeviFormL_comap_mfderiv_subtypeVal_iff`). No
condition is imposed off `U`: a distribution whose Levi form is nondegenerate on an open set has
the bundle isomorphism `D|_U ≅ Hom(D|_U, TU ⧸ D|_U)` over that set. For a real hyperplane field
(corank `r = 1`), such as a contact structure on `U`, the target `TU ⧸ D|_U` is the contact line.

## Main results

* `TauCeti.distributionLeviForm_distributionOpensEquiv`: the Levi form of the restriction of `D`
  to `U` is the Levi form of `D`, read through the identifications of fibres and normal spaces.
* `TauCeti.distributionLeviForm_comp_subtypeVal`: the same for the pointwise restriction
  `y ↦ D y`, with no identifications.
* `TauCeti.exists_bundleDiffeomorph_distributionLeviFormL_comap_mfderiv_subtypeVal_iff`: the Levi
  form of `D|_U` is a bundle isomorphism `D|_U ≅ Hom(D|_U, TU ⧸ D|_U)` exactly when the Levi form
  of `D` is nondegenerate on `U`.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Chapter 1 (contact structures as maximally non-integrable hyperplane fields).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 19
  (distributions and their restrictions to open subsets).
-/

public section

noncomputable section

open Function Bundle Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {n : ℕ∞ω} {k : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {U : Opens M}

/-- **The Levi form of a restriction.** Let `D` be a `C^n` distribution of rank `k`, with
`1 ≤ n`, and let `U` be an open subset of `M`. At `x ∈ U`, the Levi form of `D` on the vectors
`u, v ∈ D x` is the image of the Levi form of the restriction `D|_U` of `D` to `U` on the same
vectors, under the identification `T_x U ⧸ D|_U x ≃ T_x M ⧸ D x` (`TauCeti.quotientOpensEquiv`).
The vectors are read in `D|_U x` and in `D x` through `TauCeti.distributionOpensEquiv`. -/
theorem distributionLeviForm_distributionOpensEquiv (hD : IsContMDiffDistribution I n k D)
    (hn : 1 ≤ n) (x : U) (u v : (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    distributionLeviForm D x (distributionOpensEquiv D x u) (distributionOpensEquiv D x v) =
      quotientOpensEquiv D x (distributionLeviForm
        (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x u v) := by
  let DU : Π y : U, Submodule 𝕜 (TangentSpace I y) := fun y ↦
    (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap
  have hf := isLocalDiffeomorph_subtype_val (I := I) (n := 2) (U := U) x
  -- The general naturality under local diffeomorphisms, for the inclusion of `U`, uses the
  -- differential `dι_x` at smoothness `2`; it gives the same identifications as at smoothness `1`.
  have h := distributionLeviForm_mfderivRestrictEquiv hD hn hf le_rfl (D := DU)
    (.of_forall fun _ ↦ rfl) u v
  have he (w : DU x) :
      hf.mfderivRestrictEquiv (D := DU) (D' := D) two_ne_zero rfl w =
        distributionOpensEquiv D x w := by
    refine Subtype.ext ?_
    rw [IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, coe_distributionOpensEquiv_apply]
    exact Manifold.mfderiv_subtype_val_apply x (w : TangentSpace I x)
  have hq (a : TangentSpace I x ⧸ DU x) :
      hf.mfderivQuotientEquiv (D := DU) (D' := D) two_ne_zero rfl a =
        quotientOpensEquiv D x a := by
    induction a using Submodule.Quotient.induction_on with
    | H w =>
      rw [IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, quotientOpensEquiv_mk]
      exact congrArg Submodule.Quotient.mk (Manifold.mfderiv_subtype_val_apply x w)
  rw [he, he, hq] at h
  exact h

/-- **The Levi form of a restriction, pointwise form.** At a point `x` of an open subset `U` of
`M`, the Levi form of the restriction `y ↦ D y` of a `C^n` distribution `D`, with `1 ≤ n`, is the
Levi form of `D`. It reads `D x` in the tangent space of `U`, which is that of `M` by definition of
`TangentSpace`, so no identification of fibres or of normal spaces is needed; the pullback form
`TauCeti.distributionLeviForm_distributionOpensEquiv` is the one stated through them. -/
theorem distributionLeviForm_comp_subtypeVal (hD : IsContMDiffDistribution I n k D) (hn : 1 ≤ n)
    (x : U) (u v : D x) :
    distributionLeviForm (I := I) (fun y : U ↦ D y) x u v = distributionLeviForm D x u v := by
  have hDU : ∀ᶠ z in 𝓝 x, (fun y : U ↦ D y) z =
      (D z).comap (mfderiv I I (Subtype.val : U → M) z).toLinearMap :=
    .of_forall fun z ↦ (Submodule.comap_mfderiv_subtype_val _).symm
  have hf := isLocalDiffeomorph_subtype_val (I := I) (n := 2) (U := U) x
  have h := distributionLeviForm_mfderivRestrictEquiv hD hn hf le_rfl hDU u v
  -- The differential of the inclusion is the identity of the common tangent space.
  have he (w : D x) : hf.mfderivRestrictEquiv (D := fun y : U ↦ D y) (D' := D) two_ne_zero
      hDU.self_of_nhds w = w :=
    Subtype.ext ((hf.coe_mfderivRestrictEquiv_apply (D := fun y : U ↦ D y) (D' := D) _ _ w).trans
      (Manifold.mfderiv_subtype_val_apply x _))
  rw [he, he] at h
  rw [h]
  induction distributionLeviForm (I := I) (fun y : U ↦ D y) x u v using
    Submodule.Quotient.induction_on with
  | H w =>
    refine Eq.trans ?_
      (hf.mfderivQuotientEquiv_mk (D := fun y : U ↦ D y) (D' := D) _ _ w).symm
    exact congrArg Submodule.Quotient.mk (Manifold.mfderiv_subtype_val_apply x w).symm

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

/-- **The Levi form of a restriction is a bundle isomorphism exactly over a nondegenerate set.**
Let `D` be a `C^(n+1)` distribution of rank `k` on a manifold of dimension `k + r`, and let `U` be
an open subset of `M`. The map of total spaces `D|_U → Hom(D|_U, TU ⧸ D|_U)`,
`(x, u) ↦ (x, L_(D|_U) x (u, ·))`, given by the Levi form of the restriction `D|_U` of `D` to
`U`, is a `C^n` diffeomorphism, that is a `C^n` isomorphism of vector bundles, exactly when the
Levi form of `D` is nondegenerate at every point of `U`. For a hyperplane field (`r = 1`) whose
Levi form is nondegenerate on `U`, this identifies `D|_U` with the Hom bundle into its contact
line. -/
theorem exists_bundleDiffeomorph_distributionLeviFormL_comap_mfderiv_subtypeVal_iff
    [IsManifold I (n + 1 + 1) M] {r : ℕ} (hD : IsContMDiffDistribution I (n + 1) k D)
    (hr : k + r = finrank 𝕜 E) (U : Opens M) :
    letI := (hD.comap_mfderiv_subtypeVal U).fiberBundle
    letI := (hD.comap_mfderiv_subtypeVal U).vectorBundle
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toVectorBundle
    (∃ Φ : TotalSpace (Fin k → 𝕜) (fun x : U ↦
          (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) ≃ₘ^n⟮
        I.prod 𝓘(𝕜, Fin k → 𝕜), I.prod 𝓘(𝕜, (Fin k → 𝕜) →L[𝕜] (Fin r → 𝕜))⟯
        TotalSpace ((Fin k → 𝕜) →L[𝕜] (Fin r → 𝕜)) (fun x : U ↦
          (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap →L[𝕜]
            TangentSpace I x ⧸ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap),
      ⇑Φ = fun p ↦ TotalSpace.mk' ((Fin k → 𝕜) →L[𝕜] (Fin r → 𝕜))
        (E := fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap →L[𝕜]
          TangentSpace I x ⧸ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap)
        p.proj (distributionLeviFormL
          (fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap)
          p.proj p.snd)) ↔
      ∀ x ∈ U, Bijective (distributionLeviForm D x) := by
  rw [exists_bundleDiffeomorph_distributionLeviFormL_iff (hD.comap_mfderiv_subtypeVal U) hr,
    Subtype.forall]
  refine forall₂_congr fun x hx ↦ ?_
  exact (bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt (hD.of_le le_add_self)
    (by simp) (isLocalDiffeomorph_subtype_val (n := 2) ⟨x, hx⟩) le_rfl
    (.of_forall fun _ ↦ rfl)).symm

end TauCeti

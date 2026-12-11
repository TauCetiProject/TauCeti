/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Annihilator
public import TauCeti.Geometry.Manifold.Distribution.Coorientation.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Restricting the annihilator bundle `D⁰` to an open subset

Let `D` be a smooth (`C^∞`) distribution of rank `k` on a manifold `M` of dimension `k + r`, and
let `U` be an open subset of `M`, with inclusion `ι : U → M`. The restriction of `D` to `U` is its
pullback `D|_U : x ↦ (dι_x)⁻¹ (D x)`, a smooth distribution of the same rank
(`TauCeti.IsContMDiffDistribution.comap_mfderiv_subtypeVal`), so it has its own annihilator bundle
`(D|_U)⁰ ⊆ T*U` (`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle`). As `dι_x` identifies
`T_x U` with `T_x M`, composing with its inverse identifies each annihilator `(D|_U)⁰_x` with
`D⁰_x` (`TauCeti.CotangentBundle.annihilatorOpensEquiv`). This file shows that these
identifications match the smooth structures: `(D|_U)⁰` is the part of `D⁰` over `U`.

The fibrewise identifications form a smooth diffeomorphism from `(D|_U)⁰` onto the open subset
`TauCeti.CotangentBundle.annihilatorOpens` of `D⁰` lying over `U`
(`TauCeti.IsContMDiffDistribution.annihilatorOpensDiffeomorph`). Read in the cotangent bundles,
it is the canonical inclusion `T*U → T*M` of covectors of an open subset
(`TauCeti.CotangentBundle.openInclusion`): the square formed by the two annihilator inclusions
commutes (`TauCeti.IsContMDiffDistribution.annihilatorInclusion_annihilatorOpensDiffeomorph`).
Smoothness in both directions follows, because the annihilator inclusions are smooth embeddings
(`TauCeti.IsContMDiffDistribution.isSmoothEmbedding_annihilatorInclusion`) and a map into `T*U` is
smooth exactly when it is after the inclusion into `T*M`
(`TauCeti.CotangentBundle.contMDiffAt_openInclusion_iff`). Over `ℝ`, the inverse of each fibrewise
identification is the pullback of annihilating covectors along the inclusion of `U`
(`TauCeti.CotangentBundle.annihilatorOpensEquiv_symm_eq_annihilatorPullback`).

The identification intertwines the lifts of diffeomorphisms to annihilators
(`Diffeomorph.annihilatorMap`, `Diffeomorph.annihilatorLift`): if a diffeomorphism `Φ : M → N`
carrying `D` onto `D'` restricts to a diffeomorphism `Ψ` from `U` onto an open subset `U'` of `N`,
then the lift of `Ψ` to `(D|_U)⁰ → (D'|_U')⁰` is the restriction of the lift of `Φ` to
`D⁰ → D'⁰` (`Diffeomorph.annihilatorMap_mk_annihilatorOpensEquiv`, and for the smooth bundle
isomorphisms `TauCeti.IsContMDiffDistribution.coe_annihilatorOpensDiffeomorph_annihilatorLift`).

For a contact structure `ξ` the annihilator bundle is the annihilator line `ξ⁰`, whose complement
of the zero section is the symplectization of `ξ`; so the annihilator line of the restriction of
`ξ` to an open subset is the restriction of the annihilator line. The companion statement for the
quotient bundle `TM ⧸ D` is `TauCeti.IsContMDiffDistribution.quotientOpensDiffeomorph`.

## Main definitions

* `TauCeti.CotangentBundle.annihilatorOpensEquiv D x`: the identification
  `(D|_U)⁰_x ≃ D⁰_x`, `p ↦ p ∘ (dι_x)⁻¹`.
* `TauCeti.CotangentBundle.annihilatorOpens D P U`: the part of the annihilator bundle `D⁰` over
  `U`, as an open subset of its total space.
* `TauCeti.IsContMDiffDistribution.annihilatorOpensDiffeomorph`: the smooth diffeomorphism from
  `(D|_U)⁰` onto the part of `D⁰` over `U`.

## Main results

* `TauCeti.IsContMDiffDistribution.annihilatorInclusion_annihilatorOpensDiffeomorph`: in the
  cotangent bundles, the diffeomorphism is the canonical inclusion `T*U → T*M`.
* `Diffeomorph.annihilatorMap_mk_annihilatorOpensEquiv`,
  `TauCeti.IsContMDiffDistribution.coe_annihilatorOpensDiffeomorph_annihilatorLift`: restriction to
  open subsets commutes with the lifts of diffeomorphisms to annihilators.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (restrictions of vector bundles), Chapter 11 (covectors) and Chapter 19 (annihilators of
  distributions).
* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008, Section 1.1
  (the annihilator line of a contact structure).
-/

public section

noncomputable section

open Bundle Function Module TopologicalSpace
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti

namespace CotangentBundle

/-! ### The fibrewise identification -/

section Fibre

variable (D : Π x : M, Submodule 𝕜 (TangentSpace I x)) {U : Opens M}

/-- The inverse of the identification `T_x U ≃ T_x M` undoes the differential of the inclusion of
`U`, which is that identification (`Manifold.mfderiv_subtype_val`). -/
private theorem tangentSpaceOpenEquiv_symm_mfderiv_subtype_val (x : U) (v : TangentSpace I x) :
    (Manifold.tangentSpaceOpenEquiv (I := I) x).symm (mfderiv I I (Subtype.val : U → M) x v) =
      v := by
  rw [Manifold.mfderiv_subtype_val]
  exact (Manifold.tangentSpaceOpenEquiv (I := I) x).symm_apply_apply v

/-- The differential of the inclusion of `U` undoes the inverse of the identification
`T_x U ≃ T_x M`, which is that differential (`Manifold.mfderiv_subtype_val`). -/
private theorem mfderiv_subtype_val_tangentSpaceOpenEquiv_symm (x : U)
    (w : TangentSpace I (x : M)) :
    mfderiv I I (Subtype.val : U → M) x ((Manifold.tangentSpaceOpenEquiv (I := I) x).symm w) =
      w := by
  rw [Manifold.mfderiv_subtype_val]
  exact (Manifold.tangentSpaceOpenEquiv (I := I) x).apply_symm_apply w

/-- **The annihilators of a restriction.** At a point `x` of an open subset `U` of `M`, composing
with the inverse of the differential of the inclusion `ι : U → M`, which identifies `T_x U` with
`T_x M`, sends a covector annihilating the restriction `(dι_x)⁻¹ (D x)` of `D` to `U` to a covector
annihilating `D x`. Its inverse composes with `dι_x`. -/
def annihilatorOpensEquiv (x : U) :
    annihilatorSpace I (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
      x ≃ₗ[𝕜] annihilatorSpace I D (x : M) where
  toFun p := ⟨(p : TangentSpace I x →L[𝕜] 𝕜) ∘L
      (Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap, by
    rw [mem_annihilatorSpace_iff]
    refine fun w hw ↦ mem_annihilatorSpace_iff.1 p.property _ ?_
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    exact (mfderiv_subtype_val_tangentSpaceOpenEquiv_symm x w).symm ▸ hw⟩
  invFun q := ⟨(q : TangentSpace I (x : M) →L[𝕜] 𝕜) ∘L mfderiv I I (Subtype.val : U → M) x, by
    rw [mem_annihilatorSpace_iff]
    exact fun v hv ↦ mem_annihilatorSpace_iff.1 q.property _ hv⟩
  map_add' p q := Subtype.ext (ContinuousLinearMap.add_comp _ _ _)
  map_smul' c p := Subtype.ext (ContinuousLinearMap.smul_comp _ _ _)
  left_inv p := Subtype.ext <| ContinuousLinearMap.ext fun v ↦
    congrArg (p : TangentSpace I x →L[𝕜] 𝕜) (tangentSpaceOpenEquiv_symm_mfderiv_subtype_val x v)
  right_inv q := Subtype.ext <| ContinuousLinearMap.ext fun w ↦
    congrArg (q : TangentSpace I (x : M) →L[𝕜] 𝕜)
      (mfderiv_subtype_val_tangentSpaceOpenEquiv_symm x w)

/-- The covector of `D⁰_x` given by `p ∈ (D|_U)⁰_x` is `p` composed with the inverse of the
identification `T_x U ≃ T_x M`. -/
theorem coe_annihilatorOpensEquiv_apply (x : U)
    (p : annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) :
    (annihilatorOpensEquiv D x p : TangentSpace I (x : M) →L[𝕜] 𝕜) =
      (p : TangentSpace I x →L[𝕜] 𝕜) ∘L
        (Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap :=
  (rfl)

/-- The covector of `(D|_U)⁰_x` given by `q ∈ D⁰_x` is `q` composed with the differential of the
inclusion of `U`. -/
theorem coe_annihilatorOpensEquiv_symm_apply (x : U) (q : annihilatorSpace I D (x : M)) :
    ((annihilatorOpensEquiv D x).symm q : TangentSpace I x →L[𝕜] 𝕜) =
      (q : TangentSpace I (x : M) →L[𝕜] 𝕜) ∘L mfderiv I I (Subtype.val : U → M) x :=
  (rfl)

/-- **The identification `(D|_U)⁰_x ≃ D⁰_x` preserves the pairing with tangent vectors:** the
covector given by `p` takes at `dι_x v` the value of `p` at `v`. -/
theorem annihilatorOpensEquiv_apply_mfderiv (x : U)
    (p : annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x)
    (v : TangentSpace I x) :
    (annihilatorOpensEquiv D x p : TangentSpace I (x : M) →L[𝕜] 𝕜)
        (mfderiv I I (Subtype.val : U → M) x v) = (p : TangentSpace I x →L[𝕜] 𝕜) v :=
  congrArg (p : TangentSpace I x →L[𝕜] 𝕜) (tangentSpaceOpenEquiv_symm_mfderiv_subtype_val x v)

/-- The covector of `(D|_U)⁰_x` given by `q ∈ D⁰_x` takes at `v` the value of `q` at `dι_x v`. -/
@[simp]
theorem annihilatorOpensEquiv_symm_apply_apply (x : U) (q : annihilatorSpace I D (x : M))
    (v : TangentSpace I x) :
    ((annihilatorOpensEquiv D x).symm q : TangentSpace I x →L[𝕜] 𝕜) v =
      (q : TangentSpace I (x : M) →L[𝕜] 𝕜) (mfderiv I I (Subtype.val : U → M) x v) :=
  (rfl)

/-- Over `ℝ`, the inverse of the identification `(D|_U)⁰_x ≃ D⁰_x` is the pullback of annihilating
covectors along the inclusion of `U` (`IsLocalDiffeomorphAt.annihilatorPullback`), which composes
with `dι_x`. The identification itself is stated over any field and through the identification
`Manifold.tangentSpaceOpenEquiv` of tangent spaces, which `TauCeti.CotangentBundle.openInclusion`
also uses. -/
theorem annihilatorOpensEquiv_symm_eq_annihilatorPullback {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (D : Π x : M, Submodule ℝ (TangentSpace I x)) {U : Opens M} {x : U}
    {n : WithTop ℕ∞} (hf : IsLocalDiffeomorphAt I I n (Subtype.val : U → M) x) (hn : n ≠ 0) :
    (annihilatorOpensEquiv D x).symm = hf.annihilatorPullback hn rfl :=
  LinearEquiv.ext fun q ↦ Subtype.ext ((coe_annihilatorOpensEquiv_symm_apply D x q).trans
    (hf.coe_annihilatorPullback_apply hn rfl q).symm)

/-- **In the cotangent bundles, `(D|_U)⁰_x ≃ D⁰_x` is the inclusion `T*U → T*M`.** The covector
of `D⁰` given by `p ∈ (D|_U)⁰`, read in `T*M`, is the covector `p` of `T*U` extended to `T*M` by
`TauCeti.CotangentBundle.openInclusion`. -/
theorem annihilatorInclusion_mk_annihilatorOpensEquiv {P : Type*}
    (z : TotalSpace P fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) :
    annihilatorInclusion I D P ⟨z.proj, annihilatorOpensEquiv D z.proj z.snd⟩ =
      openInclusion U (annihilatorInclusion I _ P z) := by
  rw [annihilatorInclusion_apply, openInclusion_def, annihilatorInclusion_proj,
    annihilatorInclusion_snd]
  rfl

end Fibre

/-! ### The part of the annihilator bundle over an open subset -/

section Opens

variable [IsManifold I 1 M] (D : Π x : M, Submodule 𝕜 (TangentSpace I x)) (P : Type*)

/-- The part of the annihilator bundle `D⁰` lying over an open subset `U` of `M`, as an open subset
of its total space, with the topology of a subspace of `T*M`. The model-fibre parameter `P` of
`Bundle.TotalSpace` plays no role. -/
def annihilatorOpens (U : Opens M) : Opens (TotalSpace P fun x ↦ annihilatorSpace I D x) :=
  ⟨TotalSpace.proj ⁻¹' (U : Set M), U.isOpen.preimage <| by
    rw [show (TotalSpace.proj : TotalSpace P (fun x ↦ annihilatorSpace I D x) → M) =
      TotalSpace.proj ∘ annihilatorInclusion I D P from
        funext fun z ↦ (annihilatorInclusion_proj I D P z).symm]
    exact (FiberBundle.continuous_proj (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜)).comp
      (isEmbedding_annihilatorInclusion I D P).continuous⟩

variable {D P} in
/-- A covector of `D⁰` lies over `U` exactly when its base point does. -/
@[simp]
theorem mem_annihilatorOpens {U : Opens M} {z : TotalSpace P fun x ↦ annihilatorSpace I D x} :
    z ∈ annihilatorOpens D P U ↔ z.proj ∈ U :=
  Iff.rfl

end Opens

end CotangentBundle

end TauCeti

/-! ### Naturality of the fibrewise identification under diffeomorphisms -/

namespace Diffeomorph

open TauCeti TauCeti.CotangentBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {U : Opens M} {U' : Opens N}
  {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {D' : Π y : N, Submodule 𝕜 (TangentSpace J y)}
  (P : Type*)

/-- **The identification `(D|_U)⁰ ≃ D⁰|_U` commutes with the lifts of diffeomorphisms to
annihilators.** Let a diffeomorphism `Φ : M → N` carry `D` onto `D'` and restrict to a
diffeomorphism `Ψ` from an open subset `U` of `M` onto an open subset `U'` of `N`. Lifting a
covector of `(D|_U)⁰` by `Ψ` and reading it in `D'⁰` gives the same covector as reading it in `D⁰`
and lifting it by `Φ`. -/
theorem annihilatorMap_mk_annihilatorOpensEquiv (Φ : M ≃ₘ⟮I, J⟯ N)
    (hΦD : ∀ x v, v ∈ D x ↔ mfderiv I J Φ x v ∈ D' (Φ x)) (Ψ : U ≃ₘ⟮I, J⟯ U')
    (hΨ : Subtype.val ∘ Ψ = Φ ∘ Subtype.val)
    (z : TotalSpace P fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) :
    Φ.annihilatorMap P hΦD ⟨z.proj, annihilatorOpensEquiv D z.proj z.snd⟩ =
      ⟨(Ψ.annihilatorMap P (mem_comap_mfderiv_subtypeVal_iff_of_comp_eq D hΦD hΨ) z).proj,
        annihilatorOpensEquiv D' _
          (Ψ.annihilatorMap P (mem_comap_mfderiv_subtypeVal_iff_of_comp_eq D hΦD hΨ) z).snd⟩ := by
  refine totalSpace_annihilatorSpace_ext (by simpa using (congrFun hΨ z.proj).symm) fun w ↦ ?_
  -- `Ψ⁻¹` is the restriction of `Φ⁻¹`, so the inverse differentials of `Ψ` at `Ψ x` and of `Φ` at
  -- the same point of `N` agree on the common model space.
  have hΨs : Subtype.val ∘ Ψ.symm = Φ.symm ∘ Subtype.val :=
    funext fun y ↦ Φ.injective <| (congrFun hΨ (Ψ.symm y)).symm.trans (by simp)
  have hd : ∀ {y : N}, ((Ψ z.proj : U') : N) = y → ∀ v : TangentSpace J y,
      mfderiv J I Ψ.symm (Ψ z.proj) v = mfderiv J I Φ.symm y v := by
    rintro y rfl v
    exact Manifold.mfderiv_apply_of_subtype_val_comp_eq (I := J) (I' := I) hΨs v
  -- Both sides evaluate `z` on the image of `w` under these inverse differentials.
  have hΨD := mem_comap_mfderiv_subtypeVal_iff_of_comp_eq D hΦD hΨ
  have hw := (Manifold.tangentSpaceOpenEquiv_symm_apply (I := J) (Ψ.annihilatorMap P
    (D' := fun y : U' ↦ (D' y).comap (mfderiv J J (Subtype.val : U' → N) y).toLinearMap) hΨD
      z).proj w).symm
  refine (annihilatorMap_snd_apply P Φ hΦD _ w).trans <| (congrArg
    (z.snd : TangentSpace I z.proj →L[𝕜] 𝕜) (((Manifold.tangentSpaceOpenEquiv_symm_apply z.proj
      _).trans (hd (y := Φ z.proj) (by simpa using congrFun hΨ z.proj) w).symm).trans
      (congrArg _ hw))).trans ?_
  exact (annihilatorMap_snd_apply P Ψ hΨD z _).symm

end Diffeomorph

namespace TauCeti

open CotangentBundle


namespace IsContMDiffDistribution

/-! ### The restriction of the annihilator bundle -/

variable [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 E] [IsManifold I ∞ M] {k r : ℕ}
  {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}

/-- `C^(∞ + 1)` charts, needed by the annihilator bundle construction of
`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle` at smoothness `∞`. -/
local instance instIsManifoldAnnihilatorOpens : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

variable (hD : IsContMDiffDistribution I ∞ k D) (hr : k + r = finrank 𝕜 E) (U : Opens M)

/-- **The annihilator bundle of a restriction is the restriction of the annihilator bundle.** For
an open subset `U` of `M`, the identifications `TauCeti.CotangentBundle.annihilatorOpensEquiv`
form a smooth diffeomorphism from the annihilator bundle `(D|_U)⁰` of the restriction of `D` to
`U` onto the part of `D⁰` lying over `U`, covering the inclusion of `U`. -/
def annihilatorOpensDiffeomorph :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    TotalSpace (Fin r → 𝕜) (fun x : U ↦ annihilatorSpace I
        (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) ≃ₘ⟮
      I.prod 𝓘(𝕜, Fin r → 𝕜), I.prod 𝓘(𝕜, Fin r → 𝕜)⟯ annihilatorOpens D (Fin r → 𝕜) U :=
  letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
  letI := hD.annihilatorFiberBundle hr
  { toFun z := ⟨⟨z.proj, annihilatorOpensEquiv D z.proj z.snd⟩, z.proj.property⟩
    invFun z := ⟨⟨z.val.proj, z.property⟩,
      (annihilatorOpensEquiv D ⟨z.val.proj, z.property⟩).symm z.val.snd⟩
    left_inv z := congrArg (TotalSpace.mk z.proj)
      ((annihilatorOpensEquiv D z.proj).symm_apply_apply _)
    right_inv z := Subtype.ext <| congrArg (TotalSpace.mk z.val.proj)
      ((annihilatorOpensEquiv D ⟨z.val.proj, z.property⟩).apply_symm_apply _)
    contMDiff_toFun := by
      refine (ContMDiff.subtypeVal_comp_iff _ _).1 <|
        (hD.isSmoothEmbedding_annihilatorInclusion hr).contMDiff_iff_comp.2 ?_
      -- In `T*M`, the map is the inclusion `T*U → T*M` after the inclusion `(D|_U)⁰ → T*U`.
      exact ((contMDiff_openInclusion U).comp
        ((hD.comap_mfderiv_subtypeVal U).contMDiff_annihilatorInclusion hr)).congr
          (annihilatorInclusion_mk_annihilatorOpensEquiv D)
    contMDiff_invFun := by
      refine ((hD.comap_mfderiv_subtypeVal U).isSmoothEmbedding_annihilatorInclusion
        hr).contMDiff_iff_comp.2 fun z ↦ (contMDiffAt_openInclusion_iff (I := I) U _ z).1 ?_
      -- Followed by the inclusion `T*U → T*M`, the map is the inclusion `D⁰ → T*M`.
      refine ((hD.contMDiff_annihilatorInclusion hr).comp
        (contMDiff_subtypeVal (U := annihilatorOpens D (Fin r → 𝕜) U)) z).congr_of_eventuallyEq
          (.of_forall fun z' ↦ ?_)
      exact (annihilatorInclusion_mk_annihilatorOpensEquiv D
        (⟨⟨z'.val.proj, z'.property⟩,
          (annihilatorOpensEquiv D ⟨z'.val.proj, z'.property⟩).symm z'.val.snd⟩ :
            TotalSpace (Fin r → 𝕜) fun x : U ↦ annihilatorSpace I
              (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap)
                x)).symm.trans
        (congrArg (annihilatorInclusion I D (Fin r → 𝕜)) <| congrArg (TotalSpace.mk z'.val.proj)
          ((annihilatorOpensEquiv D ⟨z'.val.proj, z'.property⟩).apply_symm_apply _)) }

variable {hD hr U}

/-- The diffeomorphism `(D|_U)⁰ ≃ D⁰|_U` covers the inclusion of `U` and is
`TauCeti.CotangentBundle.annihilatorOpensEquiv` on each fibre. -/
theorem coe_annihilatorOpensDiffeomorph_apply
    (z : TotalSpace (Fin r → 𝕜) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    (hD.annihilatorOpensDiffeomorph hr U z :
        TotalSpace (Fin r → 𝕜) fun x : M ↦ annihilatorSpace I D x) =
      ⟨z.proj, annihilatorOpensEquiv D z.proj z.snd⟩ :=
  (rfl)

/-- The diffeomorphism `(D|_U)⁰ ≃ D⁰|_U` covers the inclusion of `U`. -/
@[simp]
theorem proj_annihilatorOpensDiffeomorph
    (z : TotalSpace (Fin r → 𝕜) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    (hD.annihilatorOpensDiffeomorph hr U z :
        TotalSpace (Fin r → 𝕜) fun x : M ↦ annihilatorSpace I D x).proj = z.proj :=
  (rfl)

/-- The inverse of `(D|_U)⁰ ≃ D⁰|_U` is the inverse of
`TauCeti.CotangentBundle.annihilatorOpensEquiv` on each fibre. -/
theorem annihilatorOpensDiffeomorph_symm_apply :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    ∀ z : annihilatorOpens D (Fin r → 𝕜) U, (hD.annihilatorOpensDiffeomorph hr U).symm z =
      ⟨⟨z.val.proj, mem_annihilatorOpens.1 z.property⟩,
        (annihilatorOpensEquiv D ⟨z.val.proj, mem_annihilatorOpens.1 z.property⟩).symm z.val.snd⟩ :=
  fun _ ↦ rfl

/-- The inverse of `(D|_U)⁰ ≃ D⁰|_U` covers the inverse of the inclusion of `U`. -/
theorem proj_annihilatorOpensDiffeomorph_symm :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    ∀ z : annihilatorOpens D (Fin r → 𝕜) U, ((hD.annihilatorOpensDiffeomorph hr U).symm z).proj =
      ⟨z.val.proj, mem_annihilatorOpens.1 z.property⟩ :=
  fun _ ↦ rfl

/-- **In the cotangent bundles, the restriction of `D⁰` is the restriction of `T*M`.** The
diffeomorphism `(D|_U)⁰ ≃ D⁰|_U`, followed by the inclusion `D⁰ → T*M`, is the inclusion
`(D|_U)⁰ → T*U` followed by the canonical inclusion `T*U → T*M`. -/
@[simp]
theorem annihilatorInclusion_annihilatorOpensDiffeomorph
    (z : TotalSpace (Fin r → 𝕜) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    annihilatorInclusion I D (Fin r → 𝕜) (hD.annihilatorOpensDiffeomorph hr U z) =
      openInclusion U (annihilatorInclusion I _ (Fin r → 𝕜) z) :=
  annihilatorInclusion_mk_annihilatorOpensEquiv D z

/-- The diffeomorphism `(D|_U)⁰ ≃ D⁰|_U` sends the zero covector over `x ∈ U` to the zero covector
over `x`. -/
@[simp]
theorem annihilatorOpensDiffeomorph_zeroSection (x : U) :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    (hD.annihilatorOpensDiffeomorph hr U (zeroSection (Fin r → 𝕜) _ x) :
        TotalSpace (Fin r → 𝕜) fun x : M ↦ annihilatorSpace I D x) =
      zeroSection (Fin r → 𝕜) (fun x : M ↦ annihilatorSpace I D x) x :=
  totalSpace_annihilatorSpace_ext rfl fun _ ↦ rfl

/-- The diffeomorphism `(D|_U)⁰ ≃ D⁰|_U` sends a covector to zero exactly when it is zero. -/
@[simp]
theorem annihilatorOpensDiffeomorph_snd_eq_zero_iff
    {z : TotalSpace (Fin r → 𝕜) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x} :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    (hD.annihilatorOpensDiffeomorph hr U z :
        TotalSpace (Fin r → 𝕜) fun x : M ↦ annihilatorSpace I D x).snd = 0 ↔ z.snd = 0 :=
  (annihilatorOpensEquiv D z.proj).map_eq_zero_iff

/-! ### Naturality under diffeomorphisms -/

section Naturality

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {k' : ℕ}
  {D' : Π y : N, Submodule 𝕜 (TangentSpace J y)} {hD' : IsContMDiffDistribution J ∞ k' D'}
  {hr' : k' + r = finrank 𝕜 F} {U' : Opens N}

/-- `C^(∞ + 1)` charts on the target, as for the source. -/
local instance instIsManifoldAnnihilatorOpensTarget : IsManifold J ((∞ : WithTop ℕ∞) + 1) N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- **Restriction commutes with the lifts of diffeomorphisms to annihilator bundles.** Let a
diffeomorphism `Φ : M → N` carry `D` onto `D'` and restrict to a diffeomorphism `Ψ` from an open
subset `U` of `M` onto an open subset `U'` of `N`. Then the lift `(D|_U)⁰ ≃ (D'|_U')⁰` of `Ψ`,
followed by `(D'|_U')⁰ ≃ D'⁰|_U'`, is `(D|_U)⁰ ≃ D⁰|_U` followed by the lift `D⁰ ≃ D'⁰` of
`Φ`. -/
theorem coe_annihilatorOpensDiffeomorph_annihilatorLift (Φ : M ≃ₘ⟮I, J⟯ N)
    (hΦD : ∀ x v, v ∈ D x ↔ mfderiv I J Φ x v ∈ D' (Φ x)) (Ψ : U ≃ₘ⟮I, J⟯ U')
    (hΨ : Subtype.val ∘ Ψ = Φ ∘ Subtype.val)
    (z : TotalSpace (Fin r → 𝕜) fun x : U ↦ annihilatorSpace I
      (fun y : U ↦ (D y).comap (mfderiv I I (Subtype.val : U → M) y).toLinearMap) x) :
    letI := (hD.comap_mfderiv_subtypeVal U).annihilatorFiberBundle hr
    letI := hD.annihilatorFiberBundle hr
    letI := (hD'.comap_mfderiv_subtypeVal U').annihilatorFiberBundle hr'
    letI := hD'.annihilatorFiberBundle hr'
    (hD'.annihilatorOpensDiffeomorph hr' U' (Ψ.annihilatorLift
        (mem_comap_mfderiv_subtypeVal_iff_of_comp_eq D hΦD hΨ) (hD.comap_mfderiv_subtypeVal U)
        (hD'.comap_mfderiv_subtypeVal U') hr hr' z) :
        TotalSpace (Fin r → 𝕜) fun y : N ↦ annihilatorSpace J D' y) =
      Φ.annihilatorLift hΦD hD hD' hr hr' (hD.annihilatorOpensDiffeomorph hr U z) := by
  have hΨD := mem_comap_mfderiv_subtypeVal_iff_of_comp_eq D hΦD hΨ
  have hΨlift := congrFun (Ψ.coe_annihilatorLift hΨD (hD.comap_mfderiv_subtypeVal U)
    (hD'.comap_mfderiv_subtypeVal U') hr hr') z
  have hΦlift := congrFun (Φ.coe_annihilatorLift hΦD hD hD' hr hr')
    (hD.annihilatorOpensDiffeomorph hr U z)
  exact ((congrArg (fun w ↦ (hD'.annihilatorOpensDiffeomorph hr' U' w :
      TotalSpace (Fin r → 𝕜) fun y : N ↦ annihilatorSpace J D' y)) hΨlift).trans
    (Φ.annihilatorMap_mk_annihilatorOpensEquiv (Fin r → 𝕜) hΦD Ψ hΨ z).symm).trans hΦlift.symm

end Naturality

end IsContMDiffDistribution

end TauCeti

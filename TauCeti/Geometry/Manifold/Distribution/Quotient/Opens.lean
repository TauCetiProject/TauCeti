/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Restricting the quotient bundle `TM ⧸ D` to an open subset

Let `D` be a `C^n` distribution of rank `k` on a manifold `M` of dimension `k + r`, and let `U` be
an open subset of `M`, with inclusion `ι : U → M`. The restriction of `D` to `U` is its pullback
`D|_U : x ↦ (dι_x)⁻¹ (D x)`, a `C^n` distribution of the same rank
(`TauCeti.IsContMDiffDistribution.comap_mfderiv_subtypeVal`), so it has its own quotient bundle
`TU ⧸ D|_U`. As `dι_x` is the identity of the common tangent space, its class identifies each
normal space `T_x U ⧸ D|_U x` with `T_x M ⧸ D x` (`TauCeti.quotientOpensEquiv`), sending the class
of a vector to the class of the same vector. This file shows that these identifications match the
smooth structures: `TU ⧸ D|_U` is the part of `TM ⧸ D` over `U`.

A map into `TU ⧸ D|_U` is `C^n` at a point exactly when the same map, read in `TM ⧸ D`, is
(`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_quotientPrebundle_opens_iff`). Indeed,
a map into either quotient bundle is `C^n` exactly when it is locally the class of a `C^n` map into
the tangent bundle (`TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_iff_exists_mk_eq`),
and a map into the tangent bundle of `U` is `C^n` exactly when it is as a map into that of `M`
(`TauCeti.Manifold.contMDiffAt_tangentBundle_opens_iff`).

Consequently the fibrewise identifications form a `C^n` diffeomorphism from `TU ⧸ D|_U` onto the
open subset of `TM ⧸ D` lying over `U`
(`TauCeti.IsContMDiffDistribution.quotientOpensDiffeomorph`), and it intertwines the isomorphisms
of quotient bundles induced by diffeomorphisms
(`TauCeti.IsContMDiffDistribution.quotientDiffeomorph`): if a diffeomorphism `Φ : M → M'` carrying
`D` onto `D'` restricts to a diffeomorphism `Ψ` from `U` onto an open subset `U'` of `M'`, then the
isomorphism `TU ⧸ D|_U ≃ TU' ⧸ D'|_U'` induced by `Ψ` is the restriction of the isomorphism
`TM ⧸ D ≃ TM' ⧸ D'` induced by `Φ`
(`TauCeti.IsContMDiffDistribution.coe_quotientOpensDiffeomorph_quotientDiffeomorph`).

For a contact structure `ξ` the quotient bundle is the contact line `TM ⧸ ξ`, so the contact line
of the restriction of `ξ` to an open subset is the restriction of the contact line.

## Main definitions

* `TauCeti.quotientOpensEquiv D x`: the identification `T_x U ⧸ D|_U x ≃ T_x M ⧸ D x`.
* `TauCeti.IsContMDiffDistribution.quotientOpens`: the part of `TM ⧸ D` over `U`, as an open
  subset of its total space.
* `TauCeti.IsContMDiffDistribution.quotientOpensDiffeomorph`: the diffeomorphism from
  `TU ⧸ D|_U` onto the part of `TM ⧸ D` over `U`.

## Main results

* `TauCeti.IsContMDiffDistribution.contMDiffAt_totalSpace_quotientPrebundle_opens_iff`: a map into
  `TU ⧸ D|_U` is `C^n` exactly when it is as a map into `TM ⧸ D`.
* `TauCeti.IsContMDiffDistribution.coe_quotientOpensDiffeomorph_quotientDiffeomorph`: restriction
  to open subsets commutes with the isomorphisms induced by diffeomorphisms.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 10
  (restrictions of vector bundles) and Chapter 19 (distributions).
-/

public section

noncomputable section

open Bundle Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

section Fibre

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (D : Π x : M, Submodule 𝕜 (TangentSpace I x)) {U : Opens M}

/-- **The normal spaces of a restriction.** At a point `x` of an open subset `U` of `M`, the normal
space `T_x U ⧸ (dι_x)⁻¹ (D x)` of the restriction of `D` to `U`, the pullback of `D` along the
inclusion `ι : U → M`, is identified with the normal space `T_x M ⧸ D x` of `D` by the class of
`dι_x`, which is the identity of the common tangent space. -/
def quotientOpensEquiv (x : U) :
    (TangentSpace I x ⧸ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) ≃ₗ[𝕜]
      TangentSpace I (x : M) ⧸ D x :=
  (isLocalDiffeomorph_subtype_val (n := 1) x).mfderivQuotientEquiv one_ne_zero
    (D := fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) (D' := D) rfl

/-- The identification of normal spaces of a restriction sends the class of a tangent vector to
the class of the same vector. -/
@[simp]
theorem quotientOpensEquiv_mk (x : U) (v : TangentSpace I x) :
    quotientOpensEquiv D x (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by
  rw [quotientOpensEquiv, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk]
  exact congrArg Submodule.Quotient.mk (Manifold.mfderiv_subtype_val_apply x v)

/-- The inverse identification of normal spaces of a restriction sends the class of a tangent
vector to the class of the same vector. -/
@[simp]
theorem quotientOpensEquiv_symm_mk (x : U) (v : TangentSpace I (x : M)) :
    (quotientOpensEquiv D x).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (p := (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap)
        v :=
  ((quotientOpensEquiv D x).symm_apply_eq).2 (quotientOpensEquiv_mk D x v).symm

/-- If a map `Ψ` between open subsets `U` and `U'` is the restriction of a map `Φ : M → M'`,
then its differential `dΨ_x v`, as a point of the tangent bundle of `M'`, is `dΦ_x v`: the base
points `Ψ x` and `Φ x` agree, and so do the differentials on the common model space. -/
theorem Manifold.totalSpaceMk_mfderiv_of_subtype_val_comp_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {U' : Opens M'} {Φ : M → M'}
    {Ψ : U → U'} (hΨ : Subtype.val ∘ Ψ = Φ ∘ Subtype.val) (x : U) (v : TangentSpace I x) :
    (⟨(Ψ x : M'), mfderiv I I' Ψ x v⟩ : TotalSpace E' (TangentSpace I' : M' → Type _)) =
      ⟨Φ x, mfderiv I I' Φ x v⟩ := by
  rw [Manifold.mfderiv_apply_of_subtype_val_comp_eq hΨ v]
  -- The base points `Ψ x` and `Φ x` agree by `hΨ`.
  generalize hy : ((Ψ x : U') : M') = y
  obtain rfl : y = Φ x := hy.symm.trans (congrFun hΨ x)
  rfl

/-- **Restricting a map that carries `D` onto `D'`.** If `Φ : M → M'` carries `D` onto `D'` and
restricts to a map `Ψ` between open subsets `U` and `U'`, then `Ψ` carries the restriction of `D` to
`U` onto that of `D'` to `U'`, the differentials of `Ψ` and `Φ` agreeing on the common model
space. -/
theorem mem_comap_mfderiv_subtypeVal_iff_of_comp_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {D' : Π y : M', Submodule 𝕜 (TangentSpace I' y)} {U' : Opens M'} {Φ : M → M'} {Ψ : U → U'}
    (hΦD : ∀ x v, v ∈ D x ↔ mfderiv I I' Φ x v ∈ D' (Φ x))
    (hΨ : Subtype.val ∘ Ψ = Φ ∘ Subtype.val) (x : U) (v : TangentSpace I x) :
    v ∈ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap ↔
      mfderiv I I' Ψ x v ∈
        (D' (Ψ x)).comap (mfderiv I' I' (Subtype.val : U' → M') (Ψ x)).toLinearMap := by
  rw [Submodule.comap_mfderiv_subtype_val, Submodule.comap_mfderiv_subtype_val]
  exact (hΦD x v).trans (Iff.of_eq (congrArg
    (fun p : TotalSpace E' (TangentSpace I' : M' → Type _) ↦ p.snd ∈ D' p.proj)
    (Manifold.totalSpaceMk_mfderiv_of_subtype_val_comp_eq hΨ x v)).symm)

end Fibre

namespace IsContMDiffDistribution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  [IsManifold I (n + 1) M] {k r : ℕ} {D : Π x : M, Submodule 𝕜 (TangentSpace I x)}
  (hD : IsContMDiffDistribution I n k D) (hr : k + r = finrank 𝕜 E) (U : Opens M)

section Regularity

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **Regularity in the quotient bundle of a restriction.** For an open subset `U` of `M`, a map
`q ↦ (g q, a q)` into the quotient bundle `TU ⧸ D|_U` of the restriction of `D` to `U` is `C^n`
at a point exactly when the same map, read in `TM ⧸ D` through the identification of normal spaces
`TauCeti.quotientOpensEquiv`, is. -/
theorem contMDiffAt_totalSpace_quotientPrebundle_opens_iff {g : N → U}
    {a : Π q, TangentSpace I (g q) ⧸
      (D (g q)).comap (mfderiv I I (Subtype.val : U → M) (g q)).toLinearMap} {q : N} :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    ContMDiffAt J (I.prod 𝓘(𝕜, Fin r → 𝕜)) n
        (fun q ↦ (⟨g q, a q⟩ : TotalSpace (Fin r → 𝕜) fun x : U ↦ TangentSpace I x ⧸
          (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap)) q ↔
      ContMDiffAt J (I.prod 𝓘(𝕜, Fin r → 𝕜)) n
        (fun q ↦ (⟨(g q : M), quotientOpensEquiv D (g q) (a q)⟩ :
          TotalSpace (Fin r → 𝕜) fun x : M ↦ TangentSpace I x ⧸ D x)) q := by
  rw [(hD.comap_mfderiv_subtypeVal U).contMDiffAt_totalSpace_iff_exists_mk_eq hr,
    hD.contMDiffAt_totalSpace_iff_exists_mk_eq hr]
  refine exists_congr fun G ↦ and_congr Manifold.contMDiffAt_tangentBundle_opens_iff
    (Filter.eventually_congr (.of_forall fun q' ↦ ?_))
  dsimp only
  rw [← (quotientOpensEquiv D (g q')).injective.eq_iff, quotientOpensEquiv_mk]
  -- Both sides now say that the class of `G q'` modulo `D (g q')` is `quotientOpensEquiv D (g q')
  -- (a q')`; they differ only in reading `G q'` in `T_(g q') U` or in `T_(g q') M`, which are the
  -- same space `E` by definition of `TangentSpace`.
  exact Iff.rfl

end Regularity

/-! ### The restriction of the quotient bundle -/

section Diffeomorph

/-- The part of the quotient bundle `TM ⧸ D` lying over an open subset `U` of `M`, as an open
subset of its total space. -/
def quotientOpens :
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    Opens (TotalSpace (Fin r → 𝕜) fun x : M ↦ TangentSpace I x ⧸ D x) :=
  letI := (hD.quotientPrebundle hr).totalSpaceTopology
  letI := (hD.quotientPrebundle hr).toFiberBundle
  ⟨TotalSpace.proj ⁻¹' (U : Set M), U.isOpen.preimage (FiberBundle.continuous_proj _ _)⟩

/-- A class lies over `U` exactly when its base point does. -/
@[simp]
theorem mem_quotientOpens {p : TotalSpace (Fin r → 𝕜) fun x : M ↦ TangentSpace I x ⧸ D x} :
    p ∈ hD.quotientOpens hr U ↔ p.proj ∈ U :=
  Iff.rfl

/-- **The quotient bundle of a restriction is the restriction of the quotient bundle.** For an
open subset `U` of `M`, the identification of normal spaces `TauCeti.quotientOpensEquiv` is a `C^n`
diffeomorphism from the quotient bundle `TU ⧸ D|_U` of the restriction of `D` to `U` onto the part
of `TM ⧸ D` lying over `U`, covering the inclusion of `U`. -/
def quotientOpensDiffeomorph :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    TotalSpace (Fin r → 𝕜) (fun x : U ↦ TangentSpace I x ⧸
        (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) ≃ₘ^n⟮I.prod 𝓘(𝕜, Fin r → 𝕜),
      I.prod 𝓘(𝕜, Fin r → 𝕜)⟯ hD.quotientOpens hr U :=
  letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
  letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
  letI := (hD.quotientPrebundle hr).totalSpaceTopology
  letI := (hD.quotientPrebundle hr).toFiberBundle
  { toFun p := ⟨⟨p.proj, quotientOpensEquiv D p.proj p.snd⟩, p.proj.property⟩
    invFun p := ⟨⟨p.val.proj, p.property⟩,
      (quotientOpensEquiv D ⟨p.val.proj, p.property⟩).symm p.val.snd⟩
    left_inv p := congrArg (TotalSpace.mk p.proj) ((quotientOpensEquiv D p.proj).symm_apply_apply _)
    right_inv p := Subtype.ext <| congrArg (TotalSpace.mk p.val.proj)
      ((quotientOpensEquiv D ⟨p.val.proj, p.property⟩).apply_symm_apply _)
    contMDiff_toFun := by
      intro p
      refine (ContMDiffAt.subtypeVal_comp_iff _ _ p).1 ?_
      exact (hD.contMDiffAt_totalSpace_quotientPrebundle_opens_iff hr U
        (J := I.prod 𝓘(𝕜, Fin r → 𝕜)) (g := TotalSpace.proj) (a := TotalSpace.snd) (q := p)).1
        contMDiffAt_id
    contMDiff_invFun := by
      intro p
      refine (hD.contMDiffAt_totalSpace_quotientPrebundle_opens_iff hr U).2 ?_
      refine contMDiff_subtypeVal.contMDiffAt.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
      exact congrArg (TotalSpace.mk p.val.proj)
        ((quotientOpensEquiv D ⟨p.val.proj, p.property⟩).apply_symm_apply _) }

variable {hD hr U}

/-- The diffeomorphism `TU ⧸ D|_U ≃ (TM ⧸ D)|_U` covers the inclusion of `U` and is
`TauCeti.quotientOpensEquiv` on each fibre. -/
theorem coe_quotientOpensDiffeomorph_apply
    (p : TotalSpace (Fin r → 𝕜) fun x : U ↦ TangentSpace I x ⧸
      (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    (hD.quotientOpensDiffeomorph hr U p :
        TotalSpace (Fin r → 𝕜) fun x : M ↦ TangentSpace I x ⧸ D x) =
      ⟨p.proj, quotientOpensEquiv D p.proj p.snd⟩ :=
  (rfl)

/-- The diffeomorphism `TU ⧸ D|_U ≃ (TM ⧸ D)|_U` covers the inclusion of `U`. -/
@[simp]
theorem proj_quotientOpensDiffeomorph
    (p : TotalSpace (Fin r → 𝕜) fun x : U ↦ TangentSpace I x ⧸
      (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    (hD.quotientOpensDiffeomorph hr U p :
        TotalSpace (Fin r → 𝕜) fun x : M ↦ TangentSpace I x ⧸ D x).proj = p.proj :=
  (rfl)

/-- The inverse of `TU ⧸ D|_U ≃ (TM ⧸ D)|_U` is the inverse of `TauCeti.quotientOpensEquiv` on
each fibre. -/
theorem quotientOpensDiffeomorph_symm_apply :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    ∀ p : hD.quotientOpens hr U, (hD.quotientOpensDiffeomorph hr U).symm p =
      ⟨⟨p.val.proj, (hD.mem_quotientOpens hr U).1 p.property⟩,
        (quotientOpensEquiv D ⟨p.val.proj, (hD.mem_quotientOpens hr U).1 p.property⟩).symm
          p.val.snd⟩ :=
  fun _ ↦ rfl

/-- The inverse of `TU ⧸ D|_U ≃ (TM ⧸ D)|_U` covers the inverse of the inclusion of `U`. -/
theorem proj_quotientOpensDiffeomorph_symm :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    ∀ p : hD.quotientOpens hr U,
      ((hD.quotientOpensDiffeomorph hr U).symm p).proj =
        ⟨p.val.proj, (hD.mem_quotientOpens hr U).1 p.property⟩ :=
  fun _ ↦ rfl

/-- The diffeomorphism `TU ⧸ D|_U ≃ (TM ⧸ D)|_U` sends the class of `v` over `x ∈ U` to the class
of `v` over `x`. -/
@[simp]
theorem coe_quotientOpensDiffeomorph_mk (x : U) (v : TangentSpace I x) :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    (hD.quotientOpensDiffeomorph hr U ⟨x, Submodule.Quotient.mk v⟩ :
        TotalSpace (Fin r → 𝕜) fun x : M ↦ TangentSpace I x ⧸ D x) =
      ⟨x, Submodule.Quotient.mk v⟩ :=
  congrArg (TotalSpace.mk (x : M)) (quotientOpensEquiv_mk D x v)

/-- The inverse of `TU ⧸ D|_U ≃ (TM ⧸ D)|_U` sends the class of `v` over `x ∈ U` to the class of
`v` over `x`. -/
@[simp]
theorem quotientOpensDiffeomorph_symm_mk (x : U) (v : TangentSpace I (x : M)) :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    (hD.quotientOpensDiffeomorph hr U).symm
        ⟨⟨x, Submodule.Quotient.mk v⟩, (hD.mem_quotientOpens hr U).2 x.property⟩ =
      ⟨x, Submodule.Quotient.mk
        (p := (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) v⟩ :=
  congrArg (TotalSpace.mk x) (quotientOpensEquiv_symm_mk D x v)

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [IsManifold I' (n + 1) M'] {k' r' : ℕ} {D' : Π y : M', Submodule 𝕜 (TangentSpace I' y)}
  {hD' : IsContMDiffDistribution I' n k' D'} {hr' : k' + r' = finrank 𝕜 E'} {U' : Opens M'}

/-- **Restriction commutes with the isomorphisms induced by diffeomorphisms.** Let a diffeomorphism
`Φ : M → M'` carry `D` onto `D'` and restrict to a diffeomorphism `Ψ` from an open subset `U` of
`M` onto an open subset `U'` of `M'`. Then the isomorphism `TU ⧸ D|_U ≃ TU' ⧸ D'|_U'` induced by
`Ψ`, followed by `TU' ⧸ D'|_U' ≃ (TM' ⧸ D')|_U'`, is `TU ⧸ D|_U ≃ (TM ⧸ D)|_U` followed by the
isomorphism `TM ⧸ D ≃ TM' ⧸ D'` induced by `Φ`. -/
theorem coe_quotientOpensDiffeomorph_quotientDiffeomorph (Φ : M ≃ₘ^(n + 1)⟮I, I'⟯ M')
    (hΦD : ∀ x v, v ∈ D x ↔ mfderiv I I' Φ x v ∈ D' (Φ x)) (Ψ : U ≃ₘ^(n + 1)⟮I, I'⟯ U')
    (hΨ : Subtype.val ∘ Ψ = Φ ∘ Subtype.val)
    (p : TotalSpace (Fin r → 𝕜) fun x : U ↦ TangentSpace I x ⧸
      (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) :
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).totalSpaceTopology
    letI := ((hD.comap_mfderiv_subtypeVal U).quotientPrebundle hr).toFiberBundle
    letI := (hD.quotientPrebundle hr).totalSpaceTopology
    letI := (hD.quotientPrebundle hr).toFiberBundle
    letI := ((hD'.comap_mfderiv_subtypeVal U').quotientPrebundle hr').totalSpaceTopology
    letI := ((hD'.comap_mfderiv_subtypeVal U').quotientPrebundle hr').toFiberBundle
    letI := (hD'.quotientPrebundle hr').totalSpaceTopology
    letI := (hD'.quotientPrebundle hr').toFiberBundle
    (hD'.quotientOpensDiffeomorph hr' U' ((hD.comap_mfderiv_subtypeVal U).quotientDiffeomorph hr
        (hD'.comap_mfderiv_subtypeVal U') hr' Ψ
        (mem_comap_mfderiv_subtypeVal_iff_of_comp_eq D hΦD hΨ) p) :
        TotalSpace (Fin r' → 𝕜) fun y : M' ↦ TangentSpace I' y ⧸ D' y) =
      hD.quotientDiffeomorph hr hD' hr' Φ hΦD (hD.quotientOpensDiffeomorph hr U p) := by
  obtain ⟨x, a⟩ := p
  induction a using Submodule.Quotient.induction_on with
  | H v =>
    rw [quotientDiffeomorph_mk, coe_quotientOpensDiffeomorph_mk, coe_quotientOpensDiffeomorph_mk,
      quotientDiffeomorph_apply]
    exact congrArg (fun p : TotalSpace E' (TangentSpace I' : M' → Type _) ↦
        (⟨p.proj, Submodule.Quotient.mk p.snd⟩ :
          TotalSpace (Fin r' → 𝕜) fun y : M' ↦ TangentSpace I' y ⧸ D' y))
      (Manifold.totalSpaceMk_mfderiv_of_subtype_val_comp_eq hΨ x v)

end Naturality

end Diffeomorph

end IsContMDiffDistribution

end TauCeti

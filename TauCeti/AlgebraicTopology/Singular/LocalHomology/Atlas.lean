/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.Geometry.Manifold.InvarianceOfDomain
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall

/-!
# The local homology system does not depend on the atlas

The transport of local homology along paths (`TauCeti.localHomologyTransport`), and so the local
homology system (`TauCeti.localHomologySystem`), is built from a charted-space structure on `M`.
This file shows that it does not depend on that structure: two atlases of `M`, possibly modelled
on different finite-dimensional real normed spaces, give the same transport
(`TauCeti.localHomologyTransport_eq_localHomologyTransport`) and the same local homology system
(`TauCeti.localHomologySystem_eq_localHomologySystem`).

This lets a space carry whichever atlas a construction needs. For instance, the product `ℝ × N` of
the real line with an `n`-manifold is modelled on `ℝ × ℝⁿ`, while an open subset of an
`(n + 1)`-manifold is modelled on `ℝⁿ⁺¹`; the local homology systems of the two are compared
through either atlas.

## Proof

Along a path inside the image `φ⁻¹(K)` of a compact convex set `K` of an open partial
homeomorphism `φ` into the model, the transport is determined by the restrictions of local homology
from `φ⁻¹(K)` to the endpoints (`TauCeti.localHomologyRestriction_comp_localHomologyTransport`);
this holds for every such `φ`, not only for the charts of the atlas. Both atlases exist on a
nonempty space only when the two model spaces have the same dimension
(`Homeomorph.finrank_eq_of_chartedSpace`), and then a continuous linear equivalence `L` between the
models reads a chart `φ` of the first atlas as the open partial homeomorphism `L ∘ φ` into the
second model, with the compact convex set `L(K)` and the same image `φ⁻¹(K)` in `M`. So the two
transports agree along paths inside chart balls of the first atlas, and these generate the
fundamental groupoid (`TauCeti.FundamentalGroupoid.hom_induction`).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Module Topology

open scoped Manifold

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] [T2Space M] {E E' : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [ChartedSpace E M] [ChartedSpace E' M]

/-- The two transports of local homology agree along a path inside the image `φ⁻¹(K)` of a compact
convex set `K` of an open partial homeomorphism `φ : M → E`, given a continuous linear equivalence
`L : E ≃ E'` with which to read `φ` in `E'`. -/
private lemma localHomologyTransport_eq_of_chart (L : E ≃L[ℝ] E') (k : ℕ)
    (φ : OpenPartialHomeomorph M E) {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKφ : K ⊆ φ.target) {a b : M} (γ : Path a b) (hγ : ∀ t, γ t ∈ φ.symm '' K) :
    localHomologyTransport R M E k
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
      localHomologyTransport R M E' k
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) := by
  -- Read `φ` in `E'` through `L`: the compact convex set `L '' K` has the same image in `M`.
  let φ' := φ.transHomeomorph L.toHomeomorph
  have himage : φ'.symm '' (L '' K) = φ.symm '' K := by
    rw [image_image]
    exact image_congr fun z _ ↦ congrArg φ.symm (L.symm_apply_apply z)
  have hKφ' : L '' K ⊆ φ'.target := by
    rintro _ ⟨z, hz, rfl⟩
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
    have hz' : L.toHomeomorph.symm (L z) = z := L.symm_apply_apply z
    rw [hz']
    exact hKφ hz
  -- The set `S` is generalized because `localHomologyRestriction` depends on proofs of
  -- `{a} ⊆ S` and `{b} ⊆ S`: the statement is proved for `S = φ'.symm '' (L '' K)` (by `rfl`) and
  -- used for `S = φ.symm '' K` (through `himage`), without rewriting inside those proofs.
  have h' : ∀ (S : Set M) (_ : φ'.symm '' (L '' K) = S) (h₀ : ({a} : Set M) ⊆ S)
      (h₁ : ({b} : Set M) ⊆ S),
      localHomologyRestriction R h₀ k ≫ localHomologyTransport R M E' k
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
        localHomologyRestriction R h₁ k := by
    rintro S rfl _ _
    have hK' : Convex ℝ (L '' K) := hK.linear_image L.toLinearMap
    have hKc' : IsCompact (L '' K) := hKc.image L.continuous
    have hγ' : ∀ t, γ t ∈ φ'.symm '' (L '' K) := fun t ↦ by
      rw [himage]
      exact hγ t
    exact localHomologyRestriction_comp_localHomologyTransport R φ' hK' hKc' hKφ' γ hγ' k
  have h := localHomologyRestriction_comp_localHomologyTransport R φ hK hKc hKφ γ hγ k
  -- The restriction from `φ⁻¹(K)` to the start of `γ` is an isomorphism.
  obtain ⟨c, hc, hca⟩ := γ.source ▸ hγ 0
  have : IsIso (localHomologyRestriction R (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k) := by
    subst hca
    exact isIso_localHomologyRestriction_symm_image R φ
      (hK.starConvex ((φ.right_inv (hKφ hc)).symm ▸ hc)) hKc hKφ (φ.map_target (hKφ hc))
      ((φ.right_inv (hKφ hc)).symm ▸ hc) k
  exact (cancel_epi _).1 (h.trans (h' _ himage _ _).symm)

/-- **The transport of local homology does not depend on the atlas.** If `M` carries atlases
modelled on finite-dimensional real normed spaces `E` and `E'`, the transports of local homology
along a path class defined through the two atlases agree. -/
theorem localHomologyTransport_eq_localHomologyTransport (k : ℕ) {x y : FundamentalGroupoid M}
    (f : x ⟶ y) : localHomologyTransport R M E k f = localHomologyTransport R M E' k f := by
  have : Nonempty M := ⟨x.as⟩
  -- Both atlases exist, so the two models have the same dimension.
  let L : E ≃L[ℝ] E' := ContinuousLinearEquiv.ofFinrankEq
    ((Homeomorph.refl M).finrank_eq_of_chartedSpace 𝓘(ℝ, E) 𝓘(ℝ, E'))
  -- Every point is the centre of a closed ball of its chart whose image is a neighbourhood.
  choose r _ hrt _ hrn using fun i : M ↦ (chartAt E i).exists_symm_image_closedBall_subset
    (mem_chart_source E i) (Filter.univ_mem : univ ∈ 𝓝 i)
  refine FundamentalGroupoid.hom_induction
    (U := fun i : M ↦ (chartAt E i).symm '' closedBall (chartAt E i i) (r i))
    (motive := fun c d g ↦ localHomologyTransport R M E k g = localHomologyTransport R M E' k g)
    (fun y ↦ ⟨y, hrn y⟩) (fun c d g hg ↦ ?_) (fun c d e g g' hg hg' ↦ ?_)
    (fun i a b γ hγ ↦ ?_) f
  · -- Both transports are functorial, so the transport along the inverse is the inverse.
    calc localHomologyTransport R M E k (Groupoid.inv g)
        = localHomologyTransport R M E k (Groupoid.inv g) ≫
            localHomologyTransport R M E' k (g ≫ Groupoid.inv g) := by
          rw [Groupoid.comp_inv, localHomologyTransport_id, Category.comp_id]
      _ = localHomologyTransport R M E k (Groupoid.inv g ≫ g) ≫
            localHomologyTransport R M E' k (Groupoid.inv g) := by
          rw [localHomologyTransport_comp, localHomologyTransport_comp, hg, Category.assoc]
      _ = localHomologyTransport R M E' k (Groupoid.inv g) := by
          rw [Groupoid.inv_comp, localHomologyTransport_id, Category.id_comp]
  · rw [localHomologyTransport_comp, localHomologyTransport_comp, hg, hg']
  · exact localHomologyTransport_eq_of_chart R L k (chartAt E i) (convex_closedBall _ _)
      (isCompact_closedBall _ _) (hrt i) γ hγ

variable (E E') in
/-- **The local homology system does not depend on the atlas.** If `M` carries atlases modelled on
finite-dimensional real normed spaces `E` and `E'`, the local homology systems of `M` defined
through the two atlases are equal. -/
theorem localHomologySystem_eq_localHomologySystem (k : ℕ) :
    localHomologySystem R M E k = localHomologySystem R M E' k :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦
    heq_of_eq (localHomologyTransport_eq_localHomologyTransport R k f)

end TauCeti

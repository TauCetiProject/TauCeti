/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Multiplication
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Multiplication of sections from the fibres

Let `f : X ⟶ S` be proper with `S` locally Noetherian, and `F` and `G` coherent sheaves on `X` with
`F`, `G` and `F ⊗ G` flat over `S`. Suppose that every point `s` closed in a member of some affine
open cover of `S` satisfies `H¹(X_s, F_s) = H¹(X_s, G_s) = 0` and is the image of a field-valued
(say geometric) point `b` with `H⁰(X_b, F_b) ⊗ H⁰(X_b, G_b) ⟶ H⁰(X_b, F_b ⊗ G_b)` surjective. Then
`f_* F ⊗ f_* G ⟶ f_* (F ⊗ G)` is an epimorphism (`Scheme.Hom.epi_pushforward_μ_of_iSup_eq_top`),
also after a base change (`Scheme.Hom.epi_pushforward_μ_pullback_of_iSup_eq_top`, where the affine
opens need only cover the image of the new base). For hypotheses over one affine open see
`Scheme.Hom.surjective_sectionsFunctor_μ_preimage_of_forall_fiber`.

## References

* D. Mumford, *Varieties defined by quadratic equations*, in: Questions on Algebraic Varieties
  (C.I.M.E., 1969), Cremonese, 1970, §2, for the multiplication maps over a field.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open Functor.LaxMonoidal (μ)

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (F G : X.Modules) [IsProper f] [IsLocallyNoetherian S]
  [F.IsFinitePresentation] [G.IsFinitePresentation]

section Chart

variable {U : S.Opens} (hU : IsAffineOpen U)
  (hF : ∀ x : X, f x ∈ U → letI := Module.compHom (F.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (F.presheaf.stalk x))
  (hG : ∀ x : X, f x ∈ U → letI := Module.compHom (G.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (G.presheaf.stalk x))
  (hFG : ∀ x : X, f x ∈ U → letI := Module.compHom ((F ⊗ G).presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) ((F ⊗ G).presheaf.stalk x))
  (hF₁ : f.SubsingletonCohomologyAtChartClosedPoints F hU 1)
  (hG₁ : f.SubsingletonCohomologyAtChartClosedPoints G hU 1)
  (h : ∀ (I : Ideal Γ(S, U)) [I.IsMaximal], ∃ (K : Type u) (_ : Field K) (b : Spec (.of K) ⟶ S),
    b (IsLocalRing.closedPoint K) = hU.fromSpec ⟨I, inferInstance⟩ ∧
      Function.Surjective (μ (sectionsFunctor ⊤)
        ((pullback (Limits.pullback.fst f b)).obj F) ((pullback (Limits.pullback.fst f b)).obj G)))

include hF hG hFG hF₁ hG₁ h

/-- **Multiplication of sections from the fibres, after a base change.** Let `f : X ⟶ S` be proper
with `S` locally Noetherian, `U` an affine open of `S`, and `F` and `G` coherent sheaves on `X` such
that the stalks of `F`, `G` and `F ⊗ G` at the points of `f⁻¹ U` are flat over `S`. Suppose that
each `s` closed in `U` satisfies `H¹(X_s, F_s) = H¹(X_s, G_s) = 0` and is the image of a
field-valued point `b` such that the multiplication of global sections of the pullbacks of `F` and
`G` to `X ×_S b` is surjective. For a base change `f' : X' ⟶ S'` of `f`, with projection `g'`, and
an affine open `V` of `S'` that maps to `U`, the multiplication for `g'^* F` and `g'^* G` over
`f'⁻¹ V` is surjective. -/
theorem surjective_sectionsFunctor_μ_pullback_preimage_of_forall_fiber
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    {V : S'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    Function.Surjective
      (μ (sectionsFunctor (f' ⁻¹ᵁ V)) ((pullback g').obj F) ((pullback g').obj G)) := by
  let := (g.appLE U V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  let q := (f ⁻¹ᵁ U).ι
  let δ := asIso (Functor.OplaxMonoidal.δ (pullback q) F G)
  have : (F ⊗ G).IsFinitePresentation := isFinitePresentation_tensorObj _ _ _
  obtain ⟨_, _, _, hN, hfin⟩ :=
    f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
      (F ⊗ G) hU hFG
  -- The pullbacks to `f'⁻¹ V` through `f⁻¹ U` and through `X'` agree.
  let e := pullbackCompIsoOfCommSq ⟨g'.resLE_comp_ι (H.toCommSq.preimage_le_preimage_of_le hVU)⟩
  rw [(f' ⁻¹ᵁ V).ι.surjective_sectionsFunctor_μ_iff_pullback _ _
    (f' ⁻¹ᵁ V).opensRange_ι.ge, Scheme.Opens.ι_preimage_self]
  refine (surjective_sectionsFunctor_μ_iff_of_iso (e.app F) (e.app G)).mp
    (surjective_sectionsFunctor_μ_pullback_of_forall_exists_surjective_μ _ _
      ((isFlatOver_over_iff Γ(S, U) _).mp (.of_iso δ ((isFlatOver_over_iff Γ(S, U) _).mpr hN)))
      (fun n ↦ have := hfin n; .equiv (cohomologyBaseLinearEquivOfIso Γ(S, U) δ n))
      (fun I _ ↦ ?_) (H.isPullback_resLE_preimage hU hV hVU))
  obtain ⟨K, _, b, hb, hμ⟩ := h I
  obtain ⟨_, _, _, j, hj, HK⟩ := f.exists_isPullback_preimageOverAffineOpen_of_field hU _ hb
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ‹_›, _,
    f.overSpecPullback b, j, HK,
    (f.bijective_cohomologyBaseChange_preimageOverAffineOpen F hU 0 hF hF₁ HK).surjective,
    (f.bijective_cohomologyBaseChange_preimageOverAffineOpen G hU 0 hG hG₁ HK).surjective, ?_⟩
  exact (surjective_sectionsFunctor_μ_iff_of_iso ((pullbackComp j q).app F)
    ((pullbackComp j q).app G)).mpr (hj.symm ▸ hμ)

/-- **Multiplication of sections from the fibres.** Under the hypotheses on `f`, `U`, `F` and `G` of
`surjective_sectionsFunctor_μ_pullback_preimage_of_forall_fiber`, the multiplication
`Γ(f⁻¹ U, F) ⊗ Γ(f⁻¹ U, G) ⟶ Γ(f⁻¹ U, F ⊗ G)` is surjective. -/
theorem surjective_sectionsFunctor_μ_preimage_of_forall_fiber :
    Function.Surjective (μ (sectionsFunctor (f ⁻¹ᵁ U)) F G) :=
  (surjective_sectionsFunctor_μ_iff_of_iso ((pullbackId X).app F) ((pullbackId X).app G)).mp
    (f.surjective_sectionsFunctor_μ_pullback_preimage_of_forall_fiber F G hU hF hG hFG hF₁ hG₁ h
      (.id_horiz f) hU le_rfl)

end Chart

variable (hF : F.IsFlatOver f) (hG : G.IsFlatOver f) (hFG : (F ⊗ G).IsFlatOver f)

section Cover

variable {ι : Type*} {U : ι → S.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
  (hFU : ∀ i (x : X), f x ∈ U i →
    letI := Module.compHom (F.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (F.presheaf.stalk x))
  (hGU : ∀ i (x : X), f x ∈ U i →
    letI := Module.compHom (G.presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) (G.presheaf.stalk x))
  (hFGU : ∀ i (x : X), f x ∈ U i →
    letI := Module.compHom ((F ⊗ G).presheaf.stalk x) (f.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (f x)) ((F ⊗ G).presheaf.stalk x))
  (hF₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints F (hU i) 1)
  (hG₁ : ∀ i, f.SubsingletonCohomologyAtChartClosedPoints G (hU i) 1)
  (h : ∀ i (I : Ideal Γ(S, U i)) [I.IsMaximal], ∃ (K : Type u) (_ : Field K) (b : Spec (.of K) ⟶ S),
    b (IsLocalRing.closedPoint K) = (hU i).fromSpec ⟨I, inferInstance⟩ ∧
      Function.Surjective (μ (sectionsFunctor ⊤)
        ((pullback (Limits.pullback.fst f b)).obj F) ((pullback (Limits.pullback.fst f b)).obj G)))

include hF₁ hG₁ h

include hFU hGU hFGU in
/-- **Multiplication of direct images from affine opens, after a base change.** Let `f : X ⟶ S` be
proper with `S` locally Noetherian, `U i` affine opens of `S`, which need not cover `S`, and `F` and
`G` coherent sheaves on `X` such that the stalks of `F`, `G` and `F ⊗ G` at the points over the
`U i` are flat over `S`. Suppose that every point closed in some `U i` satisfies the conditions on
`s` in `surjective_sectionsFunctor_μ_pullback_preimage_of_forall_fiber`. Then
`f'_* g'^* F ⊗ f'_* g'^* G ⟶ f'_* (g'^* F ⊗ g'^* G)` is an epimorphism for the base change
`f' : X' ⟶ S'` of `f`, with projection `g' : X' ⟶ X`, along every `g : S' ⟶ S` whose image is
covered by the `U i`. -/
theorem epi_pushforward_μ_pullback_of_iSup_eq_top {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'}
    {g' : X' ⟶ X} (hg : ⨆ i, g ⁻¹ᵁ U i = ⊤) (H : IsPullback g' f' f g) :
    Epi (μ (pushforward f') ((pullback g').obj F) ((pullback g').obj G)) :=
  have : IsProper f' := MorphismProperty.of_isPullback H inferInstance
  Scheme.Modules.Hom.epi_of_forall_surjective_app _ (fun p ↦ p.property.1)
    (S'.isBasis_affineOpens.isOpenCover_mem_and_le hg)
    fun ⟨⟨_, i⟩, hV, hVU⟩ ↦ f'.surjective_pushforward_μ_app
      (f.surjective_sectionsFunctor_μ_pullback_preimage_of_forall_fiber F G (hU i) (hFU i) (hGU i)
        (hFGU i) (hF₁ i) (hG₁ i) (h i) H hV hVU)

include hF hG hFG hcov in
/-- **Multiplication of direct images from an affine cover.** Let `f : X ⟶ S` be proper with `S`
locally Noetherian, `F` and `G` coherent sheaves on `X` such that `F`, `G` and `F ⊗ G` are flat over
`S`, and `U i` affine opens covering `S`. Under the conditions of
`epi_pushforward_μ_pullback_of_iSup_eq_top` at the points closed in some `U i`,
`f_* F ⊗ f_* G ⟶ f_* (F ⊗ G)` is an epimorphism. -/
theorem epi_pushforward_μ_of_iSup_eq_top : Epi (μ (pushforward f) F G) :=
  Scheme.Modules.Hom.epi_of_forall_surjective_app _ hU hcov fun i ↦ f.surjective_pushforward_μ_app
    (f.surjective_sectionsFunctor_μ_preimage_of_forall_fiber F G (hU i)
      (fun x _ ↦ isFlatOver_iff.mp hF x) (fun x _ ↦ isFlatOver_iff.mp hG x)
      (fun x _ ↦ isFlatOver_iff.mp hFG x) (hF₁ i) (hG₁ i) (h i))

end Cover

variable (hF₁ : ∀ s : S, Subsingleton (Cohomology ((pullback (f.fiberι s)).obj F) 1))
  (hG₁ : ∀ s : S, Subsingleton (Cohomology ((pullback (f.fiberι s)).obj G) 1))
  (h : ∀ s : S, ∃ (K : Type u) (_ : Field K) (b : Spec (.of K) ⟶ S),
    b (IsLocalRing.closedPoint K) = s ∧ Function.Surjective (μ (sectionsFunctor ⊤)
      ((pullback (Limits.pullback.fst f b)).obj F) ((pullback (Limits.pullback.fst f b)).obj G)))

include hF hG hFG hF₁ hG₁ h

/-- **Multiplication of direct images from the fibres.** Under the hypotheses on `f`, `F` and `G` of
`epi_pushforward_μ_of_iSup_eq_top`, with the conditions on the point `s` asked for every `s` in `S`
instead of a cover, `f_* F ⊗ f_* G ⟶ f_* (F ⊗ G)` is an epimorphism. -/
theorem epi_pushforward_μ_of_forall_fiber : Epi (μ (pushforward f) F G) :=
  f.epi_pushforward_μ_of_iSup_eq_top F G hF hG hFG (fun U : S.affineOpens ↦ U.property)
    (iSup_affineOpens_eq_top S) (fun _ _ _ ↦ hF₁ _) (fun _ _ _ ↦ hG₁ _) fun _ _ _ ↦ h _

/-- **Multiplication of direct images from the fibres, universally.** In the situation of
`epi_pushforward_μ_of_forall_fiber`, `f'_* g'^* F ⊗ f'_* g'^* G ⟶ f'_* (g'^* F ⊗ g'^* G)` is an
epimorphism for every base change `f' : X' ⟶ S'` of `f`, with projection `g' : X' ⟶ X`. -/
theorem epi_pushforward_μ_pullback_of_forall_fiber
    {S' X' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} (H : IsPullback g' f' f g) :
    Epi (μ (pushforward f') ((pullback g').obj F) ((pullback g').obj G)) :=
  f.epi_pushforward_μ_pullback_of_iSup_eq_top F G (fun U : S.affineOpens ↦ U.property)
    (fun _ x _ ↦ isFlatOver_iff.mp hF x) (fun _ x _ ↦ isFlatOver_iff.mp hG x)
    (fun _ x _ ↦ isFlatOver_iff.mp hFG x) (fun _ _ _ ↦ hF₁ _) (fun _ _ _ ↦ hG₁ _) (fun _ _ _ ↦ h _)
    (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) H

end AlgebraicGeometry.Scheme.Hom

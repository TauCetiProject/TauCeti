/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.MeasureTheory.Group.Lattice
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic.RealPoints
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Commensurable
import TauCeti.MeasureTheory.Group.Conjugation
import TauCeti.MeasureTheory.Group.Lattice.Commensurable
import TauCeti.MeasureTheory.Group.Lattice.Map
import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteComponents
import TauCeti.Topology.Algebra.Group.Strict
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Arithmetic lattices in real Lie groups

Let `G` be a real Lie group with finitely many connected components, with identity component `G⁰`.
A lattice `Γ` in `G` is *arithmetic* when there are a connected semisimple group `𝐇` over `ℚ`, a
continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G⁰` with compact kernel, and an arithmetic subgroup
`Λ` of `𝐇(ℚ)` such that `p(Λ ∩ 𝐇(ℝ)⁰)` is commensurable with `Γ ∩ G⁰`. The kernel of `p` cannot be
required to be trivial: some arithmetic lattices need compact factors of `𝐇(ℝ)`, for example those
obtained from a group over a number field larger than `ℚ` by restriction of scalars and projection
away from the compact archimedean factors.

The pair `(𝐇, p)` is a `TauCeti.RationalSemisimplePresentation G`, since `p` presents the abstract
group `G⁰` as the quotient of `𝐇(ℝ)⁰` by a compact normal subgroup, and `p(Λ ∩ 𝐇(ℝ)⁰)` is
`TauCeti.RationalSemisimplePresentation.image`. The definition only uses the topological group
structure of `G`, so it is stated for topological groups. For a real Lie group `G`, and more
generally when `G` is Hausdorff and `G⁰` is a Baire space, `G⁰` also has the quotient topology,
since `p` is then a proper map (`TauCeti.RationalSemisimplePresentation.isProperMap_hom`).
Arithmetic subgroups of `𝐇(ℚ)` are the `∅`-arithmetic subgroups of
`TauCeti.AdelicPoints.IsSArithmetic` for the Dedekind domain `ℤ`.

The condition does not depend on the choice of `Λ`, and depends only on the commensurability class
of `Γ`; it is preserved by isomorphisms of topological groups, in particular by automorphisms of
`G`. When `G` has finitely many components it can be tested in `G` instead of `G⁰`.

When `G` is Hausdorff and locally compact, the group `p(Λ ∩ 𝐇(ℝ)⁰)` is discrete in `G⁰`
(`TauCeti.RationalSemisimplePresentation.discreteTopology_image`). Finite covolume of `Γ` is a
separate condition of the definition; for `G` a real Lie group with finitely many components, it
classically follows from the other condition by the theorem of Borel and Harish-Chandra.

## Main definitions

* `TauCeti.RationalSemisimplePresentation G`: a connected semisimple group `𝐇` over `ℚ` with a
  continuous surjection `𝐇(ℝ)⁰ → G⁰` with compact kernel.
* `TauCeti.RationalSemisimplePresentation.ofConnectedComponentOfOne`: the presentation given by a
  continuous surjection `𝐇(ℝ)⁰ → G` with compact kernel.
* `TauCeti.RationalSemisimplePresentation.image`: the subgroup `p(Λ ∩ 𝐇(ℝ)⁰)` of `G⁰`.
* `Subgroup.IsArithmeticLattice Γ μ`: `Γ` is an arithmetic lattice for the Haar measure `μ`.

## Main results

* `TauCeti.RationalSemisimplePresentation.discreteTopology_image`: `p(Λ ∩ 𝐇(ℝ)⁰)` is discrete, for
  `G` Hausdorff and `G⁰` a Baire space.
* `Subgroup.isArithmeticLattice_iff_forall`: independence of the arithmetic subgroup `Λ`.
* `Subgroup.Commensurable.isArithmeticLattice_iff`: arithmeticity depends only on the
  commensurability class of the lattice.
* `ContinuousMulEquiv.isArithmeticLattice_map_iff`: invariance under isomorphisms, in particular
  under automorphisms of `G`.
* `Subgroup.isArithmeticLattice_iff_commensurable_map_subtype`: for `G` with finitely many
  components, `Γ` is commensurable in `G` with `p(Λ ∩ 𝐇(ℝ)⁰)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, pp. 33–35.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §8, pp. 26–30.
-/

public section

open IsDedekindDomain MeasureTheory
open Subgroup (connectedComponentOfOne)
open TauCeti.AdelicPoints

namespace TauCeti

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

variable (G) in
/-- A **rational semisimple presentation** of a topological group `G`: a connected semisimple group
`𝐇` over `ℚ` with a continuous surjective homomorphism `𝐇(ℝ)⁰ → G⁰` with compact kernel, where `⁰`
denotes the identity component. It presents `G⁰`, as an abstract group, as the quotient of `𝐇(ℝ)⁰`
by the kernel. The topology of `G⁰` is the quotient topology when `G` is Hausdorff and `G⁰` is a
Baire space (`TauCeti.RationalSemisimplePresentation.isProperMap_hom`), but it may be coarser for
other topological groups. The kernel may have positive dimension, so the homomorphism need not be a
covering. -/
structure RationalSemisimplePresentation where
  /-- The coordinate Hopf algebra of the group `𝐇`. -/
  coord : FiniteTypeCommHopfAlgCat.{0, 0} ℚ
  /-- The group `𝐇` is semisimple; this includes that it is connected. -/
  semisimple : semisimpleCommHopfAlgProperty ℚ coord
  /-- The homomorphism `𝐇(ℝ)⁰ → G⁰`. -/
  hom : connectedComponentOfOne (WithConv (coord →ₐ[ℚ] ℝ)) →ₜ* connectedComponentOfOne G
  /-- The homomorphism `𝐇(ℝ)⁰ → G⁰` is surjective. -/
  surjective_hom : Function.Surjective hom
  /-- The kernel of `𝐇(ℝ)⁰ → G⁰` is compact. -/
  isCompact_ker_hom : IsCompact
    (hom.toMonoidHom.ker : Set (connectedComponentOfOne (WithConv (coord →ₐ[ℚ] ℝ))))

namespace RationalSemisimplePresentation

variable (C : RationalSemisimplePresentation G) {Λ Λ' : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ))}

/-- The subgroup `p(Λ ∩ 𝐇(ℝ)⁰)` of `G⁰` attached to a subgroup `Λ` of `𝐇(ℚ)`. -/
noncomputable def image (Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ))) :
    Subgroup (connectedComponentOfOne G) :=
  ((Λ.map (rationalToReal ℚ C.coord)).subgroupOf (connectedComponentOfOne _)).map
    C.hom.toMonoidHom

/-- The definition of `RationalSemisimplePresentation.image`. -/
theorem image_def (Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ))) :
    C.image Λ = ((Λ.map (rationalToReal ℚ C.coord)).subgroupOf
      (connectedComponentOfOne _)).map C.hom.toMonoidHom :=
  (rfl)

/-- An element of `G⁰` lies in `p(Λ ∩ 𝐇(ℝ)⁰)` exactly when it is the image of an element of
`𝐇(ℝ)⁰` that comes from `Λ`. -/
@[simp]
theorem mem_image_iff {g : connectedComponentOfOne G} :
    g ∈ C.image Λ ↔ ∃ x : connectedComponentOfOne (WithConv (C.coord →ₐ[ℚ] ℝ)),
      (∃ γ ∈ Λ, rationalToReal ℚ C.coord γ = x) ∧ C.hom x = g := by
  simp [image_def, Subgroup.mem_map, Subgroup.mem_subgroupOf]

/-- A larger subgroup of `𝐇(ℚ)` has a larger image. -/
theorem image_mono (h : Λ ≤ Λ') : C.image Λ ≤ C.image Λ' :=
  Subgroup.map_mono (Subgroup.comap_mono (Subgroup.map_mono h))

/-- Only the elements of `Λ` lying in `𝐇(ℝ)⁰` contribute to the image. -/
theorem image_inf_comap_connectedComponentOfOne (Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ))) :
    C.image (Λ ⊓ (connectedComponentOfOne (WithConv (C.coord →ₐ[ℚ] ℝ))).comap
      (rationalToReal ℚ C.coord)) = C.image Λ := by
  simp only [image_def, Subgroup.map_inf_comap, Subgroup.inf_subgroupOf_right]

/-- Commensurable subgroups of `𝐇(ℚ)` have commensurable images. -/
theorem commensurable_image (h : Λ.Commensurable Λ') :
    (C.image Λ).Commensurable (C.image Λ') :=
  ((h.map _).comap _).map _

/-- **Independence of the arithmetic subgroup**: any two arithmetic subgroups of `𝐇(ℚ)` have
commensurable images. -/
theorem _root_.TauCeti.AdelicPoints.IsSArithmetic.commensurable_image
    (h : IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ)
    (h' : IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ') :
    (C.image Λ).Commensurable (C.image Λ') :=
  -- `IsSArithmetic.commensurable` needs the rings of integers of the completions of `ℚ` to be
  -- compact, an instance supplied by the import `AdicValuation.ValuativeRel`.
  C.commensurable_image (h.commensurable h')

/-- The homomorphism `𝐇(ℝ)⁰ → G⁰` of a rational semisimple presentation is proper when `G` is
Hausdorff and `G⁰` is a Baire space, for instance when `G` is locally compact: it is open by the
open mapping theorem, and its kernel is compact. -/
theorem isProperMap_hom [T2Space G] [BaireSpace (connectedComponentOfOne G)] :
    IsProperMap C.hom := by
  have : SecondCountableTopology (connectedComponentOfOne (WithConv (C.coord →ₐ[ℚ] ℝ))) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace (connectedComponentOfOne (WithConv (C.coord →ₐ[ℚ] ℝ))) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have h : IsOpenMap C.hom.toMonoidHom :=
    C.hom.toMonoidHom.isOpenMap_of_sigmaCompact C.surjective_hom C.hom.continuous
  exact MonoidHom.isProperMap_iff_isStrictMap_and_isCompact_ker.2
    ⟨h.isStrictMap C.hom.continuous, C.isCompact_ker_hom⟩

/-- **The image of an arithmetic subgroup is discrete**, when `G` is Hausdorff and `G⁰` is a Baire
space, for instance when `G` is locally compact. -/
theorem discreteTopology_image [T2Space G] [BaireSpace (connectedComponentOfOne G)]
    (h : IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ) : DiscreteTopology (C.image Λ) := by
  have := h.discreteTopology_map_rationalToReal
  exact C.isProperMap_hom.isClosedMap.discreteTopology_subgroup_map

section OfConnectedComponentOfOne

variable (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ) (hH : semisimpleCommHopfAlgProperty ℚ H)
  (p : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)) →ₜ* G) (hp : Function.Surjective p)
  (hk : IsCompact (p.toMonoidHom.ker : Set (connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)))))

/-- A continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G` with compact kernel, for a connected
semisimple group `𝐇` over `ℚ`, gives a rational semisimple presentation of `G`. Such a `G` is
connected. -/
@[expose] noncomputable def ofConnectedComponentOfOne : RationalSemisimplePresentation G where
  coord := H
  semisimple := hH
  hom :=
    { toMonoidHom := p.toMonoidHom.codRestrict _ fun x ↦ p.mem_connectedComponentOfOne x
      continuous_toFun := p.continuous.subtype_mk _ }
  surjective_hom g := by
    obtain ⟨x, hx⟩ := hp g
    exact ⟨x, Subtype.ext hx⟩
  isCompact_ker_hom := by
    convert hk using 1
    exact congrArg SetLike.coe (MonoidHom.ker_codRestrict _ _ _)

/-- The coordinate Hopf algebra of the presentation given by a surjection from the identity
component of the real points. -/
@[simp]
theorem ofConnectedComponentOfOne_coord : (ofConnectedComponentOfOne H hH p hp hk).coord = H :=
  (rfl)

/-- The homomorphism of the presentation given by a surjection `p` from the identity component of
the real points acts as `p`. -/
@[simp]
theorem coe_ofConnectedComponentOfOne_hom_apply
    (x : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ))) :
    ((ofConnectedComponentOfOne H hH p hp hk).hom x : G) = p x :=
  (rfl)

/-- In the presentation given by `p : 𝐇(ℝ)⁰ → G`, the image of `Λ` is `p(Λ ∩ 𝐇(ℝ)⁰)`. -/
theorem map_subtype_image_ofConnectedComponentOfOne (Λ : Subgroup (WithConv (H →ₐ[ℚ] ℚ))) :
    ((ofConnectedComponentOfOne H hH p hp hk).image Λ).map (connectedComponentOfOne G).subtype =
      ((Λ.map (rationalToReal ℚ H)).subgroupOf (connectedComponentOfOne _)).map p.toMonoidHom := by
  have hcomp : (connectedComponentOfOne G).subtype.comp
      (ofConnectedComponentOfOne H hH p hp hk).hom.toMonoidHom = p.toMonoidHom :=
    MonoidHom.ext (coe_ofConnectedComponentOfOne_hom_apply H hH p hp hk)
  -- `Λ` is a subgroup of the rational points of the presentation only because its field `coord`
  -- unfolds to `H`, so `image_def` cannot be a rewrite.
  exact (congrArg _ (image_def (ofConnectedComponentOfOne H hH p hp hk) Λ)).trans <|
    (Subgroup.map_map _ _ _).trans (congrArg (Subgroup.map · _) hcomp)

end OfConnectedComponentOfOne

/-- The homomorphism underlying the restriction of a continuous homomorphism to a subgroup. -/
private theorem toMonoidHom_comp_subgroupSubtype {A B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] (f : A →ₜ* B) (S : Subgroup A) :
    (f.comp (ContinuousMonoidHom.subgroupSubtype S)).toMonoidHom =
      f.toMonoidHom.comp S.subtype := by
  simp only [ContinuousMonoidHom.coe_toMonoidHom, ContinuousMonoidHom.toMonoidHom_comp,
    ContinuousMonoidHom.coe_subgroupSubtype]

/-- A continuous surjective homomorphism `f : 𝐇(ℝ) → G` with compact kernel, for a connected
semisimple group `𝐇` over `ℚ` with `𝐇(ℝ)` connected, gives a rational semisimple presentation of
`G`. -/
@[expose] noncomputable def ofSurjective (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (hH : semisimpleCommHopfAlgProperty ℚ H) [ConnectedSpace (WithConv (H →ₐ[ℚ] ℝ))]
    (f : WithConv (H →ₐ[ℚ] ℝ) →ₜ* G) (hf : Function.Surjective f)
    (hk : IsCompact (f.toMonoidHom.ker : Set (WithConv (H →ₐ[ℚ] ℝ)))) :
    RationalSemisimplePresentation G :=
  ofConnectedComponentOfOne H hH
    (f.comp (ContinuousMonoidHom.subgroupSubtype _))
    (by
      rw [ContinuousMonoidHom.coe_comp]
      exact hf.comp fun x ↦ ⟨⟨x, by simp⟩, ContinuousMonoidHom.subgroupSubtype_apply _ _⟩)
    (by
      rw [toMonoidHom_comp_subgroupSubtype, ← MonoidHom.comap_ker, Subgroup.coe_comap]
      have hι := (Subgroup.isClosed_connectedComponentOfOne
        (G := WithConv (H →ₐ[ℚ] ℝ))).isClosedEmbedding_subtypeVal
      exact hι.isCompact_preimage hk)

/-- The coordinate Hopf algebra of the presentation given by a surjection from the real points. -/
@[simp]
theorem ofSurjective_coord (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (hH : semisimpleCommHopfAlgProperty ℚ H) [ConnectedSpace (WithConv (H →ₐ[ℚ] ℝ))]
    (f : WithConv (H →ₐ[ℚ] ℝ) →ₜ* G) (hf : Function.Surjective f)
    (hk : IsCompact (f.toMonoidHom.ker : Set (WithConv (H →ₐ[ℚ] ℝ)))) :
    (ofSurjective H hH f hf hk).coord = H :=
  (rfl)

/-- The homomorphism of the presentation given by a surjection `f` from the real points acts as
`f`. -/
@[simp]
theorem coe_ofSurjective_hom_apply (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (hH : semisimpleCommHopfAlgProperty ℚ H) [ConnectedSpace (WithConv (H →ₐ[ℚ] ℝ))]
    (f : WithConv (H →ₐ[ℚ] ℝ) →ₜ* G) (hf : Function.Surjective f)
    (hk : IsCompact (f.toMonoidHom.ker : Set (WithConv (H →ₐ[ℚ] ℝ))))
    (x : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ))) :
    ((ofSurjective H hH f hf hk).hom x : G) = f x :=
  (rfl)

/-- In the presentation given by `f : 𝐇(ℝ) → G`, the image of `Λ` is `f(Λ)`. -/
theorem map_subtype_image_ofSurjective (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (hH : semisimpleCommHopfAlgProperty ℚ H) [ConnectedSpace (WithConv (H →ₐ[ℚ] ℝ))]
    (f : WithConv (H →ₐ[ℚ] ℝ) →ₜ* G) (hf : Function.Surjective f)
    (hk : IsCompact (f.toMonoidHom.ker : Set (WithConv (H →ₐ[ℚ] ℝ))))
    (Λ : Subgroup (WithConv (H →ₐ[ℚ] ℚ))) :
    ((ofSurjective H hH f hf hk).image Λ).map (connectedComponentOfOne G).subtype =
      (Λ.map (rationalToReal ℚ H)).map f.toMonoidHom := by
  -- `ofSurjective` is by definition the presentation given by the restriction of `f` to `𝐇(ℝ)⁰`.
  refine (map_subtype_image_ofConnectedComponentOfOne H hH _ _ _ Λ).trans ?_
  rw [toMonoidHom_comp_subgroupSubtype, ← Subgroup.map_map]
  exact congrArg (Subgroup.map f.toMonoidHom) (Subgroup.map_subgroupOf_eq_of_le (by simp))

/-- Transport of a rational semisimple presentation along an isomorphism of topological groups. -/
@[expose] noncomputable def map (e : G ≃ₜ* G') : RationalSemisimplePresentation G' where
  coord := C.coord
  semisimple := C.semisimple
  hom := (ContinuousMonoidHom.ofClass e.connectedComponentOfOneCongr).comp C.hom
  surjective_hom := by
    rw [ContinuousMonoidHom.coe_comp, ContinuousMonoidHom.coe_ofClass]
    exact e.connectedComponentOfOneCongr.surjective.comp C.surjective_hom
  isCompact_ker_hom := by
    have h : ((ContinuousMonoidHom.ofClass e.connectedComponentOfOneCongr).comp
        C.hom).toMonoidHom.ker = C.hom.toMonoidHom.ker :=
      -- The composite of continuous homomorphisms is by definition that of the homomorphisms.
      MonoidHom.ker_comp_of_injective C.hom.toMonoidHom
        (ContinuousMonoidHom.ofClass e.connectedComponentOfOneCongr).toMonoidHom
        e.connectedComponentOfOneCongr.injective
    exact h ▸ C.isCompact_ker_hom

/-- The coordinate Hopf algebra of a transported presentation is unchanged. -/
@[simp]
theorem map_coord (e : G ≃ₜ* G') : (C.map e).coord = C.coord :=
  (rfl)

/-- The homomorphism of a transported presentation is the original one followed by the isomorphism
of identity components. -/
@[simp]
theorem map_hom_apply (e : G ≃ₜ* G') (x : connectedComponentOfOne (WithConv (C.coord →ₐ[ℚ] ℝ))) :
    (C.map e).hom x = e.connectedComponentOfOneCongr (C.hom x) :=
  (rfl)

/-- Images in a transported presentation are the transported images. -/
theorem image_map (e : G ≃ₜ* G') (Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ))) :
    (C.map e).image Λ =
      (C.image Λ).map (e.connectedComponentOfOneCongr : _ →* connectedComponentOfOne G') :=
  -- The homomorphism of `C.map e` is by definition the composite of that of `C` with `e` on
  -- identity components. This cannot be a rewrite: `Λ` is a subgroup of the rational points of
  -- `C.map e` only because `(C.map e).coord` unfolds to `C.coord`.
  (Subgroup.map_map _ _ _).symm

end RationalSemisimplePresentation

end TauCeti

open TauCeti

namespace Subgroup

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [MeasurableSpace G']
  {Γ Γ' : Subgroup G} {μ : Measure G}

/-- A subgroup `Γ` of `G` is an **arithmetic lattice**, with respect to the Haar measure `μ`, if it
is a lattice and there are a connected semisimple group `𝐇` over `ℚ`, a continuous surjective
homomorphism `p : 𝐇(ℝ)⁰ → G⁰` with compact kernel, and an arithmetic subgroup `Λ` of `𝐇(ℚ)` such
that `p(Λ ∩ 𝐇(ℝ)⁰)` is commensurable with `Γ ∩ G⁰`. The intended setting is a real Lie group `G`
with finitely many connected components.

Any arithmetic subgroup `Λ` of `𝐇(ℚ)` may be used (`Subgroup.isArithmeticLattice_iff_forall`), and
the choice of Haar measure does not matter (`Subgroup.IsArithmeticLattice.of_isHaarMeasure`). -/
structure IsArithmeticLattice (Γ : Subgroup G) (μ : Measure G) : Prop extends Γ.IsLattice μ where
  /-- The lattice comes from an arithmetic subgroup of a semisimple group over `ℚ`. -/
  exists_commensurable_image : ∃ (C : RationalSemisimplePresentation G)
    (Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ))),
      IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ ∧
        (C.image Λ).Commensurable (Γ.subgroupOf (connectedComponentOfOne G))

/-- **Independence of the arithmetic subgroup.** A lattice `Γ` is arithmetic exactly when there is
a rational semisimple presentation `(𝐇, p)` of `G` such that, for every arithmetic subgroup `Λ` of
`𝐇(ℚ)`, the group `p(Λ ∩ 𝐇(ℝ)⁰)` is commensurable with `Γ ∩ G⁰`. -/
theorem isArithmeticLattice_iff_forall :
    Γ.IsArithmeticLattice μ ↔ Γ.IsLattice μ ∧ ∃ C : RationalSemisimplePresentation G,
      ∀ Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ)),
        IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ →
          (C.image Λ).Commensurable (Γ.subgroupOf (connectedComponentOfOne G)) :=
  ⟨fun ⟨h, C, _, hΛ, hC⟩ ↦ ⟨h, C, fun _ hΛ' ↦ (hΛ'.commensurable_image C hΛ).trans hC⟩,
    fun ⟨h, C, hC⟩ ↦
      let ⟨Λ, hΛ⟩ := exists_isSArithmetic ℚ C.coord (∅ : Set (HeightOneSpectrum ℤ))
      ⟨h, C, Λ, hΛ, hC Λ hΛ⟩⟩

/-- Being an arithmetic lattice does not depend on the choice of Haar measure. -/
theorem IsArithmeticLattice.of_isHaarMeasure [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {ν : Measure G} [ν.IsHaarMeasure] (h : Γ.IsArithmeticLattice μ) :
    Γ.IsArithmeticLattice ν :=
  ⟨h.toIsLattice.of_isHaarMeasure, h.exists_commensurable_image⟩

section Commensurable

variable [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- A subgroup commensurable with an arithmetic lattice is an arithmetic lattice. -/
theorem IsArithmeticLattice.of_commensurable (h : Γ.IsArithmeticLattice μ)
    (hc : Γ.Commensurable Γ') : Γ'.IsArithmeticLattice μ :=
  let ⟨C, Λ, hΛ, hC⟩ := h.exists_commensurable_image
  ⟨hc.isLattice_iff.1 h.toIsLattice, C, Λ, hΛ, hC.trans (hc.comap _)⟩

/-- **Arithmeticity depends only on the commensurability class of the lattice.** -/
theorem Commensurable.isArithmeticLattice_iff (hc : Γ.Commensurable Γ') :
    Γ.IsArithmeticLattice μ ↔ Γ'.IsArithmeticLattice μ :=
  ⟨fun h ↦ h.of_commensurable hc, fun h ↦ h.of_commensurable hc.symm⟩

/-- A subgroup of finite index in an arithmetic lattice is an arithmetic lattice. -/
theorem IsArithmeticLattice.of_le (h : Γ.IsArithmeticLattice μ) (hle : Γ' ≤ Γ)
    [Γ'.IsFiniteRelIndex Γ] : Γ'.IsArithmeticLattice μ :=
  h.of_commensurable ⟨isFiniteRelIndex_of_le_left _ hle, inferInstance⟩

end Commensurable

/-- **Arithmeticity tested in the whole group.** If `G` has finitely many connected components, a
lattice `Γ` is arithmetic exactly when it is commensurable, as a subgroup of `G`, with
`p(Λ ∩ 𝐇(ℝ)⁰)` for some rational semisimple presentation `(𝐇, p)` and some arithmetic subgroup
`Λ`. -/
theorem isArithmeticLattice_iff_commensurable_map_subtype [Finite (ConnectedComponents G)] :
    Γ.IsArithmeticLattice μ ↔ Γ.IsLattice μ ∧ ∃ (C : RationalSemisimplePresentation G)
      (Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ))),
        IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ ∧
          ((C.image Λ).map (connectedComponentOfOne G).subtype).Commensurable Γ := by
  have hΓ : ((Γ.subgroupOf (connectedComponentOfOne G)).map
      (connectedComponentOfOne G).subtype).Commensurable Γ := by
    rw [subgroupOf_map_subtype]
    simpa using (Commensurable.refl Γ).inf (Commensurable.top_right_iff.2
      (inferInstance : (connectedComponentOfOne G).FiniteIndex))
  have key (Δ : Subgroup (connectedComponentOfOne G)) :
      Δ.Commensurable (Γ.subgroupOf (connectedComponentOfOne G)) ↔
        (Δ.map (connectedComponentOfOne G).subtype).Commensurable Γ := by
    rw [← Commensurable.map_injective_iff (connectedComponentOfOne G).subtype_injective]
    exact ⟨fun h ↦ h.trans hΓ, fun h ↦ h.trans hΓ.symm⟩
  simp only [← key]
  exact ⟨fun h ↦ ⟨h.toIsLattice, h.exists_commensurable_image⟩, fun h ↦ ⟨h.1, h.2⟩⟩

section Map

variable [BorelSpace G] [BorelSpace G']

/-- **An isomorphism of topological groups carries arithmetic lattices to arithmetic lattices**,
for the image of the Haar measure. -/
theorem IsArithmeticLattice.map (h : Γ.IsArithmeticLattice μ) (e : G ≃ₜ* G') :
    (Γ.map (e : G →* G')).IsArithmeticLattice (μ.map e) := by
  obtain ⟨C, Λ, hΛ, hC⟩ := h.exists_commensurable_image
  refine ⟨h.toIsLattice.map e, C.map e, Λ, hΛ, ?_⟩
  rw [C.image_map, ← e.map_connectedComponentOfOneCongr_subgroupOf]
  exact hC.map _

/-- A conjugate of an arithmetic lattice is an arithmetic lattice. -/
theorem IsArithmeticLattice.map_conj (h : Γ.IsArithmeticLattice μ) (g : G) :
    (Γ.map (MulAut.conj g : G →* G)).IsArithmeticLattice μ := by
  have := h.isHaarMeasure
  have := h.isMulRightInvariant
  have hg : (MulAut.conj g : G →* G) = (ContinuousAut.conj g : G →* G) :=
    MonoidHom.ext fun x ↦ (ContinuousAut.conj_apply g x).symm
  have hμ : μ.map (ContinuousAut.conj g) = μ := by
    rw [show ⇑(ContinuousAut.conj g) = fun x ↦ g * x * g⁻¹ from
      funext (ContinuousAut.conj_apply g)]
    exact (measurePreserving_conj μ g).map_eq
  simpa only [hg, hμ] using h.map (ContinuousAut.conj g)

/-- **An isomorphism of topological groups preserves and reflects arithmetic lattices.** The Haar
measures on the two groups are arbitrary, so for `G' = G` this says that arithmetic lattices are
stable under the automorphisms of `G`. -/
theorem _root_.ContinuousMulEquiv.isArithmeticLattice_map_iff [LocallyCompactSpace G]
    [SecondCountableTopology G] (e : G ≃ₜ* G') [μ.IsHaarMeasure] {ν : Measure G'}
    [ν.IsHaarMeasure] :
    (Γ.map (e : G →* G')).IsArithmeticLattice ν ↔ Γ.IsArithmeticLattice μ :=
  e.map_iff_of_isHaarMeasure (P := IsArithmeticLattice) (P' := IsArithmeticLattice)
    (fun h ↦ h.map e) (fun h ↦ h.map e.symm) (fun h ↦ h.of_isHaarMeasure)
    fun h ↦ h.of_isHaarMeasure

end Map

end Subgroup

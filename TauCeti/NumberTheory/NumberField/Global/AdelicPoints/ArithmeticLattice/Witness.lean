/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ArithmeticLattice.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic.MatrixRepresentation
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Arithmetic lattices by integral matrices

A subgroup `Γ` of a topological group `G` has an *arithmetic witness* if there are a connected
semisimple group `𝐇` over `ℚ`, a continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G⁰` with compact
kernel, and a faithful representation `𝐇 ⊆ GL_N` over `ℚ`, such that `Γ` is commensurable with
`p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)`, where `𝐇(ℤ) = 𝐇(ℚ) ∩ GL_N(ℤ)`. Here `G⁰` is the identity component, so that
for connected `G` the homomorphism `p` is a surjection onto `G`.

If `G` has finitely many connected components, a lattice is arithmetic in the sense of
`Subgroup.IsArithmeticLattice`, which uses an arbitrary arithmetic subgroup of `𝐇(ℚ)`, exactly when
it has an arithmetic witness. The representation plays no role: a witness for one faithful
representation is a witness for all.

If `G` is Hausdorff and locally compact, a subgroup with an arithmetic witness is discrete. By the
theorem of Borel and Harish-Chandra it is even a lattice when `G` is a real Lie group with finitely
many connected components. That theorem is not used here, and finite covolume is a separate
condition in `Subgroup.isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness`.

## Main definitions

* `Subgroup.HasArithmeticWitness`: the existence of `𝐇`, `p` and `𝐇 ⊆ GL_N` as above.

## Main results

* `Subgroup.isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness`: for `G` with finitely many
  connected components, the arithmetic lattices are the lattices with an arithmetic witness.
* `Subgroup.hasArithmeticWitness_iff_exists_surjective`: for connected `G`, the description by a
  surjection `𝐇(ℝ)⁰ → G`.
* `Subgroup.hasArithmeticWitness_iff_forall`: independence of the representation.
* `Subgroup.Commensurable.hasArithmeticWitness_iff`,
  `ContinuousMulEquiv.hasArithmeticWitness_map_iff`, `Subgroup.hasArithmeticWitness_map_conj_iff`:
  invariance under commensurability, isomorphisms and conjugation.
* `Subgroup.HasArithmeticWitness.discreteTopology`: discreteness.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), for the definition by integral points of a faithful representation.
* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, Definition 5.1.19.
-/

public section

open IsDedekindDomain MeasureTheory TauCeti
open TauCeti.AdelicPoints

namespace Subgroup

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {Γ Γ' : Subgroup G}

/-- A subgroup `Γ` of `G` has an **arithmetic witness** if there are a connected semisimple group
`𝐇` over `ℚ`, a continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G⁰` with compact kernel, and a
faithful representation `e : 𝐇 → GL_N` over `ℚ`, such that `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` is commensurable with
`Γ`, where `𝐇(ℤ) = 𝐇(ℚ) ∩ GL_N(ℤ)` for the representation `e`. The pair `(𝐇, p)` is a
`TauCeti.RationalSemisimplePresentation G`. For connected `G`, where `G⁰ = G`, see
`Subgroup.hasArithmeticWitness_iff_exists_surjective`. -/
def HasArithmeticWitness (Γ : Subgroup G) : Prop :=
  ∃ (C : RationalSemisimplePresentation G) (e : GeneralLinear.ClosedImmersion ℚ C.coord),
    ((C.image (e.integralPoints ℤ)).map (connectedComponentOfOne G).subtype).Commensurable Γ

/-- Unfolding lemma for `Subgroup.HasArithmeticWitness`. -/
theorem hasArithmeticWitness_def :
    Γ.HasArithmeticWitness ↔ ∃ (C : RationalSemisimplePresentation G)
      (e : GeneralLinear.ClosedImmersion ℚ C.coord),
      ((C.image (e.integralPoints ℤ)).map (connectedComponentOfOne G).subtype).Commensurable Γ :=
  Iff.rfl

/-- **Independence of the arithmetic subgroup and of the representation.** If `Γ` has an arithmetic
witness, then for some `(𝐇, p)` the group `Γ` is commensurable with `p(Λ ∩ 𝐇(ℝ)⁰)` for every
arithmetic subgroup `Λ` of `𝐇(ℚ)`. -/
theorem hasArithmeticWitness_iff_forall_isSArithmetic :
    Γ.HasArithmeticWitness ↔ ∃ C : RationalSemisimplePresentation G,
      ∀ Λ : Subgroup (WithConv (C.coord →ₐ[ℚ] ℚ)),
        IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ →
          ((C.image Λ).map (connectedComponentOfOne G).subtype).Commensurable Γ := by
  refine ⟨fun ⟨C, e, hc⟩ ↦ ⟨C, fun Λ hΛ ↦ ?_⟩, fun ⟨C, hc⟩ ↦ ?_⟩
  · exact ((hΛ.commensurable_image C (e.isSArithmetic_integralPoints ℤ)).map _).trans hc
  · obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℚ C.coord) := inferInstance
    exact ⟨C, e, hc _ (e.isSArithmetic_integralPoints ℤ)⟩

/-- **Independence of the representation.** If `Γ` has an arithmetic witness, then for some `(𝐇, p)`
the group `Γ` is commensurable with `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` for every faithful representation of `𝐇`. -/
theorem hasArithmeticWitness_iff_forall :
    Γ.HasArithmeticWitness ↔ ∃ C : RationalSemisimplePresentation G,
      ∀ e : GeneralLinear.ClosedImmersion ℚ C.coord,
        ((C.image (e.integralPoints ℤ)).map
          (connectedComponentOfOne G).subtype).Commensurable Γ := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hc⟩ ↦ ?_⟩
  · obtain ⟨C, hc⟩ := hasArithmeticWitness_iff_forall_isSArithmetic.1 h
    exact ⟨C, fun e ↦ hc _ (e.isSArithmetic_integralPoints ℤ)⟩
  · obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℚ C.coord) := inferInstance
    exact ⟨C, e, hc e⟩

/-- **Arithmetic witnesses in a connected group.** If `G` is connected, a subgroup `Γ` has an
arithmetic witness exactly when it is commensurable with `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` for a connected
semisimple group `𝐇 ⊆ GL_N` over `ℚ` and a continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G` with
compact kernel. -/
theorem hasArithmeticWitness_iff_exists_surjective [ConnectedSpace G] :
    Γ.HasArithmeticWitness ↔ ∃ (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
      (p : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)) →ₜ* G)
      (e : GeneralLinear.ClosedImmersion ℚ H),
      semisimpleCommHopfAlgProperty ℚ H ∧ Function.Surjective p ∧
        IsCompact (p.toMonoidHom.ker : Set (connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)))) ∧
          ((((e.integralPoints ℤ).map (rationalToReal ℚ H)).subgroupOf
            (connectedComponentOfOne _)).map p.toMonoidHom).Commensurable Γ := by
  refine ⟨fun ⟨C, e, hc⟩ ↦ ?_, fun ⟨H, p, e, hH, hp, hk, hc⟩ ↦
    ⟨.ofConnectedComponentOfOne H hH p hp hk, e, ?_⟩⟩
  · have hcomp : ((ContinuousMonoidHom.subgroupSubtype _).comp C.hom).toMonoidHom =
        (connectedComponentOfOne G).subtype.comp C.hom.toMonoidHom := by
      simp only [ContinuousMonoidHom.coe_toMonoidHom, ContinuousMonoidHom.toMonoidHom_comp,
        ContinuousMonoidHom.coe_subgroupSubtype]
    refine ⟨C.coord, (ContinuousMonoidHom.subgroupSubtype _).comp C.hom, e, C.semisimple,
      ?_, ?_, ?_⟩
    · rw [ContinuousMonoidHom.coe_comp]
      exact Function.Surjective.comp
        (fun g ↦ ⟨⟨g, by simp⟩, ContinuousMonoidHom.subgroupSubtype_apply _ _⟩) C.surjective_hom
    · rw [hcomp, MonoidHom.ker_comp_of_injective _ _ (subtype_injective _)]
      exact C.isCompact_ker_hom
    · rwa [hcomp, ← map_map, ← C.image_def]
  · -- `e` is a representation of the group of the presentation only because its field `coord`
    -- unfolds to `H`, so this cannot be a rewrite.
    exact (congrArg (Commensurable · Γ)
      (RationalSemisimplePresentation.map_subtype_image_ofConnectedComponentOfOne H hH p hp hk
        (e.integralPoints ℤ))).mpr hc

/-- A subgroup commensurable with one that has an arithmetic witness has an arithmetic witness. -/
theorem HasArithmeticWitness.of_commensurable (h : Γ.HasArithmeticWitness)
    (hc : Γ.Commensurable Γ') : Γ'.HasArithmeticWitness :=
  let ⟨C, e, hΓ⟩ := h
  ⟨C, e, hΓ.trans hc⟩

/-- **Having an arithmetic witness depends only on the commensurability class.** -/
theorem Commensurable.hasArithmeticWitness_iff (hc : Γ.Commensurable Γ') :
    Γ.HasArithmeticWitness ↔ Γ'.HasArithmeticWitness :=
  ⟨fun h ↦ h.of_commensurable hc, fun h ↦ h.of_commensurable hc.symm⟩

/-- An isomorphism of topological groups carries arithmetic witnesses to arithmetic witnesses. -/
theorem HasArithmeticWitness.map (h : Γ.HasArithmeticWitness) (f : G ≃ₜ* G') :
    (Γ.map (f : G →* G')).HasArithmeticWitness := by
  obtain ⟨C, e, hΓ⟩ := h
  have hcomp : (connectedComponentOfOne G').subtype.comp
      (f.connectedComponentOfOneCongr : _ →* connectedComponentOfOne G') =
        (f : G →* G').comp (connectedComponentOfOne G).subtype :=
    MonoidHom.ext fun _ ↦ by simp
  have himage : ((C.image (e.integralPoints ℤ)).map
      (f.connectedComponentOfOneCongr : _ →* connectedComponentOfOne G')).map
        (connectedComponentOfOne G').subtype =
      ((C.image (e.integralPoints ℤ)).map (connectedComponentOfOne G).subtype).map
        (f : G →* G') := by
    rw [map_map, hcomp, ← map_map]
  -- `e` is a representation of the group of `C.map f` only because `(C.map f).coord` unfolds to
  -- `C.coord`, so `image_map` cannot be a rewrite.
  exact ⟨C.map f, e, (congrArg (Commensurable · _)
    ((congrArg _ (C.image_map f (e.integralPoints ℤ))).trans himage)).mpr (hΓ.map _)⟩

/-- **Arithmetic witnesses and isomorphisms**: an isomorphism of topological groups, in particular
an automorphism of `G`, preserves and reflects the existence of an arithmetic witness. -/
theorem _root_.ContinuousMulEquiv.hasArithmeticWitness_map_iff (f : G ≃ₜ* G') :
    (Γ.map (f : G →* G')).HasArithmeticWitness ↔ Γ.HasArithmeticWitness := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  have h' := h.map f.symm
  rwa [map_map, show ((f.symm : G' →* G).comp (f : G →* G')) = MonoidHom.id G from
    MonoidHom.ext fun x ↦ by simp, map_id] at h'

/-- **Arithmetic witnesses and conjugation**: a conjugate of `Γ` has an arithmetic witness exactly
when `Γ` has one. -/
theorem hasArithmeticWitness_map_conj_iff (g : G) :
    (Γ.map (MulAut.conj g : G →* G)).HasArithmeticWitness ↔ Γ.HasArithmeticWitness := by
  have hg : (MulAut.conj g : G →* G) = (ContinuousAut.conj g : G →* G) :=
    MonoidHom.ext fun x ↦ (ContinuousAut.conj_apply g x).symm
  rw [hg]
  exact ContinuousMulEquiv.hasArithmeticWitness_map_iff (ContinuousAut.conj g)

/-- **Subgroups with an arithmetic witness are discrete**, when `G` is Hausdorff and `G⁰` is a Baire
space, for instance when `G` is Hausdorff and locally compact. -/
theorem HasArithmeticWitness.discreteTopology [T2Space G] [BaireSpace (connectedComponentOfOne G)]
    (h : Γ.HasArithmeticWitness) : DiscreteTopology Γ := by
  obtain ⟨C, e, hc⟩ := h
  have : DiscreteTopology (C.image (e.integralPoints ℤ)) :=
    C.discreteTopology_image (e.isSArithmetic_integralPoints ℤ)
  exact hc.discreteTopology_iff.1 <|
    isClosed_connectedComponentOfOne.isClosedMap_subtypeVal.discreteTopology_subgroup_map
      (f := (connectedComponentOfOne G).subtype)

/-- **Arithmetic lattices by integral matrices.** If `G` has finitely many connected components, a
subgroup of `G` is an arithmetic lattice exactly when it is a lattice and has an arithmetic witness:
it is commensurable with `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` for a connected semisimple group `𝐇 ⊆ GL_N` over `ℚ` and
a continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G⁰` with compact kernel. -/
theorem isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness [Finite (ConnectedComponents G)]
    [MeasurableSpace G] {μ : Measure G} :
    Γ.IsArithmeticLattice μ ↔ Γ.IsLattice μ ∧ Γ.HasArithmeticWitness := by
  rw [isArithmeticLattice_iff_commensurable_map_subtype]
  refine and_congr_right fun _ ↦ ⟨fun ⟨C, Λ, hΛ, hC⟩ ↦ ?_, fun ⟨C, e, hc⟩ ↦
    ⟨C, e.integralPoints ℤ, e.isSArithmetic_integralPoints ℤ, hc⟩⟩
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℚ C.coord) := inferInstance
  exact ⟨C, e, (((e.isSArithmetic_integralPoints ℤ).commensurable_image C hΛ).map _).trans hC⟩

end Subgroup

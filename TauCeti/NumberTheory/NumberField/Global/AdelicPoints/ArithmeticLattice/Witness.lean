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
semisimple group `𝐇` over `ℚ`, a continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G` with compact
kernel, and a faithful representation `𝐇 ⊆ GL_N` over `ℚ`, such that `Γ` is commensurable with
`p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)`, where `𝐇(ℤ) = 𝐇(ℚ) ∩ GL_N(ℤ)`. Such a group `G` is connected.

For a connected group `G`, a lattice is arithmetic in the sense of `Subgroup.IsArithmeticLattice`,
which uses an arbitrary arithmetic subgroup of `𝐇(ℚ)`, exactly when it has an arithmetic witness.
The representation plays no role: a witness for one faithful representation is a witness for all.

If `G` is Hausdorff and locally compact, a subgroup with an arithmetic witness is discrete. By the
theorem of Borel and Harish-Chandra it is even a lattice when `G` is a real Lie group. That theorem
is not used here, and finite covolume is a separate condition in
`Subgroup.isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness`.

## Main definitions

* `Subgroup.HasArithmeticWitness`: the existence of `𝐇`, `p` and `𝐇 ⊆ GL_N` as above.

## Main results

* `Subgroup.isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness`: for connected `G`, the
  arithmetic lattices are the lattices with an arithmetic witness.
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

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  {Γ Γ' : Subgroup G}

/-- A subgroup `Γ` of `G` has an **arithmetic witness** if there are a connected semisimple group
`𝐇` over `ℚ`, a continuous surjective homomorphism `p : 𝐇(ℝ)⁰ → G` with compact kernel, and a
faithful representation `e : 𝐇 → GL_N` over `ℚ`, such that `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` is commensurable with
`Γ`, where `𝐇(ℤ) = 𝐇(ℚ) ∩ GL_N(ℤ)` for the representation `e`. -/
def HasArithmeticWitness (Γ : Subgroup G) : Prop :=
  ∃ (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (p : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)) →ₜ* G)
    (e : GeneralLinear.ClosedImmersion ℚ H),
    semisimpleCommHopfAlgProperty ℚ H ∧ Function.Surjective p ∧
      IsCompact (p.toMonoidHom.ker : Set (connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)))) ∧
        ((((e.integralPoints ℤ).map (rationalToReal ℚ H)).subgroupOf
          (connectedComponentOfOne _)).map p.toMonoidHom).Commensurable Γ

/-- Unfolding lemma for `Subgroup.HasArithmeticWitness`. -/
theorem hasArithmeticWitness_def :
    Γ.HasArithmeticWitness ↔ ∃ (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
      (p : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)) →ₜ* G)
      (e : GeneralLinear.ClosedImmersion ℚ H),
      semisimpleCommHopfAlgProperty ℚ H ∧ Function.Surjective p ∧
        IsCompact (p.toMonoidHom.ker : Set (connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)))) ∧
          ((((e.integralPoints ℤ).map (rationalToReal ℚ H)).subgroupOf
            (connectedComponentOfOne _)).map p.toMonoidHom).Commensurable Γ :=
  Iff.rfl

/-- **Independence of the arithmetic subgroup and of the representation.** If `Γ` has an arithmetic
witness, then for some `(𝐇, p)` the group `Γ` is commensurable with `p(Λ ∩ 𝐇(ℝ)⁰)` for every
arithmetic subgroup `Λ` of `𝐇(ℚ)`. -/
theorem hasArithmeticWitness_iff_forall_isSArithmetic :
    Γ.HasArithmeticWitness ↔ ∃ (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
      (p : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)) →ₜ* G),
      semisimpleCommHopfAlgProperty ℚ H ∧ Function.Surjective p ∧
        IsCompact (p.toMonoidHom.ker : Set (connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)))) ∧
          ∀ Λ : Subgroup (WithConv (H →ₐ[ℚ] ℚ)),
            IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Λ →
              (((Λ.map (rationalToReal ℚ H)).subgroupOf
                (connectedComponentOfOne _)).map p.toMonoidHom).Commensurable Γ := by
  refine ⟨fun ⟨H, p, e, hH, hp, hk, hc⟩ ↦ ⟨H, p, hH, hp, hk, fun Λ hΛ ↦ ?_⟩,
    fun ⟨H, p, hH, hp, hk, hc⟩ ↦ ?_⟩
  · exact ((((hΛ.commensurable (e.isSArithmetic_integralPoints ℤ)).map _).comap _).map _).trans hc
  · obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℚ H) := inferInstance
    exact ⟨H, p, e, hH, hp, hk, hc _ (e.isSArithmetic_integralPoints ℤ)⟩

/-- **Independence of the representation.** If `Γ` has an arithmetic witness, then for some `(𝐇, p)`
the group `Γ` is commensurable with `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` for every faithful representation of `𝐇`. -/
theorem hasArithmeticWitness_iff_forall :
    Γ.HasArithmeticWitness ↔ ∃ (H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
      (p : connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)) →ₜ* G),
      semisimpleCommHopfAlgProperty ℚ H ∧ Function.Surjective p ∧
        IsCompact (p.toMonoidHom.ker : Set (connectedComponentOfOne (WithConv (H →ₐ[ℚ] ℝ)))) ∧
          ∀ e : GeneralLinear.ClosedImmersion ℚ H,
            ((((e.integralPoints ℤ).map (rationalToReal ℚ H)).subgroupOf
              (connectedComponentOfOne _)).map p.toMonoidHom).Commensurable Γ := by
  refine ⟨fun h ↦ ?_, fun ⟨H, p, hH, hp, hk, hc⟩ ↦ ?_⟩
  · obtain ⟨H, p, hH, hp, hk, hc⟩ := hasArithmeticWitness_iff_forall_isSArithmetic.1 h
    exact ⟨H, p, hH, hp, hk, fun e ↦ hc _ (e.isSArithmetic_integralPoints ℤ)⟩
  · obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℚ H) := inferInstance
    exact ⟨H, p, e, hH, hp, hk, hc e⟩

/-- A group with a subgroup that has an arithmetic witness is connected, as a continuous image of
the identity component of the real points. -/
theorem HasArithmeticWitness.connectedSpace (h : Γ.HasArithmeticWitness) : ConnectedSpace G :=
  let ⟨_, p, _, _, hp, _⟩ := h
  hp.connectedSpace p.continuous

/-- A subgroup commensurable with one that has an arithmetic witness has an arithmetic witness. -/
theorem HasArithmeticWitness.of_commensurable (h : Γ.HasArithmeticWitness)
    (hc : Γ.Commensurable Γ') : Γ'.HasArithmeticWitness :=
  let ⟨H, p, e, hH, hp, hk, hΓ⟩ := h
  ⟨H, p, e, hH, hp, hk, hΓ.trans hc⟩

/-- **Having an arithmetic witness depends only on the commensurability class.** -/
theorem Commensurable.hasArithmeticWitness_iff (hc : Γ.Commensurable Γ') :
    Γ.HasArithmeticWitness ↔ Γ'.HasArithmeticWitness :=
  ⟨fun h ↦ h.of_commensurable hc, fun h ↦ h.of_commensurable hc.symm⟩

/-- An isomorphism of topological groups carries arithmetic witnesses to arithmetic witnesses. -/
theorem HasArithmeticWitness.map (h : Γ.HasArithmeticWitness) (f : G ≃ₜ* G') :
    (Γ.map (f : G →* G')).HasArithmeticWitness := by
  obtain ⟨H, p, e, hH, hp, hk, hΓ⟩ := h
  have hcomp : ((ContinuousMonoidHom.ofClass f).comp p).toMonoidHom =
      (f : G →* G').comp p.toMonoidHom := MonoidHom.ext fun _ ↦ by simp
  refine ⟨H, (ContinuousMonoidHom.ofClass f).comp p, e, hH, ?_, ?_, ?_⟩
  · simpa using f.surjective.comp hp
  · rwa [hcomp, MonoidHom.ker_comp_of_injective _ _ f.injective]
  · rw [hcomp, ← map_map]
    exact hΓ.map _

/-- **Arithmetic witnesses and isomorphisms**: an isomorphism of topological groups, in particular
an automorphism of `G`, preserves and reflects the existence of an arithmetic witness. -/
theorem _root_.ContinuousMulEquiv.hasArithmeticWitness_map_iff (f : G ≃ₜ* G') :
    (Γ.map (f : G →* G')).HasArithmeticWitness ↔ Γ.HasArithmeticWitness := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  have h' := h.map f.symm
  rwa [map_map, show ((f.symm : G' →* G).comp (f : G →* G')) = MonoidHom.id G from
    MonoidHom.ext fun x ↦ by simp, map_id] at h'

section IsTopologicalGroup

variable [IsTopologicalGroup G]

/-- **Arithmetic witnesses and conjugation**: a conjugate of `Γ` has an arithmetic witness exactly
when `Γ` has one. -/
theorem hasArithmeticWitness_map_conj_iff (g : G) :
    (Γ.map (MulAut.conj g : G →* G)).HasArithmeticWitness ↔ Γ.HasArithmeticWitness := by
  have hg : (MulAut.conj g : G →* G) = (ContinuousAut.conj g : G →* G) :=
    MonoidHom.ext fun x ↦ (ContinuousAut.conj_apply g x).symm
  rw [hg]
  exact ContinuousMulEquiv.hasArithmeticWitness_map_iff (ContinuousAut.conj g)

/-- **Subgroups with an arithmetic witness are discrete**, in a Hausdorff group that is a Baire
space, for instance in a locally compact Hausdorff group. -/
theorem HasArithmeticWitness.discreteTopology [T2Space G] [BaireSpace G]
    (h : Γ.HasArithmeticWitness) : DiscreteTopology Γ := by
  have := h.connectedSpace
  obtain ⟨H, p, e, hH, hp, hk, hc⟩ := h
  let C := RationalSemisimplePresentation.ofConnectedComponentOfOne H hH p hp hk
  have hopen : IsOpen (connectedComponentOfOne G : Set G) := by
    rw [connectedComponentOfOne_eq_top_iff.2 this]
    exact isOpen_univ
  have : BaireSpace (connectedComponentOfOne G) := hopen.baireSpace
  have : DiscreteTopology (C.image (e.integralPoints ℤ)) :=
    C.discreteTopology_image (e.isSArithmetic_integralPoints ℤ)
  have h := isClosed_connectedComponentOfOne.isClosedMap_subtypeVal.discreteTopology_subgroup_map
    (f := (connectedComponentOfOne G).subtype) (Γ := C.image (e.integralPoints ℤ))
  rw [RationalSemisimplePresentation.map_subtype_image_ofConnectedComponentOfOne] at h
  exact hc.discreteTopology_iff.1 h

/-- **Arithmetic lattices by integral matrices.** A subgroup of a connected topological group is an
arithmetic lattice exactly when it is a lattice and has an arithmetic witness: it is commensurable
with `p(𝐇(ℤ) ∩ 𝐇(ℝ)⁰)` for a connected semisimple group `𝐇 ⊆ GL_N` over `ℚ` and a continuous
surjective homomorphism `p : 𝐇(ℝ)⁰ → G` with compact kernel. -/
theorem isArithmeticLattice_iff_isLattice_and_hasArithmeticWitness [ConnectedSpace G]
    [MeasurableSpace G] {μ : Measure G} :
    Γ.IsArithmeticLattice μ ↔ Γ.IsLattice μ ∧ Γ.HasArithmeticWitness := by
  rw [isArithmeticLattice_iff_commensurable_map_subtype]
  refine and_congr_right fun _ ↦ ⟨fun ⟨C, Λ, hΛ, hC⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℚ C.coord) := inferInstance
    let ι : connectedComponentOfOne G →ₜ* G := ⟨(connectedComponentOfOne G).subtype,
      continuous_subtypeVal⟩
    -- By definition, the composite of continuous homomorphisms is that of the homomorphisms.
    have hcomp : (ι.comp C.hom).toMonoidHom =
        (connectedComponentOfOne G).subtype.comp C.hom.toMonoidHom := rfl
    refine ⟨C.coord, ι.comp C.hom, e, C.semisimple, fun g ↦ ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := C.surjective_hom ⟨g, by simp⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rw [hcomp, MonoidHom.ker_comp_of_injective _ _ (subtype_injective _)]
      exact C.isCompact_ker_hom
    · rw [hcomp, ← map_map, ← C.image_def]
      exact (((e.isSArithmetic_integralPoints ℤ).commensurable_image C hΛ).map _).trans hC
  · obtain ⟨H, p, e, hH, hp, hk, hc⟩ := h
    refine ⟨.ofConnectedComponentOfOne H hH p hp hk, e.integralPoints ℤ,
      e.isSArithmetic_integralPoints ℤ, ?_⟩
    rwa [RationalSemisimplePresentation.map_subtype_image_ofConnectedComponentOfOne]

end IsTopologicalGroup

end Subgroup

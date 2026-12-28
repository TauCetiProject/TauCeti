/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Image
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.GroupTheory.SurfaceGroup.Basic
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Homeomorph
import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Connected
import TauCeti.Topology.Algebra.PointwiseTopology.SurfaceGroup

/-!
# Flat `SO(3)`-bundles of class `w₂ ≠ 0` over a surface are isomorphic

Let `B` be a compact connected manifold without boundary whose fundamental group is that of the
closed orientable surface of genus `g`. A representation `ρ : π₁(B, b₀) → SO(3)` has
`w₂ ≠ 0` when it does not lift through the double cover `SU(2) → SO(3)`. This file shows that any
two such representations have isomorphic flat bundles
(`TauCeti.GaugeModuli.exists_diffeomorph_flatBundleCore_of_not_exists_lift`).

The representations that do not lift correspond, by evaluation at the generators, to the tuples of
`TauCeti.relationSetSO3 (-1) g`, which form a preconnected set
(`TauCeti.GaugeModuli.isPreconnected_relationSetSO3_neg_one`). So they form a preconnected set for
the topology of pointwise convergence
(`TauCeti.GaugeModuli.isPreconnected_setOf_not_exists_lift`), and the isomorphism class of the flat
bundle is locally constant in the representation
(`IsPreconnected.exists_diffeomorph_flatBundleCore`). No classification of principal
`SO(3)`-bundles by characteristic classes is used.

Consequently, if a principal `SO(3)`-bundle `P` is isomorphic to the flat bundle of one
representation which does not lift, then the holonomies of the flat connections on `P` are all the
representations which do not lift
(`TauCeti.GaugeModuli.conjugacyClass_mem_representationLocus_of_not_exists_lift`).

As for the smooth structure of `SO(3)`, matrices carry the `ℓ²` operator norm: the statements are
made with `open scoped Matrix.Norms.L2Operator` and the local instance
`Matrix.l2OpNormedAlgebraReal`.

## Main results

* `TauCeti.GaugeModuli.isPreconnected_setOf_not_exists_lift`: the homomorphisms from a closed
  orientable surface group to `SO(3)` which do not lift to `SU(2)` form a preconnected set.
* `TauCeti.GaugeModuli.exists_diffeomorph_flatBundleCore_of_not_exists_lift`: their flat bundles are
  all isomorphic.
* `TauCeti.GaugeModuli.conjugacyClass_mem_representationLocus_of_not_exists_lift`: if one of them is
  the holonomy of a flat connection on `P`, all of them are.

## References

* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607 (the components of the spaces of representations of surface
  groups and the obstruction class `w₂`).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (flat connections and representations of
  the fundamental group).
-/

public section

open Bundle Function Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator TauCeti.PointwiseTopology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti.GaugeModuli

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

variable {g : ℕ}

/-! ### Representations which do not lift to `SU(2)` -/

section Tuples

variable {G : Type*} [Group G]

/-- The inverses of the values of a homomorphism at the generators of a closed orientable surface
group have trivial ordered commutator product. -/
private theorem commutatorProduct_inv_eq_one (ρ : SurfaceGroup.Orientable g 0 →* G) :
    commutatorProduct g (fun j ↦ ((ρ (SurfaceGroup.Orientable.a g 0 j))⁻¹,
      (ρ (SurfaceGroup.Orientable.b g 0 j))⁻¹)) = 1 := by
  rw [← SurfaceGroup.orientableWord_inv_eq_commutatorProduct]
  simpa [Subsingleton.elim (Fin.elim0 : Fin 0 → G)
    fun j ↦ ρ (SurfaceGroup.Orientable.peripheral g 0 j)] using
      (SurfaceGroup.Orientable.homEquiv ρ).property

/-- The homomorphism from a closed orientable surface group whose values at the generators are the
inverses of the entries of a tuple with trivial ordered commutator product. -/
private noncomputable def homOfTuple (x : {x : Fin g → G × G // commutatorProduct g x = 1}) :
    SurfaceGroup.Orientable g 0 →* G :=
  SurfaceGroup.Orientable.homEquiv.symm ⟨(fun j ↦ (x.val j).1⁻¹, fun j ↦ (x.val j).2⁻¹, Fin.elim0),
    (SurfaceGroup.orientableWord_inv_eq_commutatorProduct x.val).trans x.property⟩

private theorem homOfTuple_a (x : {x : Fin g → G × G // commutatorProduct g x = 1}) (j : Fin g) :
    homOfTuple x (SurfaceGroup.Orientable.a g 0 j) = (x.val j).1⁻¹ := by
  simp [homOfTuple]

private theorem homOfTuple_b (x : {x : Fin g → G × G // commutatorProduct g x = 1}) (j : Fin g) :
    homOfTuple x (SurfaceGroup.Orientable.b g 0 j) = (x.val j).2⁻¹ := by
  simp [homOfTuple]

private theorem continuous_homOfTuple [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (homOfTuple : {x : Fin g → G × G // commutatorProduct g x = 1} → _) := by
  have hx (j : Fin g) : Continuous fun x : {x : Fin g → G × G // commutatorProduct g x = 1} ↦
      x.val j := (continuous_apply j).comp continuous_subtypeVal
  have h : Continuous fun x : {x : Fin g → G × G // commutatorProduct g x = 1} ↦
      ((fun j ↦ (x.val j).1⁻¹, fun j ↦ (x.val j).2⁻¹, Fin.elim0) :
        (Fin g → G) × (Fin g → G) × (Fin 0 → G)) :=
    (continuous_pi fun j ↦ (hx j).fst.inv).prodMk
      ((continuous_pi fun j ↦ (hx j).snd.inv).prodMk continuous_const)
  exact (SurfaceGroup.Orientable.homHomeomorph.symm.continuous.comp (h.subtype_mk _)).congr
    fun x ↦ SurfaceGroup.Orientable.homHomeomorph_symm_apply _

end Tuples

/-- The homomorphisms from a closed orientable surface group to `SO(3)` which do not lift to `SU(2)`
are those attached to the tuples of the class `relationSetSO3 (-1) g`. -/
private theorem setOf_not_exists_lift_eq_range :
    {ρ : SurfaceGroup.Orientable g 0 →* SO3 |
        ¬∃ ρ' : SurfaceGroup.Orientable g 0 →* SU2, SU2.toSO3.comp ρ' = ρ} =
      range fun y : relationSetSO3 (-1) g ↦
        homOfTuple ⟨y.val,
          commutatorProduct_eq_one_iff_mem_relationSetSO3.2 (.inr y.property)⟩ := by
  ext ρ
  constructor
  · intro hρ
    rcases commutatorProduct_eq_one_iff_mem_relationSetSO3.1 (commutatorProduct_inv_eq_one ρ)
      with h | h
    · obtain ⟨x, hx, hxρ⟩ := mem_relationSetSO3.1 h
      refine absurd ⟨homOfTuple ⟨x, Subtype.ext (by simpa using hx)⟩, ?_⟩ hρ
      refine SurfaceGroup.Orientable.hom_ext (fun j ↦ ?_) (fun j ↦ ?_) fun j ↦ j.elim0
      · simpa [homOfTuple_a] using congrArg (fun y ↦ (y j).1⁻¹) hxρ
      · simpa [homOfTuple_b] using congrArg (fun y ↦ (y j).2⁻¹) hxρ
    · refine ⟨⟨_, h⟩, SurfaceGroup.Orientable.hom_ext (fun j ↦ ?_) (fun j ↦ ?_) fun j ↦ j.elim0⟩
      · simp [homOfTuple_a]
      · simp [homOfTuple_b]
  · rintro ⟨y, rfl⟩ ⟨ρ', hρ'⟩
    refine (disjoint_relationSetSO3_one_neg_one g).ne_of_mem ?_ y.property rfl
    refine mem_relationSetSO3.2 ⟨fun j ↦ ((ρ' (SurfaceGroup.Orientable.a g 0 j))⁻¹,
      (ρ' (SurfaceGroup.Orientable.b g 0 j))⁻¹), ?_, ?_⟩
    · rw [mem_relationSet, commutatorProduct_inv_eq_one ρ', one_smul, OneMemClass.coe_one]
    · funext j
      have ha := DFunLike.congr_fun hρ' (SurfaceGroup.Orientable.a g 0 j)
      have hb := DFunLike.congr_fun hρ' (SurfaceGroup.Orientable.b g 0 j)
      rw [homOfTuple_a, MonoidHom.comp_apply] at ha
      rw [homOfTuple_b, MonoidHom.comp_apply] at hb
      simp [ha, hb]

/-- **The representations of class `w₂ ≠ 0` form a preconnected set.** Let `Γ` be isomorphic to the
fundamental group of the closed orientable surface of genus `g`. The homomorphisms `Γ →* SO(3)`
which do not lift through the double cover `SU(2) → SO(3)` form a preconnected set for the topology
of pointwise convergence. -/
theorem isPreconnected_setOf_not_exists_lift {Γ : Type*} [Group Γ]
    (e : Γ ≃* SurfaceGroup.Orientable g 0) :
    IsPreconnected {ρ : Γ →* SO3 | ¬∃ ρ' : Γ →* SU2, SU2.toSO3.comp ρ' = ρ} := by
  have h := setOf_not_exists_lift_eq_range (g := g) ▸ isPreconnected_range
    (continuous_homOfTuple.comp (continuous_subtypeVal.subtype_mk _))
  convert h.image (fun ρ ↦ ρ.comp e.toMonoidHom)
    (MonoidHom.continuous_precomp e.toMonoidHom).continuousOn using 1
  ext ρ
  constructor
  · exact fun hρ ↦ ⟨ρ.comp e.symm.toMonoidHom,
      fun ⟨ρ', hρ'⟩ ↦ hρ ⟨ρ'.comp e.toMonoidHom, DFunLike.ext _ _ fun x ↦ by
        simpa using DFunLike.congr_fun hρ' (e x)⟩, DFunLike.ext _ _ fun x ↦ by simp⟩
  · rintro ⟨σ, hσ, rfl⟩ ⟨ρ', hρ'⟩
    exact hσ ⟨ρ'.comp e.symm.toMonoidHom, DFunLike.ext _ _ fun x ↦ by
      simpa using DFunLike.congr_fun hρ' (e.symm x)⟩

/-! ### Their flat bundles -/

variable {B : Type*} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] {b₀ : B}
  [PathConnectedSpace B] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  (e : FundamentalGroup B b₀ ≃* SurfaceGroup.Orientable g 0)
  {ρ σ : FundamentalGroup B b₀ →* SO3}
  (hρ : ¬∃ ρ' : FundamentalGroup B b₀ →* SU2, SU2.toSO3.comp ρ' = ρ)
  (hσ : ¬∃ σ' : FundamentalGroup B b₀ →* SU2, SU2.toSO3.comp σ' = σ)

include e hρ hσ

/-- **Flat `SO(3)`-bundles with `w₂ ≠ 0` over a closed orientable surface are isomorphic.** Let `B`
be a compact connected manifold with the fundamental group of the closed orientable surface of genus
`g`, and let `ρ` and `σ` be representations of `π₁(B, b₀)` in `SO(3)` neither of which lifts to
`SU(2)`. Then there is a diffeomorphism between the total spaces of their flat bundles, over the
identity of `B` and commuting with the right actions. -/
theorem exists_diffeomorph_flatBundleCore_of_not_exists_lift :
    ∃ Φ : ManifoldTotalSpace SO3 (ρ.flatBundleCore UniversalCover.isQuotientCoveringMap).Fiber
        ≃ₘ⟮IB.prod I₃, IB.prod I₃⟯
          ManifoldTotalSpace SO3 (σ.flatBundleCore UniversalCover.isQuotientCoveringMap).Fiber,
      (∀ y, ManifoldTotalSpace.proj SO3 _ (Φ y) = ManifoldTotalSpace.proj SO3 _ y) ∧
      ∀ (h : SO3) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y :=
  (isPreconnected_setOf_not_exists_lift e).exists_diffeomorph_flatBundleCore hρ hσ

/-- If a principal `SO(3)`-bundle `P` over a closed orientable surface is isomorphic to the flat
bundle of one representation which does not lift to `SU(2)`, then every representation which does
not lift is the holonomy of a flat connection on `P`, up to conjugation: its class lies in the
representation locus of `P` (`TauCeti.PrincipalBundle.range_flatModuliHolonomy`). -/
theorem conjugacyClass_mem_representationLocus_of_not_exists_lift
    {P : B → Type*} [TopologicalSpace (TotalSpace SO3 P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle SO3 P] [∀ b, MulAction SO3ᵐᵒᵖ (P b)]
    (h : ρ.conjugacyClass ∈ PrincipalBundle.representationLocus SO3 P IB I₃ b₀) :
    σ.conjugacyClass ∈ PrincipalBundle.representationLocus SO3 P IB I₃ b₀ :=
  (isPreconnected_setOf_not_exists_lift e).conjugacyClass_mem_representationLocus hρ hσ h

end TauCeti.GaugeModuli

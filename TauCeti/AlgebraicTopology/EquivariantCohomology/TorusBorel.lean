/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EquivariantCohomology.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Classifying
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated
import TauCeti.Topology.FiberBundle.Associated.BaseMap.Connectivity

/-!
# The finite Borel constructions of a torus space approximate its Borel construction

Let the torus `T = (S¹)^ι` act continuously on a space `M`. Its equivariant cohomology is the
cohomology of the Borel construction `ET ×_T M`, formed with Milnor's universal bundle `ET → BT`
(`TauCeti.BorelConstruction`). It also has finite models: the Borel constructions
`ETₙ ×_T M → (CPⁿ)^ι` with `ETₙ = (S²ⁿ⁺¹)^ι` (`TauCeti.ComplexProjectiveSpace.TorusBorel`), whose
bases are compact manifolds.

This file compares the two. The classifying map `(CPⁿ)^ι → BT` is covered by an equivariant map
`ETₙ → ET`, which induces `ETₙ ×_T M → ET ×_T M`, `[x, v] ↦ [x, v]`. Since this map is the identity
on the fibres and the classifying map is `(2n + 1)`-connected, it is `(2n + 1)`-connected, so it is
an isomorphism on cohomology in degrees at most `2n`. It is natural in `M` and compatible with the
inclusions of the fibres. In particular the condition of equivariant formality, that restriction to
a fibre be surjective on cohomology, can be tested in each degree at a finite stage.

## Main definitions

Both are in the namespace `TauCeti.ComplexProjectiveSpace`.

* `torusModelToMilnorFiber`: the map `ETₙ → ET`, on fibres.
* `torusBorelToMilnor`: the comparison map `ETₙ ×_T M → ET ×_T M`, characterized by
  `torusBorelToMilnor_mk`.

## Main results

All are in the namespace `TauCeti.ComplexProjectiveSpace`.

* `isNConnected_torusBorelToMilnor`: the comparison map is `(2n + 1)`-connected.
* `isIso_singularCohomologyMap_torusBorelToMilnor`: it is an isomorphism on cohomology in degrees at
  most `2n`.
* `singularCohomologyMap_fiberInclusion_eq_comp`: restriction to a fibre factors through the
  finite stages.
* `surjective_singularCohomologyMap_fiberInclusion_iff`: surjectivity of restriction to a fibre is
  detected at the finite stages.

## References

* A. Borel et al., *Seminar on transformation groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric MulOpposite TauCeti.AssociatedBundle

universe u

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type u} [Finite ι] {n : ℕ}

/-! ### The map of principal bundles, fibre by fibre -/

/-- The map `ETₙ → ET` of `TauCeti.ComplexProjectiveSpace.torusModelToMilnor`, from the fibre over
`b ∈ (CPⁿ)^ι` to the fibre over the image of `b` in `BT`. -/
def torusModelToMilnorFiber (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) :
    MilnorBundleFiber (ι → sphere (0 : ℂ) 1) (torusModelClassifyingMap ι n b) :=
  ⟨torusModelToMilnor ι n x.val, MulAction.orbitRel.Quotient.mem_orbit.2
    ((milnorClassifyingSpaceProj_def _).symm.trans
      ((torusModelClassifyingMap_torusModelProj x.val).symm.trans (congrArg _ x.property)))⟩

@[simp]
theorem coe_torusModelToMilnorFiber (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) :
    (torusModelToMilnorFiber b x).val = torusModelToMilnor ι n x.val :=
  (rfl)

/-- The map from the fibres of the finite torus model to those of Milnor's universal bundle is
equivariant. -/
theorem torusModelToMilnorFiber_op_smul (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) (t : ι → sphere (0 : ℂ) 1) :
    torusModelToMilnorFiber b (op t • x) = op t • torusModelToMilnorFiber b x := by
  refine Subtype.ext ?_
  rw [MulAction.orbitRel.Quotient.orbit.coe_smul, coe_torusModelToMilnorFiber,
    coe_torusModelToMilnorFiber, ← torusModelToMilnor_op_smul]
  exact congrArg (torusModelToMilnor ι n) (coe_torusModelFiberAction_smul (op t) x)

/-- The map from the fibres of the finite torus model to those of Milnor's universal bundle is
continuous on total spaces. -/
theorem continuous_torusModelToMilnorFiber :
    Continuous fun x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) ↦
      TotalSpace.mk' (ι → sphere (0 : ℂ) 1) (torusModelClassifyingMap ι n x.proj)
        (torusModelToMilnorFiber x.proj x.snd) := by
  have h : (fun x : TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) ↦
      TotalSpace.mk' (ι → sphere (0 : ℂ) 1) (torusModelClassifyingMap ι n x.proj)
        (torusModelToMilnorFiber x.proj x.snd)) =
      (MilnorBundleFiber.totalSpaceHomeomorph _).symm ∘ torusModelToMilnor ι n ∘
        MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι n) :=
    funext fun x ↦ (Homeomorph.eq_symm_apply _).2 (by simp)
  rw [h]
  exact (Homeomorph.continuous _).comp ((map_continuous _).comp (Homeomorph.continuous _))

/-! ### The comparison map -/

variable (ι n) (M : Type u) [TopologicalSpace M] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- **The comparison of a finite Borel construction with the Borel construction**: the map
`ETₙ ×_T M → ET ×_T M`, `[x, v] ↦ [x, v]`, over the classifying map `(CPⁿ)^ι → BT`. -/
def torusBorelToMilnor :
    C(TotalSpace M (TorusBorel ι n M), BorelConstruction (ι → sphere (0 : ℂ) 1) M) :=
  ⟨totalSpaceBaseMap (torusModelClassifyingMap ι n) torusModelToMilnorFiber
    torusModelToMilnorFiber_op_smul, continuous_totalSpaceBaseMap _
      continuous_torusModelToMilnorFiber⟩

variable {ι n M}

/-- The comparison map lies over the classifying map `(CPⁿ)^ι → BT`. -/
@[simp]
theorem torusBorelToMilnor_proj (z : TotalSpace M (TorusBorel ι n M)) :
    (torusBorelToMilnor ι n M z).proj = torusModelClassifyingMap ι n z.proj :=
  totalSpaceBaseMap_proj _ _ _ z

/-- The comparison map sends `[x, v]` over `b ∈ (CPⁿ)^ι` to `[x, v]` over the image of `b` in
`BT`. -/
@[simp]
theorem torusBorelToMilnor_mk {b : ι → ComplexProjectiveSpace n}
    (x : MapFiber (torusModelProj ι n) b) (v : M) :
    torusBorelToMilnor ι n M ⟨b, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1) x v⟩ =
      ⟨torusModelClassifyingMap ι n b,
        AssociatedBundle.mk (ι → sphere (0 : ℂ) 1) (torusModelToMilnorFiber b x) v⟩ :=
  totalSpaceBaseMap_mk _ _ torusModelToMilnorFiber_op_smul x v

variable (ι n M) in
/-- **The finite Borel constructions approximate the Borel construction**: the comparison map
`ETₙ ×_T M → ET ×_T M` is `(2n + 1)`-connected, for every torus space `M`. -/
theorem isNConnected_torusBorelToMilnor : (torusBorelToMilnor ι n M).IsNConnected (2 * n + 1) :=
  isNConnected_totalSpaceBaseMap _ continuous_torusModelToMilnorFiber
    (isNConnected_torusModelClassifyingMap ι n)

variable (ι M) in
/-- **The finite Borel constructions compute equivariant cohomology in a range**: restriction from
`ET ×_T M` to `ETₙ ×_T M` is an isomorphism on cohomology in degrees at most `2n`. -/
theorem isIso_singularCohomologyMap_torusBorelToMilnor (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (A : ModuleCat.{u} R) {m : ℕ} (hm : m ≤ 2 * n) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (TopCat.ofHom (torusBorelToMilnor ι n M)) m) :=
  (isNConnected_torusBorelToMilnor ι n M).isIso_singularCohomologyMap R k A (by omega)

/-- **Naturality of the comparison map** for equivariant maps of torus spaces. -/
theorem torusBorelToMilnor_totalSpaceMap {N : Type u} [TopologicalSpace N]
    [MulAction (ι → sphere (0 : ℂ) 1) N] [ContinuousSMul (ι → sphere (0 : ℂ) 1) N]
    (f : M →[ι → sphere (0 : ℂ) 1] N) (z : TotalSpace M (TorusBorel ι n M)) :
    torusBorelToMilnor ι n N (totalSpaceMap f z) = totalSpaceMap f (torusBorelToMilnor ι n M z) :=
  totalSpaceBaseMap_totalSpaceMap _ _ _ f z

/-- The comparison map carries the fibre `v ↦ [x, v]` of `ETₙ ×_T M` to the fibre of `ET ×_T M` at
the image of `x` in `ET`. -/
theorem torusBorelToMilnor_comp_torusBorelFiberInclusion (x : ET ι n) :
    (torusBorelToMilnor ι n M).comp (torusBorelFiberInclusion M x) =
      fiberInclusion (ι → sphere (0 : ℂ) 1) M
        ((MilnorBundleFiber.totalSpaceHomeomorph _).symm (torusModelToMilnor ι n x)) := by
  refine ContinuousMap.ext fun v ↦ ?_
  rw [ContinuousMap.comp_apply, torusBorelFiberInclusion_eq_fiberInclusion, fiberInclusion_apply,
    fiberInclusion_apply]
  refine (torusBorelToMilnor_mk _ v).trans ?_
  have h := congrArg (fun q : TotalSpace (ι → sphere (0 : ℂ) 1)
      (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) ↦
    (⟨q.proj, AssociatedBundle.mk (ι → sphere (0 : ℂ) 1) q.snd v⟩ :
      BorelConstruction (ι → sphere (0 : ℂ) 1) M))
    (a₁ := ⟨_, torusModelToMilnorFiber _ (((MapFiber.totalSpaceHomeomorph
      (ι → sphere (0 : ℂ) 1) (torusModelProj ι n)).symm x).snd)⟩)
    (a₂ := (MilnorBundleFiber.totalSpaceHomeomorph _).symm (torusModelToMilnor ι n x))
    ((Homeomorph.eq_symm_apply _).2 (by
      rw [MilnorBundleFiber.coe_totalSpaceHomeomorph, MilnorBundleFiber.totalSpaceEquiv_apply,
        coe_torusModelToMilnorFiber, ← MapFiber.totalSpaceHomeomorph_apply,
        Homeomorph.apply_symm_apply]))
  exact h

/-- Restriction from the Borel construction to a fibre factors through a finite stage: for every
frame `p` of Milnor's universal bundle and every point `x` of `ETₙ`, the pullback along
`v ↦ [p, v]` is the pullback along the comparison map `ETₙ ×_T M → ET ×_T M` followed by the
pullback along `v ↦ [x, v]`. -/
theorem singularCohomologyMap_fiberInclusion_eq_comp {R : Type u} [Ring R] {k : Type*} [Ring k]
    [Linear k (ModuleCat.{u} R)] {A : ModuleCat.{u} R} (m : ℕ)
    (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)))
    (x : ET ι n) :
    TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
        (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) M p)) m =
      TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelToMilnor ι n M)) m ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x)) m := by
  rw [singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined p _),
    ← torusBorelToMilnor_comp_torusBorelFiberInclusion x, TopCat.ofHom_comp,
    TopCat.singularCohomologyMap_comp]

/-- **Equivariant formality is detected at the finite stages.** For `m ≤ 2n`, the restriction
`H_T^m(M; A) → Hᵐ(M; A)` along a fibre of the Borel construction is surjective if and only if the
restriction `Hᵐ(ETₙ ×_T M; A) → Hᵐ(M; A)` along a fibre of the finite stage is. Neither condition
depends on the fibre. -/
theorem surjective_singularCohomologyMap_fiberInclusion_iff {R : Type u} [Ring R] {k : Type*}
    [Ring k] [Linear k (ModuleCat.{u} R)] {A : ModuleCat.{u} R} {m : ℕ} (hm : m ≤ 2 * n)
    (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)))
    (x : ET ι n) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
        (TopCat.ofHom (fiberInclusion (ι → sphere (0 : ℂ) 1) M p)) m) ↔
      Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
        (TopCat.ofHom (torusBorelFiberInclusion M x)) m) := by
  have := isIso_singularCohomologyMap_torusBorelToMilnor ι M R k A hm
  rw [singularCohomologyMap_fiberInclusion_eq_comp m p x, ← ModuleCat.epi_iff_surjective,
    ← ModuleCat.epi_iff_surjective, epi_comp_iff_of_epi]

end TauCeti.ComplexProjectiveSpace

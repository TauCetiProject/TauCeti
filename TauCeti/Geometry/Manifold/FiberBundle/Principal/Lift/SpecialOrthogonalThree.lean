/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Lift
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.RepresentationTheory.SU2.Adjoint
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Lift.Cocycle
import TauCeti.Geometry.Manifold.NonabelianCechH1.SU2
import TauCeti.Geometry.Manifold.SmoothGoodCover.CocycleLift
import TauCeti.Geometry.Manifold.SmoothGoodCover.ModTwo

/-!
# Principal `SO(3)`-bundles with `w₂ ≠ 0` over a closed surface

A principal `SO(3)`-bundle `P` has `w₂(P) ≠ 0` when it does not lift to `SU(2)` along the double
cover `SU(2) → SO(3)` (`TauCeti.PrincipalBundle.LiftsAlong`). This file shows that over a closed
connected surface, orientable or not, any two such bundles are isomorphic
(`TauCeti.PrincipalBundle.exists_equivariant_of_not_liftsAlong_toSO3`). So one can speak of the
bundle with `w₂ ≠ 0`.

On a good cover the transition functions of the two bundles lift to `SU(2)`, and the lifts satisfy
the cocycle identity up to signs (`TauCeti.SmoothGoodCover.exists_isCocycleLift`). These signs form
`2`-cocycles modulo two, which are not coboundaries because the bundles do not lift. They differ by
a coboundary, since `H²(B; ℤ/2)` has only one nonzero class
(`TauCeti.SmoothGoodCover.exists_forall_eq_add_modTwo`), and after changing the signs of the lifts
they are equal. Lifts with equal signs are cohomologous because `SU(2)` is a three-sphere
(`TauCeti.exists_contMDiffOn_mul_eq_mul_of_center`), and hence so are the transition cocycles.

The base lies in `Type`, as in the comparison of Čech and singular cohomology. As for the smooth
structures of `SU(2)` and `SO(3)`, matrices carry the `ℓ²` operator norm: the statements are made
with `open scoped Matrix.Norms.L2Operator` and the local instance `Matrix.l2OpNormedAlgebraReal`.

## Main results

* `TauCeti.PrincipalBundle.exists_equivariant_of_not_liftsAlong_toSO3`: two principal
  `SO(3)`-bundles over a closed connected surface which do not lift to `SU(2)` are isomorphic.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1 and Appendix A (the class `w₂` as the obstruction to lifting the transition cocycle).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (bundles over a surface).
-/

public section

open Bundle Manifold Module MulOpposite Set TopologicalSpace
open TauCeti.ManifoldTotalSpace
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace TauCeti.PrincipalBundle

attribute [local instance] Matrix.l2OpNormedAlgebraReal

local notation "SU2" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ
/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

variable {B : Type} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [IB.Boundaryless] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace SO3 P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle SO3 P] [∀ b, MulAction SO3ᵐᵒᵖ (P b)] [PrincipalBundle SO3 P]
  [ContMDiffFiberBundle ∞ SO3 P IB I₃]
  [TopologicalSpace (TotalSpace SO3 Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle SO3 Q] [∀ b, MulAction SO3ᵐᵒᵖ (Q b)] [PrincipalBundle SO3 Q]
  [ContMDiffFiberBundle ∞ SO3 Q IB I₃]

/-- The kernel of the double cover `SU(2) → SO(3)` is the image of `ℤ/2`. -/
private theorem exists_injective_range_eq_ker :
    ∃ χ : Multiplicative (ZMod 2) →* SU2, Function.Injective χ ∧ χ.range = SU2.toSO3.ker := by
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp
  let e := mulEquivOfPrimeCardEq hcard SU2.natCard_center
  refine ⟨(Subgroup.center SU2).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective, ?_⟩
  rw [SU2.ker_toSO3, MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

omit [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- If a principal `SO(3)`-bundle does not lift to `SU(2)`, then the defect of a family of lifts of
its transition cocycle is not a coboundary. -/
private theorem not_exists_defect_eq {C : SmoothGoodCover IB (M := B)}
    (hP : ¬LiftsAlong IB I₂ I₃ P SU2.toSO3)
    (e : C.Index → Trivialization SO3 (π SO3 P)) [∀ i, MemTrivializationAtlas (e i)]
    (heU : ∀ i, (C.openSet i : Set B) ⊆ (e i).baseSet)
    {χ : Multiplicative (ZMod 2) →* SU2} (hχ : χ.range = SU2.toSO3.ker)
    {d : C.Index → C.Index → B → SU2} {ε : C.Index → C.Index → C.Index → ZMod 2}
    (h : IsCocycleLift IB I₂ ∞ SU2.toSO3 χ (fun i ↦ (C.openSet i : Set B))
      (fun i j b ↦ (e i).coordChange (e j) b 1) d ε) :
    ¬∃ v : C.Index → C.Index → ZMod 2, ∀ i j k, ∀ b ∈ C.openSet i, b ∈ C.openSet j →
      b ∈ C.openSet k → ε i j k = v j k + v i k + v i j := by
  rintro ⟨v, hv⟩
  have hker (a) : χ a ∈ SU2.toSO3.ker := hχ ▸ ⟨a, rfl⟩
  have h' := h.twist hker (fun a g ↦ (Subgroup.mem_center_iff.1 (SU2.ker_toSO3 ▸ hker a) g).symm) v
  refine hP (LiftsAlong.of_cocycle (fun i ↦ (C.openSet i).isOpen) C.covers e heU
    (SU2.coe_toSO3SmoothHom ▸ SU2.toSO3SmoothHom.contMDiff_toFun)
    (h'.isContMDiffGroupCocycle fun i j k b hb ↦ ?_) h'.map_eq)
  rw [hv i j k b hb.1.1 hb.1.2 hb.2, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  exact CharTwo.add_self_eq_zero _

omit [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- The defect of a family of lifts through the double cover is a cocycle modulo two. -/
private theorem defect_sum_eq_zero {C : SmoothGoodCover IB (M := B)}
    {χ : Multiplicative (ZMod 2) →* SU2} (hχ : Function.Injective χ)
    (hcen : ∀ a g, Commute (χ a) g) {c : C.Index → C.Index → B → SO3}
    {d : C.Index → C.Index → B → SU2} {ε : C.Index → C.Index → C.Index → ZMod 2}
    (hd : IsCocycleLift IB I₂ ∞ SU2.toSO3 χ (fun i ↦ (C.openSet i : Set B)) c d ε)
    (i j k l : C.Index) (b : B) (hi : b ∈ C.openSet i) (hj : b ∈ C.openSet j)
    (hk : b ∈ C.openSet k) (hl : b ∈ C.openSet l) :
    ε j k l + ε i k l + ε i j l + ε i j k = 0 := by
  rw [add_right_comm (ε j k l), hd.defect_add hχ hcen hi hj hk hl, add_right_comm (ε i k l),
    CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

omit [CompactSpace B] [ConnectedSpace B] [∀ b, MulAction SO3ᵐᵒᵖ (P b)] [PrincipalBundle SO3 P]
  [ContMDiffFiberBundle ∞ SO3 P IB I₃] [∀ b, MulAction SO3ᵐᵒᵖ (Q b)] [PrincipalBundle SO3 Q]
  [ContMDiffFiberBundle ∞ SO3 Q IB I₃] in
variable (IB P Q) in
/-- A smooth good cover over whose members two principal bundles are both trivialized. -/
private theorem exists_smoothGoodCover_subset_baseSet [FiniteDimensional ℝ EB]
    [SecondCountableTopology B] :
    ∃ (C : SmoothGoodCover IB (M := B)) (u : C.Index → B),
      (∀ a, (C.openSet a : Set B) ⊆ (trivializationAt SO3 P (u a)).baseSet) ∧
        ∀ a, (C.openSet a : Set B) ⊆ (trivializationAt SO3 Q (u a)).baseSet := by
  obtain ⟨C, hC⟩ := exists_smoothGoodCover_refining (I := IB)
    (fun x : B ↦ (⟨(trivializationAt SO3 P x).baseSet ∩ (trivializationAt SO3 Q x).baseSet,
      (trivializationAt SO3 P x).open_baseSet.inter
        (trivializationAt SO3 Q x).open_baseSet⟩ : Opens B))
    fun x ↦ ⟨x, mem_baseSet_trivializationAt SO3 P x, mem_baseSet_trivializationAt SO3 Q x⟩
  choose u hu using hC
  exact ⟨C, u, fun a _ hx ↦ (hu a hx).1, fun a _ hx ↦ (hu a hx).2⟩

/-- **Principal `SO(3)`-bundles with `w₂ ≠ 0` over a closed connected surface are isomorphic.** Two
smooth principal `SO(3)`-bundles over a closed connected surface, neither of which lifts to `SU(2)`
along the double cover `SU(2) → SO(3)`, are isomorphic by an equivariant isomorphism over the base
which is smooth for the charts through the fibre. The surface need not be orientable. -/
theorem exists_equivariant_of_not_liftsAlong_toSO3 (hE : finrank ℝ EB = 2)
    (hP : ¬LiftsAlong IB I₂ I₃ P SU2.toSO3) (hQ : ¬LiftsAlong IB I₂ I₃ Q SU2.toSO3) :
    ∃ φ : ∀ b, P b ≃ Q b, (∀ b (g : SO3) p, φ b (op g • p) = op g • φ b p) ∧
      ContMDiff (IB.prod I₃) (IB.prod I₃) ∞
        (fiberwiseMap (F := SO3) (F' := SO3) fun b ↦ φ b) := by
  have : FiniteDimensional ℝ EB := .of_finrank_pos (by omega)
  have : SecondCountableTopology HB := IB.secondCountableTopology
  have : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact HB B
  obtain ⟨C, u, hUP, hUQ⟩ := exists_smoothGoodCover_subset_baseSet IB P Q
  have hcP := isContMDiffGroupCocycle_coordChange IB I₃ ∞ (fun a ↦ trivializationAt SO3 P (u a)) hUP
  have hcQ := isContMDiffGroupCocycle_coordChange IB I₃ ∞ (fun a ↦ trivializationAt SO3 Q (u a)) hUQ
  obtain ⟨χ, hχ, hχr⟩ := exists_injective_range_eq_ker
  have hker (a) : χ a ∈ SU2.toSO3.ker := hχr ▸ ⟨a, rfl⟩
  have hcenter (a) : χ a ∈ Subgroup.center SU2 := SU2.ker_toSO3 ▸ hker a
  have hcen (a g) : Commute (χ a) g := (Subgroup.mem_center_iff.1 (hcenter a) g).symm
  have hloc := SU2.toSO3.isLocalDiffeomorph_of_isLocalHomeomorph I₂ I₃
    SU2.isCoveringMap_toSO3.isLocalHomeomorph
  -- Lift the two transition cocycles to `SU(2)`.
  obtain ⟨d, ε, hd⟩ := C.exists_isCocycleLift SU2.isCoveringMap_toSO3 SU2.toSO3_surjective hloc
    hχr hcP
  obtain ⟨d', ε', hd'⟩ := C.exists_isCocycleLift SU2.isCoveringMap_toSO3 SU2.toSO3_surjective hloc
    hχr hcQ
  -- The defects of `P` and `Q` are top cocycles which are not coboundaries.
  obtain ⟨v, hv⟩ := C.exists_forall_eq_add_modTwo hE (defect_sum_eq_zero hχ hcen hd)
    (defect_sum_eq_zero hχ hcen hd')
    (not_exists_defect_eq hP _ hUP hχr hd) (not_exists_defect_eq hQ _ hUQ hχr hd')
  -- After a twist the two families of lifts have the same defect, so they are cohomologous.
  have hd'' := hd'.twist hker hcen v
  obtain ⟨s, hs, hsd⟩ := exists_contMDiffOn_mul_eq_mul_of_center (I := IB) (by omega)
    (fun i ↦ (C.openSet i).isOpen) C.covers hd.contMDiffOn hd''.contMDiffOn
    fun i j k b hb ↦ ⟨_, hcenter _, hd.mul_eq i j k b hb, by
      rw [hd''.mul_eq i j k b hb, hv i j k b hb.1.1 hb.1.2 hb.2, sub_eq_add_neg,
        ZMod.neg_eq_self_mod_two]⟩
  refine (NonabelianCechH1.mk_coordChange_eq_mk_coordChange_iff_exists_equivariant _ hUP
    (fun i ↦ (C.openSet i).isOpen) _ hUQ C.covers).1 (NonabelianCechH1.mk_eq_mk_iff.2
      (isContMDiffCohomologous_iff.2 ⟨fun i b ↦ SU2.toSO3 (s i b),
        fun i ↦ hloc.contMDiff.comp_contMDiffOn (hs i), fun i j b hb ↦ ?_⟩))
  rw [← hd''.map_eq i j b hb, ← hd.map_eq i j b hb, mul_assoc, eq_inv_mul_iff_mul_eq, ← map_mul,
    ← map_mul, hsd i j b hb]

end TauCeti.PrincipalBundle

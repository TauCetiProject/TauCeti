/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Pi
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Geometry.Symplectic.Transport

/-!
# The oriented negative spaces of heights on coadjoint orbits

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`, let `O = G ⧸ G_ν` be the
coadjoint orbit of `ν ∈ 𝔤*` with orbit map `μ : O → 𝔤*`, and let `𝔤 = t + Σ F_i` be a root-plane
decomposition (`TauCeti.IsRootPlaneDecomposition B t α F J`) for an invariant form `B`: every
`H ∈ t` acts on the plane `F_i` by `α_i(H) J_i`, for a rotation `J_i` with `J_i² = -1`. At a point
`x` of the orbit with `μ x = B q`, `q ∈ t`, the height `f_X = ⟨μ, X⟩` of `X ∈ t` is critical, and
its Morse index is the sum of the dimensions of the planes with `α_i(q) α_i(X) > 0`
(`manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_sum` in the namespace
`TauCeti.IsRootPlaneDecomposition`).

This file makes that count geometric. The **negative root-plane sum** `N_x ⊆ T_x O`
(`TauCeti.negativeRootPlaneSum`) is the space of generators `ξ_O(x)` of the vectors `ξ` of those
planes. For a separating `B`:

* the Hessian of `f_X` at `x` is negative definite on `N_x`
  (`TauCeti.IsRootPlaneDecomposition.criticalHessian_apply_self_neg_of_mem_negativeRootPlaneSum`),
  and `N_x` has the dimension of the Morse index
  (`TauCeti.IsRootPlaneDecomposition.finrank_negativeRootPlaneSum`), so `N_x` is a maximal
  negative definite subspace for the Hessian, the space of directions in which `f_X` decreases
  that an orientation of the negative handle of `f_X` at `x` orients;
* the rotations `J_i` of the planes induce a complex structure `J_N` on `N_x`
  (`TauCeti.IsRootPlaneDecomposition.negativeRootPlaneComplexStructure`), characterized by
  `J_N ξ_O(x) = (J_i ξ)_O(x)` for `ξ ∈ F_i`
  (`TauCeti.IsRootPlaneDecomposition.coe_negativeRootPlaneComplexStructure_apply`);
* its complex orientation (`TauCeti.IsRootPlaneDecomposition.negativeRootPlaneOrientation`) is
  the orientation of every basis `(v₁, J v₁, …, vₙ, J vₙ)` of `N_x` built by listing negative planes
  and choosing a vector `vₖ` in each, read through `ξ ↦ ξ_O(x)`
  (`TauCeti.IsRootPlaneDecomposition.negativeRootPlaneOrientation_eq_basis_orientation`). When the
  planes have dimension two, as for a compact group, every ordering of the negative planes and
  every choice of nonzero vectors gives such a basis
  (`TauCeti.IsRootPlaneDecomposition.negativeRootPlaneFrame`), and all of them are positive
  (`TauCeti.IsRootPlaneDecomposition.orientation_negativeRootPlaneFrame`). In particular the
  orientation does not depend on the order in which the planes are listed.

The critical points of a regular height are the Weyl group points of the orbit, which index the
cells of Bott's CW model of `O` (`TauCeti.Geometry.Symplectic.Coadjoint.Height.CWModel`). At each
of them this orients the negative handle of the height by the sum of its negative root planes and
their rotations. Comparing these orientations with the characteristic maps of the cells is not done
here. For the homology of the sublevel sets, the negative normal bundles of the critical
submanifolds of any height are oriented through some invariant compatible almost complex structure
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_nonempty_negativeNormalBundleOrientation`), which is only
asserted to exist; here the negative space and its orientation are given explicitly by the roots.

## Main definitions

* `TauCeti.negativeRootPlaneSum`: the negative root-plane sum `N_x ⊆ T_x O`.
* `TauCeti.IsRootPlaneDecomposition.negativeRootPlaneComplexStructure`: the complex structure on
  `N_x` induced by the rotations of the planes.
* `TauCeti.IsRootPlaneDecomposition.negativeRootPlaneOrientation`: its complex orientation, the
  orientation of the negative handle.
* `TauCeti.IsRootPlaneDecomposition.negativeRootPlaneFrame`: the basis `(v₁, J v₁, …, vₙ, J vₙ)`
  of `N_x` for an ordering of the negative planes and nonzero vectors in them.

## Main results

* `TauCeti.IsRootPlaneDecomposition.criticalHessian_apply_self_neg_of_mem_negativeRootPlaneSum`:
  the Hessian of `f_X` is negative definite on `N_x`.
* `TauCeti.IsRootPlaneDecomposition.finrank_negativeRootPlaneSum`: `dim N_x` is the Morse index.
* `TauCeti.IsRootPlaneDecomposition.negativeRootPlaneOrientation_eq_basis_orientation`: the
  bases `(v₁, J v₁, …, vₙ, J vₙ)` of `N_x` from the negative planes are positive.
* `TauCeti.IsRootPlaneDecomposition.orientation_negativeRootPlaneFrame`: for planes of dimension
  two, the frame of every ordering of the negative planes is positive.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie-groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3 (the cell attached at a critical point is the negative space of the Hessian).
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie QuadraticMap
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν}
  {ι : Type*} [Fintype ι] {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)} {q X : t}

/-! ### The negative root-plane sum -/

/-- **The negative root-plane sum** of the height `f_X` at a point `x` of the coadjoint orbit, for
`q, X ∈ t`: the subspace of `T_x O` of the generators `ξ_O(x)` of the vectors `ξ` of the root
planes `F_i` with `α_i(q) α_i(X) > 0`. When `μ x = B q`, the Hessian of `f_X` at `x` is negative
definite on it
(`TauCeti.IsRootPlaneDecomposition.criticalHessian_apply_self_neg_of_mem_negativeRootPlaneSum`) and
its dimension is the Morse index
(`TauCeti.IsRootPlaneDecomposition.finrank_negativeRootPlaneSum`). -/
def negativeRootPlaneSum (α : ι → Dual ℝ t) (F : ι → Submodule ℝ (GroupLieAlgebra I G)) (q X : t)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    Submodule ℝ (TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) :=
  (⨆ i ∈ ({i | 0 < α i q * α i X} : Finset ι), F i).map
    ((InfinitesimalAction.fundamental I G
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)).eval x)

/-- A tangent vector lies in the negative root-plane sum exactly when it is the generator `ξ_O(x)`
of a vector `ξ` of the planes `F_i` with `α_i(q) α_i(X) > 0`. -/
theorem mem_negativeRootPlaneSum_iff {v : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x} :
    v ∈ negativeRootPlaneSum α F q X x ↔
      ∃ ξ ∈ ⨆ i ∈ ({i | 0 < α i q * α i X} : Finset ι), F i,
        fundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          ξ x = v := by
  simp only [negativeRootPlaneSum, Submodule.mem_map, InfinitesimalAction.eval_apply,
    InfinitesimalAction.fundamental_apply]

/-- The generator `ξ_O(x)` of a vector `ξ` of a plane `F_i` with `α_i(q) α_i(X) > 0` lies in the
negative root-plane sum. -/
theorem fundamentalVectorField_mem_negativeRootPlaneSum {i : ι} (hi : 0 < α i q * α i X)
    {ξ : GroupLieAlgebra I G} (hξ : ξ ∈ F i) :
    fundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ x ∈
      negativeRootPlaneSum α F q X x :=
  mem_negativeRootPlaneSum_iff.2
    ⟨ξ, (le_biSup F (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)) hξ, rfl⟩

namespace IsRootPlaneDecomposition

/-- **The Hessian of a height is negative definite on the negative root-plane sum.** In a
root-plane decomposition of `𝔤` for an invariant form `B`, if `μ x = B q` with `q ∈ t`, then for
`X ∈ t` the Hessian of the height `f_X` at the critical point `x` is negative on every nonzero
vector of the negative root-plane sum. -/
theorem criticalHessian_apply_self_neg_of_mem_negativeRootPlaneSum
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q)
    {v : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x}
    (hv : v ∈ negativeRootPlaneSum α F q X x) (hv0 : v ≠ 0) :
    criticalHessian
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x v v < 0 := by
  obtain ⟨ξ, hξ, rfl⟩ := mem_negativeRootPlaneSum_iff.1 hv
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact hv0 (by simp [fundamentalVectorField_zero])
  have hcrit : ⁅(X : GroupLieAlgebra I G), (coadjointRepresentation ℝ I G).orbitMap ν x⁆ = 0 := by
    rw [hq, hB.lie_apply_eq, hD.lie_eq_zero X.property q.property, map_zero]
  rw [Module.Dual.criticalHessian_orbitMap_coadjointRepresentation_apply_fundamentalVectorField
      hcrit, hq, ← LinearMap.BilinForm.heightHessian_apply_eq_apply_lie_lie hB,
    ← LinearMap.BilinMap.toQuadraticMap_apply]
  exact hD.toQuadraticMap_heightHessian_neg q X (fun i hi ↦ (Finset.mem_filter.1 hi).2) hξ hξ0

/-- A vector `ξ` of the planes with `α_i(q) α_i(X) > 0` whose generator vanishes at a point `x`
with `μ x = B q` is zero: these planes meet the stabilizer of `B q` only in zero. -/
private theorem eq_zero_of_fundamentalVectorField_eq_zero (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ ⨆ i ∈ ({i | 0 < α i q * α i X} : Finset ι), F i)
    (h0 : fundamentalVectorField
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ x = 0) :
    ξ = 0 := by
  classical
  rw [Module.Dual.fundamentalVectorField_eq_zero_iff_lie_orbitMap_coadjointRepresentation_eq_zero,
    hq] at h0
  -- The negative planes are among the planes moved by `q`, which meet the stabilizer trivially.
  have hle : ⨆ i ∈ ({i | 0 < α i q * α i X} : Finset ι), F i ≤
      ⨆ i ∈ ({i | α i q = 0} : Finset ι)ᶜ, F i :=
    biSup_mono fun i hi ↦ by
      simpa using left_ne_zero_of_mul (Finset.mem_filter.1 hi).2.ne'
  exact Submodule.disjoint_def.1 (hD.disjoint_biSup_lieAnnihilator hB hsep q) ξ (hle hξ)
    ((mem_lieAnnihilator ℝ _).2 h0)

/-- **The dimension of the negative root-plane sum.** In a root-plane decomposition of `𝔤` for a
separating invariant form `B`, if `μ x = B q` with `q ∈ t`, then for `X ∈ t` the negative
root-plane sum at `x` has the dimension of the Morse index of the height `f_X` at `x`. With the
negative definiteness of the Hessian on it
(`TauCeti.IsRootPlaneDecomposition.criticalHessian_apply_self_neg_of_mem_negativeRootPlaneSum`),
it is a maximal negative definite subspace for the Hessian. -/
theorem finrank_negativeRootPlaneSum (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t) :
    finrank ℝ (negativeRootPlaneSum α F q X x) =
      manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  set S : Finset ι := {i | 0 < α i q * α i X}
  set a := InfinitesimalAction.fundamental I G
    𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
    (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) with ha
  have hinj : Injective ((a.eval x).domRestrict (⨆ i ∈ S, F i)) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ Subtype.ext
      (hD.eq_zero_of_fundamentalVectorField_eq_zero hB hsep hq ξ.property (by
        simpa only [ha, LinearMap.domRestrict_apply, InfinitesimalAction.eval_apply,
          InfinitesimalAction.fundamental_apply] using hξ))
  rw [hD.manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_sum hB hq,
    ← finrank_biSup_eq_sum_finrank_of_iSupIndep hD.iSupIndep, ← LinearMap.finrank_range_of_inj hinj,
    LinearMap.range_domRestrict]
  rfl

/-! ### The complex structure and the orientation -/

/-- The rotation `J_i` of a root plane, as an almost complex structure on the plane. -/
private def planeComplexStructure (hD : IsRootPlaneDecomposition B t α F J) (i : ι) :
    AlmostComplexStructure (F i) where
  toLinearMap := J i
  square_neg := by
    ext v : 1
    simp [(hD.isRootPlane i).apply_apply]

omit [I.Boundaryless] [Fintype ι] in
private theorem planeComplexStructure_apply (hD : IsRootPlaneDecomposition B t α F J) (i : ι)
    (v : F i) : hD.planeComplexStructure i v = J i v :=
  (rfl)

/-- The map `u ↦ (Σ u_i)_O(x)` from the product of the planes with `α_i(q) α_i(X) > 0` onto the
negative root-plane sum. -/
private def toNegativeRootPlaneSum (q X : t)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    ((i : {i // 0 < α i q * α i X}) → F i) →ₗ[ℝ] negativeRootPlaneSum α F q X x where
  toFun u := ⟨fundamentalVectorField
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (∑ i, (u i : GroupLieAlgebra I G)) x,
    mem_negativeRootPlaneSum_iff.2 ⟨_, Submodule.sum_mem _ fun i _ ↦
      (le_biSup F (Finset.mem_filter.2 ⟨Finset.mem_univ _, i.property⟩)) (u i).property, rfl⟩⟩
  map_add' u w := Subtype.ext <| by
    simp [Finset.sum_add_distrib, fundamentalVectorField_add]
  map_smul' c u := Subtype.ext <| by
    simp [← Finset.smul_sum, fundamentalVectorField_smul]

private theorem coe_toNegativeRootPlaneSum_apply (u : (i : {i // 0 < α i q * α i X}) → F i) :
    (toNegativeRootPlaneSum q X x u : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) =
      fundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (∑ i, (u i : GroupLieAlgebra I G)) x :=
  rfl

private theorem toNegativeRootPlaneSum_single [DecidableEq ι] (i : {i // 0 < α i q * α i X})
    (v : F i) :
    (toNegativeRootPlaneSum q X x (Pi.single i v) : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) =
      fundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (v : GroupLieAlgebra I G) x := by
  rw [coe_toNegativeRootPlaneSum_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (by simp), Pi.single_eq_same]

/-- The map `u ↦ (Σ u_i)_O(x)` is a linear isomorphism from the product of the planes with
`α_i(q) α_i(X) > 0` onto the negative root-plane sum. -/
private def negativeRootPlaneSumEquiv (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t) :
    ((i : {i // 0 < α i q * α i X}) → F i) ≃ₗ[ℝ] negativeRootPlaneSum α F q X x := by
  classical
  refine LinearEquiv.ofBijective (toNegativeRootPlaneSum q X x) ⟨?_, ?_⟩
  · -- A vanishing generator comes from a vanishing sum, whose terms vanish by independence.
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ funext fun i ↦ Subtype.ext ?_
    have hsum := hD.eq_zero_of_fundamentalVectorField_eq_zero hB hsep hq
      (Submodule.sum_mem _ fun j _ ↦
        (le_biSup F (Finset.mem_filter.2 ⟨Finset.mem_univ _, j.property⟩)) (u j).property)
      (congrArg Subtype.val hu)
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      (hD.iSupIndep.comp Subtype.val_injective) Finset.univ (fun j ↦ (u j : GroupLieAlgebra I G))
      (fun j _ ↦ (u j).property) hsum i (Finset.mem_univ i)
  · -- A vector of the planes is a sum of one vector in each of them.
    rintro ⟨v, hv⟩
    obtain ⟨ξ, hξ, hξv⟩ := mem_negativeRootPlaneSum_iff.1 hv
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum F ξ).1 hξ
    refine ⟨fun i ↦ μ i, Subtype.ext ?_⟩
    have hsum : ∑ i : {i // 0 < α i q * α i X}, (μ i : GroupLieAlgebra I G) = ξ := by
      rw [← hμ]
      exact (Finset.sum_subtype _ (p := fun i ↦ 0 < α i q * α i X) (fun i ↦ by simp)
        fun i ↦ (μ i : GroupLieAlgebra I G)).symm
    rw [coe_toNegativeRootPlaneSum_apply, hsum, hξv]

/-- **The complex structure of the negative root-plane sum.** In a root-plane decomposition of `𝔤`
for a separating invariant form `B`, if `μ x = B q` with `q ∈ t`, the rotations `J_i` of the
planes with `α_i(q) α_i(X) > 0` induce an almost complex structure on the negative root-plane sum
at `x`, which sends `ξ_O(x)` to `(J_i ξ)_O(x)` for `ξ ∈ F_i`
(`TauCeti.IsRootPlaneDecomposition.coe_negativeRootPlaneComplexStructure_apply`). -/
def negativeRootPlaneComplexStructure (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t) :
    AlmostComplexStructure (negativeRootPlaneSum α F q X x) :=
  (AlmostComplexStructure.pi fun i : {i // 0 < α i q * α i X} ↦
    hD.planeComplexStructure i).transport (hD.negativeRootPlaneSumEquiv hB hsep hq X)

/-- The complex structure of the negative root-plane sum rotates the generator of a vector `ξ` of a
negative plane `F_i` to the generator of `J_i ξ`: `J_N ξ_O(x) = (J_i ξ)_O(x)`. -/
theorem coe_negativeRootPlaneComplexStructure_apply (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) {i : ι} (hi : 0 < α i q * α i X)
    (v : F i) :
    (hD.negativeRootPlaneComplexStructure hB hsep hq X
        ⟨_, fundamentalVectorField_mem_negativeRootPlaneSum (x := x) hi v.property⟩ :
        TangentSpace
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) =
      fundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (J i v : GroupLieAlgebra I G) x := by
  classical
  set e := hD.negativeRootPlaneSumEquiv hB hsep hq X
  have hv : (⟨_, fundamentalVectorField_mem_negativeRootPlaneSum (x := x) hi v.property⟩ :
      negativeRootPlaneSum α F q X x) = e (Pi.single ⟨i, hi⟩ v) :=
    Subtype.ext (toNegativeRootPlaneSum_single ⟨i, hi⟩ v).symm
  rw [hv, negativeRootPlaneComplexStructure, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply]
  have hpi : AlmostComplexStructure.pi (fun j : {i // 0 < α i q * α i X} ↦
      hD.planeComplexStructure j) (Pi.single ⟨i, hi⟩ v) = Pi.single ⟨i, hi⟩ (J i v) := by
    funext j
    rw [AlmostComplexStructure.pi_apply]
    by_cases hj : j = ⟨i, hi⟩
    · subst hj
      simp only [Pi.single_eq_same, planeComplexStructure_apply]
    · simp [Pi.single_eq_of_ne hj]
  rw [hpi]
  exact toNegativeRootPlaneSum_single ⟨i, hi⟩ (J i v)

/-- **The orientation of the negative handle.** In a root-plane decomposition of `𝔤` for a
separating invariant form `B`, if `μ x = B q` with `q ∈ t`, the complex orientation of the negative
root-plane sum at `x` for the rotations `J_i` of its planes, indexed by `Fin k` for the Morse index
`k` of the height `f_X` at `x`. Every basis `(v₁, J v₁, …, vₙ, J vₙ)` from the negative planes is
positive for it
(`TauCeti.IsRootPlaneDecomposition.negativeRootPlaneOrientation_eq_basis_orientation`). -/
def negativeRootPlaneOrientation (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t) {k : ℕ}
    (hk : manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x = k) :
    Orientation ℝ (negativeRootPlaneSum α F q X x) (Fin k) :=
  (hD.negativeRootPlaneComplexStructure hB hsep hq X).orientation
    ((hD.finrank_negativeRootPlaneSum hB hsep hq X).trans hk)

/-- The orientation of the negative handle is the complex orientation of the complex structure
induced by the rotations of the negative planes. -/
theorem negativeRootPlaneOrientation_def (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t) {k : ℕ}
    (hk : manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x = k) :
    hD.negativeRootPlaneOrientation hB hsep hq X hk =
      (hD.negativeRootPlaneComplexStructure hB hsep hq X).orientation
        ((hD.finrank_negativeRootPlaneSum hB hsep hq X).trans hk) :=
  (rfl)

/-- **Bases from the negative planes are positive.** List some negative planes
`F_(i₁), …, F_(iₙ)`, with `α_(iₖ)(q) α_(iₖ)(X) > 0`, choose `vₖ ∈ F_(iₖ)`, and suppose that the
generators `(v₁)_O(x), (J v₁)_O(x), …, (vₙ)_O(x), (J vₙ)_O(x)` form a basis `b` of the negative
root-plane sum. Then `b` is positive for the orientation of the negative handle, whatever the
order of the planes. -/
theorem negativeRootPlaneOrientation_eq_basis_orientation
    (hD : IsRootPlaneDecomposition B t α F J) (hB : B.lieInvariant (GroupLieAlgebra I G))
    (hsep : B.SeparatingLeft) (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) {n : ℕ}
    (hk : manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x = 2 * n)
    {i : Fin n → ι} (hi : ∀ k, 0 < α (i k) q * α (i k) X) (v : (k : Fin n) → F (i k))
    (b : Basis (Fin (2 * n)) ℝ (negativeRootPlaneSum α F q X x))
    (hb₀ : ∀ k : Fin n, (b ⟨2 * k.val, by omega⟩ : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) =
        fundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (v k : GroupLieAlgebra I G) x)
    (hb₁ : ∀ k : Fin n, (b ⟨2 * k.val + 1, by omega⟩ : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) =
        fundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (J (i k) (v k) : GroupLieAlgebra I G) x) :
    hD.negativeRootPlaneOrientation hB hsep hq X hk = b.orientation := by
  refine AlmostComplexStructure.orientation_eq_basis_orientation _ (fun k ↦ Subtype.ext ?_) _
  have h₀ : b ⟨2 * k.val, by omega⟩ =
      ⟨_, fundamentalVectorField_mem_negativeRootPlaneSum (x := x) (hi k) (v k).property⟩ :=
    Subtype.ext (hb₀ k)
  rw [hb₁, h₀, hD.coe_negativeRootPlaneComplexStructure_apply hB hsep hq (hi k)]

/-! ### Frames of the negative planes -/

/-- A nonzero vector `v` of a root plane of dimension two and its rotation `J_i v` form a basis of
the plane. -/
private def planeBasis (hD : IsRootPlaneDecomposition B t α F J) {i : ι} (hF : finrank ℝ (F i) = 2)
    {v : F i} (hv : v ≠ 0) : Basis (Fin 2) ℝ (F i) :=
  basisOfLinearIndependentOfCardEqFinrank ((hD.planeComplexStructure i).linearIndependent_pair hv)
    (by simp [hF])

omit [I.Boundaryless] [Fintype ι] in
private theorem planeBasis_zero (hD : IsRootPlaneDecomposition B t α F J) {i : ι}
    (hF : finrank ℝ (F i) = 2) {v : F i} (hv : v ≠ 0) : hD.planeBasis hF hv 0 = v := by
  simp [planeBasis]

omit [I.Boundaryless] [Fintype ι] in
private theorem planeBasis_one (hD : IsRootPlaneDecomposition B t α F J) {i : ι}
    (hF : finrank ℝ (F i) = 2) {v : F i} (hv : v ≠ 0) : hD.planeBasis hF hv 1 = J i v := by
  simp [planeBasis, planeComplexStructure_apply]

/-- The **frame of the negative planes** for an ordering `e : Fin n ≃ {i // α_i(q) α_i(X) > 0}` of
the negative planes, all of dimension two, and a nonzero vector `vᵢ` in each: the basis
`(v_(e 0), J v_(e 0), …, v_(e (n - 1)), J v_(e (n - 1)))` of the negative root-plane sum, read
through `ξ ↦ ξ_O(x)` (`TauCeti.IsRootPlaneDecomposition.coe_negativeRootPlaneFrame_two_mul`,
`TauCeti.IsRootPlaneDecomposition.coe_negativeRootPlaneFrame_two_mul_add_one`). It is positive
for the orientation of the negative handle
(`TauCeti.IsRootPlaneDecomposition.orientation_negativeRootPlaneFrame`). -/
def negativeRootPlaneFrame (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t)
    (hF : ∀ i : {i // 0 < α i q * α i X}, finrank ℝ (F i) = 2) {n : ℕ}
    (e : Fin n ≃ {i // 0 < α i q * α i X})
    {v : (i : {i // 0 < α i q * α i X}) → F i} (hv : ∀ i, v i ≠ 0) :
    Basis (Fin (2 * n)) ℝ (negativeRootPlaneSum α F q X x) := by
  classical
  exact ((Pi.basis fun i : {i // 0 < α i q * α i X} ↦ hD.planeBasis (hF i) (hv i)).map
    (hD.negativeRootPlaneSumEquiv hB hsep hq X)).reindex
      ((Equiv.sigmaEquivProd _ _).trans ((e.symm.prodCongr (Equiv.refl _)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))))

open scoped Classical in
/-- The frame of the negative planes at the index `(k, j)`, `k < n`, `j < 2`: the image of the
`j`-th vector of the basis `(v_(e k), J v_(e k))` placed in the plane `e k`. -/
private theorem negativeRootPlaneFrame_apply (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t)
    (hF : ∀ i : {i // 0 < α i q * α i X}, finrank ℝ (F i) = 2) {n : ℕ}
    (e : Fin n ≃ {i // 0 < α i q * α i X})
    {v : (i : {i // 0 < α i q * α i X}) → F i} (hv : ∀ i, v i ≠ 0) (k : Fin n) (j : Fin 2) :
    hD.negativeRootPlaneFrame hB hsep hq X hF e hv ⟨2 * k.val + j.val, by omega⟩ =
      hD.negativeRootPlaneSumEquiv hB hsep hq X
        (Pi.single (e k) (hD.planeBasis (hF (e k)) (hv (e k)) j)) := by
  classical
  have hidx : (⟨2 * k.val + j.val, by omega⟩ : Fin (2 * n)) =
      ((Equiv.sigmaEquivProd _ _).trans ((e.symm.prodCongr (Equiv.refl _)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))))) ⟨e k, j⟩ :=
    Fin.ext <| by simp [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
  rw [hidx, negativeRootPlaneFrame, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
    Pi.basis_apply]

/-- The even vectors of the frame of the negative planes are the generators of the chosen vectors:
`b_(2k) = (v_(e k))_O(x)`. -/
theorem coe_negativeRootPlaneFrame_two_mul (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t)
    (hF : ∀ i : {i // 0 < α i q * α i X}, finrank ℝ (F i) = 2) {n : ℕ}
    (e : Fin n ≃ {i // 0 < α i q * α i X})
    {v : (i : {i // 0 < α i q * α i X}) → F i} (hv : ∀ i, v i ≠ 0) (k : Fin n) :
    (hD.negativeRootPlaneFrame hB hsep hq X hF e hv ⟨2 * k.val, by omega⟩ : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) =
      fundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (v (e k) : GroupLieAlgebra I G) x := by
  classical
  have h := hD.negativeRootPlaneFrame_apply hB hsep hq X hF e hv k 0
  simp only [Fin.val_zero, Nat.add_zero] at h
  rw [h, planeBasis_zero]
  exact toNegativeRootPlaneSum_single (e k) (v (e k))

/-- The odd vectors of the frame of the negative planes are the generators of the rotated chosen
vectors: `b_(2k+1) = (J v_(e k))_O(x)`. -/
theorem coe_negativeRootPlaneFrame_two_mul_add_one (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t)
    (hF : ∀ i : {i // 0 < α i q * α i X}, finrank ℝ (F i) = 2) {n : ℕ}
    (e : Fin n ≃ {i // 0 < α i q * α i X})
    {v : (i : {i // 0 < α i q * α i X}) → F i} (hv : ∀ i, v i ≠ 0) (k : Fin n) :
    (hD.negativeRootPlaneFrame hB hsep hq X hF e hv ⟨2 * k.val + 1, by omega⟩ : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) =
      fundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (J (e k) (v (e k)) : GroupLieAlgebra I G) x := by
  classical
  have h := hD.negativeRootPlaneFrame_apply hB hsep hq X hF e hv k 1
  simp only [Fin.val_one] at h
  rw [h, planeBasis_one]
  exact toNegativeRootPlaneSum_single (e k) (J (e k) (v (e k)))

/-- **The frame of the negative planes is positive.** For every ordering of the negative planes,
all of dimension two, and every choice of a nonzero vector `vᵢ` in each, the frame
`(v_(e 0), J v_(e 0), …, v_(e (n - 1)), J v_(e (n - 1)))` is positive for the orientation of the
negative handle. -/
theorem orientation_negativeRootPlaneFrame (hD : IsRootPlaneDecomposition B t α F J)
    (hB : B.lieInvariant (GroupLieAlgebra I G)) (hsep : B.SeparatingLeft)
    (hq : (coadjointRepresentation ℝ I G).orbitMap ν x = B q) (X : t)
    (hF : ∀ i : {i // 0 < α i q * α i X}, finrank ℝ (F i) = 2) {n : ℕ}
    (e : Fin n ≃ {i // 0 < α i q * α i X})
    {v : (i : {i // 0 < α i q * α i X}) → F i} (hv : ∀ i, v i ≠ 0)
    (hk : manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) x = 2 * n) :
    (hD.negativeRootPlaneFrame hB hsep hq X hF e hv).orientation =
      hD.negativeRootPlaneOrientation hB hsep hq X hk :=
  (hD.negativeRootPlaneOrientation_eq_basis_orientation hB hsep hq hk (fun k ↦ (e k).property)
    (fun k ↦ v (e k)) _ (hD.coe_negativeRootPlaneFrame_two_mul hB hsep hq X hF e hv)
    (hD.coe_negativeRootPlaneFrame_two_mul_add_one hB hsep hq X hF e hv)).symm

end IsRootPlaneDecomposition

end TauCeti

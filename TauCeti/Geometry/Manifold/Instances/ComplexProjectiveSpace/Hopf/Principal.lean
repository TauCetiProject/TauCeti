/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Principal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The smooth principal Hopf bundle

The Hopf projection `mk n` from the unit sphere of `ℂⁿ⁺¹` to `CPⁿ` is a smooth principal
`Circle`-bundle over the real manifold underlying the homogeneous-ratio atlas. The right action
is `v · u = u • v`. We use the existing `hopfTrivialization` over each affine open, with
`hopfSection` as its section of circle coordinate one, and transport this atlas to the fibres of
`mk n` using `MapFiber.Atlas`. Open the scope `TauCeti.ComplexProjectiveSpace` to use these bundle
and action instances.

`Circle` unfolds to the carrier of `Submonoid.unitSphere ℂ`, namely `sphere (0 : ℂ) 1`.
The smooth charts and circle atlas use this same subtype. The right action delegates to the
unit sphere action, with the same underlying complex scalar in the action and chart proofs.

The transition `hopfTransition i j` takes the section in chart `i` to the section in chart `j`
by scalar multiplication. On `CP¹` it gives `g₀₁([1:z]) = conj z / ‖z‖` for `z ≠ 0`.

The local charts are the topological Hopf charts of `hopfTrivialization` (Hatcher,
*Algebraic Topology*, §4.2, Example 4.45). The presentation of a principal bundle on the
fibres of its projection uses `MapFiber.Atlas.principalBundle`.
-/

public noncomputable section

open Bundle Function Metric MulOpposite Set
open scoped ContDiff Manifold RightActions Topology

attribute [local instance] finrank_real_complex_fact'

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {r : ℕ∞ω}

local notation "ℙI" => (𝓘(ℝ, Fin n → ℂ))
local notation "Sph" => sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1
local notation "SI" => 𝓡 (2 * n + 1)

/-- The Hopf section is smooth on its affine open. -/
theorem contMDiffOn_hopfSection (k : Fin (n + 1)) :
    ContMDiffOn ℙI SI r (hopfSection k) (affineOpen k) := by
  rw [← affineChart_source]
  exact ((contMDiff_affineUnitVector k).comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas (affineChart_mem_maximalAtlas k))).congr
      fun b _ ↦ hopfSection_apply k b

private theorem contMDiffOn_hopfTrivialization_snd (k : Fin (n + 1)) :
    ContMDiffOn SI (𝓡 1) r (fun v : Sph ↦ (hopfTrivialization k v).2)
      ((hopfTrivialization k).source) := by
  let e := hopfTrivialization (n := n) k
  let U : TopologicalSpace.Opens Sph := ⟨e.source, e.open_source⟩
  let q : U → puncturedSpace ℂ := fun v ↦ ⟨v.val.val k, mem_puncturedSpace.mpr
    ((mk_mem_affineOpen_iff k v.val).mp (by
      simpa only [e, hopfTrivialization_baseSet] using e.mem_source.mp v.property))⟩
  have hq : ContMDiff SI 𝓘(ℝ, ℂ) r q := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (puncturedSpace ℂ) q).1
    have hcoord : ContDiff ℝ r (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ x k) :=
      contDiff_piLp_apply 2
    exact hcoord.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_subtypeVal)
  intro v hv
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨v, hv⟩)).mp ?_ |>.contMDiffWithinAt
  refine ((contMDiff_normalize_sphere (n := 1)).comp hq).contMDiffAt.congr_of_eventuallyEq
    (.of_forall fun w ↦ ?_)
  apply Subtype.ext
  simpa only [hopfTrivialization_apply, Function.comp_apply] using
    coe_sphereDirection_of_ne_zero 1 (mem_puncturedSpace.mp (q w).property)

/-- The topological Hopf chart is smooth on its source for the real affine atlas of `CPⁿ`. -/
theorem contMDiffOn_hopfTrivialization (k : Fin (n + 1)) :
    ContMDiffOn SI ((ℙI).prod (𝓡 1)) r (hopfTrivialization k)
      (hopfTrivialization k).source :=
  ((contMDiff_mk r).contMDiffOn.prodMk (contMDiffOn_hopfTrivialization_snd k)).congr
    fun v _ ↦ by rw [hopfTrivialization_apply]

/-- The inverse Hopf chart is smooth on its target for the real affine atlas of `CPⁿ`. -/
theorem contMDiffOn_hopfTrivialization_symm (k : Fin (n + 1)) :
    ContMDiffOn ((ℙI).prod (𝓡 1)) SI r (hopfTrivialization k).toOpenPartialHomeomorph.symm
      (hopfTrivialization k).target := by
  have hsmul : ContMDiff ((𝓡 1).prod SI) SI r (fun p : Circle × Sph ↦ p.1 • p.2) :=
    contMDiff_smul
  refine (hsmul.comp_contMDiffOn
    (contMDiff_snd.contMDiffOn.prodMk ((contMDiffOn_hopfSection k).comp
      contMDiff_fst.contMDiffOn fun p hp ↦ ?_))).congr fun p hp ↦ ?_
  · simpa using (hopfTrivialization k).mem_target.mp hp
  · have hb : p.1 ∈ affineOpen k := by simpa using (hopfTrivialization k).mem_target.mp hp
    exact hopfTrivialization_symm_apply hb p.2

/-- The Hopf atlas is smooth for the real affine atlas of `CPⁿ`. -/
theorem isContMDiff_hopfAtlas (d : ℕ) (r : ℕ∞ω) :
    (hopfAtlas d).IsContMDiff r 𝓘(ℝ, Fin d → ℂ) (𝓡 1) (𝓡 (2 * d + 1)) where
  contMDiffOn ht := by
    obtain ⟨k, rfl⟩ := (hopfAtlas_charts d ▸ ht)
    exact contMDiffOn_hopfTrivialization k
  contMDiffOn_symm ht := by
    obtain ⟨k, rfl⟩ := (hopfAtlas_charts d ▸ ht)
    exact contMDiffOn_hopfTrivialization_symm k

/-- The right circle action on the Hopf sphere is jointly smooth in the point and the scalar. -/
theorem contMDiff_hopfRightAction :
    ContMDiff ((SI).prod (𝓡 1)) SI r (fun p : Sph × Circle ↦ op p.2 • p.1) := by
  have h : ContMDiff ((𝓡 1).prod SI) SI r (fun p : Circle × Sph ↦ p.1 • p.2) := contMDiff_smul
  exact (h.comp (contMDiff_snd.prodMk contMDiff_fst)).congr
    fun p ↦ hopfRightAction_op_smul p.2 p.1

/-- The Hopf circle bundle is smooth over the real affine atlas of complex projective space. -/
scoped instance hopfContMDiffFiberBundle :
    ContMDiffFiberBundle r Circle (MapFiber (mk n)) ℙI (𝓡 1) :=
  (hopfAtlas n).contMDiffFiberBundle (isContMDiff_hopfAtlas n r)

/-- The charted total space of the Hopf bundle is diffeomorphic to the original unit sphere. -/
def hopfTotalSpaceDiffeomorph (d : ℕ) (r : ℕ∞ω) :
    ManifoldTotalSpace Circle (MapFiber (mk d)) ≃ₘ^r⟮(𝓘(ℝ, Fin d → ℂ)).prod (𝓡 1),
      𝓡 (2 * d + 1)⟯ sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 :=
  (hopfAtlas d).totalSpaceDiffeomorph (isContMDiff_hopfAtlas d r)

/-- The total-space diffeomorphism sends a point of the Hopf fibre to its underlying unit vector. -/
theorem hopfTotalSpaceDiffeomorph_apply (p : ManifoldTotalSpace Circle (MapFiber (mk n))) :
    hopfTotalSpaceDiffeomorph n r p =
      ((ManifoldTotalSpace.homeomorph Circle _).symm p).snd.val := by
  rw [hopfTotalSpaceDiffeomorph, MapFiber.Atlas.totalSpaceDiffeomorph_apply,
    MapFiber.totalSpaceHomeomorph_apply]

/-- The inverse total-space diffeomorphism places a unit vector in the fibre over its class. -/
theorem hopfTotalSpaceDiffeomorph_symm_apply (v : Sph) :
    (hopfTotalSpaceDiffeomorph n r).symm v =
      ManifoldTotalSpace.homeomorph Circle _ ⟨mk n v, ⟨v, rfl⟩⟩ := by
  rw [hopfTotalSpaceDiffeomorph, MapFiber.Atlas.totalSpaceDiffeomorph_symm_apply,
    MapFiber.totalSpaceHomeomorph_symm_apply]

/-- The total-space diffeomorphism intertwines the Hopf projection and the bundle projection. -/
@[simp]
theorem mk_hopfTotalSpaceDiffeomorph (p : ManifoldTotalSpace Circle (MapFiber (mk n))) :
    mk n (hopfTotalSpaceDiffeomorph n r p) =
      ((ManifoldTotalSpace.homeomorph Circle _).symm p).proj :=
  (hopfAtlas n).proj_totalSpaceDiffeomorph _ p

/-- The total-space diffeomorphism intertwines the right actions on the bundle and the sphere. -/
theorem hopfTotalSpaceDiffeomorph_op_smul (u : Circle)
    (p : ManifoldTotalSpace Circle (MapFiber (mk n))) :
    hopfTotalSpaceDiffeomorph n r (op u • p) = u • hopfTotalSpaceDiffeomorph n r p := by
  rw [← hopfRightAction_op_smul u]
  exact (hopfAtlas n).totalSpaceDiffeomorph_smul _ mk_hopfRightAction_smul (op u) p

/-- The total-space diffeomorphism carries the fundamental vector fields of the right action on
the Hopf bundle to those of the circle action on the sphere. -/
theorem mfderiv_hopfTotalSpaceDiffeomorph_rightFundamentalVectorField
    (p : ManifoldTotalSpace Circle (MapFiber (mk n)))
    (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mfderiv ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n r) p
        (rightFundamentalVectorField ((ℙI).prod (𝓡 1)) ξ p) =
      fundamentalVectorField SI ξ (hopfTotalSpaceDiffeomorph n r p) := by
  have heq (u : Circle) : hopfTotalSpaceDiffeomorph n r (op u • p) =
      op u • hopfTotalSpaceDiffeomorph n r p :=
    (hopfTotalSpaceDiffeomorph_op_smul u p).trans (hopfRightAction_op_smul u _).symm
  have hmap :
      (hopfTotalSpaceDiffeomorph n r : ManifoldTotalSpace Circle (MapFiber (mk n)) → Sph) =
        hopfTotalSpaceDiffeomorph n 1 := by
    funext x
    simp only [hopfTotalSpaceDiffeomorph_apply]
  have hf : MDifferentiableAt ((ℙI).prod (𝓡 1)) SI (hopfTotalSpaceDiffeomorph n r) p := by
    rw [hmap]
    exact (hopfTotalSpaceDiffeomorph n 1).contMDiff.mdifferentiable one_ne_zero p
  rw [mfderiv_rightFundamentalVectorField_of_map_op_smul hf
    (PrincipalBundle.mdifferentiableAt_orbit (n := 1) one_ne_zero p 1) heq ξ]
  rw [rightFundamentalVectorField_apply, fundamentalVectorField_apply]
  exact congrArg (fun f : Circle → Sph ↦ mfderiv (𝓡 1) SI f 1 ξ)
    (funext fun u ↦ hopfRightAction_op_smul u _)

/-- Hopf transitions are smooth on the intersections of the corresponding affine opens. -/
theorem contMDiffOn_hopfTransition (i j : Fin (n + 1)) :
    ContMDiffOn ℙI (𝓡 1) r (hopfTransition i j) (affineOpen i ∩ affineOpen j) := by
  refine ((contMDiffOn_hopfTrivialization_snd i).comp
    ((contMDiffOn_hopfSection j).mono inter_subset_right) fun b hb ↦ ?_).congr
      fun b _ ↦ hopfTransition_apply i j b
  exact hopfSection_mem_source hb.1 hb.2

end TauCeti.ComplexProjectiveSpace

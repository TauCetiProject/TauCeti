/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartitionOfUnity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

/-!
# Principal connections

Let `P` be a smooth principal `G`-bundle over a manifold `B`, with charted total space
`TauCeti.ManifoldTotalSpace G P`, on which `G` acts on the right, `x ↦ x · g`. Every element `ξ` of
the Lie algebra `𝔤 = T₁G` generates the fundamental vector field `ξ♯`
(`TauCeti.rightFundamentalVectorField`). A **connection form** on `P`
(`TauCeti.PrincipalBundle.IsConnectionForm`) is a smooth one-form `A` on the total space with
values in `𝔤` which

* reproduces the generators of the fundamental vector fields, `A(ξ♯) = ξ`, and
* is equivariant, `R_g^* A = Ad(g⁻¹) ∘ A`.

This file proves that **every smooth principal bundle over a Hausdorff σ-compact
finite-dimensional base has a connection form** (`TauCeti.PrincipalBundle.exists_isConnectionForm`).
Over the base set of a trivialization `e` of the atlas, write `x = e⁻¹(π x, g_e(x))`. The fibre
coordinate `g_e` (`TauCeti.ManifoldTotalSpace.fiberCoord`) satisfies `g_e(x · g) = g_e(x) g`, so the
pullback `g_e^* θ` of the left Maurer–Cartan form of `G` (`TauCeti.leftMaurerCartanForm`) is a
connection form over that base set: it takes the value `ξ` on `ξ♯`, because `ξ♯` is carried to the
left-invariant vector field of `ξ`
(`TauCeti.PrincipalBundle.mfderiv_fiberCoord_rightFundamentalVectorField`), and it transforms by
`Ad(g⁻¹)` because `θ` does under right translations
(`TauCeti.leftMaurerCartanForm_apply_mfderiv_mul_right`). A smooth partition of unity `ρ_e` on the
base subordinate to the base sets glues these local forms to

`A = ∑_e (ρ_e ∘ π) g_e^* θ`.

The weights are invariant under the action, so both laws survive the gluing: equivariance
because each term is equivariant, reproduction because the weights add up to `1`. This holds for
any local forms glued in this way
(`TauCeti.PrincipalBundle.isConnectionForm_of_apply_eq_sum_finsupport_smul`). Smoothness of
the glued form is `TauCeti.isSmoothForm_sum_finsupport_smul_mpullback`.

A connection form splits every tangent vector `v` of the total space into the vertical vector
`A(v)♯` and the horizontal vector `v - A(v)♯`, on which `A` vanishes
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_sub_rightFundamentalVectorField_eq_zero`), and
the only vertical vector on which `A` vanishes is zero
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_rightFundamentalVectorField_eq_zero_iff`). Two
connection forms agree on vertical vectors
(`TauCeti.PrincipalBundle.IsConnectionForm.sub_apply_rightFundamentalVectorField_eq_zero`), and
their affine combinations are connection forms
(`TauCeti.PrincipalBundle.IsConnectionForm.smul_add_smul`).

The Lie algebra `GroupLieAlgebra IG G` is the model space `EG` of `G`, which carries the norm, so
connection forms take values in `EG`, as the Maurer–Cartan form does.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm A`: the one-form `A` is a connection form.

## Main results

* `TauCeti.PrincipalBundle.exists_isConnectionForm`: existence of connection forms.
* `TauCeti.PrincipalBundle.isConnectionForm_of_apply_eq_sum_finsupport_smul`: local forms which
  reproduce generators and are equivariant, glued by a partition of unity on the base, give a
  connection form.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul`: equivariance as the pullback
  identity `R_g^* A = Ad(g⁻¹) ∘ A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.apply_sub_rightFundamentalVectorField_eq_zero`:
  the horizontal part `v - A(v)♯` of a tangent vector.
* `TauCeti.PrincipalBundle.IsConnectionForm.smul_add_smul`: affine combinations of connection
  forms.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1 (connection forms) and Theorem II.2.1 (existence of connections).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.1 and Lemma 11.3 (principal connections and their existence).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- A **connection form** on a smooth principal bundle, or more generally on a smooth fibre bundle
with model fibre `G` whose fibres carry right actions of `G`: a smooth one-form `A` on the total
space, with values in the Lie algebra `GroupLieAlgebra IG G` (the model space `EG`), which takes
the value `ξ` on the fundamental vector field `ξ♯` of every `ξ`, and which is equivariant,
`A_{x · g}(d(R_g)_x v) = Ad(g⁻¹) (A_x v)`, that is `R_g^* A = Ad(g⁻¹) ∘ A`. -/
structure IsConnectionForm (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) : Prop where
  /-- A connection form takes the value `ξ` on the fundamental vector field of `ξ`. -/
  apply_rightFundamentalVectorField (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ
  /-- A connection form is equivariant: right translation by `g` transforms it by `Ad(g⁻¹)`. -/
  apply_mfderiv_op_smul (g : G) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    A.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v])

namespace IsConnectionForm

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- A connection form vanishes on the fundamental vector field of `ξ` only for `ξ = 0`. -/
theorem apply_rightFundamentalVectorField_eq_zero_iff (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = 0 ↔ ξ = 0 := by
  rw [hA.apply_rightFundamentalVectorField]
  -- The two zeros are those of the model space and of the Lie algebra, which is that space.
  exact Iff.rfl

/-- **The horizontal part of a tangent vector.** Subtracting from `v` the fundamental vector field
of `A(v)`, its vertical part, leaves a horizontal vector, one on which the connection form
vanishes. -/
theorem apply_sub_rightFundamentalVectorField_eq_zero (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    A.val x ![v - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![v]) x] =
      0 := by
  rw [ContinuousAlternatingMap.map_vecCons_sub, sub_eq_zero]
  exact (hA.apply_rightFundamentalVectorField x _).symm

/-- Two connection forms agree on vertical vectors: their difference vanishes on every fundamental
vector field. -/
theorem sub_apply_rightFundamentalVectorField_eq_zero (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    (A - A').val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = 0 := by
  rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    hA.apply_rightFundamentalVectorField, hA'.apply_rightFundamentalVectorField]
  exact sub_self _

/-- **Equivariance of a connection form as a pullback identity**: right translation by `g` pulls
a connection form back to its image under `Ad(g⁻¹)`, `R_g^* A = Ad(g⁻¹) ∘ A`. -/
theorem mpullback_op_smul [PrincipalBundle G P] (hA : IsConnectionForm A) (g : G) :
    SmoothForm.mpullback (fun x : ManifoldTotalSpace G P ↦ op g • x) (contMDiff_const_smul (op g))
        A =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) A := by
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  rw [SmoothForm.mpullback_apply_one, hA.apply_mfderiv_op_smul,
    SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)]
  exact (RoughForm.mapCoeff_apply (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)
    A.val x ![w]).symm

/-- **Affine combinations of connection forms.** A combination `c • A + c' • A'` of connection
forms with `c + c' = 1` is a connection form. -/
theorem smul_add_smul (hA : IsConnectionForm A) (hA' : IsConnectionForm A') {c c' : ℝ}
    (hc : c + c' = 1) : IsConnectionForm (c • A + c' • A') where
  apply_rightFundamentalVectorField x ξ := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      hA.apply_rightFundamentalVectorField, hA'.apply_rightFundamentalVectorField]
    -- The value `ξ` is read in the model space, where the weights add up to `1`.
    have key (y : EG) : c • y + c' • y = y := by rw [← add_smul, hc, one_smul]
    exact key ξ
  apply_mfderiv_op_smul g x v := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      hA.apply_mfderiv_op_smul, hA'.apply_mfderiv_op_smul]
    -- The adjoint action is read as a linear map of the model space.
    have key (L : EG →L[ℝ] EG) (y y' : EG) : c • L y + c' • L y' = L (c • y + c' • y') := by
      rw [map_add, map_smul, map_smul]
    exact key (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) _ _

end IsConnectionForm

/-! ### Existence -/

variable [PrincipalBundle G P]

variable (G P) in
/-- The base point of a point of the charted total space. -/
abbrev proj (x : ManifoldTotalSpace G P) : B :=
  ((ManifoldTotalSpace.homeomorph G P).symm x).proj

omit [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [PrincipalBundle G P] in
/-- The right action preserves base points. -/
theorem proj_op_smul (g : G) (x : ManifoldTotalSpace G P) :
    proj G P (op g • x) = proj G P x := by
  rw [proj, ManifoldTotalSpace.homeomorph_symm_smul]

omit [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P] in
variable (G) in
/-- The base point of the charted point over `b` is `b`. -/
@[simp]
theorem proj_homeomorph (b : B) (p : P b) :
    proj G P (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) = b := by
  rw [proj, Homeomorph.symm_apply_apply]

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P] in
/-- The base point depends differentiably on the point of the total space. -/
theorem mdifferentiableAt_proj (x : ManifoldTotalSpace G P) :
    MDifferentiableAt (IB.prod IG) IB (proj G P) x :=
  (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG x).mdifferentiableAt one_ne_zero

omit [PrincipalBundle G P] in
/-- **Gluing connection forms with a partition of unity.** Let `ρ` be a smooth partition of unity
on the base and `ψ k` one-forms on the total space which reproduce the generators of fundamental
vector fields and are equivariant over the support of `ρ k`. A form `A` given at each point by the
weighted sum `∑ₖ ρₖ(π x) • ψ k x` is a connection form: the weights are invariant under the action,
so equivariance survives, and they add up to `1`, so reproduction does. -/
theorem isConnectionForm_of_apply_eq_sum_finsupport_smul {ι : Type*}
    {ρ : SmoothPartitionOfUnity ι IB B univ}
    {ψ : ι → RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : ∀ x, A.val x = ∑ k ∈ ρ.finsupport (proj G P x), ρ k (proj G P x) • ψ k x)
    (hrep : ∀ k x, proj G P x ∈ tsupport (ρ k) →
      ∀ ξ : GroupLieAlgebra IG G, ψ k x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ)
    (heqv : ∀ k x, proj G P x ∈ tsupport (ρ k) →
      ∀ (g : G) (v : TangentSpace (IB.prod IG) x),
        ψ k (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
          Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (ψ k x ![v])) :
    IsConnectionForm A := by
  -- The indices whose weight does not vanish at a point have that point in their support, as `ρ`
  -- is subordinate to its own supports.
  have hmem {x : ManifoldTotalSpace G P} {k : ι} (hk : k ∈ ρ.finsupport (proj G P x)) :
      proj G P x ∈ tsupport (ρ k) :=
    SmoothPartitionOfUnity.IsSubordinate.mem_of_mem_finsupport (U := fun k ↦ tsupport (ρ k))
      (fun _ ↦ subset_rfl) hk
  refine ⟨fun x ξ ↦ ?_, fun g x v ↦ ?_⟩
  · rw [hA, ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply]
    exact ρ.sum_finsupport_smul_eq_of_forall_eq (mem_univ _) fun k hk ↦ hrep k x (hmem hk) ξ
  · rw [hA, hA, proj_op_smul, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.sum_apply]
    -- The adjoint action is read as a linear map of the model space, where the sum lives.
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (map_sum (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      heqv k x (hmem hk)]
    exact ((Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG).map_smul _ _).symm

open TauCeti.ManifoldTotalSpace (fiberCoord contMDiffAt_fiberCoord) in
/-- **Existence of connection forms.** A smooth principal bundle over a Hausdorff σ-compact
finite-dimensional manifold has a connection form. -/
theorem exists_isConnectionForm [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] :
    ∃ A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsConnectionForm A := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ
    (fun b ↦ (trivializationAt G P b).baseSet) (fun b ↦ (trivializationAt G P b).open_baseSet)
    fun b _ ↦ mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt G P b⟩
  have hsmooth := isSmoothForm_sum_finsupport_smul_mpullback (F := EG) hρ
    (fun b ↦ (trivializationAt G P b).open_baseSet) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
    (g := fiberCoord G P) (fun _ _ hx ↦ contMDiffAt_fiberCoord hx) (leftMaurerCartanForm IG G)
  refine ⟨⟨_, hsmooth.mem_smoothBundleForms⟩,
    isConnectionForm_of_apply_eq_sum_finsupport_smul (fun _ ↦ rfl) (fun b x hx ξ ↦ ?_)
      fun b x hx g v ↦ ?_⟩
  · rw [mpullback_apply_one, mfderiv_fiberCoord_rightFundamentalVectorField (hρ b hx),
      leftMaurerCartanForm_apply_mulInvariantVectorField]
  · rw [mpullback_apply_one, mpullback_apply_one, mfderiv_fiberCoord_mfderiv_op_smul (hρ b hx),
      fiberCoord_op_smul (hρ b hx), leftMaurerCartanForm_apply_mfderiv_mul_right]

end TauCeti.PrincipalBundle

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Hom
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Kernel
import TauCeti.Geometry.Manifold.FiberBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Connection forms and equivariant horizontal complements

Let `P` be a smooth principal `G`-bundle over a manifold `B`, with charted total space
`TauCeti.ManifoldTotalSpace G P` and projection `π`, and write `ξ♯` for the fundamental vector
field of `ξ` in the Lie algebra `𝔤` of `G`. A connection on `P` can be given in two equivalent
ways:

* by a **connection form** (`TauCeti.PrincipalBundle.IsConnectionForm`), a smooth `𝔤`-valued
  one-form `A` with `A(ξ♯) = ξ` and `R_g^* A = Ad(g⁻¹) ∘ A`;
* by an **equivariant horizontal complement**: an Ehresmann connection on `π`
  (`TauCeti.IsEhresmannConnection`), a smooth distribution `D` complementary to the vertical
  spaces `ker dπ`, which is invariant under the right action, `d(R_g) (D x) ⊆ D (x · g)`: every
  right translation `R_g`, over the identity of the base, is a morphism of Ehresmann connections
  from `D` to itself (`TauCeti.IsEhresmannConnectionHom`).

This file proves that the two descriptions correspond to each other.

**From forms to complements.** The horizontal distribution `ker A` of a one-form `A`
(`TauCeti.PrincipalBundle.horizontalDistribution`) of a connection form is a complement of the
vertical spaces: the vertical spaces are the spaces of fundamental vectors, `A(ξ♯) = ξ` vanishes
only for `ξ = 0`, and `v = (v - A(v)♯) + A(v)♯`. It is smooth of rank `dim B`, as the kernel of
a one-form onto `𝔤` at every point
(`TauCeti.SmoothForm.isContMDiffDistribution_ker_degreeOneEquiv`); so it is an Ehresmann connection
(`TauCeti.PrincipalBundle.IsConnectionForm.isEhresmannConnection`).
Equivariance of `A` makes it invariant under the right action. A connection form is determined by
its horizontal distribution, since it takes the value `ξ` on `v` exactly when `v - ξ♯` is
horizontal.

**From complements to forms.** Conversely, an Ehresmann connection `D` on `π` defines the one-form
`A_D` (`TauCeti.IsEhresmannConnection.connectionForm`) sending `v` to the element `ξ` of `𝔤`
whose fundamental vector `ξ♯` is the vertical part of `v` along `D`, through the identification
`𝔤 ≃ ker dπ` of `TauCeti.PrincipalBundle.verticalLinearEquiv`. It vanishes exactly on `D` and
takes the value `ξ` on `ξ♯`. It is smooth: near each point, a smooth frame of `D` together with
the fundamental vector fields of a basis of `𝔤` is a smooth frame of the tangent bundle of the
total space, and on this frame `A_D` reads off the coefficients of the fundamental vector fields.
When `D` is invariant under the right action, `A_D` is equivariant, because `d(R_g)` carries
`ξ♯` to `(Ad(g⁻¹) ξ)♯`; so it is a connection form
(`TauCeti.IsEhresmannConnection.isConnectionForm_connectionForm`).

## Main definitions

* `TauCeti.PrincipalBundle.horizontalDistribution A`: the distribution `x ↦ ker A_x`.
* `TauCeti.IsEhresmannConnection.connectionForm`: the `𝔤`-valued one-form of an Ehresmann
  connection on a principal bundle, the vertical part of a tangent vector read in `𝔤`.

## Main results

* `ContMDiff.mfderiv_mem_horizontalDistribution_of_mem_mpullback`:
  a smooth `f` carries horizontal vectors of `f^* A'` to horizontal vectors of `A'`.
* `ContMDiff.mfderiv_mem_horizontalDistribution_of_mpullback_eq_mapCoeff`:
  a smooth map pulling the target form back to a continuous linear image of the source form
  carries horizontal vectors to horizontal vectors.
* `TauCeti.PrincipalBundle.IsConnectionForm.isEhresmannConnection`: the horizontal distribution
  of a connection form is an Ehresmann connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_mem_horizontalDistribution_of_mfderiv_proj_eq`:
  a horizontal vector is determined by its image under the derivative of the projection,
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_mfderiv_proj_eq_of_apply_eq`: any tangent vector
  is determined by that image together with its connection value, and
  `TauCeti.PrincipalBundle.IsConnectionForm.exists_mem_horizontalDistribution_mfderiv_proj_eq`:
  every tangent vector of the base has a horizontal lift.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_mem_horizontalDistribution` and
  `TauCeti.PrincipalBundle.IsConnectionForm.isEhresmannConnectionHom_op_smul`: it is invariant
  under the right action.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_horizontalDistribution_eq`: a connection form
  is determined by its horizontal distribution.
* `TauCeti.IsEhresmannConnection.isConnectionForm_connectionForm` and
  `TauCeti.IsEhresmannConnection.horizontalDistribution_connectionForm`: an invariant Ehresmann
  connection is the horizontal distribution of the connection form it defines.
* `TauCeti.PrincipalBundle.exists_isConnectionForm_horizontalDistribution_eq_iff` and
  `TauCeti.PrincipalBundle.existsUnique_isConnectionForm_horizontalDistribution_eq`: the
  horizontal distributions of connection forms are exactly the invariant Ehresmann connections,
  each of which comes from exactly one connection form.
* `IsConnectionForm.rightFundamentalVectorField_apply_eq_sub_horizontalLift` (in the namespace
  `TauCeti.PrincipalBundle`): the vertical part of a tangent vector `v` along `ker A` is
  `(A v)♯ = v - h (dπ v)`, for the horizontal lift `h`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1, Proposition 1.1 (connections as invariant horizontal distributions and their
  connection forms).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.1 (principal connections as equivariant horizontal projections and connection forms).
-/

public section

noncomputable section

open Bundle Function Manifold Module MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- The **horizontal distribution** of a `𝔤`-valued one-form `A` on the total space of a principal
bundle: at each point `x`, the kernel of `A_x`. For a connection form it is the horizontal
complement of the vertical tangent space. -/
def horizontalDistribution (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x : ManifoldTotalSpace G P) : Submodule ℝ (TangentSpace (IB.prod IG) x) :=
  (SmoothForm.degreeOneEquiv A x).ker

/-- A tangent vector is horizontal for `A` exactly when `A` vanishes on it. -/
@[simp]
theorem mem_horizontalDistribution {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {x : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) x} :
    v ∈ horizontalDistribution A x ↔ A.val x ![v] = 0 := by
  rw [horizontalDistribution, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

section

variable {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']

/-- If `f^* A' = D ∘ A` for a continuous linear map `D`, then `f` carries the horizontal vectors
of `A` to horizontal vectors of `A'`. The total spaces may lie over different bases. -/
theorem _root_.ContMDiff.mfderiv_mem_horizontalDistribution_of_mpullback_eq_mapCoeff
    {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
    [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q]
    [ContMDiffFiberBundle ∞ H Q IB' IH]
    {A' : SmoothForm (IB'.prod IH) (ManifoldTotalSpace H Q) EH 1}
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace H Q}
    (hf : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ f) {D : EG →L[ℝ] EH}
    (hAA' : SmoothForm.mpullback f hf A' = SmoothForm.mapCoeff D A)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x)
    (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) (IB'.prod IH) f x v ∈ horizontalDistribution A' (f x) := by
  rw [mem_horizontalDistribution, ← SmoothForm.mpullback_apply_one _ hf, hAA',
    SmoothForm.coe_mapCoeff D A]
  refine (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _).trans ?_
  rw [mem_horizontalDistribution.1 hv]
  exact map_zero _

/-- A smooth map `f` of total spaces carries the horizontal vectors of the pulled back form
`f^* A'` to horizontal vectors of `A'`. -/
theorem _root_.ContMDiff.mfderiv_mem_horizontalDistribution_of_mem_mpullback
    {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G Q]
    [ContMDiffFiberBundle ∞ G Q IB' IG]
    {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1}
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q}
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x)
    (hv : v ∈ horizontalDistribution (SmoothForm.mpullback f hf A') x) :
    mfderiv (IB.prod IG) (IB'.prod IG) f x v ∈ horizontalDistribution A' (f x) :=
  hf.mfderiv_mem_horizontalDistribution_of_mpullback_eq_mapCoeff (A' := A')
    (D := ContinuousLinearMap.id ℝ EG) (by rw [SmoothForm.mapCoeff_id, LinearMap.id_apply]) x v hv

end

variable [∀ b, MulAction Gᵐᵒᵖ (P b)]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The horizontal space of a connection form is a complement of the vertical tangent space,
the kernel of the derivative of the bundle projection. -/
theorem isCompl_horizontalDistribution [PrincipalBundle G P] (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) :
    IsCompl (horizontalDistribution A x) (mfderiv (IB.prod IG) IB (proj G P) x).ker := by
  refine ⟨Submodule.disjoint_def.2 fun v hv hvert ↦ ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun v ↦ ?_⟩
  · -- A vertical vector is a fundamental vector `ξ♯`, on which `A` takes the value `ξ`.
    rw [← range_rightFundamentalLinearMap_eq_ker_mfderiv_proj] at hvert
    obtain ⟨ξ, rfl⟩ := hvert
    rw [rightFundamentalLinearMap_apply, mem_horizontalDistribution] at hv
    rw [rightFundamentalLinearMap_apply]
    exact (rightFundamentalVectorField_eq_zero_iff x ξ).2
      ((hA.apply_rightFundamentalVectorField_eq_zero_iff x ξ).1 hv)
  · -- The vertical part of `v` is the fundamental vector of `A(v)`, read in the Lie algebra.
    let ξ : GroupLieAlgebra IG G := A.val x ![v]
    exact ⟨v - rightFundamentalVectorField (IB.prod IG) ξ x, _,
      mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x v),
      LinearMap.mem_ker.2 (mfderiv_proj_rightFundamentalVectorField x ξ), sub_add_cancel _ _⟩

/-- A horizontal vector of a connection form is determined by its image under the derivative of
the bundle projection. -/
theorem eq_of_mem_horizontalDistribution_of_mfderiv_proj_eq [PrincipalBundle G P]
    (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P} {v w : TangentSpace (IB.prod IG) x}
    (hv : v ∈ horizontalDistribution A x) (hw : w ∈ horizontalDistribution A x)
    (h : mfderiv (IB.prod IG) IB (proj G P) x v = mfderiv (IB.prod IG) IB (proj G P) x w) :
    v = w :=
  LinearMap.injOn_of_disjoint_ker le_rfl (hA.isCompl_horizontalDistribution x).disjoint hv hw h

/-- **A tangent vector is determined by its projection and its connection value**: two tangent
vectors at `x` with the same image under the derivative of the projection, on which a connection
form takes the same value, are equal, since their difference is both horizontal and vertical. -/
theorem eq_of_mfderiv_proj_eq_of_apply_eq [PrincipalBundle G P] (hA : IsConnectionForm A)
    {x : ManifoldTotalSpace G P} {v w : TangentSpace (IB.prod IG) x}
    (hπ : mfderiv (IB.prod IG) IB (proj G P) x v = mfderiv (IB.prod IG) IB (proj G P) x w)
    (h : A.val x ![v] = A.val x ![w]) : v = w := by
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 (hA.isCompl_horizontalDistribution x).disjoint _ ?_ ?_
  · rw [mem_horizontalDistribution, ContinuousAlternatingMap.map_vecCons_sub, h, sub_self]
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hπ, sub_self]

/-- **Horizontal lifts**: every tangent vector of the base at the image of `x` is the image under
the derivative of the projection of a horizontal vector at `x`. -/
theorem exists_mem_horizontalDistribution_mfderiv_proj_eq [PrincipalBundle G P]
    (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P) (v : TangentSpace IB (proj G P x)) :
    ∃ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IB (proj G P) x w = v := by
  obtain ⟨⟨w, hw⟩, h⟩ := (LinearMap.surjective_domRestrict_iff
    ((ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x)).2
      (hA.isCompl_horizontalDistribution x).codisjoint v
  exact ⟨w, hw, h⟩

/-- **A one-form is determined at a point by its values on horizontal and on fundamental
vectors**: for a connection form `A`, every tangent vector `v` at `x` is the sum of the horizontal
vector `v - A(v)♯` and the fundamental vector `A(v)♯`, so two one-forms that agree at `x` on the
horizontal distribution of `A` and on every fundamental vector field agree at `x`. -/
theorem smoothForm_val_ext (hA : IsConnectionForm A) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ ψ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F 1}
    {x : ManifoldTotalSpace G P}
    (hhor : ∀ v ∈ horizontalDistribution A x, φ.val x ![v] = ψ.val x ![v])
    (hver : ∀ ξ : GroupLieAlgebra IG G,
      φ.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] =
        ψ.val x ![rightFundamentalVectorField (IB.prod IG) ξ x]) :
    φ.val x = ψ.val x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  -- The forms agree on the horizontal part `v₀ - A(v₀)♯` of `v₀` and on its vertical part `A(v₀)♯`.
  have h := hhor _
    (mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x (v 0)))
  rw [ContinuousAlternatingMap.map_vecCons_sub, ContinuousAlternatingMap.map_vecCons_sub] at h
  exact sub_left_inj.mp (h.trans (congrArg (ψ.val x ![v 0] - ·) (hver _).symm))

/-- **A one-form is determined by its values on horizontal and on fundamental vectors**: for a
connection form `A`, every tangent vector `v` is the sum of the horizontal vector `v - A(v)♯` and
the fundamental vector `A(v)♯`, so two one-forms that agree on the horizontal distribution of `A`
and on every fundamental vector field are equal. -/
theorem smoothForm_ext (hA : IsConnectionForm A) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ ψ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F 1}
    (hhor : ∀ (x : ManifoldTotalSpace G P), ∀ v ∈ horizontalDistribution A x,
      φ.val x ![v] = ψ.val x ![v])
    (hver : ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
      φ.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] =
        ψ.val x ![rightFundamentalVectorField (IB.prod IG) ξ x]) :
    φ = ψ :=
  Subtype.ext (funext fun x ↦ hA.smoothForm_val_ext (hhor x) (hver x))

/-- A connection form maps every tangent space onto the Lie algebra: `A(ξ♯) = ξ`. -/
theorem degreeOneEquiv_surjective (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P) :
    Surjective (SmoothForm.degreeOneEquiv A x) := fun ξ ↦
  ⟨rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) ξ x,
    (SmoothForm.degreeOneEquiv_apply_apply_vec A x _).trans
      (hA.apply_rightFundamentalVectorField x ξ)⟩

/-- **The horizontal distribution of a connection form is smooth**, of the rank `dim B` of the
base: it is the kernel of the one-form `A`, which maps every tangent space onto `𝔤`. -/
theorem isContMDiffDistribution_horizontalDistribution [FiniteDimensional ℝ EB]
    [FiniteDimensional ℝ EG] (hA : IsConnectionForm A) :
    IsContMDiffDistribution (IB.prod IG) ∞ (finrank ℝ EB) (horizontalDistribution A) := by
  have h := SmoothForm.isContMDiffDistribution_ker_degreeOneEquiv (n := ∞)
    hA.degreeOneEquiv_surjective
  rwa [Module.finrank_prod, Nat.add_sub_cancel] at h

/-- **A connection form defines an Ehresmann connection**: its horizontal distribution is a smooth
complement of the vertical tangent spaces of the bundle projection. -/
theorem isEhresmannConnection [PrincipalBundle G P] [FiniteDimensional ℝ EB]
    [FiniteDimensional ℝ EG] (hA : IsConnectionForm A) :
    IsEhresmannConnection (IB.prod IG) IB ∞ (proj G P) (horizontalDistribution A) where
  mdifferentiable := (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).mdifferentiable (by simp)
  isCompl_ker := hA.isCompl_horizontalDistribution
  surjective_mfderiv :=
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp)
  isContMDiffDistribution := hA.isContMDiffDistribution_horizontalDistribution

/-- **The horizontal distribution of a connection form is invariant under the right action**: the
derivative of right translation by `g` maps horizontal vectors at `x` to horizontal vectors at
`x · g`. -/
theorem mfderiv_op_smul_mem_horizontalDistribution (hA : IsConnectionForm A) (g : G)
    {x : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) x}
    (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v ∈
      horizontalDistribution A (op g • x) := by
  rw [mem_horizontalDistribution] at hv ⊢
  rw [hA.apply_mfderiv_op_smul, hv]
  exact map_zero _

/-- **Right translations preserve the horizontal distribution of a connection form**:
for every `g`, right translation by `g` over the identity of the base is a morphism of Ehresmann
connections from `ker A` to itself. -/
theorem isEhresmannConnectionHom_op_smul [PrincipalBundle G P] (hA : IsConnectionForm A) (g : G) :
    IsEhresmannConnectionHom (IB.prod IG) IB (IB.prod IG) IB (proj G P) (horizontalDistribution A)
      (proj G P) (horizontalDistribution A) (fun y ↦ op g • y) id where
  mdifferentiable := (contMDiff_const_smul (n := 1) (op g)).mdifferentiable one_ne_zero
  mdifferentiable_base := mdifferentiable_id
  comp_eq := funext fun x ↦ ManifoldTotalSpace.proj_smul (op g) x
  mfderiv_mem _ _ hv := hA.mfderiv_op_smul_mem_horizontalDistribution g hv

/-- **A connection form is determined by its horizontal distribution.** -/
theorem eq_of_horizontalDistribution_eq
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A')
    (h : horizontalDistribution A = horizontalDistribution A') : A = A' := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  -- The horizontal part `v - A(v)♯` of `v` for `A` is horizontal for `A'`, so `A'(v) = A(v)`.
  have hv := h ▸ mem_horizontalDistribution.2 (hA.apply_sub_rightFundamentalVectorField_eq_zero x v)
  rw [mem_horizontalDistribution, ContinuousAlternatingMap.map_vecCons_sub, sub_eq_zero] at hv
  -- `A'(A(v)♯) = A(v)`, the value `A(v)` being read in the Lie algebra, which is the model space.
  exact (hv.trans (hA'.apply_rightFundamentalVectorField x _)).symm

end IsConnectionForm

end TauCeti.PrincipalBundle

namespace TauCeti.IsEhresmannConnection

open PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {D : Π x : ManifoldTotalSpace G P, Submodule ℝ (TangentSpace (IB.prod IG) x)}
  (hD : IsEhresmannConnection (IB.prod IG) IB ∞ (proj G P) D)

include hD

/-- At `x`, the vertical part of a tangent vector along `D x`, read in the Lie algebra through the
fundamental vector fields. -/
private def connectionFormAt (x : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) x →L[ℝ] EG :=
  haveI : FiniteDimensional ℝ (TangentSpace (IB.prod IG) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EB × EG))
  LinearMap.toContinuousLinearMap
    ((verticalLinearEquiv IB IG x).symm.toLinearMap ∘ₗ
      (mfderiv (IB.prod IG) IB (proj G P) x).ker.projectionOnto (D x) (hD.isCompl_ker x).symm)

/-- The fundamental vector of `connectionFormAt hD x v` is the vertical part of `v`. -/
private theorem rightFundamentalVectorField_connectionFormAt (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (connectionFormAt hD x v) x =
      v - hD.horizontalLift x (mfderiv (IB.prod IG) IB (proj G P) x v) := by
  rw [← hD.projection_ker_apply]
  exact rightFundamentalVectorField_verticalLinearEquiv_symm x _

/-- `connectionFormAt hD x` vanishes on `D x` and takes the value `ξ` on `ξ♯`: it is the unique
linear map with these properties. -/
private theorem connectionFormAt_eq_iff (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) (ξ : GroupLieAlgebra IG G) :
    connectionFormAt hD x v = ξ ↔ v - rightFundamentalVectorField (IB.prod IG) ξ x ∈ D x := by
  have hhor : v - rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG)
      (connectionFormAt hD x v) x ∈ D x := by
    rw [rightFundamentalVectorField_connectionFormAt, sub_sub_cancel]
    exact (hD.horizontalLift x _).property
  refine ⟨fun h ↦ h ▸ hhor, fun h ↦ ?_⟩
  -- Two horizontal parts of `v` differ by the vertical vector `(A v - ξ)♯`, which lies in `D x`.
  let a : GroupLieAlgebra IG G := connectionFormAt hD x v
  have hdiff : rightFundamentalLinearMap IB IG x (a - ξ) ∈ D x := by
    rw [map_sub, rightFundamentalLinearMap_apply, rightFundamentalLinearMap_apply]
    simpa only [sub_sub_sub_cancel_left] using sub_mem h hhor
  have h0 := (Submodule.disjoint_def.1 (hD.isCompl_ker x).disjoint) _ hdiff
    (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, rightFundamentalLinearMap_apply]
      exact mfderiv_proj_rightFundamentalVectorField x _)
  rw [map_sub, sub_eq_zero, rightFundamentalLinearMap_apply, rightFundamentalLinearMap_apply,
    rightFundamentalVectorField_eq_iff] at h0
  exact h0

/-- `connectionFormAt hD` vanishes on `D`. -/
private theorem connectionFormAt_eq_zero {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} (hv : v ∈ D x) : connectionFormAt hD x v = 0 := by
  refine (connectionFormAt_eq_iff hD x v 0).2 ?_
  rwa [rightFundamentalVectorField_zero, Pi.zero_apply, sub_zero]

/-- `connectionFormAt hD` takes the value `ξ` on the fundamental vector `ξ♯`. -/
private theorem connectionFormAt_rightFundamentalVectorField (x : ManifoldTotalSpace G P)
    (ξ : GroupLieAlgebra IG G) :
    connectionFormAt hD x (rightFundamentalVectorField (IB.prod IG) ξ x) = ξ := by
  refine (connectionFormAt_eq_iff hD x _ ξ).2 ?_
  rw [sub_self]
  exact zero_mem _

/-- Near every point, a smooth frame of `D` together with the fundamental vector fields of a basis
of the Lie algebra is a smooth frame of the tangent bundle of the total space. -/
private theorem exists_isLocalFrameOn_sumElim (x₀ : ManifoldTotalSpace G P) {ι : Type*}
    [Finite ι] (b : Module.Basis ι ℝ (GroupLieAlgebra IG G)) :
    ∃ U : Set (ManifoldTotalSpace G P), IsOpen U ∧ x₀ ∈ U ∧
      ∃ X : Fin (finrank ℝ EB) → Π x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x,
        (∀ i x, x ∈ U → X i x ∈ D x) ∧
        IsLocalFrameOn (IB.prod IG) (EB × EG) ∞
          (Sum.elim X fun j ↦ rightFundamentalVectorField (IB.prod IG) (b j)) U := by
  let := Fintype.ofFinite ι
  obtain ⟨U, hU, hx₀U, X, hX⟩ := isContMDiffDistribution_iff.1 hD.isContMDiffDistribution x₀
  refine ⟨U, hU, hx₀U, X, fun i x hx ↦ hX.span_eq hx ▸ Submodule.subset_span ⟨i, rfl⟩,
    IsLocalFrameOn.of_linearIndependent_of_card_eq_finrank ?_ ?_ fun x hx ↦ ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, ← Module.finrank_eq_card_basis b,
      Module.finrank_prod]
    -- The Lie algebra is the model space `EG`.
    rfl
  · rintro (i | j)
    · exact hX.contMDiffOn i
    · exact (PrincipalBundle.contMDiff_rightFundamentalVectorField (n := ∞) (m := ∞) le_rfl
        _).contMDiffOn
  · have hY : (fun k ↦ Sum.elim X (fun j ↦ rightFundamentalVectorField (IB.prod IG) (b j)) k x) =
        Sum.elim (X · x) fun j ↦ rightFundamentalLinearMap IB IG x (b j) :=
      funext fun k ↦ by
        cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, rightFundamentalLinearMap_apply]
    rw [hY]
    refine LinearIndependent.sum_type (hX.linearIndependent hx) ?_ ?_
    · -- The fundamental vectors of a basis are independent, as `ξ ↦ ξ♯ x` is injective.
      refine b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 fun ξ η h ↦ ?_)
      simp only [rightFundamentalLinearMap_apply] at h
      exact rightFundamentalVectorField_injective x h
    · rw [hX.span_eq hx]
      refine (hD.isCompl_ker x).disjoint.mono_right (Submodule.span_le.2 ?_)
      rintro _ ⟨j, rfl⟩
      exact (range_rightFundamentalLinearMap_eq_ker_mfderiv_proj x).le ⟨b j, rfl⟩

/-- **Smoothness of the vertical part.** `connectionFormAt hD` is a smooth section of the bundle
of linear maps from the tangent bundle to the trivial bundle with fibre `𝔤`. On a frame of `D`
completed by fundamental vector fields of a basis of `𝔤`, it reads off the coefficients of the
fundamental vector fields, which are smooth. -/
private theorem contMDiff_connectionFormAt :
    ContMDiff (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, EB × EG →L[ℝ] EG)) ∞
      (fun x ↦ TotalSpace.mk' (EB × EG →L[ℝ] EG)
        (E := fun x : ManifoldTotalSpace G P ↦
          TangentSpace (IB.prod IG) x →L[ℝ] Trivial (ManifoldTotalSpace G P) EG x) x
        (connectionFormAt hD x)) := by
  let : ContMDiffVectorBundle ∞ (EB × EG)
      (TangentSpace (IB.prod IG) : ManifoldTotalSpace G P → Type _) (IB.prod IG) :=
    TangentBundle.contMDiffVectorBundle
  have : FiniteDimensional ℝ (GroupLieAlgebra IG G) := inferInstanceAs (FiniteDimensional ℝ EG)
  intro x₀
  let bG := Module.finBasis ℝ (GroupLieAlgebra IG G)
  obtain ⟨U, hU, hx₀U, X, hXD, hY⟩ := exists_isLocalFrameOn_sumElim hD x₀ bG
  let e := trivializationAt (EB × EG)
    (TangentSpace (IB.prod IG) : ManifoldTotalSpace G P → Type _) x₀
  let e' := trivializationAt EG (Trivial (ManifoldTotalSpace G P) EG) x₀
  have hu : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  have hY' := hY.mono (inter_subset_left : U ∩ e.baseSet ⊆ U)
  refine (TauCeti.Manifold.contMDiffOn_hom_of_localFrame (n := ∞) (b := Module.finBasis ℝ (EB × EG))
    (e := e) (e' := e') (f := id) (u := U ∩ e.baseSet) contMDiffOn_id
    (fun y hy ↦ ⟨hy.2, by simp [e', Trivial.eq_trivialization]⟩) fun j ↦ ?_).contMDiffAt
    (hu.mem_nhds ⟨hx₀U, FiberBundle.mem_baseSet_trivializationAt' x₀⟩)
  -- On the frame vector `σ`, the form is the sum of the vertical coefficients of `σ` times `bG`.
  set σ := e.localFrame (Module.finBasis ℝ (EB × EG)) j
  -- The basis vectors of the Lie algebra, read in the model space `EG`.
  let c : Fin (finrank ℝ (GroupLieAlgebra IG G)) → EG := fun k ↦ bG k
  have hσ : ContMDiffOn (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, EB × EG)) ∞
      (fun y ↦ TotalSpace.mk' (EB × EG) y (σ y)) (U ∩ e.baseSet) :=
    (e.contMDiffOn_localFrame_baseSet _ _ j).mono inter_subset_right
  have heq (y) (hy : y ∈ U ∩ e.baseSet) :
      connectionFormAt hD y (σ y) = ∑ k, hY'.coeff (Sum.inr k) y (σ y) • c k := by
    conv_lhs => rw [hY'.coeff_sum_eq σ hy]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul,
      connectionFormAt_eq_zero hD (hXD _ _ hy.1), smul_zero, Finset.sum_const_zero,
      connectionFormAt_rightFundamentalVectorField, zero_add]
    -- Both sides are the same sum, termwise: `c k` is `bG k` read in the model space `EG`, and
    -- scalar multiplication on `𝔤` is that of `EG`.
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hsmooth : ContMDiffOn (IB.prod IG) 𝓘(ℝ, EG) ∞
      (fun y ↦ ∑ k, hY'.coeff (Sum.inr k) y (σ y) • c k) (U ∩ e.baseSet) :=
    contMDiffOn_finsetSum fun k _ ↦
      (hY'.contMDiffOn_coeff hu le_rfl hσ _).smul contMDiffOn_const
  intro y hy
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  simp only [id, Trivial.eq_trivialization, Trivial.trivialization_apply]
  exact ⟨contMDiffWithinAt_id, (hsmooth y hy).congr (fun z hz ↦ heq z hz) (heq y hy)⟩

/-- **The connection form of an Ehresmann connection** `D` on a smooth principal bundle: the
smooth `𝔤`-valued one-form `A` on the total space with `A(v) = ξ` when the vertical part of `v`
along `D` is the fundamental vector `ξ♯`. It vanishes exactly on `D`
(`TauCeti.IsEhresmannConnection.horizontalDistribution_connectionForm`), takes the value `ξ` on
`ξ♯`, and is a connection form when `D` is invariant under the right action
(`TauCeti.IsEhresmannConnection.isConnectionForm_connectionForm`). -/
def connectionForm : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨connectionFormAt hD, contMDiff_connectionFormAt hD⟩

private theorem connectionForm_apply (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    hD.connectionForm.val x ![v] = connectionFormAt hD x v := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, connectionForm, LinearEquiv.apply_symm_apply,
    ContMDiffSection.coeFn_mk]

/-- The connection form of `D` takes the value `ξ` on `v` exactly when `v - ξ♯` lies in `D`. -/
theorem connectionForm_apply_eq_iff (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) (ξ : GroupLieAlgebra IG G) :
    hD.connectionForm.val x ![v] = ξ ↔ v - rightFundamentalVectorField (IB.prod IG) ξ x ∈ D x := by
  rw [connectionForm_apply]
  exact connectionFormAt_eq_iff hD x v ξ

/-- The fundamental vector of the value of the connection form of `D` on `v` is the vertical part
`v - h(dπ v)` of `v`, where `h` is the horizontal lift. -/
theorem rightFundamentalVectorField_connectionForm_apply (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (hD.connectionForm.val x ![v]) x =
      v - hD.horizontalLift x (mfderiv (IB.prod IG) IB (proj G P) x v) := by
  rw [connectionForm_apply]
  exact rightFundamentalVectorField_connectionFormAt hD x v

/-- The connection form of `D` takes the value `ξ` on the fundamental vector `ξ♯`. -/
@[simp]
theorem connectionForm_apply_rightFundamentalVectorField (x : ManifoldTotalSpace G P)
    (ξ : GroupLieAlgebra IG G) :
    hD.connectionForm.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ := by
  rw [connectionForm_apply]
  exact connectionFormAt_rightFundamentalVectorField hD x ξ

/-- The horizontal distribution of the connection form of `D` is `D`. -/
@[simp]
theorem horizontalDistribution_connectionForm : horizontalDistribution hD.connectionForm = D := by
  ext x v
  rw [mem_horizontalDistribution]
  have h := hD.connectionForm_apply_eq_iff x v 0
  rw [rightFundamentalVectorField_zero, Pi.zero_apply, sub_zero] at h
  exact h

/-- **Invariant Ehresmann connections define connection forms.** If every right translation is a
morphism of Ehresmann connections from `D` to itself, that is, its derivative maps `D` into itself,
the connection form of `D` is a connection form: it reproduces the generators of fundamental vector
fields and is equivariant. -/
theorem isConnectionForm_connectionForm
    (hinv : ∀ g : G, IsEhresmannConnectionHom (IB.prod IG) IB (IB.prod IG) IB (proj G P) D
      (proj G P) D (fun y ↦ op g • y) id) :
    IsConnectionForm hD.connectionForm where
  apply_rightFundamentalVectorField x ξ := hD.connectionForm_apply_rightFundamentalVectorField x ξ
  apply_mfderiv_op_smul g x v := by
    -- `dR_g v - (Ad(g⁻¹) ξ)♯ = dR_g (v - ξ♯)` is horizontal, for `ξ` the value of the form on `v`.
    let ξ : GroupLieAlgebra IG G := hD.connectionForm.val x ![v]
    refine (hD.connectionForm_apply_eq_iff _ _ (Lie.adjointContinuousLinearMap g⁻¹ ξ)).2 ?_
    rw [← PrincipalBundle.mfderiv_op_smul_rightFundamentalVectorField, ← map_sub]
    exact (hinv g).mfderiv_mem x ((hD.connectionForm_apply_eq_iff x v ξ).1 rfl)

end TauCeti.IsEhresmannConnection

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {D : Π x : ManifoldTotalSpace G P, Submodule ℝ (TangentSpace (IB.prod IG) x)}

/-- **Connection forms are equivariant horizontal complements.** A distribution `D` on the total
space of a smooth principal bundle is the horizontal distribution of a connection form exactly when
it is a smooth complement of the vertical tangent spaces, an Ehresmann connection, which is
invariant under the right action: every right translation is a morphism of Ehresmann connections
from `D` to itself. -/
theorem exists_isConnectionForm_horizontalDistribution_eq_iff :
    (∃ A, IsConnectionForm A ∧ horizontalDistribution A = D) ↔
      IsEhresmannConnection (IB.prod IG) IB ∞ (proj G P) D ∧
        ∀ g : G, IsEhresmannConnectionHom (IB.prod IG) IB (IB.prod IG) IB (proj G P) D
          (proj G P) D (fun y ↦ op g • y) id := by
  refine ⟨?_, fun ⟨hD, hinv⟩ ↦ ⟨_, hD.isConnectionForm_connectionForm hinv,
    hD.horizontalDistribution_connectionForm⟩⟩
  rintro ⟨A, hA, rfl⟩
  exact ⟨hA.isEhresmannConnection, hA.isEhresmannConnectionHom_op_smul⟩

/-- **An invariant Ehresmann connection is the horizontal distribution of exactly one connection
form**, its connection form `TauCeti.IsEhresmannConnection.connectionForm`. -/
theorem existsUnique_isConnectionForm_horizontalDistribution_eq
    (hD : IsEhresmannConnection (IB.prod IG) IB ∞ (proj G P) D)
    (hinv : ∀ g : G, IsEhresmannConnectionHom (IB.prod IG) IB (IB.prod IG) IB (proj G P) D
      (proj G P) D (fun y ↦ op g • y) id) :
    ∃! A, IsConnectionForm A ∧ horizontalDistribution A = D :=
  ⟨hD.connectionForm, ⟨hD.isConnectionForm_connectionForm hinv,
    hD.horizontalDistribution_connectionForm⟩, fun _ ⟨hA, hAD⟩ ↦
      hA.eq_of_horizontalDistribution_eq (hD.isConnectionForm_connectionForm hinv)
        (hAD.trans hD.horizontalDistribution_connectionForm.symm)⟩

/-- A connection form is the connection form of its own horizontal distribution. -/
@[simp]
theorem IsConnectionForm.connectionForm_isEhresmannConnection
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A) :
    hA.isEhresmannConnection.connectionForm = A :=
  (hA.isEhresmannConnection.isConnectionForm_connectionForm
    hA.isEhresmannConnectionHom_op_smul).eq_of_horizontalDistribution_eq hA
    hA.isEhresmannConnection.horizontalDistribution_connectionForm

/-- **The vertical part of a tangent vector is the fundamental vector of its connection value.** For
a connection form `A` and the horizontal lift `h` of its Ehresmann connection `ker A`, every
tangent vector `v` at `x` satisfies `(A v)♯ = v - h (dπ v)`. -/
theorem IsConnectionForm.rightFundamentalVectorField_apply_eq_sub_horizontalLift
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) (A.val x ![v]) x =
      v - hA.isEhresmannConnection.horizontalLift x
        (mfderiv (IB.prod IG) IB (proj G P) x v) := by
  have h := hA.isEhresmannConnection.rightFundamentalVectorField_connectionForm_apply x v
  rwa [hA.connectionForm_isEhresmannConnection] at h

end TauCeti.PrincipalBundle

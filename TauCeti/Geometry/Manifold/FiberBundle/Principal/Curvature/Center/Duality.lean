/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Integration
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Algebra.Lie.CenterProjection
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.Integration.Localization
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

/-!
# Top-degree duality for the central local system `𝔷_P`

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, over a closed oriented manifold `B` of dimension `n + 1`, and let `κ` be a
symmetric nondegenerate bilinear form on the Lie algebra `𝔨` invariant under the adjoint action.
The tensorial forms with central values are the forms on `B` with values in the flat bundle
`𝔷_P = P ×_Ad 𝔷`, and their exterior derivative `d^𝔷` is that of the total space
(`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology`). The exact central
top forms pair to zero with the parallel sections `ξ ∈ H⁰(B; 𝔷_P)` under `(η, ξ) ↦ ∫_B κ(η, ξ)`
(`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`). This
file proves the converse, the top-degree twisted Poincaré duality for `𝔷_P`: a central top form
pairing to zero with every parallel section of `𝔷_P` is exact
(`TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_forall_integralTopFormₗ_adPairing_eq_zero`).
No connection on `P`, and in particular no flatness, is involved: `𝔷_P` is flat for every `P`.

So in degree two over a surface, the exact central two-forms, the tangent directions of the
central curvatures `F^𝔷_A`
(`TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_add_iff`), are exactly the
central two-forms in the annihilator of `H⁰(Σ; 𝔷_P)`.

The proof is a representation theorem: **every linear functional `λ` on the tensorial top forms
vanishing on the exact central forms is, on the central forms, integration against a parallel
section of `𝔷_P`** (`TauCeti.PrincipalBundle.exists_mem_adCenterClosedForms_forall_apply_eq`). It
follows the argument for the adjoint bundle of a flat connection
(`TauCeti.PrincipalBundle.adCohomologyTwo.exists_mem_ker_forall_apply_mk_eq`), with local frames of
`𝔷_P` that are locally constant in place of parallel frames.

* **Central charts.** Every point has arbitrarily small neighbourhoods `U` diffeomorphic to the
  model space, with a frame `v ↦ ζ_v` of `𝔷_P` over `U`: over each point `x` above `U`,
  `ζ_v(x) = Ad(g) (p_𝔷 v)` for some `g ∈ K`. It is read off a local section `s` of `P`, as the
  central parts of the sections with `ζ_v(s b · g) = Ad(g⁻¹) v`. The identity component of `K`
  acts trivially on the centre and `K` has finitely many components, so the adjoint orbit of a
  central vector is finite, and `ζ_v` is locally constant over `U`, hence closed there.
* **Local exactness.** For a real top form `f` supported in `U`, `d((π^* b) ζ_v) = (π^* db) ζ_v`
  when `b` is supported in `U`, so `(π^* f) ζ_v` is exact central as soon as `∫_B f = 0`. So
  `λ((π^* f) ζ_v) = (∫_B f) κ(w, v)` for a vector `w` depending only on the chart.
* **Gluing.** On the overlap of two charts the sections `ζ_w` and `ζ'_{w'}` that these vectors
  define agree: a difference of locally constant sections vanishing at a point vanishes on the
  fibres over a neighbourhood of its base point, which a bump form concentrated there compares
  through `λ`. A partition of unity glues them into one parallel section `ξ` of `𝔷_P`.
* **Representation.** In a chart every central form is a combination `Σ_j (π^* f_j) ζ_{e_j}` over
  a basis `e_j`, so `λ(c) = ∫_B κ(c, ξ)` follows from the local formula.

## Main results

* `TauCeti.PrincipalBundle.mextDerivₗ_coe_baseFormSMul`: `d((π^* b) ζ) = (π^* db) ζ` when the
  section `ζ` of `ad P` is closed over the support of `b`.
* `TauCeti.PrincipalBundle.exists_mem_adCenterClosedForms_forall_apply_eq`: a functional killing
  the exact central top forms is, on central forms, integration against a parallel section of
  `𝔷_P`.
* `TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_forall_integralTopFormₗ_adPairing_eq_zero`:
  a top form with central values is exact central exactly when it pairs to zero with
  `H⁰(B; 𝔷_P)`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality in top degree, and cohomology with values in a flat bundle).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1.2 (the central part of the curvature and the pairing of `H²` with `H⁰`).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [CompactSpace B] [IB.Boundaryless] [IG.Boundaryless] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

/-! ### The centre of the Lie algebra -/

omit [FiniteDimensional ℝ EB] [IG.Boundaryless] in
include hκ in
/-- An invariant form pairs a vector `X` with a central vector `z` as it pairs the central part of
`X` with `z`. -/
private theorem apply_centerProjection_left (X : EG) {z : EG}
    (hz : (z : GroupLieAlgebra IG G) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G)) :
    κ (Lie.centerProjection IG G X) z = κ X z := by
  have h := LieAlgebra.apply_centerProjection_left_of_mem_center
    (Lie.isCompl_center_derivedSeries_one_groupLieAlgebra IG G)
    (Lie.lieInvariant_of_adjoint_invariant (b := κ) hκ) X hz
  rw [Lie.centerProjection_apply (I := IG) (G := G) X]
  exact h

omit [FiniteDimensional ℝ EB] [IG.Boundaryless] in
include hκ in
/-- For a symmetric invariant form, `κ(Ad(g) (p_𝔷 X), Y) = κ(X, Ad(g⁻¹) (p_𝔷 Y))`. -/
private theorem apply_adjoint_centerProjection_left (hκs : ∀ u v, κ u v = κ v u) (g : G)
    (X Y : EG) :
    κ (Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G X)) Y =
      κ X (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (Lie.centerProjection IG G Y)) := by
  have hc (Z : GroupLieAlgebra IG G) (h : G) : Lie.adjointContinuousLinearMap (I := IG) h
      (Lie.centerProjection IG G Z) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
    rw [← Lie.centerProjection_adjointContinuousLinearMap]
    exact Lie.centerProjection_apply_mem_center _
  calc κ (Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G X)) Y
      = κ Y (Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G X)) :=
        hκs _ _
    _ = κ (Lie.centerProjection IG G Y)
          (Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G X)) :=
        (apply_centerProjection_left hκ Y (hc X g)).symm
    _ = κ (Lie.adjointContinuousLinearMap (I := IG) g (Lie.adjointContinuousLinearMap (I := IG) g⁻¹
            (Lie.centerProjection IG G Y)))
          (Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G X)) :=
        congrArg (fun u : GroupLieAlgebra IG G ↦ κ u _)
          (Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv g _).symm
    _ = κ (Lie.centerProjection IG G X)
          (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (Lie.centerProjection IG G Y)) :=
        (hκ _ _ _).trans (hκs _ _)
    _ = κ X (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (Lie.centerProjection IG G Y)) :=
        apply_centerProjection_left hκ X (hc Y g⁻¹)

omit [FiniteDimensional ℝ EB] [IG.Boundaryless] in
/-- The adjoint action undoes itself on a central vector through the central projection:
`Ad(g) (p_𝔷 (Ad(g⁻¹) z)) = z` for central `z`. -/
private theorem adjoint_centerProjection_adjoint_inv (g : G) {z : GroupLieAlgebra IG G}
    (hz : z ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G)) :
    Lie.adjointContinuousLinearMap (I := IG) g
      (Lie.centerProjection IG G (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ z)) = z := by
  rw [Lie.centerProjection_adjointContinuousLinearMap, Lie.centerProjection_apply_eq_self_iff.2 hz,
    Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv]

omit [FiniteDimensional ℝ EB] [IG.Boundaryless] in
include hκ in
/-- **Central frame expansion.** In the frame `Ad(g) (p_𝔷 e_j)` of the centre, with `κ(e'_j, ·)` the
coordinate functionals of a basis `e`, a central vector `y` is
`Σ_j κ(y, Ad(g) (p_𝔷 e'_j)) Ad(g) (p_𝔷 e_j)`. -/
private theorem sum_apply_smul_adjoint_centerProjection_eq (hκs : ∀ u v, κ u v = κ v u) {m : ℕ}
    (e : Basis (Fin m) ℝ EG) {e' : Fin m → EG} (he' : ∀ j z, κ (e' j) z = e.coord j z) (g : G)
    {y : EG} (hy : (y : GroupLieAlgebra IG G) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G)) :
    ∑ j, κ y (Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G (e' j))) •
      Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G (e j)) = y := by
  set y' : EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹ y
  have hcoef (j : Fin m) : κ y (Lie.adjointContinuousLinearMap (I := IG) g
      (Lie.centerProjection IG G (e' j))) = e.repr y' j := by
    refine (hκs _ _).trans ((apply_adjoint_centerProjection_left hκ hκs g (e' j) y).trans ?_)
    exact (he' j _).trans ((e.coord_apply j _).trans
      (congrArg (fun z : EG ↦ e.repr (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ z) j)
        (Lie.centerProjection_apply_eq_self_iff.2 hy)))
  simp_rw [hcoef]
  set A : EG →L[ℝ] EG := (Lie.adjointContinuousLinearMap (I := IG) g).comp
    (Lie.centerProjection IG G)
  have key : ∑ j, e.repr y' j • A (e j) = A y' := by
    conv_rhs => rw [← e.sum_repr y']
    rw [map_sum]
    simp only [map_smul]
  exact key.trans (adjoint_centerProjection_adjoint_inv g hy)

/-! ### Central charts -/

variable (G P IB IG) in
/-- A **central chart**: an open set `U` of the base diffeomorphic to the model space, with a
frame `v ↦ ζ_v` of the central local system `𝔷_P` over `U`. The sections `ζ_v` have central
values, over every point `x` with base point in `U` there is `g ∈ G` with `ζ_v(x) = Ad(g) (p_𝔷 v)`
for every `v`, and each `ζ_v` is constant near every such point. -/
private structure CentralChart where
  /-- The open set of the base. -/
  U : TopologicalSpace.Opens B
  /-- A diffeomorphism from the model space onto `U`. -/
  Φ : EB ≃ₘ⟮𝓘(ℝ, EB), IB⟯ U
  /-- The frame of the central local system. -/
  Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0
  central : ∀ v, adCenterProjection G P IB IG 0 (Z v) = Z v
  frame : ∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
    (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G v)
  eventually_eq : ∀ v x, proj G P x ∈ U → ∀ᶠ y in 𝓝 x,
    (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 =
      (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0

omit [CompactSpace B] in
/-- **Central charts exist.** Every point of the base has central charts inside any of its
neighbourhoods. The frame is read off the preferred local section `s` of `P`: the sections with
`ζ_v(s b · g) = Ad(g⁻¹) (p_𝔷 v)` take values in the adjoint orbit of `p_𝔷 v`, which is finite, so
they are locally constant. -/
private theorem exists_centralChart [T2Space B] (b₀ : B) {N : Set B} (hN : N ∈ 𝓝 b₀) :
    ∃ C : CentralChart G IB IG P, b₀ ∈ C.U ∧ (C.U : Set B) ⊆ N := by
  -- Sections `ζ_v` of `ad P` with `ζ_v(s b · g) = Ad(g⁻¹) v` for `b` in an open set `U₀`.
  obtain ⟨U₀, hU₀, hb₀U₀, hU₀V, Z₀, hZ₀⟩ :=
    exists_linearMap_adTensorialForms_zero_apply_op_smul_eq
      (trivializationAt G P b₀).open_baseSet (contMDiffOn_preferredSection (IB := IB) (IG := IG) b₀)
      (fun b hb ↦ proj_preferredSection hb) (mem_baseSet_trivializationAt G P b₀)
  -- Their central parts.
  let Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0 := adCenterProjection G P IB IG 0 ∘ₗ Z₀
  have hZ (x : ManifoldTotalSpace G P) (hx : proj G P x ∈ U₀) : ∃ g : G, ∀ v,
      (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        Lie.adjointContinuousLinearMap (I := IG) g (Lie.centerProjection IG G v) := by
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (proj_preferredSection (hU₀V hx))
    refine ⟨g⁻¹, fun v ↦ ?_⟩
    rw [LinearMap.comp_apply, adCenterProjection_val_apply, ← hg, hZ₀ v _ hx g]
    exact Lie.centerProjection_adjointContinuousLinearMap (I := IG) g⁻¹ v
  -- A chart inside `U₀` and `N`.
  obtain ⟨W, hb₀W, hWU, ⟨Ψ⟩⟩ := exists_opens_subset_diffeomorph_euclideanSpace (n := ⊤)
    (BoundarylessManifold.isInteriorPoint (I := IB) (x := b₀))
    ((hU₀.inter isOpen_interior).mem_nhds ⟨hb₀U₀, mem_interior_iff_mem_nhds.2 hN⟩)
  refine ⟨⟨W, (toEuclidean (E := EB)).toDiffeomorph.trans Ψ.symm, Z,
    fun v ↦ adCenterProjection_adCenterProjection _, fun x hx ↦ hZ x (hWU hx).1,
    fun v x hx ↦ ?_⟩, hb₀W, fun b hb ↦ interior_subset (hWU hb).2⟩
  -- Near `x` the values of `ζ_v` lie in the finite adjoint orbit `S` of `p_𝔷 v`, and they are
  -- continuous, so they stay off the closed set `S ∖ {ζ_v(x)}`.
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup (G := G) ∞
  have : LocallyConnectedSpace HG := IG.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace HG G
  set f : ManifoldTotalSpace G P → EG := fun y ↦
    (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0
  have hS := Lie.finite_range_adjointContinuousLinearMap_apply_of_mem_center (I := IG)
    (Lie.centerProjection_apply_mem_center (I := IG) (G := G) v)
  have ho : IsOpen (Set.range (fun g : G ↦ Lie.adjointContinuousLinearMap (I := IG) g
      (Lie.centerProjection IG G v)) \ {f x})ᶜ :=
    (hS.subset sdiff_subset).isClosed.isOpen_compl
  filter_upwards [(hU₀.preimage (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous).mem_nhds
    (hWU hx).1, (SmoothForm.contMDiff_apply_zero (Z v : SmoothForm (IB.prod IG)
      (ManifoldTotalSpace G P) EG 0)).continuous.continuousAt.preimage_mem_nhds
        (ho.mem_nhds fun h ↦ h.2 rfl)] with y hy hy'
  obtain ⟨g, hg⟩ := hZ y hy
  by_contra hne
  exact hy' ⟨⟨g, (hg v).symm⟩, hne⟩

omit [FiniteDimensional ℝ EB] [PrincipalBundle G P] [CompactSpace B] [IB.Boundaryless]
  [IG.Boundaryless] in
/-- The frame sections of a central chart are closed over the chart, being locally constant
there. -/
private theorem CentralChart.mextDeriv_eq_zero (C : CentralChart G IB IG P) (v : EG)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ C.U) :
    mextDeriv (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x = 0 := by
  have h := mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const (I := IB.prod IG)
    (C.eventually_eq v x hx)
  rwa [← RoughForm.eq_ofFunction] at h

/-! ### Products of base forms with central sections -/

omit [FiniteDimensional ℝ EB] [CompactSpace B] [IB.Boundaryless] [IG.Boundaryless] in
/-- The central part of a product `(π^* c) ξ` is the product with the central part of `ξ`. -/
theorem adCenterProjection_baseFormSMul {l : ℕ} (c : SmoothForm IB B ℝ l)
    (ξ : adTensorialForms G P IB IG 0) :
    adCenterProjection G P IB IG l (baseFormSMul c ξ) =
      baseFormSMul c (adCenterProjection G P IB IG 0 ξ) :=
  adTensorialForms_ext fun x v ↦ by
    rw [adCenterProjection_val_apply, baseFormSMul_apply, baseFormSMul_apply,
      adCenterProjection_val_apply]
    exact (Lie.centerProjection IG G).map_smul _ _

omit [FiniteDimensional ℝ EB] [CompactSpace B] [IB.Boundaryless] [IG.Boundaryless] [CompactSpace G]
  [FiniteDimensional ℝ EG] in
/-- **The exterior derivative of a product with a form on the base.** If a section `ζ` of `ad P`
is closed at every point over the support of a real `n`-form `b` on the base, then
`d ((π^* b) ζ) = (π^* db) ζ`: the Leibniz rule `d ((π^* b) ζ) = (π^* db) ζ ± π^* b ∧ dζ` loses its
second term. -/
theorem mextDerivₗ_coe_baseFormSMul {n : ℕ} (b : SmoothForm IB B ℝ n)
    (ζ : adTensorialForms G P IB IG 0)
    (hζ : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin n]→L[ℝ] ℝ) b.val →
      mextDeriv (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x = 0) :
    mextDerivₗ (IB.prod IG) n
        (baseFormSMul b ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG n) =
      (baseFormSMul (mextDerivₗ IB n b) ζ :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (n + 1)) := by
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  -- The second term of the Leibniz rule vanishes pointwise.
  have h0 : SmoothForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] EG →L[ℝ] EG)
      (SmoothForm.mpullback (proj G P) hπ b)
      (mextDerivₗ (IB.prod IG) 0 (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)) =
        0 := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
    by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin n]→L[ℝ] ℝ) b.val
    · rw [show (mextDerivₗ (IB.prod IG) 0
          (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val x = 0 by
            rw [mextDerivₗ_apply]; exact hζ x hx,
        ContinuousAlternatingMap.pairedWedge_zero_right]
      rfl
    · have hb : (SmoothForm.mpullback (proj G P) hπ b).val x = 0 := by
        ext u
        rw [SmoothForm.mpullback_apply, image_eq_zero_of_notMem_tsupport hx]
        -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
        -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
        rfl
      rw [hb, ContinuousAlternatingMap.pairedWedge_zero_left]
      rfl
  rw [coe_baseFormSMul, coe_baseFormSMul]
  refine (SmoothForm.mextDerivₗ_wedgeWith (k := n) (l := 0) _ _ _).trans ?_
  rw [h0, ← SmoothForm.mextDerivₗ_mpullback]
  simp only [Nat.add_zero, LinearEquiv.cast_refl, LinearEquiv.refl_apply, map_zero, smul_zero,
    add_zero]

/-! ### Local exactness -/

omit [IG.Boundaryless] in
/-- **Local exactness.** Over a central chart, the product `(π^* f) ζ_v` of a real top form `f`
supported in the chart with a frame section is an exact central form as soon as the integral of
`f` vanishes. -/
private theorem CentralChart.baseFormSMul_mem_adCenterExactForms [T2Space B] {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) (C : CentralChart G IB IG P) (v : EG)
    {f : SmoothForm IB B ℝ (n + 1)} (hfU : tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ C.U)
    (h0 : integralTopForm o f.val = 0) :
    baseFormSMul f (C.Z v) ∈ adCenterExactForms G P IB IG (n + 1) := by
  obtain ⟨b, -, hbU, hdb⟩ := exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero
    (k := n) o C.Φ (isClosed_tsupport _).isCompact hfU h0
  have hf : mextDerivₗ IB n b = f := Subtype.ext (by rw [mextDerivₗ_apply, hdb])
  refine mem_adCenterExactForms.2 ⟨baseFormSMul b (C.Z v), ?_⟩
  rw [adCenterProjection_baseFormSMul, C.central v,
    mextDerivₗ_coe_baseFormSMul b _ fun x hx ↦ C.mextDeriv_eq_zero v (hbU hx), hf]

/-! ### Functionals vanishing on the exact central forms -/

omit [IG.Boundaryless] in
/-- **The local form of a functional.** Over a central chart, a linear functional `λ` on the
tensorial top forms vanishing on the exact central forms sends `(π^* f) ζ_v`, for a real top form
`f` supported in the chart, to `(∫ f) κ(w, v)`, for a vector `w` of the Lie algebra depending only
on `λ` and the chart. -/
private theorem CentralChart.exists_forall_apply_baseFormSMul_eq [T2Space B] {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (C : CentralChart G IB IG P) (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1)))
    (hl : ∀ η ∈ adCenterExactForms G P IB IG (n + 1), l η = 0) :
    ∃ w : EG, ∀ (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ C.U →
        l (baseFormSMul f (C.Z v)) = integralTopForm o f.val * κ w v := by
  -- A form `θ` of integral one supported in the chart.
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o (C.Φ 0)
    (C.U.isOpen.mem_nhds (C.Φ 0).property)
  set θ' : SmoothForm IB B ℝ (n + 1) := θ.val
  -- The functional `v ↦ λ ((π^* θ) ζ_v)` is `κ(w, ·)` for some `w`.
  let φ : Module.Dual ℝ EG := l ∘ₗ baseFormSMulₗ θ' ∘ₗ C.Z
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  set w := (κ.toBilinForm.toDual hN).symm φ
  have hw (v : EG) : κ w v = l (baseFormSMul θ' (C.Z v)) := by
    rw [← baseFormSMulₗ_apply]
    exact (ContinuousLinearMap.toBilinForm_apply κ w v).symm.trans
      (LinearMap.BilinForm.apply_toDual_symm_apply (B := κ.toBilinForm) φ v)
  refine ⟨w, fun v f hfU ↦ ?_⟩
  -- The form `f - (∫ f) θ` has integral zero, so its product with `ζ_v` is exact.
  have hex := C.baseFormSMul_mem_adCenterExactForms o v (f := f - integralTopForm o f.val • θ')
    (by
      rw [Submodule.coe_sub, Submodule.coe_smul]
      exact (tsupport_sub _ _).trans (union_subset hfU
        ((RoughForm.tsupport_smul_subset _ _).trans hθU))) (by
      rw [← SmoothForm.integralTopFormₗ_apply, map_sub, map_smul, SmoothForm.integralTopFormₗ_apply,
        SmoothForm.integralTopFormₗ_apply, hθ, smul_eq_mul, mul_one, sub_self])
  have h := hl _ hex
  rw [← baseFormSMulₗ_apply, LinearMap.map_sub₂, LinearMap.map_smul₂, baseFormSMulₗ_apply,
    baseFormSMulₗ_apply, map_sub, map_smul, sub_eq_zero] at h
  rw [h, hw, smul_eq_mul]

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [CompactSpace G] [CompactSpace B]
  [IB.Boundaryless] [IG.Boundaryless] in
/-- A section of `ad P` vanishing near a point `x` vanishes at every point over a neighbourhood of
`π x`: along a local section `s` of `P` through `x` it vanishes near `π x`, and every point over
`b` is `s b · g`, where the section takes the value `Ad(g⁻¹) ξ(s b)`. -/
private theorem eventually_forall_apply_eq_zero {ζ : adTensorialForms G P IB IG 0}
    {x : ManifoldTotalSpace G P}
    (h : ∀ᶠ y in 𝓝 x, (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x), ∀ y, proj G P y = b →
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 = 0 := by
  set b₀ := proj G P x
  have hb₀ := mem_baseSet_trivializationAt G P b₀
  -- The local section `b ↦ s b · g₀` through `x`.
  obtain ⟨g₀, hg₀⟩ := exists_op_smul_eq_of_proj_eq (x := preferredSection G P b₀ b₀) (y := x)
    (proj_preferredSection hb₀)
  have hc : ContinuousAt (fun b ↦ MulOpposite.op g₀ • preferredSection G P b₀ b) b₀ :=
    (contMDiff_const_smul (I := IB.prod IG) (n := ∞)
      (MulOpposite.op g₀)).continuous.continuousAt.comp
      (contMDiffAt_preferredSection (IB := IB) (IG := IG) (n := 0) b₀).continuousAt
  have ht : Tendsto (fun b ↦ MulOpposite.op g₀ • preferredSection G P b₀ b) (𝓝 b₀) (𝓝 x) := by
    have := hc.tendsto
    rwa [hg₀] at this
  filter_upwards [ht.eventually h,
    (trivializationAt G P b₀).open_baseSet.mem_nhds hb₀] with b hb hbV y hy
  obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq
    (x := MulOpposite.op g₀ • preferredSection G P b₀ b) (y := y)
    (by rw [ManifoldTotalSpace.proj_smul, proj_preferredSection hbV, hy])
  rw [(mem_adTensorialForms.1 ζ.property).apply_op_smul_zero, hb]
  exact (Lie.adjointContinuousLinearMap (I := IG) g⁻¹).map_zero

omit [CompactSpace B] [IB.Boundaryless] [IG.Boundaryless] in
include hκ in
/-- **Compatibility of the local forms.** On the overlap of two central charts, the sections `ζ_w`
and `ζ'_{w'}` attached to a functional by the local formula agree. For a vector `y`, compare the
frame sections `ζ_v` and `ζ'_u` with `ζ_v(x) = ζ'_u(x) = p_𝔷 y`: both are constant near `x`, so they
agree over a neighbourhood of `π x`, and a form of integral one concentrated there gives
`κ(w, v) = κ(w', u)`, that is `κ(ζ_w(x), y) = κ(ζ'_{w'}(x), y)`. -/
private theorem CentralChart.apply_eq_apply [T2Space B] {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (C C' : CentralChart G IB IG P)
    (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1))) {w w' : EG}
    (hw : ∀ (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ C.U →
        l (baseFormSMul f (C.Z v)) = integralTopForm o f.val * κ w v)
    (hw' : ∀ (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ C'.U →
        l (baseFormSMul f (C'.Z v)) = integralTopForm o f.val * κ w' v)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ C.U) (hx' : proj G P x ∈ C'.U) :
    (C.Z w : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      (C'.Z w' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  obtain ⟨g, hg⟩ := C.frame x hx
  obtain ⟨g', hg'⟩ := C'.frame x hx'
  refine sub_eq_zero.1 (hκ' _ fun y ↦ ?_)
  -- The frame vectors `v` and `u` with `ζ_v(x) = ζ'_u(x) = p_𝔷 y`.
  set yz : EG := Lie.centerProjection IG G y
  have hyz := Lie.centerProjection_apply_mem_center (I := IG) (G := G) y
  set v : EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹ yz
  set u : EG := Lie.adjointContinuousLinearMap (I := IG) g'⁻¹ yz
  have hv : (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = yz := by
    rw [hg]
    exact adjoint_centerProjection_adjoint_inv g hyz
  have hu : (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = yz := by
    rw [hg']
    exact adjoint_centerProjection_adjoint_inv g' hyz
  -- The difference `ζ_v - ζ'_u` vanishes near `x`, hence over a neighbourhood of `π x`.
  set ζ : adTensorialForms G P IB IG 0 := C.Z v - C'.Z u
  have hζval (x' : ManifoldTotalSpace G P) :
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 =
        (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 -
          (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 := by
    simpa only [evalAdTensorialForms_apply] using
      map_sub (evalAdTensorialForms IB IG x') (C.Z v) (C'.Z u)
  have hζ : ∀ᶠ x' in 𝓝 x,
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 = 0 := by
    filter_upwards [C.eventually_eq v x hx, C'.eventually_eq u x hx'] with x' h₁ h₂
    rw [hζval, h₁, h₂, hv, hu, sub_self]
  obtain ⟨O, hO, hOζ⟩ := (eventually_forall_apply_eq_zero hζ).exists_mem
  -- A form `θ` of integral one supported near `π x`, in both charts.
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o (proj G P x)
    (inter_mem hO (inter_mem (C.U.isOpen.mem_nhds hx) (C'.U.isOpen.mem_nhds hx')))
  have heq : baseFormSMul θ.val (C.Z v) = baseFormSMul θ.val (C'.Z u) :=
    adTensorialForms_ext fun x' v' ↦ by
      rw [baseFormSMul_apply, baseFormSMul_apply]
      by_cases h : proj G P x' ∈ tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) θ.val.val
      · rw [sub_eq_zero.1 ((hζval x').symm.trans (hOζ _ (hθU h).1 x' rfl))]
      · have h0 : θ.val.val (proj G P x')
            (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x' (v' i)) = 0 := by
          rw [image_eq_zero_of_notMem_tsupport h]
          -- The zero map at `π x'` is applied to images of tangent vectors at `x'`, through the
          -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
          rfl
        rw [h0, zero_smul, zero_smul]
  have h := (hw v θ.val fun b hb ↦ (hθU hb).2.1).symm.trans
    ((congrArg l heq).trans (hw' u θ.val fun b hb ↦ (hθU hb).2.2))
  rw [hθ, one_mul, one_mul] at h
  -- Through the frames, `κ(ζ_w(x), y) = κ(w, v)` and `κ(ζ'_{w'}(x), y) = κ(w', u)`.
  rw [map_sub, sub_apply, hg w, hg' w',
    apply_adjoint_centerProjection_left hκ hκs, apply_adjoint_centerProjection_left hκ hκs]
  exact sub_eq_zero.2 h

omit [FiniteDimensional ℝ EB] [CompactSpace B] [IB.Boundaryless] [IG.Boundaryless] in
/-- **Gluing.** Frame sections `ζ^i_{w_i}` of central charts covering the base, which agree on the
overlaps, glue through a subordinate partition of unity to a parallel section of `𝔷_P` equal to
`ζ^i_{w_i}` over each chart. -/
private theorem exists_mem_adCenterClosedForms_forall_apply_eq_of_compat {ι : Type*} [Finite ι]
    (C : ι → CentralChart G IB IG P) (hcover : ∀ b, ∃ i, b ∈ (C i).U)
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B))
    (w : ι → EG)
    (hcompat : ∀ i j x, proj G P x ∈ (C i).U → proj G P x ∈ (C j).U →
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C j).Z (w j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :
    ∃ ξ ∈ adCenterClosedForms G P IB IG 0, ∀ i x, proj G P x ∈ (C i).U →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  classical
  have := Fintype.ofFinite ι
  set ξ : adTensorialForms G P IB IG 0 :=
    ∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) ((C i).Z (w i))
  have hloc (i : ι) (x : ManifoldTotalSpace G P) (hx : proj G P x ∈ (C i).U) :
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
    rw [sum_baseFormSMul_ofFunction_apply]
    exact ρ.sum_smul_eq_of_forall_eq (mem_univ _) fun j h ↦
      hcompat j i x (hρ j (subset_tsupport _ h)) hx
  refine ⟨ξ, mem_adCenterClosedForms.2 ⟨?_, ?_⟩, hloc⟩
  · simp only [ξ, map_sum, adCenterProjection_baseFormSMul, CentralChart.central]
  refine SmoothBundleForm.ext fun x v ↦ ?_
  obtain ⟨i, hi⟩ := hcover (proj G P x)
  -- Near `x` the section `ξ` is `ζ^i_{w_i}`, which is closed at `x`.
  have hev : ∀ᶠ y in 𝓝 x, (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y =
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y := by
    filter_upwards [((C i).U.isOpen.preimage
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous).mem_nhds hi] with y hy
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [show v = 0 from Subsingleton.elim _ _]
    exact hloc i y hy
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq hev, (C i).mextDeriv_eq_zero (w i) hi]
  rfl

/-! ### The representation theorem -/

omit [FiniteDimensional ℝ EB] [CompactSpace B] in
include hκ in
/-- **Decomposition in central frames.** With a partition of unity `ρ_i` subordinate to central
charts, a basis `e_j` of the Lie algebra and vectors `e'_j` with `κ(e'_j, ·)` the coordinate
functionals, every tensorial form `c` with central values is
`c = Σ_i Σ_j (π^* (ρ_i κ(c, ζ^i_{e'_j}))) ζ^i_{e_j}`. -/
private theorem eq_sum_sum_baseFormSMul (hκs : ∀ u v, κ u v = κ v u) {ι : Type*} [Fintype ι]
    (C : ι → CentralChart G IB IG P) (ρ : SmoothPartitionOfUnity ι IB B)
    (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B)) {m : ℕ} (e : Basis (Fin m) ℝ EG)
    {e' : Fin m → EG} (he' : ∀ j z, κ (e' j) z = e.coord j z) {k : ℕ}
    (c : adTensorialForms G P IB IG k) (hc : adCenterProjection G P IB IG k c = c) :
    c = ∑ i, ∑ j, baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c ((C i).Z (e' j)))) ((C i).Z (e j)) := by
  refine adTensorialForms_ext fun x v ↦ ?_
  -- Evaluation at `(x, v)` is linear.
  let ev : adTensorialForms G P IB IG k →ₗ[ℝ] EG :=
    { toFun := fun η ↦ (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- The right side is `ev` applied to the sum, by definition of `ev`.
  change _ = ev _
  simp only [map_sum]
  have hval (i : ι) (j : Fin m) : ev (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c ((C i).Z (e' j)))) ((C i).Z (e j))) =
      ρ i (proj G P x) • (κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v)
        (((C i).Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
          ((C i).Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, baseFormSMul_apply, SmoothForm.coe_funSMulₗ]
    rw [smul_apply, smul_assoc]
    -- The pairing is read through `adPairing_apply_mfderiv`, whose tuple of tangent vectors is
    -- indexed by `Fin (k + 0)` rather than `Fin k`, so it is applied with `exact`, not `rw`.
    exact congrArg (fun a : ℝ ↦ ρ i (proj G P x) •
      (a • ((C i).Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0))
      ((adPairing_apply_mfderiv (k := k) (l := 0) (hκ := hκ) (η := c) (η' := (C i).Z (e' j)) x
        v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v))
  simp only [hval, ← Finset.smul_sum]
  refine (ρ.sum_smul_eq_of_forall_eq (mem_univ _) fun i h ↦ ?_).symm
  obtain ⟨g, hg⟩ := (C i).frame x (hρ i (subset_tsupport _ h))
  simp only [hg]
  refine sum_apply_smul_adjoint_centerProjection_eq hκ hκs e he' g ?_
  rw [← hc]
  exact adCenterProjection_val_apply_mem_center c x v

omit [FiniteDimensional ℝ EB] [CompactSpace B] in
/-- **The pairing with the glued section.** If a section `ξ` of `ad P` is `ζ^i_{w_i}` over every
central chart, then `κ(c, ξ) = Σ_i Σ_j κ(w_i, e_j) ρ_i κ(c, ζ^i_{e'_j})`. -/
private theorem adPairing_eq_sum_sum {ι : Type*} [Fintype ι] (C : ι → CentralChart G IB IG P)
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B)) {m : ℕ}
    (e : Basis (Fin m) ℝ EG) {e' : Basis (Fin m) ℝ EG} (he' : ∀ z j, e'.repr z j = κ z (e j))
    (w : ι → EG) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ∀ i x, proj G P x ∈ (C i).U →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
    {k : ℕ} (c : adTensorialForms G P IB IG k) :
    adPairing κ hκ c ξ = ∑ i, ∑ j, κ (w i) (e j) •
      SmoothForm.funSMulₗ (ρ i) (adPairing κ hκ c ((C i).Z (e' j))) := by
  refine SmoothBundleForm.ext fun b u ↦ ?_
  -- Lift the base point and the tangent vectors to the total space.
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  choose v hv using fun i ↦ (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv
    (by simp) x (u i)
  rw [show u = fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i) from funext fun i ↦ (hv i).symm]
  let ev : SmoothForm IB B ℝ k →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ.val (proj G P x) fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- Both sides are `ev` applied to a form, by definition of `ev`.
  change ev _ = ev _
  set y := (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v
  have hp (ζ : adTensorialForms G P IB IG 0) : ev (adPairing κ hκ c ζ) =
      κ y ((ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :=
    (adPairing_apply_mfderiv x v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v)
  have hf (i : ι) (φ : SmoothForm IB B ℝ k) :
      ev (SmoothForm.funSMulₗ (ρ i) φ) = ρ i (proj G P x) * ev φ := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.coe_funSMulₗ, smul_apply,
      smul_eq_mul]
  simp only [map_sum, map_smul, hf, hp, smul_eq_mul]
  -- Over each chart, `ξ = ζ^i_{w_i} = Σ_j κ(w_i, e_j) ζ^i_{e'_j}`.
  have hξi (i : ι) (h : ρ i (proj G P x) ≠ 0) : ∑ j, κ (w i) (e j) * κ y
      (((C i).Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) =
      κ y ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    have hZ : (C i).Z (w i) = ∑ j, κ (w i) (e j) • (C i).Z (e' j) := by
      conv_lhs => rw [← e'.sum_repr (w i)]
      rw [map_sum]
      simp only [map_smul, he']
    rw [hξ i x (hρ i (subset_tsupport _ h)), ← evalAdTensorialForms_apply, hZ, map_sum]
    simp only [map_smul, evalAdTensorialForms_apply, map_sum, smul_eq_mul]
  refine (ρ.sum_smul_eq_of_forall_eq (mem_univ _) hξi).symm.trans ?_
  simp only [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Every functional killing the exact central top forms is integration against a parallel
section of `𝔷_P`.** On a closed oriented manifold `B` of dimension `n + 1`, for a symmetric
nondegenerate invariant `κ`, every linear functional `λ` on the tensorial `(n + 1)`-forms that
vanishes on the exact central forms is, on the forms with central values, `c ↦ ∫_B κ(c, ξ)` for a
section `ξ ∈ H⁰(B; 𝔷_P)`. -/
theorem exists_mem_adCenterClosedForms_forall_apply_eq [T2Space B] {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1)))
    (hl : ∀ η ∈ adCenterExactForms G P IB IG (n + 1), l η = 0) :
    ∃ ξ ∈ adCenterClosedForms G P IB IG 0, ∀ c : adTensorialForms G P IB IG (n + 1),
      adCenterProjection G P IB IG (n + 1) c = c →
        l c = SmoothForm.integralTopFormₗ o (adPairing κ hκ c ξ) := by
  classical
  -- Finitely many central charts cover the base; a subordinate partition of unity.
  have hC (b : B) : ∃ C : CentralChart G IB IG P, b ∈ C.U :=
    (exists_centralChart b univ_mem).imp fun _ h ↦ h.1
  choose C hbC using hC
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b ↦ ((C b).U : Set B))
    (fun b ↦ (C b).U.isOpen) (fun b _ ↦ mem_iUnion.2 ⟨b, hbC b⟩)
  have hcover (b : B) : ∃ i : t, b ∈ (C i).U := by
    obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact ⟨⟨i, hi⟩, hbi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := IB) isClosed_univ
    (fun i : t ↦ ((C i).U : Set B)) (fun i ↦ (C i).U.isOpen)
    (fun b _ ↦ mem_iUnion.2 (hcover b))
  -- The local forms of `l`, and the parallel section they glue to.
  choose w hw using fun i : t ↦ (C i).exists_forall_apply_baseFormSMul_eq o hκ' l hl
  obtain ⟨ξ, hξ, hξU⟩ := exists_mem_adCenterClosedForms_forall_apply_eq_of_compat
    (fun i : t ↦ C i) hcover ρ hρ w
    fun i j x hi hj ↦ (C i).apply_eq_apply hκ o hκs hκ' (C j) l (hw i) (hw j) hi hj
  refine ⟨ξ, hξ, fun c hc ↦ ?_⟩
  -- Decompose `c` in the central frames, with a basis `e` and its `κ`-dual vectors `e'`.
  let e := Module.finBasis ℝ EG
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  let e' := κ.toBilinForm.dualBasis hN e
  have he' (j : Fin (finrank ℝ EG)) (z : EG) : κ (e' j) z = e.coord j z := by
    have h : κ.toBilinForm (e' j) = e.coord j := e.ext fun k ↦ by
      rw [LinearMap.BilinForm.apply_dualBasis_left, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    exact LinearMap.congr_fun h z
  have hdec := eq_sum_sum_baseFormSMul hκ hκs (fun i : t ↦ C i) ρ hρ e he' c hc
  have hpair := adPairing_eq_sum_sum hκ (fun i : t ↦ C i) ρ hρ e
    (fun z j ↦ LinearMap.BilinForm.dualBasis_repr_apply hN e z j) w hξU c
  calc l c
      = ∑ i : t, ∑ j, l (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)))) ((C i).Z (e j))) := by
        conv_lhs => rw [hdec]
        simp only [map_sum]
    _ = ∑ i : t, ∑ j, integralTopForm o (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)))).val *
            κ (w i) (e j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          hw i (e j) _ ((SmoothForm.tsupport_funSMulₗ_subset_left _ _).trans (hρ i))
    _ = SmoothForm.integralTopFormₗ o (adPairing κ hκ c ξ) := by
        rw [hpair]
        simp only [map_sum, map_smul, SmoothForm.integralTopFormₗ_apply, smul_eq_mul, mul_comm, e']

/-- **Top-degree duality for the central local system.** On a closed oriented manifold `B` of
dimension `n + 1`, for a symmetric nondegenerate invariant `κ`, a tensorial `(n + 1)`-form `η` with
central values is an exact central form, `η = d^𝔷 a` for a central `n`-form `a`, exactly when
`∫_B κ(η, ξ) = 0` for every parallel section `ξ ∈ H⁰(B; 𝔷_P)`. -/
theorem mem_adCenterExactForms_iff_forall_integralTopFormₗ_adPairing_eq_zero [T2Space B]
    {n : ℕ} (o : Manifold.Orientation IB B (Fin (n + 1))) (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) {η : adTensorialForms G P IB IG (n + 1)}
    (hη : adCenterProjection G P IB IG (n + 1) η = η) :
    η ∈ adCenterExactForms G P IB IG (n + 1) ↔
      ∀ ξ ∈ adCenterClosedForms G P IB IG 0,
        SmoothForm.integralTopFormₗ o (adPairing κ hκ η ξ) = 0 := by
  refine ⟨fun h ξ hξ ↦ integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o h hξ,
    fun h ↦ ?_⟩
  -- Otherwise a functional killing the exact central forms does not kill `η`.
  by_contra hη'
  obtain ⟨l, hlη, hl⟩ := Submodule.exists_le_ker_of_notMem hη'
  obtain ⟨ξ, hξ, hlξ⟩ := exists_mem_adCenterClosedForms_forall_apply_eq hκ o hκs hκ' l
    fun η' hη' ↦ hl hη'
  exact hlη ((hlξ η hη).trans (h ξ hξ))

end TauCeti.PrincipalBundle

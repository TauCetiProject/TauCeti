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
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.LocalFrame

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
`𝔷_P` that are locally constant in place of parallel frames. The steps that do not depend on how
the frames are obtained are shared with it
(`TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.LocalFrame`).

* **Central charts.** Every point has arbitrarily small neighbourhoods `U` diffeomorphic to the
  model space, with a frame `v ↦ ζ_v` of `𝔷_P` over `U`: over each point `x` above `U`,
  `ζ_v(x) = Ad(g) (p_𝔷 v)` for some `g ∈ K`. It is read off a local section `s` of `P`, as the
  central parts of the sections with `ζ_v(s b · g) = Ad(g⁻¹) v`. The identity component of `K`
  acts trivially on the centre and `K` has finitely many components, so the adjoint orbit of a
  central vector is finite, and `ζ_v` is locally constant over `U`, hence closed there.
* **Local exactness.** For a real top form `f` supported in `U`, `d((π^* b) ζ_v) = (π^* db) ζ_v`
  when `b` is supported in `U` (`TauCeti.PrincipalBundle.mextDerivₗ_coe_baseFormSMul`), so
  `(π^* f) ζ_v` is exact central as soon as `∫_B f = 0`. So `λ((π^* f) ζ_v) = (∫_B f) κ(w, v)` for
  a vector `w` depending only on the chart.
* **Gluing.** On the overlap of two charts the sections `ζ_w` and `ζ'_{w'}` that these vectors
  define agree: a difference of locally constant sections vanishing at a point vanishes on the
  fibres over a neighbourhood of its base point, which a bump form concentrated there compares
  through `λ`. A partition of unity glues them into one parallel section `ξ` of `𝔷_P`.
* **Representation.** In a chart every central form is a combination `Σ_j (π^* f_j) ζ_{e_j}` over
  a basis `e_j`, so `λ(c) = ∫_B κ(c, ξ)` follows from the local formula.

## Main results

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
    refine (hκs _ _).trans
      ((Lie.apply_adjointContinuousLinearMap_centerProjection_left hκ hκs g (e' j) y).trans ?_)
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
  exact key.trans
    (Lie.adjointContinuousLinearMap_centerProjection_adjointContinuousLinearMap_inv g hy)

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
    exact Lie.adjointContinuousLinearMap_centerProjection_adjointContinuousLinearMap_inv g hyz
  have hu : (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = yz := by
    rw [hg']
    exact Lie.adjointContinuousLinearMap_centerProjection_adjointContinuousLinearMap_inv g' hyz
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
  -- So the local formulas give `κ(w, v) = κ(w', u)`.
  have h := eq_of_forall_apply_baseFormSMul_eq o l C.U.isOpen C'.U.isOpen (hw v) (hw' u) hx hx'
    ((eventually_forall_apply_eq_zero hζ).mono fun b hb y hy ↦
      sub_eq_zero.1 ((hζval y).symm.trans (hb y hy)))
  -- Through the frames, `κ(ζ_w(x), y) = κ(w, v)` and `κ(ζ'_{w'}(x), y) = κ(w', u)`.
  rw [map_sub, sub_apply, hg w, hg' w']
  -- `refine` rather than `rw`: the lemma reads `κ` as a form on `GroupLieAlgebra IG G` and the
  -- goal as a form on `EG`, which agree only up to unfolding.
  refine (congrArg₂ (· - ·)
    (Lie.apply_adjointContinuousLinearMap_centerProjection_left hκ hκs g w y)
    (Lie.apply_adjointContinuousLinearMap_centerProjection_left hκ hκs g' w' y)).trans ?_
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
  have := Fintype.ofFinite ι
  -- Near every point over a chart, the glued section `Σ_i ρ_i ζ^i_{w_i}` is the frame section.
  have hev {i : ι} {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ (C i).U) :=
    eventually_sum_baseFormSMul_ofFunction_val_eq ρ hρ (fun i ↦ (C i).Z (w i)) hcompat
      (C i).U.isOpen hx
  refine ⟨_, mem_adCenterClosedForms.2 ⟨?_, ?_⟩,
    fun i x hx ↦ DFunLike.congr_fun (hev hx).self_of_nhds 0⟩
  · simp only [map_sum, adCenterProjection_baseFormSMul, CentralChart.central]
  refine SmoothBundleForm.ext fun x v ↦ ?_
  obtain ⟨i, hi⟩ := hcover (proj G P x)
  -- Near `x` the glued section is `ζ^i_{w_i}`, which is closed at `x`.
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq (hev hi),
    (C i).mextDeriv_eq_zero (w i) hi, SmoothBundleForm.val_zero_apply, zero_apply]

/-! ### The representation theorem -/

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
  choose w hw using fun i : t ↦ exists_forall_apply_baseFormSMul_eq o hκ' (C i).U.isOpen
    ⟨i, hbC i⟩ (C i).Z l fun v f hfU h0 ↦
      hl _ ((C i).baseFormSMul_mem_adCenterExactForms o v hfU h0)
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
  have hdec := eq_sum_sum_baseFormSMul hκ ρ hρ (fun i : t ↦ (C i).Z) e e' c fun i x hx v ↦ by
    obtain ⟨g, hg⟩ := (C i).frame x hx
    simp only [hg]
    exact sum_apply_smul_adjoint_centerProjection_eq hκ hκs e he' g
      (adCenterProjection_eq_self_iff.1 hc x v)
  have hpair := adPairing_eq_sum_sum hκ ρ hρ (fun i : t ↦ (C i).Z) e
    (fun z j ↦ LinearMap.BilinForm.dualBasis_repr_apply hN e z j) w hξU c
  calc l c
      = ∑ i : t, ∑ j, l (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)))) ((C i).Z (e j))) := by
        conv_lhs => rw [hdec]
        simp only [map_sum]
    _ = ∑ i : t, ∑ j, integralTopForm o (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)))).val * κ (w i) (e j) :=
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

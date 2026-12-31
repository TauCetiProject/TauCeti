/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Integration
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.Integration.Localization
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.LocalFrame
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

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
(`TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_forall_apply_eq`), with local frames of
`𝔷_P` that are locally constant in place of parallel frames. The steps that do not depend on how
the frames are obtained are shared with it
(`TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.LocalFrame`).

* **Central charts.** Every point has arbitrarily small neighbourhoods `U` diffeomorphic to the
  model space, with a frame `v ↦ ζ_v` of `𝔷_P` over `U`: over each point `x` above `U`,
  `ζ_v(x) = Ad(g) (p_𝔷 v)` for some `g ∈ K`. It is read off a local section `s` of `P`, as the
  central parts of the sections with `ζ_v(s b · g) = Ad(g⁻¹) v`. The identity component of `K`
  acts trivially on the centre, so `ζ_v` is locally constant over `U`
  (`TauCeti.PrincipalBundle.eventually_apply_eq_of_apply_op_smul_preferredSection`), hence closed
  there.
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
* `TauCeti.PrincipalBundle.mem_adCenterClosedForms_of_finrank_le`: a tensorial form with central
  values, of degree at least the dimension of the base, is a closed central form.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality in top degree, and cohomology with values in a flat bundle).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, (1.2.3) (the central
  part of the curvature and the pairing of `H²` with `H⁰`).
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
`ζ_v(s b · g) = Ad(g⁻¹) (p_𝔷 v)`, which are locally constant as `p_𝔷 v` is central. -/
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
    obtain ⟨g, hg⟩ :=
      ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G (proj_preferredSection (hU₀V hx))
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
  -- The central vector `p_𝔷 v` has a locally constant frame section.
  refine eventually_apply_eq_of_apply_op_smul_preferredSection (EG := EG) b₀ hU₀ hU₀V
    (Lie.centerProjection_apply_mem_center (I := IG) (G := G) v) (fun b hb g ↦ ?_) (hWU hx).1
  rw [LinearMap.comp_apply, adCenterProjection_val_apply, hZ₀ v b hb g]
  exact Lie.centerProjection_adjointContinuousLinearMap (I := IG) g⁻¹ v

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

/-- **Finitely many central charts cover a compact base**, with a subordinate smooth partition of
unity. -/
private theorem exists_centralChart_cover [T2Space B] :
    ∃ (t : Finset B) (C : t → CentralChart G IB IG P) (ρ : SmoothPartitionOfUnity t IB B),
      (∀ i, ((C i).U : Set B).Nonempty) ∧ (∀ b, ∃ i, b ∈ (C i).U) ∧
        ρ.IsSubordinate fun i ↦ ((C i).U : Set B) := by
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
  exact ⟨t, fun i ↦ C i, ρ, fun i ↦ ⟨i, hbC i⟩, hcover, hρ⟩

omit [FiniteDimensional ℝ EB] [PrincipalBundle G P] [CompactSpace B] [IB.Boundaryless]
  [IG.Boundaryless] in
include hκ in
/-- **Expansion of a central form in a central frame.** Over a central chart, a tensorial form `c`
with central values is `c = Σ_j κ(c, ζ_{e'_j}) ζ_{e_j}`, for a basis `e_j` of the Lie algebra with
`κ`-dual basis `e'_j`. -/
private theorem CentralChart.sum_apply_smul_eq (C : CentralChart G IB IG P)
    (hκs : ∀ u v, κ u v = κ v u) (hN : κ.toBilinForm.Nondegenerate) {m : Type*} [Fintype m]
    [DecidableEq m] (e : Basis m ℝ EG) {k : ℕ} {c : adTensorialForms G P IB IG k}
    (hc : adCenterProjection G P IB IG k c = c) {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ C.U) (v : Fin k → TangentSpace (IB.prod IG) x) :
    ∑ j, κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v)
        ((C.Z (κ.toBilinForm.dualBasis hN e j) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
      (C.Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v := by
  obtain ⟨g, hg⟩ := C.frame x hx
  simp only [hg]
  exact Lie.sum_apply_adjointContinuousLinearMap_centerProjection_dualBasis_smul_eq hκ hκs hN _ g
    (adCenterProjection_eq_self_iff.1 hc x v)

omit [CompactSpace B] in
/-- **Central top forms are closed.** If the dimension of the base `B` is at most `k`, then every
tensorial `k`-form `η` with central values is a closed central form. -/
theorem mem_adCenterClosedForms_of_finrank_le [T2Space B] {k : ℕ} (hB : finrank ℝ EB ≤ k)
    {η : adTensorialForms G P IB IG k} (hη : adCenterProjection G P IB IG k η = η) :
    η ∈ adCenterClosedForms G P IB IG k := by
  obtain ⟨κ, hκs, -, hκ', hκ⟩ :=
    Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant (I := IG) (G := G)
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  refine mem_adCenterClosedForms.2 ⟨hη, SmoothBundleForm.ext fun x v ↦ ?_⟩
  -- A central chart `C` at the base point of `x`, and a cutoff `ρ` in it, equal to `1` near there.
  obtain ⟨C, hxC, -⟩ :=
    exists_centralChart (G := G) (P := P) (IB := IB) (IG := IG) (proj G P x) univ_mem
  obtain ⟨ρ, hρ1, hρC⟩ : ∃ ρ : C^∞⟮IB, B; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ b in 𝓝 (proj G P x), ρ b = 1) ∧ tsupport ρ ⊆ C.U := by
    obtain ⟨ρ, hρ, hρ1, -, hρC, -⟩ :=
      isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset IB C.U.isOpen
        (singleton_subset_iff.2 hxC)
    exact ⟨⟨ρ, hρ⟩, by rwa [nhdsSet_singleton] at hρ1, hρC⟩
  -- Near `x`, `η` is a sum of products `(π^* f) ζ` of real `k`-forms `f` on the base, which are
  -- closed by degree, with locally constant sections `ζ` of `𝔷_P`.
  set e := finBasis ℝ EG
  set η' : adTensorialForms G P IB IG k := ∑ j, baseFormSMul (SmoothForm.funSMulₗ ρ
    (adPairing κ hκ η (C.Z (κ.toBilinForm.dualBasis hN e j)))) (C.Z (e j))
  have hη' : mextDerivₗ (IB.prod IG) k
      (η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) = 0 := by
    simp only [η', Submodule.coe_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mextDerivₗ_coe_baseFormSMul _ _ fun y hy ↦ C.mextDeriv_eq_zero _
        (hρC (SmoothForm.tsupport_funSMulₗ_subset_left _ _ hy)),
      LinearMap.mem_ker.1 (mem_ker_mextDerivₗ_of_finrank_le hB _), ← baseFormSMulₗ_apply,
      map_zero, LinearMap.zero_apply, Submodule.coe_zero]
  have hηη' : ∀ᶠ y in 𝓝 x, (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val y =
      (η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val y := by
    have hπ := (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous.continuousAt (x := x)
    filter_upwards [hπ.eventually hρ1] with y hy
    refine ContinuousAlternatingMap.ext fun w ↦ ?_
    refine Eq.symm ((sum_baseFormSMul_funSMulₗ_adPairing_apply hκ ρ C.Z e _ η y w
      fun h ↦ C.sum_apply_smul_eq hκ hκs hN e hη (hρC (subset_tsupport _ h)) w).trans ?_)
    exact (congrArg (· • _) hy).trans (one_smul ℝ _)
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq hηη', ← mextDerivₗ_apply, hη']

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
overlaps, glue through a subordinate partition of unity to a parallel section `Σ_i ρ_i ζ^i_{w_i}`
of `𝔷_P`. -/
private theorem sum_baseFormSMul_mem_adCenterClosedForms {ι : Type*} [Fintype ι]
    (C : ι → CentralChart G IB IG P) (hcover : ∀ b, ∃ i, b ∈ (C i).U)
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B))
    (w : ι → EG)
    (hcompat : ∀ i j x, proj G P x ∈ (C i).U → proj G P x ∈ (C j).U →
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C j).Z (w j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :
    ∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) ((C i).Z (w i)) ∈
      adCenterClosedForms G P IB IG 0 := by
  refine mem_adCenterClosedForms.2 ⟨?_, ?_⟩
  · simp only [map_sum, adCenterProjection_baseFormSMul, CentralChart.central]
  refine SmoothBundleForm.ext fun x v ↦ ?_
  obtain ⟨i, hi⟩ := hcover (proj G P x)
  -- Near `x` the glued section is `ζ^i_{w_i}`, which is closed at `x`.
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq
      (eventually_sum_baseFormSMul_ofFunction_val_eq ρ hρ (fun i ↦ (C i).Z (w i)) hcompat
        (C i).U.isOpen hi),
    (C i).mextDeriv_eq_zero (w i) hi, SmoothBundleForm.val_zero_apply, zero_apply]

/-- **The local form of a functional as an integral.** Over a central chart, a functional with
`λ((π^* f) ζ_v) = (∫_B f) κ(w, v)` is `λ((π^* f) ζ_v) = ∫_B κ((π^* f) ζ_v, ζ_w)`: the frame sections
of `v` and of its central part `p_𝔷 v` agree over the chart, and
`κ(ζ_v, ζ_w) = κ(p_𝔷 v, p_𝔷 w) = κ(w, p_𝔷 v)` there. -/
private theorem CentralChart.apply_eq_integralTopFormₗ {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) (hκs : ∀ u v, κ u v = κ v u)
    (C : CentralChart G IB IG P) (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1))) {w : EG}
    (hw : ∀ (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ C.U →
        l (baseFormSMul f (C.Z v)) = integralTopForm o f.val * κ w v)
    (v : EG) {f : SmoothForm IB B ℝ (n + 1)}
    (hf : tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ C.U) :
    l (baseFormSMul f (C.Z v)) =
      SmoothForm.integralTopFormₗ o (adPairing κ hκ (baseFormSMul f (C.Z v)) (C.Z w)) := by
  have hZ (u : EG) (x : ManifoldTotalSpace G P) (hx : proj G P x ∈ C.U) :
      (C.Z (Lie.centerProjection IG G u) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      (C.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
    obtain ⟨g, hg⟩ := C.frame x hx
    exact (hg _).trans ((congrArg (Lie.adjointContinuousLinearMap (I := IG) g)
      (Lie.centerProjection_centerProjection u)).trans (hg u).symm)
  set v' : EG := Lie.centerProjection IG G v
  have hv : baseFormSMul f (C.Z v) = baseFormSMul f (C.Z v') :=
    baseFormSMul_congr_right f fun x hx ↦ (hZ v x (hf hx)).symm
  rw [hv, hw _ f hf,
    adPairing_baseFormSMul_left_eq_smul (hκ := hκ) f _ _ (a := κ w v') fun x hx ↦ ?_, map_smul,
    SmoothForm.integralTopFormₗ_apply, smul_eq_mul, mul_comm]
  obtain ⟨g, hg⟩ := C.frame x (hf hx)
  rw [hZ v x (hf hx), hg, hg]
  refine (hκ g _ _).trans ((hκs _ _).trans ?_)
  exact Lie.apply_centerProjection_left_of_mem_center hκ w
    (Lie.centerProjection_apply_mem_center v)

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
  obtain ⟨t, C, ρ, hne, hcover, hρ⟩ :=
    exists_centralChart_cover (G := G) (P := P) (IB := IB) (IG := IG)
  -- The local forms of `l`, and the parallel section they glue to.
  choose w hw using fun i : t ↦ exists_forall_apply_baseFormSMul_eq o hκ' (C i).U.isOpen
    (hne i) (C i).Z l fun v f hfU h0 ↦
      hl _ ((C i).baseFormSMul_mem_adCenterExactForms o v hfU h0)
  refine ⟨_, sum_baseFormSMul_mem_adCenterClosedForms C hcover ρ hρ w
    fun i j x hi hj ↦ (C i).apply_eq_apply hκ o hκs hκ' (C j) l (hw i) (hw j) hi hj,
    fun c hc ↦ ?_⟩
  -- Over each chart `c` expands in the central frame, with a basis and its `κ`-dual basis.
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  set e := Module.finBasis ℝ EG
  refine apply_eq_integralTopFormₗ_adPairing hκ o ρ hρ (fun i : t ↦ (C i).Z) e
    (κ.toBilinForm.dualBasis hN e) _ l
    (fun i v f hf ↦ CentralChart.apply_eq_integralTopFormₗ hκ o hκs (C i) l (hw i) v hf) c
    fun i x hx v ↦ (C i).sum_apply_smul_eq hκ hκs hN e hc hx v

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

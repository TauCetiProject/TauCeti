/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Frame
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.Integration.Localization
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective

/-!
# Duality `H²_A ≃ (H⁰_A)*` for a flat connection over a closed surface

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
nondegenerate bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a
flat connection form. The second cohomology `H²_A(Σ; ad P) = Ω²(Σ; ad P) / im d_A` of the
deformation complex (`TauCeti.PrincipalBundle.adCohomologyTwo`) pairs with the parallel sections
`H⁰_A(Σ; ad P) = ker d_A` by `([c], ξ) ↦ ∫_Σ κ(c, ξ)`
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing`). This file proves that the pairing is
perfect, with no hypothesis on the structure group
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective_of_gaugeCurvature_eq_zero`).
This is twisted Poincaré duality in top degree for the flat local system `ad P`; for a commutative
structure group it is
`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective_of_isMulCommutative`.

Surjectivity holds for every connection (`adCohomologyTwo.poincarePairing_surjective`). Injectivity
follows from a representation theorem: **every linear functional `λ` on `H²_A` is integration
against a parallel section**, `λ [c] = ∫_Σ κ(c, ξ)` for some `ξ ∈ H⁰_A`
(`TauCeti.PrincipalBundle.adCohomologyTwo.exists_mem_ker_forall_apply_mk_eq`). So a class pairing
to zero with every parallel section is killed by every functional, and is zero. The proof uses the
local parallel frames of `ad P` (`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame`),
and reduces to real forms through them:

* **Parallel charts.** Every point has arbitrarily small open neighbourhoods `U` diffeomorphic to
  the plane, with a frame `v ↦ ζ_v` of `ad P` parallel over `U`.
* **Local exactness.** For a real two-form `f` supported in such a `U`, `d_A ((π^* b) ζ_v)` is
  `(π^* db) ζ_v` when `b` is supported in `U`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_baseFormSMul`), so `(π^* f) ζ_v`
  is exact as soon as `f = db` for a one-form `b` supported in `U`, that is, as soon as
  `∫_Σ f = 0` (`TauCeti.exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero`). So
  `λ [(π^* f) ζ_v] = (∫_Σ f) κ(w, v)` for a vector `w` of the Lie algebra depending only on the
  chart (`adCohomologyTwo.exists_forall_apply_mk_baseFormSMul_eq`).
* **Gluing.** On the overlap of two charts the parallel sections `ζ_w` and `ζ'_{w'}` that these
  vectors define agree: both are parallel, so it suffices to compare them at one point, which a bump
  form concentrated near that point does through `λ`. A partition of unity glues them into one
  parallel section `ξ`.
* **Representation.** In a chart every tensorial two-form is a combination `Σ_k (π^* f_k) ζ_{e_k}`
  over a basis `e_k`, so `λ [c] = ∫_Σ κ(c, ξ)` follows from the local formula.

## Main results

All in the namespace `TauCeti.PrincipalBundle.adCohomologyTwo`.

* `exists_mem_ker_forall_apply_mk_eq`: every functional on `H²_A` is integration against a
  parallel section.
* `poincarePairing_injective_of_gaugeCurvature_eq_zero`: for a flat connection the pairing
  `H²_A → (H⁰_A)*` is injective.
* `poincarePairing_bijective_of_gaugeCurvature_eq_zero`,
  `poincarePairingEquivOfGaugeCurvatureEqZero`: over a closed connected oriented surface it is a
  linear isomorphism.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the duality
  `H²_A ≅ (H⁰_A)*` of the deformation complex of a flat connection).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality in top degree, and cohomology with values in a flat bundle).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [PrincipalBundle G P] [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB]
  [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG] in
/-- Two tensorial forms with the same values are equal. -/
private theorem adTensorialForms_ext {k : ℕ} {η η' : adTensorialForms G P IB IG k}
    (h : ∀ x v, (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v =
      (η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v) : η = η' :=
  Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext (h x)))

/-- A **parallel chart** of a connection form `A`: an open set `U` of the base diffeomorphic to
the model space, with a frame `v ↦ ζ_v` of the adjoint bundle whose sections are parallel at every
point over `U`. -/
private structure ParallelChart (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (β : EG →L[ℝ] EG →L[ℝ] EG) where
  /-- The open set of the base. -/
  U : TopologicalSpace.Opens B
  /-- A diffeomorphism from the model space onto `U`. -/
  Φ : EB ≃ₘ⟮𝓘(ℝ, EB), IB⟯ U
  /-- The frame of the adjoint bundle. -/
  Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0
  frame : ∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
    (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      Lie.adjointContinuousLinearMap (I := IG) g v
  parallel : ∀ v x, proj G P x ∈ U →
    (gaugeCovariantDeriv β A (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
      x = 0


omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG] in
/-- A symmetric form `κ` with trivial left radical is nondegenerate. -/
private theorem toBilinForm_nondegenerate (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) : κ.toBilinForm.Nondegenerate :=
  ⟨fun u hu ↦ hκ' u hu, fun u hu ↦ hκ' u fun z ↦ (hκs u z).trans (hu z)⟩

/-! ### Parallel charts -/

omit [CompactSpace B] in
include hβ in
/-- **Parallel charts exist.** For a flat connection form, every point has parallel charts inside
any of its neighbourhoods. -/
private theorem exists_parallelChart (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    (b : B) {N : Set B} (hN : N ∈ 𝓝 b) :
    ∃ C : ParallelChart A β, b ∈ C.U ∧ (C.U : Set B) ⊆ N := by
  obtain ⟨U, hU, hbU, hUN, Z, hframe, hpar⟩ := hA.exists_parallelFrame hβ hF b hN
  obtain ⟨W, hbW, hWU, ⟨Ψ⟩⟩ := exists_opens_subset_diffeomorph_euclideanSpace (n := ⊤)
    (BoundarylessManifold.isInteriorPoint (I := IB) (x := b)) (hU.mem_nhds hbU)
  exact ⟨⟨W, (toEuclidean (E := EB)).toDiffeomorph.trans Ψ.symm, Z,
    fun x hx ↦ hframe x (hWU hx), fun v x hx ↦ hpar v x (hWU hx)⟩, hbW, hWU.trans hUN⟩

omit [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG] in
/-- The product with a form on the base is linear in the form. -/
private theorem baseFormSMul_sub_smul (f θ : SmoothForm IB B ℝ 2) (c : ℝ)
    (ζ : adTensorialForms G P IB IG 0) :
    baseFormSMul (f - c • θ) ζ = baseFormSMul f ζ - c • baseFormSMul θ ζ :=
  adTensorialForms_ext fun x v ↦ by
    simp only [baseFormSMul_apply, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply,
      Pi.smul_apply, sub_apply, smul_apply, sub_smul, smul_assoc]

omit [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG] in
/-- The product with a form on the base is linear in the section. -/
private theorem baseFormSMul_add_right (f : SmoothForm IB B ℝ 2)
    (ζ ζ' : adTensorialForms G P IB IG 0) :
    baseFormSMul f (ζ + ζ') = baseFormSMul f ζ + baseFormSMul f ζ' :=
  adTensorialForms_ext fun x v ↦ by
    simp only [baseFormSMul_apply, Submodule.coe_add, Pi.add_apply, add_apply, smul_add]

omit [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG] in
/-- The product with a form on the base is linear in the section. -/
private theorem baseFormSMul_smul_right (f : SmoothForm IB B ℝ 2) (c : ℝ)
    (ζ : adTensorialForms G P IB IG 0) :
    baseFormSMul f (c • ζ) = c • baseFormSMul f ζ :=
  adTensorialForms_ext fun x v ↦ by
    simp only [baseFormSMul_apply, Submodule.coe_smul, Pi.smul_apply, smul_apply, smul_comm c]

namespace ParallelChart

/-- **Local exactness.** Over a parallel chart of a connection form `A`, the product `(π^* f) ζ_v`
of a real two-form `f` supported in the chart with a frame section is `d_A`-exact as soon as the
integral of `f` vanishes. -/
private theorem baseFormSMul_mem_range (hA : IsConnectionForm A) (C : ParallelChart A β) (v : EG)
    {f : SmoothForm IB B ℝ 2} (hfU : tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U)
    (h0 : integralTopForm o f.val = 0) :
    baseFormSMul f (C.Z v) ∈ LinearMap.range (adCovariantExtDeriv hβ hA) := by
  obtain ⟨b, -, hbU, hdb⟩ := exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero
    (k := 1) o C.Φ (isClosed_tsupport _).isCompact hfU h0
  refine ⟨baseFormSMul b (C.Z v), ?_⟩
  rw [hA.adCovariantExtDeriv_baseFormSMul hβ b (C.Z v) fun x hx ↦ C.parallel v x (hbU hx)]
  exact congrArg (baseFormSMul · (C.Z v)) (Subtype.ext (by rw [mextDerivₗ_apply, hdb]))

/-- **The local form of a functional on `H²_A`.** Over a parallel chart, a linear functional `λ` on
`H²_A` sends the class of `(π^* f) ζ_v`, for a real two-form `f` supported in the chart, to
`(∫ f) κ(w, v)`, for a vector `w` of the Lie algebra depending only on `λ` and the chart. -/
private theorem exists_forall_apply_mk_baseFormSMul_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) (C : ParallelChart A β) (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) :
    ∃ w : EG, ∀ (v : EG) (f : SmoothForm IB B ℝ 2),
      tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U →
        l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C.Z v))) =
          integralTopForm o f.val * κ w v := by
  -- A form `θ` of integral one supported in the chart.
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o (C.Φ 0)
    (C.U.isOpen.mem_nhds (C.Φ 0).property)
  set θ' : SmoothForm IB B ℝ 2 := θ.val
  -- The functional `v ↦ λ [(π^* θ) ζ_v]` is `κ(w, ·)` for some `w`.
  let φ : Module.Dual ℝ EG :=
    { toFun := fun v ↦ l (adCohomologyTwo.mk hβ hA (baseFormSMul θ' (C.Z v)))
      map_add' := fun v v' ↦ by rw [map_add, baseFormSMul_add_right, map_add, map_add]
      map_smul' := fun c v ↦ by
        rw [map_smul, baseFormSMul_smul_right, map_smul, map_smul]
        rfl }
  set w := (κ.toBilinForm.toDual (toBilinForm_nondegenerate hκs hκ')).symm φ
  have hw (v : EG) : κ w v = φ v :=
    (ContinuousLinearMap.toBilinForm_apply κ w v).symm.trans
      (LinearMap.BilinForm.apply_toDual_symm_apply (B := κ.toBilinForm) φ v)
  refine ⟨w, fun v f hfU ↦ ?_⟩
  -- The form `f - (∫ f) θ` has integral zero, so its product with `ζ_v` is exact.
  have hex := baseFormSMul_mem_range o hβ hA C v (f := f - integralTopForm o f.val • θ')
    (by
      rw [Submodule.coe_sub, Submodule.coe_smul]
      exact (tsupport_sub _ _).trans (union_subset hfU
        ((RoughForm.tsupport_smul_subset _ _).trans hθU))) (by
      rw [← SmoothForm.integralTopFormₗ_apply, map_sub, map_smul, SmoothForm.integralTopFormₗ_apply,
        SmoothForm.integralTopFormₗ_apply, hθ, smul_eq_mul, mul_one, sub_self])
  obtain ⟨b, hb⟩ := hex
  have hmk := (adCohomologyTwo.mk_eq_zero_iff hβ hA _).2 ⟨b, hb⟩
  rw [baseFormSMul_sub_smul, map_sub, map_smul, sub_eq_zero] at hmk
  rw [hmk, map_smul, hw, smul_eq_mul]
  rfl

omit [CompactSpace B] in
include hκ in
/-- **Compatibility of the local forms.** On the overlap of two parallel charts of a flat
connection, the sections `ζ_w` and `ζ'_{w'}` attached to a functional on `H²_A` by the local
formula agree. Comparing `ζ_v` with `ζ'_u` for `ζ_v(x) = ζ'_u(x)`, which agree near `x` as both are
parallel, through a form of integral one concentrated near `x` gives `κ(w, v) = κ(w', u)`. -/
private theorem apply_eq_apply (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) (C C' : ParallelChart A β)
    (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) {w w' : EG}
    (hw : ∀ (v : EG) (f : SmoothForm IB B ℝ 2), tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U →
      l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C.Z v))) = integralTopForm o f.val * κ w v)
    (hw' : ∀ (v : EG) (f : SmoothForm IB B ℝ 2),
      tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C'.U →
        l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C'.Z v))) =
          integralTopForm o f.val * κ w' v)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ C.U) (hx' : proj G P x ∈ C'.U) :
    (C.Z w : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      (C'.Z w' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  obtain ⟨g, hg⟩ := C.frame x hx
  obtain ⟨g', hg'⟩ := C'.frame x hx'
  refine sub_eq_zero.1 (hκ' _ fun y ↦ ?_)
  -- The frame vectors `v` and `u` with `ζ_v(x) = ζ'_u(x) = y`.
  set v : EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹ y
  set u : EG := Lie.adjointContinuousLinearMap (I := IG) g'⁻¹ y
  have hv : (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = y := by
    rw [hg]
    exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g y
  have hu : (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = y := by
    rw [hg']
    exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g' y
  -- The difference `ζ_v - ζ'_u` is parallel over the overlap and vanishes at `x`, hence near it.
  set ζ : adTensorialForms G P IB IG 0 := C.Z v - C'.Z u
  have hζval (x' : ManifoldTotalSpace G P) :
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 =
        (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 -
          (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 :=
    rfl
  have hζd (x' : ManifoldTotalSpace G P) (hx' : proj G P x' ∈ C.U ⊓ C'.U) :
      (gaugeCovariantDeriv β A (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
        x' = 0 := by
    rw [Submodule.coe_sub, map_sub, Submodule.coe_sub, Pi.sub_apply, C.parallel v x' hx'.1,
      C'.parallel u x' hx'.2, sub_self]
  obtain ⟨O, hO, hOζ⟩ := (hA.eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hβ hF
    (mem_adTensorialForms.1 ζ.property) (C.U ⊓ C'.U).isOpen hζd ⟨hx, hx'⟩
    (by rw [hζval, hv, hu, sub_self])).exists_mem
  -- A form `θ` of integral one supported near `π x`, in both charts.
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o (proj G P x)
    (inter_mem hO (inter_mem (C.U.isOpen.mem_nhds hx) (C'.U.isOpen.mem_nhds hx')))
  have heq : baseFormSMul θ.val (C.Z v) = baseFormSMul θ.val (C'.Z u) :=
    adTensorialForms_ext fun x' v' ↦ by
      rw [baseFormSMul_apply, baseFormSMul_apply]
      by_cases h : proj G P x' ∈ tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) θ.val.val
      · rw [sub_eq_zero.1 ((hζval x').symm.trans (hOζ _ (hθU h).1 x' rfl))]
      · have h0 : θ.val.val (proj G P x')
            (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x' (v' i)) = 0 := by
          rw [image_eq_zero_of_notMem_tsupport h]
          rfl
        rw [h0, zero_smul, zero_smul]
  have h := (hw v θ.val fun b hb ↦ (hθU hb).2.1).symm.trans
    ((congrArg (fun η ↦ l (adCohomologyTwo.mk hβ hA η)) heq).trans
      (hw' u θ.val fun b hb ↦ (hθU hb).2.2))
  rw [hθ, one_mul, one_mul] at h
  -- Through the frames, `κ(ζ_w(x), y) = κ(w, v)` and `κ(ζ'_{w'}(x), y) = κ(w', u)`.
  have e₁ : κ ((C.Z w : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) y =
      κ w v := by
    rw [← hv, hg w, hg v, hκ]
  have e₂ : κ ((C'.Z w' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) y =
      κ w' u := by
    rw [← hu, hg' w', hg' u, hκ]
  rw [map_sub, sub_apply, e₁, e₂, h, sub_self]

end ParallelChart

/-! ### The representation theorem -/

namespace adCohomologyTwo

omit [IG.Boundaryless] [FiniteDimensional ℝ EG] [CompactSpace B] [FiniteDimensional ℝ EB]
  [T2Space B] in
include hκ in
/-- **Frame expansion.** In the frame `Ad(g) e_j` of a basis `e`, with `κ(e'_j, ·)` the coordinate
functionals of `e`, a vector `y` is `Σ_j κ(y, Ad(g) e'_j) Ad(g) e_j`. -/
private theorem sum_apply_smul_adjoint_eq {n : ℕ} (e : Basis (Fin n) ℝ EG) {e' : Fin n → EG}
    (hκs : ∀ u v, κ u v = κ v u) (he' : ∀ j z, κ (e' j) z = e.coord j z) (g : G) (y : EG) :
    ∑ j, κ y (Lie.adjointContinuousLinearMap (I := IG) g (e' j)) •
      Lie.adjointContinuousLinearMap (I := IG) g (e j) = y := by
  set y' : EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹ y
  have hy : Lie.adjointContinuousLinearMap (I := IG) g y' = y :=
    Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g y
  have hcoef (j : Fin n) :
      κ y (Lie.adjointContinuousLinearMap (I := IG) g (e' j)) = e.repr y' j := by
    rw [← hy]
    exact (hκ g y' (e' j)).trans ((hκs _ _).trans ((he' j y').trans (e.coord_apply j y')))
  simp_rw [hcoef]
  set adg : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG) g
  have key : ∑ j, e.repr y' j • adg (e j) = adg y' := by
    conv_rhs => rw [← e.sum_repr y']
    rw [map_sum]
    simp only [map_smul]
  exact key.trans hy

omit [CompactSpace B] [FiniteDimensional ℝ EB] [T2Space B] [IB.Boundaryless] [IG.Boundaryless]
  [FiniteDimensional ℝ EG] in
/-- The section `Σ_i ρ_i ζ_i` of the adjoint bundle, for functions `ρ_i` on the base, takes the
value `Σ_i ρ_i(π x) ζ_i(x)` at `x`. -/
private theorem sum_baseFormSMul_ofFunction_apply {ι : Type*} [Fintype ι]
    (ρ : ι → C^∞⟮IB, B; 𝓘(ℝ), ℝ⟯) (ζ : ι → adTensorialForms G P IB IG 0)
    (x : ManifoldTotalSpace G P) :
    ((∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) (ζ i) : adTensorialForms G P IB IG 0) :
      SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      ∑ i, ρ i (proj G P x) •
        (ζ i : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  have h := map_sum (evalAdTensorialForms IB IG x)
    (fun i ↦ baseFormSMul (SmoothForm.ofFunction (ρ i)) (ζ i)) Finset.univ
  simp only [evalAdTensorialForms_apply, baseFormSMul_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply] at h
  exact h

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [IB.Boundaryless] in
/-- **Gluing.** Frame sections `ζ^i_{w_i}` of parallel charts covering the base, which agree on the
overlaps, glue through a subordinate partition of unity to a parallel section of `ad P` equal to
`ζ^i_{w_i}` over each chart. -/
private theorem exists_mem_ker_forall_apply_eq (hA : IsConnectionForm A) {ι : Type*} [Finite ι]
    (C : ι → ParallelChart A β) (hcover : ∀ b, ∃ i, b ∈ (C i).U)
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B))
    (w : ι → EG)
    (hcompat : ∀ i j x, proj G P x ∈ (C i).U → proj G P x ∈ (C j).U →
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C j).Z (w j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :
    ∃ ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA), ∀ i x, proj G P x ∈ (C i).U →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  classical
  have := Fintype.ofFinite ι
  set ξ : adTensorialForms G P IB IG 0 :=
    ∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) ((C i).Z (w i))
  have hsum (b : B) : ∑ i, ρ i b = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ b)
  have hloc (i : ι) (x : ManifoldTotalSpace G P) (hx : proj G P x ∈ (C i).U) :
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
    rw [sum_baseFormSMul_ofFunction_apply]
    calc ∑ j, ρ j (proj G P x) •
            ((C j).Z (w j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0
        = ∑ j, ρ j (proj G P x) •
            ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases h : ρ j (proj G P x) = 0
            · rw [h, zero_smul, zero_smul]
            · rw [hcompat j i x (hρ j (subset_tsupport _ h)) hx]
      _ = _ := by rw [← Finset.sum_smul, hsum, one_smul]
  refine ⟨ξ, (mem_ker_adCovariantDeriv_iff hβ hA).2 (Subtype.ext (funext fun x ↦ ?_)), hloc⟩
  obtain ⟨i, hi⟩ := hcover (proj G P x)
  -- Near `x` the section `ξ` is `ζ^i_{w_i}`, which is parallel at `x`.
  have hev : ∀ᶠ y in 𝓝 x, (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y =
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y := by
    filter_upwards [((C i).U.isOpen.preimage
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous).mem_nhds hi] with y hy
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [show v = 0 from Subsingleton.elim _ _]
    exact hloc i y hy
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [gaugeCovariantDeriv_val, mextDeriv_congr_of_eventuallyEq hev, hev.self_of_nhds,
    ← gaugeCovariantDeriv_val, (C i).parallel (w i) x hi]
  rfl

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG] in
include hκ in
/-- **Decomposition in parallel frames.** With a partition of unity `ρ_i` subordinate to parallel
charts, a basis `e_j` of the Lie algebra and vectors `e'_j` with `κ(e'_j, ·)` the coordinate
functionals, every tensorial two-form is `c = Σ_i Σ_j (π^* (ρ_i κ(c, ζ^i_{e'_j}))) ζ^i_{e_j}`. -/
private theorem eq_sum_sum_baseFormSMul (hκs : ∀ u v, κ u v = κ v u) {ι : Type*} [Fintype ι]
    (C : ι → ParallelChart A β) (ρ : SmoothPartitionOfUnity ι IB B)
    (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B)) {n : ℕ} (e : Basis (Fin n) ℝ EG)
    {e' : Fin n → EG} (he' : ∀ j z, κ (e' j) z = e.coord j z) (c : adTensorialForms G P IB IG 2) :
    c = ∑ i, ∑ j, baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)) ((C i).Z (e j)) := by
  refine adTensorialForms_ext fun x v ↦ ?_
  -- Evaluation at `(x, v)` is linear.
  let ev : adTensorialForms G P IB IG 2 →ₗ[ℝ] EG :=
    { toFun := fun η ↦ (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change _ = ev _
  simp only [map_sum]
  have hsum : ∑ i, ρ i (proj G P x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ (proj G P x))
  have hval (i : ι) (j : Fin n) : ev (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)) ((C i).Z (e j))) =
      ρ i (proj G P x) • (κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x v)
        (((C i).Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
          ((C i).Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, baseFormSMul_apply, SmoothForm.coe_funSMulₗ]
    rw [smul_apply, adPairing_apply_mfderiv, SmoothForm.wedgeWith_apply_zero_right, smul_assoc]
  simp only [hval, ← Finset.smul_sum]
  conv_lhs => rw [← one_smul ℝ
    ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x v), ← hsum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : ρ i (proj G P x) = 0
  · rw [h, zero_smul, zero_smul]
  · obtain ⟨g, hg⟩ := (C i).frame x (hρ i (subset_tsupport _ h))
    simp only [hg]
    exact congrArg (ρ i (proj G P x) • ·) (sum_apply_smul_adjoint_eq hκ e hκs he' g _).symm

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG] in
/-- **The pairing with the glued section.** If a section `ξ` of `ad P` is `ζ^i_{w_i}` over every
parallel chart, then `κ(c, ξ) = Σ_i Σ_j κ(w_i, e_j) ρ_i κ(c, ζ^i_{e'_j})`. -/
private theorem adPairing_eq_sum_sum {ι : Type*}
    [Fintype ι] (C : ι → ParallelChart A β) (ρ : SmoothPartitionOfUnity ι IB B)
    (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B)) {n : ℕ} (e : Basis (Fin n) ℝ EG)
    {e' : Basis (Fin n) ℝ EG} (he' : ∀ z j, e'.repr z j = κ z (e j)) (w : ι → EG)
    {ξ : adTensorialForms G P IB IG 0}
    (hξ : ∀ i x, proj G P x ∈ (C i).U →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
    (c : adTensorialForms G P IB IG 2) :
    (adPairing κ hκ c ξ : SmoothForm IB B ℝ 2) = ∑ i, ∑ j, κ (w i) (e j) •
      SmoothForm.funSMulₗ (ρ i) (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2) := by
  refine Subtype.ext (funext fun b ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
  -- Lift the base point and the tangent vectors to the total space.
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  choose v hv using fun k ↦ (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv
    (by simp) x (u k)
  rw [show u = fun k ↦ mfderiv (IB.prod IG) IB (proj G P) x (v k) from funext fun k ↦ (hv k).symm]
  let ev : SmoothForm IB B ℝ 2 →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ.val (proj G P x) fun k ↦ mfderiv (IB.prod IG) IB (proj G P) x (v k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change ev _ = ev _
  set y := (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x v
  have hp (ζ : adTensorialForms G P IB IG 0) : ev (adPairing κ hκ c ζ : SmoothForm IB B ℝ 2) =
      κ y ((ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :=
    (adPairing_apply_mfderiv x v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v)
  have hf (i : ι) (φ : SmoothForm IB B ℝ 2) :
      ev (SmoothForm.funSMulₗ (ρ i) φ) = ρ i (proj G P x) * ev φ := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.coe_funSMulₗ, smul_apply,
      smul_eq_mul]
  simp only [map_sum, map_smul, hf, hp, smul_eq_mul]
  have hsum : ∑ i, ρ i (proj G P x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ (proj G P x))
  -- Over each chart, `ξ = ζ^i_{w_i} = Σ_j κ(w_i, e_j) ζ^i_{e'_j}`.
  have hξi (i : ι) : ρ i (proj G P x) * κ y
      ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) =
      ∑ j, κ (w i) (e j) * (ρ i (proj G P x) * κ y
        (((C i).Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)) := by
    by_cases h : ρ i (proj G P x) = 0
    · simp [h]
    have hZ : (C i).Z (w i) = ∑ j, κ (w i) (e j) • (C i).Z (e' j) := by
      conv_lhs => rw [← e'.sum_repr (w i)]
      rw [map_sum]
      simp only [map_smul, he']
    rw [hξ i x (hρ i (subset_tsupport _ h)), ← evalAdTensorialForms_apply, hZ, map_sum]
    simp only [map_smul, evalAdTensorialForms_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← one_mul (κ y _), ← hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ hξi i

/-- **Every functional on `H²_A` is integration against a parallel section.** For a flat
connection form `A` over a closed oriented surface and a symmetric nondegenerate invariant `κ`,
every linear functional `λ` on `H²_A(Σ; ad P)` is `[c] ↦ ∫_Σ κ(c, ξ)` for a parallel section
`ξ ∈ H⁰_A(Σ; ad P)`. -/
theorem exists_mem_ker_forall_apply_mk_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) :
    ∃ ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA), ∀ c : adTensorialForms G P IB IG 2,
      l (mk hβ hA c) = integralTopForm o (adPairing κ hκ c ξ).val := by
  classical
  -- Finitely many parallel charts cover the base; a subordinate partition of unity.
  have hC (b : B) : ∃ C : ParallelChart A β, b ∈ C.U :=
    (exists_parallelChart hβ hA hF b univ_mem).imp fun _ h ↦ h.1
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
  choose w hw using fun i : t ↦ (C i).exists_forall_apply_mk_baseFormSMul_eq o hβ hκs hκ' hA l
  obtain ⟨ξ, hξ, hξU⟩ := exists_mem_ker_forall_apply_eq hβ hA (fun i : t ↦ C i) hcover ρ hρ w
    fun i j x hi hj ↦ (C i).apply_eq_apply hκ o hβ hκ' hA hF (C j) l (hw i) (hw j) hi hj
  refine ⟨ξ, hξ, fun c ↦ ?_⟩
  -- Decompose `c` in the parallel frames, with a basis `e` and its `κ`-dual vectors `e'`.
  let e := Module.finBasis ℝ EG
  have hN := toBilinForm_nondegenerate hκs hκ'
  let e' := κ.toBilinForm.dualBasis hN e
  have he' (j : Fin (finrank ℝ EG)) (z : EG) : κ (e' j) z = e.coord j z := by
    have h : κ.toBilinForm (e' j) = e.coord j := e.ext fun k ↦ by
      rw [LinearMap.BilinForm.apply_dualBasis_left, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    exact LinearMap.congr_fun h z
  have hdec := eq_sum_sum_baseFormSMul hκ hκs (fun i : t ↦ C i) ρ hρ e he' c
  have hpair := adPairing_eq_sum_sum hκ (fun i : t ↦ C i) ρ hρ e
    (fun z j ↦ LinearMap.BilinForm.dualBasis_repr_apply hN e z j) w hξU c
  calc l (mk hβ hA c)
      = ∑ i : t, ∑ j, l (mk hβ hA (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)) ((C i).Z (e j)))) := by
        conv_lhs => rw [hdec]
        simp only [map_sum]
    _ = ∑ i : t, ∑ j, integralTopForm o (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)).val * κ (w i) (e j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          hw i (e j) _ ((SmoothForm.tsupport_funSMulₗ_subset_left _ _).trans (hρ i))
    _ = integralTopForm o (adPairing κ hκ c ξ).val := by
        rw [← SmoothForm.integralTopFormₗ_apply, hpair]
        simp only [map_sum, map_smul, SmoothForm.integralTopFormₗ_apply, smul_eq_mul, mul_comm]
        rfl

/-- **Injectivity of the pairing for a flat connection.** For a flat connection form over a closed
oriented surface and a symmetric nondegenerate invariant `κ`, a class of `H²_A(Σ; ad P)` pairing to
zero with every parallel section is zero. -/
theorem poincarePairing_injective_of_gaugeCurvature_eq_zero (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) : Injective (poincarePairing hκ o hβ hκs hA) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := mk_surjective hβ hA x
  -- Every functional kills the class, since it is integration against a parallel section.
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l ↦ ?_
  obtain ⟨ξ, hξ, hl⟩ := exists_mem_ker_forall_apply_mk_eq hκ o hβ hκs hκ' hA hF l
  rw [hl, ← poincarePairing_mk_apply hκ o hβ hκs hA c ⟨ξ, hξ⟩, hx, LinearMap.zero_apply]

/-- **Duality `H²_A ≃ (H⁰_A)*` for a flat connection**: over a closed connected oriented surface,
for a flat connection form and a symmetric nondegenerate invariant `κ`, the pairing
`H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`, is bijective. -/
theorem poincarePairing_bijective_of_gaugeCurvature_eq_zero [ConnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) : Bijective (poincarePairing hκ o hβ hκs hA) := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  have : FiniteDimensional ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
    hA.finiteDimensional_ker_adCovariantDeriv hβ
  exact ⟨poincarePairing_injective_of_gaugeCurvature_eq_zero hκ o hβ hκs hκ' hA hF,
    poincarePairing_surjective hκ o hβ hκs hκ' hA⟩

/-- The **duality isomorphism `H²_A ≃ (H⁰_A)*` for a flat connection**, given by the pairing
`[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))` over a closed connected oriented surface, for a symmetric nondegenerate
invariant `κ`. -/
def poincarePairingEquivOfGaugeCurvatureEqZero [ConnectedSpace B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  .ofBijective _ (poincarePairing_bijective_of_gaugeCurvature_eq_zero hκ o hβ hκs hκ' hA hF)

@[simp]
theorem poincarePairingEquivOfGaugeCurvatureEqZero_apply [ConnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) (x : adCohomologyTwo hβ hA) :
    poincarePairingEquivOfGaugeCurvatureEqZero hκ o hβ hκs hκ' hA hF x =
      poincarePairing hκ o hβ hκs hA x :=
  (rfl)

end adCohomologyTwo

end TauCeti.PrincipalBundle

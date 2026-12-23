/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

/-!
# Local frames of the adjoint bundle and functionals on tensorial top forms

Let `P → B` be a smooth principal `G`-bundle and `κ` a bilinear form on the Lie algebra `𝔤`
invariant under the adjoint action. Twisted Poincaré duality in top degree, for a flat local system
inside the adjoint bundle `ad P`, reduces to real forms on `B` through local frames `v ↦ ζ_v` of
sections of `ad P` over open sets `U` of the base. This file collects the steps of that reduction
that only depend on the sets `U_i` and the frames `ζ^i`, not on why the frames are flat: they are
shared by the duality `H²_A ≃ (H⁰_A)*` for a flat connection
(`TauCeti.PrincipalBundle.adCohomologyTwo.exists_mem_ker_forall_apply_mk_eq`) and by the
top-degree duality for the central local system `𝔷_P`
(`TauCeti.PrincipalBundle.exists_mem_adCenterClosedForms_forall_apply_eq`).

* **Gluing.** Sections `ζ_i` of `ad P` agreeing on the overlaps of open sets `U_i` glue through a
  subordinate partition of unity `ρ_i` to `Σ_i ρ_i ζ_i`, equal to `ζ_i` near every point over `U_i`
  (`TauCeti.PrincipalBundle.eventually_sum_baseFormSMul_ofFunction_val_eq`).
* **Decomposition.** A tensorial form `c` whose values expand in the frames `ζ^i_{e_j}`, with
  coefficients `κ(c, ζ^i_{e'_j})`, is `c = Σ_i Σ_j (π^* (ρ_i κ(c, ζ^i_{e'_j}))) ζ^i_{e_j}`
  (`TauCeti.PrincipalBundle.eq_sum_sum_baseFormSMul`), and for a section `ξ` equal to `ζ^i_{w_i}`
  over each `U_i`, `κ(c, ξ) = Σ_i Σ_j κ(w_i, e_j) ρ_i κ(c, ζ^i_{e'_j})`
  (`TauCeti.PrincipalBundle.adPairing_eq_sum_sum`).
* **Local form of a functional.** A linear functional `λ` on the tensorial top forms that kills
  `(π^* f) ζ_v` whenever `f` is supported in `U` and `∫_B f = 0` sends `(π^* f) ζ_v` to
  `(∫_B f) κ(w, v)` for one vector `w`, when `κ` is nondegenerate
  (`TauCeti.PrincipalBundle.exists_forall_apply_baseFormSMul_eq`). Two such local formulas for
  sections agreeing on the fibres near a point have the same coefficient
  (`TauCeti.PrincipalBundle.eq_of_forall_apply_baseFormSMul_eq`).
* **Representation.** Such a functional is, on the forms expanding in the frames,
  `c ↦ ∫_B κ(c, ξ)` for the section `ξ` glued from the local forms
  (`TauCeti.PrincipalBundle.apply_eq_integralTopFormₗ_adPairing`).

## References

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
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}

/-! ### Gluing sections with a partition of unity -/

/-- **Gluing sections of `ad P` with a partition of unity.** If sections `ζ_i` of `ad P` agree at
every point over the overlaps of sets `U_i` of the base, and `ρ_i` is a partition of unity
subordinate to `U_i`, then the section `Σ_i ρ_i ζ_i` equals `ζ_i` near every point over an open
`U_i`. -/
theorem eventually_sum_baseFormSMul_ofFunction_val_eq {ι : Type*} [Fintype ι] {U : ι → Set B}
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate U)
    (ζ : ι → adTensorialForms G P IB IG 0)
    (hζ : ∀ i j x, proj G P x ∈ U i → proj G P x ∈ U j →
      (ζ i : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (ζ j : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
    {i : ι} (hU : IsOpen (U i)) {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ U i) :
    ∀ᶠ y in 𝓝 x,
      ((∑ j, baseFormSMul (SmoothForm.ofFunction (ρ j)) (ζ j) : adTensorialForms G P IB IG 0) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y =
        (ζ i : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y := by
  filter_upwards [(hU.preimage
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous).mem_nhds hx] with y hy
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = 0 from Subsingleton.elim _ _, sum_baseFormSMul_ofFunction_apply]
  exact ρ.sum_smul_eq_of_forall_eq (mem_univ _) fun j h ↦ hζ j i y (hρ j (subset_tsupport _ h)) hy

/-! ### Decomposition in local frames -/

section Decomposition

variable [IB.Boundaryless] [IG.Boundaryless]
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

/-- **Decomposition in local frames.** Let `ρ_i` be a partition of unity subordinate to sets `U_i`
of the base, with frames `v ↦ ζ^i_v` of sections of `ad P`, and let `e_j`, `e'_j` be vectors of the
Lie algebra. If over each `U_i` the values of a tensorial form `c` expand as
`c = Σ_j κ(c, ζ^i_{e'_j}) ζ^i_{e_j}`, then `c = Σ_i Σ_j (π^* (ρ_i κ(c, ζ^i_{e'_j}))) ζ^i_{e_j}`. -/
theorem eq_sum_sum_baseFormSMul {ι : Type*} [Fintype ι] {U : ι → Set B}
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate U)
    (Z : ι → EG →ₗ[ℝ] adTensorialForms G P IB IG 0) {m : Type*} [Fintype m] (e e' : m → EG)
    {k : ℕ} (c : adTensorialForms G P IB IG k)
    (hc : ∀ i x, proj G P x ∈ U i → ∀ v : Fin k → TangentSpace (IB.prod IG) x,
      ∑ j, κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v)
          ((Z i (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
        (Z i (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v) :
    c = ∑ i, ∑ j, baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c (Z i (e' j)))) (Z i (e j)) := by
  refine adTensorialForms_ext fun x v ↦ ?_
  -- Evaluation at `(x, v)` is linear.
  let ev : adTensorialForms G P IB IG k →ₗ[ℝ] EG :=
    { toFun := fun η ↦ (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- The right side is `ev` applied to the sum, by definition of `ev`.
  change _ = ev _
  simp only [map_sum]
  have hval (i : ι) (j : m) : ev (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c (Z i (e' j)))) (Z i (e j))) =
      ρ i (proj G P x) • (κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v)
        ((Z i (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
          (Z i (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, baseFormSMul_apply, SmoothForm.coe_funSMulₗ]
    rw [smul_apply, smul_assoc]
    -- The pairing is read through `adPairing_apply_mfderiv`, whose tuple of tangent vectors is
    -- indexed by `Fin (k + 0)` rather than `Fin k`, so it is applied with `exact`, not `rw`.
    exact congrArg (fun a : ℝ ↦ ρ i (proj G P x) •
      (a • (Z i (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0))
      ((adPairing_apply_mfderiv (k := k) (l := 0) (hκ := hκ) (η := c) (η' := Z i (e' j)) x
        v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v))
  simp only [hval, ← Finset.smul_sum]
  exact (ρ.sum_smul_eq_of_forall_eq (mem_univ _) fun i h ↦
    hc i x (hρ i (subset_tsupport _ h)) v).symm

/-- **The pairing with a section glued from local frames.** Let `ρ_i` be a partition of unity
subordinate to sets `U_i` of the base, with frames `v ↦ ζ^i_v` of sections of `ad P`, and let
`e`, `e'` be bases of the Lie algebra with `e'`-coordinates `κ(·, e_j)`. If a section `ξ` of `ad P`
is `ζ^i_{w_i}` over every `U_i`, then `κ(c, ξ) = Σ_i Σ_j κ(w_i, e_j) ρ_i κ(c, ζ^i_{e'_j})`. -/
theorem adPairing_eq_sum_sum {ι : Type*} [Fintype ι] {U : ι → Set B}
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate U)
    (Z : ι → EG →ₗ[ℝ] adTensorialForms G P IB IG 0) {m : Type*} [Fintype m]
    (e : Basis m ℝ EG) {e' : Basis m ℝ EG} (he' : ∀ z j, e'.repr z j = κ z (e j)) (w : ι → EG)
    {ξ : adTensorialForms G P IB IG 0}
    (hξ : ∀ i x, proj G P x ∈ U i →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (Z i (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
    {k : ℕ} (c : adTensorialForms G P IB IG k) :
    adPairing κ hκ c ξ = ∑ i, ∑ j, κ (w i) (e j) •
      SmoothForm.funSMulₗ (ρ i) (adPairing κ hκ c (Z i (e' j))) := by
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
  -- Over each `U_i`, `ξ = ζ^i_{w_i} = Σ_j κ(w_i, e_j) ζ^i_{e'_j}`.
  have hξi (i : ι) (h : ρ i (proj G P x) ≠ 0) : ∑ j, κ (w i) (e j) * κ y
      ((Z i (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) =
      κ y ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    have hZ : Z i (w i) = ∑ j, κ (w i) (e j) • Z i (e' j) := by
      conv_lhs => rw [← e'.sum_repr (w i)]
      rw [map_sum]
      simp only [map_smul, he']
    rw [hξ i x (hρ i (subset_tsupport _ h)), ← evalAdTensorialForms_apply, hZ, map_sum]
    simp only [map_smul, evalAdTensorialForms_apply, map_sum, smul_eq_mul]
  refine (ρ.sum_smul_eq_of_forall_eq (mem_univ _) hξi).symm.trans ?_
  simp only [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Decomposition

/-! ### Functionals on tensorial top forms -/

variable [FiniteDimensional ℝ EB] [T2Space B]

/-- **The local form of a functional on tensorial top forms.** Let `v ↦ ζ_v` be a linear family of
sections of `ad P`, `U` a nonempty open set of the compact base, and `κ` nondegenerate. If a linear
functional `λ` on the tensorial top forms kills `(π^* f) ζ_v` for every real top form `f` supported
in `U` with `∫_B f = 0`, then `λ((π^* f) ζ_v) = (∫_B f) κ(w, v)` for every top form `f` supported
in `U`, for one vector `w` of the Lie algebra. -/
theorem exists_forall_apply_baseFormSMul_eq [CompactSpace B] [FiniteDimensional ℝ EG] {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    {U : Set B} (hU : IsOpen U) (hUne : U.Nonempty) (Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0)
    (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1)))
    (hl : ∀ (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ U → integralTopForm o f.val = 0 →
        l (baseFormSMul f (Z v)) = 0) :
    ∃ w : EG, ∀ (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ U →
        l (baseFormSMul f (Z v)) = integralTopForm o f.val * κ w v := by
  -- A form `θ` of integral one supported in `U`.
  obtain ⟨b, hb⟩ := hUne
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o b
    (hU.mem_nhds hb)
  set θ' : SmoothForm IB B ℝ (n + 1) := θ.val
  -- The functional `v ↦ λ ((π^* θ) ζ_v)` is `κ(w, ·)` for some `w`.
  let φ : Module.Dual ℝ EG := l ∘ₗ baseFormSMulₗ θ' ∘ₗ Z
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  set w := (κ.toBilinForm.toDual hN).symm φ
  have hw (v : EG) : κ w v = l (baseFormSMul θ' (Z v)) := by
    rw [← baseFormSMulₗ_apply]
    exact (ContinuousLinearMap.toBilinForm_apply κ w v).symm.trans
      (LinearMap.BilinForm.apply_toDual_symm_apply (B := κ.toBilinForm) φ v)
  refine ⟨w, fun v f hfU ↦ ?_⟩
  -- The form `f - (∫ f) θ` is supported in `U` and has integral zero.
  have h := hl v (f - integralTopForm o f.val • θ')
    (by
      rw [Submodule.coe_sub, Submodule.coe_smul]
      exact (tsupport_sub _ _).trans (union_subset hfU
        ((RoughForm.tsupport_smul_subset _ _).trans hθU))) (by
      rw [← SmoothForm.integralTopFormₗ_apply, map_sub, map_smul, SmoothForm.integralTopFormₗ_apply,
        SmoothForm.integralTopFormₗ_apply, hθ, smul_eq_mul, mul_one, sub_self])
  rw [← baseFormSMulₗ_apply, LinearMap.map_sub₂, LinearMap.map_smul₂, baseFormSMulₗ_apply,
    baseFormSMulₗ_apply, map_sub, map_smul, sub_eq_zero] at h
  rw [h, hw, smul_eq_mul]

/-- **Comparing two local forms of a functional.** If a linear functional `λ` on the tensorial top
forms sends `(π^* f) ζ` to `(∫_B f) a` for top forms `f` supported in an open set `U`, and
`(π^* f) ζ'` to `(∫_B f) a'` for `f` supported in an open set `U'`, and the sections `ζ`, `ζ'` of
`ad P` agree on the fibres over a neighbourhood of a point of `U ∩ U'`, then `a = a'`: compare both
formulas on a form of integral one concentrated near that point. -/
theorem eq_of_forall_apply_baseFormSMul_eq {n : ℕ} (o : Manifold.Orientation IB B (Fin (n + 1)))
    (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1))) {U U' : Set B} (hU : IsOpen U)
    (hU' : IsOpen U') {ζ ζ' : adTensorialForms G P IB IG 0} {a a' : ℝ}
    (h : ∀ f : SmoothForm IB B ℝ (n + 1), tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ U →
      l (baseFormSMul f ζ) = integralTopForm o f.val * a)
    (h' : ∀ f : SmoothForm IB B ℝ (n + 1), tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ U' →
      l (baseFormSMul f ζ') = integralTopForm o f.val * a')
    {b : B} (hb : b ∈ U) (hb' : b ∈ U')
    (hζ : ∀ᶠ b' in 𝓝 b, ∀ y, proj G P y = b' →
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0 =
        (ζ' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0) :
    a = a' := by
  obtain ⟨O, hO, hOζ⟩ := hζ.exists_mem
  -- A form `θ` of integral one supported near `b`, in `U ∩ U'`.
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o b
    (inter_mem hO (inter_mem (hU.mem_nhds hb) (hU'.mem_nhds hb')))
  have heq : baseFormSMul θ.val ζ = baseFormSMul θ.val ζ' :=
    adTensorialForms_ext fun x v ↦ by
      rw [baseFormSMul_apply, baseFormSMul_apply]
      by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) θ.val.val
      · rw [hOζ _ (hθU hx).1 x rfl]
      · have h0 : θ.val.val (proj G P x)
            (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) = 0 := by
          rw [image_eq_zero_of_notMem_tsupport hx]
          -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
          -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
          rfl
        rw [h0, zero_smul, zero_smul]
  have hθa := (h θ.val fun b hb ↦ (hθU hb).2.1).symm.trans
    ((congrArg l heq).trans (h' θ.val fun b hb ↦ (hθU hb).2.2))
  rwa [hθ, one_mul, one_mul] at hθa

/-! ### Representation by a glued section -/

section Representation

variable [CompactSpace B] [IB.Boundaryless] [IG.Boundaryless]
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

omit [T2Space B] in
/-- **A functional with local forms is integration against the glued section.** Let `ρ_i` be a
partition of unity subordinate to sets `U_i` of the base, with frames `v ↦ ζ^i_v` of sections of
`ad P`, and let `λ` be a linear functional on the tensorial top forms with local forms
`λ((π^* f) ζ^i_v) = (∫_B f) κ(w_i, v)` for top forms `f` supported in `U_i`. Let `e` be a basis of
the Lie algebra and `e'` its dual basis for a nondegenerate `κ`. If a section `ξ` of `ad P` is
`ζ^i_{w_i}` over every `U_i`, then `λ(c) = ∫_B κ(c, ξ)` for every tensorial top form `c` whose
values expand over each `U_i` as `c = Σ_j κ(c, ζ^i_{e'_j}) ζ^i_{e_j}`: decompose `c` in the frames
(`TauCeti.PrincipalBundle.eq_sum_sum_baseFormSMul`) and compare with
`TauCeti.PrincipalBundle.adPairing_eq_sum_sum`. -/
theorem apply_eq_integralTopFormₗ_adPairing {n : ℕ} (o : Manifold.Orientation IB B (Fin (n + 1)))
    {ι : Type*} [Finite ι] {U : ι → Set B} (ρ : SmoothPartitionOfUnity ι IB B)
    (hρ : ρ.IsSubordinate U) (Z : ι → EG →ₗ[ℝ] adTensorialForms G P IB IG 0)
    (hN : κ.toBilinForm.Nondegenerate) {m : Type*} [Fintype m] [DecidableEq m]
    (e : Basis m ℝ EG) (w : ι → EG) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ∀ i x, proj G P x ∈ U i →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (Z i (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
    (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1)))
    (hw : ∀ i (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ U i →
        l (baseFormSMul f (Z i v)) = integralTopForm o f.val * κ (w i) v)
    (c : adTensorialForms G P IB IG (n + 1))
    (hc : ∀ i x, proj G P x ∈ U i → ∀ v : Fin (n + 1) → TangentSpace (IB.prod IG) x,
      ∑ j, κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (n + 1)).val x v)
          ((Z i (κ.toBilinForm.dualBasis hN e j) :
            SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
        (Z i (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (n + 1)).val x v) :
    l c = SmoothForm.integralTopFormₗ o (adPairing κ hκ c ξ) := by
  have := Fintype.ofFinite ι
  set e' := κ.toBilinForm.dualBasis hN e
  have hdec := eq_sum_sum_baseFormSMul hκ ρ hρ Z e e' c hc
  calc l c
      = ∑ i, ∑ j, l (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c (Z i (e' j)))) (Z i (e j))) := by
        conv_lhs => rw [hdec]
        simp only [map_sum]
    _ = ∑ i, ∑ j, κ (w i) (e j) * integralTopForm o (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c (Z i (e' j)))).val :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          (hw i (e j) _ ((SmoothForm.tsupport_funSMulₗ_subset_left _ _).trans (hρ i))).trans
            (mul_comm _ _)
    _ = SmoothForm.integralTopFormₗ o (adPairing κ hκ c ξ) := by
        rw [adPairing_eq_sum_sum hκ ρ hρ Z e (e' := e')
          (fun z j ↦ LinearMap.BilinForm.dualBasis_repr_apply hN e z j) w hξ c]
        simp only [map_sum, map_smul, SmoothForm.integralTopFormₗ_apply, smul_eq_mul]

end Representation

end TauCeti.PrincipalBundle

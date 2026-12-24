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
import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

/-!
# Local frames of the adjoint bundle and functionals on tensorial top forms

Let `P → B` be a smooth principal `G`-bundle and `κ` a bilinear form on the Lie algebra `𝔤`
invariant under the adjoint action. Twisted Poincaré duality in top degree, for a flat local system
inside the adjoint bundle `ad P`, reduces to real forms on `B` through local frames `v ↦ ζ_v` of
sections of `ad P` over open sets `U` of the base. This file collects the steps of that reduction
that only depend on the sets `U_i` and the frames `ζ^i`, not on why the frames are flat: they are
shared by the dualities in degrees one and two for a flat connection over a surface
(`TauCeti.PrincipalBundle.exists_adCovariantDeriv_eq_forall_apply_eq`) and by the top-degree
duality for the central local system `𝔷_P`
(`TauCeti.PrincipalBundle.exists_mem_adCenterClosedForms_forall_apply_eq`).

* **Gluing.** Sections `ζ_i` of `ad P` agreeing on the overlaps of open sets `U_i` glue through a
  subordinate partition of unity `ρ_i` to `Σ_i ρ_i ζ_i`, equal to `ζ_i` near every point over `U_i`
  (`TauCeti.PrincipalBundle.eventually_sum_baseFormSMul_ofFunction_val_eq`).
* **Decomposition.** A tensorial form `c` whose values expand in the frames `ζ^i_{e_j}`, with
  coefficients `κ(c, ζ^i_{e'_j})`, is `c = Σ_i Σ_j (π^* (ρ_i κ(c, ζ^i_{e'_j}))) ζ^i_{e_j}`
  (`TauCeti.PrincipalBundle.eq_sum_sum_baseFormSMul`), where the inner sum is `ρ_i c`
  (`TauCeti.PrincipalBundle.sum_baseFormSMul_funSMulₗ_adPairing_apply`).
* **Local form of a functional.** A linear functional `λ` on the tensorial top forms that kills
  `(π^* f) ζ_v` whenever `f` is supported in `U` and `∫_B f = 0` sends `(π^* f) ζ_v` to
  `(∫_B f) κ(w, v)` for one vector `w`, when `κ` is nondegenerate
  (`TauCeti.PrincipalBundle.exists_forall_apply_baseFormSMul_eq`). Two such local formulas for
  sections agreeing on the fibres near a point have the same coefficient
  (`TauCeti.PrincipalBundle.eq_of_forall_apply_baseFormSMul_eq`).
* **Representation.** If `λ((π^* f) ζ^i_v) = ∫_B κ((π^* f) ζ^i_v, ξ_i)` for top forms `f`
  supported in `U_i`, for sections `ξ_i` of `ad P`, then `λ` is, on the forms expanding in the
  frames, `c ↦ ∫_B κ(c, Σ_i ρ_i ξ_i)`
  (`TauCeti.PrincipalBundle.apply_eq_integralTopFormₗ_adPairing`). The sections `ξ_i` need not
  agree on the overlaps. The local form above is of this kind, for a section `ξ_i` with
  `κ(ζ^i_v, ξ_i) = κ(w_i, v)` over `U_i` (`TauCeti.PrincipalBundle.adPairing_baseFormSMul_eq_smul`).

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

/-- **Localized decomposition in a frame.** Let `v ↦ ζ_v` be a linear family of sections of `ad P`,
`e_j`, `e'_j` vectors of the Lie algebra and `ρ` a smooth function on the base. At a point `x` where
`ρ` vanishes, or where the values of a tensorial form `c` expand as
`c = Σ_j κ(c, ζ_{e'_j}) ζ_{e_j}`, the form `Σ_j (π^* (ρ κ(c, ζ_{e'_j}))) ζ_{e_j}` takes the values
of `ρ c`. -/
theorem sum_baseFormSMul_funSMulₗ_adPairing_apply (ρ : C^∞⟮IB, B; 𝓘(ℝ), ℝ⟯)
    (Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0) {m : Type*} [Fintype m] (e e' : m → EG)
    {k : ℕ} (c : adTensorialForms G P IB IG k) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x)
    (hc : ρ (proj G P x) ≠ 0 →
      ∑ j, κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v)
          ((Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
        (Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v) :
    ((∑ j, baseFormSMul (SmoothForm.funSMulₗ ρ (adPairing κ hκ c (Z (e' j)))) (Z (e j)) :
        adTensorialForms G P IB IG k) :
      SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v =
      ρ (proj G P x) •
        (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v := by
  -- Evaluation at `(x, v)` is linear.
  let ev : adTensorialForms G P IB IG k →ₗ[ℝ] EG :=
    { toFun := fun η ↦ (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- The left side is `ev` applied to the sum, by definition of `ev`.
  change ev _ = _
  have hval (j : m) : ev (baseFormSMul (SmoothForm.funSMulₗ ρ
      (adPairing κ hκ c (Z (e' j)))) (Z (e j))) =
      ρ (proj G P x) • (κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v)
        ((Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
          (Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, baseFormSMul_apply, SmoothForm.coe_funSMulₗ]
    rw [smul_apply, smul_assoc]
    -- The pairing is read through `adPairing_apply_mfderiv`, whose tuple of tangent vectors is
    -- indexed by `Fin (k + 0)` rather than `Fin k`, so it is applied with `exact`, not `rw`.
    exact congrArg (fun a : ℝ ↦ ρ (proj G P x) •
      (a • (Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0))
      ((adPairing_apply_mfderiv (k := k) (l := 0) (hκ := hκ) (η := c) (η' := Z (e' j)) x
        v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v))
  simp only [map_sum, hval, ← Finset.smul_sum]
  by_cases hx : ρ (proj G P x) = 0
  · rw [hx, zero_smul, zero_smul]
  · rw [hc hx]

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
  let ev : adTensorialForms G P IB IG k →ₗ[ℝ] EG :=
    { toFun := fun η ↦ (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- The right side is `ev` applied to the sum, by definition of `ev`.
  change _ = ev _
  rw [map_sum]
  refine ((Finset.sum_congr rfl fun i _ ↦ sum_baseFormSMul_funSMulₗ_adPairing_apply hκ (ρ i) (Z i)
    e e' c x v fun h ↦ hc i x (hρ i (subset_tsupport _ h)) v).trans ?_).symm
  exact ρ.sum_smul_eq_of_forall_eq (mem_univ _) fun _ _ ↦ rfl

/-- **The pairing with a section glued by a partition of unity.** Let `ρ_i` be functions on the
base and `c_i` tensorial forms with values `ρ_i c`. Then `κ(c, Σ_i ρ_i ζ_i) = Σ_i κ(c_i, ζ_i)` for
all sections `ζ_i` of `ad P`. -/
theorem adPairing_sum_baseFormSMul_ofFunction {ι : Type*} [Fintype ι]
    (ρ : ι → C^∞⟮IB, B; 𝓘(ℝ), ℝ⟯) (ζ : ι → adTensorialForms G P IB IG 0) {k : ℕ}
    (c : adTensorialForms G P IB IG k) (c' : ι → adTensorialForms G P IB IG k)
    (hc' : ∀ i x v, (c' i : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v =
      ρ i (proj G P x) • (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val x v) :
    adPairing κ hκ c (∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) (ζ i)) =
      ∑ i, adPairing κ hκ (c' i) (ζ i) := by
  refine (eq_adPairing_iff.2 ?_).symm
  rw [map_sum]
  simp only [mpullback_proj_adPairing]
  refine SmoothBundleForm.ext fun x v ↦ ?_
  let ev : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) ℝ (k + 0) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ.val x v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- The left side is `ev` applied to the sum, by definition of `ev`.
  change ev _ = _
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ ↦
    SmoothForm.wedgeWith_apply_zero_right κ _ _ x v).trans ?_
  refine Eq.trans ?_ (SmoothForm.wedgeWith_apply_zero_right κ _ _ x v).symm
  rw [sum_baseFormSMul_ofFunction_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hc', map_smul, smul_apply, map_smul]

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
    baseFormSMul_congr_right _ fun x hx ↦ hOζ _ (hθU hx).1 x rfl
  have hθa := (h θ.val fun b hb ↦ (hθU hb).2.1).symm.trans
    ((congrArg l heq).trans (h' θ.val fun b hb ↦ (hθU hb).2.2))
  rwa [hθ, one_mul, one_mul] at hθa

/-! ### Representation by a glued section -/

section Representation

variable [CompactSpace B] [IB.Boundaryless] [IG.Boundaryless]
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

omit [CompactSpace B] [FiniteDimensional ℝ EB] [T2Space B] in
/-- If `κ(ζ, ξ) = a` over the support of a real form `f` on the base, for a constant `a`, then
`κ((π^* f) ζ, ξ) = a f`. -/
theorem adPairing_baseFormSMul_eq_smul {k : ℕ} (f : SmoothForm IB B ℝ k)
    (ζ ξ : adTensorialForms G P IB IG 0) {a : ℝ}
    (h : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin k]→L[ℝ] ℝ) f.val →
      κ ((ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
        ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) = a) :
    adPairing κ hκ (baseFormSMul f ζ) ξ = a • f := by
  refine SmoothBundleForm.ext fun b w ↦ ?_
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  refine (adPairing_baseFormSMul_left_apply (hκ := hκ) f ζ ξ x w).trans ?_
  rw [Submodule.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul, mul_comm a]
  by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin k]→L[ℝ] ℝ) f.val
  · rw [h x hx]
  · have h0 : f.val (proj G P x) w = 0 := by
      rw [image_eq_zero_of_notMem_tsupport hx]
      -- The zero map is read on the tangent space of the base, which is `EB`, so `zero_apply`
      -- does not match.
      rfl
    rw [h0, zero_mul, zero_mul]

omit [T2Space B] in
/-- **A functional with local representatives is integration against the glued section.** Let `ρ_i`
be a partition of unity subordinate to sets `U_i` of the base, with frames `v ↦ ζ^i_v` of sections
of `ad P`, and let `λ` be a linear functional on the tensorial top forms. Suppose that for sections
`ξ_i` of `ad P`, `λ((π^* f) ζ^i_v) = ∫_B κ((π^* f) ζ^i_v, ξ_i)` for all top forms `f` supported in
`U_i`. Then `λ(c) = ∫_B κ(c, Σ_i ρ_i ξ_i)` for every tensorial top form `c` whose values expand
over each `U_i` as `c = Σ_j κ(c, ζ^i_{e'_j}) ζ^i_{e_j}`. The sections `ξ_i` need not agree on the
overlaps of the `U_i`. -/
theorem apply_eq_integralTopFormₗ_adPairing {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) {ι : Type*} [Fintype ι] {U : ι → Set B}
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate U)
    (Z : ι → EG →ₗ[ℝ] adTensorialForms G P IB IG 0) {m : Type*} [Fintype m] (e e' : m → EG)
    (ξ : ι → adTensorialForms G P IB IG 0)
    (l : Module.Dual ℝ (adTensorialForms G P IB IG (n + 1)))
    (hl : ∀ i (v : EG) (f : SmoothForm IB B ℝ (n + 1)),
      tsupport (α := EB [⋀^Fin (n + 1)]→L[ℝ] ℝ) f.val ⊆ U i →
        l (baseFormSMul f (Z i v)) =
          SmoothForm.integralTopFormₗ o (adPairing κ hκ (baseFormSMul f (Z i v)) (ξ i)))
    (c : adTensorialForms G P IB IG (n + 1))
    (hc : ∀ i x, proj G P x ∈ U i → ∀ v : Fin (n + 1) → TangentSpace (IB.prod IG) x,
      ∑ j, κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (n + 1)).val x v)
          ((Z i (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
        (Z i (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (n + 1)).val x v) :
    l c = SmoothForm.integralTopFormₗ o
      (adPairing κ hκ c (∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) (ξ i))) := by
  rw [adPairing_sum_baseFormSMul_ofFunction hκ (fun i ↦ ρ i) ξ c _ fun i x v ↦
    sum_baseFormSMul_funSMulₗ_adPairing_apply hκ (ρ i) (Z i) e e' c x v fun h ↦
      hc i x (hρ i (subset_tsupport _ h)) v]
  conv_lhs => rw [eq_sum_sum_baseFormSMul hκ ρ hρ Z e e' c hc]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    hl i (e j) _ ((SmoothForm.tsupport_funSMulₗ_subset_left _ _).trans (hρ i))

end Representation

end TauCeti.PrincipalBundle

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Pullback

/-!
# The Chern–Weil class does not depend on the connection

Let `P → B` be a smooth principal `G`-bundle with connection forms `A` and `A'`, and let `f` be an
invariant polynomial of degree `k` on the Lie algebra of `G`. This file proves that the Chern–Weil
forms `f(A)` and `f(A')` (`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm`) differ by the
exterior derivative of an explicit form.

Join the connections by the affine path `A_t = A + t (A' - A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.add_smul_sub`). It defines one connection form
`A + t (A' - A)` on the pullback of `P` to `B × ℝ`, where `t` is the coordinate of `ℝ`. Its
Chern–Weil form (`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilPathForm`) is a closed form on
`B × ℝ` which restricts to `f(A_t)` on the slice `B × {t}`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_slice_chernWeilPathForm`). The
**transgression form** is the integral `T(A, A') = ∫₀¹ ι_(∂ₜ) f(A + t (A' - A)) dt` of this form
over the unit interval, a form of degree `2k - 1` on `B`, and the homotopy formula gives
`d T(A, A') = f(A') - f(A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mextDerivₗ_chernWeilTransgression`).

For real-valued `f` the class of `f(A)` in de Rham cohomology
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass`) is therefore the same for all
connections (`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass_eq`).

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilPathForm`: the Chern–Weil form of the affine
  path, a closed form on `B × ℝ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilTransgression`: the transgression form.
* `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass`: the de Rham class of a Chern–Weil form.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9, Theorem 9.5 and Lemma 9.6.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)]

/-! ### The bundle over the cylinder -/

section CylinderMaps

variable (B IB) in
/-- The projection `B × ℝ → B`, as a smooth map. -/
private def cylinderProj : C^∞⟮IB.prod 𝓘(ℝ), B × ℝ; IB, B⟯ := ⟨Prod.fst, contMDiff_fst⟩

/-- The canonical map to `P` from its pullback to `B × ℝ`. -/
private def cylinderLift
    (z : ManifoldTotalSpace G ((cylinderProj B IB : B × ℝ → B) *ᵖ P)) : ManifoldTotalSpace G P :=
  ManifoldTotalSpace.homeomorph G P (Pullback.lift (cylinderProj B IB)
    ((ManifoldTotalSpace.homeomorph G ((cylinderProj B IB : B × ℝ → B) *ᵖ P)).symm z))

/-- The inclusion of `P` into its pullback to `B × ℝ` as the slice at time `t`. -/
private def cylinderSlice (t : ℝ) (x : ManifoldTotalSpace G P) :
    ManifoldTotalSpace G ((cylinderProj B IB : B × ℝ → B) *ᵖ P) :=
  ManifoldTotalSpace.homeomorph G ((cylinderProj B IB : B × ℝ → B) *ᵖ P)
    ⟨(proj G P x, t), ((ManifoldTotalSpace.homeomorph G P).symm x).snd⟩

private theorem cylinderLift_cylinderSlice (t : ℝ) (x : ManifoldTotalSpace G P) :
    cylinderLift (IB := IB) (cylinderSlice t x) = x := by
  rw [cylinderLift, cylinderSlice, Homeomorph.symm_apply_apply]
  exact (ManifoldTotalSpace.homeomorph G P).apply_symm_apply x

private theorem proj_cylinderSlice (t : ℝ) (x : ManifoldTotalSpace G P) :
    proj G ((cylinderProj B IB : B × ℝ → B) *ᵖ P) (cylinderSlice t x) = (proj G P x, t) :=
  congrArg TotalSpace.proj (Homeomorph.symm_apply_apply _ _)

private theorem cylinderSlice_homeomorph (t : ℝ) (b : B) (p : P b) :
    cylinderSlice (IB := IB) t (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) =
      ManifoldTotalSpace.homeomorph G ((cylinderProj B IB : B × ℝ → B) *ᵖ P) ⟨(b, t), p⟩ :=
  congrArg (fun q : TotalSpace G P ↦ ManifoldTotalSpace.homeomorph G
    ((cylinderProj B IB : B × ℝ → B) *ᵖ P) ⟨(q.proj, t), q.snd⟩) (Homeomorph.symm_apply_apply _ _)

private theorem cylinderSlice_smul [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] (t : ℝ)
    (g : G) (x : ManifoldTotalSpace G P) :
    cylinderSlice (IB := IB) t (op g • x) = op g • cylinderSlice (IB := IB) t x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, cylinderSlice_homeomorph, cylinderSlice_homeomorph,
    ManifoldTotalSpace.smul_homeomorph]
  rfl

variable [TopologicalSpace G] [ChartedSpace HG G]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, Nonempty (P b)]

private theorem contMDiff_cylinderLift :
    ContMDiff ((IB.prod 𝓘(ℝ)).prod IG) (IB.prod IG) ∞ (cylinderLift (G := G) (P := P) (IB := IB)) :=
  ManifoldTotalSpace.contMDiff_pullbackLift ∞ IG _ (cylinderProj B IB).contMDiff

private theorem contMDiff_cylinderSlice (t : ℝ) :
    ContMDiff (IB.prod IG) ((IB.prod 𝓘(ℝ)).prod IG) ∞
      (cylinderSlice (G := G) (P := P) (IB := IB) t) := by
  refine (ManifoldTotalSpace.contMDiff_pullback_iff (IF := IG) (cylinderProj B IB)
    (cylinderProj B IB).contMDiff).2 ⟨?_, ?_⟩
  · exact (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).prodMk contMDiff_const
  · refine contMDiff_id.congr fun x ↦ Eq.trans ?_ (cylinderLift_cylinderSlice (IB := IB) t x)
    rw [cylinderLift, cylinderSlice, Homeomorph.symm_apply_apply]

end CylinderMaps

variable [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- A tensorial form multiplied by a smooth function constant along the orbits is tensorial. -/
theorem IsAdTensorialForm.funSMulₗ {k : ℕ}
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η)
    (u : C^∞⟮IB.prod IG, ManifoldTotalSpace G P; ℝ⟯) (hu : ∀ (g : G) x, u (op g • x) = u x) :
    IsAdTensorialForm (SmoothForm.funSMulₗ u η) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    rw [SmoothForm.coe_funSMulₗ, smul_apply, hη.apply_update_rightFundamentalVectorField,
      smul_zero]
  apply_mfderiv_op_smul g x v := by
    rw [SmoothForm.coe_funSMulₗ, smul_apply, smul_apply, hη.apply_mfderiv_op_smul, hu]
    -- The adjoint action is read as a linear map of the model space.
    exact (map_smul (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ : EG →L[ℝ] EG) _ _).symm

/-- **The affine path of connections**: `A + t (A' - A)` is a connection form for every `t`. -/
theorem IsConnectionForm.add_smul_sub
    {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (t : ℝ) : IsConnectionForm (A + t • (A' - A)) :=
  hA.add_isAdTensorialForm ((hA'.isAdTensorialForm_sub hA).smul t)

/-! ### The affine path as a connection on the cylinder -/

section Cylinder

variable [∀ b, Nonempty (P b)]

variable [PrincipalBundle G P]

/-- The time coordinate on the total space of the pullback of `P` to `B × ℝ`. -/
private def cylinderTime :
    C^∞⟮(IB.prod 𝓘(ℝ)).prod IG,
      ManifoldTotalSpace G ((cylinderProj B IB : B × ℝ → B) *ᵖ P); ℝ⟯ :=
  ⟨fun z ↦ (proj G _ z).2,
    contMDiff_snd.comp (ManifoldTotalSpace.contMDiff_proj ∞ G _ (IB.prod 𝓘(ℝ)) IG)⟩

/-- The one-form `A + t (A' - A)` on the pullback of `P` to `B × ℝ`. -/
private def pathForm (A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    SmoothForm ((IB.prod 𝓘(ℝ)).prod IG)
      (ManifoldTotalSpace G ((cylinderProj B IB : B × ℝ → B) *ᵖ P)) EG 1 :=
  SmoothForm.mpullback cylinderLift contMDiff_cylinderLift A +
    SmoothForm.funSMulₗ cylinderTime
      (SmoothForm.mpullback cylinderLift contMDiff_cylinderLift A' -
        SmoothForm.mpullback cylinderLift contMDiff_cylinderLift A)

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

private theorem isConnectionForm_pathForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    IsConnectionForm (pathForm A A') := by
  have h := hA.mpullback_pullbackLift (cylinderProj B IB)
  have h' := hA'.mpullback_pullbackLift (cylinderProj B IB)
  refine h.add_isAdTensorialForm ((h'.isAdTensorialForm_sub h).funSMulₗ cylinderTime fun g x ↦ ?_)
  exact congrArg Prod.snd (ManifoldTotalSpace.proj_smul (op g) x)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- On the slice at time `t`, the path of connections is `A + t (A' - A)`. -/
private theorem mpullback_cylinderSlice_pathForm (t : ℝ) :
    SmoothForm.mpullback (cylinderSlice t) (contMDiff_cylinderSlice t) (pathForm A A') =
      A + t • (A' - A) := by
  have hlift (C : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
      SmoothForm.mpullback (cylinderSlice t) (contMDiff_cylinderSlice t)
        (SmoothForm.mpullback cylinderLift contMDiff_cylinderLift C) = C := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr (g := id) _ contMDiff_id
      (f := cylinderLift ∘ cylinderSlice t) (funext (cylinderLift_cylinderSlice t)),
      SmoothForm.mpullback_id, LinearMap.id_apply]
  have hmul (C : SmoothForm ((IB.prod 𝓘(ℝ)).prod IG)
      (ManifoldTotalSpace G ((cylinderProj B IB : B × ℝ → B) *ᵖ P)) EG 1) :
      SmoothForm.mpullback (cylinderSlice t) (contMDiff_cylinderSlice t)
          (SmoothForm.funSMulₗ cylinderTime C) =
        t • SmoothForm.mpullback (cylinderSlice t) (contMDiff_cylinderSlice t) C := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [SmoothForm.mpullback_apply, SmoothForm.coe_funSMulₗ, Submodule.coe_smul, Pi.smul_apply,
      _root_.smul_apply, _root_.smul_apply, SmoothForm.mpullback_apply]
    exact congrArg (· • _) (congrArg Prod.snd (proj_cylinderSlice (IB := IB) t x))
  rw [pathForm, map_add, hmul, map_sub, hlift, hlift]

end Cylinder

/-! ### The transgression form -/

namespace IsConnectionForm

variable [PrincipalBundle G P] [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- The **Chern–Weil form of the affine path** from `A` to `A'`: the form on `B × ℝ` which is the
Chern–Weil form of the connection `A + t (A' - A)` on the pullback of the bundle to `B × ℝ`, where
`t` is the coordinate of `ℝ`. -/
def chernWeilPathForm (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (f : Lie.invariantPolynomials IG G W k) :
    SmoothForm (IB.prod 𝓘(ℝ)) (B × ℝ) W (2 * k) :=
  have (b : B) := nonempty_fiber_of_nonempty G P b
  (isConnectionForm_pathForm hA hA').chernWeilForm hβ f

variable {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}

/-- The Chern–Weil form of the affine path from `A` to `A'` is closed on `B × ℝ`. -/
theorem isClosed_chernWeilPathForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (f : Lie.invariantPolynomials IG G W k) : (chernWeilPathForm hβ hA hA' f).IsClosed :=
  have (b : B) := nonempty_fiber_of_nonempty G P b
  (isConnectionForm_pathForm hA hA').isClosed_chernWeilForm f

/-- On the slice `B × {t}`, the Chern–Weil form of the affine path from `A` to `A'` is the
Chern–Weil form of `A + t (A' - A)`. -/
theorem mpullback_slice_chernWeilPathForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (f : Lie.invariantPolynomials IG G W k) (t : ℝ) :
    SmoothForm.mpullback (fun b : B ↦ (b, t)) (contMDiff_id.prodMk contMDiff_const)
        (chernWeilPathForm hβ hA hA' f) =
      (hA.add_smul_sub hA' t).chernWeilForm hβ f := by
  have (b : B) := nonempty_fiber_of_nonempty G P b
  have h := mpullback_cylinderSlice_pathForm (A := A) (A' := A') t
  have hc := (hA.add_smul_sub hA' t)
  simp only [← h] at hc ⊢
  exact (isConnectionForm_pathForm hA hA').mpullback_chernWeilForm (contMDiff_cylinderSlice t) _
    (proj_cylinderSlice t) hc f

/-- The **transgression form** `T(A, A') = ∫₀¹ ι_(∂ₜ) f(A + t (A' - A)) dt` between the Chern–Weil
forms of two connections, for an invariant polynomial `f` of positive degree `k + 1`: the integral
over `t ∈ [0, 1]` of the contraction with `∂ₜ` of the Chern–Weil form of the affine path
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilPathForm`). It is a `(2k + 1)`-form on the
base. -/
def chernWeilTransgression (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (f : Lie.invariantPolynomials IG G W (k + 1)) : SmoothForm IB B W (2 * k + 1) :=
  homotopyOperatorₗ (SmoothForm.mpullback (Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ))
    (contMDiff_id.prodMap contMDiff_subtypeVal_Icc) (chernWeilPathForm hβ hA hA' f))

theorem chernWeilTransgression_def (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (f : Lie.invariantPolynomials IG G W (k + 1)) :
    chernWeilTransgression hβ hA hA' f =
      homotopyOperatorₗ (SmoothForm.mpullback (Prod.map id ((↑) : Icc (0 : ℝ) 1 → ℝ))
        (contMDiff_id.prodMap contMDiff_subtypeVal_Icc) (chernWeilPathForm hβ hA hA' f)) :=
  (rfl)

/-- **Connection independence of Chern–Weil forms** (Dupont, Theorem 9.5): the Chern–Weil forms of
two connections differ by the exterior derivative of the transgression form,
`d T(A, A') = f(A') - f(A)`. -/
theorem mextDerivₗ_chernWeilTransgression [CompleteSpace W] (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (f : Lie.invariantPolynomials IG G W (k + 1)) :
    mextDerivₗ IB (2 * k + 1) (chernWeilTransgression hβ hA hA' f) =
      hA'.chernWeilForm hβ f - hA.chernWeilForm hβ f := by
  have h0 := mpullback_slice_chernWeilPathForm (hβ := hβ) hA hA' f 0
  have h1 := mpullback_slice_chernWeilPathForm (hβ := hβ) hA hA' f 1
  simp only [zero_smul, add_zero] at h0
  simp only [one_smul, add_sub_cancel] at h1
  rw [← h0, ← h1]
  refine Subtype.ext ?_
  rw [mextDerivₗ_apply, chernWeilTransgression, homotopyOperatorₗ_apply, SmoothForm.coe_mpullback,
    Submodule.coe_sub, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact mextDeriv_homotopyOperator_mpullback (k := 2 * k + 1)
    ((contMDiff_id.prodMap contMDiff_subtypeVal_Icc).of_le (mod_cast le_top))
    ((chernWeilPathForm hβ hA hA' f).isSmoothForm.of_le (by simp))
    ((SmoothForm.isClosed_def _).1 (isClosed_chernWeilPathForm hA hA' f))

/-! ### The Chern–Weil class -/

/-- The **Chern–Weil class** of a connection form `A` and a real invariant polynomial `f` of degree
`k`: the class of the closed form `f(A)` in de Rham cohomology of degree `2k`. It does not depend
on `A` (`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass_eq`). -/
def chernWeilClass (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    Lie.invariantPolynomials IG G ℝ k →ₗ[ℝ] deRhamCohomology IB B (2 * k) :=
  deRhamCohomology.mk IB (2 * k) ∘ₗ
    (hA.chernWeilForm hβ).codRestrict (closedForms IB B (2 * k))
      fun f ↦ (hA.isClosed_chernWeilForm f).mem_closedForms

theorem chernWeilClass_apply (hA : IsConnectionForm A) (f : Lie.invariantPolynomials IG G ℝ k) :
    hA.chernWeilClass hβ f =
      deRhamCohomology.mk IB (2 * k)
        ⟨hA.chernWeilForm hβ f, (hA.isClosed_chernWeilForm f).mem_closedForms⟩ := (rfl)

/-- **The Chern–Weil class does not depend on the connection** (Dupont, Theorem 9.5). -/
theorem chernWeilClass_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    hA.chernWeilClass (k := k) hβ = hA'.chernWeilClass hβ := by
  refine LinearMap.ext fun f ↦ ?_
  rw [chernWeilClass_apply, chernWeilClass_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  cases k with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot]
    refine sub_eq_zero.2 (Subtype.ext ?_)
    exact (hA.chernWeilForm_zero_val f).trans (hA'.chernWeilForm_zero_val f).symm
  | succ k =>
    exact (exactForms_succ IB (M := B) (2 * k + 1)).ge
      ⟨_, mextDerivₗ_chernWeilTransgression (hβ := hβ) hA' hA f⟩

end IsConnectionForm

end TauCeti.PrincipalBundle

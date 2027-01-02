/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Signature
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.DeRham.Harmonic.PrescribedSelfDualPart
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Topology.Algebra.Affine.Span

/-!
# The self-dual harmonic projection and the wall of a class

Let `M` be a closed oriented Riemannian manifold of dimension `2p`, `p` even and positive, and let
`φ⁺ = (φ + ⋆φ) / 2` be the self-dual part of a `p`-form. The *self-dual harmonic projection* is

`H⁺ φ = H (φ⁺)`,

for the harmonic projection `H`. It maps the `p`-forms onto the harmonic self-dual forms, whose
dimension is `b⁺`. It vanishes on `φ` exactly when `φ` is `L²`-orthogonal to the closed self-dual
forms, and exactly when `φ⁺ = (da)⁺` for some `(p - 1)`-form `a`.

The *wall* of a class `c` in `Hᵖ(M; ℝ)` is the set of `p`-forms `η` with `η⁺ = ψ⁺` for some closed
form `ψ` in `c`. It is an affine subspace for any oriented Riemannian manifold of dimension `2p`, on
any model. On a closed manifold modelled on `ℝⁿ`, for every closed `φ` in `c` it is the set where
`H⁺ (φ - η) = 0`. So its direction is the kernel of `H⁺`, and it has codimension `b⁺`. If `b⁺ > 0`
its complement is dense, and if `b⁺ > 1` its complement is path-connected, for every topology on the
smooth forms that makes them a topological vector space.

In dimension four, for the curvature class of a line bundle, this is the wall of the Seiberg–Witten
equations.

## Main definitions

* `TauCeti.selfDualHarmonicProjection`: the self-dual harmonic projection `H⁺`.
* `TauCeti.deRhamCohomology.selfDualWall`: the wall of a class.

## Main results

* `TauCeti.selfDualHarmonicProjection_surjective`: `H⁺` is onto the harmonic self-dual forms.
* `TauCeti.selfDualHarmonicProjection_eq_zero_iff`,
  `TauCeti.selfDualHarmonicProjection_eq_zero_iff_exists`: the kernel of `H⁺`.
* `TauCeti.selfDualHarmonicProjection_eq_zero_iff_inner_eq_zero`: in positive rank one,
  testing against one nonzero closed self-dual form suffices.
* `TauCeti.deRhamCohomology.mem_selfDualWall_mk_iff`: the equation of the wall.
* `TauCeti.deRhamCohomology.finrank_quotient_direction_selfDualWall`: its codimension is `b⁺`.
* `TauCeti.deRhamCohomology.dense_compl_selfDualWall`,
  `TauCeti.deRhamCohomology.isPathConnected_compl_selfDualWall`: its complement.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003, Definition 3 and Proposition 4,
  pp. 4–6.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The wall of a class -/

section Wall

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}
  (o : Manifold.Orientation I M (Fin ((k + 1) + (k + 1))))

namespace deRhamCohomology

variable (c : deRhamCohomology I M (k + 1))

/-- The **wall of a class** `c` in middle degree: the forms `η` whose self-dual part is that of
some closed form in the class `c`. -/
def selfDualWall : AffineSubspace ℝ (SmoothForm I M ℝ (k + 1)) where
  carrier := {η | ∃ ψ : closedForms I M (k + 1),
    mk I (k + 1) ψ = c ∧ SmoothForm.selfDualPart o ψ.val = SmoothForm.selfDualPart o η}
  smul_vsub_vadd_mem' t := by
    rintro _ _ _ ⟨ψ₁, h₁, e₁⟩ ⟨ψ₂, h₂, e₂⟩ ⟨ψ₃, h₃, e₃⟩
    refine ⟨t • ψ₁ + (-t) • ψ₂ + ψ₃, ?_, ?_⟩
    · rw [map_add, map_add, map_smul, map_smul, h₁, h₂, h₃]
      module
    · simp only [Submodule.coe_add, Submodule.coe_smul, vsub_eq_sub, vadd_eq_add, map_add,
        map_smul, map_sub, e₁, e₂, e₃]
      module

variable {o c} in
/-- Membership in the wall of `c`. -/
theorem mem_selfDualWall {η : SmoothForm I M ℝ (k + 1)} :
    η ∈ selfDualWall o c ↔ ∃ ψ : closedForms I M (k + 1),
      mk I (k + 1) ψ = c ∧ SmoothForm.selfDualPart o ψ.val = SmoothForm.selfDualPart o η :=
  Iff.rfl

/-- The wall of `c` contains the closed forms in the class `c`. -/
@[simp]
theorem coe_mem_selfDualWall_mk (φ : closedForms I M (k + 1)) :
    φ.val ∈ selfDualWall o (mk I (k + 1) φ) :=
  mem_selfDualWall.2 ⟨φ, rfl, rfl⟩

/-- The wall of a class is nonempty. -/
theorem selfDualWall_nonempty : (selfDualWall o c : Set (SmoothForm I M ℝ (k + 1))).Nonempty := by
  obtain ⟨φ, rfl⟩ := mk_surjective I (k + 1) c
  exact ⟨_, coe_mem_selfDualWall_mk o φ⟩

end deRhamCohomology

end Wall

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {k : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin ((k + 1) + (k + 1))))

section Projection

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] (hk : Even (k + 1))

/-- The Riemannian volume needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceSelfDualProjection :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- The **self-dual harmonic projection** `H⁺ φ = H (φ⁺)` of a middle-degree form in even degree:
the harmonic projection of the self-dual part, which is again self-dual. -/
def selfDualHarmonicProjection :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      (harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype where
  toFun φ := ⟨⟨harmonicProjection o (show k + 1 + 1 + k = (k + 1) + (k + 1) by omega) rfl
      (SmoothForm.selfDualPart o φ), harmonicProjection_mem_selfDualForms o
        (SmoothForm.selfDualPart_mem_selfDualForms o hk φ)⟩, Submodule.coe_mem _⟩
  map_add' φ ψ := by ext1; ext1; simp only [map_add, Submodule.coe_add]
  map_smul' c φ := by ext1; ext1; simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]

/-- The form underlying the self-dual harmonic projection is the harmonic projection of the
self-dual part. -/
theorem coe_selfDualHarmonicProjection (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    (selfDualHarmonicProjection o hk φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) =
      harmonicProjection o (show k + 1 + 1 + k = (k + 1) + (k + 1) by omega) rfl
        (SmoothForm.selfDualPart o φ) :=
  (rfl)

/-- The self-dual harmonic projection fixes the harmonic self-dual forms. -/
@[simp]
theorem selfDualHarmonicProjection_coe
    (γ : (harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype) :
    selfDualHarmonicProjection o hk (γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = γ := by
  ext1; ext1
  rw [coe_selfDualHarmonicProjection,
    SmoothForm.selfDualPart_eq_self_of_mem_selfDualForms o γ.val.property]
  exact coe_harmonicProjection_of_mem _ _ _ γ.property

/-- The self-dual harmonic projection only sees the self-dual part. -/
@[simp]
theorem selfDualHarmonicProjection_selfDualPart
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    selfDualHarmonicProjection o hk (SmoothForm.selfDualPart o φ) =
      selfDualHarmonicProjection o hk φ := by
  ext1; ext1
  rw [coe_selfDualHarmonicProjection, coe_selfDualHarmonicProjection,
    SmoothForm.selfDualPart_eq_self_of_mem_selfDualForms o
      (SmoothForm.selfDualPart_mem_selfDualForms o hk φ)]

/-- The self-dual harmonic projection is onto the harmonic self-dual forms. -/
theorem selfDualHarmonicProjection_surjective :
    Function.Surjective (selfDualHarmonicProjection o hk) :=
  fun γ ↦ ⟨γ, selfDualHarmonicProjection_coe o hk γ⟩

/-- **`φ` and `H⁺ φ` have the same pairing with the closed self-dual forms**:
`∫_M ⟨H⁺ φ, γ⟩ vol = ∫_M ⟨φ, γ⟩ vol`. -/
theorem integralTopForm_inner_selfDualHarmonicProjection
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1))
    {γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hγ : γ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1))
    (hγ' : γ ∈ SmoothForm.selfDualForms o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1)
        ((selfDualHarmonicProjection o hk φ :
          SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x) (γ.val x) •
            riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
        (k + 1) (φ.val x) (γ.val x) • riemannianVolumeForm o x) := by
  have hcont (α β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :=
    IsSmoothForm.continuous_alternatingFormInner (α.isSmoothForm.of_le (by simp))
      (β.isSmoothForm.of_le (by simp))
  -- `φ⁺ - H (φ⁺)` is orthogonal to the harmonic form `γ`.
  have h := integral_alternatingFormInner_sub_harmonicProjection_eq_zero o
    (show k + 1 + 1 + k = (k + 1) + (k + 1) by omega) rfl (SmoothForm.selfDualPart o φ)
    ⟨γ, (mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms o hγ').2
      ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 hγ)⟩
  rw [← integralTopForm_smul_riemannianVolumeForm o (hcont _ _) (.of_compactSpace _),
    ← coe_selfDualHarmonicProjection o hk] at h
  have hadd := SmoothForm.integralTopForm_inner_add_left o rfl
    (SmoothForm.selfDualPart o φ - selfDualHarmonicProjection o hk φ)
    (selfDualHarmonicProjection o hk φ) γ (.inr (by simp [compactlySupportedForms_eq_top]))
  rw [sub_add_cancel, h, zero_add] at hadd
  rw [← hadd]
  simp only [SmoothForm.coe_selfDualPart,
    RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms o _
      (SmoothForm.coe_mem_selfDualForms_iff.2 hγ')]

/-- **The kernel of the self-dual harmonic projection.** `H⁺ φ = 0` exactly when `φ` is
`L²`-orthogonal to the closed self-dual forms. -/
theorem selfDualHarmonicProjection_eq_zero_iff
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    selfDualHarmonicProjection o hk φ = 0 ↔
      ∀ γ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1), γ ∈ SmoothForm.selfDualForms o →
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
          (k + 1) (φ.val x) (γ.val x) • riemannianVolumeForm o x) = 0 := by
  refine ⟨fun h γ hγ hγ' ↦ ?_, fun h ↦ ?_⟩
  · rw [← integralTopForm_inner_selfDualHarmonicProjection o hk φ hγ hγ', h]
    simp only [Submodule.coe_zero, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_smul]
    exact integralTopForm_zero o
  · have : NeZero ((k + 1) + (k + 1)) := ⟨by omega⟩
    set γ := selfDualHarmonicProjection o hk φ
    have hγ := harmonicForms_le_closedForms o rfl γ.property
    have h₀ := h _ hγ γ.val.property
    rw [← integralTopForm_inner_selfDualHarmonicProjection o hk φ hγ γ.val.property] at h₀
    ext1; ext1
    exact (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o rfl
      (by simp [compactlySupportedForms_eq_top])).1 h₀

open compactlySupportedForms
open scoped InnerProductSpace

local notation "L" => (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
  (LinearEquiv.toLinearMap (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1))))

/-- When the self-dual harmonic space is a line, its projection vanishes exactly on
forms orthogonal to a single nonzero closed self-dual form. -/
theorem selfDualHarmonicProjection_eq_zero_iff_inner_eq_zero
    (hb : finrank ℝ (deRhamCohomology.selfDualClasses o) = 1)
    {γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hc : γ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1))
    (hs : γ ∈ SmoothForm.selfDualForms o) (hne : γ ≠ 0)
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    selfDualHarmonicProjection o hk α = 0 ↔ ⟪L α, L γ⟫_ℝ = 0 := by
  have pairing (δ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
        (k + 1) (α.val x) (δ.val x) • riemannianVolumeForm o x) = ⟪L α, L δ⟫_ℝ := by
    simpa only [coe_ofCompactSpace, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o
        (ofCompactSpace _ _ _ α) (ofCompactSpace _ _ _ δ)
  simp only [selfDualHarmonicProjection_eq_zero_iff, pairing]
  refine ⟨fun h ↦ h γ hc hs, fun h δ hd hδ ↦ ?_⟩
  obtain ⟨r, hr⟩ := deRhamCohomology.exists_eq_smul_of_finrank_selfDualClasses_eq_one o hb
    (γ₀ := ⟨γ, hc⟩) (γ := ⟨δ, hd⟩) hs (fun h₀ ↦ hne (congrArg Subtype.val h₀)) hδ
  have he : δ = r • γ := congrArg Subtype.val hr
  rw [he, map_smul, real_inner_smul_right, h, mul_zero]

/-- **`H⁺ φ = 0` exactly when `φ⁺` is the self-dual part of an exact form.** -/
theorem selfDualHarmonicProjection_eq_zero_iff_exists
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    selfDualHarmonicProjection o hk φ = 0 ↔
      ∃ a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        SmoothForm.selfDualPart o (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k a) =
          SmoothForm.selfDualPart o φ := by
  rw [deRhamCohomology.exists_selfDualPart_mextDerivₗ_eq_iff o
    (SmoothForm.selfDualPart_mem_selfDualForms o hk φ),
    ← selfDualHarmonicProjection_eq_zero_iff o hk, selfDualHarmonicProjection_selfDualPart]

/-- The self-dual harmonic projection kills the exact forms. -/
@[simp]
theorem selfDualHarmonicProjection_mextDerivₗ (a : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    selfDualHarmonicProjection o hk (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k a) = 0 :=
  (selfDualHarmonicProjection_eq_zero_iff_exists o hk).2 ⟨a, rfl⟩

end Projection

namespace deRhamCohomology

variable (hk : Even (k + 1)) (c : deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M (k + 1))

section Projection

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- **The wall is where the self-dual harmonic part of `φ - η` vanishes**, for any closed form `φ`
in the class. -/
theorem mem_selfDualWall_mk_iff {φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)}
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    η ∈ selfDualWall o (mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ) ↔
      selfDualHarmonicProjection o hk (φ.val - η) = 0 := by
  have hneg : selfDualHarmonicProjection o hk (φ.val - η) = 0 ↔
      selfDualHarmonicProjection o hk (η - φ.val) = 0 := by
    rw [← neg_sub η φ.val, LinearMap.map_neg, neg_eq_zero]
  rw [mem_selfDualWall, hneg, selfDualHarmonicProjection_eq_zero_iff_exists]
  constructor
  · rintro ⟨ψ, hψ, h⟩
    rw [mk_eq_mk_iff, exactForms_succ] at hψ
    obtain ⟨a, ha⟩ := hψ
    exact ⟨a, by rw [ha, map_sub, h, map_sub]⟩
  · rintro ⟨a, ha⟩
    have he : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k a ∈
        exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
      rw [exactForms_succ]; exact ⟨a, rfl⟩
    refine ⟨φ + ⟨_, exactForms_le_closedForms _ _ he⟩, ?_, ?_⟩
    · rw [mk_eq_mk_iff, Submodule.coe_add, add_sub_cancel_left]
      exact he
    · rw [Submodule.coe_add, map_add, ha, map_sub, add_sub_cancel]

/-- The direction of the wall of any class is the kernel of the self-dual harmonic projection. -/
theorem direction_selfDualWall :
    (selfDualWall o c).direction = LinearMap.ker (selfDualHarmonicProjection o hk) := by
  obtain ⟨φ, rfl⟩ := mk_surjective 𝓘(ℝ, CoordinateSpace n) (k + 1) c
  ext η
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (coe_mem_selfDualWall_mk o φ),
    mem_selfDualWall_mk_iff o hk, vadd_eq_add, sub_add_cancel_right, map_neg, neg_eq_zero,
    LinearMap.mem_ker]

end Projection

include hk in
/-- **The wall has codimension `b⁺ = dim H⁺`.** -/
theorem finrank_quotient_direction_selfDualWall :
    finrank ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) ⧸ (selfDualWall o c).direction) =
      finrank ℝ (selfDualClasses o) := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rw [direction_selfDualWall o hk, finrank_selfDualClasses]
  exact (LinearMap.quotKerEquivOfSurjective _
    (selfDualHarmonicProjection_surjective o hk)).finrank_eq

section Topology

variable [TopologicalSpace (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1))]
  [IsTopologicalAddGroup (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1))]
  [ContinuousSMul ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1))]

include hk in
/-- **A generic form is off the wall** when `b⁺ > 0`: the complement of the wall is dense, for every
vector space topology on the smooth forms. -/
theorem dense_compl_selfDualWall (hb : 0 < finrank ℝ (selfDualClasses o)) :
    Dense (selfDualWall o c : Set (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)))ᶜ := by
  refine AffineSubspace.dense_compl_of_ne_top _ fun h ↦ hb.ne' ?_
  rw [← finrank_quotient_direction_selfDualWall o hk c, h, AffineSubspace.direction_top]
  exact finrank_zero_of_subsingleton

include hk in
/-- **Forms off the wall are joined by paths off the wall** when `b⁺ > 1`, for every vector space
topology on the smooth forms. -/
theorem isPathConnected_compl_selfDualWall (hb : 1 < finrank ℝ (selfDualClasses o)) :
    IsPathConnected
      (selfDualWall o c : Set (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)))ᶜ := by
  refine AffineSubspace.isPathConnected_compl_of_one_lt_codim _ ?_
  rw [← finrank_quotient_direction_selfDualWall o hk c] at hb
  exact_mod_cast lt_rank_of_lt_finrank hb

end Topology

end deRhamCohomology

end TauCeti

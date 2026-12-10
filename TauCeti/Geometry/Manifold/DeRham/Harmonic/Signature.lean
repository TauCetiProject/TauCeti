/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.SelfDual
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.IntersectionForm
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Energy
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Self-dual harmonic forms and the signature of the intersection form

Let `M` be a compact oriented Riemannian manifold without boundary, of dimension `2p`, and let
`Q([φ], [ψ]) = ∫_M φ ∧ ψ` be the intersection form on `H^p_dR(M)`
(`TauCeti.deRhamCohomology.intersectionForm`). The classes represented by closed self-dual forms
(`TauCeti.deRhamCohomology.selfDualClasses`) and by closed anti-self-dual forms
(`TauCeti.deRhamCohomology.antiSelfDualClasses`) are the images of the self-dual and
anti-self-dual harmonic forms, `H⁺` and `H⁻`. This file proves that, for even `p`, they split the
intersection form into its positive and negative parts. On a closed oriented four-manifold this
identifies the dimension `b₂⁺` of the self-dual harmonic forms, which enters the index of the
Seiberg–Witten deformation complex, with the positive index of inertia of the intersection form.

* **The energy identity.** For a closed form `φ`,
  `Q([φ], [φ]) = ∫_M |φ⁺|² vol - ∫_M |φ⁻|² vol`
  (`TauCeti.deRhamCohomology.intersectionForm_mk_self`), by integrating the pointwise identity
  `φ ∧ φ = (|φ⁺|² - |φ⁻|²) vol` (`TauCeti.SmoothForm.integralTopForm_wedge_self`).
* **Definiteness.** Hence `Q` is positive definite on `H⁺`
  (`TauCeti.deRhamCohomology.posDef_restrict_selfDualClasses`) and negative definite on `H⁻`
  (`TauCeti.deRhamCohomology.posDef_restrict_neg_antiSelfDualClasses`), in every middle degree.
* **Orthogonality.** For even `p`, `H⁺` and `H⁻` are `Q`-orthogonal (in the namespace
  `TauCeti.deRhamCohomology`,
  `intersectionForm_eq_zero_of_mem_selfDualClasses_of_mem_antiSelfDualClasses`): the energy
  identity is additive on the sum of a self-dual and an anti-self-dual form, and `Q` is
  symmetric.
* **The splitting.** For even `p`, `H^p_dR(M) = H⁺ ⊕ H⁻`
  (`TauCeti.deRhamCohomology.isCompl_selfDualClasses_antiSelfDualClasses`): the harmonic
  representative `h` of a class splits as `h = h⁺ + h⁻`, and since the Hodge star preserves
  harmonic forms both parts are harmonic, hence closed.
* **The indices of inertia.** By Sylvester's law of inertia, the positive index of `Q` is the
  dimension of the self-dual harmonic forms
  (`TauCeti.deRhamCohomology.sigPos_intersectionForm`), and its negative index that of the
  anti-self-dual harmonic forms (`TauCeti.deRhamCohomology.sigNeg_intersectionForm`). The space
  of self-dual harmonic forms depends on the metric; its dimension does not.
* **No nonzero class with nonnegative square lies on the wall.** A class `c` with `Q(c, a) = 0`
  for every `a ∈ H⁺` and `Q(c, c) ≥ 0` is zero
  (`TauCeti.deRhamCohomology.eq_zero_of_forall_intersectionForm_eq_zero_of_nonneg`). For a
  self-dual form `a`, `∫_M l ∧ a = ∫_M ⟨l, a⟩ vol`
  (`TauCeti.SmoothForm.integralTopForm_inner_smul_riemannianVolumeForm_eq_poincarePairing`), so
  `Q(l, a) = 0` for all `a ∈ H⁺` says that the self-dual harmonic part `l⁺` of `l` vanishes. For
  the determinant class `l` of a `Spinᶜ` structure on a four-manifold this is the wall on which the
  unperturbed Seiberg–Witten equations can have reducible solutions, and a nonzero `l` with
  `l · l ≥ 0` lies off it for every metric.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press
  (1990), §1.1.
* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. R. Soc. Lond. A 362 (1978), 425–461, §1.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.deRhamCohomology

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

section Classes

variable (o : Manifold.Orientation I M (Fin (k + k)))

/-- The middle-degree de Rham classes represented by a closed self-dual form. On a compact
manifold these are the classes whose harmonic representative is self-dual, the space `H⁺`. -/
def selfDualClasses : Submodule ℝ (deRhamCohomology I M k) :=
  ((SmoothForm.selfDualForms o).comap (closedForms I M k).subtype).map (mk I k)

/-- The middle-degree de Rham classes represented by a closed anti-self-dual form. On a compact
manifold these are the classes whose harmonic representative is anti-self-dual, the space `H⁻`. -/
def antiSelfDualClasses : Submodule ℝ (deRhamCohomology I M k) :=
  ((SmoothForm.antiSelfDualForms o).comap (closedForms I M k).subtype).map (mk I k)

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
variable {o} in
theorem mem_selfDualClasses {x : deRhamCohomology I M k} :
    x ∈ selfDualClasses o ↔
      ∃ φ : closedForms I M k, φ.val ∈ SmoothForm.selfDualForms o ∧ mk I k φ = x := by
  simp [selfDualClasses]

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
variable {o} in
theorem mem_antiSelfDualClasses {x : deRhamCohomology I M k} :
    x ∈ antiSelfDualClasses o ↔
      ∃ φ : closedForms I M k, φ.val ∈ SmoothForm.antiSelfDualForms o ∧ mk I k φ = x := by
  simp [antiSelfDualClasses]

/-- **The energy identity in cohomology**: the intersection form of the class of a closed form `φ`
with itself is `∫_M |φ⁺|² vol - ∫_M |φ⁻|² vol`. -/
theorem intersectionForm_mk_self (φ : closedForms I M k) :
    intersectionForm o (mk I k φ) (mk I k φ) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.selfDualPart o φ.val).val x) ((SmoothForm.selfDualPart o φ.val).val x) •
          riemannianVolumeForm o x) -
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.antiSelfDualPart o φ.val).val x)
          ((SmoothForm.antiSelfDualPart o φ.val).val x) • riemannianVolumeForm o x) := by
  rw [intersectionForm_mk]
  exact SmoothForm.integralTopForm_wedge_self o (by simp [compactlySupportedForms_eq_top])

/-- On the class of a closed self-dual form `φ`, the intersection form is `∫_M |φ|² vol`. -/
theorem intersectionForm_mk_self_of_mem_selfDualForms {φ : closedForms I M k}
    (hφ : φ.val ∈ SmoothForm.selfDualForms o) :
    intersectionForm o (mk I k φ) (mk I k φ) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (φ.val.val x) (φ.val.val x) • riemannianVolumeForm o x) := by
  have h0 : SmoothForm.antiSelfDualPart o φ.val = 0 := by
    rwa [← LinearMap.mem_ker, SmoothForm.ker_antiSelfDualPart]
  have h1 : SmoothForm.selfDualPart o φ.val = φ.val := by
    simpa [h0] using SmoothForm.selfDualPart_add_antiSelfDualPart o φ.val
  rw [intersectionForm_mk_self, h0, h1, SmoothForm.integralTopForm_inner_zero_left, sub_zero]

/-- On the class of a closed anti-self-dual form `φ`, the intersection form is
`-∫_M |φ|² vol`. -/
theorem intersectionForm_mk_self_of_mem_antiSelfDualForms {φ : closedForms I M k}
    (hφ : φ.val ∈ SmoothForm.antiSelfDualForms o) :
    intersectionForm o (mk I k φ) (mk I k φ) =
      -integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (φ.val.val x) (φ.val.val x) • riemannianVolumeForm o x) := by
  have h0 : SmoothForm.selfDualPart o φ.val = 0 := by
    rwa [← LinearMap.mem_ker, SmoothForm.ker_selfDualPart]
  have h1 : SmoothForm.antiSelfDualPart o φ.val = φ.val := by
    simpa [h0] using SmoothForm.selfDualPart_add_antiSelfDualPart o φ.val
  rw [intersectionForm_mk_self, h0, h1, SmoothForm.integralTopForm_inner_zero_left, zero_sub]

end Classes

section Definite

variable (o : Manifold.Orientation I M (Fin ((k + 1) + (k + 1))))

omit [BoundarylessManifold I M] [T2Space M] in
/-- On a compact manifold, a nonzero smooth form has positive `L²` energy `∫_M |φ|² vol`. -/
private theorem integralTopForm_inner_self_pos {φ : SmoothForm I M ℝ (k + 1)} (hφ : φ ≠ 0) :
    0 < integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) (k + 1)
      (φ.val x) (φ.val x) • riemannianVolumeForm o x) := by
  have : NeZero ((k + 1) + (k + 1)) := ⟨by omega⟩
  refine (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _).lt_of_ne
    (Ne.symm ?_)
  rwa [ne_eq, SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o rfl
    (by simp [compactlySupportedForms_eq_top])]

/-- **The intersection form is positive definite on `H⁺`**, the classes of closed self-dual
forms: `Q([φ], [φ]) = ∫_M |φ|² vol > 0` unless `φ = 0`. -/
theorem posDef_restrict_selfDualClasses :
    ((intersectionForm o).toQuadraticMap.restrict (selfDualClasses o)).PosDef := by
  rintro ⟨x, hx⟩ hx0
  obtain ⟨φ, hφ, rfl⟩ := mem_selfDualClasses.1 hx
  rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    intersectionForm_mk_self_of_mem_selfDualForms o hφ]
  exact integralTopForm_inner_self_pos o fun h ↦ hx0 (by simp [show φ = 0 from Subtype.ext h])

/-- **The intersection form is negative definite on `H⁻`**, the classes of closed anti-self-dual
forms: `Q([φ], [φ]) = -∫_M |φ|² vol < 0` unless `φ = 0`. -/
theorem posDef_restrict_neg_antiSelfDualClasses :
    ((-(intersectionForm o).toQuadraticMap).restrict (antiSelfDualClasses o)).PosDef := by
  rintro ⟨x, hx⟩ hx0
  obtain ⟨φ, hφ, rfl⟩ := mem_antiSelfDualClasses.1 hx
  rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    intersectionForm_mk_self_of_mem_antiSelfDualForms o hφ, neg_neg]
  exact integralTopForm_inner_self_pos o fun h ↦ hx0 (by simp [show φ = 0 from Subtype.ext h])

/-- **`H⁺` and `H⁻` meet only in zero**: the intersection form is positive definite on the
first and negative definite on the second. -/
theorem disjoint_selfDualClasses_antiSelfDualClasses :
    Disjoint (selfDualClasses o) (antiSelfDualClasses o) := by
  refine Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun hx0 ↦ ?_
  have h₁ := posDef_restrict_selfDualClasses o ⟨x, hx⟩ (by simpa using hx0)
  have h₂ := posDef_restrict_neg_antiSelfDualClasses o ⟨x, hx'⟩ (by simpa using hx0)
  simp only [QuadraticMap.restrict_apply, neg_apply] at h₁ h₂
  linarith

/-- **`H⁺` and `H⁻` are orthogonal for the intersection form**, in even middle degree. The class
of the sum of a closed self-dual form `φ` and a closed anti-self-dual form `ψ` has
`Q = ∫_M |φ|² vol - ∫_M |ψ|² vol = Q([φ], [φ]) + Q([ψ], [ψ])`, so the cross terms cancel, and
they are equal since `Q` is symmetric. -/
theorem intersectionForm_eq_zero_of_mem_selfDualClasses_of_mem_antiSelfDualClasses
    (hk : Even (k + 1)) {x y : deRhamCohomology I M (k + 1)} (hx : x ∈ selfDualClasses o)
    (hy : y ∈ antiSelfDualClasses o) :
    intersectionForm o x y = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := mem_selfDualClasses.1 hx
  obtain ⟨ψ, hψ, rfl⟩ := mem_antiSelfDualClasses.1 hy
  have hφ0 : SmoothForm.antiSelfDualPart o φ.val = 0 := by
    rwa [← LinearMap.mem_ker, SmoothForm.ker_antiSelfDualPart]
  have hψ0 : SmoothForm.selfDualPart o ψ.val = 0 := by
    rwa [← LinearMap.mem_ker, SmoothForm.ker_selfDualPart]
  have hφ1 : SmoothForm.selfDualPart o φ.val = φ.val := by
    simpa [hφ0] using SmoothForm.selfDualPart_add_antiSelfDualPart o φ.val
  have hψ1 : SmoothForm.antiSelfDualPart o ψ.val = ψ.val := by
    simpa [hψ0] using SmoothForm.selfDualPart_add_antiSelfDualPart o ψ.val
  -- The energy identity for `φ + ψ`, whose self-dual part is `φ` and anti-self-dual part `ψ`.
  have hsum := intersectionForm_mk_self o (φ + ψ)
  simp only [Submodule.coe_add, map_add, hφ0, hψ0, hφ1, hψ1, add_zero, zero_add,
    LinearMap.add_apply] at hsum
  have hφφ := intersectionForm_mk_self_of_mem_selfDualForms o hφ
  have hψψ := intersectionForm_mk_self_of_mem_antiSelfDualForms o hψ
  have hsymm := (isSymm_intersectionForm o hk).eq (mk I (k + 1) ψ) (mk I (k + 1) φ)
  linarith

end Definite

end General

section Harmonic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {k : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin ((k + 1) + (k + 1))))

/-- **`H^p_dR(M) = H⁺ ⊕ H⁻` in even middle degree `p`.** The harmonic representative `h` of a
class is the sum of `h⁺ = (h + ⋆h) / 2` and `h⁻ = (h - ⋆h) / 2`, which are harmonic, since the
Hodge star preserves harmonic forms, hence closed. -/
theorem isCompl_selfDualClasses_antiSelfDualClasses (hk : Even (k + 1)) :
    IsCompl (selfDualClasses o) (antiSelfDualClasses o) := by
  refine ⟨disjoint_selfDualClasses_antiSelfDualClasses o, codisjoint_iff.2 ?_⟩
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨h, rfl⟩ := (harmonicFormsEquivDeRhamCohomology o rfl).surjective x
  have hstar := hodgeStar_mem_harmonicForms o rfl rfl h.property
  have hp : SmoothForm.selfDualPart o h.val ∈ harmonicForms o rfl := by
    rw [SmoothForm.selfDualPart_apply]
    exact Submodule.smul_mem _ _ (add_mem h.property hstar)
  have hm : SmoothForm.antiSelfDualPart o h.val ∈ harmonicForms o rfl := by
    rw [SmoothForm.antiSelfDualPart_apply]
    exact Submodule.smul_mem _ _ (sub_mem h.property hstar)
  let φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
    ⟨_, harmonicForms_le_closedForms o rfl hp⟩
  let ψ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
    ⟨_, harmonicForms_le_closedForms o rfl hm⟩
  have hx : harmonicFormsEquivDeRhamCohomology o rfl h =
      mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ + mk 𝓘(ℝ, CoordinateSpace n) (k + 1) ψ := by
    rw [← map_add, harmonicFormsEquivDeRhamCohomology_apply,
      harmonicForms.toDeRhamCohomology_apply]
    congr 1
    exact Subtype.ext (SmoothForm.selfDualPart_add_antiSelfDualPart o h.val).symm
  rw [hx]
  exact Submodule.add_mem_sup
    (mem_selfDualClasses.2 ⟨φ, SmoothForm.selfDualPart_mem_selfDualForms o hk _, rfl⟩)
    (mem_antiSelfDualClasses.2 ⟨ψ, SmoothForm.antiSelfDualPart_mem_antiSelfDualForms o hk _, rfl⟩)

/-- The classes of closed self-dual forms are the images of the self-dual harmonic forms: a closed
self-dual form is harmonic, and a harmonic form is determined by its class. -/
theorem finrank_selfDualClasses :
    finrank ℝ (selfDualClasses o) =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype) := by
  let g : (harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype →ₗ[ℝ]
      harmonicForms o rfl :=
    LinearMap.codRestrict _ ((SmoothForm.selfDualForms o).subtype ∘ₗ Submodule.subtype _)
      fun γ ↦ γ.property
  let f := harmonicForms.toDeRhamCohomology o rfl ∘ₗ g
  have hf : Function.Injective f :=
    (harmonicForms.toDeRhamCohomology_injective o rfl).comp fun γ γ' h ↦
      Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have hrange : LinearMap.range f = selfDualClasses o := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨γ, rfl⟩
      exact mem_selfDualClasses.2 ⟨⟨_, harmonicForms_le_closedForms o rfl γ.property⟩,
        γ.val.property, by simp [f, g]; rfl⟩
    · obtain ⟨φ, hφ, rfl⟩ := mem_selfDualClasses.1 hx
      have hφh : φ.val ∈ harmonicForms o rfl :=
        (mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms o hφ).2
          ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 φ.property)
      exact ⟨⟨⟨φ.val, hφ⟩, hφh⟩, by simp [f, g]; rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hf]

/-- The classes of closed anti-self-dual forms are the images of the anti-self-dual harmonic
forms. -/
theorem finrank_antiSelfDualClasses :
    finrank ℝ (antiSelfDualClasses o) =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.antiSelfDualForms o).subtype) := by
  have hS : SmoothForm.selfDualForms (-o) = SmoothForm.antiSelfDualForms o := by
    ext α
    rw [SmoothForm.mem_selfDualForms, SmoothForm.mem_antiSelfDualForms,
      SmoothForm.hodgeStar_neg_orientation, neg_eq_iff_eq_neg]
  have h := finrank_selfDualClasses (-o)
  rw [selfDualClasses, hS, harmonicForms_neg_orientation] at h
  rw [antiSelfDualClasses, h]

/-- **`b₂⁺` is the positive index of inertia of the intersection form.** In even middle degree,
the positive index of the intersection form on `H^p_dR(M)` is the dimension of the self-dual
harmonic `p`-forms, whatever the metric. -/
theorem sigPos_intersectionForm (hk : Even (k + 1)) :
    sigPos (intersectionForm o).toQuadraticMap =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype) := by
  have := finiteDimensional_deRhamCohomology o (k := k + 1) (l := k + 1) rfl
  rw [← finrank_selfDualClasses o]
  refine QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef _
    (isCompl_selfDualClasses_antiSelfDualClasses o hk) (posDef_restrict_selfDualClasses o)
    fun x hx ↦ ?_
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  have h := posDef_restrict_neg_antiSelfDualClasses o ⟨x, hx⟩ (by simpa using hx0)
  simp only [QuadraticMap.restrict_apply, neg_apply] at h
  exact (neg_pos.1 h).le

/-- **`b₂⁻` is the negative index of inertia of the intersection form.** In even middle degree,
the negative index of the intersection form on `H^p_dR(M)` is the dimension of the
anti-self-dual harmonic `p`-forms. -/
theorem sigNeg_intersectionForm (hk : Even (k + 1)) :
    sigNeg (intersectionForm o).toQuadraticMap =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.antiSelfDualForms o).subtype) := by
  have := finiteDimensional_deRhamCohomology o (k := k + 1) (l := k + 1) rfl
  rw [← finrank_antiSelfDualClasses o]
  refine QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _
    (isCompl_selfDualClasses_antiSelfDualClasses o hk).symm
    (posDef_restrict_neg_antiSelfDualClasses o) fun x hx ↦ ?_
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  exact (posDef_restrict_selfDualClasses o ⟨x, hx⟩ (by simpa using hx0)).le

/-- **A nonzero class of nonnegative square has nonzero self-dual part.** In even middle degree,
a class `c` that is `Q`-orthogonal to `H⁺` and has `Q(c, c) ≥ 0` is zero. Orthogonality to `H⁺`
is the vanishing of the self-dual harmonic part `c⁺` of `c`, so a nonzero class `c` with
`Q(c, c) ≥ 0` has `c⁺ ≠ 0` for every metric. -/
theorem eq_zero_of_forall_intersectionForm_eq_zero_of_nonneg (hk : Even (k + 1))
    {c : deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M (k + 1)}
    (hc : ∀ a ∈ selfDualClasses o, intersectionForm o c a = 0)
    (hcc : 0 ≤ intersectionForm o c c) : c = 0 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_selfDualClasses_antiSelfDualClasses o hk).sup_eq_top ▸ Submodule.mem_top (x := c))
  have hxy := intersectionForm_eq_zero_of_mem_selfDualClasses_of_mem_antiSelfDualClasses o hk hx hy
  have hyx : intersectionForm o y x = 0 := by
    rw [(isSymm_intersectionForm o hk).eq, hxy]
  -- `Q(c, x) = Q(x, x)` vanishes, so `x = 0`.
  have hx0 : x = 0 := by
    by_contra hx0
    have h := posDef_restrict_selfDualClasses o ⟨x, hx⟩ (by simpa using hx0)
    have h' := hc x hx
    simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] at h
    simp only [LinearMap.map_add₂, hyx, add_zero] at h'
    linarith
  subst hx0
  -- Then `Q(c, c) = Q(y, y) ≥ 0`, so `y = 0`.
  by_contra hy0
  have h := posDef_restrict_neg_antiSelfDualClasses o ⟨y, hy⟩ (by simpa using hy0)
  simp only [QuadraticMap.restrict_apply, neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply] at h
  simp only [zero_add] at hcc hy0
  linarith

end Harmonic

end TauCeti.deRhamCohomology

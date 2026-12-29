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
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
import TauCeti.LinearAlgebra.QuadraticForm.LightCone
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Self-dual harmonic forms and the signature of the intersection form

Let `M` be a compact oriented Riemannian manifold without boundary, of dimension `2p`,
with an arbitrary finite-dimensional real model, and let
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
* **Pairing with a closed self-dual form.** `Q([ψ], [γ]) = ∫_M ⟨ψ⁺, γ⟩ vol` for closed `ψ` and
  closed self-dual `γ`
  (`TauCeti.deRhamCohomology.intersectionForm_mk_eq_integralTopForm_inner_selfDualPart`), so
  `Q([ψ], [γ])² ≤ ∫_M |ψ⁺|² vol * Q([γ], [γ])` by Cauchy–Schwarz
  (`TauCeti.deRhamCohomology.sq_intersectionForm_mk_le_of_mem_selfDualForms`).
* **Perturbing the pairing.** For any `p`-form `η`,
  `∫_M ⟨φ - η, γ⟩ vol = Q([φ], [γ]) - ∫_M ⟨η, γ⟩ vol`
  (`TauCeti.deRhamCohomology.integralTopForm_inner_sub_eq_intersectionForm_sub`), and this has the
  sign of `Q([φ], [γ])` if `∫_M |η|² vol * Q([γ], [γ]) < Q([φ], [γ])²`
  (`TauCeti.deRhamCohomology.sign_integralTopForm_inner_sub_eq_sign_intersectionForm`).
* **Definiteness.** By the energy identity, `Q` is positive definite on `H⁺`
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
  anti-self-dual harmonic forms (`TauCeti.deRhamCohomology.sigNeg_intersectionForm`), in every
  middle degree: for odd `p` both sides vanish, since `Q` is alternating and `⋆⋆ = -1`. The space
  of self-dual harmonic forms depends on the metric; its dimension does not.
* **Orientation reversal.** Reversing the orientation negates `Q`, so it interchanges the two
  indices in every middle degree, with no metric
  (`TauCeti.deRhamCohomology.sigPos_intersectionForm_neg_orientation`,
  `TauCeti.deRhamCohomology.sigNeg_intersectionForm_neg_orientation`). In the harmonic picture,
  it preserves the harmonic forms and negates the Hodge star, interchanging `H⁺` and `H⁻`.
* **The case `b⁺ = 1`.** Every closed self-dual form is then a multiple of any given nonzero one
  (`TauCeti.deRhamCohomology.exists_eq_smul_of_finrank_selfDualClasses_eq_one`).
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

section NegOrientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] {k : ℕ}
  (o : Manifold.Orientation I M (Fin (k + k)))

/-- In odd middle degree the intersection form is alternating, so its quadratic form vanishes. -/
private theorem toQuadraticMap_intersectionForm_of_odd (hk : Odd k) :
    (intersectionForm o).toQuadraticMap = 0 := by
  ext x
  have h := intersectionForm_swap o x x
  rw [(hk.mul hk).neg_one_pow, neg_one_mul] at h
  change intersectionForm o x x = 0
  linarith

/-- **Reversing the orientation interchanges the two inertia indices** of the intersection form,
in every middle degree and with no metric, since it negates the form
(`TauCeti.deRhamCohomology.intersectionForm_neg_orientation`). In the Riemannian description of
the indices (`TauCeti.deRhamCohomology.sigPos_intersectionForm`), reversing the orientation
preserves the harmonic space and negates the Hodge star, interchanging its two eigenspaces. -/
theorem sigPos_intersectionForm_neg_orientation :
    sigPos (intersectionForm (-o)).toQuadraticMap = sigNeg (intersectionForm o).toQuadraticMap := by
  rw [intersectionForm_neg_orientation, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg]

/-- **Reversing the orientation interchanges the two inertia indices** of the intersection form,
in every middle degree and with no metric, since it negates the form
(`TauCeti.deRhamCohomology.intersectionForm_neg_orientation`). In the Riemannian description of
the indices (`TauCeti.deRhamCohomology.sigNeg_intersectionForm`), reversing the orientation
preserves the harmonic space and negates the Hodge star, interchanging its two eigenspaces. -/
theorem sigNeg_intersectionForm_neg_orientation :
    sigNeg (intersectionForm (-o)).toQuadraticMap = sigPos (intersectionForm o).toQuadraticMap := by
  rw [intersectionForm_neg_orientation, LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]

end NegOrientation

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

/-- **Closed self-dual forms when `b⁺ = 1`.** On a closed oriented Riemannian manifold, if the
classes of the closed self-dual middle-degree forms span a line, then every closed self-dual form is
a multiple of any given nonzero one. -/
theorem exists_eq_smul_of_finrank_selfDualClasses_eq_one
    (hb : Module.finrank ℝ (selfDualClasses o) = 1) {γ₀ γ : closedForms I M k}
    (hγ₀ : γ₀.val ∈ SmoothForm.selfDualForms o) (hne : γ₀ ≠ 0)
    (hγ : γ.val ∈ SmoothForm.selfDualForms o) : ∃ c : ℝ, γ = c • γ₀ := by
  -- An exact self-dual form vanishes, so the class of `γ₀` is nonzero and spans the line.
  have hv : (⟨mk I k γ₀, mem_selfDualClasses.2 ⟨γ₀, hγ₀, rfl⟩⟩ : selfDualClasses o) ≠ 0 :=
    Subtype.coe_ne_coe.1 fun h ↦ hne <| Subtype.ext <|
      SmoothForm.eq_zero_of_mem_exactForms_of_mem_selfDualForms o ((mk_eq_zero_iff I k γ₀).1 h)
        (by simp [compactlySupportedForms_eq_top]) hγ₀
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).1 hb
    ⟨mk I k γ, mem_selfDualClasses.2 ⟨γ, hγ, rfl⟩⟩
  -- The difference `γ - c • γ₀` is exact and self-dual, so it vanishes too.
  have hmk : mk I k γ = mk I k (c • γ₀) := by simpa using (congrArg Subtype.val hc).symm
  exact ⟨c, Subtype.ext <| sub_eq_zero.1 <|
    SmoothForm.eq_zero_of_mem_exactForms_of_mem_selfDualForms o ((mk_eq_mk_iff I k _ _).1 hmk)
      (by simp [compactlySupportedForms_eq_top]) (sub_mem hγ (Submodule.smul_mem _ c hγ₀))⟩

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- Reversing the orientation exchanges `H⁺` and `H⁻`. -/
@[simp]
theorem selfDualClasses_neg_orientation : selfDualClasses (-o) = antiSelfDualClasses o := by
  rw [selfDualClasses, SmoothForm.selfDualForms_neg_orientation, antiSelfDualClasses]

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- Reversing the orientation exchanges `H⁻` and `H⁺`. -/
@[simp]
theorem antiSelfDualClasses_neg_orientation : antiSelfDualClasses (-o) = selfDualClasses o := by
  rw [← selfDualClasses_neg_orientation, neg_neg]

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
  rw [intersectionForm_mk_self, SmoothForm.antiSelfDualPart_eq_zero_of_mem_selfDualForms o hφ,
    SmoothForm.selfDualPart_eq_self_of_mem_selfDualForms o hφ,
    SmoothForm.integralTopForm_inner_zero_left, sub_zero]

/-- On the class of a closed anti-self-dual form `φ`, the intersection form is
`-∫_M |φ|² vol`. -/
theorem intersectionForm_mk_self_of_mem_antiSelfDualForms {φ : closedForms I M k}
    (hφ : φ.val ∈ SmoothForm.antiSelfDualForms o) :
    intersectionForm o (mk I k φ) (mk I k φ) =
      -integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (φ.val.val x) (φ.val.val x) • riemannianVolumeForm o x) := by
  rw [intersectionForm_mk_self, SmoothForm.selfDualPart_eq_zero_of_mem_antiSelfDualForms o hφ,
    SmoothForm.antiSelfDualPart_eq_self_of_mem_antiSelfDualForms o hφ,
    SmoothForm.integralTopForm_inner_zero_left, zero_sub]

/-- **The intersection form with a closed self-dual form is the `L²` pairing with the self-dual
part**: `Q([ψ], [γ]) = ∫_M ⟨ψ⁺, γ⟩ vol` for closed `ψ` and closed self-dual `γ`. -/
theorem intersectionForm_mk_eq_integralTopForm_inner_selfDualPart (ψ : closedForms I M k)
    {γ : closedForms I M k} (hγ : γ.val ∈ SmoothForm.selfDualForms o) :
    intersectionForm o (mk I k ψ) (mk I k γ) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.selfDualPart o ψ.val).val x) (γ.val.val x) • riemannianVolumeForm o x) := by
  have hγ' := SmoothForm.coe_mem_selfDualForms_iff.2 hγ
  simp only [SmoothForm.coe_selfDualPart,
    RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms o _ hγ']
  rw [intersectionForm_mk, RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_of_mem_selfDualForms
    o _ hγ']

variable {o} {φ θ γ : closedForms I M k} {η : SmoothForm I M ℝ k}

/-- `∫_M ⟨φ - η, γ⟩ vol = Q([φ], [γ]) - ∫_M ⟨η, γ⟩ vol` for a closed form `φ`, a closed self-dual
form `γ` and any smooth form `η`, where `Q` is the intersection form. -/
theorem integralTopForm_inner_sub_eq_intersectionForm_sub
    (hγ : γ.val ∈ SmoothForm.selfDualForms o) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k ((φ.val - η).val x)
        (γ.val.val x) • riemannianVolumeForm o x) =
      intersectionForm o (mk I k φ) (mk I k γ) -
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x)
          (γ.val.val x) • riemannianVolumeForm o x) := by
  have hγc : γ.val ∈ compactlySupportedClosedForms I M k :=
    (mem_compactlySupportedClosedForms _).2
      ⟨by simp [compactlySupportedForms_eq_top], γ.property⟩
  rw [← neg_sub η, ← neg_one_smul ℝ (η - φ.val), SmoothForm.integralTopForm_inner_smul_left,
    SmoothForm.integralTopForm_inner_sub_eq_sub_poincarePairing o φ.property hγc hγ,
    ← intersectionForm_toDeRhamCohomology,
    compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk]
  ring

/-- **Small perturbations preserve the sign of the pairing with a self-dual form.** Let `φ` be a
closed form and `γ` a closed self-dual form. If `∫_M |η|² vol * Q([γ], [γ]) < Q([φ], [γ])²`, then
`∫_M ⟨φ - η, γ⟩ vol` has the sign of `Q([φ], [γ])`. -/
theorem sign_integralTopForm_inner_sub_eq_sign_intersectionForm
    (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (hη : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x) (η.val x) •
        riemannianVolumeForm o x) * intersectionForm o (mk I k γ) (mk I k γ) <
      intersectionForm o (mk I k φ) (mk I k γ) ^ 2) :
    SignType.sign (integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((φ.val - η).val x) (γ.val.val x) • riemannianVolumeForm o x)) =
      SignType.sign (intersectionForm o (mk I k φ) (mk I k γ)) := by
  rw [integralTopForm_inner_sub_eq_intersectionForm_sub hγ]
  rw [intersectionForm_mk_self_of_mem_selfDualForms o hγ] at hη
  have hcs := SmoothForm.sq_integralTopForm_inner_smul_riemannianVolumeForm_le o (α := η)
    (β := γ.val) (by simp [compactlySupportedForms_eq_top])
    (by simp [compactlySupportedForms_eq_top])
  have habs := abs_lt.1 (sq_lt_sq.1 (hcs.trans_lt hη))
  rcases lt_trichotomy (intersectionForm o (mk I k φ) (mk I k γ)) 0 with h | h | h
  · rw [abs_of_neg h] at habs
    rw [sign_neg h, sign_neg (by linarith)]
  · rw [h, abs_zero] at habs
    linarith
  · rw [abs_of_pos h] at habs
    rw [sign_pos h, sign_pos (by linarith)]

/-- **Cauchy–Schwarz for a closed form and a closed self-dual form**: the square of `Q([θ], [γ])` is
at most `∫_M |θ⁺|² vol * Q([γ], [γ])`, where `θ⁺` is the self-dual part of `θ`. -/
theorem sq_intersectionForm_mk_le_of_mem_selfDualForms (hγ : γ.val ∈ SmoothForm.selfDualForms o) :
    intersectionForm o (mk I k θ) (mk I k γ) ^ 2 ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((SmoothForm.selfDualPart o θ.val).val x) ((SmoothForm.selfDualPart o θ.val).val x) •
            riemannianVolumeForm o x) *
        intersectionForm o (mk I k γ) (mk I k γ) := by
  rw [intersectionForm_mk_eq_integralTopForm_inner_selfDualPart o θ hγ,
    intersectionForm_mk_self_of_mem_selfDualForms o hγ]
  exact SmoothForm.sq_integralTopForm_inner_smul_riemannianVolumeForm_le o
    (by simp [compactlySupportedForms_eq_top]) (by simp [compactlySupportedForms_eq_top])

end Classes

section Definite

variable (o : Manifold.Orientation I M (Fin ((k + 1) + (k + 1))))

/-- The intersection form is positive on every nonzero class of `H⁺`: `0 < Q(x, x)`. -/
theorem intersectionForm_self_pos_of_mem_selfDualClasses {x : deRhamCohomology I M (k + 1)}
    (hx : x ∈ selfDualClasses o) (hx0 : x ≠ 0) : 0 < intersectionForm o x x := by
  obtain ⟨φ, hφ, rfl⟩ := mem_selfDualClasses.1 hx
  have : NeZero ((k + 1) + (k + 1)) := ⟨by omega⟩
  rw [intersectionForm_mk_self_of_mem_selfDualForms o hφ]
  exact SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_pos o rfl
    (by simp [compactlySupportedForms_eq_top])
    fun h ↦ hx0 (by simp [show φ = 0 from Subtype.ext h])

/-- The intersection form is negative on every nonzero class of `H⁻`: `Q(x, x) < 0`. -/
theorem intersectionForm_self_neg_of_mem_antiSelfDualClasses {x : deRhamCohomology I M (k + 1)}
    (hx : x ∈ antiSelfDualClasses o) (hx0 : x ≠ 0) : intersectionForm o x x < 0 := by
  obtain ⟨φ, hφ, rfl⟩ := mem_antiSelfDualClasses.1 hx
  have : NeZero ((k + 1) + (k + 1)) := ⟨by omega⟩
  rw [intersectionForm_mk_self_of_mem_antiSelfDualForms o hφ, neg_neg_iff_pos]
  exact SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_pos o rfl
    (by simp [compactlySupportedForms_eq_top])
    fun h ↦ hx0 (by simp [show φ = 0 from Subtype.ext h])

/-- **The intersection form is positive definite on `H⁺`**, the classes of closed self-dual
forms. -/
theorem posDef_restrict_selfDualClasses :
    ((intersectionForm o).toQuadraticMap.restrict (selfDualClasses o)).PosDef := by
  rintro ⟨x, hx⟩ hx0
  rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply]
  exact intersectionForm_self_pos_of_mem_selfDualClasses o hx (by simpa using hx0)

/-- **The intersection form is negative definite on `H⁻`**, the classes of closed anti-self-dual
forms. -/
theorem posDef_restrict_neg_antiSelfDualClasses :
    ((-(intersectionForm o).toQuadraticMap).restrict (antiSelfDualClasses o)).PosDef := by
  rintro ⟨x, hx⟩ hx0
  rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, neg_pos]
  exact intersectionForm_self_neg_of_mem_antiSelfDualClasses o hx (by simpa using hx0)

/-- **`H⁺` and `H⁻` meet only in zero**, in every middle degree. -/
theorem disjoint_selfDualClasses_antiSelfDualClasses :
    Disjoint (selfDualClasses o) (antiSelfDualClasses o) :=
  Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun hx0 : x ≠ 0 ↦
    lt_asymm (intersectionForm_self_pos_of_mem_selfDualClasses o hx hx0)
      (intersectionForm_self_neg_of_mem_antiSelfDualClasses o hx' hx0)

/-- **`H⁺` and `H⁻` are orthogonal for the intersection form** in even middle degree:
`Q(x, y) = 0` for `x ∈ H⁺` and `y ∈ H⁻`. -/
theorem intersectionForm_eq_zero_of_mem_selfDualClasses_of_mem_antiSelfDualClasses
    (hk : Even (k + 1)) {x y : deRhamCohomology I M (k + 1)} (hx : x ∈ selfDualClasses o)
    (hy : y ∈ antiSelfDualClasses o) :
    intersectionForm o x y = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := mem_selfDualClasses.1 hx
  obtain ⟨ψ, hψ, rfl⟩ := mem_antiSelfDualClasses.1 hy
  -- The energy identity for `φ + ψ`, whose self-dual part is `φ` and anti-self-dual part `ψ`,
  -- gives `Q([φ + ψ], [φ + ψ]) = Q([φ], [φ]) + Q([ψ], [ψ])`, so the cross terms cancel; they are
  -- equal since `Q` is symmetric.
  have hsum := intersectionForm_mk_self o (φ + ψ)
  simp only [Submodule.coe_add, map_add,
    SmoothForm.antiSelfDualPart_eq_zero_of_mem_selfDualForms o hφ,
    SmoothForm.selfDualPart_eq_zero_of_mem_antiSelfDualForms o hψ,
    SmoothForm.selfDualPart_eq_self_of_mem_selfDualForms o hφ,
    SmoothForm.antiSelfDualPart_eq_self_of_mem_antiSelfDualForms o hψ, add_zero, zero_add,
    LinearMap.add_apply] at hsum
  have hφφ := intersectionForm_mk_self_of_mem_selfDualForms o hφ
  have hψψ := intersectionForm_mk_self_of_mem_antiSelfDualForms o hψ
  have hsymm := (isSymm_intersectionForm o hk).eq (mk I (k + 1) ψ) (mk I (k + 1) φ)
  linarith

/-- `H⁺` has the same dimension as the space of self-dual harmonic forms. -/
theorem finrank_selfDualClasses :
    finrank ℝ (selfDualClasses o) =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype) := by
  -- The de Rham class map on the self-dual harmonic forms is injective, with image `H⁺`: a closed
  -- self-dual form is harmonic.
  let g : (harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype →ₗ[ℝ]
      harmonicForms o rfl :=
    LinearMap.codRestrict _ ((SmoothForm.selfDualForms o).subtype ∘ₗ Submodule.subtype _)
      fun γ ↦ γ.property
  let f := harmonicForms.toDeRhamCohomology o rfl ∘ₗ g
  -- `g γ` is `γ` as a harmonic form (`LinearMap.codRestrict_apply`), so `f γ` is its class.
  have hf_apply (γ) : f γ = mk I (k + 1)
      ⟨γ.val.val, harmonicForms_le_closedForms o rfl γ.property⟩ :=
    harmonicForms.toDeRhamCohomology_apply o rfl (g γ)
  have hg : Function.Injective g := (LinearMap.injective_codRestrict_iff _).2 <|
    (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
  have hf : Function.Injective f := (harmonicForms.toDeRhamCohomology_injective o rfl).comp hg
  have hrange : LinearMap.range f = selfDualClasses o := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨γ, rfl⟩
      exact mem_selfDualClasses.2 ⟨⟨_, harmonicForms_le_closedForms o rfl γ.property⟩,
        γ.val.property, (hf_apply γ).symm⟩
    · obtain ⟨φ, hφ, rfl⟩ := mem_selfDualClasses.1 hx
      have hφh : φ.val ∈ harmonicForms o rfl :=
        (mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms o hφ).2
          ((mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 φ.property)
      exact ⟨⟨⟨φ.val, hφ⟩, hφh⟩, hf_apply _⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hf]

/-- `H⁻` has the same dimension as the space of anti-self-dual harmonic forms. -/
theorem finrank_antiSelfDualClasses :
    finrank ℝ (antiSelfDualClasses o) =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.antiSelfDualForms o).subtype) := by
  have h := finrank_selfDualClasses (-o)
  rwa [selfDualClasses_neg_orientation, SmoothForm.selfDualForms_neg_orientation,
    harmonicForms_neg_orientation] at h

end Definite

end General

section Harmonic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}
  (o : Manifold.Orientation I M (Fin ((k + 1) + (k + 1))))

/-- **`H^p_dR(M) = H⁺ ⊕ H⁻` in even middle degree `p`**: the classes of closed self-dual forms and
those of closed anti-self-dual forms are complementary subspaces. -/
theorem isCompl_selfDualClasses_antiSelfDualClasses (hk : Even (k + 1)) :
    IsCompl (selfDualClasses o) (antiSelfDualClasses o) := by
  refine ⟨disjoint_selfDualClasses_antiSelfDualClasses o, codisjoint_iff.2 ?_⟩
  refine eq_top_iff.2 fun x _ ↦ ?_
  -- The harmonic representative `h` of `x` is the sum of `h⁺ = (h + ⋆h) / 2` and
  -- `h⁻ = (h - ⋆h) / 2`, which are harmonic since the Hodge star preserves harmonic forms, hence
  -- closed.
  obtain ⟨h, ⟨hδ, hx⟩, -⟩ := (hodge_theorem_deRham o (k := k) (l := k + 1) rfl).2 x
  have hh : h.val ∈ harmonicForms o rfl :=
    (mem_harmonicForms_add_one_iff o rfl h.val).2
      ⟨(mem_closedForms_iff_mextDerivₗ_eq_zero I h.val).mp h.property, hδ⟩
  have hstar := hodgeStar_mem_harmonicForms o rfl rfl hh
  have hp : SmoothForm.selfDualPart o h.val ∈ harmonicForms o rfl := by
    rw [SmoothForm.selfDualPart_apply]
    exact Submodule.smul_mem _ _ (add_mem hh hstar)
  have hm : SmoothForm.antiSelfDualPart o h.val ∈ harmonicForms o rfl := by
    rw [SmoothForm.antiSelfDualPart_apply]
    exact Submodule.smul_mem _ _ (sub_mem hh hstar)
  let φ : closedForms I M (k + 1) :=
    ⟨_, harmonicForms_le_closedForms o rfl hp⟩
  let ψ : closedForms I M (k + 1) :=
    ⟨_, harmonicForms_le_closedForms o rfl hm⟩
  have hsum : φ + ψ = h :=
    Subtype.ext (SmoothForm.selfDualPart_add_antiSelfDualPart o h.val)
  rw [← hx, ← hsum, map_add]
  exact Submodule.add_mem_sup
    (mem_selfDualClasses.2 ⟨φ, SmoothForm.selfDualPart_mem_selfDualForms o hk _, rfl⟩)
    (mem_antiSelfDualClasses.2 ⟨ψ, SmoothForm.antiSelfDualPart_mem_antiSelfDualForms o hk _, rfl⟩)

/-- **`b₂⁺` is the positive index of inertia of the intersection form.** The positive index of
the intersection form on `H^p_dR(M)` is the dimension of the self-dual harmonic `p`-forms,
whatever the metric. In odd middle degree both sides vanish: the form is alternating, and
`⋆⋆ = -1` leaves no nonzero self-dual form. -/
theorem sigPos_intersectionForm :
    sigPos (intersectionForm o).toQuadraticMap =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype) := by
  rcases Nat.even_or_odd (k + 1) with hk | hk
  swap
  · -- For odd `k + 1`, `⋆⋆γ = -γ` and `⋆γ = γ` force `γ = 0`.
    have hbot : (harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype = ⊥ := by
      refine eq_bot_iff.2 ?_
      rintro ⟨γ, hγ⟩ -
      have h := SmoothForm.hodgeStar_hodgeStar o rfl rfl γ
      rw [SmoothForm.mem_selfDualForms.1 hγ, SmoothForm.mem_selfDualForms.1 hγ,
        (hk.mul hk).neg_one_pow] at h
      refine (Submodule.mem_bot ℝ).2 (Subtype.ext ?_)
      change γ = 0
      linear_combination (norm := module) (2⁻¹ : ℝ) • h
    rw [toQuadraticMap_intersectionForm_of_odd o hk, QuadraticForm.sigPos_zero, hbot, finrank_bot]
  have := o.finiteDimensional_deRhamCohomology
  rw [← finrank_selfDualClasses o]
  refine QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef _
    (isCompl_selfDualClasses_antiSelfDualClasses o hk) (posDef_restrict_selfDualClasses o)
    fun x hx ↦ ?_
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  exact (intersectionForm_self_neg_of_mem_antiSelfDualClasses o hx hx0).le

/-- **`b₂⁻` is the negative index of inertia of the intersection form.** The negative index of
the intersection form on `H^p_dR(M)` is the dimension of the anti-self-dual harmonic `p`-forms.
In odd middle degree both sides vanish: the form is alternating, and `⋆⋆ = -1` leaves no nonzero
anti-self-dual form. -/
theorem sigNeg_intersectionForm :
    sigNeg (intersectionForm o).toQuadraticMap =
      finrank ℝ ((harmonicForms o rfl).comap (SmoothForm.antiSelfDualForms o).subtype) := by
  rcases Nat.even_or_odd (k + 1) with hk | hk
  swap
  · -- For odd `k + 1`, `⋆⋆γ = -γ` and `⋆γ = -γ` force `γ = 0`.
    have hbot : (harmonicForms o rfl).comap (SmoothForm.antiSelfDualForms o).subtype = ⊥ := by
      refine eq_bot_iff.2 ?_
      rintro ⟨γ, hγ⟩ -
      have h := SmoothForm.hodgeStar_hodgeStar o rfl rfl γ
      rw [SmoothForm.mem_antiSelfDualForms.1 hγ, map_neg, SmoothForm.mem_antiSelfDualForms.1 hγ,
        (hk.mul hk).neg_one_pow] at h
      refine (Submodule.mem_bot ℝ).2 (Subtype.ext ?_)
      change γ = 0
      linear_combination (norm := module) (2⁻¹ : ℝ) • h
    rw [toQuadraticMap_intersectionForm_of_odd o hk, QuadraticForm.sigNeg_zero, hbot, finrank_bot]
  have := o.finiteDimensional_deRhamCohomology
  rw [← finrank_antiSelfDualClasses o]
  refine QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _
    (isCompl_selfDualClasses_antiSelfDualClasses o hk).symm
    (posDef_restrict_neg_antiSelfDualClasses o) fun x hx ↦ ?_
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  exact (intersectionForm_self_pos_of_mem_selfDualClasses o hx hx0).le

/-- **A class `Q`-orthogonal to `H⁺` with `Q(c, c) ≥ 0` is zero**, in even middle degree.
Informally, `Q`-orthogonality to `H⁺` says that the self-dual harmonic part of `c` vanishes, so a
nonzero class of nonnegative square has nonzero self-dual harmonic part for every metric. -/
theorem eq_zero_of_forall_intersectionForm_eq_zero_of_nonneg (hk : Even (k + 1))
    {c : deRhamCohomology I M (k + 1)}
    (hc : ∀ a ∈ selfDualClasses o, intersectionForm o c a = 0)
    (hcc : 0 ≤ intersectionForm o c c) : c = 0 := by
  have := o.finiteDimensional_deRhamCohomology
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hsymm := isSymm_intersectionForm o hk
  -- `H⁺` is a maximal positive-definite subspace for the nondegenerate form `Q`.
  refine QuadraticForm.eq_zero_of_mem_orthogonal_of_nonneg
    ((LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff hsymm).2
      (intersectionForm_nondegenerate o))
    (posDef_restrict_selfDualClasses o)
    ((sigPos_intersectionForm o).trans (finrank_selfDualClasses o).symm).le
    (LinearMap.BilinForm.mem_orthogonal_iff.2 fun a ha ↦ ?_)
    (by rwa [LinearMap.BilinMap.toQuadraticMap_apply])
  rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
    hsymm.eq a c, hc a ha, add_zero]

end Harmonic

end TauCeti.deRhamCohomology

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Diffeotopy
import TauCeti.Geometry.Manifold.Instances.Icc.Curve.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Positive Legendrian isotopies

A smooth isotopy through Legendrian embeddings into a cooriented contact manifold is positive,
nonnegative, negative or nonpositive when the contact form evaluated on the time derivative of the
motion is positive, nonnegative, negative or nonpositive at every time and every point. An isotopy
need not satisfy any of these conditions. Multiplying the contact form by a positive function
preserves all four, so they depend only on the contact structure and its coorientation. Reversing
time exchanges positive with negative and nonnegative with nonpositive isotopies. A monotone change
of time preserves nonnegative and nonpositive isotopies, and a constant isotopy at a Legendrian
embedding is both.

An ambient diffeotopy whose time slices preserve the contact structure moves Legendrian embeddings
through Legendrian embeddings. In particular, on a manifold without boundary points, a complete
Reeb flow run for duration `a` moves every Legendrian embedding through a Legendrian isotopy. The
contact form takes the constant value `a` on its time derivative, so the isotopy is positive for
`0 < a`, nonnegative for `0 ≤ a`, negative for `a < 0` and nonpositive for `a ≤ 0`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 3.22.
-/

public section

open Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

namespace SmoothIsotopy

section Velocity

variable [IsManifold I 1 M] {n : ℕ∞ω} {f g : C^n⟮J, N; I, M⟯} (F : SmoothIsotopy f g)
  (α : SmoothForm I M ℝ 1)

/-- The contact form evaluated on the time derivative of the isotopy, using the unit time
vector of the manifold with boundary `[0, 1]`. -/
noncomputable def contactVelocity (t : unitInterval) (x : N) : ℝ :=
  α.val (F (t, x)) ![mfderiv (𝓡∂ 1) I (fun s : unitInterval ↦ F (s, x)) t 1]

theorem contactVelocity_def (t : unitInterval) (x : N) :
    F.contactVelocity α t x =
      α.val (F (t, x)) ![mfderiv (𝓡∂ 1) I (fun s : unitInterval ↦ F (s, x)) t 1] :=
  (rfl)

/-- The contact velocity is multiplied pointwise when the contact form is rescaled. -/
theorem contactVelocity_of_eq_smul {β : SmoothForm I M ℝ 1} {a : M → ℝ}
    (hβ : ∀ y, β.val y = a y • α.val y) (t : unitInterval) (x : N) :
    F.contactVelocity β t x = a (F (t, x)) * F.contactVelocity α t x := by
  rw [contactVelocity, contactVelocity, hβ, _root_.smul_apply, smul_eq_mul]

/-- A constant isotopy has contact velocity zero. -/
@[simp]
theorem _root_.ContMDiffMap.contactVelocity_smoothIsotopyRefl (f : C^n⟮J, N; I, M⟯)
    (hf : Manifold.IsSmoothEmbedding J I n f) (t : unitInterval) (x : N) :
    (f.smoothIsotopyRefl hf).contactVelocity α t x = 0 := by
  have hcurve : (fun s : unitInterval ↦ f.smoothIsotopyRefl hf (s, x)) = fun _ ↦ f x :=
    funext fun s ↦ f.smoothIsotopyRefl_apply hf (s, x)
  rw [contactVelocity, hcurve, ContMDiffMap.smoothIsotopyRefl_apply, mfderiv_const, zero_apply]
  exact (α.val _).map_coord_zero 0 rfl

/-- The chain rule for the contact form on the velocity of a curve `γ` in changed time `ρ`. -/
private theorem apply_mfderiv_comp_one {γ : unitInterval → M} {ρ : unitInterval → unitInterval}
    {t : unitInterval} (hρ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) ρ t)
    (hchain : mfderiv (𝓡∂ 1) I (γ ∘ ρ) t =
      (mfderiv (𝓡∂ 1) I γ (ρ t)).comp (mfderiv (𝓡∂ 1) (𝓡∂ 1) ρ t)) :
    α.val (γ (ρ t)) ![mfderiv (𝓡∂ 1) I (γ ∘ ρ) t 1] =
      derivWithin (fun r ↦ (ρ (Set.projIcc 0 1 zero_le_one r) : ℝ)) (Set.Icc 0 1) t *
        α.val (γ (ρ t)) ![mfderiv (𝓡∂ 1) I γ (ρ t) 1] := by
  rw [hchain, ContinuousLinearMap.comp_apply, mfderiv_Icc_Icc_apply_one_eq_derivWithin_smul hρ,
    map_smul, ContinuousAlternatingMap.vecCons_smul, smul_eq_mul]

/-- A change of time `ρ` multiplies the contact velocity by the derivative of `ρ`, one-sided at the
endpoints, and reads it at the new time. -/
theorem contactVelocity_reparam (hn : 1 ≤ n)
    (ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (t : unitInterval) (x : N) :
    (F.reparam ρ h₀ h₁).contactVelocity α t x =
      derivWithin (fun r ↦ (ρ (Set.projIcc 0 1 zero_le_one r) : ℝ)) (Set.Icc 0 1) t *
        F.contactVelocity α (ρ t) x := by
  have hn0 : n ≠ 0 := (one_pos.trans_le hn).ne'
  have hρ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) ρ t := ρ.contMDiff.mdifferentiableAt hn0
  have hF : MDifferentiableAt (𝓡∂ 1) I (fun s : unitInterval ↦ F (s, x)) (ρ t) :=
    (F.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt hn0
  have hcurve : (fun s : unitInterval ↦ F.reparam ρ h₀ h₁ (s, x)) =
      (fun s : unitInterval ↦ F (s, x)) ∘ ρ :=
    funext fun s ↦ F.reparam_apply ρ h₀ h₁ (s, x)
  rw [contactVelocity, contactVelocity, hcurve, reparam_apply]
  exact apply_mfderiv_comp_one α hρ (mfderiv_comp t hF hρ)

/-- Reversing time negates the contact velocity, read at the reversed time. -/
@[simp]
theorem contactVelocity_symm (t : unitInterval) (x : N) :
    F.symm.contactVelocity α t x = -F.contactVelocity α (unitInterval.symm t) x := by
  let σ : unitInterval ≃ₘ^1⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval :=
    ⟨unitInterval.symmHomeomorph.toEquiv, unitInterval.contMDiff_symm, unitInterval.contMDiff_symm⟩
  -- Time reversal is `r ↦ 1 - r` on `[0, 1]`, with derivative `-1` also at the endpoints.
  have hderiv : derivWithin
      (fun r ↦ (unitInterval.symm (Set.projIcc 0 1 zero_le_one r) : ℝ)) (Set.Icc 0 1) t = -1 := by
    have heq : Set.EqOn (fun r ↦ (unitInterval.symm (Set.projIcc 0 1 zero_le_one r) : ℝ))
        (fun r ↦ 1 - r) (Set.Icc 0 1) := fun r hr ↦ by
      simp only [unitInterval.coe_symm_eq, Set.projIcc_of_mem zero_le_one hr]
    rw [derivWithin_congr heq (heq t.property)]
    exact ((hasDerivAt_id (t : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t t.property)
  have hcurve : (fun s : unitInterval ↦ F.symm (s, x)) =
      (fun s : unitInterval ↦ F (s, x)) ∘ unitInterval.symm :=
    funext fun s ↦ F.symm_apply (s, x)
  -- As `σ` is a diffeomorphism, the chain rule needs no differentiability of the trajectory.
  have hchain : mfderiv (𝓡∂ 1) I ((fun s : unitInterval ↦ F (s, x)) ∘ unitInterval.symm) t =
      (mfderiv (𝓡∂ 1) I (fun s : unitInterval ↦ F (s, x)) (unitInterval.symm t)).comp
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm t) :=
    (σ.isLocalDiffeomorph t).mfderiv_comp one_ne_zero _
  have hσ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm t := σ.mdifferentiable one_ne_zero t
  rw [contactVelocity, contactVelocity, hcurve, symm_apply, ← neg_one_mul, ← hderiv]
  exact apply_mfderiv_comp_one α hσ hchain

end Velocity

variable {f g : C^∞⟮J, N; I, M⟯} (F : SmoothIsotopy f g)
  [FiniteDimensional ℝ E] [IsManifold I 2 M] (α : SmoothForm I M ℝ 1)

/-- A smooth isotopy is Legendrian if each time slice embeds a Legendrian submanifold. -/
def IsLegendrian (D : (y : M) → Submodule ℝ (TangentSpace I y)) : Prop :=
  ∀ t : unitInterval, IsLegendrianEmbedding J D (fun x ↦ F (t, x))

theorem isLegendrian_iff (D : (y : M) → Submodule ℝ (TangentSpace I y)) :
    F.IsLegendrian D ↔ ∀ t : unitInterval, IsLegendrianEmbedding J D (fun x ↦ F (t, x)) :=
  Iff.rfl

/-- A constant isotopy is Legendrian exactly when it is constant at a Legendrian embedding. -/
@[simp]
theorem _root_.ContMDiffMap.isLegendrian_smoothIsotopyRefl_iff
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) {D : (y : M) → Submodule ℝ (TangentSpace I y)} :
    (f.smoothIsotopyRefl hf).IsLegendrian D ↔ IsLegendrianEmbedding J D f := by
  simp only [isLegendrian_iff, ContMDiffMap.smoothIsotopyRefl_apply, forall_const]

/-- A change of time preserves Legendrian isotopies. -/
theorem IsLegendrian.reparam {F : SmoothIsotopy f g}
    {D : (y : M) → Submodule ℝ (TangentSpace I y)} (h : F.IsLegendrian D)
    (ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    (F.reparam ρ h₀ h₁).IsLegendrian D := by
  simp only [isLegendrian_iff, reparam_apply]
  exact fun t ↦ (F.isLegendrian_iff D).1 h (ρ t)

/-- Reversing time preserves Legendrian isotopies. -/
@[simp]
theorem isLegendrian_symm_iff {D : (y : M) → Submodule ℝ (TangentSpace I y)} :
    F.symm.IsLegendrian D ↔ F.IsLegendrian D := by
  simp only [isLegendrian_iff, symm_apply]
  exact (unitInterval.symm_bijective.surjective.forall
    (p := fun t ↦ IsLegendrianEmbedding J D (fun x ↦ F (t, x)))).symm

/-- A Legendrian isotopy is positive if the contact form is positive on its time derivative. -/
def IsPositiveLegendrian : Prop :=
  F.IsLegendrian α.kerDistribution ∧ ∀ t x, 0 < F.contactVelocity α t x

/-- A Legendrian isotopy is nonnegative if the contact form is nonnegative on its time
derivative. -/
def IsNonnegativeLegendrian : Prop :=
  F.IsLegendrian α.kerDistribution ∧ ∀ t x, 0 ≤ F.contactVelocity α t x

/-- A Legendrian isotopy is negative if the contact form is negative on its time derivative. -/
def IsNegativeLegendrian : Prop :=
  F.IsLegendrian α.kerDistribution ∧ ∀ t x, F.contactVelocity α t x < 0

/-- A Legendrian isotopy is nonpositive if the contact form is nonpositive on its time
derivative. -/
def IsNonpositiveLegendrian : Prop :=
  F.IsLegendrian α.kerDistribution ∧ ∀ t x, F.contactVelocity α t x ≤ 0

theorem isPositiveLegendrian_iff :
    F.IsPositiveLegendrian α ↔
      F.IsLegendrian α.kerDistribution ∧ ∀ t x, 0 < F.contactVelocity α t x :=
  Iff.rfl

theorem isNonnegativeLegendrian_iff :
    F.IsNonnegativeLegendrian α ↔
      F.IsLegendrian α.kerDistribution ∧ ∀ t x, 0 ≤ F.contactVelocity α t x :=
  Iff.rfl

theorem isNegativeLegendrian_iff :
    F.IsNegativeLegendrian α ↔
      F.IsLegendrian α.kerDistribution ∧ ∀ t x, F.contactVelocity α t x < 0 :=
  Iff.rfl

theorem isNonpositiveLegendrian_iff :
    F.IsNonpositiveLegendrian α ↔
      F.IsLegendrian α.kerDistribution ∧ ∀ t x, F.contactVelocity α t x ≤ 0 :=
  Iff.rfl

/-- Positive Legendrian isotopies are nonnegative. -/
theorem IsPositiveLegendrian.isNonnegativeLegendrian {F : SmoothIsotopy f g}
    {α : SmoothForm I M ℝ 1} (h : F.IsPositiveLegendrian α) :
    F.IsNonnegativeLegendrian α :=
  (F.isNonnegativeLegendrian_iff α).2
    ⟨((F.isPositiveLegendrian_iff α).1 h).1,
      fun t x ↦ (((F.isPositiveLegendrian_iff α).1 h).2 t x).le⟩

/-- Negative Legendrian isotopies are nonpositive. -/
theorem IsNegativeLegendrian.isNonpositiveLegendrian {F : SmoothIsotopy f g}
    {α : SmoothForm I M ℝ 1} (h : F.IsNegativeLegendrian α) :
    F.IsNonpositiveLegendrian α :=
  (F.isNonpositiveLegendrian_iff α).2
    ⟨((F.isNegativeLegendrian_iff α).1 h).1,
      fun t x ↦ (((F.isNegativeLegendrian_iff α).1 h).2 t x).le⟩

/-- A constant isotopy is nonnegative exactly when it is constant at a Legendrian embedding. -/
@[simp]
theorem _root_.ContMDiffMap.isNonnegativeLegendrian_smoothIsotopyRefl_iff
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) :
    (f.smoothIsotopyRefl hf).IsNonnegativeLegendrian α ↔
      IsLegendrianEmbedding J α.kerDistribution f := by
  simp [isNonnegativeLegendrian_iff]

/-- A constant isotopy is nonpositive exactly when it is constant at a Legendrian embedding. -/
@[simp]
theorem _root_.ContMDiffMap.isNonpositiveLegendrian_smoothIsotopyRefl_iff
    (hf : Manifold.IsSmoothEmbedding J I ∞ f) :
    (f.smoothIsotopyRefl hf).IsNonpositiveLegendrian α ↔
      IsLegendrianEmbedding J α.kerDistribution f := by
  simp [isNonpositiveLegendrian_iff]

/-- A monotone change of time has nonnegative derivative. -/
private theorem derivWithin_projIcc_nonneg {ρ : unitInterval → unitInterval} (hρ : Monotone ρ)
    (t : unitInterval) :
    0 ≤ derivWithin (fun r ↦ (ρ (Set.projIcc 0 1 zero_le_one r) : ℝ)) (Set.Icc 0 1) t :=
  (((Subtype.val_monotone _).comp (hρ.comp (Set.monotone_projIcc _))).monotoneOn
    _).derivWithin_nonneg

/-- A monotone change of time preserves nonnegative Legendrian isotopies. -/
theorem IsNonnegativeLegendrian.reparam {F : SmoothIsotopy f g} {α : SmoothForm I M ℝ 1}
    (h : F.IsNonnegativeLegendrian α) (ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯)
    (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) (hρ : Monotone ρ) :
    (F.reparam ρ h₀ h₁).IsNonnegativeLegendrian α := by
  rw [isNonnegativeLegendrian_iff] at h ⊢
  refine ⟨h.1.reparam ρ h₀ h₁, fun t x ↦ ?_⟩
  rw [F.contactVelocity_reparam α (by simp)]
  exact mul_nonneg (derivWithin_projIcc_nonneg hρ t) (h.2 _ _)

/-- A monotone change of time preserves nonpositive Legendrian isotopies. -/
theorem IsNonpositiveLegendrian.reparam {F : SmoothIsotopy f g} {α : SmoothForm I M ℝ 1}
    (h : F.IsNonpositiveLegendrian α) (ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯)
    (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) (hρ : Monotone ρ) :
    (F.reparam ρ h₀ h₁).IsNonpositiveLegendrian α := by
  rw [isNonpositiveLegendrian_iff] at h ⊢
  refine ⟨h.1.reparam ρ h₀ h₁, fun t x ↦ ?_⟩
  rw [F.contactVelocity_reparam α (by simp)]
  exact mul_nonpos_of_nonneg_of_nonpos (derivWithin_projIcc_nonneg hρ t) (h.2 _ _)

/-- The time reversal of an isotopy is positive exactly when the isotopy is negative. -/
@[simp]
theorem isPositiveLegendrian_symm_iff :
    F.symm.IsPositiveLegendrian α ↔ F.IsNegativeLegendrian α := by
  simp only [isPositiveLegendrian_iff, isNegativeLegendrian_iff, isLegendrian_symm_iff,
    contactVelocity_symm, neg_pos]
  exact and_congr_right fun _ ↦ (unitInterval.symm_bijective.surjective.forall
    (p := fun t ↦ ∀ x, F.contactVelocity α t x < 0)).symm

/-- The time reversal of an isotopy is nonnegative exactly when the isotopy is nonpositive. -/
@[simp]
theorem isNonnegativeLegendrian_symm_iff :
    F.symm.IsNonnegativeLegendrian α ↔ F.IsNonpositiveLegendrian α := by
  simp only [isNonnegativeLegendrian_iff, isNonpositiveLegendrian_iff, isLegendrian_symm_iff,
    contactVelocity_symm, neg_nonneg]
  exact and_congr_right fun _ ↦ (unitInterval.symm_bijective.surjective.forall
    (p := fun t ↦ ∀ x, F.contactVelocity α t x ≤ 0)).symm

/-- The time reversal of an isotopy is negative exactly when the isotopy is positive. -/
@[simp]
theorem isNegativeLegendrian_symm_iff :
    F.symm.IsNegativeLegendrian α ↔ F.IsPositiveLegendrian α := by
  rw [← isPositiveLegendrian_symm_iff, symm_symm]

/-- The time reversal of an isotopy is nonpositive exactly when the isotopy is nonnegative. -/
@[simp]
theorem isNonpositiveLegendrian_symm_iff :
    F.symm.IsNonpositiveLegendrian α ↔ F.IsNonnegativeLegendrian α := by
  rw [← isNonnegativeLegendrian_symm_iff, symm_symm]

section Rescale

variable {β : SmoothForm I M ℝ 1} {a : M → ℝ}
  (ha : ∀ y, 0 < a y) (hβ : ∀ y, β.val y = a y • α.val y)

include ha hβ

/-- Positivity of a Legendrian isotopy is invariant under positive rescaling. -/
theorem isPositiveLegendrian_iff_of_eq_smul :
    F.IsPositiveLegendrian β ↔ F.IsPositiveLegendrian α := by
  simp only [isPositiveLegendrian_iff,
    SmoothForm.kerDistribution_of_eq_smul (fun y ↦ (ha y).ne') hβ,
    F.contactVelocity_of_eq_smul α hβ]
  exact and_congr Iff.rfl (forall_congr' fun t ↦ forall_congr' fun x ↦
    mul_pos_iff_of_pos_left (ha (F (t, x))))

/-- Nonnegativity of a Legendrian isotopy is invariant under positive rescaling. -/
theorem isNonnegativeLegendrian_iff_of_eq_smul :
    F.IsNonnegativeLegendrian β ↔ F.IsNonnegativeLegendrian α := by
  simp only [isNonnegativeLegendrian_iff,
    SmoothForm.kerDistribution_of_eq_smul (fun y ↦ (ha y).ne') hβ,
    F.contactVelocity_of_eq_smul α hβ]
  exact and_congr Iff.rfl (forall_congr' fun t ↦ forall_congr' fun x ↦
    mul_nonneg_iff_of_pos_left (ha (F (t, x))))

/-- Negativity of a Legendrian isotopy is invariant under positive rescaling. -/
theorem isNegativeLegendrian_iff_of_eq_smul :
    F.IsNegativeLegendrian β ↔ F.IsNegativeLegendrian α := by
  simpa only [isPositiveLegendrian_symm_iff] using
    F.symm.isPositiveLegendrian_iff_of_eq_smul α ha hβ

/-- Nonpositivity of a Legendrian isotopy is invariant under positive rescaling. -/
theorem isNonpositiveLegendrian_iff_of_eq_smul :
    F.IsNonpositiveLegendrian β ↔ F.IsNonpositiveLegendrian α := by
  simpa only [isNonnegativeLegendrian_symm_iff] using
    F.symm.isNonnegativeLegendrian_iff_of_eq_smul α ha hβ

end Rescale
end SmoothIsotopy

namespace Diffeotopy

/-- An ambient diffeotopy whose time slices preserve a contact structure `D` moves every Legendrian
embedding through Legendrian embeddings. It suffices that the differentials of the time slices
carry `D` into itself at the points of the embedded submanifold. -/
theorem isLegendrian_smoothIsotopy [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {D : (y : M) → Submodule ℝ (TangentSpace I y)} {f : C^∞⟮J, N; I, M⟯} (Φ : Diffeotopy I ∞ M)
    (hf : IsLegendrianEmbedding J D f)
    (hΦ : ∀ t x, ∀ v ∈ D (f x), mfderiv I I (Φ.timeSlice t) (f x) v ∈ D (Φ.timeSlice t (f x))) :
    (Φ.smoothIsotopy f hf.isSmoothEmbedding).IsLegendrian D := by
  rw [SmoothIsotopy.isLegendrian_iff]
  intro t
  have heq : (fun x ↦ Φ.smoothIsotopy f hf.isSmoothEmbedding (t, x)) = Φ.timeSlice t ∘ f := by
    funext x
    rw [smoothIsotopy_apply, Function.comp_apply, timeSlice_apply]
  have hslice := isSmoothEmbedding_diffeomorph_comp hf.isSmoothEmbedding (Φ.timeSlice t)
  rw [heq, isLegendrianEmbedding_iff_of_isSmoothEmbedding hslice]
  exact ⟨hf.isContactDistribution, hslice.isImmersion,
    hf.isHorizontalMap.comp_left
      (fun y ↦ (Φ.timeSlice t).contMDiff.mdifferentiable (by simp) (f y))
      (f.contMDiff.mdifferentiable (by simp)) (hΦ t),
    hf.two_mul_finrank_add_one⟩

variable [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I n M] {f : C^n⟮J, N; I, M⟯}

/-- The contact velocity of an isotopy induced on an embedding by an ambient diffeotopy is the
contact form evaluated on the ambient velocity field along the motion. -/
@[simp]
theorem contactVelocity_smoothIsotopy (hn : 1 ≤ n) (Φ : Diffeotopy I n M)
    (hf : Manifold.IsSmoothEmbedding J I n f) (α : SmoothForm I M ℝ 1)
    (t : unitInterval) (x : N) :
    (Φ.smoothIsotopy f hf).contactVelocity α t x =
      α.val (Φ (t, f x)) ![Φ.velocity t (Φ (t, f x))] := by
  have hcurve : (fun s : unitInterval ↦ Φ.smoothIsotopy f hf (s, x)) =
      fun s ↦ Φ (s, f x) :=
    funext fun s ↦ Φ.smoothIsotopy_apply f hf (s, x)
  rw [SmoothIsotopy.contactVelocity_def, smoothIsotopy_apply, hcurve,
    Φ.velocity_apply_eq_mfderiv hn]

end Diffeotopy

namespace SmoothForm.IsContactForm

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {f : C^∞⟮J, N; I, M⟯} {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
  (hc : IsCompleteVectorField α.reebVectorField)

/-- The contact velocity of the Reeb flow restricted to any embedded submanifold is its
duration, since the contact form takes the value one on the Reeb vector field. -/
@[simp high]
theorem contactVelocity_globalFlowDiffeotopy_smoothIsotopy {n : ℕ∞} (hn : 1 ≤ n)
    {f : C^n⟮J, N; I, M⟯} (hf : Manifold.IsSmoothEmbedding J I n f) (a : ℝ) (t : unitInterval)
    (x : N) :
    ((globalFlowDiffeotopy hn (hα.contMDiff_reebVectorField.of_le (mod_cast le_top)) hc
      a).smoothIsotopy f hf).contactVelocity α t x = a := by
  rw [Diffeotopy.contactVelocity_smoothIsotopy (mod_cast hn),
    Diffeotopy.velocity_globalFlowDiffeotopy,
    ContinuousAlternatingMap.vecCons_smul, hα.apply_reebVectorField, smul_eq_mul, mul_one]

/-- Every time slice of an isotopy induced by a complete Reeb flow on a Legendrian embedding
is again Legendrian. -/
theorem isLegendrian_globalFlowDiffeotopy_smoothIsotopy
    (hf : IsLegendrianEmbedding J α.kerDistribution f) (a : ℝ) :
    ((globalFlowDiffeotopy (n := ⊤) le_top hα.contMDiff_reebVectorField hc a).smoothIsotopy
      f hf.isSmoothEmbedding).IsLegendrian α.kerDistribution := by
  refine Diffeotopy.isLegendrian_smoothIsotopy _ hf fun t x v hv ↦ ?_
  rw [Diffeotopy.timeSlice_globalFlowDiffeotopy]
  exact (hα.mfderiv_flowOf_reebVectorField_mem_kerDistribution_iff
    (hc.mem_flowDomain _ _) v).2 hv

/-- Flowing a Legendrian embedding along the complete Reeb flow for positive duration gives
a positive Legendrian isotopy. -/
theorem isPositiveLegendrian_globalFlowDiffeotopy_smoothIsotopy
    (hf : IsLegendrianEmbedding J α.kerDistribution f) {a : ℝ} (ha : 0 < a) :
    ((globalFlowDiffeotopy (n := ⊤) le_top hα.contMDiff_reebVectorField hc a).smoothIsotopy
      f hf.isSmoothEmbedding).IsPositiveLegendrian α := by
  rw [SmoothIsotopy.isPositiveLegendrian_iff]
  refine ⟨hα.isLegendrian_globalFlowDiffeotopy_smoothIsotopy hc hf a, fun t x ↦ ?_⟩
  rwa [hα.contactVelocity_globalFlowDiffeotopy_smoothIsotopy hc le_top hf.isSmoothEmbedding]

/-- Flowing a Legendrian embedding along the complete Reeb flow for nonnegative duration gives
a nonnegative Legendrian isotopy. -/
theorem isNonnegativeLegendrian_globalFlowDiffeotopy_smoothIsotopy
    (hf : IsLegendrianEmbedding J α.kerDistribution f) {a : ℝ} (ha : 0 ≤ a) :
    ((globalFlowDiffeotopy (n := ⊤) le_top hα.contMDiff_reebVectorField hc a).smoothIsotopy
      f hf.isSmoothEmbedding).IsNonnegativeLegendrian α := by
  rw [SmoothIsotopy.isNonnegativeLegendrian_iff]
  refine ⟨hα.isLegendrian_globalFlowDiffeotopy_smoothIsotopy hc hf a, fun t x ↦ ?_⟩
  rwa [hα.contactVelocity_globalFlowDiffeotopy_smoothIsotopy hc le_top hf.isSmoothEmbedding]

/-- Flowing a Legendrian embedding along the complete Reeb flow for negative duration gives
a negative Legendrian isotopy. -/
theorem isNegativeLegendrian_globalFlowDiffeotopy_smoothIsotopy
    (hf : IsLegendrianEmbedding J α.kerDistribution f) {a : ℝ} (ha : a < 0) :
    ((globalFlowDiffeotopy (n := ⊤) le_top hα.contMDiff_reebVectorField hc a).smoothIsotopy
      f hf.isSmoothEmbedding).IsNegativeLegendrian α := by
  rw [SmoothIsotopy.isNegativeLegendrian_iff]
  refine ⟨hα.isLegendrian_globalFlowDiffeotopy_smoothIsotopy hc hf a, fun t x ↦ ?_⟩
  rwa [hα.contactVelocity_globalFlowDiffeotopy_smoothIsotopy hc le_top hf.isSmoothEmbedding]

/-- Flowing a Legendrian embedding along the complete Reeb flow for nonpositive duration gives
a nonpositive Legendrian isotopy. -/
theorem isNonpositiveLegendrian_globalFlowDiffeotopy_smoothIsotopy
    (hf : IsLegendrianEmbedding J α.kerDistribution f) {a : ℝ} (ha : a ≤ 0) :
    ((globalFlowDiffeotopy (n := ⊤) le_top hα.contMDiff_reebVectorField hc a).smoothIsotopy
      f hf.isSmoothEmbedding).IsNonpositiveLegendrian α := by
  rw [SmoothIsotopy.isNonpositiveLegendrian_iff]
  refine ⟨hα.isLegendrian_globalFlowDiffeotopy_smoothIsotopy hc hf a, fun t x ↦ ?_⟩
  rwa [hα.contactVelocity_globalFlowDiffeotopy_smoothIsotopy hc le_top hf.isSmoothEmbedding]

end SmoothForm.IsContactForm

end TauCeti

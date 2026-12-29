/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Module.Seminorm.Basic

/-!
# Hahn–Banach extension along embeddings and seminorm norming functionals

A continuous functional factors through a linear map which is antilipschitz with constant `K`, at
the cost of a factor `K` in norm (`AntilipschitzWith.exists_strongDual_apply_eq`). The same holds
for operators into a finite scalar supremum space
(`AntilipschitzWith.exists_continuousLinearMap_pi_apply_eq`). In particular a functional extends
along a linear isometric embedding without changing its norm
(`LinearIsometry.exists_extension_norm_eq`).
This form of Hahn–Banach allows the embedded space to be given by a map rather than a submodule,
for example when comparing injective tensor norms in different ambient spaces.

The construction applies Mathlib's `exists_extension_norm_eq` to the range of the map.
Applying the scalar extension theorem coordinatewise also extends operators into scalar-valued
`ℓ∞` without increasing their norm. For any `RCLike` seminorm `p`, equipping the space with the
induced seminormed structure yields a linear functional attaining `p a` and dominated by `p`
(`Seminorm.exists_dual_apply_eq_and_norm_le`). A vector `e` of nonzero norm is sent to `1` by a
functional of norm `‖e‖⁻¹`
(`TauCeti.exists_strongDual_apply_eq_one_norm_eq_inv_of_isRCLikeNormedField`).
-/

public section

open scoped ENNReal NNReal

namespace Submodule

variable {𝕜 X ι : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- An operator into scalar-valued `ℓ∞` extends from any subspace with the same norm. -/
theorem exists_extension_lpInfty (M : Submodule 𝕜 X)
    (f : M →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞) :
    ∃ g : X →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞,
      g ∘L M.subtypeL = f ∧ ‖g‖₊ = ‖f‖₊ := by
  have h (i : ι) : ∃ g : StrongDual 𝕜 X,
      (∀ x : M, g x = f x i) ∧ ‖g‖₊ ≤ ‖f‖₊ := by
    obtain ⟨g, hg, hnorm⟩ := _root_.exists_extension_norm_eq M
      ((lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) ∞ i) ∘L f)
    refine ⟨g, hg, ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, hnorm]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦
      (lp.norm_apply_le_norm (by simp) (f x) i).trans (f.le_opNorm x)
  choose g hg hnorm using h
  let G := ContinuousLinearMap.piLpInfty g ‖f‖₊ hnorm
  have hG : G ∘L M.subtypeL = f := by
    ext x i
    simpa [G] using hg i x
  refine ⟨G, hG, (ContinuousLinearMap.nnnorm_piLpInfty_le g ‖f‖₊ hnorm).antisymm ?_⟩
  calc
    ‖f‖₊ = ‖G ∘L M.subtypeL‖₊ := congrArg (‖·‖₊) hG.symm
    _ ≤ ‖G‖₊ := ContinuousLinearMap.opNNNorm_le_bound _ _ fun x ↦ G.le_opNNNorm x

end Submodule

namespace AntilipschitzWith

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {K : ℝ≥0} {T : E →ₗ[𝕜] F}

/-- **Hahn–Banach along an antilipschitz map.** If a linear map `T` is antilipschitz with
constant `K`, every continuous linear functional `f` on its domain factors through `T` as `g ∘ T`
with `‖g‖ ≤ K * ‖f‖`. The map `T` need not be continuous. -/
theorem exists_strongDual_apply_eq (hT : AntilipschitzWith K T) (f : StrongDual 𝕜 E) :
    ∃ g : StrongDual 𝕜 F, (∀ x, g (T x) = f x) ∧ ‖g‖ ≤ K * ‖f‖ := by
  have hf (x : E) : ‖f x‖ ≤ K * ‖f‖ * ‖T x‖ := calc
    ‖f x‖ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ ≤ ‖f‖ * (K * ‖T x‖) := by gcongr; exact ZeroHomClass.bound_of_antilipschitz T hT x
    _ = K * ‖f‖ * ‖T x‖ := by ring
  -- The functional vanishes on the kernel, so it descends to the range of `T`.
  have hker : T.ker ≤ f.toLinearMap.ker := fun x hx ↦ by
    have hx0 : T x = 0 := hx
    simpa [hx0] using hf x
  let φ : T.range →ₗ[𝕜] 𝕜 := T.ker.liftQ f.toLinearMap hker ∘ₗ T.quotKerEquivRange.symm
  have hφ (x : E) : φ ⟨T x, x, rfl⟩ = f x :=
    (congrArg (T.ker.liftQ f.toLinearMap hker)
      (T.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩)).trans (T.ker.liftQ_apply _ x)
  obtain ⟨g, hg, hnorm⟩ := _root_.exists_extension_norm_eq T.range
    (φ.mkContinuous (K * ‖f‖) (by rintro ⟨_, x, rfl⟩; rw [hφ]; exact hf x))
  exact ⟨g, fun x ↦ (hg ⟨T x, x, rfl⟩).trans (hφ x),
    hnorm.trans_le (φ.mkContinuous_norm_le (by positivity) _)⟩

/-- If a linear map `T` is antilipschitz with constant `K`, every bounded operator `f` from its
domain into a finite scalar supremum space factors through `T` as `g ∘ T` with `‖g‖ ≤ K * ‖f‖`. -/
theorem exists_continuousLinearMap_pi_apply_eq {ι : Type*} [Fintype ι]
    (hT : AntilipschitzWith K T) (f : E →L[𝕜] (ι → 𝕜)) :
    ∃ g : F →L[𝕜] (ι → 𝕜), (∀ x, g (T x) = f x) ∧ ‖g‖ ≤ K * ‖f‖ := by
  choose g hg hnorm using fun i ↦
    hT.exists_strongDual_apply_eq (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i ∘L f)
  refine ⟨ContinuousLinearMap.pi g, fun x ↦ funext fun i ↦ hg i x,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ((g i).le_opNorm y).trans ?_⟩
  gcongr
  refine (hnorm i).trans ?_
  gcongr
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦
    (norm_le_pi_norm (f x) i).trans (f.le_opNorm x)

end AntilipschitzWith

namespace LinearIsometry

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear functional extends along a linear isometric embedding with the same
operator norm. No completeness or closed-range hypothesis is required. -/
theorem exists_extension_norm_eq (i : E →ₗᵢ[𝕜] F) (f : StrongDual 𝕜 E) :
    ∃ g : StrongDual 𝕜 F, g.comp i.toContinuousLinearMap = f ∧ ‖g‖ = ‖f‖ := by
  obtain ⟨g, hg, hnorm⟩ := AntilipschitzWith.exists_strongDual_apply_eq (T := i.toLinearMap)
    i.antilipschitzWith f
  refine ⟨g, ContinuousLinearMap.ext hg, le_antisymm (by simpa using hnorm) ?_⟩
  refine f.opNorm_le_bound (norm_nonneg g) fun x ↦ ?_
  calc
    ‖f x‖ = ‖g (i x)‖ := congrArg norm (hg x).symm
    _ ≤ ‖g‖ * ‖i x‖ := g.le_opNorm _
    _ = ‖g‖ * ‖x‖ := by rw [i.norm_map]

end LinearIsometry

namespace Seminorm

/-- **Hahn–Banach norming functional for a seminorm.** For any `RCLike` seminorm `p` on a vector
space `E` and any `a : E`, there exists a linear functional `g : Module.Dual 𝕜 E` such that
`g a = p a` and `‖g y‖ ≤ p y` for all `y : E`. -/
theorem exists_dual_apply_eq_and_norm_le {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) (a : E) :
    ∃ g : Module.Dual 𝕜 E, g a = (p a : 𝕜) ∧ ∀ y, ‖g y‖ ≤ p y := by
  let : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace 𝕜 E := ⟨fun c x => by
    rw [p.norm_toSeminormedAddCommGroup, p.norm_toSeminormedAddCommGroup]
    exact (map_smul_eq_mul p c x).le⟩
  obtain ⟨g, hg_norm, hg_a⟩ := exists_dual_vector'' 𝕜 a
  refine ⟨g.toLinearMap, ?_, fun y => ?_⟩
  · exact hg_a.trans (congrArg _ (p.norm_toSeminormedAddCommGroup a))
  · rw [← p.norm_toSeminormedAddCommGroup y]
    exact (g.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hg_norm)

end Seminorm

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Hahn–Banach: a vector of nonzero norm is sent to `1` by a functional of norm `‖e‖⁻¹`. This
extends the functional `c • e ↦ c` on the line through `e` without increasing its norm. -/
theorem exists_strongDual_apply_eq_one_norm_eq_inv_of_isRCLikeNormedField {e : E}
    (he : ‖e‖ ≠ 0) :
    ∃ φ : StrongDual 𝕜 E, φ e = 1 ∧ ‖φ‖ = ‖e‖⁻¹ := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨g, hg, hge⟩ := exists_dual_vector 𝕜 e he
  refine ⟨((‖e‖⁻¹ : ℝ) : 𝕜) • g, ?_, ?_⟩
  · rw [smul_apply, hge, smul_eq_mul, ← RCLike.ofReal_mul, inv_mul_cancel₀ he,
      RCLike.ofReal_one]
  · rw [norm_smul, hg, mul_one, RCLike.norm_ofReal, abs_inv, abs_norm]

end TauCeti

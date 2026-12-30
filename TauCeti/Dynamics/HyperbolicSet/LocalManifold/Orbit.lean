/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.Rates
public import TauCeti.Dynamics.HadamardPerron.Stable
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Dynamics.HadamardPerron.OrthogonalSum

/-!
# Orbit-level Hadamard–Perron bridge for local invariant manifolds

This module supplies the algebraic and Hadamard–Perron helper lemmas used to build local stable
and unstable manifolds of a hyperbolic set along `ℤ`-orbits in linearized charts:

* `TauCeti.exists_linearIsometryEquiv_orthogonal`: orthogonal sum of linear isometries between
  complementary orthogonal decompositions of equal dimensions.
* `TauCeti.exists_equiv_extend_of_local_inv`: extends local mutual inverses on `ball 0 r_b`
  mapping into `ball 0 R` to a global bijection of a real inner product space (via
  Schröder–Bernstein).
* `TauCeti.HadamardPerron.restrictSubmoduleIsometry`: restricts a linear isometry equivalence to
  invariant submodules.
* `TauCeti.HadamardPerron.IsC1PerturbedSplit.conj_linearIsometryEquiv`: conjugates a `C¹`
  perturbed split map by a splitting-preserving linear isometry.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.congr_box`: invariance of
  `IsHadamardPerronStableFamily` under modifying the bijections outside the Hadamard–Perron box.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.conj_linearIsometryEquiv`: conjugation of a
  stable family by a sequence of splitting-preserving linear isometries.
* `TauCeti.HadamardPerron.exists_uniform_isHadamardPerronStableFamily_of_finite`: selects uniform
  `(γ, δ)` for any finite family of orthogonal decompositions and target contraction rate
  `r' ∈ (r₁, 1)`, yielding existence and uniqueness of stable families by reusing
  `TauCeti.HadamardPerron.exists_isHadamardPerronFamily_of_surjective`.
-/

public section

noncomputable section

open Function Metric Set
open scoped ContDiff NNReal

namespace TauCeti

section OrthogonalHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem norm_add_eq_of_mem_orthogonal {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] {E F : Submodule ℝ V'} (hEF : Eᗮ = F) (x : E) (y : F) :
    ‖(x : V') + (y : V')‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hy : (y : V') ∈ Eᗮ := hEF ▸ y.property
  have horth : inner ℝ (x : V') (y : V') = 0 := hy _ x.property
  rw [norm_add_sq_real, horth, mul_zero, add_zero, Submodule.norm_coe, Submodule.norm_coe]

private theorem orthogonalProjectionOnto_add_orth {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] (S : Submodule ℝ V') [S.HasOrthogonalProjection] (a : S) (b : Sᗮ) :
    S.orthogonalProjectionOnto ((a : V') + (b : V')) = a ∧
    Sᗮ.orthogonalProjectionOnto ((a : V') + (b : V')) = b :=
  ⟨by rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_eq_zero_iff.2 b.property, add_zero],
   by rw [map_add, Submodule.orthogonalProjectionOnto_eq_zero_iff.2
          (S.orthogonal_orthogonal.symm ▸ a.property),
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]⟩

private theorem orthogonalSumMap_mem {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    {E₁ : Submodule ℝ V₁} [E₁.HasOrthogonalProjection]
    {E₂ : Submodule ℝ V₂} (eE : E₁ ≃ₗᵢ[ℝ] E₂) (eF : E₁ᗮ ≃ₗᵢ[ℝ] E₂ᗮ) :
    let f (v : V₁) : V₂ :=
      (eE (E₁.orthogonalProjectionOnto v) : V₂) + eF (E₁ᗮ.orthogonalProjectionOnto v)
    (∀ u : E₁, f (u : V₁) ∈ E₂) ∧ (∀ w : E₁ᗮ, f (w : V₁) ∈ E₂ᗮ) := by
  refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · have h0 : E₁ᗮ.orthogonalProjectionOnto (u : V₁) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (E₁.orthogonal_orthogonal.symm ▸ u.property)
    change (eE (E₁.orthogonalProjectionOnto u) : V₂) + eF (E₁ᗮ.orthogonalProjectionOnto u) ∈ E₂
    rw [h0, map_zero, Submodule.coe_zero, add_zero]; exact (eE _).property
  · have h0 : E₁.orthogonalProjectionOnto (w : V₁) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.2 w.property
    change (eE (E₁.orthogonalProjectionOnto w) : V₂) + eF (E₁ᗮ.orthogonalProjectionOnto w) ∈ E₂ᗮ
    rw [h0, map_zero, Submodule.coe_zero, zero_add]; exact (eF _).property

/-- Orthogonal sum of two linear isometries between complementary orthogonal decompositions of
finite-dimensional real inner product spaces. -/
theorem exists_linearIsometryEquiv_orthogonal
    {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    {E₁ F₁ : Submodule ℝ V₁} {E₂ F₂ : Submodule ℝ V₂}
    (h1 : E₁ᗮ = F₁) (h2 : E₂ᗮ = F₂)
    (hE : Module.finrank ℝ E₁ = Module.finrank ℝ E₂)
    (hF : Module.finrank ℝ F₁ = Module.finrank ℝ F₂) :
    ∃ e : V₁ ≃ₗᵢ[ℝ] V₂,
      (∀ v : E₁, e (v : V₁) ∈ E₂) ∧ (∀ w : F₁, e (w : V₁) ∈ F₂) ∧
      (∀ v : E₂, e.symm (v : V₂) ∈ E₁) ∧ (∀ w : F₂, e.symm (w : V₂) ∈ F₁) := by
  subst h1; subst h2
  let eE : E₁ ≃ₗᵢ[ℝ] E₂ := LinearIsometryEquiv.ofFinrankEq hE
  let eF : E₁ᗮ ≃ₗᵢ[ℝ] E₂ᗮ := LinearIsometryEquiv.ofFinrankEq hF
  let fwd : V₁ →ₗ[ℝ] V₂ :=
    E₂.subtype.comp (eE.toLinearMap.comp E₁.orthogonalProjectionOnto.toLinearMap) +
    E₂ᗮ.subtype.comp (eF.toLinearMap.comp E₁ᗮ.orthogonalProjectionOnto.toLinearMap)
  let bwd : V₂ →ₗ[ℝ] V₁ :=
    E₁.subtype.comp (eE.symm.toLinearMap.comp E₂.orthogonalProjectionOnto.toLinearMap) +
    E₁ᗮ.subtype.comp (eF.symm.toLinearMap.comp E₂ᗮ.orthogonalProjectionOnto.toLinearMap)
  have hnorm (v : V₁) : ‖fwd v‖ = ‖v‖ := by
    have hsq : ‖fwd v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [show fwd v = (eE (E₁.orthogonalProjectionOnto v) : V₂) +
            eF (E₁ᗮ.orthogonalProjectionOnto v) from rfl,
        norm_add_eq_of_mem_orthogonal rfl, eE.norm_map, eF.norm_map,
        ← Submodule.norm_sq_eq_add_norm_sq_projection v E₁]
    nlinarith [norm_nonneg (fwd v), norm_nonneg v]
  have hL (v : V₁) : bwd (fwd v) = v := by
    obtain ⟨hp1, hp2⟩ := orthogonalProjectionOnto_add_orth E₂
      (eE (E₁.orthogonalProjectionOnto v)) (eF (E₁ᗮ.orthogonalProjectionOnto v))
    change (eE.symm (E₂.orthogonalProjectionOnto (fwd v)) : V₁) +
      eF.symm (E₂ᗮ.orthogonalProjectionOnto (fwd v)) = v
    rw [show fwd v = (eE (E₁.orthogonalProjectionOnto v) : V₂) +
          eF (E₁ᗮ.orthogonalProjectionOnto v) from rfl,
      hp1, hp2, eE.symm_apply_apply, eF.symm_apply_apply]
    exact E₁.starProjection_add_starProjection_orthogonal v
  have hR (v : V₂) : fwd (bwd v) = v := by
    obtain ⟨hp1, hp2⟩ := orthogonalProjectionOnto_add_orth E₁
      (eE.symm (E₂.orthogonalProjectionOnto v)) (eF.symm (E₂ᗮ.orthogonalProjectionOnto v))
    change (eE (E₁.orthogonalProjectionOnto (bwd v)) : V₂) +
      eF (E₁ᗮ.orthogonalProjectionOnto (bwd v)) = v
    rw [show bwd v = (eE.symm (E₂.orthogonalProjectionOnto v) : V₁) +
          eF.symm (E₂ᗮ.orthogonalProjectionOnto v) from rfl,
      hp1, hp2, eE.apply_symm_apply, eF.apply_symm_apply]
    exact E₂.starProjection_add_starProjection_orthogonal v
  obtain ⟨hEm, hFm⟩ := orthogonalSumMap_mem eE eF
  obtain ⟨hEm', hFm'⟩ := orthogonalSumMap_mem eE.symm eF.symm
  exact ⟨⟨⟨fwd, bwd, hL, hR⟩, hnorm⟩, hEm, hFm, hEm', hFm'⟩

/-- An explicit injection from a nontrivial real inner product space into the complement of any
open ball `ball 0 R`. -/
private theorem exists_injective_into_compl_ball [Nontrivial V] {R : ℝ} (hR : 0 < R) :
    ∃ j : V → V, Injective j ∧ ∀ v : V, j v ∉ ball (0 : V) R := by
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let u₀ : V := (‖u‖)⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have hinner_u₀ : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  let j (v : V) : V := (Real.exp (inner ℝ u₀ v) + R) • u₀ + (v - inner ℝ u₀ v • u₀)
  have hproj (v : V) : inner ℝ u₀ (j v) = Real.exp (inner ℝ u₀ v) + R := by
    simp only [j, inner_add_right, inner_sub_right, inner_smul_right, hinner_u₀, mul_one]; ring
  refine ⟨j, fun v w hvw ↦ ?_, fun v hv ↦ ?_⟩
  · have harg : inner ℝ u₀ (j v) = inner ℝ u₀ (j w) := congrArg (inner ℝ u₀) hvw
    rw [hproj v, hproj w] at harg
    have heq : inner ℝ u₀ v = inner ℝ u₀ w := Real.exp_injective (by linarith)
    have hsub : v - inner ℝ u₀ v • u₀ = w - inner ℝ u₀ w • u₀ :=
      add_left_cancel (show (Real.exp (inner ℝ u₀ v) + R) • u₀ + (v - inner ℝ u₀ v • u₀) =
        (Real.exp (inner ℝ u₀ v) + R) • u₀ + (w - inner ℝ u₀ w • u₀) by
        simpa only [j, heq] using hvw)
    rw [heq] at hsub; exact sub_left_inj.1 hsub
  · rw [mem_ball_zero_iff] at hv
    have hcs : |inner ℝ u₀ (j v)| ≤ ‖u₀‖ * ‖j v‖ := abs_real_inner_le_norm _ _
    rw [hu₀, one_mul, hproj v, abs_of_pos (by linarith [Real.exp_pos (inner ℝ u₀ v)])] at hcs
    linarith [Real.exp_pos (inner ℝ u₀ v)]

/-- Extend local mutual inverses `F, Finv` on `ball 0 r_b` mapping into `ball 0 R` (`r_b ≤ R`) to
a global bijection `Φ : V ≃ V` agreeing with `F` and `Finv` on `ball 0 r_b`. -/
theorem exists_equiv_extend_of_local_inv {r_b R : ℝ} (hR : 0 < R) (hrR : r_b ≤ R) {F Finv : V → V}
    (hF_maps : MapsTo F (ball 0 r_b) (ball 0 R))
    (hFinv_maps : MapsTo Finv (ball 0 r_b) (ball 0 R))
    (hleft : ∀ v ∈ ball (0 : V) r_b, Finv (F v) = v)
    (hright : ∀ w ∈ ball (0 : V) r_b, F (Finv w) = w) :
    ∃ Φ : V ≃ V, EqOn Φ F (ball 0 r_b) ∧ EqOn Φ.symm Finv (ball 0 r_b) := by
  by_cases hnt : Nontrivial V
  · classical
    have : Nontrivial V := hnt
    let B := ball (0 : V) r_b
    let D : Set V := B ∪ Finv '' B
    let R' : Set V := F '' B ∪ B
    have hDsub : D ⊆ ball 0 R := union_subset (ball_subset_ball hrR) (image_subset_iff.2 hFinv_maps)
    have hRsub : R' ⊆ ball 0 R := union_subset (image_subset_iff.2 hF_maps) (ball_subset_ball hrR)
    have hFD : ∀ x ∈ D, F x ∈ R' := by
      rintro x (hx | ⟨w, hw, rfl⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (by rwa [hright w hw])
    have hGR : ∀ y ∈ R', Finv y ∈ D := by
      rintro y (⟨v, hv, rfl⟩ | hy)
      · exact Or.inl (by rwa [hleft v hv])
      · exact Or.inr ⟨y, hy, rfl⟩
    let eDR : D ≃ R' :=
      ⟨fun x ↦ ⟨F x.val, hFD x.val x.property⟩, fun y ↦ ⟨Finv y.val, hGR y.val y.property⟩,
       fun x ↦ Subtype.ext (by rcases x.property with hx | ⟨w, hw, hw'⟩
                               · exact hleft x.val hx
                               · change Finv (F x.val) = x.val; rw [← hw', hright w hw]),
       fun y ↦ Subtype.ext (by rcases y.property with ⟨v, hv, hv'⟩ | hy
                               · change F (Finv y.val) = y.val; rw [← hv', hleft v hv]
                               · exact hright y.val hy)⟩
    obtain ⟨j, hj_inj, hj_out⟩ := exists_injective_into_compl_ball (V := V) hR
    have hf : Injective (fun x : (Dᶜ : Set V) ↦
        (⟨j x.val, fun hx ↦ hj_out x.val (hRsub hx)⟩ : (R'ᶜ : Set V))) :=
      fun _ _ hxy ↦ Subtype.ext (hj_inj (congrArg Subtype.val hxy))
    have hg : Injective (fun y : (R'ᶜ : Set V) ↦
        (⟨j y.val, fun hy ↦ hj_out y.val (hDsub hy)⟩ : (Dᶜ : Set V))) :=
      fun _ _ hxy ↦ Subtype.ext (hj_inj (congrArg Subtype.val hxy))
    let eC : (Dᶜ : Set V) ≃ (R'ᶜ : Set V) :=
      Equiv.ofBijective _ (Function.Embedding.schroeder_bernstein hf hg).choose_spec
    let Φ : V ≃ V := (Equiv.Set.sumCompl D).symm.trans ((Equiv.sumCongr eDR eC).trans
      (Equiv.Set.sumCompl R'))
    refine ⟨Φ, fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · change (Equiv.Set.sumCompl R') ((Equiv.sumCongr eDR eC) ((Equiv.Set.sumCompl D).symm v)) = F v
      rw [Equiv.Set.sumCompl_symm_apply_of_mem (Or.inl hv)]; rfl
    · change (Equiv.Set.sumCompl D) ((Equiv.sumCongr eDR.symm eC.symm)
        ((Equiv.Set.sumCompl R').symm w)) = Finv w
      rw [Equiv.Set.sumCompl_symm_apply_of_mem (Or.inr hw)]; rfl
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.1 hnt
    exact ⟨Equiv.refl V, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

end OrthogonalHelpers

namespace HadamardPerron

/-- Restrict a linear isometry equivalence to invariant submodules. -/
def restrictSubmoduleIsometry {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    {S₁ : Submodule ℝ V₁} {S₂ : Submodule ℝ V₂} (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (h1 : ∀ v : S₁, U (v : V₁) ∈ S₂) (h2 : ∀ v : S₂, U.symm (v : V₂) ∈ S₁) :
    S₁ ≃ₗᵢ[ℝ] S₂ where
  toFun v := ⟨U v.val, h1 v⟩
  invFun v := ⟨U.symm v.val, h2 v⟩
  left_inv v := Subtype.ext (U.symm_apply_apply v.val)
  right_inv v := Subtype.ext (U.apply_symm_apply v.val)
  map_add' _ _ := Subtype.ext (U.map_add _ _)
  map_smul' _ _ := Subtype.ext (U.map_smul _ _)
  norm_map' v := U.norm_map v.val

@[simp]
theorem coe_restrictSubmoduleIsometry_apply {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    {S₁ : Submodule ℝ V₁} {S₂ : Submodule ℝ V₂} (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (h1 : ∀ v : S₁, U (v : V₁) ∈ S₂) (h2 : ∀ v : S₂, U.symm (v : V₂) ∈ S₁) (v : S₁) :
    ((restrictSubmoduleIsometry U h1 h2 v : S₂) : V₂) = U (v : V₁) := by
  unfold restrictSubmoduleIsometry; rfl

@[simp]
theorem coe_restrictSubmoduleIsometry_symm_apply {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    {S₁ : Submodule ℝ V₁} {S₂ : Submodule ℝ V₂} (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (h1 : ∀ v : S₁, U (v : V₁) ∈ S₂) (h2 : ∀ v : S₂, U.symm (v : V₂) ∈ S₁) (v : S₂) :
    (((restrictSubmoduleIsometry U h1 h2).symm v : S₁) : V₁) = U.symm (v : V₂) := by
  unfold restrictSubmoduleIsometry; rfl

section IsometryTransport

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  {E₁ F₁ : Submodule ℝ V₁} [E₁.HasOrthogonalProjection] [F₁.HasOrthogonalProjection]
  {E₂ F₂ : Submodule ℝ V₂} [E₂.HasOrthogonalProjection] [F₂.HasOrthogonalProjection]

private theorem orthogonalProjectionOnto_conj_isometry
    (hEF₁ : E₁ᗮ = F₁) (hEF₂ : E₂ᗮ = F₂) (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁) (v : V₁) :
    E₂.orthogonalProjectionOnto (U v) =
      restrictSubmoduleIsometry U hE hE' (E₁.orthogonalProjectionOnto v) := by
  subst hEF₁; subst hEF₂
  let uE := restrictSubmoduleIsometry U hE hE'
  let uF := restrictSubmoduleIsometry U hF hF'
  have hsplit : U v = (uE (E₁.orthogonalProjectionOnto v) : V₂) +
      (uF (E₁ᗮ.orthogonalProjectionOnto v) : V₂) := by
    change U v = U (E₁.orthogonalProjectionOnto v : V₁) + U (E₁ᗮ.orthogonalProjectionOnto v : V₁)
    rw [← map_add]; congr 1
    exact (E₁.starProjection_add_starProjection_orthogonal v).symm
  rw [hsplit, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (uE _),
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (uF _).property, add_zero]

private theorem mem_hadamardPerronBox_conj_isometry
    (hEF₁ : E₁ᗮ = F₁) (hEF₂ : E₂ᗮ = F₂) (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁)
    {r : ℝ} (z : V₂) :
    z ∈ hadamardPerronBox E₂ F₂ r ↔ U.symm z ∈ hadamardPerronBox E₁ F₁ r := by
  have h1F : F₁ᗮ = E₁ := hEF₁ ▸ E₁.orthogonal_orthogonal
  have h2F : F₂ᗮ = E₂ := hEF₂ ▸ E₂.orthogonal_orthogonal
  have hpe : E₂.orthogonalProjectionOnto z =
      restrictSubmoduleIsometry U hE hE' (E₁.orthogonalProjectionOnto (U.symm z)) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      orthogonalProjectionOnto_conj_isometry hEF₁ hEF₂ U hE hF hE' hF' (U.symm z)
  have hpf : F₂.orthogonalProjectionOnto z =
      restrictSubmoduleIsometry U hF hF' (F₁.orthogonalProjectionOnto (U.symm z)) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      orthogonalProjectionOnto_conj_isometry h1F h2F U hF hE hF' hE' (U.symm z)
  simp only [mem_hadamardPerronBox, hpe, hpf, LinearIsometryEquiv.norm_map]

private theorem norm_proj_fderiv_conj_le
    (hEF₁ : E₁ᗮ = F₁) (hEF₂ : E₂ᗮ = F₂) (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁)
    {A : E₁ →L[ℝ] E₁} {δ : ℝ≥0} {r : ℝ} {f : V₁ → V₁}
    (hf : ContDiffOn ℝ 1 f (hadamardPerronBox E₁ F₁ r))
    (hA : ∀ w ∈ hadamardPerronBox E₁ F₁ r,
      ‖E₁.orthogonalProjectionOnto ∘L fderiv ℝ f w - A ∘L E₁.orthogonalProjectionOnto‖ ≤ δ)
    {z : V₂} (hz : z ∈ hadamardPerronBox E₂ F₂ r) :
    let uE := restrictSubmoduleIsometry U hE hE'
    ‖E₂.orthogonalProjectionOnto ∘L fderiv ℝ (U ∘ f ∘ U.symm) z -
      (uE.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
        uE.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        E₂.orthogonalProjectionOnto‖ ≤ δ := by
  intro uE
  have hzw : U.symm z ∈ hadamardPerronBox E₁ F₁ r :=
    (mem_hadamardPerronBox_conj_isometry hEF₁ hEF₂ U hE hF hE' hF' z).1 hz
  have hdiff := (hf.differentiableOn one_ne_zero).differentiableAt
    (isOpen_hadamardPerronBox.mem_nhds hzw)
  have hfd : fderiv ℝ (U ∘ f ∘ U.symm) z =
      U.toContinuousLinearEquiv.toContinuousLinearMap ∘L fderiv ℝ f (U.symm z) ∘L
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    (U.toContinuousLinearEquiv.hasFDerivAt.comp z
      (hdiff.hasFDerivAt.comp z U.symm.toContinuousLinearEquiv.hasFDerivAt)).fderiv
  have hproj (v : V₂) : E₂.orthogonalProjectionOnto v =
      uE (E₁.orthogonalProjectionOnto (U.symm v)) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      orthogonalProjectionOnto_conj_isometry hEF₁ hEF₂ U hE hF hE' hF' (U.symm v)
  refine ContinuousLinearMap.opNorm_le_bound _ δ.coe_nonneg fun v ↦ ?_
  have heq : (E₂.orthogonalProjectionOnto ∘L fderiv ℝ (U ∘ f ∘ U.symm) z -
      (uE.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
        uE.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        E₂.orthogonalProjectionOnto) v =
      uE ((E₁.orthogonalProjectionOnto ∘L fderiv ℝ f (U.symm z) -
        A ∘L E₁.orthogonalProjectionOnto) (U.symm v)) := by
    rw [hfd]
    change E₂.orthogonalProjectionOnto (U (fderiv ℝ f (U.symm z) (U.symm v))) -
        uE (A (uE.symm (E₂.orthogonalProjectionOnto v))) = _
    rw [orthogonalProjectionOnto_conj_isometry hEF₁ hEF₂ U hE hF hE' hF', hproj v,
      uE.symm_apply_apply, ← map_sub]
    rfl
  rw [heq, uE.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ _).trans <| by
    rw [U.symm.norm_map]; exact mul_le_mul_of_nonneg_right (hA _ hzw) (norm_nonneg v)

/-- Conjugating a `C¹` perturbed split map by a constant splitting-preserving linear isometry
preserves `IsC1PerturbedSplit` with the same constants. -/
theorem IsC1PerturbedSplit.conj_linearIsometryEquiv
    (hEF₁ : E₁ᗮ = F₁) (hEF₂ : E₂ᗮ = F₂) (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁)
    {A : E₁ →L[ℝ] E₁} {B : F₁ →L[ℝ] F₁} {μ lam : ℝ} {δ : ℝ≥0} {r : ℝ} {f : V₁ → V₁}
    (hf : IsC1PerturbedSplit E₁ F₁ A B μ lam δ r f) :
    let uE := restrictSubmoduleIsometry U hE hE'
    let uF := restrictSubmoduleIsometry U hF hF'
    IsC1PerturbedSplit E₂ F₂
      (uE.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
        uE.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (uF.toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
        uF.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      μ lam δ r (U ∘ f ∘ U.symm) := by
  intro uE uF
  have h1F : F₁ᗮ = E₁ := hEF₁ ▸ E₁.orthogonal_orthogonal
  have h2F : F₂ᗮ = E₂ := hEF₂ ▸ E₂.orthogonal_orthogonal
  have hmaps : MapsTo U.symm (hadamardPerronBox E₂ F₂ r) (hadamardPerronBox E₁ F₁ r) :=
    fun z hz ↦ (mem_hadamardPerronBox_conj_isometry hEF₁ hEF₂ U hE hF hE' hF' z).1 hz
  refine ⟨by simp [hf.map_zero], fun x ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by linarith [norm_nonneg B, hf.opNorm_le]) fun y ↦ ?_,
    U.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hf.contDiffOn.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn
        hmaps),
    fun z hz ↦ norm_proj_fderiv_conj_le hEF₁ hEF₂ U hE hF hE' hF' hf.contDiffOn
      hf.norm_fst_fderiv_sub_le hz,
    fun z hz ↦ norm_proj_fderiv_conj_le h1F h2F U hF hE hF' hE'
      (by simpa only [hadamardPerronBox_comm] using hf.contDiffOn)
      (fun w hw ↦ hf.norm_snd_fderiv_sub_le w (by simpa only [hadamardPerronBox_comm] using hw))
      (by simpa only [hadamardPerronBox_comm] using hz)⟩
  · change μ * ‖x‖ ≤ ‖uE (A (uE.symm x))‖
    rw [uE.norm_map]; simpa only [uE.symm.norm_map] using hf.le_norm_apply (uE.symm x)
  · change ‖uF (B (uF.symm y))‖ ≤ lam * ‖y‖
    rw [uF.norm_map]
    exact (ContinuousLinearMap.le_opNorm B _).trans <| by
      rw [uF.symm.norm_map]; exact mul_le_mul_of_nonneg_right hf.opNorm_le (norm_nonneg y)

omit [E₁.HasOrthogonalProjection] [F₁.HasOrthogonalProjection]
  [E₂.HasOrthogonalProjection] [F₂.HasOrthogonalProjection] in
private theorem mem_hadamardPerronGraph_conj_isometry
    {r : ℝ} {ψ : F₁ → E₁} (U : V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hF : ∀ w : F₁, U (w : V₁) ∈ F₂)
    (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (hF' : ∀ w : F₂, U.symm (w : V₂) ∈ F₁) (z : V₂) :
    z ∈ hadamardPerronGraph r
      (fun w ↦ restrictSubmoduleIsometry U hE hE'
        (ψ ((restrictSubmoduleIsometry U hF hF').symm w))) ↔
      U.symm z ∈ hadamardPerronGraph r ψ := by
  let uE := restrictSubmoduleIsometry U hE hE'
  let uF := restrictSubmoduleIsometry U hF hF'
  simp only [mem_hadamardPerronGraph]
  constructor
  · rintro ⟨w, hw, hzw⟩
    refine ⟨uF.symm w, by simpa only [uF.symm.norm_map] using hw, ?_⟩
    have h1 := congrArg U.symm hzw; rw [map_add] at h1
    have h2 : U.symm (w : V₂) = (uF.symm w : V₁) := rfl
    have h3 : U.symm (uE (ψ (uF.symm w)) : V₂) = (ψ (uF.symm w) : V₁) := U.symm_apply_apply _
    rw [h2, h3] at h1; exact h1
  · rintro ⟨w, hw, hzw⟩
    refine ⟨uF w, by simpa only [uF.norm_map] using hw, ?_⟩
    have h1 := congrArg U hzw; rw [U.apply_symm_apply, map_add] at h1
    have h2 : (uE (ψ (uF.symm (uF w))) : V₂) = U (ψ w : V₁) := by
      change U (ψ (uF.symm (uF w)) : V₁) = _; rw [uF.symm_apply_apply]
    have h3 : (uF w : V₂) = U (w : V₁) := rfl
    rw [h2, h3]; exact h1

private theorem norm_fderiv_conj_lt
    {S₁ : Submodule ℝ V₁} {T₁ : Submodule ℝ V₁} {S₂ : Submodule ℝ V₂} {T₂ : Submodule ℝ V₂}
    {r γ : ℝ} {ψ : T₁ → S₁} (uS : S₁ ≃ₗᵢ[ℝ] S₂) (uT : T₁ ≃ₗᵢ[ℝ] T₂)
    (hcd : ContDiffOn ℝ 1 ψ (ball 0 r))
    (hfd : ∀ w ∈ ball (0 : T₁) r, ‖fderiv ℝ ψ w‖ < γ)
    {w : T₂} (hw : w ∈ ball (0 : T₂) r) :
    ‖fderiv ℝ (fun u ↦ uS (ψ (uT.symm u))) w‖ < γ := by
  have hwn : uT.symm w ∈ ball (0 : T₁) r := by
    simpa only [mem_ball_zero_iff, uT.symm.norm_map] using hw
  have hdiff := (hcd.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hwn)
  have hfd_eq : fderiv ℝ (fun u ↦ uS (ψ (uT.symm u))) w =
      uS.toContinuousLinearEquiv.toContinuousLinearMap ∘L fderiv ℝ ψ (uT.symm w) ∘L
        uT.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    (uS.toContinuousLinearEquiv.hasFDerivAt.comp w
      (hdiff.hasFDerivAt.comp w uT.symm.toContinuousLinearEquiv.hasFDerivAt)).fderiv
  have hnorm : ‖fderiv ℝ (fun u ↦ uS (ψ (uT.symm u))) w‖ ≤ ‖fderiv ℝ ψ (uT.symm w)‖ := by
    rw [hfd_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ ψ (uT.symm w))) fun u ↦ ?_
    change ‖uS (fderiv ℝ ψ (uT.symm w) (uT.symm u))‖ ≤ ‖fderiv ℝ ψ (uT.symm w)‖ * ‖u‖
    rw [uS.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [uT.symm.norm_map])
  exact hnorm.trans_lt (hfd _ hwn)

/-- Two families of bijections that agree (with their inverses) on the Hadamard–Perron box share
the same stable graph families. -/
theorem IsHadamardPerronStableFamily.congr_box
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E F : Submodule ℝ V} [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (hEF : Eᗮ = F) {r γ lam' μ' : ℝ} {Φ₁ Φ₂ : ℤ → V ≃ V} {ψ : ℤ → F → E}
    (h : IsHadamardPerronStableFamily E F r γ lam' μ' Φ₁ ψ)
    (hfwd : ∀ n, EqOn (Φ₁ n) (Φ₂ n) (hadamardPerronBox E F r))
    (hrev : ∀ n, EqOn (Φ₁ n).symm (Φ₂ n).symm (hadamardPerronBox E F r)) :
    IsHadamardPerronStableFamily E F r γ lam' μ' Φ₂ ψ := by
  have hFE : Fᗮ = E := hEF ▸ E.orthogonal_orthogonal
  have hsub (n : ℤ) : hadamardPerronGraph r (ψ (n + 1)) ⊆ hadamardPerronBox E F r := by
    rw [hadamardPerronBox_comm]
    exact hadamardPerronGraph_subset_hadamardPerronBox hFE (h.mapsTo (n + 1))
  refine ⟨h.map_zero, h.contDiffOn, h.mapsTo, h.norm_fderiv_lt,
    fun n ↦ by rw [image_congr fun z hz ↦ (hrev n (hsub n hz)).symm]; exact h.symm_image_inter n,
    fun n y hy z hz hyz ↦ by
      rw [← hrev n (hsub n hy), ← hrev n (hsub n hz)]
      exact h.mul_norm_sub_lt n y hy z hz hyz,
    fun n z zs C ν hν hν' h0 hbox horb hdecay ↦
      h.mem_graph_of_forward n z zs C ν hν hν' h0 hbox
        (fun L ↦ by rw [hfwd _ (hbox L)]; exact horb L) hdecay⟩

/-- Conjugating a sequence of bijections by linear isometries preserving the orthogonal splitting
transports `IsHadamardPerronStableFamily`. -/
theorem IsHadamardPerronStableFamily.conj_linearIsometryEquiv
    (hEF₁ : E₁ᗮ = F₁) (hEF₂ : E₂ᗮ = F₂)
    {r γ lam' μ' : ℝ} {Φ : ℤ → V₁ ≃ V₁} {ψ : ℤ → F₁ → E₁}
    (U : ℤ → V₁ ≃ₗᵢ[ℝ] V₂)
    (hE : ∀ n (v : E₁), U n (v : V₁) ∈ E₂) (hF : ∀ n (w : F₁), U n (w : V₁) ∈ F₂)
    (hE' : ∀ n (v : E₂), (U n).symm (v : V₂) ∈ E₁)
    (hF' : ∀ n (w : F₂), (U n).symm (w : V₂) ∈ F₁)
    (h : IsHadamardPerronStableFamily E₁ F₁ r γ lam' μ' Φ ψ) :
    let uE (n : ℤ) := restrictSubmoduleIsometry (U n) (hE n) (hE' n)
    let uF (n : ℤ) := restrictSubmoduleIsometry (U n) (hF n) (hF' n)
    IsHadamardPerronStableFamily E₂ F₂ r γ lam' μ'
      (fun n ↦ (U n).symm.toEquiv.trans ((Φ n).trans (U (n + 1)).toEquiv))
      (fun n w ↦ uE n (ψ n ((uF n).symm w))) := by
  intro uE uF
  have hbox (n : ℤ) (z : V₂) :=
    mem_hadamardPerronBox_conj_isometry hEF₁ hEF₂ (U n) (hE n) (hF n) (hE' n) (hF' n) (r := r) z
  have hgr (n : ℤ) (z : V₂) :=
    mem_hadamardPerronGraph_conj_isometry (r := r) (ψ := ψ n) (U n) (hE n) (hF n) (hE' n) (hF' n) z
  have hgr_img (n : ℤ) : hadamardPerronGraph r (fun w ↦ uE n (ψ n ((uF n).symm w))) =
      U n '' hadamardPerronGraph r (ψ n) := by
    ext z; simp only [mem_image]
    exact ⟨fun hz ↦ ⟨(U n).symm z, (hgr n z).1 hz, (U n).apply_symm_apply z⟩,
      fun ⟨v, hv, hzv⟩ ↦ (hgr n z).2 (by rw [← hzv, (U n).symm_apply_apply]; exact hv)⟩
  refine ⟨fun n ↦ by simp [h.map_zero n],
    fun n ↦ (uE n).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((h.contDiffOn n).comp
        (uF n).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn
        fun w hw ↦ by simpa only [mem_ball_zero_iff, (uF n).symm.norm_map] using hw),
    fun n w hw ↦ mem_ball_zero_iff.2 <| by
      rw [(uE n).norm_map]
      exact mem_ball_zero_iff.1
        (h.mapsTo n (by simpa only [mem_ball_zero_iff, (uF n).symm.norm_map] using hw)),
    fun n w hw ↦ norm_fderiv_conj_lt (uE n) (uF n) (h.contDiffOn n) (h.norm_fderiv_lt n) hw,
    fun n ↦ by
      ext z
      have himg : ((U n).symm.toEquiv.trans ((Φ n).trans (U (n + 1)).toEquiv)).symm ''
          hadamardPerronGraph r (fun w ↦ uE (n + 1) (ψ (n + 1) ((uF (n + 1)).symm w))) =
          U n '' ((Φ n).symm '' hadamardPerronGraph r (ψ (n + 1))) := by
        rw [hgr_img (n + 1), image_image, image_image]; exact image_congr fun v _ ↦ by simp
      rw [himg, mem_inter_iff, hbox n z, hgr n z]
      have heq := Set.ext_iff.1 (h.symm_image_inter n) ((U n).symm z)
      rw [mem_inter_iff] at heq
      exact ⟨fun ⟨⟨v, hv, hzv⟩, hb⟩ ↦ heq.1 ⟨by rwa [← hzv, (U n).symm_apply_apply], hb⟩,
        fun hz ↦ let ⟨⟨v, hv, hvz⟩, hb⟩ := heq.2 hz
          ⟨⟨(Φ n).symm v, ⟨v, hv, rfl⟩, by rw [hvz, (U n).apply_symm_apply]⟩, hb⟩⟩,
    fun n y hy z hz hyz ↦ by
      have hsub (w : V₂) : ((U n).symm.toEquiv.trans ((Φ n).trans (U (n + 1)).toEquiv)).symm w =
          U n ((Φ n).symm ((U (n + 1)).symm w)) := by simp
      rw [hsub y, hsub z, ← map_sub, (U n).norm_map, ← (U (n + 1)).symm.norm_map (y - z), map_sub]
      exact h.mul_norm_sub_lt n _ ((hgr (n + 1) y).1 hy) _ ((hgr (n + 1) z).1 hz)
        ((U (n + 1)).symm.injective.ne hyz),
    fun n z zs C ν hν hν' h0 hbox' horb hdecay ↦
      (hgr n z).2 <| h.mem_graph_of_forward n ((U n).symm z) (fun L ↦ (U (n + L)).symm (zs L))
        C ν hν hν' (by simpa only [Nat.cast_zero, add_zero] using congrArg (U n).symm h0)
        (fun L ↦ (hbox (n + L) (zs L)).1 (hbox' L))
        (fun L ↦ by
          have hstep := congrArg (U (n + L + 1)).symm (horb L)
          have hcast : n + ((L + 1 : ℕ) : ℤ) = n + L + 1 := by push_cast; ring
          have hLHS : (U (n + L + 1)).symm (U (n + L + 1) ((Φ (n + L)) ((U (n + L)).symm (zs L)))) =
              Φ (n + L) ((U (n + L)).symm (zs L)) := (U (n + L + 1)).symm_apply_apply _
          rw [hcast, ← hstep]; exact hLHS.symm)
        (fun L ↦ by simpa only [LinearIsometryEquiv.norm_map] using hdecay L)⟩

end IsometryTransport

section UniformRates

private theorem stable_rate_bounds_of_small {r₁ r' : ℝ} {γ δ : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1)
    (hγ_pos : 0 < γ) (hγ_small : (γ : ℝ) ≤ (r' / r₁ - 1) / 8)
    (hγ_half : (γ : ℝ) ≤ 1 / 2)
    (hδ_st : (δ : ℝ) ≤ (1 - r₁) / (2 * (1 + (γ : ℝ)⁻¹)))
    (hδ_un : (δ : ℝ) ≤ (r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (2 * (1 + (γ : ℝ))))
    (hμ'_pos : 0 < unstableRate r₁⁻¹ γ δ) :
    stableRate r₁ γ δ < 1 ∧ Real.sqrt (1 + (γ : ℝ) ^ 2) / unstableRate r₁⁻¹ γ δ ≤ r' := by
  have hr₁1 : r₁ < 1 := hr₁'.trans hr'1
  have hr'pos : 0 < r' := hr₁0.trans hr₁'
  have hsqrt_le : Real.sqrt (1 + (γ : ℝ) ^ 2) ≤ 1 + (γ : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [γ.coe_nonneg]⟩
  refine ⟨?_, ?_⟩
  · rw [stableRate_def]
    have hmul : (1 + (γ : ℝ)⁻¹) * (δ : ℝ) ≤ (1 - r₁) / 2 :=
      (mul_le_mul_of_nonneg_left hδ_st (by positivity)).trans_eq (by field_simp)
    linarith
  · rw [div_le_iff₀ hμ'_pos, unstableRate_def]
    have hmul : (1 + (γ : ℝ)) * (δ : ℝ) ≤ (r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / 2 :=
      (mul_le_mul_of_nonneg_left hδ_un (by positivity)).trans_eq (by field_simp)
    have hgap : 0 < r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2 := by
      have hlim : 1 < r' / r₁ := (one_lt_div hr₁0).2 hr₁'
      have h1 : (1 + (γ : ℝ)) ^ 2 * r₁ < r' :=
        (lt_div_iff₀ hr₁0).1 (by nlinarith [γ.coe_nonneg, hγ_small, hγ_half, hlim])
      have h2 : (1 + (γ : ℝ)) ^ 2 / r' < r₁⁻¹ := by
        rw [div_lt_iff₀ hr'pos, inv_mul_eq_div, lt_div_iff₀ hr₁0]; linarith
      simpa [div_eq_inv_mul] using sub_pos.2 h2
    have hbound : r'⁻¹ * (1 + (γ : ℝ)) ^ 2 ≤ r₁⁻¹ - (1 + (γ : ℝ)) * (δ : ℝ) := by linarith
    calc Real.sqrt (1 + (γ : ℝ) ^ 2) ≤ 1 + (γ : ℝ) := hsqrt_le
      _ = r' * (r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (1 + (γ : ℝ)) := by field_simp
      _ ≤ r' * ((r₁⁻¹ - (1 + (γ : ℝ)) * (δ : ℝ)) / (1 + (γ : ℝ))) := by
          rw [mul_div_assoc]; gcongr

private theorem exists_delta_of_threshold {r₁ r' : ℝ} {γ δ₀ : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1)
    (hγ_pos : 0 < γ) (hγ_small : (γ : ℝ) ≤ (r' / r₁ - 1) / 8)
    (hγ_half : (γ : ℝ) ≤ 1 / 2) (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ < δ₀ ∧
      (δ : ℝ) ≤ (1 - r₁) / (2 * (1 + (γ : ℝ)⁻¹)) ∧
      (δ : ℝ) ≤ (r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (2 * (1 + (γ : ℝ))) := by
  have hgap : 0 < r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2 := by
    have hlim : 1 < r' / r₁ := (one_lt_div hr₁0).2 hr₁'
    have h1 : (1 + (γ : ℝ)) ^ 2 * r₁ < r' :=
      (lt_div_iff₀ hr₁0).1 (by nlinarith [γ.coe_nonneg, hγ_small, hγ_half, hlim])
    have h2 : (1 + (γ : ℝ)) ^ 2 / r' < r₁⁻¹ := by
      rw [div_lt_iff₀ (hr₁0.trans hr₁'), inv_mul_eq_div, lt_div_iff₀ hr₁0]; linarith
    simpa [div_eq_inv_mul] using sub_pos.2 h2
  let d₀ : ℝ := min ((δ₀ : ℝ) / 2)
    (min ((1 - r₁) / (2 * (1 + (γ : ℝ)⁻¹)))
      ((r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (2 * (1 + (γ : ℝ)))))
  have hd₀_pos : 0 < d₀ := lt_min (half_pos (by exact_mod_cast hδ₀))
    (lt_min (div_pos (sub_pos.2 (hr₁'.trans hr'1)) (by positivity)) (div_pos hgap (by positivity)))
  refine ⟨⟨d₀, hd₀_pos.le⟩, by exact_mod_cast hd₀_pos, ?_,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  change d₀ < (δ₀ : ℝ); exact (min_le_left _ _).trans_lt (half_lt_self (by exact_mod_cast hδ₀))

private theorem exists_gamma_of_threshold {r₁ r' : ℝ} {γ_m : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hγm : 0 < γ_m) :
    ∃ γ : ℝ≥0, 0 < γ ∧ γ < γ_m ∧ γ < 1 ∧ (γ : ℝ) ≤ 1 / 2 ∧
      (γ : ℝ) ≤ (r' / r₁ - 1) / 8 := by
  have hlim : 1 < r' / r₁ := (one_lt_div hr₁0).2 hr₁'
  let c₀ : ℝ := min ((γ_m : ℝ) / 2) (min (1 / 2) ((r' / r₁ - 1) / 8))
  have hc₀_pos : 0 < c₀ := lt_min (half_pos (by exact_mod_cast hγm))
    (lt_min (by norm_num) (by linarith))
  have hhalf : c₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨⟨c₀, hc₀_pos.le⟩, by exact_mod_cast hc₀_pos, ?_, ?_, hhalf,
    (min_le_right _ _).trans (min_le_right _ _)⟩
  · change c₀ < (γ_m : ℝ); exact (min_le_left _ _).trans_lt (half_lt_self (by exact_mod_cast hγm))
  · exact_mod_cast (lt_of_le_of_lt hhalf (by norm_num : (1 / 2 : ℝ) < 1))

/-- Select uniform slope `γ ∈ (0, 1)` and perturbation bound `δ > 0` for a finite family of
orthogonal decompositions `(E i, F i)` and target contraction rate `r' ∈ (r₁, 1)`, reusing
`exists_isHadamardPerronFamily_of_surjective` to provide existence and uniqueness of stable
families with `stableRate r₁ γ δ < 1` and `√(1 + γ²) / unstableRate r₁⁻¹ γ δ ≤ r'`. -/
theorem exists_uniform_isHadamardPerronStableFamily_of_finite.{u}
    {ι : Type*} [Finite ι]
    (V : ι → Type u) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (E F : ∀ i, Submodule ℝ (V i)) [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (hEF : ∀ i, (E i)ᗮ = F i)
    {r₁ r' : ℝ} (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1) :
    ∃ γ δ : ℝ≥0, 0 < γ ∧ γ < 1 ∧ 0 < δ ∧
      RateConditions r₁⁻¹ r₁ γ δ ∧
      stableRate r₁ γ δ < 1 ∧
      Real.sqrt (1 + (γ : ℝ) ^ 2) / unstableRate r₁⁻¹ γ δ ≤ r' ∧
      ∀ (i : ι) (A : ℤ → E i ≃L[ℝ] E i) (B : ℤ → F i ≃L[ℝ] F i) (r : ℝ) (Φ : ℤ → V i ≃ V i),
        (∀ n, IsC1PerturbedSplit (F i) (E i) ((B n).symm : F i →L[ℝ] F i)
          ((A n).symm : E i →L[ℝ] E i) r₁⁻¹ r₁ δ r (Φ n).symm) →
        ∃ ψ, IsHadamardPerronStableFamily (E i) (F i) r γ
            (stableRate r₁ γ δ) (unstableRate r₁⁻¹ γ δ) Φ ψ ∧
          ∀ χ, IsHadamardPerronStableFamily (E i) (F i) r γ
            (stableRate r₁ γ δ) (unstableRate r₁⁻¹ γ δ) Φ χ →
            ∀ n, EqOn (χ n) (ψ n) (ball 0 r) := by
  have hr₁1 : r₁ < 1 := hr₁'.trans hr'1
  have hmax : max 1 r₁ < r₁⁻¹ :=
    max_lt ((one_lt_inv₀ hr₁0).2 hr₁1) (hr₁1.trans ((one_lt_inv₀ hr₁0).2 hr₁1))
  by_cases hne : Nonempty ι
  · classical
    let : Fintype ι := Fintype.ofFinite ι
    choose γ₀ hγ₀ Hγ using fun i : ι ↦
      exists_isHadamardPerronFamily_of_surjective (hEF i ▸ (E i).orthogonal_orthogonal) hmax
    obtain ⟨γ, hγ_pos, hγ_lt_m, hγ_lt1, hγ_half, hγ_small⟩ :=
      exists_gamma_of_threshold hr₁0 hr₁'
        ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hγ₀ i)
    choose δ₀ hδ₀ Hδ using fun i : ι ↦
      Hγ i γ hγ_pos (hγ_lt_m.trans_le (Finset.inf'_le γ₀ (Finset.mem_univ i)))
    obtain ⟨δ, hδ_pos, hδ_lt_m, hδ_st, hδ_un⟩ := exists_delta_of_threshold hr₁0 hr₁' hr'1
      hγ_pos hγ_small hγ_half ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hδ₀ i)
    have hδ_lt (i : ι) : δ < δ₀ i := hδ_lt_m.trans_le (Finset.inf'_le δ₀ (Finset.mem_univ i))
    obtain ⟨i₀⟩ := hne
    have hRC : RateConditions r₁⁻¹ r₁ γ δ := (Hδ i₀ δ (hδ_lt i₀)).1
    obtain ⟨hst, hcontr⟩ := stable_rate_bounds_of_small hr₁0 hr₁' hr'1 hγ_pos hγ_small hγ_half
      hδ_st hδ_un (zero_lt_one.trans ((le_max_left ..).trans_lt hRC.rate_gap))
    refine ⟨γ, δ, hγ_pos, hγ_lt1, hδ_pos, hRC, hst, hcontr, fun i A B r Φ hΦ ↦ ?_⟩
    obtain ⟨φ, hφ, huniq⟩ := (Hδ i δ (hδ_lt i)).2 (fun n ↦ (B (-n - 1)).symm)
      (fun n ↦ (A (-n - 1)).symm) r (fun n ↦ (Φ (-n - 1)).symm) (fun n ↦ hΦ _)
      fun n ↦ (B (-n - 1)).symm.surjective
    exact ⟨fun n ↦ φ (-n), isHadamardPerronStableFamily_iff.2 (by simpa only [neg_neg] using hφ),
      fun χ hχ n ↦ by
        simpa only [neg_neg] using huniq _ (isHadamardPerronStableFamily_iff.1 hχ) (-n)⟩
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    obtain ⟨γ₀, hγ₀, Hst⟩ := exists_slope_threshold hmax
    obtain ⟨γ, hγ_pos, hγ_lt, hγ_lt1, hγ_half, hγ_small⟩ :=
      exists_gamma_of_threshold hr₁0 hr₁' hγ₀
    obtain ⟨δ₀, hδ₀, Hδ⟩ := Hst γ hγ_pos hγ_lt
    obtain ⟨δ, hδ_pos, hδ_lt, hδ_st, hδ_un⟩ :=
      exists_delta_of_threshold hr₁0 hr₁' hr'1 hγ_pos hγ_small hγ_half hδ₀
    have hRC : RateConditions r₁⁻¹ r₁ γ δ := Hδ δ hδ_lt
    obtain ⟨hst, hcontr⟩ := stable_rate_bounds_of_small hr₁0 hr₁' hr'1 hγ_pos hγ_small hγ_half
      hδ_st hδ_un (zero_lt_one.trans ((le_max_left ..).trans_lt hRC.rate_gap))
    exact ⟨γ, δ, hγ_pos, hγ_lt1, hδ_pos, hRC, hst, hcontr, fun i ↦ IsEmpty.elim ‹_› i⟩

end UniformRates

end HadamardPerron

end TauCeti

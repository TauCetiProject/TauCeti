/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.GeneralLinear
public import TauCeti.RepresentationTheory.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.FixedType
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.Topology.Algebra.Group.Height
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Adelic
import TauCeti.RepresentationTheory.Automorphic.CentralTranslation
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RapidDecay
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.FiniteDimensional
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.Topology.Instances.Matrix

/-!
# Finiteness of the space of cusp forms on `GLₙ` over `ℚ`

Write `𝔸_f` for the finite adeles of `ℚ`. This file proves Harish-Chandra's finiteness theorem for
cusp forms on `GLₙ(ℝ) × GLₙ(𝔸_f)`: the cusp forms for `GLₙ(ℚ)` of a given open level, killed by a
given ideal `𝔞` of finite codimension in the centre of the enveloping algebra and of a given
finite-dimensional type under the maximal compact subgroup of `GLₙ(ℝ)`, form a finite-dimensional
space. No central character is fixed: the ideal `𝔞` already controls the behaviour of the forms
under the positive scalar matrices.

## Outline of the proof

By the criterion `TauCeti.adelicSmoothFunctions.finiteDimensional_of_le_cuspForms` it suffices to
bound all cusp forms `f` killed by `𝔞` by one power of a height with compact sublevel sets.

1. By reduction theory every point is a translate, by a matrix in `GLₙ(ℚ)`, of a point
   `(eʳ y, κ)` with `κ ∈ GLₙ(ℤ̂)`, where `y` lies in a Siegel domain and `|det y| = 1`. Cusp forms
   and their derivatives are bounded at the points `(y, κ)`
   (`TauCeti.AdelicGL.hasRapidDecay_representation_of_mem_cuspForms`).
2. The values of `f` at the points `(eʳ y, κ)` solve a linear differential equation in `r` whose
   coefficients depend only on `𝔞`. So they grow at most like `exp (B |r|)`, with `B` depending only
   on `𝔞` (`TauCeti.adelicSmoothFunctions.exists_forall_norm_apply_mul_mulInvariantExp_smul_le`).
3. The adelic absolute value of the determinant of `(eʳ y, κ)` is `exp (n r)`. So `f` is bounded by
   a multiple of a power of `max |det| |det|⁻¹`, and the exponent depends only on `𝔞`. A height with
   compact sublevel sets can be chosen to dominate `|det|` and `|det|⁻¹`.

## Main results

* `TauCeti.AdelicGL.exists_forall_mem_cuspForms_norm_le`: the cusp forms killed by `𝔞` are
  bounded by multiples of `max |det| |det|⁻¹ ^ B`, with one exponent `B` that depends only on `𝔞`.
* `TauCeti.AdelicGL.finiteDimensional_of_le_cuspForms`: finiteness for a uniformly `K`-finite space
  of cusp forms of one level and ideal.
* `TauCeti.AdelicGL.finiteDimensional_automorphicFormsOfType_inf_cuspForms`: finiteness for the cusp
  forms of a fixed level, ideal and type.

## References

* Harish-Chandra, *Automorphic forms on semisimple Lie groups*, Lecture Notes in Mathematics 62,
  Springer, 1968, Chapter I.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.3 and 4.4.
-/

public section

noncomputable section

open Matrix Set IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped ContDiff Manifold Matrix.Norms.L2Operator TensorProduct

namespace TauCeti.AdelicGL

open adelicSmoothFunctions TauCeti.UniversalEnvelopingAlgebra

variable {n : ℕ}

attribute [local instance] Matrix.l2OpNormedAlgebraReal normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔤[" n "]" => GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)

/-- Every `y` in a Siegel domain is a positive multiple `y' exp (r)` of a point `y'` of the same
Siegel domain with determinant `±1`, and `|r|` is at most `|log |det y||`. -/
private theorem exists_mul_mulInvariantExp_eq {u t : ℝ} {y : GL (Fin n) ℝ}
    (hy : y ∈ RealSiegel.standardDomain n u t) :
    ∃ y' ∈ RealSiegel.standardDomain n u t, |(y' : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧
      ∃ r : ℝ, |r| ≤ |Real.log (|(y : Matrix (Fin n) (Fin n) ℝ).det|)| ∧
        y' * mulInvariantExp (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
          (r • Lie.groupLieAlgebraUnitsLieEquiv.symm (1 : Matrix (Fin n) (Fin n) ℝ)) = y := by
  set d := |(y : Matrix (Fin n) (Fin n) ℝ).det| with hd
  have hd0 : 0 < d := abs_pos.2 (GeneralLinearGroup.det_ne_zero y)
  obtain ⟨r, hr, hrd⟩ : ∃ r : ℝ, Real.exp r ^ n = d ∧ |r| ≤ |Real.log d| := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp [hd], by simp⟩
    · refine ⟨Real.log d / n, ?_, ?_⟩
      · rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log hd0]
      · rw [abs_div, Nat.abs_cast]
        exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)
  have hexp (s : ℝ) : (mulInvariantExp (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (G := GL (Fin n) ℝ)
      (s • Lie.groupLieAlgebraUnitsLieEquiv.symm (1 : Matrix (Fin n) (Fin n) ℝ)) :
        Matrix (Fin n) (Fin n) ℝ) = Real.exp s • 1 := by
    rw [← map_smul, Lie.groupLieAlgebraUnitsLieEquiv_symm_apply, coe_mulInvariantExp_smul_one]
  have hy' : ((y * mulInvariantExp (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
      (-r • Lie.groupLieAlgebraUnitsLieEquiv.symm (1 : Matrix (Fin n) (Fin n) ℝ)) :
        GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        Real.exp (-r) • (y : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Units.val_mul, hexp, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨_, (RealSiegel.mem_standardDomain_iff_of_eq_smul hy').2 hy, ?_, r, hrd,
    Units.ext ?_⟩
  · rw [hy']
    simp [abs_mul, ← hd, ← hr, ← mul_pow, ← Real.exp_add]
  · rw [Units.val_mul, hexp, hy']
    simp [smul_smul, ← Real.exp_add]

/-- **Cusp forms on `GLₙ` grow at most like a power of `max (|det x|) (|det x|⁻¹)`.** Let `𝔞` be an
ideal of finite codimension in the centre of the enveloping algebra of `GLₙ(ℝ)`. There is an
exponent `B` such that every cusp form killed by `𝔞`, for any height, is bounded by a multiple of
`max (|det x|) (|det x|⁻¹) ^ B`, where `|det x|` is the adelic absolute value. In particular it is
bounded on the set where `|det x| = 1`. -/
theorem exists_forall_mem_cuspForms_norm_le
    (C : Lie.ReductiveCartanDatum 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤[n])))}
    (h𝔞 : Module.Finite ℂ (_ ⧸ 𝔞)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])),
      ∀ f ∈ cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n)) C.fixedSubgroup
        (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le,
        (∀ z ∈ 𝔞, centralAction ℂ _ _ z f = 0) →
          ∃ c : ℝ, ∀ x, ‖f.val x‖ ≤ c * max (absDet (Fin n) x) (absDet (Fin n) x)⁻¹ ^ B := by
  obtain ⟨s, A, B, hA, hB, h⟩ := exists_forall_norm_apply_mul_mulInvariantExp_smul_le
    (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) 𝔞
      (X := Lie.groupLieAlgebraUnitsLieEquiv.symm (1 : Matrix (Fin n) (Fin n) ℝ)) <|
        Lie.groupLieAlgebraUnitsLieEquiv_mem_center_iff.1 <| by
          rw [LieEquiv.apply_symm_apply]
          exact one_mem _
  refine ⟨B, hB, fun H f hf hf𝔞 ↦ ?_⟩
  -- Every derivative `z f` is bounded on the Siegel set.
  have hbdd (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤[n]))) :=
    hasRapidDecay_iff.1 (hasRapidDecay_representation_of_mem_cuspForms C hf (1 / 2)
      (t := (√2)⁻¹) (by positivity) z) 0
  choose c hc using hbdd
  refine ⟨A * ∑ z ∈ s, c z, fun x ↦ ?_⟩
  obtain ⟨γ, hγ, ⟨y, κ⟩, ⟨hy, hκ⟩, rfl⟩ := Set.mem_mul.1 <| Set.eq_univ_iff_forall.1
    (RealSiegel.rationalSubgroup_mul_standardDomain_prod_range_integralGL (n := n) le_rfl le_rfl) x
  rw [map_mul, absDet_eq_one_of_mem_rationalSubgroup hγ, one_mul,
    absDet_mk_of_mem_range_integralGL y hκ,
    mem_leftInvariant_iff.1 (mem_cuspForms.1 hf).1.left γ hγ]
  obtain ⟨y', hmem, hdet, r, hr, hyy'⟩ := exists_mul_mulInvariantExp_eq hy
  have hfy := h f hf𝔞 (y', κ) r
  rw [hyy'] at hfy
  set d := |(y : Matrix (Fin n) (Fin n) ℝ).det|
  have hd0 : 0 < d := abs_pos.2 (GeneralLinearGroup.det_ne_zero y)
  have hmax : Real.exp (B * |r|) ≤ max d d⁻¹ ^ B := by
    have h1 : |Real.log d| = Real.log (max d d⁻¹) := by
      rw [Real.strictMonoOn_log.monotoneOn.map_max hd0 (inv_pos.2 hd0), Real.log_inv,
        abs_eq_max_neg]
    rw [Real.rpow_def_of_pos (lt_max_of_lt_left hd0), ← h1, mul_comm]
    gcongr
  have hcz (z) : ‖(centralAction ℂ (ℂ ⊗[ℝ] 𝔤[n]) _ z f).val (y', κ)‖ ≤ c z := by
    simpa using hc z ⟨(y', κ), hmem, hdet, hκ⟩
  rw [mul_right_comm]
  refine hfy.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax hA) ?_ ?_ ?_)
  · exact Finset.sum_le_sum fun z _ ↦ hcz z
  · positivity
  · positivity

/-- A height with compact sublevel sets which dominates a given height and the absolute value of the
determinant and its inverse. -/
private theorem exists_groupHeight_le (H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) :
    ∃ H' : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]), (∀ R : ℝ, IsCompact {x | H' x ≤ R}) ∧
      (∀ x, H x ≤ H' x) ∧ ∀ x, max (absDet (Fin n) x) (absDet (Fin n) x)⁻¹ ≤ H' x := by
  have : LocallyCompactSpace (GL (Fin n) ℝ) := Units.isOpenEmbedding_val.locallyCompactSpace
  have : LocallyCompactSpace (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) :=
    (isCompact_range_integralGL (R := ℤ) ℚ (Fin n)).locallyCompactSpace_of_mem_nhds_of_group
      ((isOpen_range_integralGL (R := ℤ) ℚ (Fin n)).mem_nhds (one_mem _))
  have : SecondCountableTopology (GL (Fin n) ℝ) := inferInstance
  have : SecondCountableTopology (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) := inferInstance
  obtain ⟨H₀, hH₀⟩ :=
    GroupHeight.exists_forall_isCompact_setOf_le (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])
  let K : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) :=
    .ofMonoidHom (absDet (Fin n)) continuous_absDet
  refine ⟨H * (H₀ * K), fun R ↦ (hH₀ R).of_isClosed_subset
    (isClosed_le (GroupHeight.continuous _) continuous_const) fun x hx ↦ ?_,
      fun x ↦ H.le_mul_right _ x, fun x ↦ ?_⟩
  · exact ((H₀.le_mul_right K x).trans ((H₀ * K).le_mul_left H x)).trans hx
  · refine le_trans ?_ ((K.le_mul_left H₀ x).trans ((H₀ * K).le_mul_left H x))
    have h0 := absDet_pos x
    have h1 := inv_pos.2 h0
    rw [GroupHeight.ofMonoidHom_apply, MonoidHom.map_inv, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg h1.le]
    exact max_le (by linarith) (by linarith)

variable {H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
  {J : OpenSubgroup (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
  (C : Lie.ReductiveCartanDatum 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))
  {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤[n])))}

/-- **Uniformly `K`-finite spaces of cusp forms on `GLₙ` are finite-dimensional**, if the cusp forms
have one open level `J` and are killed by one ideal `𝔞` of finite codimension in the centre of the
enveloping algebra. Here `K` is the maximal compact subgroup of a Cartan datum of `GLₙ(ℝ)`, and the
growth of the forms is measured by an arbitrary height. No central character is fixed. -/
theorem finiteDimensional_of_le_cuspForms (h𝔞 : Module.Finite ℂ (_ ⧸ 𝔞))
    {P : Submodule ℂ (adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
      (GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))}
    (hP : P ≤ cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n)) C.fixedSubgroup
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le)
    (hPJ : ∀ f ∈ P, f.val ∈ level 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) J.toSubgroup)
    (hPK : Representation.IsUniformlyGFiniteOn
      ((rightTranslate 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])).comp
        ((MonoidHom.inl (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])).comp C.fixedSubgroup.subtype)) P)
    (hP𝔞 : ∀ f ∈ P, ∀ z ∈ 𝔞, centralAction ℂ _ _ z f = 0) : FiniteDimensional ℂ P := by
  obtain ⟨B, hB, hbound⟩ := exists_forall_mem_cuspForms_norm_le C h𝔞
  obtain ⟨H', hH', hHH', hdet⟩ := exists_groupHeight_le H
  have hmod : HasModerateGrowth H' H := hasModerateGrowth_iff.2 ⟨1, zero_le_one, 1, zero_le_one,
    fun x ↦ by simpa [abs_of_nonneg (H.nonneg x)] using hHH' x⟩
  refine adelicSmoothFunctions.finiteDimensional_of_le_cuspForms (H := H') (N := B)
    (Γ := rationalSubgroup (Fin n))
    (U := fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) C hH' h𝔞
    (fun f hf _ hf𝔞 ↦ ?_) (fun f hf ↦ ?_) hPJ hPK hP𝔞
  · obtain ⟨c, hc⟩ := hbound H' f hf hf𝔞
    refine Asymptotics.isBigO_top.2 ⟨|c|, fun x ↦ (hc x).trans ?_⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (H'.nonneg x) B)]
    have h0 : 0 ≤ max (absDet (Fin n) x) (absDet (Fin n) x)⁻¹ :=
      le_max_of_le_left (absDet_pos x).le
    gcongr
    exacts [le_abs_self c, hdet x]
  · obtain ⟨hfa, hfc⟩ := mem_cuspForms.1 (hP hf)
    exact mem_cuspForms.2
      ⟨{ hfa with growth := hfa.growth.comp (φ := id) hmod H'.nonneg }, hfc⟩

/-- **Harish-Chandra's finiteness theorem for cusp forms on `GLₙ` over `ℚ`.** The cusp forms of a
fixed open level `J`, killed by a fixed ideal `𝔞` of finite codimension in the centre of the
enveloping algebra, and of a fixed finite-dimensional type `σ` under the maximal compact subgroup of
`GLₙ(ℝ)`, form a finite-dimensional space. -/
theorem finiteDimensional_automorphicFormsOfType_inf_cuspForms (h𝔞 : Module.Finite ℂ (_ ⧸ 𝔞))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ C.fixedSubgroup W) :
    FiniteDimensional ℂ ↥(automorphicFormsOfType 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (rationalSubgroup (Fin n)) C.fixedSubgroup H.one_le J.toSubgroup 𝔞 σ ⊓
        cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n)) C.fixedSubgroup
          (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le) :=
  finiteDimensional_of_le_cuspForms (J := J) C h𝔞 inf_le_right
    (fun _ hf ↦ (mem_automorphicFormsOfType.1 hf.1).2.1)
    (Representation.isUniformlyGFiniteOn_isotypicComponent.mono fun _ hf ↦
      (mem_automorphicFormsOfType.1 hf.1).2.2.2)
    fun _ hf ↦ (mem_automorphicFormsOfType.1 hf.1).2.2.1

end TauCeti.AdelicGL

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pi.Lemmas
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Module.BoundedCoefficients

/-!
# Vector-valued sums over a finite unconditional basis

`TauCeti.IsOneUnconditional` expresses coefficient contraction for arbitrary finite vector
families. For bases, it supports the vector-valued coordinate-sum construction below.

For a finite 1-unconditional basis `b`, the coordinate sum of normed spaces `F i` has norm
`‖∑ i, (‖v i‖ : 𝕜) • b i‖`. The basis need not be normalized. This construction allows
tensor coordinate families to be treated as vectors in a normed space, rather than only
as formal arrays. Coordinatewise contractions are contractive in the resulting norm.
The coordinate basis transports Mathlib's `Pi.basis` along the coordinate equivalence.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Theorem 3.5.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti

variable {ι 𝕜 E : Type*} [Fintype ι]

section NormedField

variable [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- A finite vector family is 1-unconditional if decreasing the moduli of its coefficients
cannot increase the norm. No normalization or basis structure is required. -/
def IsOneUnconditional (x : ι → E) : Prop :=
  ∀ a c : ι → 𝕜, (∀ i, ‖a i‖ ≤ ‖c i‖) → ‖∑ i, a i • x i‖ ≤ ‖∑ i, c i • x i‖

/-- The defining coefficient contraction property of a 1-unconditional vector family. -/
theorem isOneUnconditional_iff (x : ι → E) :
    IsOneUnconditional 𝕜 x ↔
      ∀ a c : ι → 𝕜, (∀ i, ‖a i‖ ≤ ‖c i‖) → ‖∑ i, a i • x i‖ ≤ ‖∑ i, c i • x i‖ :=
  Iff.rfl

/-- Changing coefficient phases preserves the norm of a 1-unconditional expansion. -/
theorem IsOneUnconditional.norm_sum_smul_eq {x : ι → E} (hx : IsOneUnconditional 𝕜 x)
    {a c : ι → 𝕜} (h : ∀ i, ‖a i‖ = ‖c i‖) :
    ‖∑ i, a i • x i‖ = ‖∑ i, c i • x i‖ :=
  le_antisymm (hx a c fun i ↦ (h i).le) (hx c a fun i ↦ (h i).ge)

end NormedField

section Phase

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Coefficient monotonicity is equivalent to invariance under arbitrary scalar phases,
also over the complex field. -/
theorem isOneUnconditional_iff_phase_invariant (x : ι → E) :
    IsOneUnconditional 𝕜 x ↔ ∀ (a ε : ι → 𝕜), (∀ i, ‖ε i‖ = 1) →
      ‖∑ i, (ε i * a i) • x i‖ = ‖∑ i, a i • x i‖ := by
  classical
  refine ⟨fun hb a ε hε ↦ hb.norm_sum_smul_eq (by simp [norm_mul, hε]), ?_⟩
  intro h a c hac
  have ha0 (i : ι) (hi : c i = 0) : a i = 0 := by
    simpa only [hi, norm_zero, norm_le_zero_iff] using hac i
  have hdiv (i : ι) : ‖a i / c i‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (hac i) (norm_nonneg _)
  have heq : ∑ i, (a i / c i) • (c i • x i) = ∑ i, a i • x i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, div_mul_cancel_of_imp (ha0 i)]
  have hh := TauCeti.norm_sum_smul_le_of_forall_norm_eq_one
    (v := fun i ↦ c i • x i) (s := Finset.univ)
    (fun ε hε ↦ by simpa only [smul_smul] using (h c ε hε).le)
    zero_le_one (fun i _ ↦ hdiv i)
  simpa only [heq, one_mul] using hh

end Phase

end TauCeti

namespace Module.Basis

open TauCeti (IsOneUnconditional)

variable {ι 𝕜 E : Type*} [Fintype ι]

/-- Standard finite ℓᵖ coordinates are 1-unconditional, including at the infinite exponent. -/
instance fact_isOneUnconditional_piLp_basisFun [NormedField 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (IsOneUnconditional 𝕜 ⇑(PiLp.basisFun p 𝕜 ι)) where
  out a c hac := by
    rw [← Basis.equivFun_symm_apply, ← Basis.equivFun_symm_apply,
      PiLp.basisFun_equivFun]
    exact PiLp.norm_mono fun i ↦ by
      simpa only [WithLp.coe_symm_linearEquiv, PiLp.toLp_apply] using hac i

variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (b : Basis ι 𝕜 E) (F : ι → Type*)

/-- The finite vector-valued coordinate sum associated to `b`. Its norm is available for
seminormed module fibres. The normed group and space structures require normed space fibres
and `Fact (IsOneUnconditional 𝕜 ⇑b)`. Elements are accessed through `CoordinateSum.equivPi`. -/
def CoordinateSum (_b : Basis ι 𝕜 E) (F : ι → Type*) := ∀ i, F i

namespace CoordinateSum

instance [∀ i, AddCommGroup (F i)] : AddCommGroup (b.CoordinateSum F) :=
  inferInstanceAs (AddCommGroup (∀ i, F i))

instance [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] :
    Module 𝕜 (b.CoordinateSum F) := inferInstanceAs (Module 𝕜 (∀ i, F i))

/-- Forget the coordinate-sum norm, retaining the underlying family of vectors. -/
def equivPi [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] :
    b.CoordinateSum F ≃ₗ[𝕜] ∀ i, F i := LinearEquiv.refl _ _

variable {F}

section Algebra
variable [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]

omit [Fintype ι] in
/-- Two coordinate-sum vectors agree if all their coordinates agree. -/
@[ext]
theorem ext {v w : b.CoordinateSum F}
    (h : ∀ i, equivPi b F v i = equivPi b F w i) : v = w :=
  (equivPi b F).injective (funext h)

section
omit [Fintype ι]

open Classical in
/-- Insert a vector into one coordinate of the sum. -/
def single (i : ι) (v : F i) : b.CoordinateSum F :=
  (equivPi b F).symm (Pi.single i v)

/-- A coordinate insertion is the usual function supported at that coordinate. -/
@[simp]
theorem equivPi_single [DecidableEq ι] (i : ι) (v : F i) :
    equivPi b F (single b i v) = Pi.single i v := by
  classical
  rw [single, LinearEquiv.apply_symm_apply]
  exact (Pi.single_decidableEq i v).symm

/-- Coordinate insertion preserves zero. -/
@[simp]
theorem single_zero (i : ι) : single b i (0 : F i) = 0 := by
  classical
  simp only [single, Pi.single_zero, map_zero]

/-- Coordinate insertion preserves addition. -/
theorem single_add (i : ι) (v w : F i) :
    single b i (v + w) = single b i v + single b i w := by
  classical
  simp only [single, Pi.single_add, map_add]

/-- Coordinate insertion commutes with scalar multiplication. -/
theorem single_smul (i : ι) (a : 𝕜) (v : F i) :
    single b i (a • v) = a • single b i v := by
  classical
  simp only [single, Pi.single_smul, map_smul]

end

/-- Every vector is the sum of its coordinate insertions. -/
@[simp]
theorem sum_single (v : b.CoordinateSum F) :
    ∑ i, single b i (equivPi b F v i) = v := by
  classical
  apply ext b
  intro i
  simp only [map_sum, equivPi_single, Finset.univ_sum_single]

variable {κ : ι → Type*}

/-- Put each inner basis vector in its outer coordinate. For constant fibres and inner
bases, this is the tensor-coordinate basis. -/
protected def basis (c : ∀ i, Basis (κ i) 𝕜 (F i)) :
    Basis (Σ i, κ i) 𝕜 (b.CoordinateSum F) :=
  (Pi.basis c).map (equivPi b F).symm

/-- Coordinate basis vectors are coordinate insertions of the inner basis vectors. -/
@[simp]
theorem basis_apply (c : ∀ i, Basis (κ i) 𝕜 (F i)) (ij : Σ i, κ i) :
    CoordinateSum.basis b c ij = single b ij.1 (c ij.1 ij.2) := by
  classical
  simp only [CoordinateSum.basis, Basis.map_apply, Pi.basis_apply, single]

/-- Coordinate-basis coordinates are the inner-basis coordinates of the corresponding fibre. -/
@[simp]
theorem basis_repr (c : ∀ i, Basis (κ i) 𝕜 (F i)) (v : b.CoordinateSum F)
    (ij : Σ i, κ i) :
    (CoordinateSum.basis b c).repr v ij = (c ij.1).repr (equivPi b F v ij.1) ij.2 := by
  simp only [CoordinateSum.basis, Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Pi.basis_repr]

end Algebra

instance [∀ i, SeminormedAddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] :
    Norm (b.CoordinateSum F) where
  norm v := ‖∑ i, (‖equivPi b F v i‖ : 𝕜) • b i‖

/-- The coordinate sum takes the outer basis norm of the vector of fibre norms. -/
theorem norm_eq [∀ i, SeminormedAddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]
    (v : b.CoordinateSum F) :
    ‖v‖ = ‖∑ i, (‖equivPi b F v i‖ : 𝕜) • b i‖ := (rfl)

section Norm

variable [∀ i, SeminormedAddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]

variable [Fact (IsOneUnconditional 𝕜 ⇑b)]

/-- Domination of all fibre norms gives domination in the coordinate-sum norm. -/
theorem norm_mono {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] [∀ i, Module 𝕜 (G i)]
    {v : b.CoordinateSum F} {w : b.CoordinateSum G}
    (h : ∀ i, ‖equivPi b F v i‖ ≤ ‖equivPi b G w i‖) : ‖v‖ ≤ ‖w‖ := by
  rw [norm_eq, norm_eq]
  exact (Fact.out : IsOneUnconditional 𝕜 ⇑b) _ _ (by simpa using h)

omit [Fact (IsOneUnconditional 𝕜 ⇑b)] in
/-- Equal fibre norms give equal coordinate-sum norms. -/
theorem norm_eq_of_forall_norm_eq {G : ι → Type*}
    [∀ i, SeminormedAddCommGroup (G i)] [∀ i, Module 𝕜 (G i)]
    {v : b.CoordinateSum F} {w : b.CoordinateSum G}
    (h : ∀ i, ‖equivPi b F v i‖ = ‖equivPi b G w i‖) : ‖v‖ = ‖w‖ := by
  simp only [norm_eq, h]

section Coordinates
omit [Fact (IsOneUnconditional 𝕜 ⇑b)]

/-- The insertion in coordinate `i` scales norms by the norm of the outer basis vector. -/
@[simp]
theorem norm_single (i : ι) (v : F i) : ‖single b i v‖ = ‖b i‖ * ‖v‖ := by
  classical
  rw [norm_eq, equivPi_single]
  simp_rw [Pi.apply_single (fun j (x : F j) ↦ (‖x‖ : 𝕜)) (by simp)]
  rw [Fintype.sum_single_smul, norm_smul, RCLike.norm_ofReal, abs_norm, mul_comm]

end Coordinates

/-- Each fibre norm is controlled by the whole sum, with its precise basis-vector weight. -/
theorem norm_mul_norm_apply_le (v : b.CoordinateSum F) (i : ι) :
    ‖b i‖ * ‖equivPi b F v i‖ ≤ ‖v‖ := by
  classical
  rw [← norm_single]
  apply norm_mono
  intro j
  simp only [equivPi_single]
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fact (IsOneUnconditional 𝕜 ⇑b)] in
/-- The coordinate-sum norm is bounded by the sum of the weighted fibre norms. -/
theorem norm_le_sum (v : b.CoordinateSum F) :
    ‖v‖ ≤ ∑ i, ‖b i‖ * ‖equivPi b F v i‖ := by
  rw [norm_eq]
  simpa only [norm_smul, RCLike.norm_ofReal, abs_norm, mul_comm] using
    norm_sum_le Finset.univ (fun i ↦ (‖equivPi b F v i‖ : 𝕜) • b i)

variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

omit [Fact (IsOneUnconditional 𝕜 ⇑b)] in
/-- The norm of a finite tensor-coordinate combination, for arbitrary inner vector families.
No linear independence or unconditionality of the inner vectors is required. -/
theorem norm_sum_smul_single (v : ∀ i, κ i → F i) (a : (Σ i, κ i) → 𝕜) :
    ‖∑ ij, a ij • single b ij.1 (v ij.1 ij.2)‖ =
      ‖∑ i, (‖∑ j, a ⟨i, j⟩ • v i j‖ : 𝕜) • b i‖ := by
  classical
  rw [norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, equivPi_single,
    Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [Pi.single_eq_of_ne (Ne.symm hji)]

omit [Fact (IsOneUnconditional 𝕜 ⇑b)] in
/-- The norm of a tensor expansion is the outer basis norm of the inner expansion norms. -/
theorem norm_sum_smul_basis (c : ∀ i, Basis (κ i) 𝕜 (F i)) (a : (Σ i, κ i) → 𝕜) :
    ‖∑ ij, a ij • CoordinateSum.basis b c ij‖ =
      ‖∑ i, (‖∑ j, a ⟨i, j⟩ • c i j‖ : 𝕜) • b i‖ := by
  simp only [basis_apply]
  exact norm_sum_smul_single b (fun i j ↦ c i j) a

end Norm

variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]

private theorem normedSpaceCore [Fact (IsOneUnconditional 𝕜 ⇑b)] : NormedSpace.Core 𝕜
    (b.CoordinateSum F) where
  norm_nonneg v := by rw [norm_eq]; exact norm_nonneg _
  norm_smul c v := by
    simp only [norm_eq, map_smul, Pi.smul_apply, norm_smul, RCLike.ofReal_mul,
      mul_smul, ← Finset.smul_sum]
    rw [RCLike.norm_ofReal, abs_norm]
  norm_triangle v w := by
    rw [norm_eq, norm_eq, norm_eq]
    have h := (Fact.out : IsOneUnconditional 𝕜 ⇑b)
      (fun i ↦ (‖equivPi b F (v + w) i‖ : 𝕜))
      (fun i ↦ (‖equivPi b F v i‖ + ‖equivPi b F w i‖ : ℝ)) (fun i ↦ by
        rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        simpa only [map_add, Pi.add_apply] using
          norm_add_le (equivPi b F v i) (equivPi b F w i))
    apply h.trans
    simpa only [RCLike.ofReal_add, add_smul, Finset.sum_add_distrib] using
      norm_add_le (∑ i, (‖equivPi b F v i‖ : 𝕜) • b i)
        (∑ i, (‖equivPi b F w i‖ : 𝕜) • b i)
  norm_eq_zero_iff v := by
    rw [norm_eq, norm_eq_zero, ← b.equivFun_symm_apply, b.equivFun.symm.map_eq_zero_iff]
    constructor
    · intro h
      apply (equivPi b F).map_eq_zero_iff.mp
      funext i
      have hi := congrFun h i
      simpa only [Pi.zero_apply, RCLike.ofReal_eq_zero, norm_eq_zero] using hi
    · rintro rfl
      simp only [map_zero, Pi.zero_apply, norm_zero]
      rfl

instance [Fact (IsOneUnconditional 𝕜 ⇑b)] : NormedAddCommGroup (b.CoordinateSum F) :=
  .ofCore (𝕜 := 𝕜) (by exact normedSpaceCore b)

instance [Fact (IsOneUnconditional 𝕜 ⇑b)] : NormedSpace 𝕜 (b.CoordinateSum F) :=
  .ofCore (by exact normedSpaceCore b)

variable [Fact (IsOneUnconditional 𝕜 ⇑b)]

/-- The underlying finite product and the coordinate sum have equivalent norms. -/
def equivPiL : b.CoordinateSum F ≃L[𝕜] ∀ i, F i :=
  (equivPi b F).toContinuousLinearEquivOfBounds
    (∑ i, ‖b i‖⁻¹) (∑ i, ‖b i‖)
    (fun v ↦ by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg
        (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (norm_nonneg (b i)))
        (norm_nonneg v))).mpr
      intro i
      have hbi : 0 < ‖b i‖ := norm_pos_iff.mpr (b.ne_zero i)
      calc ‖equivPi b F v i‖ ≤ ‖b i‖⁻¹ * ‖v‖ := by
            rw [← div_eq_inv_mul, le_div_iff₀ hbi]
            simpa only [mul_comm] using norm_mul_norm_apply_le b v i
        _ ≤ (∑ j, ‖b j‖⁻¹) * ‖v‖ := by
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun j ↦ ‖b j‖⁻¹)
                (fun j _ ↦ inv_nonneg.mpr (norm_nonneg (b j))) (Finset.mem_univ i))
              (norm_nonneg v))
    (fun v ↦ by
      have h := norm_le_sum b ((equivPi b F).symm v)
      rw [LinearEquiv.apply_symm_apply] at h
      apply h.trans
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _))

/-- The continuous equivalence keeps exactly the original coordinates. -/
@[simp]
theorem equivPiL_apply (v : b.CoordinateSum F) : equivPiL b v = equivPi b F v := (rfl)

/-- The inverse continuous equivalence recovers the prescribed coordinates. -/
@[simp]
theorem equivPi_equivPiL_symm (v : ∀ i, F i) :
    equivPi b F ((equivPiL b).symm v) = v := by
  rw [← equivPiL_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- A finite coordinate sum of Banach fibres is Banach. -/
instance [∀ i, CompleteSpace (F i)] : CompleteSpace (b.CoordinateSum F) :=
  ((equivPiL b).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (equivPiL b).surjective).2 inferInstance

variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- Tensor coordinates of 1-unconditional bases are again 1-unconditional. Inner bases
may differ from one outer coordinate to another. -/
theorem isOneUnconditional_basis (c : ∀ i, Basis (κ i) 𝕜 (F i))
    (hc : ∀ i, IsOneUnconditional 𝕜 ⇑(c i)) : IsOneUnconditional 𝕜 ⇑(CoordinateSum.basis b c) := by
  intro a d had
  rw [norm_sum_smul_basis, norm_sum_smul_basis]
  apply (Fact.out : IsOneUnconditional 𝕜 ⇑b)
  simpa only [RCLike.norm_ofReal, abs_norm] using
    fun i ↦ hc i (fun j ↦ a ⟨i, j⟩) (fun j ↦ d ⟨i, j⟩) (fun j ↦ had ⟨i, j⟩)

/-- Coordinate bases inherit unconditionality instances from the inner bases. -/
instance fact_isOneUnconditional_basis (c : ∀ i, Basis (κ i) 𝕜 (F i))
    [∀ i, Fact (IsOneUnconditional 𝕜 ⇑(c i))] :
    Fact (IsOneUnconditional 𝕜 ⇑(CoordinateSum.basis b c)) :=
  ⟨isOneUnconditional_basis b c fun _ ↦ Fact.out⟩

section PiLp
omit [Fact (IsOneUnconditional 𝕜 ⇑b)]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The coordinate sum for the standard ℓᵖ basis is precisely the finite ℓᵖ sum of its fibres. -/
def piLpEquiv : (PiLp.basisFun p 𝕜 ι).CoordinateSum F ≃ₗᵢ[𝕜] PiLp p F where
  toLinearEquiv := (equivPi (PiLp.basisFun p 𝕜 ι) F).trans
    (WithLp.linearEquiv p 𝕜 (∀ i, F i)).symm
  norm_map' v := by
    rw [norm_eq, ← Basis.equivFun_symm_apply, PiLp.basisFun_equivFun]
    exact PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp

/-- The ℓᵖ identification keeps the underlying coordinates. -/
@[simp]
theorem piLpEquiv_apply (v : (PiLp.basisFun p 𝕜 ι).CoordinateSum F) :
    piLpEquiv v = WithLp.toLp p (equivPi (PiLp.basisFun p 𝕜 ι) F v) := (rfl)

/-- The inverse ℓᵖ identification recovers the underlying coordinates. -/
@[simp]
theorem equivPi_piLpEquiv_symm (w : PiLp p F) :
    equivPi (PiLp.basisFun p 𝕜 ι) F (piLpEquiv.symm w) = WithLp.ofLp w := by
  have h := congrArg (WithLp.ofLp) ((piLpEquiv (𝕜 := 𝕜)).apply_symm_apply w)
  simpa only [piLpEquiv_apply, WithLp.ofLp_toLp] using h

end PiLp

end CoordinateSum

end Module.Basis

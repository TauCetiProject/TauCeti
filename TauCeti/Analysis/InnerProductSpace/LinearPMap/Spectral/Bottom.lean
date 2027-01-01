/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Perturbation
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Rayleigh.Bottom
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation
public import TauCeti.Analysis.Normed.Operator.Resolvent.RealSpectrum
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# The bottom of the spectrum

The **bottom of the spectrum** of a partial linear map `A` is `λ₀(A) = inf σ(A)`, the infimum of
the real points of its spectrum (`LinearPMap.spectralBottom`). It is the meaningful number for a
self-adjoint `A` that is bounded below on a nonzero Hilbert space: then the spectrum is real,
nonempty, closed and bounded below, so `λ₀(A)` is its least element. Otherwise `λ₀(A)` is the junk
value `sInf ∅ = 0` or the infimum of a set that is not bounded below, and the theorems below that
depend on the value carry the hypotheses `Nontrivial H` and `BddBelow (realSpectrum A)`.

For a self-adjoint `A` and a real `γ`, three conditions are equivalent: the form bound
`γ ‖x‖² ≤ re ⟪A x, x⟫` on `dom A`, the inclusion `σ(A) ⊆ [γ, ∞)` and the vanishing
`P_A((-∞, γ)) = 0` of the spectral measure (`IsSelfAdjoint.realSpectrum_subset_Ici_iff`,
`IsSelfAdjoint.realSpectrum_subset_Ici_iff_spectralPVM_proj_Iio_eq_zero`). Consequently `A` is
bounded below exactly when its spectrum is, and then `γ ≤ λ₀(A)` holds exactly when `γ` is a lower
bound of the quadratic form (`IsSelfAdjoint.le_spectralBottom_iff`). This is the variational
characterisation of the bottom of the spectrum:

`λ₀(A) = inf {re ⟪A x, x⟫ : x ∈ dom A, ‖x‖ = 1}`,

where the infimum may be taken over the unit vectors of any core of `A`
(`IsSelfAdjoint.isGLB_spectralBottom_of_hasCore`), since the quadratic form is continuous for the
graph norm. The infimum need not be attained.

The bottom of the spectrum is invariant under conjugation by continuous linear equivalences, in
particular by unitaries (`LinearPMap.spectralBottom_conj`). Under a bounded self-adjoint
perturbation `V` it moves within the numerical range of `V`:
`λ₀(A) + m ≤ λ₀(A + V) ≤ λ₀(A) + M` whenever `m ‖x‖² ≤ re ⟪V x, x⟫ ≤ M ‖x‖²`, so it moves by at
most `‖V‖`, and a real shift `A + c` moves it by exactly `c`. Under a symmetric perturbation `W`
with relative bound `b < 1` (the Kato–Rellich setting), `λ₀(A + W)` is at least
`γ - max (a / (1 - b)) (a + b |γ|)` for every lower bound `γ` of `A`.

## Main declarations

* `LinearPMap.spectralBottom`: the bottom of the spectrum `λ₀(A)`.
* `IsSelfAdjoint.realSpectrum_subset_Ici_iff`: `σ(A) ⊆ [γ, ∞)` iff `γ` bounds the form below.
* `IsSelfAdjoint.bddBelow_realSpectrum_iff`: `A` is bounded below exactly when its spectrum is.
* `IsSelfAdjoint.realSpectrum_nonempty`: a self-adjoint operator on a nonzero Hilbert space has
  nonempty spectrum.
* `IsSelfAdjoint.isLeast_spectralBottom`: `λ₀(A)` is the least point of the spectrum.
* `IsSelfAdjoint.le_spectralBottom_iff`: `γ ≤ λ₀(A)` iff `γ ‖x‖² ≤ re ⟪A x, x⟫` on `dom A`.
* `IsSelfAdjoint.isGLB_spectralBottom_of_hasCore`, `IsSelfAdjoint.spectralBottom_eq_sInf`: the
  variational characterisation, over a core and over the whole domain.
* `IsSelfAdjoint.isGLB_rayleighQuotients_top`, `IsSelfAdjoint.rayleighBottom_top`: the same through
  the Rayleigh quotients `re ⟪A x, x⟫ / ‖x‖²` of nonzero vectors; the second does not assume that
  `A` is bounded below.
* `LinearPMap.HasCore.mul_norm_sq_le_re_inner`: a lower bound of the form on a core holds on the
  whole domain.
* `LinearPMap.spectralBottom_conj`: invariance under conjugation.
* `IsSelfAdjoint.bddBelow_realSpectrum_perturb_bounded_iff`,
  `IsSelfAdjoint.spectralBottom_add_le_spectralBottom_perturb_bounded`,
  `IsSelfAdjoint.spectralBottom_perturb_bounded_le`,
  `IsSelfAdjoint.abs_spectralBottom_perturb_bounded_sub_le`,
  `IsSelfAdjoint.spectralBottom_perturb_ofReal_smul_one`: bounded perturbations and real shifts.
* `IsSelfAdjoint.sub_max_le_spectralBottom_add_of_isRelativelyBounded`: the Kato–Rellich lower
  bound for `λ₀(A + W)`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Theorem 4.10 (with `n = 1`) and Theorem 6.4.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter V, §4.1.
-/

public section

noncomputable section

open Complex Filter Topology TauCeti
open scoped InnerProductSpace

namespace LinearPMap

/-! ### Lower bounds of the quadratic form -/

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E}

/-- **Homogeneity of form bounds.** If `γ ≤ re ⟪A x, x⟫` for the unit vectors `x` of a subspace
`D` of the domain, then `γ ‖x‖² ≤ re ⟪A x, x⟫` for every `x ∈ D ∩ dom A`. -/
theorem mul_norm_sq_le_re_inner_of_norm_eq_one {D : Submodule 𝕜 E} {γ : ℝ}
    (h : ∀ x : A.domain, (x : E) ∈ D → ‖(x : E)‖ = 1 → γ ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (x : A.domain) (hx : (x : E) ∈ D) : γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜 := by
  rcases eq_or_ne (x : E) 0 with h0 | h0
  · obtain rfl : x = 0 := Subtype.ext h0
    simp
  have hr : 0 < ‖(x : E)‖ := norm_pos_iff.2 h0
  have hx' := h (((‖(x : E)‖⁻¹ : ℝ) : 𝕜) • x) (D.smul_mem _ hx) (by
    simp [norm_smul, hr.ne'])
  simp only [A.map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul] at hx'
  field_simp at hx'
  exact hx'

/-- **Form bounds extend from a core.** If `γ ‖x‖² ≤ re ⟪A x, x⟫` on a core `D` of `A`, then the
same bound holds on the whole domain of `A`: the quadratic form is continuous for the graph
norm, in which `D` is dense. -/
theorem HasCore.mul_norm_sq_le_re_inner {D : Submodule 𝕜 E} (hD : A.HasCore D) {γ : ℝ}
    (h : ∀ x : A.domain, (x : E) ∈ D → γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (x : A.domain) : γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜 := by
  obtain ⟨z, hzD, hz, hAz⟩ := hD.exists_seq_tendsto x
  exact le_of_tendsto_of_tendsto' ((hz.norm.pow 2).const_mul γ)
    ((RCLike.continuous_re.tendsto _).comp (hAz.inner hz)) fun n ↦ h (z n) (hzD n)

/-- **A lower bound of the form bounds the real spectrum.** If a self-adjoint `A` satisfies
`γ ‖x‖² ≤ re ⟪A x, x⟫` on its domain, then every real point of its spectrum is at least `γ`. -/
theorem _root_.IsSelfAdjoint.realSpectrum_subset_Ici [CompleteSpace E] (hA : IsSelfAdjoint A)
    {γ : ℝ} (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜) :
    realSpectrum A ⊆ Set.Ici γ := fun _ ht ↦
  not_lt.1 fun hlt ↦
    (A.mem_spectrum_iff _).1 (mem_realSpectrum_iff.1 ht)
      (hA.ofReal_mem_continuousResolventSet_of_lt hγ hlt)

/-- A self-adjoint operator on the zero space has empty real spectrum. -/
theorem _root_.IsSelfAdjoint.realSpectrum_eq_empty [CompleteSpace E] [Subsingleton E]
    (hA : IsSelfAdjoint A) : realSpectrum A = ∅ :=
  Set.eq_empty_of_forall_notMem fun t ht ↦ by
    have := hA.realSpectrum_subset_Ici (γ := t + 1)
      (fun x ↦ by simp [Subsingleton.elim (x : E) 0]) ht
    linarith [Set.mem_Ici.1 this]

end RCLike

/-! ### The bottom of the spectrum -/

section Definition

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The **bottom of the spectrum** `λ₀(A) = inf σ(A)` of a partial linear map: the infimum of the
real points of its spectrum. It is meaningful for a self-adjoint operator bounded below on a
nonzero space, where it is the least point of the spectrum
(`IsSelfAdjoint.isLeast_spectralBottom`); otherwise it is a junk value. -/
def spectralBottom (A : E →ₗ.[𝕜] E) : ℝ :=
  sInf (realSpectrum A)

theorem spectralBottom_def (A : E →ₗ.[𝕜] E) : A.spectralBottom = sInf (realSpectrum A) := (rfl)

/-- The bottom of the spectrum lies below every real point of a spectrum that is bounded below. -/
theorem spectralBottom_le {A : E →ₗ.[𝕜] E} (hbdd : BddBelow (realSpectrum A)) {t : ℝ}
    (ht : t ∈ realSpectrum A) : A.spectralBottom ≤ t :=
  csInf_le hbdd ht

/-- Conjugation by a continuous linear equivalence preserves the real spectrum. -/
@[simp]
theorem realSpectrum_conj (A : E →ₗ.[𝕜] E) (e : E ≃L[𝕜] F) :
    realSpectrum (A.conj (e : E ≃ₗ[𝕜] F)) = realSpectrum A := by
  ext t
  rw [mem_realSpectrum_iff, mem_realSpectrum_iff, spectrum_conj]

/-- Conjugation by a continuous linear equivalence, in particular by a unitary, preserves the
bottom of the spectrum. -/
@[simp]
theorem spectralBottom_conj (A : E →ₗ.[𝕜] E) (e : E ≃L[𝕜] F) :
    (A.conj (e : E ≃ₗ[𝕜] F)).spectralBottom = A.spectralBottom := by
  rw [spectralBottom_def, spectralBottom_def, realSpectrum_conj]

end Definition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {γ : ℝ}

/-! ### Semiboundedness through the spectrum and the spectral measure -/

/-- **Spectral inclusion and the lower form bound.** The real spectrum of a self-adjoint `A` lies
in `[γ, ∞)` exactly when `γ ‖x‖² ≤ re ⟪A x, x⟫` for every `x ∈ dom A`. -/
theorem _root_.IsSelfAdjoint.realSpectrum_subset_Ici_iff (hA : IsSelfAdjoint A) (γ : ℝ) :
    realSpectrum A ⊆ Set.Ici γ ↔ ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, x⟫_ℂ := by
  refine ⟨fun h ↦ (hA.spectralPVM_proj_Iio_eq_zero_iff γ).1 ?_, hA.realSpectrum_subset_Ici⟩
  refine hA.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet measurableSet_Iio
    fun s hs ↦ ?_
  by_contra hres
  exact not_le.2 hs (h (mem_realSpectrum_iff.2 ((A.mem_spectrum_iff _).2 hres)))

/-- **Spectral inclusion and the spectral measure.** The real spectrum of a self-adjoint `A` lies
in `[γ, ∞)` exactly when its spectral measure vanishes on `(-∞, γ)`. -/
theorem _root_.IsSelfAdjoint.realSpectrum_subset_Ici_iff_spectralPVM_proj_Iio_eq_zero
    (hA : IsSelfAdjoint A) (γ : ℝ) :
    realSpectrum A ⊆ Set.Ici γ ↔ (A.spectralPVM hA).proj (Set.Iio γ) measurableSet_Iio = 0 := by
  rw [hA.realSpectrum_subset_Ici_iff, hA.spectralPVM_proj_Iio_eq_zero_iff]

/-- A self-adjoint operator is bounded below exactly when its real spectrum is. -/
theorem _root_.IsSelfAdjoint.bddBelow_realSpectrum_iff (hA : IsSelfAdjoint A) :
    BddBelow (realSpectrum A) ↔ ∃ γ : ℝ, ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, x⟫_ℂ :=
  ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, (hA.realSpectrum_subset_Ici_iff γ).1 fun _ ht ↦ Set.mem_Ici.2 (hγ ht)⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨γ, fun _ ht ↦ Set.mem_Ici.1 (hA.realSpectrum_subset_Ici hγ ht)⟩⟩

/-- **The spectrum is nonempty.** A self-adjoint operator on a nonzero Hilbert space has a real
point in its spectrum: otherwise its spectral measure would vanish on all of `ℝ`. -/
theorem _root_.IsSelfAdjoint.realSpectrum_nonempty [Nontrivial H] (hA : IsSelfAdjoint A) :
    (realSpectrum A).Nonempty := by
  by_contra h
  have h0 := hA.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet MeasurableSet.univ
    fun s _ ↦ by
      by_contra hs
      exact h ⟨s, mem_realSpectrum_iff.2 ((A.mem_spectrum_iff _).2 hs)⟩
  rw [ProjValMeasure.proj_univ] at h0
  exact one_ne_zero h0

/-! ### The bottom of the spectrum of a semibounded self-adjoint operator -/

/-- The bottom of the spectrum of a self-adjoint operator bounded below on a nonzero Hilbert space
is the least point of its spectrum. -/
theorem _root_.IsSelfAdjoint.isLeast_spectralBottom [Nontrivial H] (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) : IsLeast (realSpectrum A) A.spectralBottom := by
  have hcl : _root_.IsClosed (realSpectrum A) := by
    convert A.isClosed_preimage_ofReal_spectrum using 1
    ext t
    exact mem_realSpectrum_iff
  exact ⟨hcl.csInf_mem hA.realSpectrum_nonempty hbdd, fun _ ↦ spectralBottom_le hbdd⟩

/-- The bottom of the spectrum of a self-adjoint operator bounded below on a nonzero Hilbert space
is a point of the spectrum. -/
theorem _root_.IsSelfAdjoint.spectralBottom_mem_realSpectrum [Nontrivial H] (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) : A.spectralBottom ∈ realSpectrum A :=
  (hA.isLeast_spectralBottom hbdd).1

/-- **Lower bounds of the bottom of the spectrum.** For a self-adjoint `A` bounded below on a
nonzero Hilbert space, `γ ≤ λ₀(A)` exactly when `γ ‖x‖² ≤ re ⟪A x, x⟫` for every `x ∈ dom A`. -/
theorem _root_.IsSelfAdjoint.le_spectralBottom_iff [Nontrivial H] (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) :
    γ ≤ A.spectralBottom ↔ ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, x⟫_ℂ := by
  rw [← hA.realSpectrum_subset_Ici_iff, spectralBottom_def,
    le_csInf_iff hbdd hA.realSpectrum_nonempty]
  simp only [Set.subset_def, Set.mem_Ici]

/-- For a self-adjoint `A` bounded below on a nonzero Hilbert space, `γ ≤ λ₀(A)` exactly when the
spectral measure of `A` vanishes on `(-∞, γ)`. -/
theorem _root_.IsSelfAdjoint.le_spectralBottom_iff_spectralPVM_proj_Iio_eq_zero [Nontrivial H]
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (realSpectrum A)) :
    γ ≤ A.spectralBottom ↔ (A.spectralPVM hA).proj (Set.Iio γ) measurableSet_Iio = 0 := by
  rw [hA.le_spectralBottom_iff hbdd, hA.spectralPVM_proj_Iio_eq_zero_iff]

/-- **The bottom of the spectrum bounds the form.** If a self-adjoint `A` is bounded below, then
`λ₀(A) ‖x‖² ≤ re ⟪A x, x⟫` for every `x ∈ dom A`. -/
theorem _root_.IsSelfAdjoint.spectralBottom_mul_norm_sq_le_re_inner (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) (x : A.domain) :
    A.spectralBottom * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, x⟫_ℂ := by
  cases subsingleton_or_nontrivial H
  · simp [Subsingleton.elim (x : H) 0]
  · exact (hA.le_spectralBottom_iff hbdd).1 le_rfl x

/-- **The variational characterisation over a core.** For a self-adjoint `A` bounded below on a
nonzero Hilbert space and a core `D` of `A`, the bottom of the spectrum is the greatest lower bound
of `re ⟪A x, x⟫` over the unit vectors `x ∈ D`. -/
theorem _root_.IsSelfAdjoint.isGLB_spectralBottom_of_hasCore [Nontrivial H]
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (realSpectrum A)) {D : Submodule ℂ H}
    (hD : A.HasCore D) :
    IsGLB ((fun x : A.domain ↦ re ⟪A x, x⟫_ℂ) '' {x | (x : H) ∈ D ∧ ‖(x : H)‖ = 1})
      A.spectralBottom := by
  refine ⟨?_, fun γ hγ ↦ (hA.le_spectralBottom_iff hbdd).2 ?_⟩
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    simpa [hx] using hA.spectralBottom_mul_norm_sq_le_re_inner hbdd x
  · exact hD.mul_norm_sq_le_re_inner <| mul_norm_sq_le_re_inner_of_norm_eq_one
      fun x hxD hx ↦ hγ ⟨x, ⟨hxD, hx⟩, rfl⟩

/-- **The variational characterisation.** For a self-adjoint `A` bounded below on a nonzero
Hilbert space, the bottom of the spectrum is the greatest lower bound of `re ⟪A x, x⟫` over the
unit vectors `x ∈ dom A`. -/
theorem _root_.IsSelfAdjoint.isGLB_spectralBottom [Nontrivial H] (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) :
    IsGLB ((fun x : A.domain ↦ re ⟪A x, x⟫_ℂ) '' {x | ‖(x : H)‖ = 1}) A.spectralBottom := by
  have hcore := A.closureHasCore
  rw [hA.isClosed.closure_eq] at hcore
  simpa using hA.isGLB_spectralBottom_of_hasCore hbdd hcore

/-- **The bottom of the spectrum is the infimum of the form.** For a self-adjoint `A` bounded below
on a nonzero Hilbert space, `λ₀(A) = inf {re ⟪A x, x⟫ : x ∈ dom A, ‖x‖ = 1}`. -/
theorem _root_.IsSelfAdjoint.spectralBottom_eq_sInf [Nontrivial H] (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) :
    A.spectralBottom = sInf ((fun x : A.domain ↦ re ⟪A x, x⟫_ℂ) '' {x | ‖(x : H)‖ = 1}) :=
  (hA.isGLB_spectralBottom hbdd).sInf_eq.symm

/-! ### The bottom of the spectrum through Rayleigh quotients -/

/-- A self-adjoint operator is bounded below exactly when its Rayleigh quotients on the whole space
are. -/
theorem _root_.IsSelfAdjoint.bddBelow_realSpectrum_iff_rayleighQuotients_top
    (hA : IsSelfAdjoint A) :
    BddBelow (realSpectrum A) ↔ BddBelow (A.rayleighQuotients ⊤) := by
  rw [hA.bddBelow_realSpectrum_iff]
  refine exists_congr fun γ ↦ ?_
  simp only [mem_lowerBounds_rayleighQuotients_iff, Submodule.mem_top, forall_const,
    RCLike.re_eq_complex_re]

/-- The bottom of the spectrum of a self-adjoint operator bounded below on a nonzero Hilbert space
is the greatest lower bound of its Rayleigh quotients on the whole space. -/
theorem _root_.IsSelfAdjoint.isGLB_rayleighQuotients_top [Nontrivial H] (hA : IsSelfAdjoint A)
    (hbdd : BddBelow (realSpectrum A)) : IsGLB (A.rayleighQuotients ⊤) A.spectralBottom :=
  isGLB_iff_le_iff.2 fun t ↦ by
    rw [hA.le_spectralBottom_iff hbdd]
    simp only [mem_lowerBounds_rayleighQuotients_iff, Submodule.mem_top, forall_const,
      RCLike.re_eq_complex_re]

/-- The bottom of the spectrum of a self-adjoint operator is the infimum of its Rayleigh quotients
on the whole space. On the zero space, or when the operator is not bounded below, both take the
junk value `0`. -/
theorem _root_.IsSelfAdjoint.rayleighBottom_top (hA : IsSelfAdjoint A) :
    A.rayleighBottom ⊤ = A.spectralBottom := by
  rw [rayleighBottom_def]
  cases subsingleton_or_nontrivial H
  · have : Subsingleton (Submodule ℂ H) := (Submodule.subsingleton_iff ℂ).2 ‹_›
    rw [Subsingleton.elim (⊤ : Submodule ℂ H) ⊥, rayleighQuotients_bot, spectralBottom_def,
      hA.realSpectrum_eq_empty]
  by_cases hbdd : BddBelow (realSpectrum A)
  · exact (hA.isGLB_rayleighQuotients_top hbdd).sInf_eq
  · rw [spectralBottom_def, Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow
      (mt hA.bddBelow_realSpectrum_iff_rayleighQuotients_top.2 hbdd)]

/-! ### Perturbations -/

section Perturbation

variable {V : H →L[ℂ] H}

/-- A bounded self-adjoint perturbation `A + V` of a self-adjoint `A` is bounded below exactly when
`A` is: its spectral support moves by at most `‖V‖`. -/
theorem _root_.IsSelfAdjoint.bddBelow_realSpectrum_perturb_bounded_iff (hA : IsSelfAdjoint A)
    (hV : IsSelfAdjoint V) :
    BddBelow (realSpectrum (V.toLinearMap +ᵥ A)) ↔ BddBelow (realSpectrum A) := by
  have hAV := isSelfAdjoint_perturb_bounded hA hV
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ - ‖V‖, fun _ ht ↦ Set.mem_Ici.1 ?_⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨γ - ‖V‖, fun _ ht ↦ Set.mem_Ici.1 ?_⟩⟩
  · refine (hA.realSpectrum_subset_Ici_iff_spectralPVM_proj_Iio_eq_zero _).2 ?_ ht
    exact hA.spectralPVM_proj_Iio_sub_norm_eq_zero_of_perturb_bounded hV
      ((hAV.realSpectrum_subset_Ici_iff_spectralPVM_proj_Iio_eq_zero γ).1
        fun _ hs ↦ Set.mem_Ici.2 (hγ hs))
  · refine (hAV.realSpectrum_subset_Ici_iff_spectralPVM_proj_Iio_eq_zero _).2 ?_ ht
    exact hA.spectralPVM_proj_Iio_sub_norm_perturb_bounded_eq_zero hV
      ((hA.realSpectrum_subset_Ici_iff_spectralPVM_proj_Iio_eq_zero γ).1
        fun _ hs ↦ Set.mem_Ici.2 (hγ hs))

/-- **Lower bound for the bottom of the spectrum under a bounded perturbation.** If
`m ‖x‖² ≤ re ⟪V x, x⟫` for a bounded self-adjoint `V`, then `λ₀(A) + m ≤ λ₀(A + V)`. -/
theorem _root_.IsSelfAdjoint.spectralBottom_add_le_spectralBottom_perturb_bounded [Nontrivial H]
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) (hbdd : BddBelow (realSpectrum A)) {m : ℝ}
    (hVm : ∀ x : H, m * ‖x‖ ^ 2 ≤ re ⟪V x, x⟫_ℂ) :
    A.spectralBottom + m ≤ (V.toLinearMap +ᵥ A).spectralBottom := by
  rw [(isSelfAdjoint_perturb_bounded hA hV).le_spectralBottom_iff_spectralPVM_proj_Iio_eq_zero
    ((hA.bddBelow_realSpectrum_perturb_bounded_iff hV).2 hbdd)]
  exact hA.spectralPVM_proj_Iio_perturb_bounded_eq_zero hV
    ((hA.le_spectralBottom_iff_spectralPVM_proj_Iio_eq_zero hbdd).1 le_rfl) hVm

/-- **Upper bound for the bottom of the spectrum under a bounded perturbation.** If
`re ⟪V x, x⟫ ≤ M ‖x‖²` for a bounded self-adjoint `V`, then `λ₀(A + V) ≤ λ₀(A) + M`. -/
theorem _root_.IsSelfAdjoint.spectralBottom_perturb_bounded_le [Nontrivial H]
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) (hbdd : BddBelow (realSpectrum A)) {M : ℝ}
    (hVM : ∀ x : H, re ⟪V x, x⟫_ℂ ≤ M * ‖x‖ ^ 2) :
    (V.toLinearMap +ᵥ A).spectralBottom ≤ A.spectralBottom + M := by
  have hAV := isSelfAdjoint_perturb_bounded hA hV
  rw [← sub_le_iff_le_add, hA.le_spectralBottom_iff_spectralPVM_proj_Iio_eq_zero hbdd]
  exact hA.spectralPVM_proj_Iio_eq_zero_of_perturb_bounded hV
    ((hAV.le_spectralBottom_iff_spectralPVM_proj_Iio_eq_zero
      ((hA.bddBelow_realSpectrum_perturb_bounded_iff hV).2 hbdd)).1 le_rfl) hVM

/-- **A bounded self-adjoint perturbation moves the bottom of the spectrum by at most its norm:**
`|λ₀(A + V) - λ₀(A)| ≤ ‖V‖`. No further hypothesis is needed: on the zero space, or when `A` is
not bounded below, both bottoms take the junk value `0`. -/
theorem _root_.IsSelfAdjoint.abs_spectralBottom_perturb_bounded_sub_le (hA : IsSelfAdjoint A)
    (hV : IsSelfAdjoint V) :
    |(V.toLinearMap +ᵥ A).spectralBottom - A.spectralBottom| ≤ ‖V‖ := by
  cases subsingleton_or_nontrivial H
  · simp [spectralBottom_def, hA.realSpectrum_eq_empty,
      (isSelfAdjoint_perturb_bounded hA hV).realSpectrum_eq_empty]
  by_cases hbdd : BddBelow (realSpectrum A)
  swap
  · rw [spectralBottom_def, spectralBottom_def, Real.sInf_of_not_bddBelow hbdd,
      Real.sInf_of_not_bddBelow (mt (hA.bddBelow_realSpectrum_perturb_bounded_iff hV).1 hbdd)]
    simp
  have h₁ := hA.spectralBottom_add_le_spectralBottom_perturb_bounded hV hbdd (m := -‖V‖)
    fun x ↦ by
      rw [neg_mul]
      exact neg_le_of_abs_le (V.abs_re_inner_map_self_le_opNorm x)
  have h₂ := hA.spectralBottom_perturb_bounded_le hV hbdd
    fun x ↦ le_of_abs_le (V.abs_re_inner_map_self_le_opNorm x)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **A real shift moves the bottom of the spectrum by the shift:** `λ₀(A + c) = λ₀(A) + c`. -/
theorem _root_.IsSelfAdjoint.spectralBottom_perturb_ofReal_smul_one [Nontrivial H]
    (hA : IsSelfAdjoint A) (hbdd : BddBelow (realSpectrum A)) (c : ℝ) :
    (((c : ℂ) • (1 : H →L[ℂ] H)).toLinearMap +ᵥ A).spectralBottom = A.spectralBottom + c := by
  have hc : IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) :=
    IsSelfAdjoint.smul (by rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal])
      (IsSelfAdjoint.one _)
  have hre (x : H) : re ⟪((c : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ = c * ‖x‖ ^ 2 := by
    change re ⟪(c : ℂ) • x, x⟫_ℂ = _
    rw [inner_smul_left]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  exact le_antisymm (hA.spectralBottom_perturb_bounded_le hc hbdd fun x ↦ (hre x).le)
    (hA.spectralBottom_add_le_spectralBottom_perturb_bounded hc hbdd fun x ↦ (hre x).ge)

end Perturbation

section KatoRellich

variable {W : H →ₗ.[ℂ] H}

/-- **The Kato–Rellich lower bound for the bottom of the spectrum.** Let `A` be self-adjoint with
`γ ‖x‖² ≤ re ⟪A x, x⟫` on `dom A`, and let `W` be symmetric with `dom A ⊆ dom W` and
`‖W x‖ ≤ a * ‖x‖ + b * ‖A x‖` on `dom A`, where `0 ≤ a` and `0 ≤ b < 1`. Then the bottom of the
spectrum of the self-adjoint operator `A + W` is at least `γ - max (a / (1 - b)) (a + b * |γ|)`.
For `γ = λ₀(A)` this bounds `λ₀(A + W)` below in terms of `λ₀(A)`. -/
theorem _root_.IsSelfAdjoint.sub_max_le_spectralBottom_add_of_isRelativelyBounded [Nontrivial H]
    (hA : IsSelfAdjoint A) (hW : W.IsFormalAdjoint W) {a b : ℝ}
    (hAW : W.IsRelativelyBounded A a b) (ha : 0 ≤ a) (hb₀ : 0 ≤ b) (hb : b < 1)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) :
    γ - max (a / (1 - b)) (a + b * |γ|) ≤ (A + W).spectralBottom := by
  have hAW' := hA.add_of_isRelativelyBounded hW hAW hb
  have hbound := hA.mul_norm_sq_le_re_inner_add_of_isRelativelyBounded hW hAW ha hb₀ hb hγ
  exact (hAW'.le_spectralBottom_iff (hAW'.bddBelow_realSpectrum_iff.2 ⟨_, hbound⟩)).2 hbound

end KatoRellich

end LinearPMap

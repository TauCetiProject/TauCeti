/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Algebra.Module.Conic
import TauCeti.Analysis.Normed.Module.Cone

/-!
# Hörmander's condition for multiplying distributions

At a point `x`, Hörmander's condition excludes a covector of `WF(S)` whose negative lies in
`WF(T)` at the same point. Over a set `K`, `Distribution.NoOppositeCovectorsOn S T K` compares
covectors based at any two points of `K`. The pointwise condition implies this stronger condition
on a neighbourhood of `x` (`Distribution.exists_mem_nhds_noOppositeCovectorsOn`).

Under this condition over the support of a cutoff `φ`, the product of localized Fourier transforms
`S.localFourier φ η * T.localFourier φ' (-η)` decays rapidly, uniformly for `φ'` supported in
`tsupport φ` with bounded derivatives. The resulting integral bound
(`Distribution.NoOppositeCovectorsOn.exists_integrable_and_norm_integral_le`) is used to construct
the cut-off product in `TauCeti.Analysis.Distribution.WaveFrontSet.Product`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10.
-/

public section

noncomputable section

open Complex Filter Metric Set TopologicalSpace MeasureTheory Module
open scoped Distributions Topology ContDiff Pointwise

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}
  {S S' T T' : 𝓓'(Ω, ℂ)} {K K' : Set E}

/-! ### The wave front condition -/

/-- The distributions `S` and `T` have **no opposite covectors over `K`** if no covector `(x, ξ)`
of the wave front set of `S` is opposite to a covector `(y, -ξ)` of the wave front set of `T`, for
points `x, y ∈ K`. Over a single point this is Hörmander's condition for the product `S T`; over
the support of a cutoff `φ` it is the condition under which `φ² S T` is constructed. -/
def NoOppositeCovectorsOn (S T : 𝓓'(Ω, ℂ)) (K : Set E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ ξ : E, (x, ξ) ∈ S.waveFrontSet → (y, -ξ) ∉ T.waveFrontSet

/-- Unfolding `NoOppositeCovectorsOn`. -/
theorem noOppositeCovectorsOn_iff : NoOppositeCovectorsOn S T K ↔
    ∀ x ∈ K, ∀ y ∈ K, ∀ ξ : E, (x, ξ) ∈ S.waveFrontSet → (y, -ξ) ∉ T.waveFrontSet :=
  Iff.rfl

/-- Over a single point `x`, `S` and `T` have no opposite covectors if and only if no covector
`(x, ξ)` of the wave front set of `S` has its opposite `(x, -ξ)` in the wave front set of `T`. -/
theorem noOppositeCovectorsOn_singleton_iff {x : E} : NoOppositeCovectorsOn S T {x} ↔
    ∀ ξ : E, (x, ξ) ∈ S.waveFrontSet → (x, -ξ) ∉ T.waveFrontSet := by
  simp [noOppositeCovectorsOn_iff]

theorem NoOppositeCovectorsOn.mono (h : NoOppositeCovectorsOn S T K) (hK : K' ⊆ K) :
    NoOppositeCovectorsOn S T K' :=
  fun x hx y hy ξ hξ ↦ h x (hK hx) y (hK hy) ξ hξ

theorem NoOppositeCovectorsOn.symm (h : NoOppositeCovectorsOn S T K) :
    NoOppositeCovectorsOn T S K := fun x hx y hy ξ hT hS ↦
  h y hy x hx (-ξ) hS (by rwa [neg_neg])

theorem noOppositeCovectorsOn_comm :
    NoOppositeCovectorsOn S T K ↔ NoOppositeCovectorsOn T S K :=
  ⟨.symm, .symm⟩

theorem NoOppositeCovectorsOn.smul_left (h : NoOppositeCovectorsOn S T K) (c : ℂ) :
    NoOppositeCovectorsOn (c • S) T K :=
  fun x hx y hy ξ hξ ↦ h x hx y hy ξ (waveFrontSet_smul_subset c S hξ)

theorem NoOppositeCovectorsOn.smul_right (h : NoOppositeCovectorsOn S T K) (c : ℂ) :
    NoOppositeCovectorsOn S (c • T) K :=
  (h.symm.smul_left c).symm

/-- The condition passes to the complex conjugates of `S` and `T`: conjugation reflects the
frequencies of both wave front sets (`Distribution.waveFrontSet_conj`), so opposite covectors stay
opposite. -/
theorem NoOppositeCovectorsOn.mapCLM_conj (h : NoOppositeCovectorsOn S T K) :
    NoOppositeCovectorsOn (mapCLM conjCLE.toContinuousLinearMap S)
      (mapCLM conjCLE.toContinuousLinearMap T) K := fun x hx y hy ξ hS hT ↦
  h x hx y hy (-ξ) (by simpa [waveFrontSet_conj] using hS)
    (by simpa [waveFrontSet_conj] using hT)

/-- If `T` has no wave front set over `K`, then `S` and `T` have no opposite covectors over `K`,
whatever `S` is. -/
theorem noOppositeCovectorsOn_of_forall_notMem_waveFrontSet_right
    (hT : ∀ y ∈ K, ∀ ξ : E, (y, ξ) ∉ T.waveFrontSet) : NoOppositeCovectorsOn S T K :=
  fun _ _ y hy ξ _ ↦ hT y hy (-ξ)

/-- If `S` has no wave front set over `K`, then `S` and `T` have no opposite covectors over `K`,
whatever `T` is. -/
theorem noOppositeCovectorsOn_of_forall_notMem_waveFrontSet_left
    (hS : ∀ x ∈ K, ∀ ξ : E, (x, ξ) ∉ S.waveFrontSet) : NoOppositeCovectorsOn S T K :=
  (noOppositeCovectorsOn_of_forall_notMem_waveFrontSet_right hS).symm

/-- If `(x, ν)` and `(y, -ν)` are not both in the wave front sets of `S` and `T` and `S` is not
microlocally smooth at `(x, ν)`, then `T` is microlocally smooth at `(y, -ν)`. -/
private theorem isMicrolocallySmoothAt_neg_of_not_isMicrolocallySmoothAt {x y ν : E} (hx : x ∈ Ω)
    (hy : y ∈ Ω) (hν : ν ≠ 0) (h : (x, ν) ∈ S.waveFrontSet → (y, -ν) ∉ T.waveFrontSet)
    (hS : ¬ S.IsMicrolocallySmoothAt x ν) : T.IsMicrolocallySmoothAt y (-ν) := by
  by_contra hT
  exact h (mem_waveFrontSet_iff.2 ⟨hx, hν, hS⟩) (mem_waveFrontSet_iff.2 ⟨hy, neg_ne_zero.2 hν, hT⟩)

variable [FiniteDimensional ℝ E]

theorem NoOppositeCovectorsOn.add_left (h : NoOppositeCovectorsOn S T K)
    (h' : NoOppositeCovectorsOn S' T K) : NoOppositeCovectorsOn (S + S') T K :=
  fun x hx y hy ξ hξ ↦ (waveFrontSet_add_subset S S' hξ).elim (h x hx y hy ξ) (h' x hx y hy ξ)

theorem NoOppositeCovectorsOn.add_right (h : NoOppositeCovectorsOn S T K)
    (h' : NoOppositeCovectorsOn S T' K) : NoOppositeCovectorsOn S (T + T') K :=
  (h.symm.add_left h'.symm).symm

/-- The condition passes to the restrictions of `S` and `T` to an open subset `Ω' ≤ Ω`, whose wave
front sets are those of `S` and `T` over `Ω'` (`Distribution.waveFrontSet_restrictCLM`). -/
theorem NoOppositeCovectorsOn.restrictCLM {Ω' : Opens E} (hΩ' : Ω' ≤ Ω)
    (h : NoOppositeCovectorsOn S T K) :
    NoOppositeCovectorsOn (restrictCLM S : 𝓓'(Ω', ℂ)) (restrictCLM T) K := fun x hx y hy ξ hS hT ↦
  h x hx y hy ξ ((waveFrontSet_restrictCLM hΩ' S).subset hS).1
    ((waveFrontSet_restrictCLM hΩ' T).subset hT).1

/-- **Hörmander's pointwise condition is open.** If no covector `(x, ξ)` of `WF(S)` is opposite to a
covector `(x, -ξ)` of `WF(T)` at a point `x ∈ Ω`, then `S` and `T` have no opposite covectors over
some neighbourhood of `x`. -/
theorem exists_mem_nhds_noOppositeCovectorsOn {x : E} (hx : x ∈ Ω)
    (h : ∀ ξ : E, (x, ξ) ∈ S.waveFrontSet → (x, -ξ) ∉ T.waveFrontSet) :
    ∃ U ∈ 𝓝 x, NoOppositeCovectorsOn S T U := by
  -- Near each unit covector one of the two distributions is microlocally smooth on a
  -- neighbourhood of `x` and an open cone: the cutoff and cone witnessing microlocal smoothness
  -- at `x` witness it wherever the cutoff is nonzero.
  have hloc : ∀ ν ∈ sphere (0 : E) 1, ∃ V ∈ 𝓝 x, ∃ G : Set E, IsOpen G ∧ ν ∈ G ∧
      (∀ t : ℝ, 0 < t → ∀ ζ ∈ G, t • ζ ∈ G) ∧
      ((∀ y ∈ V, ∀ ζ ∈ G, S.IsMicrolocallySmoothAt y ζ) ∨
        ∀ y ∈ V, ∀ ζ ∈ G, T.IsMicrolocallySmoothAt y (-ζ)) := by
    intro ν hν
    have hν0 : ν ≠ 0 := ne_of_mem_sphere hν one_ne_zero
    by_cases hS : S.IsMicrolocallySmoothAt x ν
    · obtain ⟨φ, hφ, Γ, hΓ, hνΓ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1 hS
      exact ⟨{y | φ y ≠ 0}, (isOpen_ne_fun φ.continuous continuous_const).mem_nhds hφ, Γ, hΓ, hνΓ,
        hcone, Or.inl fun y hy ζ hζ ↦
          isMicrolocallySmoothAt_iff.2 ⟨φ, hy, Γ, hΓ, hζ, hcone, hdecay⟩⟩
    · obtain ⟨φ, hφ, Γ, hΓ, hνΓ, hcone, hdecay⟩ := isMicrolocallySmoothAt_iff.1
        (isMicrolocallySmoothAt_neg_of_not_isMicrolocallySmoothAt hx hx hν0 (h ν) hS)
      exact ⟨{y | φ y ≠ 0}, (isOpen_ne_fun φ.continuous continuous_const).mem_nhds hφ, -Γ,
        hΓ.neg, Set.mem_neg.2 hνΓ, TauCeti.isConic_iff.1 (TauCeti.isConic_iff.2 hcone).neg,
        Or.inr fun y hy ζ hζ ↦
          isMicrolocallySmoothAt_iff.2 ⟨φ, hy, Γ, hΓ, Set.mem_neg.1 hζ, hcone, hdecay⟩⟩
  choose! V hV G hG hνG hcone hVG using hloc
  obtain ⟨t, ht⟩ := TauCeti.exists_finset_compl_singleton_subset_biUnion
    (Γ := fun ν : sphere (0 : E) 1 ↦ G ν) (fun ν ↦ hG ν ν.property) (fun ν ↦ hνG ν ν.property)
    fun ν ↦ hcone ν ν.property
  refine ⟨⋂ ν ∈ t, V ν, (biInter_finset_mem t).2 fun ν _ ↦ hV ν ν.property,
      fun y hy z hz ξ hS hT ↦ ?_⟩
  -- The nonzero covector `ξ` lies in one of the finitely many cones `G ν`.
  obtain ⟨ν, hνt, hξG⟩ := mem_iUnion₂.1 (ht (mem_waveFrontSet_iff.1 hS).2.1)
  rcases hVG ν ν.property with hS' | hT'
  · exact (mem_waveFrontSet_iff.1 hS).2.2 (hS' y (mem_iInter₂.1 hy ν hνt) ξ hξG)
  · exact (mem_waveFrontSet_iff.1 hT).2.2 (hT' z (mem_iInter₂.1 hz ν hνt) ξ hξG)

/-- The point mass and itself have opposite covectors over every set containing its point, in every
positive dimension: `δ_{x₀} · δ_{x₀}` is not covered by the wave front condition. -/
theorem not_noOppositeCovectorsOn_delta_delta [Nontrivial E] {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hK : x₀ ∈ K) :
    ¬ NoOppositeCovectorsOn (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ)))
      (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))) K := fun h ↦ by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  refine h x₀ hK x₀ hK ξ ?_ ?_
  · rw [waveFrontSet_delta hx₀]
    exact ⟨rfl, hξ⟩
  · rw [waveFrontSet_delta hx₀]
    exact ⟨rfl, neg_ne_zero.2 hξ⟩

/-- The wave front condition passes to a multiple `g S` of the first factor by a function `g`
smooth on `Ω`, since `WF(g S) ⊆ WF(S)`. -/
theorem NoOppositeCovectorsOn.smulLeftCLMOfContDiffOn_left {g : E → ℝ}
    (h : NoOppositeCovectorsOn S T K) (hg : ContDiffOn ℝ ∞ g Ω) :
    NoOppositeCovectorsOn (smulLeftCLMOfContDiffOn hg S) T K :=
  fun x hx y hy ξ hξ ↦ h x hx y hy ξ (waveFrontSet_smulLeftCLMOfContDiffOn_subset S hg hξ).1

/-- The wave front condition passes to a multiple `g T` of the second factor by a function `g`
smooth on `Ω`, since `WF(g T) ⊆ WF(T)`. -/
theorem NoOppositeCovectorsOn.smulLeftCLMOfContDiffOn_right {g : E → ℝ}
    (h : NoOppositeCovectorsOn S T K) (hg : ContDiffOn ℝ ∞ g Ω) :
    NoOppositeCovectorsOn S (smulLeftCLMOfContDiffOn hg T) K :=
  (h.symm.smulLeftCLMOfContDiffOn_left hg).symm

section

variable [MeasurableSpace E] [BorelSpace E]

/-- If `T` coincides with a smooth function `g` on an open set `U ⊇ K`, then `S` and `T` have no
opposite covectors over `K`, whatever `S` is: `T` has no wave front set over `U`. -/
theorem noOppositeCovectorsOn_of_apply_eq_integral_right {U : Set E} (hU : IsOpen U) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) (hT : ∀ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U → T χ = ∫ y, χ y • g y)
    (hKU : K ⊆ U) : NoOppositeCovectorsOn S T K :=
  noOppositeCovectorsOn_of_forall_notMem_waveFrontSet_right fun _ hy _ hT' ↦
    (mem_waveFrontSet_iff.1 hT').2.2 (isMicrolocallySmoothAt_of_apply_eq_integral hU hg hT
      (hKU hy) (mem_waveFrontSet_iff.1 hT').1 _)

/-- If `S` coincides with a smooth function `g` on an open set `U ⊇ K`, then `S` and `T` have no
opposite covectors over `K`, whatever `T` is. -/
theorem noOppositeCovectorsOn_of_apply_eq_integral_left {U : Set E} (hU : IsOpen U) {g : E → ℂ}
    (hg : ContDiffOn ℝ ∞ g U) (hS : ∀ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U → S χ = ∫ y, χ y • g y)
    (hKU : K ⊆ U) : NoOppositeCovectorsOn S T K :=
  (noOppositeCovectorsOn_of_apply_eq_integral_right hU hg hS hKU).symm

end

/-! ### Fourier estimates under the wave front condition -/

/-- Near a nonzero covector `ν`, one of the two factors `S (φ e_η)` and `T (φ' e_(-η))` decays
rapidly in a cone and the other grows at most polynomially, uniformly over the cutoffs `φ'`
supported in the support of `φ` with bounded derivatives. -/
private theorem NoOppositeCovectorsOn.exists_isOpen_cone_forall_one_add_norm_pow_mul_le
    {φ : 𝓓(Ω, ℂ)} (h : NoOppositeCovectorsOn S T (tsupport φ))
    (N : ℕ) {ν : E} (hν0 : ν ≠ 0) :
    ∃ Γ : Set E, IsOpen Γ ∧ ν ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ' : 𝓓(Ω, ℂ), tsupport φ' ⊆ tsupport φ → ∀ B : ℝ,
        (∀ i ≤ r, ∀ y, ‖iteratedFDeriv ℝ i φ' y‖ ≤ B) → ∀ η ∈ Γ,
          (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * ‖T.localFourier φ' (-η)‖) ≤ C * B := by
  have hK : IsCompact (tsupport (φ : E → ℂ)) := φ.hasCompactSupport
  by_cases hSν : ∀ x ∈ tsupport φ, S.IsMicrolocallySmoothAt x ν
  · -- `S (φ e_η)` decays near `ν`, and `T (φ' e_(-η))` grows at most polynomially.
    obtain ⟨kT, CT, hCT0, hT⟩ := exists_forall_norm_localFourier_le T
      (K := ⟨tsupport φ, hK⟩) φ.tsupport_subset
    obtain ⟨W, -, hKW, Γ, hΓ, hνΓ, hcone, hdecay⟩ :=
      exists_isOpen_cone_forall_decay_of_isCompact hK hSν
    obtain ⟨C, hC⟩ := hdecay φ (hKW.trans subset_union_left) (N + kT)
    refine ⟨Γ, hΓ, hνΓ, hcone, kT, CT * max C 0, by positivity, fun φ' hφ' B hB η hη ↦ ?_⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
    have hT' := hT φ' hφ' B hB (-η)
    rw [norm_neg] at hT'
    calc (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * ‖T.localFourier φ' (-η)‖)
        ≤ (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * (CT * B * (1 + ‖η‖) ^ kT)) := by gcongr
      _ = CT * B * ((1 + ‖η‖) ^ (N + kT) * ‖S.localFourier φ η‖) := by ring
      _ ≤ CT * B * max C 0 := by
          gcongr
          exact (hC η hη).trans (le_max_left _ _)
      _ = CT * max C 0 * B := by ring
  · -- Otherwise `S` is singular at some `(x, ν)` over the support of `φ`, so `T` is microlocally
    -- smooth at every `(y, -ν)` there, uniformly in the cutoff.
    obtain ⟨CS, kS, hS⟩ := exists_norm_localFourier_le S φ
    have hCS0 : 0 ≤ CS := by simpa using (norm_nonneg _).trans (hS 0)
    push Not at hSν
    obtain ⟨x, hx, hSx⟩ := hSν
    have hTν : ∀ y ∈ tsupport φ, T.IsMicrolocallySmoothAt y (-ν) := fun y hy ↦
      isMicrolocallySmoothAt_neg_of_not_isMicrolocallySmoothAt (φ.tsupport_subset hx)
        (φ.tsupport_subset hy) hν0 (h x hx y hy ν) hSx
    obtain ⟨Γ, hΓ, hνΓ, hcone, hdecay⟩ :=
      exists_isOpen_cone_forall_one_add_norm_pow_mul_norm_localFourier_le_of_isCompact hK hTν
    obtain ⟨r, C, hC0, hC⟩ := hdecay (N + kS)
    refine ⟨-Γ, hΓ.neg, Set.mem_neg.2 hνΓ,
      TauCeti.isConic_iff.1 (TauCeti.isConic_iff.2 hcone).neg, r, CS * C,
      by positivity, fun φ' hφ' B hB η hη ↦ ?_⟩
    have hT' := hC φ' hφ' B hB (-η) (Set.mem_neg.1 hη)
    rw [norm_neg] at hT'
    calc (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * ‖T.localFourier φ' (-η)‖)
        ≤ (1 + ‖η‖) ^ N * (CS * (1 + ‖η‖) ^ kS * ‖T.localFourier φ' (-η)‖) := by
          gcongr
          exact hS η
      _ = CS * ((1 + ‖η‖) ^ (N + kS) * ‖T.localFourier φ' (-η)‖) := by ring
      _ ≤ CS * (C * B) := by gcongr
      _ = CS * C * B := by ring

/-- **Rapid decay of the product of localized Fourier transforms.** If `S` and `T` have no opposite
covectors over the support of `φ`, then `S (φ e_η) T (φ' e_(-η))` decays rapidly in `η`, uniformly
over the cutoffs `φ'` supported in the support of `φ` with bounded derivatives: for every `N` there
are `r` and `C` such that `(1 + ‖η‖) ^ N ‖S (φ e_η)‖ ‖T (φ' e_(-η))‖ ≤ C B` whenever the
derivatives of `φ'` of order at most `r` are bounded by `B`. -/
theorem NoOppositeCovectorsOn.exists_forall_one_add_norm_pow_mul_le {φ : 𝓓(Ω, ℂ)}
    (h : NoOppositeCovectorsOn S T (tsupport φ)) (N : ℕ) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ' : 𝓓(Ω, ℂ), tsupport φ' ⊆ tsupport φ → ∀ B : ℝ,
      (∀ i ≤ r, ∀ y, ‖iteratedFDeriv ℝ i φ' y‖ ≤ B) →
        ∀ η, (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * ‖T.localFourier φ' (-η)‖) ≤ C * B := by
  -- At frequency zero the first factor is fixed and only the second cutoff varies.
  let CS := ‖S.localFourier φ 0‖
  have hCS0 : 0 ≤ CS := norm_nonneg _
  obtain ⟨kT, CT, hCT0, hT⟩ := exists_forall_norm_localFourier_le T
    (K := ⟨tsupport φ, φ.hasCompactSupport⟩) φ.tsupport_subset
  -- Finitely many cones given by `exists_isOpen_cone_forall_one_add_norm_pow_mul_le` cover the
  -- unit sphere, hence every nonzero frequency.
  choose! Γ hΓ hνΓ hcone r C hC0 hC using fun ν (hν : ν ∈ sphere (0 : E) 1) ↦
    h.exists_isOpen_cone_forall_one_add_norm_pow_mul_le N (ne_of_mem_sphere hν one_ne_zero)
  obtain ⟨t, ht⟩ := TauCeti.exists_finset_compl_singleton_subset_biUnion
    (Γ := fun ν : sphere (0 : E) 1 ↦ Γ ν) (fun ν ↦ hΓ ν ν.property) (fun ν ↦ hνΓ ν ν.property)
    fun ν ↦ hcone ν ν.property
  have hC0' : 0 ≤ ∑ ν ∈ t, C ν := Finset.sum_nonneg fun ν _ ↦ hC0 ν ν.property
  refine ⟨max kT (t.sup fun ν ↦ r ν), CS * CT + ∑ ν ∈ t, C ν,
    add_nonneg (mul_nonneg hCS0 hCT0) hC0', fun φ' hφ' B hB η ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  by_cases hη : η = 0
  · subst hη
    have hT0 := hT φ' hφ' B (fun i hi ↦ hB i (hi.trans (le_max_left _ _))) (-0)
    simp only [norm_zero, add_zero, one_pow, mul_one, one_mul, neg_zero] at hT0 ⊢
    calc ‖S.localFourier φ 0‖ * ‖T.localFourier φ' 0‖ ≤ CS * (CT * B) :=
          mul_le_mul_of_nonneg_left hT0 hCS0
      _ ≤ (CS * CT + ∑ ν ∈ t, C ν) * B := by nlinarith
  · obtain ⟨ν, hνt, hηΓ⟩ := mem_iUnion₂.1 (ht hη)
    calc (1 + ‖η‖) ^ N * (‖S.localFourier φ η‖ * ‖T.localFourier φ' (-η)‖) ≤ C ν * B :=
          hC ν ν.property φ' hφ' B (fun i hi ↦ hB i (hi.trans ((Finset.le_sup
            (f := fun ν : sphere (0 : E) 1 ↦ r ν) hνt).trans (le_max_right _ _)))) η hηΓ
      _ ≤ (CS * CT + ∑ ν ∈ t, C ν) * B := by
          gcongr
          exact le_add_of_nonneg_of_le (mul_nonneg hCS0 hCT0)
            (Finset.single_le_sum (f := fun ν : sphere (0 : E) 1 ↦ C ν)
              (fun ν _ ↦ hC0 ν ν.property) hνt)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Absolute convergence of the product integral.** If `S` and `T` have no opposite covectors over
the support of `φ`, then `η ↦ S (φ e_η) T (φ' e_(-η))` is integrable for every cutoff `φ'`
supported in the support of `φ`, and its integral is bounded by `C B` whenever the derivatives of
`φ'` of order at most `r` are bounded by `B`. -/
theorem NoOppositeCovectorsOn.exists_integrable_and_norm_integral_le {φ : 𝓓(Ω, ℂ)}
    (h : NoOppositeCovectorsOn S T (tsupport φ)) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ' : 𝓓(Ω, ℂ), tsupport φ' ⊆ tsupport φ → ∀ B : ℝ,
      (∀ i ≤ r, ∀ y, ‖iteratedFDeriv ℝ i φ' y‖ ≤ B) →
        Integrable (fun η ↦ S.localFourier φ η * T.localFourier φ' (-η)) ∧
          ‖∫ η, S.localFourier φ η * T.localFourier φ' (-η)‖ ≤ C * B := by
  set d := finrank ℝ E + 1
  obtain ⟨r, C, hC0, hC⟩ := h.exists_forall_one_add_norm_pow_mul_le d
  have hint : Integrable fun η : E ↦ (1 + ‖η‖) ^ (-(d : ℝ)) :=
    integrable_one_add_norm (by simp [d])
  refine ⟨r, C * ∫ η : E, (1 + ‖η‖) ^ (-(d : ℝ)),
    mul_nonneg hC0 (integral_nonneg fun _ ↦ by positivity), fun φ' hφ' B hB ↦ ?_⟩
  have hbound (η : E) : ‖S.localFourier φ η * T.localFourier φ' (-η)‖ ≤
      C * B * (1 + ‖η‖) ^ (-(d : ℝ)) := by
    have hpos : 0 < (1 + ‖η‖) ^ d := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, norm_mul, ← div_eq_mul_inv,
      le_div_iff₀ hpos, mul_comm]
    exact hC φ' hφ' B hB η
  have hmeas : AEStronglyMeasurable (fun η ↦ S.localFourier φ η * T.localFourier φ' (-η)) :=
    ((S.continuous_localFourier φ).mul
      ((T.continuous_localFourier φ').comp continuous_neg)).aestronglyMeasurable
  refine ⟨(hint.const_mul (C * B)).mono' hmeas (ae_of_all _ hbound),
    (norm_integral_le_of_norm_le (hint.const_mul (C * B)) (ae_of_all _ hbound)).trans_eq ?_⟩
  rw [integral_const_mul]
  ring

/-- The integrand of the product of `S` and `T` cut off by `φ` and `φ'` is integrable when `S` and
`T` have no opposite covectors over the support of `φ ⊇ supp φ'`. -/
theorem NoOppositeCovectorsOn.integrable_localFourier_mul_localFourier {φ φ' : 𝓓(Ω, ℂ)}
    (h : NoOppositeCovectorsOn S T (tsupport φ)) (hφ' : tsupport φ' ⊆ tsupport φ) :
    Integrable (fun η ↦ S.localFourier φ η * T.localFourier φ' (-η)) := by
  obtain ⟨r, _, _, hC⟩ := h.exists_integrable_and_norm_integral_le
  obtain ⟨B, -, hB⟩ := φ'.hasCompactSupport.exists_bound_iteratedFDeriv φ'.contDiff r
  exact (hC φ' hφ' B hB).1

end Distribution

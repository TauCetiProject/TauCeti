/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.OrthogonalSum

/-!
# The stable family in the Hadamard–Perron theorem

Let `V` be the orthogonal sum of `E`, the unstable subspace, and `F`, the stable one, and let `Φ n`,
for `n : ℤ`, be bijections of `V` which fix zero. Suppose that on the box of radius `r` the inverses
are `C¹` perturbations `y + x ↦ ((B n)⁻¹ y + h n (x, y)) + ((A n)⁻¹ x + g n (x, y))` of the inverses
of split linear maps with `‖A n x‖ ≥ μ ‖x‖` and `‖B n‖ ≤ λ`, where `0 < λ < 1 < μ`.

The inverses, taken in the reverse order, satisfy the hypotheses of the Hadamard–Perron theorem with
the roles of `E` and `F` exchanged and with the rates `λ⁻¹ > max 1 μ⁻¹`. The resulting graphs over
the balls of `F`, indexed again by the original times, are the *stable family*: the inverse of `Φ n`
sends the graph of time `n + 1`, inside the box, onto the graph of time `n`, and expands distances
on it. Consequently, `Φ n` maps the graph of time `n` into the graph of time `n + 1` and contracts
distances on it.

The box conditions are on the inverses only. A sequence of non-invertible maps can have an unstable
family but has no inverse sequence, so it gets no stable family from this theorem.

## Main definitions

* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily`: the properties of the stable family.

## Main results

* `TauCeti.HadamardPerron.isHadamardPerronStableFamily_iff`: a stable family is a family as in the
  Hadamard–Perron theorem for the inverses in the reverse order.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.mapsTo_graph` and
  `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.mul_norm_apply_sub_lt`: the maps `Φ n` map
  the stable graphs into each other and contract distances on them.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.eqOn`: uniqueness of the stable family.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.fderiv_zero_eq_zero`: if the derivatives of
  the inverses at zero are split linear maps, then the stable graphs are tangent to `F` at zero.
* `TauCeti.HadamardPerron.exists_isHadamardPerronStableFamily`: existence and uniqueness of the
  stable family.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1 and Remark 11.2, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
-/

public section

open Function Metric Set
open scoped ContDiff NNReal

namespace TauCeti.HadamardPerron

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `IsHadamardPerronStableFamily E F r γ lam' μ' Φ ψ` collects the properties of the stable family
of a sequence of bijections `Φ n` of `V`, given by maps `ψ n : F → E`. Each `ψ n` vanishes at zero
and, on the ball of radius `r`, is `C¹` with values in the ball of radius `r` and with derivative of
norm less than `γ`; the image under `(Φ n)⁻¹` of the graph of `ψ (n + 1)` meets the box in the graph
of `ψ n`; `(Φ n)⁻¹` expands distances on the graph of `ψ (n + 1)` by more than `μ'`; and a point `z`
lies on the graph of `ψ n` if its forward orbit `z = zs 0, zs 1, …` stays in the box and satisfies
`‖zs L‖ < C ν⁻¹ ^ L ‖z‖` for some `C` and some `ν` between `lam'` and `μ'`. -/
structure IsHadamardPerronStableFamily (E F : Submodule ℝ V) [E.HasOrthogonalProjection]
    [F.HasOrthogonalProjection] (r γ lam' μ' : ℝ) (Φ : ℤ → V ≃ V) (ψ : ℤ → F → E) : Prop where
  map_zero : ∀ n, ψ n 0 = 0
  contDiffOn : ∀ n, ContDiffOn ℝ 1 (ψ n) (ball 0 r)
  mapsTo : ∀ n, MapsTo (ψ n) (ball 0 r) (ball 0 r)
  norm_fderiv_lt : ∀ n, ∀ y ∈ ball (0 : F) r, ‖fderiv ℝ (ψ n) y‖ < γ
  symm_image_inter : ∀ n, (Φ n).symm '' hadamardPerronGraph r (ψ (n + 1)) ∩
    hadamardPerronBox E F r = hadamardPerronGraph r (ψ n)
  mul_norm_sub_lt : ∀ n, ∀ y ∈ hadamardPerronGraph r (ψ (n + 1)),
    ∀ z ∈ hadamardPerronGraph r (ψ (n + 1)), y ≠ z →
      μ' * ‖y - z‖ < ‖(Φ n).symm y - (Φ n).symm z‖
  mem_graph_of_forward : ∀ (n : ℤ) (z : V) (zs : ℕ → V) (C ν : ℝ), lam' < ν → ν < μ' →
    zs 0 = z → (∀ L, zs L ∈ hadamardPerronBox E F r) →
    (∀ L : ℕ, Φ (n + L) (zs L) = zs (L + 1)) → (∀ L, ‖zs L‖ < C * ν⁻¹ ^ L * ‖z‖) →
    z ∈ hadamardPerronGraph r (ψ n)

section Reverse

variable {E F : Submodule ℝ V} [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
  {r γ lam' μ' : ℝ} {Φ : ℤ → V ≃ V} {ψ : ℤ → F → E}

/-- A stable family of the maps `Φ n` is the same as a family as in the Hadamard–Perron theorem, for
the subspaces in the other order, of the inverses in the reverse order: the step from time `n` to
time `n + 1` of the reversed sequence is the inverse of the step from time `-n - 1` to time `-n`. -/
theorem isHadamardPerronStableFamily_iff : IsHadamardPerronStableFamily E F r γ lam' μ' Φ ψ ↔
    IsHadamardPerronFamily F E r γ lam' μ' (fun n ↦ (Φ (-n - 1)).symm) fun n ↦ ψ (-n) := by
  constructor
  · intro h
    refine ⟨fun n ↦ h.map_zero _, fun n ↦ h.contDiffOn _, fun n ↦ h.mapsTo _,
      fun n ↦ h.norm_fderiv_lt _, fun n ↦ ?_, fun n ↦ ?_,
      fun n z zs C ν hν hν' h₀ hbox horbit ↦
        h.mem_graph_of_forward (-n) z zs C ν hν hν' h₀ (hadamardPerronBox_comm E F r ▸ hbox)
          fun L ↦ ?_⟩
    · have := h.symm_image_inter (-n - 1)
      rw [neg_add']
      rwa [sub_add_cancel, hadamardPerronBox_comm] at this
    · have := h.mul_norm_sub_lt (-n - 1)
      rwa [sub_add_cancel] at this
    · have hn : -(n - (L + 1 : ℕ)) - 1 = -n + L := by push_cast; ring
      have := horbit L
      rw [hn, Equiv.symm_apply_eq] at this
      exact this.symm
  · intro h
    have h₁ (n : ℤ) : -(-n - 1) - 1 = n := by ring
    have h₂ (n : ℤ) : -(-n - 1) = n + 1 := by ring
    have h₃ (n : ℤ) : -(-n - 1 + 1) = n := by ring
    refine ⟨fun n ↦ by simpa using h.map_zero (-n), fun n ↦ by simpa using h.contDiffOn (-n),
      fun n ↦ by simpa using h.mapsTo (-n),
      fun n ↦ by simpa only [neg_neg] using h.norm_fderiv_lt (-n), fun n ↦ ?_, fun n ↦ ?_,
      fun n z zs C ν hν hν' h₀ hbox horbit hdecay ↦ ?_⟩
    · have := h.image_inter (-n - 1)
      rwa [h₁, h₂, h₃, hadamardPerronBox_comm] at this
    · have := h.mul_norm_sub_lt (-n - 1)
      rwa [h₁, h₂] at this
    · have := h.mem_graph_of_backward (-n) z zs C ν hν hν' h₀
        (hadamardPerronBox_comm E F r ▸ hbox) (fun L ↦ ?_) hdecay
      · rwa [neg_neg] at this
      · have hn : -(-n - (L + 1 : ℕ)) - 1 = n + L := by push_cast; ring
        rw [hn, Equiv.symm_apply_eq, horbit]

namespace IsHadamardPerronStableFamily

/-- `Φ n` maps the stable graph of time `n` into the stable graph of time `n + 1`. -/
theorem mapsTo_graph (h : IsHadamardPerronStableFamily E F r γ lam' μ' Φ ψ) (n : ℤ) :
    MapsTo (Φ n) (hadamardPerronGraph r (ψ n)) (hadamardPerronGraph r (ψ (n + 1))) := by
  intro z hz
  rw [← h.symm_image_inter] at hz
  obtain ⟨⟨w, hw, rfl⟩, -⟩ := hz
  rwa [Equiv.apply_symm_apply]

/-- `Φ n` contracts distances on the stable graph of time `n` by more than the factor `μ'⁻¹`, stated
without division. -/
theorem mul_norm_apply_sub_lt (h : IsHadamardPerronStableFamily E F r γ lam' μ' Φ ψ) (n : ℤ)
    {y z : V} (hy : y ∈ hadamardPerronGraph r (ψ n)) (hz : z ∈ hadamardPerronGraph r (ψ n))
    (hyz : y ≠ z) : μ' * ‖Φ n y - Φ n z‖ < ‖y - z‖ := by
  simpa only [Equiv.symm_apply_apply] using h.mul_norm_sub_lt n _ (h.mapsTo_graph n hy) _
    (h.mapsTo_graph n hz) ((Φ n).injective.ne hyz)

variable {A : ℤ → E →L[ℝ] E} {B : ℤ → F →L[ℝ] F} {μ lam : ℝ} {γ δ : ℝ≥0}

/-- **Uniqueness of the stable family.** Let `V` be the orthogonal sum of `E` and `F`, and let the
inverses of the maps `Φ n` be `C¹` perturbations of the split linear maps `y + x ↦ B n y + A n x`
with `‖B n y‖ ≥ μ ‖y‖` and `‖A n‖ ≤ λ`, where `γ ≤ 1`, `δ (1 + γ) ^ 2 ≤ γ (μ - λ)` and
`λ + δ (1 + γ) < μ - (1 + γ) δ`. Two stable families for the same slope `γ` agree on the ball. Their
rates `λ'` and `μ'` may differ. -/
theorem eqOn {χ : ℤ → F → E} {lam₁ μ₁ lam₂ μ₂ : ℝ}
    (hψ : IsHadamardPerronStableFamily E F r γ lam₁ μ₁ Φ ψ)
    (hχ : IsHadamardPerronStableFamily E F r γ lam₂ μ₂ Φ χ) (hEF : Eᗮ = F)
    (hΦ : ∀ n, IsC1PerturbedSplit F E (B n) (A n) μ lam δ r (Φ n).symm) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    (n : ℤ) : EqOn (ψ n) (χ n) (ball 0 r) := by
  simpa only [neg_neg] using (isHadamardPerronStableFamily_iff.1 hψ).eqOn
    (hEF ▸ E.orthogonal_orthogonal) (isHadamardPerronStableFamily_iff.1 hχ)
    (fun n ↦ hΦ (-n - 1)) hγ hsmall hgap (-n)

/-- **Tangency of the stable graphs at zero.** Let the inverses of the maps `Φ n` be
perturbations of split linear maps as in `IsHadamardPerronStableFamily.eqOn`, and let `r > 0`. If
the derivative of every inverse at zero is the split linear map, then the derivatives at zero of the
maps of a stable family vanish: the graphs are tangent to `F`. -/
theorem fderiv_zero_eq_zero [CompleteSpace E] [CompleteSpace F]
    (hψ : IsHadamardPerronStableFamily E F r γ lam' μ' Φ ψ) (hEF : Eᗮ = F)
    (hΦ : ∀ n, IsC1PerturbedSplit F E (B n) (A n) μ lam δ r (Φ n).symm) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    (hr : 0 < r)
    (hΦ0 : ∀ n (y : F) (x : E), fderiv ℝ (Φ n).symm 0 (y + x : V) = B n y + A n x)
    (n : ℤ) : fderiv ℝ (ψ n) 0 = 0 := by
  simpa only [neg_neg] using (isHadamardPerronStableFamily_iff.1 hψ).fderiv_zero_eq_zero
    (hEF ▸ E.orthogonal_orthogonal) (fun n ↦ hΦ (-n - 1)) hγ hsmall hgap hr
    (fun n ↦ hΦ0 (-n - 1)) (-n)

end IsHadamardPerronStableFamily

end Reverse

/-- **The stable Hadamard–Perron theorem.** Let `V` be the orthogonal sum of the complete subspaces
`E` and `F`, for instance in finite dimension, and let `0 < λ < 1 < μ`. For every small enough slope
`γ > 0` there is `δ₀ > 0` such that for `δ < δ₀` the rates `λ' = μ⁻¹ + (1 + γ⁻¹) δ` and
`μ' = (λ⁻¹ - (1 + γ) δ) / (1 + γ)` satisfy `max 1 λ' < μ'` and the following holds.

Let `Φ n`, for `n : ℤ`, be bijections of `V` fixing zero, and let `A n` and `B n` be invertible with
`‖A n x‖ ≥ μ ‖x‖` and `‖B n‖ ≤ λ`. Suppose that on the box of radius `r` the inverse of `Φ n` is
`C¹` and the components in `F` and `E` of its derivative differ from those of the inverse of the
split linear map `x + y ↦ A n x + B n y` by at most `δ` in norm. Then there is a family of graphs of
maps `ψ n : F → E` with the properties of `IsHadamardPerronStableFamily`, and the maps of any other
such family agree with `ψ n` on the ball. -/
theorem exists_isHadamardPerronStableFamily {E F : Submodule ℝ V} [CompleteSpace E]
    [CompleteSpace F] (hEF : Eᗮ = F) {μ lam : ℝ} (hlam₀ : 0 < lam) (hlam : lam < 1) (hμ : 1 < μ) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ < γ₀ → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀,
      max 1 (stableRate μ⁻¹ γ δ) < unstableRate lam⁻¹ γ δ ∧
      ∀ (A : ℤ → E ≃L[ℝ] E) (B : ℤ → F ≃L[ℝ] F) (r : ℝ) (Φ : ℤ → V ≃ V),
        (∀ n x, μ * ‖x‖ ≤ ‖A n x‖) → (∀ n, ‖(B n : F →L[ℝ] F)‖ ≤ lam) → (∀ n, Φ n 0 = 0) →
        (∀ n, ContDiffOn ℝ 1 (Φ n).symm (hadamardPerronBox E F r)) →
        (∀ n, ∀ z ∈ hadamardPerronBox E F r,
          ‖F.orthogonalProjectionOnto ∘L fderiv ℝ (Φ n).symm z -
            ((B n).symm : F →L[ℝ] F) ∘L F.orthogonalProjectionOnto‖ ≤ δ) →
        (∀ n, ∀ z ∈ hadamardPerronBox E F r,
          ‖E.orthogonalProjectionOnto ∘L fderiv ℝ (Φ n).symm z -
            ((A n).symm : E →L[ℝ] E) ∘L E.orthogonalProjectionOnto‖ ≤ δ) →
        ∃ ψ, IsHadamardPerronStableFamily E F r γ (stableRate μ⁻¹ γ δ) (unstableRate lam⁻¹ γ δ)
            Φ ψ ∧
          ∀ χ, IsHadamardPerronStableFamily E F r γ (stableRate μ⁻¹ γ δ) (unstableRate lam⁻¹ γ δ)
            Φ χ → ∀ n, EqOn (χ n) (ψ n) (ball 0 r) := by
  have hμ₀ : 0 < μ := zero_lt_one.trans hμ
  have hFE : Fᗮ = E := hEF ▸ E.orthogonal_orthogonal
  have hrates : max 1 μ⁻¹ < lam⁻¹ :=
    max_lt ((one_lt_inv₀ hlam₀).2 hlam)
      ((inv_lt_one_of_one_lt₀ hμ).trans ((one_lt_inv₀ hlam₀).2 hlam))
  obtain ⟨γ₀, hγ₀, H⟩ := exists_isHadamardPerronFamily_of_surjective hFE hrates
  refine ⟨γ₀, hγ₀, fun γ hγ hγγ₀ ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, H'⟩ := H γ hγ hγγ₀
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨(H' δ hδ).1.rate_gap, fun A B r Φ hA hB hΦ₀ hΦ hF hE ↦ ?_⟩⟩
  have hsplit (n : ℤ) : IsC1PerturbedSplit F E ((B n).symm : F →L[ℝ] F) ((A n).symm : E →L[ℝ] E)
      lam⁻¹ μ⁻¹ δ r (Φ n).symm := by
    refine ⟨by rw [Equiv.symm_apply_eq, hΦ₀], fun y ↦ ?_,
      ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hμ₀).le fun x ↦ ?_,
      hadamardPerronBox_comm E F r ▸ hΦ n, hadamardPerronBox_comm E F r ▸ hF n,
      hadamardPerronBox_comm E F r ▸ hE n⟩
    · rw [inv_mul_le_iff₀ hlam₀]
      simpa using (B n : F →L[ℝ] F).le_of_opNorm_le (hB n) ((B n).symm y)
    · rw [le_inv_mul_iff₀ hμ₀]
      simpa using hA n ((A n).symm x)
  obtain ⟨φ, hφ, huniq⟩ := (H' δ hδ).2 (fun n ↦ (B (-n - 1)).symm) (fun n ↦ (A (-n - 1)).symm) r
    (fun n ↦ (Φ (-n - 1)).symm) (fun n ↦ hsplit _) fun n ↦ (B (-n - 1)).symm.surjective
  refine ⟨fun n ↦ φ (-n), isHadamardPerronStableFamily_iff.2 (by simpa only [neg_neg] using hφ),
    fun χ hχ n ↦ ?_⟩
  simpa only [neg_neg] using huniq _ (isHadamardPerronStableFamily_iff.1 hχ) (-n)

end TauCeti.HadamardPerron

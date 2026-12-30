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
of split linear maps with `‖A n x‖ ≥ μ ‖x‖` and `‖B n‖ ≤ λ`, where `0 < λ < 1` and `λ < μ`.

The inverses, taken in the reverse order, satisfy the hypotheses of the Hadamard–Perron theorem with
the roles of `E` and `F` exchanged and with the rates `λ⁻¹ > max 1 μ⁻¹`. The resulting graphs over
the balls of `F`, indexed again by the original times, are the *stable family*: the inverse of `Φ n`
sends the graph of time `n + 1`, inside the box, onto the graph of time `n`, and expands distances
on it. Consequently, `Φ n` maps the graph of time `n` into the graph of time `n + 1` and contracts
distances on it.

The rate `μ` may be one or smaller, so the theorem gives strong stable manifolds in dominated
splittings.

The box conditions are on the inverses only. A sequence of non-invertible maps can have an unstable
family but has no inverse sequence, so it gets no stable family from this theorem.

## Main definitions

* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily`: the properties of the stable family.

## Main results

* `TauCeti.HadamardPerron.isC1PerturbedSplit_symm`: the hypotheses on the inverses, in terms of the
  rates of the split linear maps.
* `TauCeti.HadamardPerron.isHadamardPerronStableFamily_iff`: a stable family is a family as in the
  Hadamard–Perron theorem for the inverses in the reverse order.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.mapsTo_graph` and
  `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.mul_norm_apply_sub_lt`: the maps `Φ n` map
  the stable graphs into each other and contract distances on them.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.eqOn`: uniqueness of the stable family.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.fderiv_zero_eq_zero`: if the derivatives of
  the inverses at zero are split linear maps, then the stable graphs are tangent to `F` at zero.
* `TauCeti.HadamardPerron.IsHadamardPerronStableFamily.congr_box`: invariance under replacing the
  bijections by ones whose inverses agree on the Hadamard–Perron box.
* `TauCeti.HadamardPerron.exists_isHadamardPerronStableFamily_of_rateConditions`: existence and
  uniqueness on `ball 0 r` at fixed `RateConditions` with strict cone gap.
* `TauCeti.HadamardPerron.exists_isHadamardPerronStableFamily`: existence and uniqueness of the
  stable family.
* `TauCeti.HadamardPerron.exists_uniform_isHadamardPerronStableFamily`: uniform `(γ, δ)` depending
  only on `(r₁, r')`, independent of the ambient spaces and splittings.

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

/-- Two families of bijections whose inverses agree on the Hadamard–Perron box share the same
stable graph families. -/
theorem congr_box {Φ₁ Φ₂ : ℤ → V ≃ V}
    (h : IsHadamardPerronStableFamily E F r γ lam' μ' Φ₁ ψ)
    (hrev : ∀ n, EqOn (Φ₁ n).symm (Φ₂ n).symm (hadamardPerronBox E F r)) :
    IsHadamardPerronStableFamily E F r γ lam' μ' Φ₂ ψ := by
  have hsub (n : ℤ) : hadamardPerronGraph r (ψ n) ⊆ hadamardPerronBox E F r :=
    h.symm_image_inter n ▸ inter_subset_right
  refine ⟨h.map_zero, h.contDiffOn, h.mapsTo, h.norm_fderiv_lt,
    fun n ↦ by
      rw [image_congr fun z hz ↦ (hrev n (hsub (n + 1) hz)).symm]
      exact h.symm_image_inter n,
    fun n y hy z hz hyz ↦ by
      rw [← hrev n (hsub (n + 1) hy), ← hrev n (hsub (n + 1) hz)]
      exact h.mul_norm_sub_lt n y hy z hz hyz,
    fun n z zs C ν hν hν' h0 hbox horb hdecay ↦
      h.mem_graph_of_forward n z zs C ν hν hν' h0 hbox (fun L ↦ by
        refine (Φ₁ (n + L)).eq_symm_apply.1 ?_
        rw [hrev (n + L) (hbox (L + 1)), ← horb L, (Φ₂ (n + L)).symm_apply_apply]) hdecay⟩

variable {A' : ℤ → E →L[ℝ] E} {B' : ℤ → F →L[ℝ] F} {κ θ : ℝ} {γ δ : ℝ≥0}

/-- **Uniqueness of the stable family.** Let `V` be the orthogonal sum of `E` and `F`, and let the
inverses of the maps `Φ n` be `C¹` perturbations of the split linear maps `y + x ↦ B' n y + A' n x`
with `‖B' n y‖ ≥ κ ‖y‖` and `‖A' n‖ ≤ θ`, where `γ ≤ 1`, `δ (1 + γ) ^ 2 ≤ γ (κ - θ)` and
`θ + δ (1 + γ) < κ - (1 + γ) δ`. Two stable families for the same slope `γ` agree on the ball. Their
rates `λ'` and `μ'` may differ.

In `exists_isHadamardPerronStableFamily`, `B' n` and `A' n` are the inverses of the linear parts
`B n` and `A n` of `Φ n`, and `κ = λ⁻¹` and `θ = μ⁻¹`. -/
theorem eqOn {χ : ℤ → F → E} {lam₁ μ₁ lam₂ μ₂ : ℝ}
    (hψ : IsHadamardPerronStableFamily E F r γ lam₁ μ₁ Φ ψ)
    (hχ : IsHadamardPerronStableFamily E F r γ lam₂ μ₂ Φ χ) (hEF : Eᗮ = F)
    (hΦ : ∀ n, IsC1PerturbedSplit F E (B' n) (A' n) κ θ δ r (Φ n).symm) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (κ - θ)) (hgap : θ + δ * (1 + γ) < κ - (1 + γ) * δ)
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
    (hΦ : ∀ n, IsC1PerturbedSplit F E (B' n) (A' n) κ θ δ r (Φ n).symm) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (κ - θ)) (hgap : θ + δ * (1 + γ) < κ - (1 + γ) * δ)
    (hr : 0 < r)
    (hΦ0 : ∀ n (y : F) (x : E), fderiv ℝ (Φ n).symm 0 (y + x : V) = B' n y + A' n x)
    (n : ℤ) : fderiv ℝ (ψ n) 0 = 0 := by
  simpa only [neg_neg] using (isHadamardPerronStableFamily_iff.1 hψ).fderiv_zero_eq_zero
    (hEF ▸ E.orthogonal_orthogonal) (fun n ↦ hΦ (-n - 1)) hγ hsmall hgap hr
    (fun n ↦ hΦ0 (-n - 1)) (-n)

end IsHadamardPerronStableFamily

/-- **The hypotheses on the inverses.** Let `A` and `B` be invertible with `‖A x‖ ≥ μ ‖x‖` and
`‖B‖ ≤ λ`, where `μ > 0`, and let `Φ` be a bijection of `V` fixing zero. Suppose that on the box
the inverse of `Φ` is `C¹` and the components in `F` and `E` of its derivative differ from those of
the inverse of the split linear map `x + y ↦ A x + B y` by at most `δ` in norm. Then the inverse of
`Φ` satisfies the hypotheses of the Hadamard–Perron theorem, for the subspaces in the other order,
with the rates `λ⁻¹` and `μ⁻¹`. -/
theorem isC1PerturbedSplit_symm {A : E ≃L[ℝ] E} {B : F ≃L[ℝ] F} {μ lam : ℝ} {δ : ℝ≥0} {Φ : V ≃ V}
    (hμ : 0 < μ) (hA : ∀ x, μ * ‖x‖ ≤ ‖A x‖) (hB : ‖(B : F →L[ℝ] F)‖ ≤ lam)
    (hΦ₀ : Φ 0 = 0) (hΦ : ContDiffOn ℝ 1 Φ.symm (hadamardPerronBox E F r))
    (hF : ∀ z ∈ hadamardPerronBox E F r, ‖F.orthogonalProjectionOnto ∘L fderiv ℝ Φ.symm z -
      (B.symm : F →L[ℝ] F) ∘L F.orthogonalProjectionOnto‖ ≤ δ)
    (hE : ∀ z ∈ hadamardPerronBox E F r, ‖E.orthogonalProjectionOnto ∘L fderiv ℝ Φ.symm z -
      (A.symm : E →L[ℝ] E) ∘L E.orthogonalProjectionOnto‖ ≤ δ) :
    IsC1PerturbedSplit F E (B.symm : F →L[ℝ] F) (A.symm : E →L[ℝ] E) lam⁻¹ μ⁻¹ δ r Φ.symm := by
  refine ⟨by rw [Equiv.symm_apply_eq, hΦ₀], fun y ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ (inv_pos.2 hμ).le fun x ↦ ?_,
    hadamardPerronBox_comm E F r ▸ hΦ, hadamardPerronBox_comm E F r ▸ hF,
    hadamardPerronBox_comm E F r ▸ hE⟩
  · rcases ((norm_nonneg (B : F →L[ℝ] F)).trans hB).eq_or_lt with rfl | hlam
    · simp
    rw [inv_mul_le_iff₀ hlam]
    simpa using (B : F →L[ℝ] F).le_of_opNorm_le hB (B.symm y)
  · rw [le_inv_mul_iff₀ hμ]
    simpa using hA (A.symm x)

end Reverse

/-- **The stable Hadamard–Perron theorem at fixed rate conditions.** Given
`RateConditions lam⁻¹ μ⁻¹ γ δ` with strict cone gap `δ * (1 + γ) ^ 2 < γ * (lam⁻¹ - μ⁻¹)`, any
sequence of bijections `Φ n` whose inverses satisfy the perturbed-split condition on
`hadamardPerronBox F E r` admits a stable family of graph maps `ψ n : F → E`, unique on
`ball 0 r`. -/
theorem exists_isHadamardPerronStableFamily_of_rateConditions {E F : Submodule ℝ V}
    [CompleteSpace E] [CompleteSpace F] (hEF : Eᗮ = F) {μ lam : ℝ} {γ δ : ℝ≥0}
    (h : RateConditions lam⁻¹ μ⁻¹ γ δ) (hsmall : δ * (1 + γ) ^ 2 < γ * (lam⁻¹ - μ⁻¹))
    {A : ℤ → E ≃L[ℝ] E} {B : ℤ → F ≃L[ℝ] F} {r : ℝ} {Φ : ℤ → V ≃ V}
    (hΦ : ∀ n, IsC1PerturbedSplit F E ((B n).symm : F →L[ℝ] F) ((A n).symm : E →L[ℝ] E)
      lam⁻¹ μ⁻¹ δ r (Φ n).symm) :
    ∃ ψ, IsHadamardPerronStableFamily E F r γ (stableRate μ⁻¹ γ δ) (unstableRate lam⁻¹ γ δ)
        Φ ψ ∧
      ∀ χ, IsHadamardPerronStableFamily E F r γ (stableRate μ⁻¹ γ δ) (unstableRate lam⁻¹ γ δ)
        Φ χ → ∀ n, EqOn (χ n) (ψ n) (ball 0 r) := by
  have hFE : Fᗮ = E := hEF ▸ E.orthogonal_orthogonal
  obtain ⟨φ, hφ, huniq⟩ := exists_isHadamardPerronFamily_of_rateConditions hFE h hsmall
    (A := fun n ↦ ((B (-n - 1)).symm : F →L[ℝ] F)) (B := fun n ↦ ((A (-n - 1)).symm : E →L[ℝ] E))
    (f := fun n ↦ (Φ (-n - 1)).symm) (fun n ↦ hΦ _) (fun n ↦ (B (-n - 1)).symm.surjective)
  refine ⟨fun n ↦ φ (-n), isHadamardPerronStableFamily_iff.2 (by simpa only [neg_neg] using hφ),
    fun χ hχ n ↦ ?_⟩
  simpa only [neg_neg] using huniq _ (isHadamardPerronStableFamily_iff.1 hχ) (-n)

/-- **The stable Hadamard–Perron theorem.** Let `V` be the orthogonal sum of the complete subspaces
`E` and `F`, for instance in finite dimension, and let `0 < λ < 1` and `λ < μ`. For every small
enough slope `γ > 0` there is `δ₀ > 0` such that for `δ < δ₀` the rates `λ' = μ⁻¹ + (1 + γ⁻¹) δ` and
`μ' = (λ⁻¹ - (1 + γ) δ) / (1 + γ)` satisfy `max 1 λ' < μ'` and the following holds.

Let `Φ n`, for `n : ℤ`, be bijections of `V` fixing zero, and let `A n` and `B n` be invertible.
Suppose that on the box of radius `r` the inverses of the maps `Φ n` are `C¹` perturbations of size
`δ` of the inverses of the split linear maps `x + y ↦ A n x + B n y`, and that
`‖(B n)⁻¹ y‖ ≥ λ⁻¹ ‖y‖` and `‖(A n)⁻¹‖ ≤ μ⁻¹`. By `isC1PerturbedSplit_symm`, the bounds follow from
`‖A n x‖ ≥ μ ‖x‖` and `‖B n‖ ≤ λ`. Then there is a family of graphs of maps `ψ n : F → E` with the
properties of `IsHadamardPerronStableFamily`, and the maps of any other such family agree with `ψ n`
on the ball. -/
theorem exists_isHadamardPerronStableFamily {E F : Submodule ℝ V} [CompleteSpace E]
    [CompleteSpace F] (hEF : Eᗮ = F) {μ lam : ℝ} (hlam₀ : 0 < lam) (hlam : lam < 1)
    (hμ : lam < μ) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ < γ₀ → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀,
      max 1 (stableRate μ⁻¹ γ δ) < unstableRate lam⁻¹ γ δ ∧
      ∀ (A : ℤ → E ≃L[ℝ] E) (B : ℤ → F ≃L[ℝ] F) (r : ℝ) (Φ : ℤ → V ≃ V),
        (∀ n, IsC1PerturbedSplit F E ((B n).symm : F →L[ℝ] F) ((A n).symm : E →L[ℝ] E)
          lam⁻¹ μ⁻¹ δ r (Φ n).symm) →
        ∃ ψ, IsHadamardPerronStableFamily E F r γ (stableRate μ⁻¹ γ δ) (unstableRate lam⁻¹ γ δ)
            Φ ψ ∧
          ∀ χ, IsHadamardPerronStableFamily E F r γ (stableRate μ⁻¹ γ δ) (unstableRate lam⁻¹ γ δ)
            Φ χ → ∀ n, EqOn (χ n) (ψ n) (ball 0 r) := by
  have hFE : Fᗮ = E := hEF ▸ E.orthogonal_orthogonal
  have hrates : max 1 μ⁻¹ < lam⁻¹ :=
    max_lt ((one_lt_inv₀ hlam₀).2 hlam) (inv_strictAnti₀ hlam₀ hμ)
  obtain ⟨γ₀, hγ₀, H⟩ := exists_isHadamardPerronFamily_of_surjective hFE hrates
  refine ⟨γ₀, hγ₀, fun γ hγ hγγ₀ ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, H'⟩ := H γ hγ hγγ₀
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨(H' δ hδ).1.rate_gap, fun A B r Φ hΦ ↦ ?_⟩⟩
  obtain ⟨φ, hφ, huniq⟩ := (H' δ hδ).2 (fun n ↦ (B (-n - 1)).symm) (fun n ↦ (A (-n - 1)).symm) r
    (fun n ↦ (Φ (-n - 1)).symm) (fun n ↦ hΦ _) fun n ↦ (B (-n - 1)).symm.surjective
  refine ⟨fun n ↦ φ (-n), isHadamardPerronStableFamily_iff.2 (by simpa only [neg_neg] using hφ),
    fun χ hχ n ↦ ?_⟩
  simpa only [neg_neg] using huniq _ (isHadamardPerronStableFamily_iff.1 hχ) (-n)

section UniformRates

private theorem stable_rate_bounds_of_small {r₁ r' : ℝ} {γ δ : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1)
    (hδ_st : (δ : ℝ) ≤ (1 - r₁) / (2 * (1 + (γ : ℝ)⁻¹)))
    (hδ_un : (δ : ℝ) ≤ (r₁⁻¹ - r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (2 * (1 + (γ : ℝ))))
    (hμ'_pos : 0 < unstableRate r₁⁻¹ γ δ) :
    stableRate r₁ γ δ < 1 ∧ Real.sqrt (1 + (γ : ℝ) ^ 2) / unstableRate r₁⁻¹ γ δ ≤ r' := by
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
    have hnn : 0 ≤ (1 + (γ : ℝ)) * (δ : ℝ) := by positivity
    have hbound : r'⁻¹ * (1 + (γ : ℝ)) ^ 2 ≤ r₁⁻¹ - (1 + (γ : ℝ)) * (δ : ℝ) := by linarith
    have hr'pos : 0 < r' := hr₁0.trans hr₁'
    calc Real.sqrt (1 + (γ : ℝ) ^ 2) ≤ 1 + (γ : ℝ) := hsqrt_le
      _ = r' * (r'⁻¹ * (1 + (γ : ℝ)) ^ 2) / (1 + (γ : ℝ)) := by field_simp
      _ ≤ r' * ((r₁⁻¹ - (1 + (γ : ℝ)) * (δ : ℝ)) / (1 + (γ : ℝ))) := by
          rw [mul_div_assoc]; gcongr

private theorem exists_delta_of_threshold {r₁ r' : ℝ} {γ δ₀ : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1)
    (hγ_small : (γ : ℝ) ≤ (r' / r₁ - 1) / 8)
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
  refine ⟨⟨d₀, hd₀_pos.le⟩, by exact_mod_cast hd₀_pos,
    NNReal.coe_lt_coe.1 ((min_le_left _ _).trans_lt (half_lt_self (by exact_mod_cast hδ₀))),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

private theorem exists_gamma_of_threshold {r₁ r' : ℝ} {γ_m : ℝ≥0}
    (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hγm : 0 < γ_m) :
    ∃ γ : ℝ≥0, 0 < γ ∧ γ < γ_m ∧ γ < 1 ∧ (γ : ℝ) ≤ 1 / 2 ∧
      (γ : ℝ) ≤ (r' / r₁ - 1) / 8 := by
  have hlim : 1 < r' / r₁ := (one_lt_div hr₁0).2 hr₁'
  let c₀ : ℝ := min ((γ_m : ℝ) / 2) (min (1 / 2) ((r' / r₁ - 1) / 8))
  have hc₀_pos : 0 < c₀ := lt_min (half_pos (by exact_mod_cast hγm))
    (lt_min (by norm_num) (by linarith))
  have hhalf : c₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨⟨c₀, hc₀_pos.le⟩, by exact_mod_cast hc₀_pos,
    NNReal.coe_lt_coe.1 ((min_le_left _ _).trans_lt (half_lt_self (by exact_mod_cast hγm))),
    by exact_mod_cast (lt_of_le_of_lt hhalf (by norm_num : (1 / 2 : ℝ) < 1)),
    hhalf, (min_le_right _ _).trans (min_le_right _ _)⟩

/-- **Uniform slope and perturbation bounds for the stable Hadamard–Perron theorem.** For any
rates `0 < r₁ < r' < 1`, there exist `γ ∈ (0, 1)` and `δ > 0`, depending only on `r₁` and `r'`,
satisfying `RateConditions r₁⁻¹ r₁ γ δ`, `stableRate r₁ γ δ < 1`, and
`√(1 + γ²) / unstableRate r₁⁻¹ γ δ ≤ r'`, such that for every orthogonal decomposition `V = E ⊕ F`
into complete subspaces and every sequence of bijections `Φ n` whose inverses satisfy the
perturbed-split condition on `hadamardPerronBox F E r`, there exists a stable family of graph maps
`ψ n : F → E`, unique on `ball 0 r`. -/
theorem exists_uniform_isHadamardPerronStableFamily.{u}
    {r₁ r' : ℝ} (hr₁0 : 0 < r₁) (hr₁' : r₁ < r') (hr'1 : r' < 1) :
    ∃ γ δ : ℝ≥0, 0 < γ ∧ γ < 1 ∧ 0 < δ ∧
      RateConditions r₁⁻¹ r₁ γ δ ∧
      stableRate r₁ γ δ < 1 ∧
      Real.sqrt (1 + (γ : ℝ) ^ 2) / unstableRate r₁⁻¹ γ δ ≤ r' ∧
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        {E F : Submodule ℝ V} [CompleteSpace E] [CompleteSpace F],
        Eᗮ = F →
        ∀ (A : ℤ → E ≃L[ℝ] E) (B : ℤ → F ≃L[ℝ] F) (r : ℝ) (Φ : ℤ → V ≃ V),
          (∀ n, IsC1PerturbedSplit F E ((B n).symm : F →L[ℝ] F)
            ((A n).symm : E →L[ℝ] E) r₁⁻¹ r₁ δ r (Φ n).symm) →
          ∃ ψ, IsHadamardPerronStableFamily E F r γ
              (stableRate r₁ γ δ) (unstableRate r₁⁻¹ γ δ) Φ ψ ∧
            ∀ χ, IsHadamardPerronStableFamily E F r γ
              (stableRate r₁ γ δ) (unstableRate r₁⁻¹ γ δ) Φ χ →
              ∀ n, EqOn (χ n) (ψ n) (ball 0 r) := by
  have hr₁1 : r₁ < 1 := hr₁'.trans hr'1
  have hr₁_lt_inv : r₁ < r₁⁻¹ := hr₁1.trans ((one_lt_inv₀ hr₁0).2 hr₁1)
  have hmax : max 1 r₁ < r₁⁻¹ := max_lt ((one_lt_inv₀ hr₁0).2 hr₁1) hr₁_lt_inv
  obtain ⟨γ_rc, hγ_rc, H_rc⟩ := exists_slope_threshold hmax
  obtain ⟨γ, hγ_pos, hγ_lt_rc, hγ_lt1, hγ_half, hγ_small⟩ :=
    exists_gamma_of_threshold hr₁0 hr₁' hγ_rc
  obtain ⟨δ_rc, hδ_rc, Hδ_rc⟩ := H_rc γ hγ_pos hγ_lt_rc
  obtain ⟨δ, hδ_pos, hδ_lt_rc, hδ_st, hδ_un⟩ :=
    exists_delta_of_threshold hr₁0 hr₁' hr'1 hγ_small hγ_half hδ_rc
  have hRC : RateConditions r₁⁻¹ r₁ γ δ := Hδ_rc δ hδ_lt_rc
  have hsmall : δ * (1 + γ) ^ 2 < γ * (r₁⁻¹ - r₁) := by
    obtain ⟨δ', hδδ', hδ'⟩ := exists_between hδ_lt_rc
    exact (mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.2 hδδ') (by positivity)).trans_le
      (Hδ_rc δ' hδ').cone_gap
  obtain ⟨hst, hcontr⟩ := stable_rate_bounds_of_small hr₁0 hr₁' hr'1
    hδ_st hδ_un (zero_lt_one.trans ((le_max_left ..).trans_lt hRC.rate_gap))
  refine ⟨γ, δ, hγ_pos, hγ_lt1, hδ_pos, hRC, hst, hcontr, fun hEF A B r Φ hΦ ↦ ?_⟩
  have hinv := exists_isHadamardPerronStableFamily_of_rateConditions (μ := r₁⁻¹) (lam := r₁)
    hEF (by simpa only [inv_inv] using hRC) (by simpa only [inv_inv] using hsmall)
    (A := A) (B := B) (r := r) (Φ := Φ) (by simpa only [inv_inv] using hΦ)
  simpa only [inv_inv] using hinv

end UniformRates

end TauCeti.HadamardPerron

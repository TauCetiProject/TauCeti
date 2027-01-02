/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Schouten
public import TauCeti.Geometry.Manifold.Multivector.Splitting.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Recenter
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.Poisson.Descent
import TauCeti.Geometry.Manifold.Multivector.Splitting.Composition
import TauCeti.Geometry.Manifold.Multivector.Splitting.Step

/-!
# The Weinstein splitting theorem

Let `π` be a Poisson bivector field on a manifold `M` and let `x` be an interior point at which `π`
has rank `2r`. Weinstein's splitting theorem gives coordinates
`(p₁, …, p_r, q₁, …, q_r, y₁, …, y_s)` centred at `x` in which

`π = ∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ} + θ(y)`

for a Poisson bivector field `θ` in the coordinates `y` with `θ(0) = 0`
(`TauCeti.MultivectorField.IsPoisson.exists_isSplittingChart_apply_zero`). If the rank of `π` is
constant near `x`, the coordinates can be chosen with `θ = 0`
(`TauCeti.MultivectorField.IsPoisson.exists_isSplittingChart_zero`). If `π` is nondegenerate at `x`
there are no coordinates `y`
(`TauCeti.MultivectorField.IsPoisson.exists_isSplittingChart_zero_of_rank_eq_finrank`).

The proof is by induction on `r`. As long as the transverse bivector field does not vanish at the
origin, a canonical pair splits off from it
(`TauCeti.MultivectorField.IsPoisson.exists_isSplittingChart`), and the charts are composed
(`TauCeti.MultivectorField.IsSplittingChart.transTransverse`).

The canonical pairs are indexed by a finite type `ι` with `r` elements, and `y` takes values in a
normed space `F` of dimension `dim M - 2r`.

## References

* A. Weinstein, *The local structure of Poisson manifolds*, J. Differential Geom. 18 (1983),
  523–557, Theorem 2.1.
* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 3.2.
-/

public section

noncomputable section

open Filter Manifold Module Set
open scoped ContDiff Topology

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {π : MultivectorField I M 2} {x : M}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **Poisson bivector fields in coordinates.** Near an interior point, a Poisson bivector field is
a Poisson bivector field `θ` on a vector space `F` of the dimension of the manifold: there is a
splitting chart without canonical pairs, centred at the point. -/
theorem IsPoisson.exists_isSplittingChart_of_isEmpty [IsEmpty ι] (hπ : π.IsPoisson)
    (hx : I.IsInteriorPoint x) (hF : finrank ℝ F = finrank ℝ E) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞)
      (θ : MultivectorField 𝓘(ℝ, F) F 2),
      x ∈ Φ.source ∧ Φ x = 0 ∧ θ.IsPoisson ∧ IsSplittingChart π Φ θ := by
  let A : E ≃L[ℝ] ((ι → ℝ) × (ι → ℝ)) × F :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod, hF])
  let Φ₀ := (extChartPartialDiffeomorph I ∞ x).recenter (extChartPartialDiffeomorph I ∞ x x) A
  have hx₀ : x ∈ Φ₀.source := by simpa [Φ₀] using hx
  have hΦ₀ : Φ₀ x = 0 := by simp [Φ₀]
  obtain ⟨Φ, ρ, r, hr, hxΦ, -, hΦt, hρ, hΦ⟩ := Φ₀.exists_target_eq_ball_prod_univ le_rfl hx₀
  have hΦx : Φ x = 0 := by
    rw [(hΦ x hxΦ).2, hρ, Prod.mk.eta, hΦ₀]
  -- There are no canonical pairs, so `y` determines the point.
  have hinj {y z : M} (hy : y ∈ Φ.source) (hz : z ∈ Φ.source) (hyz : (Φ y).2 = (Φ z).2) : y = z :=
    Φ.injOn hy hz (Prod.ext (Subsingleton.elim _ _) hyz)
  have hsurj : SurjOn (fun z ↦ (Φ z).2) Φ.source univ := fun w _ ↦
    have hw : ((Φ₀ x).1, w) ∈ Φ.target := hΦt ▸ ⟨Metric.mem_ball_self hr, mem_univ w⟩
    ⟨_, Φ.map_target hw, congrArg Prod.snd (Φ.right_inv hw)⟩
  obtain ⟨θ, hθπ, hθ⟩ := hπ.exists_apply_snd_eq_apply_mvfderiv_comp Φ hsurj
    fun f g y hy z hz hyz ↦ by rw [hinj hy hz hyz]
  refine ⟨Φ, θ, hxΦ, hΦx, hθπ, isSplittingChart_iff.2 fun y hy α β ↦ ?_⟩
  have hd (γ : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ) :
      mvfderiv I (γ.comp (.inr ℝ _ F) ∘ fun z ↦ (Φ z).2) y = γ.comp (mvfderiv I Φ y) := by
    have hcoe : γ.comp (.inr ℝ _ F) ∘ (fun z ↦ (Φ z).2) = γ ∘ Φ := funext fun z ↦
      congrArg γ (Prod.ext (Subsingleton.elim _ _) rfl : ((0, (Φ z).2) : _ × F) = Φ z)
    rw [hcoe]
    ext1 v
    exact γ.mvfderiv_comp_apply (Φ.mdifferentiableAt (by simp) hy) v
  have h := hθ (α.comp (.inr ℝ _ F)) (β.comp (.inr ℝ _ F)) y hy
  rw [hd, hd] at h
  rw [Fintype.sum_empty, zero_add]
  exact h.symm

/-- The splitting theorem at the origin of a vector space `V`, by induction on the number of
canonical pairs. The space `V` is in the universe of the spaces `Fin m → ℝ` of the transverse
coordinates. -/
private theorem IsPoisson.exists_isSplittingChart_apply_zero_aux (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {θ : MultivectorField 𝓘(ℝ, V) V 2}, θ.IsPoisson → θ.rank 0 = 2 * n →
      finrank ℝ F + 2 * n = finrank ℝ V →
      ∃ (Φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, ((Fin n → ℝ) × (Fin n → ℝ)) × F) V
          (((Fin n → ℝ) × (Fin n → ℝ)) × F) ∞) (θ' : MultivectorField 𝓘(ℝ, F) F 2),
        0 ∈ Φ.source ∧ Φ 0 = 0 ∧ θ'.IsPoisson ∧ IsSplittingChart θ Φ θ' := by
  induction n with
  | zero =>
    intro V _ _ _ θ hθ _ hF
    exact hθ.exists_isSplittingChart_of_isEmpty BoundarylessManifold.isInteriorPoint
      (by simpa using hF)
  | succ n ih =>
    intro V _ _ _ θ hθ hr hF
    have h0 : θ 0 ≠ 0 := fun h ↦ by simp [rank_eq_zero_of_apply_eq_zero h] at hr
    obtain ⟨Φ, θ₁, h0Φ, hΦ0, hθ₁, hΦ⟩ := hθ.exists_isSplittingChart (ι := Unit)
      (F := Fin (finrank ℝ F + 2 * n) → ℝ) BoundarylessManifold.isInteriorPoint h0
      (by rw [finrank_fin_fun]; omega)
    have hr₁ : θ₁.rank 0 = 2 * n := by
      have := hΦ.rank_eq h0Φ
      rw [hr, hΦ0, Fintype.card_unit, Prod.snd_zero] at this
      omega
    obtain ⟨Ψ, θ', h0Ψ, hΨ0, hθ', hΨ⟩ := ih hθ₁ hr₁ (by rw [finrank_fin_fun])
    let e : Unit ⊕ Fin n ≃ Fin (n + 1) := Fintype.equivOfCardEq (by simp [add_comm])
    refine ⟨Φ.transTransverse Ψ e, θ', ?_, Φ.transTransverse_apply_eq_zero Ψ e hΦ0 hΨ0, hθ',
      hΦ.transTransverse hΨ e⟩
    rw [PartialDiffeomorph.transTransverse_source]
    exact ⟨h0Φ, by simpa [hΦ0] using h0Ψ⟩

/-- **The Weinstein splitting theorem.** Let `π` be a Poisson bivector field on a manifold `M`
modelled on `E`, and let `x` be an interior point at which `π` has rank `2r`, where `r` is the
number of elements of `ι`. If `F` is a vector space of dimension `dim E - 2r`, there are coordinates
`(p, q, y)` centred at `x`, with `p` and `q` indexed by `ι` and `y` in `F`, and a Poisson bivector
field `θ` on `F` with `θ(0) = 0`, such that `π = ∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ} + θ(y)` in these
coordinates. -/
theorem IsPoisson.exists_isSplittingChart_apply_zero (hπ : π.IsPoisson) (hx : I.IsInteriorPoint x)
    (hr : π.rank x = 2 * Fintype.card ι) (hF : finrank ℝ F + 2 * Fintype.card ι = finrank ℝ E) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞)
      (θ : MultivectorField 𝓘(ℝ, F) F 2),
      x ∈ Φ.source ∧ Φ x = 0 ∧ θ.IsPoisson ∧ θ 0 = 0 ∧ IsSplittingChart π Φ θ := by
  -- Pass to coordinates, split there, and compose the charts.
  obtain ⟨Φ, θ, hxΦ, hΦx, hθ, hΦ⟩ := hπ.exists_isSplittingChart_of_isEmpty (ι := Empty)
    (F := Fin (finrank ℝ E) → ℝ) hx (finrank_fin_fun ℝ)
  have hrθ : θ.rank 0 = 2 * Fintype.card ι := by
    have := hΦ.rank_eq hxΦ
    rw [hr, hΦx, Fintype.card_empty, Prod.snd_zero] at this
    omega
  obtain ⟨Ψ, θ', h0Ψ, hΨ0, hθ', hΨ⟩ := hθ.exists_isSplittingChart_apply_zero_aux (F := F) _ hrθ
    (by rw [hF, finrank_fin_fun])
  let e : Empty ⊕ Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (by simp)
  have hsrc : x ∈ (Φ.transTransverse Ψ e).source := by
    rw [PartialDiffeomorph.transTransverse_source]
    exact ⟨hxΦ, by simpa [hΦx] using h0Ψ⟩
  have hzero := Φ.transTransverse_apply_eq_zero Ψ e hΦx hΨ0
  have hchart := hΦ.transTransverse hΨ e
  have h0 := (hchart.apply_snd_eq_zero_iff hsrc).2 hr
  rw [hzero] at h0
  exact ⟨Φ.transTransverse Ψ e, θ', hsrc, hzero, hθ', h0, hchart⟩

/-- **The Weinstein splitting theorem**, with numbered coordinates: near every interior point `x` a
Poisson bivector field is `∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ} + θ(y)` in coordinates
`(p₁, …, p_r, q₁, …, q_r, y₁, …, y_s)` centred at `x`, with `θ` Poisson and `θ(0) = 0`. Here `2r` is
the rank of `π` at `x`, and `s + 2r` is the dimension. -/
theorem IsPoisson.exists_isSplittingChart_fin (hπ : π.IsPoisson) (hx : I.IsInteriorPoint x) :
    ∃ r s : ℕ, π.rank x = 2 * r ∧ s + 2 * r = finrank ℝ E ∧
      ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, ((Fin r → ℝ) × (Fin r → ℝ)) × (Fin s → ℝ)) M
          (((Fin r → ℝ) × (Fin r → ℝ)) × (Fin s → ℝ)) ∞)
        (θ : MultivectorField 𝓘(ℝ, Fin s → ℝ) (Fin s → ℝ) 2),
        x ∈ Φ.source ∧ Φ x = 0 ∧ θ.IsPoisson ∧ θ 0 = 0 ∧ IsSplittingChart π Φ θ := by
  obtain ⟨r, hr⟩ := (π.even_rank x).exists_two_nsmul
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hr
  have hle := π.rank_le_finrank x
  have hs : finrank ℝ E - 2 * r + 2 * r = finrank ℝ E := by omega
  exact ⟨r, finrank ℝ E - 2 * r, hr, hs,
    hπ.exists_isSplittingChart_apply_zero hx (by simpa using hr) (by simpa using hs)⟩

/-- **The regular case of the Weinstein splitting theorem.** Near an interior point where a Poisson
bivector field `π` has locally constant rank `2r`, where `r` is the number of elements of `ι`, it is
`∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ}` in coordinates `(p, q, y)` centred at the point. -/
theorem IsPoisson.exists_isSplittingChart_zero (hπ : π.IsPoisson) (hx : I.IsInteriorPoint x)
    (hr : ∀ᶠ y in 𝓝 x, π.rank y = 2 * Fintype.card ι)
    (hF : finrank ℝ F + 2 * Fintype.card ι = finrank ℝ E) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞,
      x ∈ Φ.source ∧ Φ x = 0 ∧ IsSplittingChart π Φ 0 := by
  obtain ⟨Φ, θ, hxΦ, hΦx, -, -, hΦ⟩ :=
    hπ.exists_isSplittingChart_apply_zero (F := F) hx hr.self_of_nhds hF
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 hr
  refine ⟨Φ.restrOpen s hso, ?_, ?_, (hΦ.restrOpen hso).zero_of_rank_eq fun y hy ↦ hs y ?_⟩
  · rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨hxΦ, hxs⟩
  · rw [PartialDiffeomorph.coe_restrOpen, hΦx]
  · rw [PartialDiffeomorph.restrOpen_source] at hy
    exact hy.2

omit [FiniteDimensional ℝ F] in
/-- **The symplectic case of the Weinstein splitting theorem.** Near an interior point `x` where the
rank of a Poisson bivector field `π` is the dimension `2r` of the manifold, `π` is
`∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ}` in coordinates `(p, q)` centred at `x`, without transverse coordinates. Here
`F` is the zero space. -/
theorem IsPoisson.exists_isSplittingChart_zero_of_rank_eq_finrank [Subsingleton F]
    (hπ : π.IsPoisson) (hx : I.IsInteriorPoint x) (hr : π.rank x = finrank ℝ E)
    (hE : 2 * Fintype.card ι = finrank ℝ E) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞,
      x ∈ Φ.source ∧ Φ x = 0 ∧ IsSplittingChart π Φ 0 := by
  have hF : finrank ℝ F = 0 := finrank_zero_of_subsingleton
  obtain ⟨Φ, θ, hxΦ, hΦx, -, -, hΦ⟩ := hπ.exists_isSplittingChart_apply_zero (F := F) hx
    (hr.trans hE.symm) (by rw [hF, zero_add, hE])
  exact ⟨Φ, hxΦ, hΦx, θ.eq_zero_of_finrank_lt (by rw [hF]; simp) ▸ hΦ⟩

end TauCeti.MultivectorField

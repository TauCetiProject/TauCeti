/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.Complex.PolynomialBranch.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.PolynomialBranch.Descent
import TauCeti.Analysis.Normed.Module.ThinCones

/-!
# The Micallef–White theorem: polynomial normal form for finitely many branches

Let `V` be a real Banach space with finitely many branched discs through the origin. The branches
are written in finitely many real linear coordinate systems `L e : ℂ × W ≃L[ℝ] V`, for `e` in a
finite type `D`: each branch is `z ↦ L e (z ^ k, F z)` with `F = o(‖z‖ ^ k)` to first order, its
tangent line is `L e (ℂ × 0)`, branches with a common tangent line use the same `L e`, and the
lines `L e (ℂ × 0)` for distinct `e` meet only in the origin. For branches with a common tangent
line, substitute powers of the variable which give
them a common order `K`, and consider the differences between every rotation of one branch by a
`K`-th root of unity and every branch, the rotations of a branch itself included. This file shows
that if each of these differences vanishes near `0` or has a nonzero leading monomial, then **one**
`C¹` change of coordinates of `V`, with derivative the identity at the origin, makes all branches
polynomial at once
(`TauCeti.exists_openPartialHomeomorph_apply_branch_eq_sum`).

This is the last step of the theorem of Micallef and White on the local structure of
pseudoholomorphic curves: near a point through which finitely many branches pass, the curve is
`C¹`-equivalent to a union of polynomially parametrized discs, so that local intersection numbers
and the number of double points absorbed in a singularity can be computed for polynomials. For
`J`-holomorphic branches, the leading monomials of these differences come from the Hartman–Wintner
theorem; here their existence is a hypothesis.

The branches are grouped by their tangent line `L (ℂ × 0)`. For each line,
`TauCeti.exists_contDiffOn_apply_eq_sub_sum` gives a correction of the normal coordinate supported
in a thin cone around the line. The cones of distinct lines meet only in the origin, so the
corrections do not interfere and their sum may be subtracted from the identity. The result has
derivative the identity at the origin, and the inverse function theorem applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E.
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Corrections in disjoint cones -/

/-- A correction supported in a thin cone around one line vanishes along a branch tangent to another
line. -/
private theorem eventually_apply_symm_branch_eq_zero {T T' : (ℂ × W) ≃L[ℝ] V} {δ : ℝ} (hδ : 0 < δ)
    (hcones : ∀ x w x' w', ‖w‖ ≤ δ * ‖x‖ → ‖w'‖ ≤ δ * ‖x'‖ → T (x, w) = T' (x', w') → x = 0)
    {h : ℂ × W → W} (h0 : ∀ w, h (0, w) = 0)
    (hcone : ∀ᶠ x in 𝓝 0, ∀ w, h (x, w) ≠ 0 → ‖w‖ ≤ δ * ‖x‖)
    {k : ℕ} (hk : k ≠ 0) {F : ℂ → W} (hF : IsC1LittleOPow F k) :
    ∀ᶠ z in 𝓝 0, h (T'.symm (T (z ^ k, F z))) = 0 := by
  have hbr : Tendsto (fun z ↦ (T'.symm (T (z ^ k, F z))).1) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z ↦ (T'.symm (T (z ^ k, F z))).1) 0 := by
      have := hF.contDiffAt.continuousAt
      fun_prop
    have hT0 : T'.symm (T (0, 0)) = 0 := by rw [Prod.mk_zero_zero, map_zero, map_zero]
    simpa [ContinuousAt, hk, hF.apply_zero hk, hT0] using hc
  filter_upwards [hbr.eventually hcone, isLittleO_iff.1 hF.isLittleO hδ] with z hz hFz
  by_contra hne
  rw [norm_pow, norm_norm, ← norm_pow] at hFz
  have hx : z ^ k = 0 := hcones _ _ _ _ hFz (hz _ hne) (T'.apply_symm_apply _).symm
  have hFz' : F z = 0 := by rw [pow_eq_zero_iff hk |>.1 hx, hF.apply_zero hk]
  rw [hx, hFz', Prod.mk_zero_zero, map_zero, map_zero] at hne
  exact hne (h0 0)

/-! ### The change of coordinates -/

/-- Subtracting from the identity finitely many corrections of the normal coordinates, each with
vanishing derivative at the origin, gives a local `C¹` diffeomorphism. -/
private theorem exists_openPartialHomeomorph_eq_sub_sum [CompleteSpace V] {D : Type*} [Fintype D]
    (L : D → (ℂ × W) ≃L[ℝ] V) {h : D → ℂ × W → W} (h0 : ∀ e, h e (0, 0) = 0)
    (hD : ∀ e, HasFDerivAt (h e) (0 : ℂ × W →L[ℝ] W) 0)
    (hC : ∀ e, ∃ ρ > 0, ContDiffOn ℝ 1 (h e) (Metric.ball 0 ρ ×ˢ Set.univ)) :
    ∃ Ψ : OpenPartialHomeomorph V V, (∀ v, Ψ v = v - ∑ e, L e (0, h e ((L e).symm v))) ∧
      0 ∈ Ψ.source ∧ Ψ 0 = 0 ∧ HasFDerivAt Ψ (.id ℝ V) 0 ∧ ContDiffOn ℝ 1 Ψ Ψ.source ∧
      ContDiffOn ℝ 1 Ψ.symm Ψ.target := by
  choose ρ hρ hC using hC
  let g : V → V := fun v ↦ v - ∑ e, L e (0, h e ((L e).symm v))
  let s : Set V := ⋂ e, (L e).symm ⁻¹' (Metric.ball 0 (ρ e) ×ˢ Set.univ)
  have hs : IsOpen s := isOpen_iInter_of_finite fun e ↦
    (Metric.isOpen_ball.prod isOpen_univ).preimage (L e).symm.continuous
  have h0s : (0 : V) ∈ s := by simp [s, hρ]
  have hgC : ContDiffOn ℝ 1 g s := by
    refine contDiffOn_id.sub (ContDiffOn.sum fun e _ ↦ ?_)
    exact (L e).contDiff.comp_contDiffOn (contDiffOn_const.prodMk
      ((hC e).comp (L e).symm.contDiff.contDiffOn (Set.iInter_subset _ e)))
  have hgD : HasFDerivAt g (.id ℝ V) 0 := by
    have hterm (e : D) : HasFDerivAt (fun v ↦ L e (0, h e ((L e).symm v))) (0 : V →L[ℝ] V) 0 := by
      have h1 : HasFDerivAt (h e) (0 : ℂ × W →L[ℝ] W) ((L e).symm 0) := by
        rw [map_zero]
        exact hD e
      refine ((L e).hasFDerivAt.comp (0 : V) ((hasFDerivAt_const (0 : ℂ) (0 : V)).prodMk
        (h1.comp (0 : V) (L e).symm.hasFDerivAt))).congr_fderiv ?_
      ext v
      simp
    simpa using (hasFDerivAt_id (0 : V)).fun_sub (HasFDerivAt.fun_sum fun e _ ↦ hterm e)
  have hL0 (e : D) : L e (0, 0) = 0 := map_zero (L e)
  have hg0 : g 0 = 0 := by simp [g, ← Prod.mk_zero_zero, h0, hL0]
  obtain ⟨Ψ, hΨg, hΨ0, hΨs, hΨC⟩ := ContDiffOn.exists_openPartialHomeomorph hgC hs h0s le_rfl
    (e := .refl ℝ V) (by rw [hgD.fderiv, ContinuousLinearEquiv.coe_refl])
  exact ⟨Ψ, fun v ↦ congrFun hΨg v, hΨ0, by rw [hΨg, hg0], by rwa [hΨg],
    by rw [hΨg]; exact hgC.mono hΨs, hΨC⟩

variable {ι D : Type*} [Finite ι] {K : ℕ} {k : ι → ℕ} {F : ι → ℂ → W} {d : ι → D}
  [FiniteDimensional ℂ W]

/-- The correction for the branches with a given tangent line. -/
private theorem exists_correction_of_line (hK : K ≠ 0) (hk : ∀ i, k i ∣ K)
    (hF : ∀ i, IsC1LittleOPow (F i) (k i))
    (hlead : ∀ i j, d i = d j → ∀ ζ : ℂ, ζ ^ K = 1 → HasLeadingMonomialOrEventuallyEqZero
      fun z ↦ F i ((ζ * z) ^ (K / k i)) - F j (z ^ (K / k j))) {δ : ℝ} (hδ : 0 < δ) (e : D) :
    ∃ h : ℂ × W → W, (∃ ρ > 0, ContDiffOn ℝ 1 h (Metric.ball 0 ρ ×ˢ Set.univ)) ∧
      HasFDerivAt h (0 : ℂ × W →L[ℝ] W) 0 ∧ (∀ w, h (0, w) = 0) ∧
      (∀ᶠ x in 𝓝 0, ∀ w, h (x, w) ≠ 0 → ‖w‖ ≤ δ * ‖x‖) ∧
      ∀ i, d i = e → ∃ (N : ℕ) (c : ℕ → W), ∀ᶠ z in 𝓝 0,
        h (z ^ k i, F i z) = F i z - ∑ m ∈ Finset.Ioc (k i) N, z ^ m • c m := by
  obtain ⟨h, hC, hD, h0, hcone, N, c, hbr⟩ := exists_contDiffOn_apply_eq_sub_sum
    (ι := {i // d i = e}) hK (fun i ↦ hk i) (fun i ↦ hF i)
    (fun i j ↦ hlead i j (i.property.trans j.property.symm)) hδ
  exact ⟨h, hC, hD 0, h0, hcone, fun i hi ↦ ⟨N, c ⟨i, hi⟩, hbr ⟨i, hi⟩⟩⟩

/-- **Simultaneous polynomial normal form (Micallef–White).** Let `z ↦ L (d i) (z ^ k i, F i z)`,
for `i` in a finite type, be branched discs through the origin of `V`, where `F i = o(‖z‖ ^ k i)`
to first order and the coordinates `L e : ℂ × W ≃L[ℝ] V`, for `e` in a finite type `D`, map
`ℂ × 0` to lines which pairwise meet only in the origin. Let `K` be a common multiple of the orders
`k i`, and assume that for branches `i` and `j` with the same tangent line, after the substitutions
which give both the order `K`, every rotation of the first differs from the second by a function
which vanishes near `0` or has a nonzero leading monomial.

Then there is a `C¹` diffeomorphism `Ψ` between neighbourhoods of the origin in `V`, with `Ψ 0 = 0`
and derivative the identity there, which transforms all branches into polynomial ones: near `z = 0`,
`Ψ (L (d i) (z ^ k i, F i z)) = L (d i) (z ^ k i, p i z)` with `p i` a polynomial with exponents
greater than `k i`. -/
theorem exists_openPartialHomeomorph_apply_branch_eq_sum [CompleteSpace V] [Finite D]
    (L : D → (ℂ × W) ≃L[ℝ] V)
    (hL : ∀ e e', e ≠ e' → ∀ x x', L e (x, 0) = L e' (x', 0) → x = 0)
    (hK : K ≠ 0) (hk : ∀ i, k i ∣ K) (hF : ∀ i, IsC1LittleOPow (F i) (k i))
    (hlead : ∀ i j, d i = d j → ∀ ζ : ℂ, ζ ^ K = 1 → HasLeadingMonomialOrEventuallyEqZero
      fun z ↦ F i ((ζ * z) ^ (K / k i)) - F j (z ^ (K / k j))) :
    ∃ Ψ : OpenPartialHomeomorph V V, 0 ∈ Ψ.source ∧ Ψ 0 = 0 ∧ HasFDerivAt Ψ (.id ℝ V) 0 ∧
      ContDiffOn ℝ 1 Ψ Ψ.source ∧ ContDiffOn ℝ 1 Ψ.symm Ψ.target ∧
      ∃ (N : ι → ℕ) (c : ι → ℕ → W), ∀ i, ∀ᶠ z in 𝓝 0,
        L (d i) (z ^ k i, F i z) ∈ Ψ.source ∧ Ψ (L (d i) (z ^ k i, F i z)) =
          L (d i) (z ^ k i, ∑ m ∈ Finset.Ioc (k i) (N i), z ^ m • c i m) := by
  classical
  cases nonempty_fintype D
  -- Choose cones which are pairwise disjoint away from the origin.
  obtain ⟨δ, hcones, hδ : 0 < δ⟩ := ((eventually_all.2 fun e ↦ eventually_all.2 fun e' ↦
    eventually_imp_distrib_left.2 fun hee' : e ≠ e' ↦
      eventually_forall_eq_zero_of_apply_eq_apply (T := (L e : ℂ × W →L[ℝ] V))
        (T' := (L e' : ℂ × W →L[ℝ] V)) fun x x' h ↦
          ⟨hL e e' hee' x x' h, hL e' e hee'.symm x' x h.symm⟩).and self_mem_nhdsWithin).exists
  choose h hC hD h0 hcone hbr using exists_correction_of_line hK hk hF hlead hδ
  choose N c hbr using fun i ↦ hbr (d i) i rfl
  obtain ⟨Ψ, hΨg, hΨ0, hΨz, hΨD, hΨC, hΨC'⟩ :=
    exists_openPartialHomeomorph_eq_sub_sum L (fun e ↦ h0 e 0) hD hC
  refine ⟨Ψ, hΨ0, hΨz, hΨD, hΨC, hΨC', N, c, fun i ↦ ?_⟩
  have hki : k i ≠ 0 := fun h ↦ hK (Nat.eq_zero_of_zero_dvd (h ▸ hk i))
  have hsource : ∀ᶠ z in 𝓝 0, L (d i) (z ^ k i, F i z) ∈ Ψ.source := by
    have hc : ContinuousAt (fun z ↦ L (d i) (z ^ k i, F i z)) 0 := by
      have := (hF i).contDiffAt.continuousAt
      fun_prop
    refine hc.eventually (Ψ.open_source.mem_nhds ?_)
    simpa [hki, (hF i).apply_zero hki, show L (d i) (0, 0) = 0 from map_zero _] using hΨ0
  have hother : ∀ᶠ z in 𝓝 0, ∀ e, d i ≠ e → h e ((L e).symm (L (d i) (z ^ k i, F i z))) = 0 :=
    eventually_all.2 fun e ↦ eventually_imp_distrib_left.2 fun he ↦
      eventually_apply_symm_branch_eq_zero hδ
        (fun x w x' w' hw hw' h ↦ (hcones _ e he x w x' w' hw hw' h).1) (h0 e) (hcone e) hki (hF i)
  filter_upwards [hsource, hother, hbr i] with z h1 h2 h3
  refine ⟨h1, ?_⟩
  have hsum : ∑ e, L e (0, h e ((L e).symm (L (d i) (z ^ k i, F i z)))) =
      L (d i) (0, h (d i) (z ^ k i, F i z)) := by
    rw [Finset.sum_eq_single (d i) (fun e _ he ↦ by rw [h2 e he.symm, Prod.mk_zero_zero, map_zero])
      (by simp), ContinuousLinearEquiv.symm_apply_apply]
  rw [hΨg, hsum, ← map_sub, h3]
  simp

end TauCeti

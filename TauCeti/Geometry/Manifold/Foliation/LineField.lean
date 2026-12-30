/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Foliation.Chart
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.Foliation.Flow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Foliations of rank one

A distribution of rank one, or line field, is always involutive, because the Lie bracket of two
multiples of a vector field is again a multiple of it. So a `C^n` line field, `1 ≤ n`, is the
tangent distribution of a foliation of rank one.

Let `v` be a vector field that is tangent to such a foliation `F` and does not vanish. Near every
interior point there is a *flow box*: a foliation chart with values in `ℝ × Q` that carries `v` to
the constant field `(1, 0)`. The horizontal lines of a flow box, read back in the manifold, are
integral curves of `v`. It follows that the leaves of `F` are exactly the trajectories of `v`. The
field `v` need not be complete.

## Main definitions

* `TauCeti.Foliation.ofLineField`: the foliation of rank one with a given tangent line field.

## Main results

* `TauCeti.isInvolutiveDistribution_of_finrank_eq_one`: line fields are involutive.
* `TauCeti.Foliation.exists_isFoliationChart_mfderiv_eq`: flow boxes for a field tangent to a
  foliation of rank one, at an interior point where the field does not vanish.
* `TauCeti.Foliation.exists_isFoliationChart_of_isInteriorPoint`: foliation charts of a foliation of
  rank one about the interior points of a manifold with boundary or corners.
* `PartialDiffeomorph.isMIntegralCurveOn_symm_mk`: the horizontal lines of a flow box are integral
  curves.
* `TauCeti.Foliation.leaf_eq_image_flowOf`: the leaves of a foliation of rank one are the
  trajectories of a field without zeros that is tangent to it.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.22
  (canonical form near a regular point) and Chapter 19 (foliations).
-/

public section

noncomputable section

open Filter Module Set
open TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-- **Horizontal lines of a flow box are integral curves.** If the differential of a partial
diffeomorphism `φ : M → ℝ × Q` carries the vector field `v` to the constant field `(1, 0)`, then the
curves `t ↦ φ⁻¹ (t, q)` are integral curves of `v`, for the times at which they are defined. -/
theorem PartialDiffeomorph.isMIntegralCurveOn_symm_mk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : ℕ∞ω}
    (φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × Q) M (ℝ × Q) m) (hm : m ≠ 0)
    {v : (x : M) → TangentSpace I x}
    (hφ : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, ℝ × Q) φ y (v y) = ((1, 0) : ℝ × Q)) (q : Q) :
    IsMIntegralCurveOn (fun t ↦ φ.symm (t, q)) v {t | (t, q) ∈ φ.target} := by
  intro t ht
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Q) (fun s : ℝ ↦ (s, q)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : ℝ × Q)) :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t q)).hasFDerivAt.hasMFDerivAt
  have h := (φ.symm.mdifferentiableAt hm ht).hasMFDerivAt.comp t hline
  refine (h.congr_mfderiv ?_).hasMFDerivWithinAt
  ext
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × Q) I φ.symm (t, q)) (one_smul ℝ ((1, 0) : ℝ × Q))).trans
    ((φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hm (Y := fun _ ↦ ((1, 0) : ℝ × Q)) hφ ht).trans
      (one_smul ℝ _).symm)

namespace TauCeti

section LineField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeparatingDual 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The Lie bracket at `x` of two sections of a family of lines lies in the line at `x`, if the
first section does not vanish at `x`: the second is then a differentiable multiple of the first. -/
private theorem mlieBracket_mem_of_finrank_eq_one [IsManifold I 1 M] [IsManifold I 2 M]
    {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} (hD : ∀ x, finrank 𝕜 (D x) = 1)
    {V W : Π x : M, TangentSpace I x} {x : M} (hV : MDifferentiableAt I I.tangent (T% V) x)
    (hW : MDifferentiableAt I I.tangent (T% W) x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y)
    (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) (hVx : V x ≠ 0) : mlieBracket I V W x ∈ D x := by
  let e := trivializationAt E (TangentSpace I) x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have he {y : M} (hy : y ∈ e.baseSet) (w : TangentSpace I y) :
      (e ⟨y, w⟩).2 = e.continuousLinearEquivAt 𝕜 y hy w :=
    ((congrFun (e.coe_continuousLinearEquivAt_eq (R := 𝕜) hy) w).trans
      (e.continuousLinearMapAt_apply_of_mem 𝕜 hy w)).symm
  -- A functional of the coordinates which does not vanish on `V x` gives the coefficient.
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) (x := (e ⟨x, V x⟩).2)
    (by rw [he hxe]; exact (map_ne_zero_iff _ (e.continuousLinearEquivAt 𝕜 x hxe).injective).2 hVx)
  have hcoord {Z : Π x : M, TangentSpace I x} (hZ : MDifferentiableAt I I.tangent (T% Z) x) :
      MDifferentiableAt I 𝓘(𝕜, 𝕜) (fun y ↦ ℓ (e ⟨y, Z y⟩).2) x :=
    ℓ.differentiableAt.comp_mdifferentiableAt ((e.mdifferentiableAt_section_iff I Z hxe).mp hZ)
  have hc : MDifferentiableAt I 𝓘(𝕜, 𝕜) (fun y ↦ (ℓ (e ⟨y, V y⟩).2)⁻¹ * ℓ (e ⟨y, W y⟩).2) x := by
    have hinv := DifferentiableAt.comp_mdifferentiableAt (f := fun y ↦ ℓ (e ⟨y, V y⟩).2)
      (differentiableAt_inv hℓ) (hcoord hV)
    exact hinv.mul (hcoord hW)
  have hWV : W =ᶠ[𝓝 x] (fun y ↦ (ℓ (e ⟨y, V y⟩).2)⁻¹ * ℓ (e ⟨y, W y⟩).2) • V := by
    filter_upwards [hVD, hWD, e.open_baseSet.mem_nhds hxe,
      (hcoord hV).continuousAt.eventually_ne hℓ] with y hyV hyW hy hy0
    have hVy : V y ≠ 0 := fun h ↦ hy0 (by rw [h, he hy, map_zero, map_zero])
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (hD y) hyV hVy] at hyW
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hyW
    have h : ℓ (e ⟨y, W y⟩).2 = t * ℓ (e ⟨y, V y⟩).2 := by
      rw [← ht, he hy, he hy, map_smul, map_smul, smul_eq_mul]
    rw [Pi.smul_apply', h, mul_comm t, inv_mul_cancel_left₀ hy0, ht]
  rw [EventuallyEq.rfl.mlieBracket_vectorField_eq hWV, mlieBracket_smul_right hc hV,
    mlieBracket_self, Pi.zero_apply, smul_zero, add_zero]
  exact Submodule.smul_mem _ _ hVD.self_of_nhds

/-- **Line fields are involutive.** A family of lines in the tangent spaces is involutive. It need
not be continuous. -/
theorem isInvolutiveDistribution_of_finrank_eq_one [IsManifold I 1 M] [IsManifold I 2 M]
    {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} (hD : ∀ x, finrank 𝕜 (D x) = 1) :
    IsInvolutiveDistribution I D := by
  refine isInvolutiveDistribution_iff.mpr fun U hU V W hV hW hVD hWD x hx ↦ ?_
  have hUx := hU.mem_nhds hx
  have hVx := (hV x hx).mdifferentiableAt hUx
  have hWx := (hW x hx).mdifferentiableAt hUx
  have hVD' := eventually_of_mem hUx hVD
  have hWD' := eventually_of_mem hUx hWD
  by_cases hV0 : V x = 0
  · by_cases hW0 : W x = 0
    · rw [mlieBracket_eq_zero_of_eq_zero hV0 hW0]
      exact Submodule.zero_mem _
    · rw [mlieBracket_swap_apply]
      exact Submodule.neg_mem _ (mlieBracket_mem_of_finrank_eq_one hD hWx hVx hWD' hVD' hW0)
  · exact mlieBracket_mem_of_finrank_eq_one hD hVx hWx hVD' hWD' hV0

/-- The `C^n` foliation of rank one, for `1 ≤ n`, whose tangent distribution is a given `C^n` line
field. -/
def Foliation.ofLineField [IsManifold I (n + 1) M] (D : Π x : M, Submodule 𝕜 (TangentSpace I x))
    (hD : letI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
      IsContMDiffDistribution I n 1 D) (hn : 1 ≤ n) : Foliation I n M 1 where
  one_le := hn
  distribution := D
  isContMDiffDistribution := hD
  isInvolutiveDistribution :=
    have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    have : IsManifold I 2 M := .of_le (n := n + 1) (by rw [← one_add_one_eq_two]; gcongr)
    isInvolutiveDistribution_of_finrank_eq_one hD.finrank_eq

/-- The tangent distribution of the foliation of a line field is the line field. -/
@[simp]
theorem Foliation.ofLineField_distribution [IsManifold I (n + 1) M]
    (D : Π x : M, Submodule 𝕜 (TangentSpace I x))
    (hD : letI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
      IsContMDiffDistribution I n 1 D) (hn : 1 ≤ n) (x : M) :
    (Foliation.ofLineField D hD hn).distribution x = D x :=
  (rfl)

end LineField

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (n + 1) M]
  {F : Foliation I n M 1} {v : (x : M) → TangentSpace I x} {x : M}

/-- A nonzero vector tangent to a foliation of rank one spans its tangent space. -/
theorem distribution_eq_span_singleton {w : TangentSpace I x} (hw : w ∈ F.distribution x)
    (hw0 : w ≠ 0) : F.distribution x = Submodule.span ℝ {w} :=
  eq_span_singleton_of_mem_of_finrank_eq_one (F.finrank_distribution x) hw hw0

variable [IsManifold I 1 M] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ Q] in
/-- The kernel of the second projection of `ℝ × Q` is spanned by `(1, 0)`. -/
private theorem span_singleton_one_zero_eq_ker_snd :
    Submodule.span ℝ {((1, 0) : ℝ × Q)} = LinearMap.ker (LinearMap.snd ℝ ℝ Q) := by
  ext w
  rw [Submodule.mem_span_singleton, LinearMap.mem_ker, LinearMap.snd_apply]
  refine ⟨?_, fun hw ↦ ⟨w.1, Prod.ext (by simp) (by simp [hw])⟩⟩
  rintro ⟨c, rfl⟩
  simp

/-- **Flow boxes.** Let `v` be a vector field tangent to a foliation `F` of rank one, `C^m` on a
neighbourhood `U` of an interior point `x`, with `1 ≤ m ≤ n` and `v x ≠ 0`. Then `x` lies in the
domain, contained in `U`, of a `C^m` foliation chart `φ` of `F` with `φ x = 0`, whose target is a
ball of `ℝ × Q` centred at `0`, and which carries `v` to the constant field `(1, 0)`. Here `Q` is
any space of the codimension of `F`. -/
theorem exists_isFoliationChart_mfderiv_eq (F : Foliation I n M 1) {m : ℕ∞} (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) ≤ n) (hQ : finrank ℝ Q + 1 = finrank ℝ E) {U : Set M} (hU : U ∈ 𝓝 x)
    (hv : ContMDiffOn I I.tangent m (T% v) U) (hvF : ∀ y ∈ U, v y ∈ F.distribution y)
    (hx : I.IsInteriorPoint x) (hx0 : v x ≠ 0) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × Q) M (ℝ × Q) m) (r : ℝ), F.IsFoliationChart φ ∧
      x ∈ φ.source ∧ φ x = 0 ∧ 0 < r ∧ φ.target = Metric.ball 0 r ∧ φ.source ⊆ U ∧
        ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, ℝ × Q) φ y (v y) = ((1, 0) : ℝ × Q) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hQ ▸ Nat.succ_pos _)
  have hm0 : (m : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hm : (1 : ℕ∞ω) ≤ m)).ne'
  obtain ⟨Φ₀, u, hxΦ₀, hΦ₀x, hu, hΦ₀⟩ :=
    exists_partialDiffeomorph_mfderiv_eq_const (n := n + 1) hm (by gcongr) hx hv hU hx0
  -- A linear equivalence carrying the constant value `u` to `(1, 0)`.
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] ℝ × Q, L u = (1, 0) := by
    let e : E ≃L[ℝ] ℝ × Q := .ofFinrankEq (by simp [← hQ, add_comm])
    obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (e.map_ne_zero_iff.2 hu) (show ((1, 0) : ℝ × Q) ≠ 0 by simp)
    exact ⟨e.trans A, hA⟩
  let Ψ := Φ₀.trans (L.toPartialDiffeomorph (n := m))
  have hΨs : Ψ.source = Φ₀.source := by simp [Ψ]
  have hΨv (y : M) (hy : y ∈ Ψ.source) :
      mfderiv I 𝓘(ℝ, ℝ × Q) Ψ y (v y) = ((1, 0) : ℝ × Q) := by
    refine (DFunLike.congr_fun (Φ₀.mfderiv_trans (L.toPartialDiffeomorph (n := m)) hm0 hy)
      (v y)).trans ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × Q) (L.toPartialDiffeomorph (n := m)) (Φ₀ y))
        (hΦ₀ y (hΨs ▸ hy))).trans ?_)
    rw [ContinuousLinearEquiv.coe_toPartialDiffeomorph, mfderiv_eq_fderiv, L.fderiv]
    exact hL
  -- Restrict to the interior of `U`, where `v` is tangent to `F`.
  let Φ := Ψ.restrOpen (interior U) isOpen_interior
  have hΦs : Φ.source = Ψ.source ∩ interior U := Ψ.restrOpen_source _
  have hΦ : (Φ : M → ℝ × Q) = Ψ := Ψ.coe_restrOpen _
  have hΦv (y : M) (hy : y ∈ Φ.source) :
      mfderiv I 𝓘(ℝ, ℝ × Q) Φ y (v y) = ((1, 0) : ℝ × Q) :=
    hΦ ▸ hΨv y (hΦs ▸ hy).1
  have hker (y : M) (hy : y ∈ Φ.source) : (F.distribution y).map
      (mfderiv I 𝓘(ℝ, ℝ × Q) Φ y).toLinearMap = LinearMap.ker (LinearMap.snd ℝ ℝ Q) := by
    have hv0 : v y ≠ 0 := fun h ↦ by
      have h0 := hΦv y hy
      rw [h, map_zero] at h0
      exact zero_ne_one (congrArg Prod.fst h0)
    have himage : (mfderiv I 𝓘(ℝ, ℝ × Q) Φ y).toLinearMap '' {v y} = {((1, 0) : ℝ × Q)} := by
      rw [image_singleton]
      exact congrArg _ (hΦv y hy)
    rw [distribution_eq_span_singleton (hvF y (interior_subset (hΦs ▸ hy).2)) hv0,
      Submodule.map_span, himage]
    exact span_singleton_one_zero_eq_ker_snd
  obtain ⟨φ, r, hφ, hxφ, hr, htarget, hsub, he⟩ :=
    F.exists_isFoliationChart_of_map_mfderiv_eq_ker_snd Φ hker
      (x := x) (hΦs ▸ ⟨hΨs ▸ hxΦ₀, mem_interior_iff_mem_nhds.2 hU⟩)
  have hφx : φ x = 0 := by simp [he, hΦ, Ψ, hΦ₀x]
  exact ⟨φ, r, hφ, hxφ, hφx, hr, hφx ▸ htarget,
    fun y hy ↦ interior_subset (hΦs ▸ hsub hy).2, fun y hy ↦ he ▸ hΦv y (hsub hy)⟩

omit [IsManifold I 1 M] in
/-- **Foliation charts about interior points.** Every interior point of a manifold with boundary or
corners lies in the domain of a `C^m` foliation chart of a `C^n` foliation of rank one, for
`1 ≤ m ≤ n`, whose target is a ball of `ℝ × Q`. -/
theorem exists_isFoliationChart_of_isInteriorPoint (F : Foliation I n M 1) {m : ℕ∞} (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) ≤ n) (hQ : finrank ℝ Q + 1 = finrank ℝ E) (hx : I.IsInteriorPoint x) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, ℝ × Q) M (ℝ × Q) m) (r : ℝ), F.IsFoliationChart φ ∧
      x ∈ φ.source ∧ 0 < r ∧ φ.target = Metric.ball (φ x) r := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  obtain ⟨U, hU, hxU, X, hX, hspan⟩ := F.isContMDiffDistribution.exists_span_singleton_eq x
  obtain ⟨φ, r, hφ, hxφ, hφx, hr, htarget, -⟩ :=
    F.exists_isFoliationChart_mfderiv_eq hm hmn hQ (hU.mem_nhds hxU) (hX.of_le hmn)
      (fun y hy ↦ (hspan y hy).1 ▸ Submodule.mem_span_singleton_self _) hx (hspan x hxU).2
  exact ⟨φ, r, hφ, hxφ, hr, hφx ▸ htarget⟩

section Leaf

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- Near each of its parameters, a curve tangent to a foliation of rank one moves along the
trajectory of a tangent field without zeros. -/
private theorem eventually_exists_flowOf_eq (hv : ContMDiff I I.tangent 1 (T% v))
    (hvF : ∀ y, v y ∈ F.distribution y) (hv0 : ∀ y, v y ≠ 0) {γ : ℝ → M}
    (hγ : F.IsLeafwisePath γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝[Icc 0 1] s, ∃ τ, (τ, γ s) ∈ flowDomain v ∧ flowOf v τ (γ s) = γ t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hdim : finrank ℝ (Fin (finrank ℝ E - 1) → ℝ) + 1 = finrank ℝ E := by
    have : Nontrivial E := ⟨v (γ s), 0, hv0 _⟩
    have := finrank_pos (R := ℝ) (M := E)
    simp only [finrank_fin_fun]
    omega
  obtain ⟨φ, r, hφ, hsφ, hφs, hr, htarget, -, hφv⟩ :=
    F.exists_isFoliationChart_mfderiv_eq (m := 1) le_rfl (by exact_mod_cast F.one_le) hdim
      univ_mem hv.contMDiffOn (fun y _ ↦ hvF y) BoundarylessManifold.isInteriorPoint (hv0 (γ s))
  have hcont : ContinuousWithinAt γ (Icc 0 1) s :=
    (isLeafwisePath_iff.1 hγ).1.continuousOn s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hsφ))
  filter_upwards [inter_mem_nhdsWithin (Icc 0 1) (Metric.ball_mem_nhds s hε)] with t ht
  -- Between `s` and `t` the curve stays in the flow box, so its transverse coordinate is constant.
  have hsub : uIcc s t ⊆ Icc 0 1 := ordConnected_Icc.uIcc_subset hs ht.1
  have hsrc : MapsTo γ (uIcc s t) φ.source := fun u hu ↦ hball
    ⟨(convex_ball s ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) ht.2 hu, hsub hu⟩
  have hsnd : (φ (γ t)).2 = 0 := by
    have h : (φ (γ s)).2 = (φ (γ t)).2 := by
      obtain hst | hts := le_total s t
      · rw [uIcc_of_le hst] at hsub hsrc
        exact hφ.snd_eq_of_isLeafwisePath one_ne_zero hγ hsub hsrc hst
      · rw [uIcc_of_ge hts] at hsub hsrc
        exact (hφ.snd_eq_of_isLeafwisePath one_ne_zero hγ hsub hsrc hts).symm
    rw [← h, hφs, Prod.snd_zero]
  have htφ : γ t ∈ φ.source := hsrc right_mem_uIcc
  have hφt : ((φ (γ t)).1, 0) = φ (γ t) := Prod.ext rfl hsnd.symm
  -- So the two points are joined by a horizontal line of the flow box, a trajectory of `v`.
  have hmem {a : ℝ} (ha : a ∈ uIcc 0 (φ (γ t)).1) : (a, 0) ∈ φ.target := by
    have h1 : (φ (γ t)).1 ∈ Metric.ball (0 : ℝ) r := by
      have h := htarget ▸ φ.map_source htφ
      rw [← Prod.mk_zero_zero, ← ball_prod_same] at h
      exact h.1
    rw [htarget, ← Prod.mk_zero_zero, ← ball_prod_same]
    exact ⟨(convex_ball 0 r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) h1 ha,
      Metric.mem_ball_self hr⟩
  have hcurve := ((φ.isMIntegralCurveOn_symm_mk one_ne_zero hφv 0).mono
    fun _ ha ↦ hmem ha).mem_flowDomain_and_flowOf_eq hv (y := γ s)
      (by rw [Prod.mk_zero_zero, ← hφs, φ.symm_apply_apply hsφ])
  exact ⟨_, hcurve.1, hcurve.2.trans (by rw [hφt, φ.symm_apply_apply htφ])⟩

/-- **The leaves of a foliation of rank one are trajectories.** Let `v` be a `C¹` vector field
without zeros that is tangent to a foliation `F` of rank one. Then the leaf of `F` through `x` is
the maximal trajectory of `v` through `x`. The field need not be complete. -/
theorem leaf_eq_image_flowOf (hv : ContMDiff I I.tangent 1 (T% v))
    (hvF : ∀ y, v y ∈ F.distribution y) (hv0 : ∀ y, v y ≠ 0) (x : M) :
    F.leaf x = (fun t ↦ flowOf v t x) '' {t | (t, x) ∈ flowDomain v} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- Lying on the same trajectory is an equivalence relation.
  let R (y z : M) : Prop := ∃ t, (t, y) ∈ flowDomain v ∧ flowOf v t y = z
  have hR : Equivalence R := by
    refine ⟨fun y ↦ ⟨0, mem_flowDomain_zero (hv y), flowOf_zero v y⟩, ?_, ?_⟩
    · rintro y _ ⟨t, ht, rfl⟩
      exact ⟨-t, neg_mem_flowDomain_flowOf ht, flowOf_neg_flowOf hv ht⟩
    · rintro y _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      exact ⟨s + t, (flowOf_add hv hs ht).1, (flowOf_add hv hs ht).2.symm⟩
  refine Subset.antisymm (fun y hy ↦ sameLeaf_le hR (fun y z hyz ↦ ?_) x y (mem_leaf.1 hy)) ?_
  · obtain ⟨γ, hγ, rfl, rfl⟩ := joinedByTangentCurve_iff.1 hyz
    exact isPreconnected_Icc.induction₂ (fun s t ↦ R (γ s) (γ t))
      (fun s hs ↦ eventually_exists_flowOf_eq hv hvF hv0 hγ hs)
      (fun _ _ _ _ _ _ ↦ hR.trans) (fun _ _ _ _ ↦ hR.symm)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · rintro _ ⟨t, ht, rfl⟩
    exact flowOf_mem_leaf hv hvF ht

end Leaf

end Foliation

end TauCeti

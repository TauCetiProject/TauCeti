/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Hahn–Banach for sublinear functions and a sandwich theorem for positive relations

For a sublinear function `N : E → ℝ` on a real vector space and a vector `v`, some linear
functional bounded above by `N` agrees with `N` at `v`. This is Mathlib's
`exists_extension_of_le_sublinear` applied to the functional `c • v ↦ c * N v` on the span of `v`.
If `E` is a topological additive group and `N` is bounded above on a neighbourhood of `0`, every
linear functional bounded above by `N` is continuous, so the functional can be taken continuous.

For sublinear functions `N₁`, `N₂`, a linear functional bounded above by `N₁ + N₂` is the sum of
linear functionals bounded above by `N₁` and by `N₂`. This is `exists_extension_of_le_sublinear`
on `E × E`, for the sublinear function `(u, w) ↦ N₁ u + N₂ w` and the functional `(u, u) ↦ g u`
on the diagonal. In terms of support functions, it says that the set of linear minorants of
`N₁ + N₂` is the sum of the sets of linear minorants of `N₁` and of `N₂`.

For a linear map `A : E →ₗ[ℝ] F` and a sublinear function `N : F → ℝ`, a linear functional
bounded above by `N ∘ A` is `h ∘ A` for a linear functional `h` on `F` bounded above by `N`. This
is `exists_extension_of_le_sublinear` on `E × F`, for the sublinear function `(u, w) ↦ N w` and
the functional `(u, A u) ↦ g u` on the graph of `A`. In terms of support functions, the linear
minorants of `N ∘ A` are the pullbacks along `A` of the linear minorants of `N`.

For two families `x i` and `y j` whose cones span `E` by differences, a linear functional `T` with
prescribed lower bounds `f i ≤ T (x i)` and upper bounds `T (y j) ≤ h j` exists exactly when every
equality `∑ aᵢ xᵢ = ∑ bⱼ yⱼ` with nonnegative coefficients respects the bounds,
`∑ aᵢ f i ≤ ∑ bⱼ h j`. This is the M. Riesz extension theorem for the cone of pairs
`(∑ bⱼ yⱼ - ∑ aᵢ xᵢ, t)` with `∑ bⱼ h j - ∑ aᵢ f i ≤ t`, and the functional `(0, t) ↦ t`.

## Main results

* `TauCeti.exists_linearMap_le_sublinear_apply_eq`: a linear functional `g ≤ N` with
  `g v = N v`.
* `TauCeti.exists_continuousLinearMap_le_sublinear_apply_eq`: the same with `g` continuous,
  when `N` is bounded above near `0`.
* `TauCeti.exists_linearMap_le_sublinear_add_eq`: a linear functional `g ≤ N₁ + N₂` splits as
  `g₁ + g₂` with `g₁ ≤ N₁` and `g₂ ≤ N₂`.
* `TauCeti.exists_linearMap_le_sublinear_comp_eq`: a linear functional `g ≤ N ∘ A` factors as
  `h ∘ A` with `h ≤ N`.
* `TauCeti.exists_linearMap_sandwich_iff`: a linear functional between prescribed lower values on
  one family and upper values on another exists iff positive relations respect the values.
* `TauCeti.exists_finsupp_sub_of_mem_span`: every vector in the span of a family is a difference
  of two nonnegative combinations of it, which gives the spanning hypothesis of the sandwich
  theorem.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. II,
  Section 7.3.a, pp. 89–94, where the sandwich theorem yields Hilbert space factorizations.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Hahn–Banach at one vector.** For a positively homogeneous subadditive `N : E → ℝ` and a
vector `v`, some linear functional bounded above by `N` takes the value `N v` at `v`. -/
theorem exists_linearMap_le_sublinear_apply_eq (N : E → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (N_add : ∀ x y, N (x + y) ≤ N x + N y)
    (v : E) : ∃ g : E →ₗ[ℝ] ℝ, (∀ x, g x ≤ N x) ∧ g v = N v := by
  have N_0 : N 0 = 0 := by simpa [two_mul] using N_hom 2 two_pos 0
  have hle (c : ℝ) : c * N v ≤ N (c • v) := by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h := N_add ((-c) • v) (c • v)
      rw [← add_smul, neg_add_cancel, zero_smul, N_0, N_hom _ (neg_pos.2 hc)] at h
      linarith
    · simp [N_0]
    · exact (N_hom c hc v).ge
  have H (c : ℝ) (hc : c • v = 0) : c • N v = 0 := by
    have h₁ := hle c
    have h₂ := hle (-c)
    rw [hc, N_0] at h₁
    rw [neg_smul, hc, neg_zero, N_0] at h₂
    rw [smul_eq_mul]
    linarith
  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' v (N v) H) N N_hom N_add (by
      rintro ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
      exact hle c)
  exact ⟨g, hg_le, (hg_eq ⟨v, Submodule.mem_span_singleton_self v⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)⟩

/-- **Continuous Hahn–Banach at one vector.** On a real vector space with a topology making it a
topological additive group, for a positively homogeneous subadditive `N : E → ℝ` that is bounded
above on a neighbourhood of `0` and a vector `v`, some continuous linear functional bounded above
by `N` takes the value `N v` at `v`. -/
theorem exists_continuousLinearMap_le_sublinear_apply_eq [TopologicalSpace E]
    [IsTopologicalAddGroup E] (N : E → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (N_add : ∀ x y, N (x + y) ≤ N x + N y)
    {C : ℝ} (hC : ∀ᶠ x in 𝓝 0, N x ≤ C) (v : E) :
    ∃ g : StrongDual ℝ E, (∀ x, g x ≤ N x) ∧ g v = N v := by
  obtain ⟨g, hg_le, hg_v⟩ := exists_linearMap_le_sublinear_apply_eq N N_hom N_add v
  -- `|g| ≤ C` near `0`, since `g ≤ N` at `x` and at `-x`.
  have hneg : ∀ᶠ x in 𝓝 (0 : E), N (-x) ≤ C := by
    simpa using (continuous_neg.tendsto (0 : E)).eventually (p := fun x ↦ N x ≤ C)
      (by simpa using hC)
  have habs : ∀ᶠ x in 𝓝 (0 : E), |g x| ≤ C := (hC.and hneg).mono fun x hx ↦ abs_le.2
    ⟨by linarith [hg_le (-x), map_neg g x], (hg_le x).trans hx.1⟩
  have hC0 : 0 ≤ C := by simpa using habs.self_of_nhds
  -- On the neighbourhood where `n • x` stays in the first one, `|g| ≤ C / n`.
  have hcont : ContinuousAt g 0 := by
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
    have hn0 : (0 : ℝ) < n := (div_nonneg hC0 hε.le).trans_lt hn
    rw [div_lt_iff₀ hε] at hn
    have hs : Tendsto (fun x : E ↦ n • x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_nsmul n).tendsto (0 : E)
    filter_upwards [hs.eventually habs] with x hx
    rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at hx
    rw [Real.dist_eq, sub_zero]
    nlinarith
  exact ⟨⟨g, continuous_of_continuousAt_zero g hcont⟩, hg_le, hg_v⟩

/-- **Splitting below a sum of sublinear functions.** For positively homogeneous subadditive
`N₁ N₂ : E → ℝ`, every linear functional bounded above by `N₁ + N₂` is the sum of a linear
functional bounded above by `N₁` and one bounded above by `N₂`. -/
theorem exists_linearMap_le_sublinear_add_eq (N₁ N₂ : E → ℝ)
    (N₁_hom : ∀ c : ℝ, 0 < c → ∀ x, N₁ (c • x) = c * N₁ x)
    (N₁_add : ∀ x y, N₁ (x + y) ≤ N₁ x + N₁ y)
    (N₂_hom : ∀ c : ℝ, 0 < c → ∀ x, N₂ (c • x) = c * N₂ x)
    (N₂_add : ∀ x y, N₂ (x + y) ≤ N₂ x + N₂ y) (g : E →ₗ[ℝ] ℝ) (hg : ∀ x, g x ≤ N₁ x + N₂ x) :
    ∃ g₁ g₂ : E →ₗ[ℝ] ℝ, (∀ x, g₁ x ≤ N₁ x) ∧ (∀ x, g₂ x ≤ N₂ x) ∧ g₁ + g₂ = g := by
  have N₁_0 : N₁ 0 = 0 := by simpa [two_mul] using N₁_hom 2 two_pos 0
  have N₂_0 : N₂ 0 = 0 := by simpa [two_mul] using N₂_hom 2 two_pos 0
  set D : Submodule ℝ (E × E) := LinearMap.ker (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
  have hD (p : E × E) : p ∈ D ↔ p.1 = p.2 := by simp [D, sub_eq_zero]
  obtain ⟨L, hL_eq, hL_le⟩ := exists_extension_of_le_sublinear
    ⟨D, (g.comp (LinearMap.fst ℝ E E)).domRestrict D⟩ (fun p => N₁ p.1 + N₂ p.2)
    (fun c hc p => by simp only [Prod.smul_fst, Prod.smul_snd, N₁_hom c hc, N₂_hom c hc]; ring)
    (fun p q => by
      simp only [Prod.fst_add, Prod.snd_add]
      linarith [N₁_add p.1 q.1, N₂_add p.2 q.2])
    (by
      rintro ⟨p, hp⟩
      simpa [(hD p).1 hp] using hg p.2)
  refine ⟨L.comp (LinearMap.inl ℝ E E), L.comp (LinearMap.inr ℝ E E), fun u => ?_, fun w => ?_, ?_⟩
  · simpa [N₂_0] using hL_le (u, 0)
  · simpa [N₁_0] using hL_le (0, w)
  · ext u
    simpa [← map_add] using hL_eq ⟨(u, u), (hD _).2 rfl⟩

/-- **Factoring through a linear map below a sublinear function.** For a linear map
`A : E →ₗ[ℝ] F` and a positively homogeneous subadditive `N : F → ℝ`, every linear functional on
`E` bounded above by `N ∘ A` is `h ∘ A` for a linear functional `h` on `F` bounded above by `N`.
-/
theorem exists_linearMap_le_sublinear_comp_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) (N : F → ℝ) (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (N_add : ∀ x y, N (x + y) ≤ N x + N y) (g : E →ₗ[ℝ] ℝ) (hg : ∀ x, g x ≤ N (A x)) :
    ∃ h : F →ₗ[ℝ] ℝ, (∀ y, h y ≤ N y) ∧ h ∘ₗ A = g := by
  have N_0 : N 0 = 0 := by simpa [two_mul] using N_hom 2 two_pos 0
  set D : Submodule ℝ (E × F) := LinearMap.ker (A ∘ₗ LinearMap.fst ℝ E F - LinearMap.snd ℝ E F)
  have hD (p : E × F) : p ∈ D ↔ A p.1 = p.2 := by simp [D, sub_eq_zero]
  obtain ⟨L, hL_eq, hL_le⟩ := exists_extension_of_le_sublinear
    ⟨D, (g ∘ₗ LinearMap.fst ℝ E F).domRestrict D⟩ (fun p => N p.2)
    (fun c hc p => N_hom c hc p.2) (fun p q => N_add p.2 q.2)
    (by
      rintro ⟨p, hp⟩
      simpa [← (hD p).1 hp] using hg p.1)
  -- `L` vanishes on `E × {0}`, since `L (u, 0) ≤ N 0 = 0` and likewise at `-u`.
  have hL0 (u : E) : L (u, 0) = 0 := by
    have h₁ := hL_le (u, 0)
    have h₂ := hL_le (-(u, 0))
    simp only [map_neg, Prod.snd_neg, neg_zero, N_0] at h₁ h₂
    linarith
  refine ⟨L ∘ₗ LinearMap.inr ℝ E F, fun y => by simpa using hL_le (0, y), ?_⟩
  ext u
  have h := hL_eq ⟨(u, 0) + (0, A u), (hD _).2 (by simp)⟩
  simp only [LinearPMap.mk_apply, LinearMap.domRestrict_apply, map_add, hL0] at h
  simpa using h

/-- The M. Riesz extension step of `TauCeti.exists_linearMap_sandwich_iff`, for nonnegative
coefficients from arbitrary `ℝ≥0`-modules `A` and `B`. -/
private lemma exists_linearMap_le_sub {A B : Type*} [AddCommMonoid A] [Module ℝ≥0 A]
    [AddCommMonoid B] [Module ℝ≥0 B] (Lx : A →ₗ[ℝ≥0] E) (Ly : B →ₗ[ℝ≥0] E) (Lf : A →ₗ[ℝ≥0] ℝ)
    (Lh : B →ₗ[ℝ≥0] ℝ) (span : ∀ v, ∃ a b, v = Lx a - Ly b)
    (H : ∀ a b, Lx a = Ly b → Lf a ≤ Lh b) :
    ∃ T : E →ₗ[ℝ] ℝ, ∀ a b, T (Ly b - Lx a) ≤ Lh b - Lf a := by
  -- The cone of pairs `(Ly b - Lx a, t)` lying above the prescribed value `Lh b - Lf a`.
  let s : PointedCone ℝ (E × ℝ) :=
    { carrier := {p | ∃ a b, p.1 = Ly b - Lx a ∧ Lh b - Lf a ≤ p.2}
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      add_mem' := by
        rintro p q ⟨a, b, hp, hp'⟩ ⟨a', b', hq, hq'⟩
        refine ⟨a + a', b + b', ?_, ?_⟩
        · simp only [Prod.fst_add, hp, hq, map_add]
          abel
        · simp only [Prod.snd_add, map_add]
          linarith
      smul_mem' := by
        rintro ⟨c, hc⟩ p ⟨a, b, hp, hp'⟩
        refine ⟨c.toNNReal • a, c.toNNReal • b, ?_, ?_⟩
        · -- The scalar `⟨c, hc⟩` of the pointed cone acts as the real number `c`.
          change c • p.1 = _
          rw [map_smul, map_smul, ← smul_sub, NNReal.smul_def, Real.coe_toNNReal _ hc, hp]
        · change _ ≤ c * p.2
          rw [map_smul, map_smul, ← smul_sub, NNReal.smul_def, Real.coe_toNNReal _ hc,
            smul_eq_mul]
          exact mul_le_mul_of_nonneg_left hp' hc }
  -- Extend `(0, t) ↦ t` to a functional `g` that is nonnegative on the cone.
  obtain ⟨g, hg_eq, hg_nonneg⟩ := riesz_extension s
    ((LinearMap.snd ℝ E ℝ).toPMap ((⊥ : Submodule ℝ E).prod ⊤))
    (by
      intro p hs
      obtain ⟨a, b, hp, hp'⟩ := hs
      rw [show (p : E × ℝ).1 = 0 from (Submodule.mem_bot ℝ).1 p.property.1] at hp
      have := H a b (sub_eq_zero.1 hp.symm).symm
      simp only [LinearMap.toPMap_apply, LinearMap.snd_apply]
      linarith)
    (by
      rintro ⟨v, t⟩
      obtain ⟨a, b, hv⟩ := span (-v)
      refine ⟨⟨(0, Lh b - Lf a - t), Submodule.zero_mem _, trivial⟩, a, b, ?_, ?_⟩
      · simp only [Prod.fst_add, zero_add]
        rw [← neg_neg v, hv, neg_sub]
      · simp)
  refine ⟨-(g.comp (LinearMap.inl ℝ E ℝ)), fun a b ↦ ?_⟩
  have h0 := hg_eq ⟨(0, Lh b - Lf a), Submodule.zero_mem _, trivial⟩
  simp only [LinearMap.toPMap_apply, LinearMap.snd_apply] at h0
  have := hg_nonneg (Ly b - Lx a, Lh b - Lf a) ⟨a, b, rfl, le_rfl⟩
  rw [show (Ly b - Lx a, Lh b - Lf a) = (Ly b - Lx a, 0) + (0, Lh b - Lf a) by simp, map_add,
    h0] at this
  simp only [LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply]
  linarith

/-- **Sandwich theorem for positive relations.** Let `x : I → E` and `y : J → E` be families such
that every vector is a nonnegative combination of the `x i` minus a nonnegative combination of the
`y j`. A linear functional `T` with `f i ≤ T (x i)` for all `i` and `T (y j) ≤ h j` for all `j`
exists exactly when every equality `∑ aᵢ xᵢ = ∑ bⱼ yⱼ` with nonnegative coefficients satisfies
`∑ aᵢ f i ≤ ∑ bⱼ h j`. -/
theorem exists_linearMap_sandwich_iff {I J : Type*} (x : I → E) (y : J → E) (f : I → ℝ)
    (h : J → ℝ)
    (span : ∀ v : E, ∃ (a : I →₀ ℝ≥0) (b : J →₀ ℝ≥0),
      v = a.sum (fun i r ↦ (r : ℝ) • x i) - b.sum (fun j r ↦ (r : ℝ) • y j)) :
    (∃ T : E →ₗ[ℝ] ℝ, (∀ i, f i ≤ T (x i)) ∧ ∀ j, T (y j) ≤ h j) ↔
      ∀ (a : I →₀ ℝ≥0) (b : J →₀ ℝ≥0),
        a.sum (fun i r ↦ (r : ℝ) • x i) = b.sum (fun j r ↦ (r : ℝ) • y j) →
        a.sum (fun i r ↦ (r : ℝ) * f i) ≤ b.sum (fun j r ↦ (r : ℝ) * h j) := by
  constructor
  · rintro ⟨T, hTx, hTy⟩ a b hab
    calc a.sum (fun i r ↦ (r : ℝ) * f i) ≤ a.sum (fun i r ↦ (r : ℝ) * T (x i)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hTx i) (a i).coe_nonneg
      _ = T (b.sum fun j r ↦ (r : ℝ) • y j) := by simp [← hab, map_finsuppSum]
      _ ≤ b.sum (fun j r ↦ (r : ℝ) * h j) := by
          simp only [map_finsuppSum, map_smul, smul_eq_mul]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hTy j) (b j).coe_nonneg
  -- Nonnegative combinations are `ℝ≥0`-linear combinations.
  intro H
  obtain ⟨T, hT⟩ := exists_linearMap_le_sub (Finsupp.linearCombination ℝ≥0 x)
    (Finsupp.linearCombination ℝ≥0 y) (Finsupp.linearCombination ℝ≥0 f)
    (Finsupp.linearCombination ℝ≥0 h)
    (fun v ↦ by simpa [Finsupp.linearCombination_apply, NNReal.smul_def] using span v)
    (fun a b hab ↦ by
      simpa [Finsupp.linearCombination_apply, NNReal.smul_def] using
        H a b (by simpa [Finsupp.linearCombination_apply, NNReal.smul_def] using hab))
  refine ⟨T, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa using hT (Finsupp.single i 1) 0
  · simpa using hT 0 (Finsupp.single j 1)

/-- A vector in the real span of a family is a nonnegative combination of the family minus another
nonnegative combination of it. This supplies the spanning hypothesis of
`TauCeti.exists_linearMap_sandwich_iff` for a family spanning the space. -/
theorem exists_finsupp_sub_of_mem_span {I : Type*} {x : I → E} {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.range x)) :
    ∃ a b : I →₀ ℝ≥0,
      v = a.sum (fun i r ↦ (r : ℝ) • x i) - b.sum (fun i r ↦ (r : ℝ) • x i) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  refine ⟨c.mapRange Real.toNNReal Real.toNNReal_zero,
    (-c).mapRange Real.toNNReal Real.toNNReal_zero, ?_⟩
  rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp),
    Finsupp.sum_neg_index (by simp), ← Finsupp.sum_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← sub_smul, Real.coe_toNNReal', Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]

end TauCeti

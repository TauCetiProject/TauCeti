/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Flow.ShiftPerturbation
import TauCeti.Geometry.Manifold.Flow.StableTransversality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic

/-!
# Making an unstable and a stable set transverse

Let `X` be a smooth vector field on a compact boundaryless manifold, whose flow has a strict
Lyapunov function `f`: a continuous function which decreases along the nonconstant orbits. For
instance `X` can be the negative gradient of `f`. Let `p` and `q` be two points and `c` a level with
`f q < c < f p` on which `X` has no zero, and suppose that the unstable set of `p` and the stable
set of `q` are parametrized by smooth maps from vector spaces, as they are for hyperbolic zeros.
This file shows that arbitrarily small perturbations of `X`, supported near the level `c`, make the
two sets transverse
(`TauCeti.exists_frequently_span_unstableSet_sup_span_stableSet_eq_top`).

## The proof

Every orbit from `p` to `q` crosses the level `c`, so transversality need only be checked at one
point of each such orbit. There is `b < c` such that the time-`1` map of `X` carries the level `c`
below `b`. Take a finite-dimensional family of flow-box shifts `W · w`, supported between the levels
`b` and `c`, for which the endpoint at time `1` of the trajectory of `X + W · w` is a submersion in
the parameter and the time at all points of the level `c`
(`ContMDiff.exists_forall_surjective_mfderiv_flowOf_add`). The unstable set of `p` near the level
`c` is not changed by the perturbation, since its backward orbits lie above the support, and
neither is the stable set of `q` below the level `b`
(`TauCeti.mem_unstableSet_globalFlow_iff_of_eqOn`, `TauCeti.mem_stableSet_globalFlow_iff_of_eqOn`).
By parametric transversality there are parameters `w` near `0` and times `t` near `1` for which the
time-`t` map of `X + W · w` carries the first transversally to the second.

## Main results

* `TauCeti.mem_stableSet_globalFlow_iff_of_eqOn`, `TauCeti.mem_unstableSet_globalFlow_iff_of_eqOn`:
  whether a point lies in a stable or unstable set depends only on the field along its orbit.
* `TauCeti.exists_frequently_span_unstableSet_sup_span_stableSet_eq_top`: a finite-dimensional
  family of perturbations supported near a level, which makes an unstable and a stable set
  transverse for parameters arbitrarily near `0`.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227.
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 3.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Locality

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {X Y : (x : M) → TangentSpace I x} (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y))
  (hcX : IsCompleteVectorField X) (hcY : IsCompleteVectorField Y) {O : Set M} {p y : M}

include hX hY hcX hcY

/-- **The stable set depends only on the field along the orbits.** If two complete `C¹` fields agree
on an open set containing the forward orbit of `y` for one of them, then `y` lies in the stable set
of a point `p` for both of them or for neither. -/
theorem mem_stableSet_globalFlow_iff_of_eqOn (hO : IsOpen O) (hXY : EqOn Y X O)
    (hy : ∀ t, 0 ≤ t → globalFlow X hX hcX t y ∈ O) :
    y ∈ (globalFlow Y hY hcY).stableSet p ↔ y ∈ (globalFlow X hX hcX).stableSet p := by
  rw [Flow.mem_stableSet, Flow.mem_stableSet]
  refine tendsto_congr' ((eventually_ge_atTop 0).mono fun t ht ↦ ?_)
  have h := (hX.contMDiffOn (s := O)).flowOf_eq_of_eqOn hO hXY (hcX.mem_flowDomain t y)
    fun s hs ↦ by
      rw [flowOf_eq_globalFlow hX hcX]
      exact hy s (uIcc_of_le ht ▸ hs).1
  rw [← flowOf_eq_globalFlow hX hcX, ← flowOf_eq_globalFlow hY hcY]
  exact h.2

/-- **The unstable set depends only on the field along the orbits.** If two complete `C¹` fields
agree on an open set containing the backward orbit of `y` for one of them, then `y` lies in the
unstable set of a point `p` for both of them or for neither. -/
theorem mem_unstableSet_globalFlow_iff_of_eqOn (hO : IsOpen O) (hXY : EqOn Y X O)
    (hy : ∀ t, t ≤ 0 → globalFlow X hX hcX t y ∈ O) :
    y ∈ (globalFlow Y hY hcY).unstableSet p ↔ y ∈ (globalFlow X hX hcX).unstableSet p := by
  rw [Flow.mem_unstableSet, Flow.mem_unstableSet]
  refine tendsto_congr' ((eventually_le_atBot 0).mono fun t ht ↦ ?_)
  have h := (hX.contMDiffOn (s := O)).flowOf_eq_of_eqOn hO hXY (hcX.mem_flowDomain t y)
    fun s hs ↦ by
      rw [flowOf_eq_globalFlow hX hcX]
      exact hy s (uIcc_of_ge ht ▸ hs).2
  rw [← flowOf_eq_globalFlow hX hcX, ← flowOf_eq_globalFlow hY hcY]
  exact h.2

end Locality

/-- **Parametric transversality over open sets.** If the derivative of the family `F` in the
parameter is onto over `U × Ω`, then some slice with parameter in `Ω` is transverse to `j` at the
points of `U`. -/
private theorem exists_mem_forall_range_sup_range_eq_top [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M]
    {P Q S : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [TopologicalSpace HS] {J : ModelWithCorners ℝ ES HS} [J.Boundaryless] [TopologicalSpace S]
    [ChartedSpace HS S] [IsManifold J ∞ S] {F : P × S → M} {j : Q → M}
    (hF : ContMDiff (𝓘(ℝ, P).prod J) I ∞ F) (hj : ContMDiff 𝓘(ℝ, Q) I ∞ j) {U : Set P}
    (hU : IsOpen U) {Ω : Set S} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hsurj : ∀ u ∈ U, ∀ s ∈ Ω, Surjective (mfderiv J I (fun s ↦ F (u, s)) s)) :
    ∃ s ∈ Ω, ∀ u ∈ U, ∀ v, F (u, s) = j v →
      LinearMap.range ((mfderiv 𝓘(ℝ, P) I (fun u ↦ F (u, s)) u).toLinearMap : P →ₗ[ℝ] E) ⊔
        LinearMap.range ((mfderiv 𝓘(ℝ, Q) I j v).toLinearMap : Q →ₗ[ℝ] E) = ⊤ := by
  borelize ES
  let U' : TopologicalSpace.Opens P := ⟨U, hU⟩
  let Ω' : TopologicalSpace.Opens S := ⟨Ω, hΩ⟩
  have : Nonempty Ω' := hne.to_subtype
  let G : U' × Ω' → M := fun z ↦ F (z.1, z.2)
  have hG : ContMDiff (𝓘(ℝ, P).prod J) I ∞ G :=
    hF.comp (contMDiff_subtypeVal.prodMap contMDiff_subtypeVal)
  have hslice (z : U' × Ω') : Surjective (mfderiv J I (fun s ↦ G (z.1, s)) z.2) := by
    have h := mfderiv_comp (I' := J) z.2 (g := fun s ↦ F ((z.1 : P), s)) (f := Subtype.val)
      (((hF.comp (contMDiff_const.prodMk contMDiff_id)) _).mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (n := ∞) z.2).mdifferentiableAt (by simp))
    refine (congrArg (fun L : ES →L[ℝ] E ↦ Surjective L) h).mpr ?_
    exact (hsurj z.1 z.1.property z.2 z.2.property).comp
      (((isLocalDiffeomorph_subtype_val (n := ∞) z.2).mfderivToContinuousLinearEquiv
        (by simp)).surjective)
  have hnull := hG.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology hj
    (WithTop.coe_le_coe.2 le_top) fun z _ ↦ by
      refine top_unique (le_trans ?_ le_sup_left)
      intro v _
      obtain ⟨w, rfl⟩ := hslice z.1 v
      exact ⟨(0, w), ((hG z.1).mdifferentiableAt (by simp)).mfderiv_uncurry_apply_zero_mk
        (f := fun u s ↦ G (u, s)) w⟩
  obtain ⟨s, hs⟩ := hnull.dense_compl.nonempty
  refine ⟨s, s.property, fun u hu v huv ↦ ?_⟩
  by_contra hne
  refine hs ⟨(⟨u, hu⟩, v), huv, fun htop ↦ hne (top_unique (htop.ge.trans (sup_le_sup_right ?_ _)))⟩
  exact ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, P)) (U := U') (n := ∞)
    ⟨u, hu⟩).range_mfderiv_comp (g := fun u ↦ F (u, s)) (by simp)).le

/-- A continuous function which is less than `c` on a compact set is less than some `b < c` there,
and `b` may be chosen above any `a < c`. -/
private theorem exists_mem_Ioo_forall_lt {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {g : α → ℝ} (hg : Continuous g) {a c : ℝ} (hac : a < c)
    (hlt : ∀ x ∈ K, g x < c) : ∃ b ∈ Ioo a c, ∀ x ∈ K, g x < b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨b, hb⟩ := exists_between hac
    exact ⟨b, hb, by simp⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hg.continuousOn
  obtain ⟨b, hb, hbc⟩ := exists_between (max_lt hac (hlt x hx))
  exact ⟨b, ⟨(le_max_left _ _).trans_lt hb, hbc⟩, fun y hy ↦
    (isMaxOn_iff.1 hmax y hy).trans_lt ((le_max_right _ _).trans_lt hb)⟩

section Level

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [I.Boundaryless]
  {X Y : (x : M) → TangentSpace I x} (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y))
  (hcX : IsCompleteVectorField X) (hcY : IsCompleteVectorField Y) {f : M → ℝ} {p q : M}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {ιp : P → M} {ιq : Q → M}

/-- **Transversality is decided at one level.** Let `X` and `Y` agree above the level `c₁ < c` and
below the level `b`, and let the time `t` map of `Y` carry the level `c` below `b`. Then the
unstable set of `p` near the level `c`, and the stable set of `q` below `b`, are the same for both
fields. If the time `t` map of `Y` carries the first transversally to the second, then the unstable
and stable sets of `Y` are transverse along all orbits from `p` to `q`. -/
private theorem span_unstableSet_sup_span_stableSet_eq_top_of_level (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (globalFlow X hX hcX t y)) {b c c₁ : ℝ} (hc₁ : c₁ < c)
    (hqc : f q < c) (hcp : c < f p) (habove : EqOn Y X (f ⁻¹' Ioi c₁))
    (hbelow : EqOn Y X (f ⁻¹' Iio b)) (hιp : Continuous ιp) (hιq : Continuous ιq)
    (hrp : range ιp = (globalFlow X hX hcX).unstableSet p)
    (hrq : range ιq = (globalFlow X hX hcX).stableSet q) {t : ℝ}
    (ht : ∀ y, f y = c → f (flowOf Y t y) < b)
    (htrans : ∀ u v, f (ιp u) = c → flowOf Y t (ιp u) = ιq v →
      LinearMap.range
          ((mfderiv 𝓘(ℝ, P) I (fun u ↦ flowOf Y t (ιp u)) u).toLinearMap : P →ₗ[ℝ] E) ⊔
        LinearMap.range ((mfderiv 𝓘(ℝ, Q) I ιq v).toLinearMap : Q →ₗ[ℝ] E) = ⊤)
    {y : M} (hyp : y ∈ (globalFlow Y hY hcY).unstableSet p)
    (hyq : y ∈ (globalFlow Y hY hcY).stableSet q) :
    Submodule.span ℝ (mtangentConeAt I ((globalFlow Y hY hcY).unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt I ((globalFlow Y hY hcY).stableSet q) y) = ⊤ := by
  rw [flowOf_eq_globalFlow hY hcY] at ht htrans
  set φ := globalFlow X hX hcX
  set ψ := globalFlow Y hY hcY
  have hO₁ : IsOpen (f ⁻¹' Ioi c₁) := isOpen_Ioi.preimage hf
  have hO₂ : IsOpen (f ⁻¹' Iio b) := isOpen_Iio.preimage hf
  -- The unstable sets of `p` agree above `c₁`, and the stable sets of `q` agree below `b`.
  have hiffp (z : M) (hz : c₁ < f z) : z ∈ ψ.unstableSet p ↔ z ∈ φ.unstableSet p :=
    mem_unstableSet_globalFlow_iff_of_eqOn hX hY hcX hcY hO₁ habove fun s hs ↦
      hz.trans_le (by simpa [φ] using hanti z hs)
  have hiffq (z : M) (hz : f z < b) : z ∈ ψ.stableSet q ↔ z ∈ φ.stableSet q :=
    mem_stableSet_globalFlow_iff_of_eqOn hX hY hcX hcY hO₂ hbelow fun s hs ↦
      lt_of_le_of_lt (by simpa [φ] using hanti z hs) hz
  -- The orbit of `y` crosses the level `c`, at time `s` say.
  have hψc : Continuous fun s ↦ ψ s y := ψ.continuous continuous_id continuous_const
  obtain ⟨s₁, hs₁⟩ := ((hf.tendsto p).comp (Flow.mem_unstableSet.1 hyp)).eventually_const_lt hcp
    |>.exists
  obtain ⟨s₂, hs₂⟩ := ((hf.tendsto q).comp (Flow.mem_stableSet.1 hyq)).eventually_lt_const hqc
    |>.exists
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (hf.comp hψc) ⟨s₂, hs₂.le⟩ ⟨s₁, hs₁.le⟩
  have hinv (r : ℝ) (z : M) := Flow.span_mtangentConeAt_apply_sup_eq_top_iff
    (contMDiff_globalFlow_apply hcY (n := 1) le_rfl hY) (ψ.isInvariant_unstableSet p)
    (ψ.isInvariant_stableSet q) r z
  rw [← hinv s y, ← hinv t]
  have hsc : f (ψ s y) = c := hs
  obtain ⟨u, hu⟩ : ψ s y ∈ range ιp := hrp ▸ (hiffp _ (hsc.symm ▸ hc₁)).1
    ((ψ.apply_mem_unstableSet_iff s).2 hyp)
  obtain ⟨v, hv⟩ : ψ t (ψ s y) ∈ range ιq := hrq ▸ (hiffq _ (ht _ hsc)).1
    ((ψ.apply_mem_stableSet_iff t).2 ((ψ.apply_mem_stableSet_iff s).2 hyq))
  -- The differentials of the parametrizations are tangent to the sets of `Y`.
  have h₁ : ∀ᶠ u' in 𝓝 u, ψ t (ιp u') ∈ ψ.unstableSet p := by
    filter_upwards [(hO₁.preimage hιp).mem_nhds (by simp [hu, hsc, hc₁] : u ∈ _)] with u' hu'
    exact (ψ.apply_mem_unstableSet_iff t).2 ((hiffp _ hu').2 (hrp ▸ mem_range_self u'))
  have h₂ : ∀ᶠ v' in 𝓝 v, ιq v' ∈ ψ.stableSet q := by
    filter_upwards [(hO₂.preimage hιq).mem_nhds (by simpa [hv] using ht _ hsc : v ∈ _)] with v' hv'
    exact (hiffq _ hv').2 (hrq ▸ mem_range_self v')
  have hle₁ := range_mfderiv_le_span_mtangentConeAt (I := 𝓘(ℝ, P)) (I' := I) h₁
  have hle₂ := range_mfderiv_le_span_mtangentConeAt (I := 𝓘(ℝ, Q)) (I' := I) h₂
  have htop := htrans u v (by rw [hu, hsc]) (by rw [hu, hv])
  rw [hu] at hle₁
  rw [hv] at hle₂
  exact top_unique (htop.ge.trans (sup_le_sup hle₁ hle₂))

end Level

section Perturbation

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  {X : (x : M) → TangentSpace I x} {f : M → ℝ} {p q : M} {a c : ℝ}

/-- **Shifts just below a level, uniformly on it.** Let `f` be a strict Lyapunov function for the
smooth field `X`, which has no zero on the level `c`. There are a level `b < c`, as near to `c` as
desired, below which the time-`1` map carries the level `c`, and a linear family `W` of smooth
fields supported in a compact set between the levels `b` and `c` near the latter, such that the
endpoint at time `1` of the trajectory of every point of the level `c` is a submersion in the
parameter and the time. -/
private theorem exists_shift_below_level (hX : ContMDiff I I.tangent ∞ (T% X))
    (hX₁ : CMDiff 1 (T% X)) (hcX : IsCompleteVectorField X) (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → globalFlow X hX₁ hcX t y ≠ y → f (globalFlow X hX₁ hcX t y) < f y)
    (hac : a < c) (hc : ∀ y, f y = c → X y ≠ 0) {N : Set M} (hN : N ∈ 𝓝ˢ (f ⁻¹' {c})) :
    ∃ b ∈ Ioo a c, ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (T% fun x ↦ W x w)) ∧
      (∃ K ⊆ N ∩ f ⁻¹' Ioo b c, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∀ y, f y = c → f (globalFlow X hX₁ hcX 1 y) < b ∧
        Surjective (mfderiv (𝓘(ℝ, Fin n → E).prod 𝓘(ℝ)) I
          (fun q ↦ flowOf (fun x ↦ X x + W x q.1) q.2 y) (0, 1)) := by
  set φ := globalFlow X hX₁ hcX
  have hflow : flowOf X = φ := flowOf_eq_globalFlow hX₁ hcX
  have hC : IsCompact (f ⁻¹' {c}) := (isClosed_singleton.preimage hf).isCompact
  have hdec (y : M) (hy : f y = c) {t : ℝ} (ht : 0 < t) : f (φ t y) < c :=
    hy ▸ Flow.apply_lt_of_not_forall_eq hlt
      (fun h ↦ hc y hy ((forall_globalFlow_eq_self_iff hX₁ hcX y).1 h)) ht
  obtain ⟨b, hb, hφb⟩ := exists_mem_Ioo_forall_lt hC (hf.comp (φ.continuous_toFun 1)) hac
    fun y hy ↦ hdec y hy one_pos
  obtain ⟨n, W, hW, hWK, hs⟩ := hX₁.exists_forall_surjective_mfderiv_flowOf_add
    (S := {1} ×ˢ (f ⁻¹' {c})) (B := univ) (N := N ∩ f ⁻¹' Ioo b c) hX.contMDiffOn
    (isCompact_singleton.prod hC)
    (by
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      refine ⟨one_pos, hcX.mem_flowDomain _ _, fun t ht h ↦ ?_⟩
      rw [hflow] at h
      exact (hdec y hy ht.1).ne ((congrArg f h).trans hy)) univ_mem (by
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      have hcont : Tendsto (fun t ↦ φ t y) (𝓝[>] 0) (𝓝 y) := by
        have h := (φ.continuous continuous_id continuous_const).tendsto 0 (f := fun t ↦ φ t y)
        rw [Flow.map_zero_apply] at h
        exact h.mono_left nhdsWithin_le_nhds
      have hyc : f y = c := hy
      filter_upwards [self_mem_nhdsWithin,
        hcont.eventually (eventually_mem_nhds_iff.2 (mem_nhdsSet_iff_forall.1 hN y hy)),
        hcont.eventually ((isOpen_Ioi.preimage hf).mem_nhds (hyc.symm ▸ hb.2 : b < f y))]
        with t ht htN htb
      rw [hflow]
      exact inter_mem htN ((isOpen_Ioo.preimage hf).mem_nhds ⟨htb, hdec y hyc ht⟩))
  exact ⟨b, hb, n, W, hW, hWK, fun y hy ↦ ⟨hφb y hy, hs (1, y) ⟨rfl, hy⟩⟩⟩

/-- **Submersivity near a level.** For a finite-dimensional smooth family of fields `X + W · w`,
suppose that at each point of the level `c` the endpoint of the trajectory has surjective derivative
in the parameter and the time at `(0, 1)`, and lies below the level `b`. Both properties persist for
parameters and times near `(0, 1)`, uniformly on the level `c`; the first also persists near it. -/
private theorem exists_nhds_flowOf_lt_and_surjective {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {V : Λ → (x : M) → TangentSpace I x}
    (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent ∞
      (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M))) (hf : Continuous f) {b : ℝ}
    (hs : ∀ y, f y = c → f (flowOf (V 0) 1 y) < b ∧
      Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun r ↦ flowOf (V r.1) r.2 y) (0, 1))) :
    ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I) I ∞
        (fun z : (Λ × ℝ) × M ↦ flowOf (V z.1.1) z.1.2 z.2) ∧
      ∃ A ∈ 𝓝 ((0 : Λ), (1 : ℝ)), ∃ B ∈ 𝓝ˢ (f ⁻¹' {c}), ∀ r ∈ A, ∀ y ∈ B,
        (f y = c → f (flowOf (V r.1) r.2 y) < b) ∧
          Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun r ↦ flowOf (V r.1) r.2 y) r) := by
  have hV₁ := hV.of_le (m := 1) (by simp)
  have hcV (w) : IsCompleteVectorField (V w) :=
    isCompleteVectorField_of_compactSpace (hV₁.apply_param w)
  have hΦ : ContMDiff ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I) I ∞
      (fun z : (Λ × ℝ) × M ↦ flowOf (V z.1.1) z.1.2 z.2) := fun z ↦
    (contMDiffAt_flowOf_param (n := ⊤) le_top hV ((hcV _).mem_flowDomain z.1.2 z.2)).comp z
      contMDiff_prod_assoc.contMDiffAt
  have hgood : {z : (Λ × ℝ) × M | (f z.2 = c → f (flowOf (V z.1.1) z.1.2 z.2) < b) ∧
      Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun r ↦ flowOf (V r.1) r.2 z.2) z.1)} ∈
      𝓝 (0, 1) ×ˢ 𝓝ˢ (f ⁻¹' {c}) := by
    refine (isClosed_singleton.preimage hf).isCompact.mem_prod_nhdsSet_of_forall fun y hy ↦ ?_
    rw [← nhds_prod_eq]
    have h₁ : ∀ᶠ z in 𝓝 (((0 : Λ), (1 : ℝ)), y), f (flowOf (V z.1.1) z.1.2 z.2) < b :=
      (hf.comp hΦ.continuous).continuousAt.eventually_lt continuousAt_const (hs y hy).1
    have h₂ := hV₁.eventually_surjective_mfderiv_flowOf_param (a₀ := 0) (t := 1) (x := y)
      BoundarylessManifold.isInteriorPoint ((hcV 0).mem_flowDomain _ _) (hs y hy).2
    have h₃ := ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).tendsto
      (((0 : Λ), (1 : ℝ)), y)).eventually h₂
    filter_upwards [h₁, h₃] with z hz₁ hz₂
    exact ⟨fun _ ↦ hz₁, hz₂.2⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hgood
  exact ⟨hΦ, A, hA, B, hB, fun r hr y hy ↦ hAB (mk_mem_prod hr hy)⟩

/-- **Perturbing a field below a level makes an unstable and a stable set transverse.** Let `X` be
a smooth vector field on a compact boundaryless manifold and `f` a continuous function decreasing
along its nonconstant orbits. Let `f q < c < f p`, and let `X` have no zero on the level `c`.
Suppose that the unstable set of `p` and the stable set of `q` are the images of smooth maps `ιp`
and `ιq` from finite-dimensional vector spaces. Given a neighbourhood `N` of the level `c` and
`a < c`, there is a finite-dimensional linear family `W` of smooth vector fields, vanishing outside
a compact subset of `N` between the levels `a` and `c`, such that for parameters `w` arbitrarily
near `0` the unstable set of `p` and the stable set of `q` for the field `X + W · w` are transverse
at every common point. -/
theorem exists_frequently_span_unstableSet_sup_span_stableSet_eq_top
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hX₁ : CMDiff 1 (T% X))
    (hcX : IsCompleteVectorField X) (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → globalFlow X hX₁ hcX t y ≠ y → f (globalFlow X hX₁ hcX t y) < f y)
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {ιp : P → M} {ιq : Q → M}
    (hιp : ContMDiff 𝓘(ℝ, P) I ∞ ιp) (hιq : ContMDiff 𝓘(ℝ, Q) I ∞ ιq)
    (hrp : range ιp = (globalFlow X hX₁ hcX).unstableSet p)
    (hrq : range ιq = (globalFlow X hX₁ hcX).stableSet q) (hac : a < c) (hqc : f q < c)
    (hcp : c < f p) (hc : ∀ y, f y = c → X y ≠ 0) {N : Set M} (hN : N ∈ 𝓝ˢ (f ⁻¹' {c})) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (T% fun x ↦ W x w)) ∧
      (∃ K ⊆ N ∩ f ⁻¹' Ioo a c, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ᶠ w in 𝓝 0, ∀ (hY : CMDiff 1 (T% fun x ↦ X x + W x w))
        (hcY : IsCompleteVectorField fun x ↦ X x + W x w), let φ := globalFlow _ hY hcY
        ∀ y ∈ φ.unstableSet p, y ∈ φ.stableSet q →
          Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
            Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤ := by
  obtain ⟨b, hb, n, W, hW, ⟨K, hKN, hK, hWK⟩, hs⟩ :=
    exists_shift_below_level hX hX₁ hcX hf hlt hac hc hN
  refine ⟨n, W, hW,
    ⟨K, fun x hx ↦ ⟨(hKN hx).1, hb.1.trans (hKN hx).2.1, (hKN hx).2.2⟩, hK, hWK⟩, ?_⟩
  obtain ⟨c₁, hc₁, hKc₁⟩ := exists_mem_Ioo_forall_lt hK hf hb.2 fun x hx ↦ (hKN hx).2.2
  -- The fields `X + W · w`, and their time `t` maps, for `(w, t)` near `(0, 1)`.
  let V (w : Fin n → E) (x : M) : TangentSpace I x := X x + W x w
  have hV0 : V 0 = X := by ext x; simp [V]
  obtain ⟨hΦ, A, hA, B, hB, hAB⟩ := exists_nhds_flowOf_lt_and_surjective (V := V)
    (hX.add_clm_apply_param hW) hf fun y hy ↦ ⟨by
      rw [hV0, flowOf_eq_globalFlow hX₁ hcX]
      exact (hs y hy).1, (hs y hy).2⟩
  refine frequently_iff.2 fun {V₀} hV₀ ↦ ?_
  obtain ⟨⟨w, t⟩, hwt, htrans⟩ := exists_mem_forall_range_sup_range_eq_top
    (F := fun z : P × ((Fin n → E) × ℝ) ↦ flowOf (V z.2.1) z.2.2 (ιp z.1))
    (hΦ.comp (contMDiff_snd.prodMk (hιp.comp contMDiff_fst))) hιq
    (isOpen_interior (s := B) |>.preimage hιp.continuous)
    (isOpen_interior (s := A ∩ Prod.fst ⁻¹' V₀))
    ⟨(0, 1), mem_interior_iff_mem_nhds.2 (inter_mem hA (continuousAt_fst.preimage_mem_nhds hV₀))⟩
    fun u hu z hz ↦ (hAB z (interior_subset hz).1 _ (interior_subset hu)).2
  refine ⟨w, (interior_subset hwt).2, fun hY hcY y hyp hyq ↦ ?_⟩
  have heq (x : M) (hx : x ∉ K) : X x + W x w = X x := by
    rw [hWK x hx]
    exact add_zero (X x)
  refine span_unstableSet_sup_span_stableSet_eq_top_of_level (b := b) (t := t) hX₁ hY hcX hcY hf
    (Flow.antitone_apply_of_lt hlt) hc₁.2 hqc hcp ?_ ?_ hιp.continuous hιq.continuous hrp hrq
    ?_ ?_ hyp hyq
  · exact fun x hx ↦ heq x fun h ↦ (hKc₁ x h).not_ge (le_of_lt hx)
  · exact fun x hx ↦ heq x fun h ↦ (hKN h).2.1.not_ge (le_of_lt hx)
  · exact fun z hz ↦ (hAB (w, t) (interior_subset hwt).1 z (subset_of_mem_nhdsSet hB hz)).1 hz
  · exact fun u v hu huv ↦ htrans u (subset_interior_iff_mem_nhdsSet.2 hB hu) v huv

end Perturbation

end TauCeti

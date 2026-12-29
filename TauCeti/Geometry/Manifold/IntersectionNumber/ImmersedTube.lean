/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntersectionNumber
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex.Parametrization
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree
import TauCeti.Topology.VectorBundle.Smul

/-!
# The self-intersection number of an immersed manifold

Let `X` be a closed connected oriented smooth `2p`-manifold, `p > 0`, and let `f : M → X` be a map
from a closed oriented `p`-manifold. Let `V` be an oriented vector bundle of rank `p` over `M`,
the normal bundle of `f`, and let `Φ : V → X` be an **immersed tube** of `f`: a map with
`Φ 0_x = f x` which is a local homeomorphism at every zero vector and which preserves orientations
there (`TauCeti.VectorBundleOrientation.IsOrientationPreservingAtZero`). The map `f` need not be
injective. If it has only finitely many ordered double points, the pairs `x ≠ y` with
`f x = f y`, then

`f_*[M] · f_*[M] = ⟨e(V), [M]⟩ + (-1)ᵖ ∑_{x ≠ y, f x = f y} index (x, y)`

(`TauCeti.HomologicalOrientation.intersectionPairing_self_eq_eulerNumber_add_sum`), where the index
is the intersection index of `f ∘ pr₁` and `f ∘ pr₂` at `(x, y)`
(`TauCeti.HomologicalOrientation.intersectionIndex`). The sum is over ordered pairs, so an unordered
double point `{x, y}` contributes two terms. For embeddings the sum is empty, and the formula says
that the self-intersection number is the Euler number of the normal bundle. For surfaces in a
four-manifold the sign is `+`
(`TauCeti.HomologicalOrientation.intersectionForm_self_eq_eulerNumber_add_sum`).

**The proof.** Let `s` be a section of `V` with finitely many zeros. Push the second factor of
`f × f : M × M → X × X` off the first along `s`, but only near the diagonal: replace `f y` by
`b (x, y) = Φ (χ (x, y) ρ s y)`, for a small `ρ > 0` and a cutoff function `χ` which is `1` near the
diagonal and `0` near the double points of `f`. The coincidences `f x = b (x, y)` are then the
double points of `f`, near which nothing has changed, and the pairs `(x, x)` with `s x = 0`. The
intersection number is `(-1)ᵖ` times the sum of the indices of all these coincidences
(`TauCeti.HomologicalOrientation.`
`intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex_of_homotopic`). At a zero `x`
of `s` the tube reads `f` as the zero section and `b` as the section `ρ s`, so the index is `(-1)ᵖ`
times the local index of `s`
(`TauCeti.VectorBundleOrientation.IsOrientationPreservingAtZero.intersectionIndex_eq`), and the
local indices of `s` add up to the Euler number.

## Main definitions

* `TauCeti.VectorBundleOrientation.IsOrientationPreservingAtZero`: a map `V → X` preserves
  orientations at the zero vector over a point.

## Main results

* `TauCeti.VectorBundleOrientation.IsOrientationPreservingAtZero.intersectionIndex_eq`: the index of
  the intersection of an immersed manifold with its push-off at a zero of the section.
* `TauCeti.HomologicalOrientation.intersectionPairing_self_eq_eulerNumber_add_sum`: the
  self-intersection number of an immersed manifold of half the dimension.
* `TauCeti.HomologicalOrientation.intersectionForm_self_eq_eulerNumber_add_sum`: the case of
  surfaces in a four-manifold.

## References

* H. Whitney, *The self-intersections of a smooth n-manifold in 2n-space*, Ann. of Math. 45
  (1944), 220–246 (the normal Euler number of an immersion and its double points).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 and Appendix E (the self-intersection of an
  immersed surface in a four-manifold).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Module MonoidalCategory Set Topology

namespace TauCeti

namespace VectorBundleOrientation

variable {M EM : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup EM]
  [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M] {n : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {X EX : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [FiniteDimensional ℝ EX] [ChartedSpace EX X]
  (o : VectorBundleOrientation F V (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (oM : HomologicalOrientation M EM (n + 1)) (hM : finrank ℝ EM = n + 1)
  (oX : HomologicalOrientation X EX (n + 1 + (n + 1)))

/-- **Orientation-preserving tubes.** Let `V` be an oriented bundle over an oriented manifold `M`,
with rank and dimension `n + 1`, and let `Φ : V → X` be a map to an oriented manifold of dimension
`2 (n + 1)`. The map `Φ` preserves orientations at the zero vector over `x` if some framed chart
`τ (w, v) = Φ (e_(φ w)⁻¹ v)` of `Φ` has local index `1` at the origin. Here `φ` is an open
embedding of the model space of `M` with `φ 0 = x`, and `e` is a linear trivialization of `V` over
its image reading the orientation of every fibre as the same orientation `ω` of `F`. The source of
`τ` carries the product of the orientation of `M`, pulled back by `φ`, and of `ω`: the orientation
of the base comes first. -/
def IsOrientationPreservingAtZero (Φ : C(TotalSpace F V, X)) (x : M) : Prop :=
  ∃ (φ : C(EM, M)) (hφ : IsOpenEmbedding φ) (e : Trivialization F (π F V)) (_ : e.IsLinear ℝ)
    (ω : Orientation ℝ F (Fin (n + 1))) (oF : HomologicalOrientation F F (n + 1))
    (τ : C(EM × F, X)), φ 0 = x ∧ (∀ w, φ w ∈ e.baseSet) ∧
      (∀ w (hw : φ w ∈ e.baseSet), e.mapOrientation (Fin (n + 1)) hw (o (φ w)) = ω) ∧
      oF 0 = ω.localOrientation hF ∧
      (∀ w v, τ (w, v) = Φ (TotalSpace.mk' F (φ w) (e.symm (φ w) v))) ∧
      ((oM.comap hφ).prod hM oF).localIndex oX τ 0 = 1

/-- The definition of orientation-preserving tubes: the framed chart of `Φ` along some disc around
`x` has local index `1` at the origin. -/
theorem isOrientationPreservingAtZero_iff {Φ : C(TotalSpace F V, X)} {x : M} :
    o.IsOrientationPreservingAtZero hF oM hM oX Φ x ↔
      ∃ (φ : C(EM, M)) (hφ : IsOpenEmbedding φ) (e : Trivialization F (π F V)) (_ : e.IsLinear ℝ)
        (ω : Orientation ℝ F (Fin (n + 1))) (oF : HomologicalOrientation F F (n + 1))
        (τ : C(EM × F, X)), φ 0 = x ∧ (∀ w, φ w ∈ e.baseSet) ∧
          (∀ w (hw : φ w ∈ e.baseSet), e.mapOrientation (Fin (n + 1)) hw (o (φ w)) = ω) ∧
          oF 0 = ω.localOrientation hF ∧
          (∀ w v, τ (w, v) = Φ (TotalSpace.mk' F (φ w) (e.symm (φ w) v))) ∧
          ((oM.comap hφ).prod hM oF).localIndex oX τ 0 = 1 :=
  (Iff.rfl)

omit [T2Space M] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
  [FiniteDimensional ℝ F] [T2Space X] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] in
/-- A framed chart `(w, v) ↦ Φ (e_(φ w)⁻¹ v)` of a map `Φ` which is a local homeomorphism at the
zero vector over `φ 0` is a local homeomorphism at the origin. -/
private theorem isLocalHomeomorphOn_framedChart {Φ : C(TotalSpace F V, X)} {φ : C(EM, M)}
    (hφ : IsOpenEmbedding φ) (e : Trivialization F (π F V)) [e.IsLinear ℝ]
    (hφe : ∀ w, φ w ∈ e.baseSet) {τ : C(EM × F, X)}
    (hτ : ∀ w v, τ (w, v) = Φ (TotalSpace.mk' F (φ w) (e.symm (φ w) v)))
    (hΦ : IsLocalHomeomorphOn Φ {zeroSection F V (φ 0)}) : IsLocalHomeomorphOn τ {0} := by
  let Ψ : EM × F → TotalSpace F V := e.toOpenPartialHomeomorph.symm ∘ Prod.map φ id
  have hΨ : IsLocalHomeomorphOn Ψ {0} :=
    (IsLocalHomeomorphOn.comp (t := e.target)
      (fun y hy ↦ ⟨e.toOpenPartialHomeomorph.symm, hy, rfl⟩)
      (hφ.prodMap .id).isLocalHomeomorph.isLocalHomeomorphOn
      fun q _ ↦ e.mem_target.2 (hφe q.1))
  have hΨ' (q : EM × F) : Ψ q = TotalSpace.mk' F (φ q.1) (e.symm (φ q.1) q.2) :=
    (e.mk_symm (hφe q.1) q.2).symm
  have : (τ : EM × F → X) = Φ ∘ Ψ := funext fun q ↦ by
    rw [Function.comp_apply, hΨ', ← hτ]
  rw [this]
  refine hΦ.comp hΨ ?_
  rintro _ rfl
  rw [mem_singleton_iff, hΨ', Prod.fst_zero, Prod.snd_zero, ← e.coe_symmₗ (R := ℝ) (hφe 0)]
  exact congrArg (TotalSpace.mk' F (φ 0)) (map_zero (e.symmₗ ℝ (φ 0)))

variable [ChartedSpace (EM × EM) (M × M)]

variable {o hF oM hM oX} in
/-- **The intersection index of an immersion with its push-off at a zero of the section.** Let `Φ`
be a tube which is a local homeomorphism and preserves orientations at the zero vector over `z`, and
let `s` be a section with `s z = 0`. If `a (x, y) = Φ 0_x` and `b (x, y) = Φ (s y)` near `(z, z)`,
then the intersection index of `a` and `b` at `(z, z)` is `(-1)ⁿ⁺¹` times the local index of `s` at
`z`, where `n + 1` is the rank of the bundle. -/
theorem IsOrientationPreservingAtZero.intersectionIndex_eq (hX : finrank ℝ EX = n + 1 + (n + 1))
    {Φ : C(TotalSpace F V, X)} {z : M} (h : o.IsOrientationPreservingAtZero hF oM hM oX Φ z)
    (hΦ : IsLocalHomeomorphOn Φ {zeroSection F V z}) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (hz : s z = 0) {a b : C(M × M, X)}
    (ha : ∀ᶠ q in 𝓝 (z, z), a q = Φ (zeroSection F V q.1))
    (hb : ∀ᶠ q in 𝓝 (z, z), b q = Φ (TotalSpace.mk' F q.2 (s q.2))) :
    (oM.prod hM oM).intersectionIndex oX a b (z, z) =
      (-1) ^ (n + 1) * o.sectionIndex hF oM hs z := by
  obtain ⟨φ, hφ, e, he, ω, oF, τ, rfl, hφe, hω, hoF, hτ, hτ₁⟩ := h
  have hG : finrank ℝ (EM × F) = n + 1 + (n + 1) := by rw [finrank_prod, hM, hF]
  have he0 (w : EM) : e.symm (φ w) 0 = 0 := by
    rw [← e.coe_symmₗ (R := ℝ) (hφe w), map_zero]
  have hτΦ := isLocalHomeomorphOn_framedChart hφ e hφe hτ hΦ
  -- The fibre coordinate of the section over the disc.
  let U : TopologicalSpace.Opens M := ⟨range φ, hφ.isOpen_range⟩
  have hUe : (U : Set M) ⊆ e.baseSet := range_subset_iff.2 hφe
  let i : C(EM, U) := ⟨fun w ↦ ⟨φ w, w, rfl⟩, by fun_prop⟩
  let β : C(EM, F) := (fiberCoord hs e hUe).comp i
  have hβ (w : EM) : Φ (TotalSpace.mk' F (φ w) (s (φ w))) = τ (w, β w) := by
    rw [hτ]
    exact congrArg (fun v ↦ Φ (TotalSpace.mk' F (φ w) v)) ((congrArg (e.symm (φ w))
      (fiberCoord_apply hs e hUe _)).trans (e.symm_apply_apply_mk (hφe w) _)).symm
  have hβ0 : β 0 = 0 := (fiberCoord_eq_zero_iff hs e hUe _).2 hz
  have hβ₁ : (oM.comap hφ).localIndex oF β 0 = o.sectionIndex hF oM hs (φ 0) := by
    rw [o.sectionIndex_eq_localIndex_fiberCoord hF oM hs e U ⟨0, rfl⟩ hz hUe
      (hφ.isOpen_range.eventually_mem ⟨0, rfl⟩ |>.mono (by rintro _ ⟨w, rfl⟩ hx; exact hω w hx))
      oF hoF]
    exact oM.localIndex_comap_opens oF hF hφ (i := i) (fun _ ↦ rfl) (f' := β) (fun _ ↦ rfl) 0
  -- Compute in the disc.
  let j : EM × EM → M × M := Prod.map φ φ
  have hj : IsOpenEmbedding j := hφ.prodMap hφ
  have h₁ := (oM.prod hM oM).intersectionIndex_comap oX hX hj .id (f := a) (g := b)
    (f' := a.comp ⟨j, hj.continuous⟩) (g' := b.comp ⟨j, hj.continuous⟩) (w := 0)
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rw [HomologicalOrientation.comap_id, HomologicalOrientation.comap_prodMap_prod hφ hφ] at h₁
  refine h₁.symm.trans ?_
  have hj0 : Tendsto j (𝓝 0) (𝓝 (φ 0, φ 0)) := hj.continuous.tendsto 0
  rw [HomologicalOrientation.intersectionIndex_eq_localIndex_sub_of_parametrization _
    ((oM.comap hφ).prod hM oF) oX hG hX hτΦ hτ₁
    (f' := ⟨fun q ↦ (q.1, 0), by fun_prop⟩) (g' := ⟨fun q ↦ (q.2, β q.2), by fun_prop⟩)
    ((hj0.eventually ha).mono fun q hq ↦ ?_) ((hj0.eventually hb).mono fun q hq ↦ ?_) rfl
    (Prod.ext rfl hβ0)]
  · refine (HomologicalOrientation.localIndex_sub_prodMk (oM.comap hφ) (oM.comap hφ) oF hM hM hF
      (.id EM) (-β) 0 fun q ↦ ?_).trans ?_
    · simp
    · rw [HomologicalOrientation.localIndex_neg_map _ _ hF, hβ₁]
  · refine hq.trans ?_
    simp [j, hτ, zeroSection, he0]
  · exact hq.trans (hβ q.2)

/-! ### Pushing an immersed tube off itself -/

omit [T2Space M] [FiniteDimensional ℝ F] in
/-- A continuous function on `M × M` equal to `1` near the diagonal and to `0` near a closed set
disjoint from the diagonal. -/
private theorem exists_cutoff [CompactSpace M] [T2Space M] {D : Set (M × M)} (hD : IsClosed D)
    (hDd : ∀ q ∈ D, q.1 ≠ q.2) : ∃ χ : C(M × M, ℝ), (∀ x, ∀ᶠ q in 𝓝 (x, x), χ q = 1) ∧
      ∀ q ∈ D, ∀ᶠ q' in 𝓝 q, χ q' = 0 := by
  obtain ⟨u, hu₀, hu₁, -⟩ := exists_continuous_zero_one_of_isClosed hD isClosed_diagonal
    (disjoint_left.2 fun q hq h ↦ hDd q hq h)
  refine ⟨⟨fun q ↦ max 0 (min 1 (3 * u q - 1)), by fun_prop⟩, fun x ↦ ?_, fun q hq ↦ ?_⟩
  · have : ∀ᶠ q in 𝓝 (x, x), 2 / 3 < u q :=
      u.continuous.continuousAt.eventually_const_lt (by rw [hu₁ rfl]; norm_num)
    filter_upwards [this] with q hq
    simp only [ContinuousMap.coe_mk]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have : ∀ᶠ q' in 𝓝 q, u q' < 1 / 3 :=
      u.continuous.continuousAt.eventually_lt_const (by rw [hu₀ hq]; norm_num)
    filter_upwards [this] with q' hq'
    simp only [ContinuousMap.coe_mk]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

omit [T2Space M] [T2Space X] [FiniteDimensional ℝ F] in
/-- Near a pair `q`, the equation `Φ 0_x = Φ (t χ (x, y) s y)` with `t` small holds only at the
pairs `x ≠ y` with `Φ 0_x = Φ 0_y`, and at the pairs `(x, x)` with `t χ (x, x) s x = 0`. -/
private theorem eventually_smul_coincidence [T2Space X] {Φ : C(TotalSpace F V, X)}
    (hΦ : IsLocalHomeomorphOn Φ (range (zeroSection F V))) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) {χ : C(M × M, ℝ)} (q : M × M)
    (hχ : q.1 ≠ q.2 → Φ (zeroSection F V q.1) = Φ (zeroSection F V q.2) →
      ∀ᶠ q' in 𝓝 q, χ q' = 0) :
    ∀ᶠ z : ℝ × (M × M) in 𝓝 (0, q), Φ (zeroSection F V z.2.1) =
        Φ (TotalSpace.mk' F z.2.2 ((z.1 * χ z.2) • s z.2.2)) →
      (z.2.1 ≠ z.2.2 ∧ Φ (zeroSection F V z.2.1) = Φ (zeroSection F V z.2.2)) ∨
        (z.2.1 = z.2.2 ∧ (z.1 * χ z.2) • s z.2.2 = 0) := by
  have h0 : Continuous fun z : ℝ × (M × M) ↦ zeroSection F V z.2.1 :=
    (Trivialization.continuous_zeroSection ℝ).comp (by fun_prop)
  have hc : Continuous fun z : ℝ × (M × M) ↦
      TotalSpace.mk' F z.2.2 ((z.1 * χ z.2) • s z.2.2) :=
    Continuous.smul_totalSpace (φ := fun z : ℝ × (M × M) ↦ TotalSpace.mk' F z.2.2 (s z.2.2))
      (by fun_prop) (hs.comp (by fun_prop))
  have hq0 : TotalSpace.mk' F q.2 (((0 : ℝ) * χ q) • s q.2) = zeroSection F V q.2 := by
    simp [zeroSection]
  by_cases hq : Φ (zeroSection F V q.1) = Φ (zeroSection F V q.2)
  swap
  · -- Away from the coincidences, the two sides stay apart.
    filter_upwards [((Φ.continuous.comp h0).continuousAt.ne_iff_eventually_ne
      (Φ.continuous.comp hc).continuousAt).1
        (by simpa only [Function.comp_apply, hq0] using hq)] with z hz h
    exact absurd h hz
  by_cases hd : q.1 = q.2
  · -- Near the diagonal, `Φ` is injective.
    obtain ⟨e, he, hΦe⟩ := hΦ (zeroSection F V q.1) ⟨_, rfl⟩
    filter_upwards [h0.continuousAt.eventually_mem (e.open_source.mem_nhds he),
      hc.continuousAt.eventually_mem (e.open_source.mem_nhds (by rwa [hq0, ← hd]))]
      with z hz₁ hz₂ h
    rw [hΦe] at h
    have h := e.injOn hz₁ hz₂ h
    have hz : z.2.1 = z.2.2 := congrArg TotalSpace.proj h
    rw [hz] at h
    exact .inr ⟨hz, (TotalSpace.mk_inj.1 h).symm⟩
  · -- Near the other coincidences, the section is cut off.
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), q)).eventually (hχ hd hq)] with z hz h
    rw [hz, mul_zero, zero_smul] at h ⊢
    exact (ne_or_eq z.2.1 z.2.2).imp (⟨·, h⟩) (⟨·, rfl⟩)

omit [T2Space M] [T2Space X] [FiniteDimensional ℝ F] in
/-- **A small push-off creates no new coincidences.** Let `Φ : V → X` be injective near each zero
vector, and let `χ` be a cutoff vanishing near the pairs `x ≠ y` with `Φ 0_x = Φ 0_y`. For a small
multiple `ρ s` of a section `s`, the equation `Φ 0_x = Φ (χ (x, y) ρ s y)` holds only at these
pairs, and at the pairs `(x, x)` with `χ (x, x) s x = 0`. -/
private theorem exists_smul_coincidence [CompactSpace M] [T2Space X] {Φ : C(TotalSpace F V, X)}
    (hΦ : IsLocalHomeomorphOn Φ (range (zeroSection F V))) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) {χ : C(M × M, ℝ)}
    (hχ : ∀ q : M × M, q.1 ≠ q.2 → Φ (zeroSection F V q.1) = Φ (zeroSection F V q.2) →
      ∀ᶠ q' in 𝓝 q, χ q' = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : M × M,
      Φ (zeroSection F V q.1) = Φ (TotalSpace.mk' F q.2 ((ρ * χ q) • s q.2)) →
        (q.1 ≠ q.2 ∧ Φ (zeroSection F V q.1) = Φ (zeroSection F V q.2)) ∨
          (q.1 = q.2 ∧ χ q • s q.2 = 0) := by
  have key := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun t (q : M × M) ↦
      Φ (zeroSection F V q.1) = Φ (TotalSpace.mk' F q.2 ((t * χ q) • s q.2)) →
        (q.1 ≠ q.2 ∧ Φ (zeroSection F V q.1) = Φ (zeroSection F V q.2)) ∨
          (q.1 = q.2 ∧ (t * χ q) • s q.2 = 0))
    fun q _ ↦ eventually_smul_coincidence hΦ hs q (hχ q)
  obtain ⟨ρ, hρ, hρ0⟩ := ((eventually_nhdsWithin_of_eventually_nhds key).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨ρ, hρ0, fun q hq ↦ (hρ q (mem_univ q) hq).imp_right fun h ↦ ⟨h.1, ?_⟩⟩
  rw [mul_smul] at h
  exact (smul_eq_zero_iff_right (ne_of_gt hρ0)).1 h.2

omit [T2Space M] [T2Space X] [FiniteDimensional ℝ F] in
/-- **Pushing an immersed tube off itself.** Let `Φ : V → X` be a tube of `f : M → X`, and `s` a
section of `V`. The map `f × f` is homotopic to `(f ∘ pr₁, b)`, for a map `b` which is `f ∘ pr₂`
near the double points `x ≠ y` of `f` and `(x, y) ↦ Φ (ρ s y)` near the diagonal, for some `ρ > 0`,
and such that `f x = b (x, y)` only at the double points of `f` and at the pairs `(x, x)` with
`s x = 0`. -/
private theorem exists_homotopic_prodMk_pushOff [CompactSpace M] [T2Space M] [T2Space X]
    {f : C(M, X)} {Φ : C(TotalSpace F V, X)} (hΦf : ∀ x, Φ (zeroSection F V x) = f x)
    (hΦ : IsLocalHomeomorphOn Φ (range (zeroSection F V))) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hD : IsClosed {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}) :
    ∃ (ρ : ℝ) (b : C(M × M, X)), 0 < ρ ∧ (f.prodMap f).Homotopic ((f.comp .fst).prodMk b) ∧
      (∀ q, f q.1 = b q ↔ (q.1 ≠ q.2 ∧ f q.1 = f q.2) ∨ ∃ x, s x = 0 ∧ (x, x) = q) ∧
      (∀ q : M × M, q.1 ≠ q.2 → f q.1 = f q.2 → ∀ᶠ q' in 𝓝 q, b q' = f q'.2) ∧
      ∀ x, ∀ᶠ q in 𝓝 (x, x), b q = Φ (TotalSpace.mk' F q.2 (ρ • s q.2)) := by
  obtain ⟨χ, hχ₁, hχ₀⟩ := exists_cutoff hD fun q hq ↦ hq.1
  obtain ⟨ρ, hρ, hρc⟩ := exists_smul_coincidence hΦ hs (χ := χ) fun q hq h ↦
    hχ₀ q ⟨hq, by rwa [hΦf, hΦf] at h⟩
  have hc : Continuous fun z : unitInterval × (M × M) ↦
      TotalSpace.mk' F z.2.2 (((z.1 : ℝ) * (ρ * χ z.2)) • s z.2.2) :=
    Continuous.smul_totalSpace (φ := fun z : unitInterval × (M × M) ↦
      TotalSpace.mk' F z.2.2 (s z.2.2)) (by fun_prop) (hs.comp (by fun_prop))
  let b : C(M × M, X) := Φ.comp ⟨fun q ↦ TotalSpace.mk' F q.2 ((ρ * χ q) • s q.2),
    Continuous.smul_totalSpace (φ := fun q : M × M ↦ TotalSpace.mk' F q.2 (s q.2)) (by fun_prop)
      (hs.comp continuous_snd)⟩
  have hb0 {q : M × M} (h : (ρ * χ q) • s q.2 = 0) : b q = f q.2 := by
    simp [b, h, ← hΦf, zeroSection]
  refine ⟨ρ, b, hρ, ⟨{
      toFun z := (f z.2.1, Φ (TotalSpace.mk' F z.2.2 (((z.1 : ℝ) * (ρ * χ z.2)) • s z.2.2)))
      continuous_toFun := by fun_prop
      map_zero_left q := by simp [← hΦf, zeroSection, Prod.map]
      map_one_left q := by simp [b] }⟩, fun q ↦ ⟨fun h ↦ ?_, ?_⟩, fun q hq h ↦ ?_, fun x ↦ ?_⟩
  · refine (hρc q ((hΦf q.1).trans h)).imp (fun h ↦ by rwa [hΦf, hΦf] at h) fun h ↦ ?_
    obtain ⟨x, y⟩ := q
    obtain ⟨rfl : x = y, h⟩ := h
    rw [(hχ₁ x).self_of_nhds, one_smul] at h
    exact ⟨x, h, rfl⟩
  · rintro (h | ⟨x, hx, rfl⟩)
    · rw [hb0 (by rw [(hχ₀ q h).self_of_nhds, mul_zero, zero_smul]), h.2]
    · rw [hb0 (by rw [hx, smul_zero])]
  · filter_upwards [hχ₀ q ⟨hq, h⟩] with q' hq'
    exact hb0 (by rw [hq', mul_zero, zero_smul])
  · filter_upwards [hχ₁ x] with q hq
    simp [b, hq]

open scoped _root_.Manifold ContDiff

/-- **The self-intersection number of an immersed manifold.** Let `f : M → X` be a map from a closed
oriented manifold of dimension `n + 1` to a closed connected oriented smooth manifold of twice the
dimension, and let `Φ : V → X` be an immersed tube of `f`: `Φ` is `f` on the zero section of the
oriented bundle `V`, and at every zero vector it is a local homeomorphism preserving orientations.
If `f` has finitely many ordered double points, the self-intersection number of `f_*[M]` is the
Euler number of `V` plus `(-1)ⁿ⁺¹` times the sum of the intersection indices of `f` with itself at
its ordered double points. The section `s` with finitely many zeros is auxiliary, and does not
appear in the formula; on a smooth bundle a generic section will do. -/
theorem _root_.TauCeti.HomologicalOrientation.intersectionPairing_self_eq_eulerNumber_add_sum
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ EX H) [I.Boundaryless]
    [ChartedSpace H X] [IsManifold I ∞ X] [Orientable I X] [CompactSpace X] [ConnectedSpace X]
    [CompactSpace M] (hX : finrank ℝ EX = n + 1 + (n + 1)) (f : C(M, X)) (Φ : C(TotalSpace F V, X))
    (hΦf : ∀ x, Φ (zeroSection F V x) = f x)
    (hΦ : IsLocalHomeomorphOn Φ (range (zeroSection F V)))
    (hΦo : ∀ x, o.IsOrientationPreservingAtZero hF oM hM oX Φ x) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (hZ : {x | s x = 0}.Finite)
    (hD : {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite) :
    oX.intersectionPairing hX rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM)) =
      (oM.evalFundamentalClass hM (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (o.eulerClass hF)).down + (-1) ^ (n + 1) * ∑ q ∈ hD.toFinset,
          (oM.prod hM oM).intersectionIndex oX (f.comp .fst) (f.comp .snd) q := by
  classical
  obtain ⟨ρ, b, hρ, hab, hcoin, hb₀, hb₁⟩ := exists_homotopic_prodMk_pushOff hΦf hΦ hs hD.isClosed
  let s' : ∀ x, V x := fun x ↦ ρ • s x
  have hs' : Continuous fun x ↦ TotalSpace.mk' F x (s' x) :=
    Continuous.smul_totalSpace (φ := fun x ↦ TotalSpace.mk' F x (s x)) continuous_const hs
  have hs'0 (x : M) : s' x = 0 ↔ s x = 0 := smul_eq_zero_iff_right (ne_of_gt hρ)
  have hZ' : {x | s' x = 0}.Finite := by simpa only [hs'0] using hZ
  -- The coincidences are the double points of `f` and the zeros of `s` on the diagonal.
  let δ : M ↪ M × M := ⟨fun x ↦ (x, x), fun x y h ↦ congrArg Prod.fst h⟩
  have hfin : {q | f.comp .fst q = b q}.Finite :=
    (hD.union (hZ.image fun x ↦ (x, x))).subset fun q hq ↦ (hcoin q).1 hq
  have hdisj : Disjoint hD.toFinset (hZ'.toFinset.map δ) := by
    refine Finset.disjoint_left.2 fun q hq hq' ↦ ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hq'
    exact (hD.mem_toFinset.1 hq).1 rfl
  have hunion : hfin.toFinset = hD.toFinset ∪ hZ'.toFinset.map δ := by
    ext q
    simp only [Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_union, Finset.mem_map, hs'0]
    exact hcoin q
  have hsum : ∑ q ∈ hfin.toFinset, (oM.prod hM oM).intersectionIndex oX (f.comp .fst) b q =
      ∑ q ∈ hD.toFinset, (oM.prod hM oM).intersectionIndex oX (f.comp .fst) (f.comp .snd) q +
        ∑ x ∈ hZ'.toFinset, (-1) ^ (n + 1) * o.sectionIndex hF oM hs' x := by
    rw [hunion, Finset.sum_union hdisj, Finset.sum_map]
    refine congrArg₂ _ (Finset.sum_congr rfl fun q hq ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · -- Near a double point the second factor is not moved.
      have hq := hD.mem_toFinset.1 hq
      exact (oM.prod hM oM).intersectionIndex_congr oX hX .rfl (hb₀ q hq.1 hq.2)
    · exact (hΦo x).intersectionIndex_eq hX (hΦ.mono (singleton_subset_iff.2 ⟨x, rfl⟩)) hs'
        (hZ'.mem_toFinset.1 hx) (.of_forall fun q ↦ (hΦf q.1).symm) (hb₁ x)
  rw [oX.intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex_of_homotopic
    I hX n.succ_ne_zero oM oM hM hM f f hab hfin, hsum,
    o.evalFundamentalClass_eulerClass_eq_sum_sectionIndex hF oM hs' hM hZ', ← Finset.mul_sum,
    pow_mul]
  rcases (n + 1).even_or_odd with h | h
  · simp [h.neg_one_pow, add_comm]
  · simp [h.neg_one_pow]

/-- **The self-intersection number of an immersed surface in a four-manifold.** For a closed
oriented surface `f : M → X` in a closed connected oriented smooth four-manifold, with an immersed
tube `Φ : V → X` and finitely many ordered double points, the value of the intersection form on
`(f_*[M], f_*[M])` is the Euler number of `V` plus the sum of the intersection indices of `f` with
itself at its ordered double points. This is the case `n = 1` of
`TauCeti.HomologicalOrientation.intersectionPairing_self_eq_eulerNumber_add_sum`. -/
theorem _root_.TauCeti.HomologicalOrientation.intersectionForm_self_eq_eulerNumber_add_sum
    {M EM F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
    [ChartedSpace (EM × EM) (M × M)] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : M → Type} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] (o : VectorBundleOrientation F V (Fin 2))
    (hF : finrank ℝ F = 2) (oM : HomologicalOrientation M EM 2) (hM : finrank ℝ EM = 2)
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ EX H) [I.Boundaryless]
    [ChartedSpace H X] [IsManifold I ∞ X] [Orientable I X] [CompactSpace X] [ConnectedSpace X]
    (oX : HomologicalOrientation X EX 4) (hX : finrank ℝ EX = 4) (f : C(M, X))
    (Φ : C(TotalSpace F V, X)) (hΦf : ∀ x, Φ (zeroSection F V x) = f x)
    (hΦ : IsLocalHomeomorphOn Φ (range (zeroSection F V)))
    (hΦo : ∀ x, o.IsOrientationPreservingAtZero (n := 1) hF oM hM oX Φ x) {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (hZ : {x | s x = 0}.Finite)
    (hD : {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2}.Finite) :
    oX.intersectionForm hX rfl (oM.mapFundamentalClass hM f) (oM.mapFundamentalClass hM f) =
      (oM.evalFundamentalClass hM (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (o.eulerClass hF)).down + ∑ q ∈ hD.toFinset,
          (oM.prod hM oM).intersectionIndex oX (f.comp .fst) (f.comp .snd) q := by
  have h := HomologicalOrientation.intersectionPairing_self_eq_eulerNumber_add_sum (n := 1) o hF oM
    hM oX I hX f Φ hΦf hΦ hΦo hs hZ hD
  rw [show (-1 : ℤ) ^ (1 + 1) = 1 by norm_num, one_mul] at h
  rw [HomologicalOrientation.intersectionForm_apply, uliftIntHomologyIso_hom]
  refine Eq.trans ?_ h
  exact congrArg₂ (fun x y ↦ oX.intersectionPairing hX rfl x y)
    (oM.map_uliftIntIso_mapFundamentalClass hM f) (oM.map_uliftIntIso_mapFundamentalClass hM f)

end VectorBundleOrientation

end TauCeti

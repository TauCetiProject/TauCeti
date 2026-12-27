/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.Perm
import Mathlib.Tactic.Positivity

/-!
# Local manifolds from the Hadamard–Perron theorem in charts along orbits

Let `f` be a bijection of an extended metric space `M`, let `pt i`, for `i : ι`, be points of `M`
permuted by `f⁻¹`, and let `s i : V → M` be parametrisations around `pt i` by a fixed inner product
space `V`, which are bi-Lipschitz on a ball with uniform constants. Suppose that the expressions
`F i` of `f⁻¹` in these parametrisations have a family of graphs as in the Hadamard–Perron theorem
over a permutation (`TauCeti.HadamardPerron.IsHadamardPerronFamilyOver`). The images in `M` of the
graphs, the *plaques*, are the local stable manifolds of `f` at the points `pt i`:

* `f` maps the plaque of radius `t` at `pt i` into the plaque of radius `θ t` at the image of
  `pt i`, where `θ < 1` (`TauCeti.HadamardPerron.IsOrbitChart.mapsTo_plaque`);
* `f ^ n` contracts distances on a plaque by a constant times `θ ^ n`
  (`TauCeti.HadamardPerron.IsOrbitChart.edist_iterate_le`);
* the plaque of radius `t` contains the points whose forward orbit stays within a multiple of `t` of
  that of `pt i` (`TauCeti.HadamardPerron.IsOrbitChart.mem_plaque_of_forall_edist_le`), and its
  points have this property for a larger multiple
  (`TauCeti.HadamardPerron.IsOrbitChart.edist_iterate_le_of_mem_plaque`).

The parametrisations are only assumed to be bi-Lipschitz, so the results do not mention manifolds.
Unstable manifolds are obtained by exchanging `f` and `f⁻¹`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

open Function Metric Set
open scoped ENNReal NNReal

namespace TauCeti.HadamardPerron

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι M : Type*} [PseudoEMetricSpace M]

/-- `IsOrbitChart f e pt s F K ρ r` says that the maps `s i : V → M` are parametrisations around the
points `pt i`, with constants that do not depend on `i`, in which `f⁻¹` is expressed by the maps
`F i`: on the ball of radius `ρ` the map `s i` is bi-Lipschitz with constant `K`, and its image
contains the points at distance less than `ρ` from `pt i`; and on the ball of radius `2 r`, which is
contained in it, `f⁻¹ ∘ s i = s (e i) ∘ F i`, with values of `F i` in the ball of radius `ρ`. -/
structure IsOrbitChart (f : M ≃ M) (e : Equiv.Perm ι) (pt : ι → M) (s : ι → V → M)
    (F : ι → V → V) (K : ℝ≥0) (ρ r : ℝ) : Prop where
  pos : 0 < r
  two_mul_le : 2 * r ≤ ρ
  apply_zero : ∀ i, s i 0 = pt i
  symm_pt : ∀ i, f.symm (pt i) = pt (e i)
  edist_le : ∀ i, ∀ a ∈ ball (0 : V) ρ, ∀ b ∈ ball (0 : V) ρ, edist (s i a) (s i b) ≤ K * edist a b
  le_edist : ∀ i, ∀ a ∈ ball (0 : V) ρ, ∀ b ∈ ball (0 : V) ρ, edist a b ≤ K * edist (s i a) (s i b)
  exists_eq : ∀ i y, edist (pt i) y < ENNReal.ofReal ρ → K * edist (pt i) y < ENNReal.ofReal ρ →
    ∃ z ∈ ball (0 : V) ρ, s i z = y
  mem_ball : ∀ i, ∀ z ∈ ball (0 : V) (2 * r), F i z ∈ ball (0 : V) ρ
  apply_transition : ∀ i, ∀ z ∈ ball (0 : V) (2 * r), s (e i) (F i z) = f.symm (s i z)

/-- The plaque of radius `t`: the image under a parametrisation `s` of the points of the graph of
`φ` whose component in `U` has norm at most `t`. -/
def plaque {U : Submodule ℝ V} (r : ℝ) (s : V → M) (φ : U → Uᗮ) (t : ℝ) : Set M :=
  s '' {z ∈ hadamardPerronGraph r φ | ‖U.orthogonalProjectionOnto z‖ ≤ t}

omit [PseudoEMetricSpace M] in
theorem mem_plaque_iff {U : Submodule ℝ V} {r : ℝ} {s : V → M} {φ : U → Uᗮ} {t : ℝ} {y : M} :
    y ∈ plaque r s φ t ↔
      ∃ z ∈ hadamardPerronGraph r φ, ‖U.orthogonalProjectionOnto z‖ ≤ t ∧ s z = y := by
  simp only [plaque, mem_image, mem_ofPred_eq, and_assoc]

omit [FiniteDimensional ℝ V] in
/-- The box of radius `r` lies in the ball of radius `2 r`. -/
theorem hadamardPerronBox_subset_ball {U : Submodule ℝ V}
    [U.HasOrthogonalProjection] {r : ℝ} :
    hadamardPerronBox U Uᗮ r ⊆ ball (0 : V) (2 * r) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h := norm_add_le (U.orthogonalProjectionOnto z : V) (Uᗮ.orthogonalProjectionOnto z : V)
  have hsum : (U.orthogonalProjectionOnto z : V) + (Uᗮ.orthogonalProjectionOnto z : V) = z :=
    U.starProjection_add_starProjection_orthogonal z
  rw [hsum] at h
  obtain ⟨h₁, h₂⟩ := mem_hadamardPerronBox.1 hz
  rw [Submodule.norm_coe, Submodule.norm_coe] at h
  linarith

namespace IsOrbitChart

variable {f : M ≃ M} {e : Equiv.Perm ι} {pt : ι → M} {s : ι → V → M} {F : ι → V → V} {K : ℝ≥0}
  {ρ r : ℝ} {U : ι → Submodule ℝ V} {γ : ℝ≥0} {lam' μ' θ : ℝ} {φ : ∀ i, U i → (U i)ᗮ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem ball_subset (hs : IsOrbitChart f e pt s F K ρ r) : ball (0 : V) (2 * r) ⊆ ball 0 ρ :=
  ball_subset_ball hs.two_mul_le

theorem graph_subset_ball (hs : IsOrbitChart f e pt s F K ρ r)
    (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (i : ι) :
    hadamardPerronGraph r (φ i) ⊆ ball 0 ρ :=
  ((hadamardPerronGraph_subset_hadamardPerronBox rfl (hφ.mapsTo i)).trans
    hadamardPerronBox_subset_ball).trans hs.ball_subset

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem iterate_pt (hs : IsOrbitChart f e pt s F K ρ r) (n : ℕ) (i : ι) :
    f^[n] (pt i) = pt (e.symm^[n] i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have : f (pt i) = pt (e.symm i) := by
      rw [← Equiv.eq_symm_apply, hs.symm_pt, e.apply_symm_apply]
    rw [iterate_succ_apply, this, ih, iterate_succ_apply]

/-- One step of `f` on a plaque, in the parametrisations: `f` maps the point `s i w`, for `w` on the
graph over `i`, to the point given by a preimage of `w` on the graph over `e⁻¹ i`. -/
private theorem exists_apply_eq (hs : IsOrbitChart f e pt s F K ρ r)
    (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (i : ι) {w : V}
    (hw : w ∈ hadamardPerronGraph r (φ i)) :
    ∃ z ∈ hadamardPerronGraph r (φ (e.symm i)), F (e.symm i) z = w ∧
      f (s i w) = s (e.symm i) z := by
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  obtain ⟨z, hz, rfl⟩ := hφ.exists_apply_eq j hw
  refine ⟨z, hz, rfl, ?_⟩
  rw [hs.apply_transition j z (hadamardPerronBox_subset_ball
    (hadamardPerronGraph_subset_hadamardPerronBox rfl (hφ.mapsTo j) hz)), f.apply_symm_apply]

/-- **Invariance of the plaques.** If the maps `F i` multiply the components in `U i` of the points
of the graphs by at least `θ⁻¹`, then `f` maps the plaque of radius `t` over `i` into the plaque of
radius `θ t` over `e⁻¹ i`. -/
theorem mapsTo_plaque (hs : IsOrbitChart f e pt s F K ρ r)
    (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (hθ : 0 ≤ θ) (hU : ∀ i, U (e i) = U i)
    (hF : ∀ i, ∀ z ∈ hadamardPerronGraph r (φ i),
      ‖(U i).orthogonalProjectionOnto z‖ ≤ θ * ‖(U i).orthogonalProjectionOnto (F i z)‖)
    (i : ι) (t : ℝ) :
    MapsTo f (plaque r (s i) (φ i) t) (plaque r (s (e.symm i)) (φ (e.symm i)) (θ * t)) := by
  rintro _ ⟨w, ⟨hw, hwt⟩, rfl⟩
  obtain ⟨z, hz, hzw, hfz⟩ := hs.exists_apply_eq hφ i hw
  refine ⟨z, ⟨hz, (hF _ z hz).trans ?_⟩, hfz.symm⟩
  rw [hzw]
  have : U (e.symm i) = U i := by simpa using (hU (e.symm i)).symm
  rw [this]
  exact mul_le_mul_of_nonneg_left hwt hθ

/-- The orbits of two points of a plaque, in the parametrisations: they stay on the graphs, and
their distance decreases by the factor `θ` at each step, where `θ⁻¹ ≤ μ'` is at most the expansion
rate of the maps `F i` on the graphs. -/
private theorem exists_iterate_eq (hs : IsOrbitChart f e pt s F K ρ r)
    (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (hθ : 0 < θ) (hθμ : θ⁻¹ ≤ μ') (n : ℕ) :
    ∀ i, ∀ w ∈ hadamardPerronGraph r (φ i), ∀ w' ∈ hadamardPerronGraph r (φ i),
      ∃ z ∈ hadamardPerronGraph r (φ (e.symm^[n] i)),
        ∃ z' ∈ hadamardPerronGraph r (φ (e.symm^[n] i)),
          f^[n] (s i w) = s (e.symm^[n] i) z ∧ f^[n] (s i w') = s (e.symm^[n] i) z' ∧
            ‖z - z'‖ ≤ θ ^ n * ‖w - w'‖ := by
  induction n with
  | zero => exact fun i w hw w' hw' ↦ ⟨w, hw, w', hw', rfl, rfl, by simp⟩
  | succ n ih =>
    intro i w hw w' hw'
    obtain ⟨z, hz, hzw, hfz⟩ := hs.exists_apply_eq hφ i hw
    obtain ⟨z', hz', hzw', hfz'⟩ := hs.exists_apply_eq hφ i hw'
    obtain ⟨a, ha, a', ha', h₁, h₂, h₃⟩ := ih _ z hz z' hz'
    rw [iterate_succ_apply (e.symm), iterate_succ_apply f, iterate_succ_apply f]
    refine ⟨a, ha, a', ha', by rw [hfz, h₁], by rw [hfz', h₂], h₃.trans ?_⟩
    have hle : ‖z - z'‖ ≤ θ * ‖w - w'‖ := by
      rcases eq_or_ne z z' with rfl | hne
      · simpa using mul_nonneg hθ.le (norm_nonneg (w - w'))
      · have h := (hφ.mul_norm_sub_lt _ z hz z' hz' hne).le
        rw [hzw, hzw'] at h
        rw [← inv_mul_le_iff₀ hθ]
        exact (mul_le_mul_of_nonneg_right hθμ (norm_nonneg _)).trans h
    calc θ ^ n * ‖z - z'‖ ≤ θ ^ n * (θ * ‖w - w'‖) := by gcongr
      _ = θ ^ (n + 1) * ‖w - w'‖ := by ring

/-- **Contraction on the plaques.** If `θ⁻¹ ≤ μ'` is at most the expansion rate of the maps `F i` on
the graphs, the distance of the images under `f ^ n` of two points of a plaque is at most
`K² θ ^ n` times the distance of the points. -/
theorem edist_iterate_le {θ : ℝ≥0} (hs : IsOrbitChart f e pt s F K ρ r)
    (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (hθ : 0 < θ) (hθμ : (θ : ℝ)⁻¹ ≤ μ')
    {i : ι} {t t' : ℝ} {y y' : M} (hy : y ∈ plaque r (s i) (φ i) t)
    (hy' : y' ∈ plaque r (s i) (φ i) t') (n : ℕ) :
    edist (f^[n] y) (f^[n] y') ≤ (K ^ 2 * θ ^ n : ℝ≥0) * edist y y' := by
  obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hy
  obtain ⟨w', ⟨hw', -⟩, rfl⟩ := hy'
  obtain ⟨z, hz, z', hz', h₁, h₂, h₃⟩ := hs.exists_iterate_eq hφ hθ hθμ n i w hw w' hw'
  have h₄ : edist z z' ≤ (θ ^ n : ℝ≥0) * edist w w' := by
    rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa [dist_eq_norm] using h₃
  rw [h₁, h₂]
  calc _ ≤ K * edist z z' :=
        hs.edist_le _ _ (hs.graph_subset_ball hφ _ hz) _ (hs.graph_subset_ball hφ _ hz')
    _ ≤ K * ((θ ^ n : ℝ≥0) * (K * edist (s i w) (s i w'))) := by
        gcongr
        exact h₄.trans (by
          gcongr
          exact hs.le_edist _ _ (hs.graph_subset_ball hφ _ hw) _ (hs.graph_subset_ball hφ _ hw'))
    _ = _ := by push_cast; ring

/-- **The orbits of the points of a plaque stay close.** For a point `y` of the plaque of radius `t`
over `i`, the distance of `f ^ n y` to `f ^ n (pt i)` is at most `2 K t`. -/
theorem edist_iterate_le_of_mem_plaque (hs : IsOrbitChart f e pt s F K ρ r)
    (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (hγ : γ ≤ 1) (hμ : 1 ≤ μ')
    {i : ι} {t : ℝ} {y : M} (hy : y ∈ plaque r (s i) (φ i) t) (n : ℕ) :
    edist (f^[n] (pt i)) (f^[n] y) ≤ ENNReal.ofReal (2 * K * t) := by
  obtain ⟨w, ⟨hw, hwt⟩, rfl⟩ := hy
  have h0 := hφ.zero_mem_graph hs.pos i
  obtain ⟨z, hz, z', hz', h₁, h₂, h₃⟩ :=
    hs.exists_iterate_eq hφ one_pos (by simpa using hμ) n i 0 h0 w hw
  have hwle : ‖w‖ ≤ 2 * t := by
    have h := (mem_hadamardPerronGraph_iff_projection rfl).1 hw
    have hg := (hφ.isGraphMap i).norm_sub_le (mem_ball_zero_iff.2 h.1)
      (mem_ball_zero_iff.2 (by simpa using hs.pos) : (0 : U i) ∈ ball 0 r)
    rw [hφ.map_zero, sub_zero, sub_zero, ← h.2] at hg
    have hsum :
        ((U i).orthogonalProjectionOnto w : V) + ((U i)ᗮ.orthogonalProjectionOnto w : V) = w :=
      (U i).starProjection_add_starProjection_orthogonal w
    have hle := norm_add_le ((U i).orthogonalProjectionOnto w : V)
      ((U i)ᗮ.orthogonalProjectionOnto w : V)
    rw [hsum, Submodule.norm_coe, Submodule.norm_coe] at hle
    have hγ' : (γ : ℝ) * ‖(U i).orthogonalProjectionOnto w‖ ≤ ‖(U i).orthogonalProjectionOnto w‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hγ
    linarith
  rw [← hs.apply_zero i, h₁, h₂]
  refine (hs.edist_le _ _ (hs.graph_subset_ball hφ _ hz) _ (hs.graph_subset_ball hφ _ hz')).trans ?_
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ‖z - z'‖ ≤ 2 * t := h₃.trans (by simpa using hwle)
  calc (K : ℝ) * ‖z - z'‖ ≤ K * (2 * t) := by gcongr
    _ = 2 * K * t := by ring

/-- **Dynamical characterisation of the plaques.** Let the rate `λ'` of the family be less than one.
If the forward orbit of `y` stays within `ε` of that of `pt i`, where `ε < ρ` and `K ε ≤ t < r`,
then `y` lies in the plaque of radius `t` over `i`. -/
theorem mem_plaque_of_forall_edist_le (hs : IsOrbitChart f e pt s F K ρ r)
    (hφ : IsHadamardPerronFamilyOver e U r γ lam' μ' F φ) (hlam : lam' < 1) (hμ : 1 < μ')
    {i : ι} {t ε : ℝ} (hερ : ε < ρ) (hεt : K * ε ≤ t) (htr : t < r) (hε : 0 ≤ ε) {y : M}
    (hy : ∀ n : ℕ, edist (f^[n] (pt i)) (f^[n] y) ≤ ENNReal.ofReal ε) :
    y ∈ plaque r (s i) (φ i) t := by
  have hr := hs.pos
  have hρ : 0 < ρ := hε.trans_lt hερ
  have hrρ := hs.two_mul_le
  -- the orbit of `y` in the parametrisations along the orbit of `pt i`
  have hz (n : ℕ) : ∃ z : V, ‖z‖ ≤ t ∧ s (e.symm^[n] i) z = f^[n] y := by
    have hyn := hy n
    rw [hs.iterate_pt] at hyn
    have hK : (K : ℝ≥0∞) * edist (pt (e.symm^[n] i)) (f^[n] y) ≤ ENNReal.ofReal t := by
      refine (mul_le_mul_right hyn _).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hεt
    obtain ⟨z, hz, hzy⟩ := hs.exists_eq _ (f^[n] y)
      (hyn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).2 hερ))
      (hK.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith)))
    refine ⟨z, ?_, hzy⟩
    have h := hs.le_edist (e.symm^[n] i) 0 (mem_ball_self hρ) z hz
    rw [hs.apply_zero, hzy, edist_dist, dist_zero_left] at h
    exact (ENNReal.ofReal_le_ofReal_iff ((mul_nonneg K.coe_nonneg hε).trans hεt)).1 (h.trans hK)
  choose zs hzs hzsy using hz
  have hball (n : ℕ) : zs n ∈ ball (0 : V) (2 * r) :=
    mem_ball_zero_iff.2 ((hzs n).trans_lt (by linarith))
  refine ⟨zs 0, ⟨?_, ((U i).norm_orthogonalProjectionOnto_apply_le _).trans (hzs 0)⟩, hzsy 0⟩
  rcases eq_or_ne (zs 0) 0 with h0 | h0
  · rw [h0]
    exact hφ.zero_mem_graph hr i
  have h0' : 0 < ‖zs 0‖ := norm_pos_iff.2 h0
  refine hφ.mem_graph_of_backward i (zs 0) zs ((t + 1) / ‖zs 0‖) 1 hlam hμ rfl (fun L ↦ ?_)
    (fun L ↦ ?_) fun L ↦ ?_
  · exact mem_hadamardPerronBox.2
      ⟨((U i).norm_orthogonalProjectionOnto_apply_le _).trans_lt ((hzs L).trans_lt htr),
        ((U i)ᗮ.norm_orthogonalProjectionOnto_apply_le _).trans_lt ((hzs L).trans_lt htr)⟩
  · -- both sides lie in the ball on which the parametrisation is injective
    have hsucc : e (e.symm^[L + 1] i) = e.symm^[L] i := by
      rw [iterate_succ_apply', e.apply_symm_apply]
    have h₁ := hs.apply_transition (e.symm^[L + 1] i) _ (hball (L + 1))
    rw [hzsy, hsucc, iterate_succ_apply' f, f.symm_apply_apply, ← hzsy L] at h₁
    have h₂ := hs.le_edist (e.symm^[L] i) _ (hs.mem_ball (e.symm^[L + 1] i) _ (hball (L + 1))) _
      (hs.ball_subset (hball L))
    rw [h₁, edist_self, mul_zero] at h₂
    exact edist_le_zero.1 h₂
  · rw [inv_one, one_pow, mul_one, div_mul_cancel₀ _ h0'.ne']
    exact (hzs L).trans_lt (lt_add_one t)

end IsOrbitChart

end TauCeti.HadamardPerron

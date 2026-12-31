/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.Convergence
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Homotopy.HomotopyClassGroup.Basic
import TauCeti.Analysis.Normed.Module.Ball.Opens
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Approximation
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.OrderTwo
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Morrey.Sphere
import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint.Homotopy
import TauCeti.MeasureTheory.Constructions.HaarToSphere.Shell
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Topology.MetricSpace.Annulus

/-!
# The homotopy class of a critical gauge transformation on an annulus

Let `G` be a closed subgroup of `U(n)`, let `E` be a real inner product space of finite dimension
`d` with unit sphere `S`, and let `O ∈ G^{1,d}_loc` on an open set containing the annulus
`A = {a < ‖x‖ < b}`, `0 ≤ a < b`. At this critical exponent `O` need not be continuous. Nevertheless

* for almost every `r ∈ (a, b)` the restriction of `O` to the sphere of radius `r` has a continuous
  representative `S → G`, and these representatives are all homotopic
  (`ClosedSubgroup.MemWkpLoc.hasSphereClass_sphereClass`). Their common class is
  `[O] = G.sphereClass a b O`, an element of the group `[S, G]` of free homotopy classes
  (`TauCeti.HomotopyClassGroup`);
* `[O]` does not change under perturbations of `O` that are small in `W^{1,d}` of the annulus
  (`ClosedSubgroup.MemWkpLoc.exists_pos_forall_sphereClass_eq`), or only in `W^{1,p}` for some
  `p > d - 1` (`ClosedSubgroup.MemWkpLoc.exists_pos_forall_sphereClass_eq_of_lt_add_one`), nor, for
  `O ∈ G^{2,d/2}_loc`, under perturbations that are small in `W^{2,d/2}` there
  (`ClosedSubgroup.MemWkpLoc.exists_pos_forall_sphereClass_eq_of_two`). Along a family that
  converges in `W^{k,d/k}_loc`, `1 ≤ k ≤ d`, it is eventually constant
  (`ClosedSubgroup.MemWkpLoc.eventually_sphereClass_eq_of_tendstoWkpLoc`);
* `[1] = 1`, `[O₁ O₂] = [O₁] [O₂]` and `[O⁻¹] = [O]⁻¹` (`ClosedSubgroup.sphereClass_one`,
  `ClosedSubgroup.MemWkpLoc.sphereClass_mul`, `ClosedSubgroup.sphereClass_inv`);
* the class of `x ↦ O (t x)` is that of `O` on the dilated annulus, for `t > 0`
  (`ClosedSubgroup.sphereClass_comp_smul`);
* for `O` continuous on the annulus, `[O]` is the class of its restriction to any sphere
  (`ClosedSubgroup.sphereClass_eq_mk_of_continuousOn`);
* if `O ∈ G^{1,d}_loc` on an open set containing the whole ball `{‖x‖ < b}`, then `[O]` is the class
  of a constant map (`ClosedSubgroup.MemWkpLoc.exists_sphereClass_eq_mk_const`). So a map on the
  annulus whose class is not that of a constant map has no extension of critical regularity to the
  ball. `G` is not assumed connected, and the constant need not be homotopic to `1`
  (`ClosedSubgroup.sphereClass_const_eq_one_iff`). Conversely, a map whose class is that of a
  constant map extends to the ball after a change near the inner sphere of the annulus; this is
  `TauCeti.Analysis.PDE.YangMills.SobolevGauge.BallExtension`. The corresponding result for
  exterior domains is in `TauCeti.Analysis.PDE.YangMills.SobolevGauge.ExteriorDomain`.

The relation `G.HasSphereClass a b O c`, that `O` has a continuous representative of class `c` on
almost every sphere, makes sense for every map `O`. It determines `c`, and the statements about
products, inverses and smaller annuli hold for it without any Sobolev regularity. Regularity enters
through the approximations. On a smaller annulus `O` is the `W^{1,d}`-limit of smooth `G`-valued
maps (`ClosedSubgroup.MemWkpLoc.exists_seq_contDiffOn_tendsto`). Since `d > d - 1`, a subsequence
converges uniformly on almost every sphere
(`TauCeti.exists_tendsto_ae_exists_tendstoUniformly_sphere`), and uniformly close maps into `G` are
homotopic (`ClosedSubgroup.exists_pos_forall_homotopic_of_norm_sub_lt`).

The classes `G^{1,p}_loc` for `p ≥ d` and `G^{2,d/2}_loc` are contained in `G^{1,d}_loc`
(`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank` for the second, if `d ≥ 2`), so the results apply
to them.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemmas 3.20–3.22.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius unitInterval

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [MeasurableSpace E]

section Defs

variable [NormedSpace ℝ E] (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- `G.HasSphereClass a b O c μ` says that on almost every sphere of radius `r ∈ (a, b)` about the
origin, `O` has a continuous `G`-valued representative of homotopy class `c`. The sphere of radius
`r` is parametrized by the unit sphere, with the surface measure `μ.toSphere`, and the class is
taken in the group of free homotopy classes of maps from the unit sphere to `G`. -/
def HasSphereClass (a b : ℝ) (O : E → Matrix n n 𝕜)
    (c : HomotopyClassGroup (sphere (0 : E) 1) G) (μ : Measure E := by volume_tac) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioo a b), ∃ g : C(sphere (0 : E) 1, G),
    HomotopyClassGroup.mk _ G g = c ∧
      ∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere,
        O (r • (θ : E)) = ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)

open Classical in
/-- **The homotopy class of `O` on the annulus `a < ‖x‖ < b`**: the common class in `[S, G]` of the
continuous representatives of `O` on almost every sphere. It is characterized by
`ClosedSubgroup.HasSphereClass.sphereClass_eq`, and exists for `O` of class `G^{1,d}_loc` in
dimension `d` (`ClosedSubgroup.MemWkpLoc.hasSphereClass_sphereClass`). If there is no such class, or
if the annulus is empty (`b ≤ a`) so that every class is one, it is `1` by convention. -/
def sphereClass (a b : ℝ) (O : E → Matrix n n 𝕜) (μ : Measure E := by volume_tac) :
    HomotopyClassGroup (sphere (0 : E) 1) G :=
  if h : a < b ∧ ∃ c, G.HasSphereClass a b O c μ then h.2.choose else 1

end Defs

variable {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {μ : Measure E} {a b a' b' : ℝ}
  {O O₁ O₂ : E → Matrix n n 𝕜}

/-! ### The relation `HasSphereClass` -/

section NormedSpace

variable [NormedSpace ℝ E] {c c₁ c₂ : HomotopyClassGroup (sphere (0 : E) 1) G}

/-- The definition of `ClosedSubgroup.HasSphereClass`. -/
theorem hasSphereClass_iff : G.HasSphereClass a b O c μ ↔
    ∀ᵐ r ∂volume.restrict (Ioo a b), ∃ g : C(sphere (0 : E) 1, G),
      HomotopyClassGroup.mk _ G g = c ∧
        ∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere,
          O (r • (θ : E)) = ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) :=
  Iff.rfl

/-- The class of `O` on an annulus is its class on every smaller one. -/
theorem HasSphereClass.mono (h : G.HasSphereClass a b O c μ) (ha : a ≤ a') (hb : b' ≤ b) :
    G.HasSphereClass a' b' O c μ :=
  ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) h

/-- The constant map `1` has class `1`. -/
theorem hasSphereClass_one : G.HasSphereClass a b (1 : E → Matrix n n 𝕜) 1 μ :=
  hasSphereClass_iff.2 <| ae_of_all _ fun _ ↦ ⟨1, map_one _, ae_of_all _ fun θ ↦ by simp⟩

/-- The class of a pointwise product is the product of the classes. -/
theorem HasSphereClass.mul (h₁ : G.HasSphereClass a b O₁ c₁ μ)
    (h₂ : G.HasSphereClass a b O₂ c₂ μ) : G.HasSphereClass a b (O₁ * O₂) (c₁ * c₂) μ := by
  filter_upwards [h₁, h₂] with r ⟨g₁, hg₁, hO₁⟩ ⟨g₂, hg₂, hO₂⟩
  refine ⟨g₁ * g₂, by rw [map_mul, hg₁, hg₂], ?_⟩
  filter_upwards [hO₁, hO₂] with θ h₁ h₂
  simp [h₁, h₂]

/-- The class of a pointwise inverse is the inverse of the class. -/
theorem HasSphereClass.inv (h : G.HasSphereClass a b O c μ) :
    G.HasSphereClass a b O⁻¹ c⁻¹ μ := by
  filter_upwards [h] with r ⟨g, hg, hO⟩
  refine ⟨g⁻¹, by rw [map_inv, hg], ?_⟩
  filter_upwards [hO] with θ h
  simp [h]

/-- `O⁻¹` has class `c` exactly when `O` has class `c⁻¹`. Nothing is assumed about `O`: if `O⁻¹` has
a class, then `O` is invertible almost everywhere on almost every sphere. -/
@[simp]
theorem hasSphereClass_inv_iff :
    G.HasSphereClass a b O⁻¹ c μ ↔ G.HasSphereClass a b O c⁻¹ μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ inv_inv c ▸ h.inv⟩
  filter_upwards [h] with r ⟨g, hg, hO⟩
  refine ⟨g⁻¹, by rw [map_inv, hg], ?_⟩
  filter_upwards [hO] with θ h
  rw [Pi.inv_apply] at h
  have hu : IsUnit (O (r • (θ : E))) := Matrix.isUnit_nonsing_inv_iff.1
    (h ▸ (Unitary.toUnits (g θ : Matrix.unitaryGroup n 𝕜)).isUnit)
  rw [← Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), h]
  simp

/-- A constant map with value `g ∈ G` has the class of the constant map from the sphere to `G`. -/
theorem hasSphereClass_const (g : G) :
    G.HasSphereClass a b (fun _ : E ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜))
      (HomotopyClassGroup.mk _ G (ContinuousMap.const _ g)) μ :=
  hasSphereClass_iff.2 <| ae_of_all _ fun _ ↦ ⟨ContinuousMap.const _ g, rfl,
    ae_of_all _ fun θ ↦ by rw [ContinuousMap.const_apply]⟩

/-- If `O` has no class on the annulus, then `G.sphereClass a b O` is `1` by convention. -/
theorem sphereClass_eq_one_of_not_exists (h : ¬ ∃ c, G.HasSphereClass a b O c μ) :
    G.sphereClass a b O μ = 1 := by
  rw [sphereClass, dite_eq_right fun h' ↦ h h'.2]

/-- On an empty annulus, `G.sphereClass a b O` is `1` by convention. -/
theorem sphereClass_eq_one_of_le (hba : b ≤ a) : G.sphereClass a b O μ = 1 := by
  rw [sphereClass, dite_eq_right fun h ↦ hba.not_gt h.1]

/-- On an empty annulus, every class is a class of `O`. -/
theorem hasSphereClass_of_le (hba : b ≤ a) : G.HasSphereClass a b O c μ := by
  rw [HasSphereClass, Ioo_eq_empty hba.not_gt, Measure.restrict_empty, ae_zero]
  exact eventually_bot

/-- **The class under dilations.** For `t > 0`, the map `x ↦ O (t x)` has the class `c` on the
annulus `a < ‖x‖ < b` exactly when `O` has the class `c` on the annulus `t a < ‖x‖ < t b`. -/
theorem hasSphereClass_comp_smul_iff {t : ℝ} (ht : 0 < t) :
    G.HasSphereClass a b (fun x ↦ O (t • x)) c μ ↔ G.HasSphereClass (t * a) (t * b) O c μ := by
  have he : MeasurableEmbedding (t * · : ℝ → ℝ) := measurableEmbedding_mulLeft₀ ht.ne'
  have hpre : (t * · : ℝ → ℝ) ⁻¹' Ioo (t * a) (t * b) = Ioo a b := by
    ext r
    simp only [mem_preimage, mem_Ioo, mul_lt_mul_iff_right₀ ht]
  have hvol : (volume.map (t * · : ℝ → ℝ)).restrict (Ioo (t * a) (t * b)) =
      ENNReal.ofReal |t⁻¹| • volume.restrict (Ioo (t * a) (t * b)) := by
    rw [Real.map_volume_mul_left ht.ne', Measure.restrict_smul]
  have h0 : ENNReal.ofReal |t⁻¹| ≠ 0 := by simp [ht.ne']
  rw [hasSphereClass_iff, hasSphereClass_iff,
    ← Measure.ae_ennreal_smul_measure_iff (μ := volume.restrict (Ioo (t * a) (t * b))) h0, ← hvol,
    he.restrict_map, he.ae_map_iff, hpre]
  simp only [smul_smul]

/-- The chosen witness, or the default value, depends only on the condition and the predicate up to
equivalence. -/
private theorem dite_choose_congr {α : Type*} {p q : Prop} {P Q : α → Prop} {x : α}
    {_ : Decidable (p ∧ ∃ c, P c)} {_ : Decidable (q ∧ ∃ c, Q c)} (hpq : p ↔ q)
    (hPQ : ∀ c, P c ↔ Q c) :
    (if h : p ∧ ∃ c, P c then h.2.choose else x) =
      if h : q ∧ ∃ c, Q c then h.2.choose else x := by
  obtain rfl : p = q := propext hpq
  obtain rfl : P = Q := funext fun c ↦ propext (hPQ c)
  congr

/-- The class of `x ↦ O (t x)` on the annulus `a < ‖x‖ < b` is that of `O` on the annulus
`t a < ‖x‖ < t b`, for `t > 0`. -/
theorem sphereClass_comp_smul {t : ℝ} (ht : 0 < t) :
    G.sphereClass a b (fun x ↦ O (t • x)) μ = G.sphereClass (t * a) (t * b) O μ := by
  rw [sphereClass, sphereClass]
  exact dite_choose_congr (mul_lt_mul_iff_right₀ ht).symm fun _ ↦ hasSphereClass_comp_smul_iff ht

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **The class is unique.** -/
theorem HasSphereClass.unique (h₁ : G.HasSphereClass a b O c₁ μ)
    (h₂ : G.HasSphereClass a b O c₂ μ) (hab : a < b) : c₁ = c₂ := by
  have : (ae (volume.restrict (Ioo a b))).NeBot := by
    rw [ae_restrict_neBot]
    simpa using hab
  obtain ⟨r, ⟨g₁, rfl, hO₁⟩, g₂, rfl, hO₂⟩ := (h₁.and h₂).exists
  refine congrArg _ (DFunLike.coe_injective
    (((map_continuous g₁).ae_eq_iff_eq μ.toSphere (map_continuous g₂)).1 ?_))
  filter_upwards [hO₁, hO₂] with θ h₁ h₂
  exact Subtype.ext (Subtype.ext (h₁.symm.trans h₂))

/-- `ClosedSubgroup.sphereClass` is the class of `O` whenever `O` has one. -/
theorem HasSphereClass.sphereClass_eq (h : G.HasSphereClass a b O c μ) (hab : a < b) :
    G.sphereClass a b O μ = c := by
  have h' : a < b ∧ ∃ c, G.HasSphereClass a b O c μ := ⟨hab, c, h⟩
  rw [sphereClass, dite_eq_left h']
  exact h'.2.choose_spec.unique h hab

/-- **`[1] = 1`**. -/
@[simp]
theorem sphereClass_one : G.sphereClass a b (1 : E → Matrix n n 𝕜) μ = 1 := by
  rcases le_or_gt b a with hba | hab
  · exact sphereClass_eq_one_of_le hba
  · exact hasSphereClass_one.sphereClass_eq hab

/-- **`[O⁻¹] = [O]⁻¹`** for every map `O`: if `O` has no class, neither has `O⁻¹`, and both sides
are `1`. -/
@[simp]
theorem sphereClass_inv : G.sphereClass a b O⁻¹ μ = (G.sphereClass a b O μ)⁻¹ := by
  rcases le_or_gt b a with hba | hab
  · rw [sphereClass_eq_one_of_le hba, sphereClass_eq_one_of_le hba, inv_one]
  by_cases h : ∃ c, G.HasSphereClass a b O c μ
  · obtain ⟨c, hc⟩ := h
    rw [hc.sphereClass_eq hab, hc.inv.sphereClass_eq hab]
  · have h' : ¬ ∃ c, G.HasSphereClass a b O⁻¹ c μ := fun ⟨c, hc⟩ ↦
      h ⟨c⁻¹, hasSphereClass_inv_iff.1 hc⟩
    rw [sphereClass_eq_one_of_not_exists h, sphereClass_eq_one_of_not_exists h', inv_one]

/-- The class of `O` on the annulus `a < ‖x‖ < b` only depends on `O` almost everywhere there. -/
theorem HasSphereClass.congr_ae (h : G.HasSphereClass a b O₁ c μ) (ha : 0 ≤ a)
    (hO : O₁ =ᵐ[μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b)] O₂) :
    G.HasSphereClass a b O₂ c μ := by
  filter_upwards [h, μ.ae_restrict_Ioo_ae_toSphere_of_ae ha hO] with r ⟨g, hg, hO₁⟩ hr
  exact ⟨g, hg, by filter_upwards [hO₁, hr] with θ h₁ h₂ using h₂.symm.trans h₁⟩

/-- Maps that agree almost everywhere on the annulus `a < ‖x‖ < b` have the same
`ClosedSubgroup.sphereClass` there. -/
theorem sphereClass_congr_ae (ha : 0 ≤ a)
    (hO : O₁ =ᵐ[μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b)] O₂) :
    G.sphereClass a b O₁ μ = G.sphereClass a b O₂ μ := by
  rcases le_or_gt b a with hba | hab
  · rw [sphereClass_eq_one_of_le hba, sphereClass_eq_one_of_le hba]
  by_cases h : ∃ c, G.HasSphereClass a b O₁ c μ
  · obtain ⟨c, hc⟩ := h
    rw [hc.sphereClass_eq hab, (hc.congr_ae ha hO).sphereClass_eq hab]
  · have h' : ¬ ∃ c, G.HasSphereClass a b O₂ c μ := fun ⟨c, hc⟩ ↦ h ⟨c, hc.congr_ae ha hO.symm⟩
    rw [sphereClass_eq_one_of_not_exists h, sphereClass_eq_one_of_not_exists h']

/-- If `O` has a class on every compactly contained annulus, it has one on the whole annulus. -/
theorem exists_hasSphereClass_of_forall_Ioo
    (h : ∀ a' b', a < a' → a' < b' → b' < b → ∃ c, G.HasSphereClass a' b' O c μ) :
    ∃ c, G.HasSphereClass a b O c μ := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨1, hasSphereClass_of_le hba⟩
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  obtain ⟨u, hu, huI, hua⟩ := exists_seq_strictAnti_tendsto' ham
  obtain ⟨v, hv, hvI, hvb⟩ := exists_seq_strictMono_tendsto' hmb
  have huv : ∀ i j, u i < v j := fun i j ↦ (huI i).2.trans (hvI j).1
  choose c hc using fun k ↦ h (u k) (v k) (huI k).1 (huv k k) (hvI k).2
  have hc₀ : ∀ k, c k = c 0 := fun k ↦
    ((hc k).mono (hu.antitone k.zero_le) (hv.monotone k.zero_le)).unique (hc 0) (huv 0 0)
  refine ⟨c 0, ?_⟩
  have hcover : Ioo a b ⊆ ⋃ k, Ioo (u k) (v k) := fun r hr ↦ by
    obtain ⟨k, hku, hkv⟩ :=
      ((hua.eventually_lt_const hr.1).and (hvb.eventually_const_lt hr.2)).exists
    exact mem_iUnion.2 ⟨k, hku, hkv⟩
  exact ae_restrict_of_ae_restrict_of_subset hcover
    ((ae_restrict_iUnion_iff _ _).2 fun k ↦ hc₀ k ▸ hc k)

end NormedSpace

/-! ### Continuous maps -/

section Continuous

variable [NormedSpace ℝ E]

omit [MeasurableSpace E] in
/-- The restriction of a continuous `G`-valued map on an annulus to the sphere of radius
`r ∈ (a, b)`, as a continuous map from the unit sphere to `G`. -/
private theorem exists_continuousMap_sphere_coe_eq (ha : 0 ≤ a)
    (hO : ContinuousOn O ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))
    (hG : ∀ x : E, ‖x‖ ∈ Ioo a b →
      O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) {r : ℝ} (hr : r ∈ Ioo a b) :
    ∃ g : C(sphere (0 : E) 1, G),
      ∀ θ, ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O (r • (θ : E)) :=
  exists_continuousMap_coe_eq (hO.comp_continuous (f := fun θ : sphere (0 : E) 1 ↦ r • (θ : E))
    (by fun_prop) (norm_smul_mem_Ioo_of_mem_sphere ha hr))
    fun θ ↦ hG _ (norm_smul_mem_Ioo_of_mem_sphere ha hr θ)

omit [MeasurableSpace E] in
/-- The restrictions of a continuous `G`-valued map on an annulus to two spheres are homotopic. -/
private theorem homotopic_of_continuousOn (ha : 0 ≤ a)
    (hO : ContinuousOn O ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))
    (hG : ∀ x : E, ‖x‖ ∈ Ioo a b →
      O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    {r s : ℝ} (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b) {g h : C(sphere (0 : E) 1, G)}
    (hg : ∀ θ, ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O (r • (θ : E)))
    (hh : ∀ θ, ((h θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O (s • (θ : E))) :
    g.Homotopic h := by
  let ρ : I × sphere (0 : E) 1 → E := fun q ↦ (AffineMap.lineMap r s (q.1 : ℝ) : ℝ) • (q.2 : E)
  have hρ : ∀ q, ‖ρ q‖ ∈ Ioo a b := fun q ↦ by
    have hq : AffineMap.lineMap r s (q.1 : ℝ) ∈ Ioo a b :=
      (convex_Ioo a b).lineMap_mem hr hs q.1.property
    exact norm_smul_mem_Ioo_of_mem_sphere ha hq q.2
  have hρc : Continuous ρ := by
    simp only [ρ, AffineMap.lineMap_apply_module]
    fun_prop
  exact homotopic_of_continuous_coe (hO.comp_continuous hρc hρ) (fun q ↦ hG _ (hρ q))
    (fun θ ↦ by simp [ρ, hg]) fun θ ↦ by simp [ρ, hh]

/-- **The class of a continuous map.** If `O` is continuous on the annulus with values in `G`, its
class is that of its restriction to the sphere of any radius `r ∈ (a, b)`. -/
theorem hasSphereClass_of_continuousOn (ha : 0 ≤ a)
    (hO : ContinuousOn O ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))
    (hG : ∀ x : E, ‖x‖ ∈ Ioo a b →
      O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    {r : ℝ} (hr : r ∈ Ioo a b) {g : C(sphere (0 : E) 1, G)}
    (hg : ∀ θ, ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O (r • (θ : E))) :
    G.HasSphereClass a b O (HomotopyClassGroup.mk _ G g) μ := by
  refine hasSphereClass_iff.2 <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
  obtain ⟨h, hh⟩ := exists_continuousMap_sphere_coe_eq ha hO hG hs
  exact ⟨h, HomotopyClassGroup.mk_eq_mk_iff.2 (homotopic_of_continuousOn ha hO hG hs hr hh hg),
    ae_of_all _ fun θ ↦ (hh θ).symm⟩

/-- A continuous `G`-valued map on an annulus has a class, and it is the class of its restriction
to every sphere. -/
private theorem exists_hasSphereClass_of_continuousOn (ha : 0 ≤ a) (hab : a < b)
    (hO : ContinuousOn O ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))
    (hG : ∀ x : E, ‖x‖ ∈ Ioo a b →
      O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ∃ c, G.HasSphereClass a b O c μ ∧ ∀ r ∈ Ioo a b, ∀ g : C(sphere (0 : E) 1, G),
      (∀ θ, ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O (r • (θ : E))) →
        HomotopyClassGroup.mk _ G g = c := by
  obtain ⟨s, hs⟩ := exists_between hab
  obtain ⟨h, hh⟩ := exists_continuousMap_sphere_coe_eq ha hO hG hs
  exact ⟨_, hasSphereClass_of_continuousOn ha hO hG hs hh, fun r hr g hg ↦
    HomotopyClassGroup.mk_eq_mk_iff.2 (homotopic_of_continuousOn ha hO hG hr hs hg hh)⟩

/-- **A continuous map on the ball has the class of a constant map**, that of its value at the
origin. -/
theorem hasSphereClass_const_of_continuousOn_ball (hO : ContinuousOn O (ball 0 b))
    (hG : ∀ x ∈ ball (0 : E) b, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    {g₀ : G} (hg₀ : ((g₀ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O 0) :
    G.HasSphereClass 0 b O (HomotopyClassGroup.mk _ G (ContinuousMap.const _ g₀)) μ := by
  refine hasSphereClass_iff.2 <| (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
  let ρ : I × sphere (0 : E) 1 → E := fun q ↦ ((1 - (q.1 : ℝ)) * s) • (q.2 : E)
  have hρ : ∀ q, ρ q ∈ ball (0 : E) b := fun q ↦ by
    have h0 : 0 ≤ (1 - (q.1 : ℝ)) * s := mul_nonneg (by linarith [q.1.property.2]) hs.1.le
    rw [mem_ball_zero_iff, norm_smul_of_mem_sphere h0]
    nlinarith [q.1.property.1, hs.1, hs.2]
  have hc : Continuous fun q ↦ O (ρ q) :=
    hO.comp_continuous (by fun_prop : Continuous ρ) hρ
  obtain ⟨g, hg⟩ := exists_continuousMap_coe_eq (G := G)
    (hc.comp (by fun_prop : Continuous fun θ : sphere (0 : E) 1 ↦ ((0 : I), θ)))
    fun θ ↦ hG _ (hρ (0, θ))
  refine ⟨g, HomotopyClassGroup.mk_eq_mk_iff.2 (homotopic_of_continuous_coe hc
    (fun q ↦ hG _ (hρ q)) (fun θ ↦ (hg θ).symm) fun θ ↦ ?_), ae_of_all _ fun θ ↦ ?_⟩
  · simp [ρ, hg₀]
  · simpa [ρ] using (hg θ).symm

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- For `O` continuous on the annulus with values in `G`, `G.sphereClass a b O` is the class of the
restriction of `O` to the sphere of any radius `r ∈ (a, b)`. -/
theorem sphereClass_eq_mk_of_continuousOn (ha : 0 ≤ a)
    (hO : ContinuousOn O ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))
    (hG : ∀ x : E, ‖x‖ ∈ Ioo a b →
      O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    {r : ℝ} (hr : r ∈ Ioo a b) {g : C(sphere (0 : E) 1, G)}
    (hg : ∀ θ, ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O (r • (θ : E))) :
    G.sphereClass a b O μ = HomotopyClassGroup.mk _ G g :=
  (hasSphereClass_of_continuousOn ha hO hG hr hg).sphereClass_eq (hr.1.trans hr.2)

/-- The class of a constant map with value `g ∈ G` is the class of the constant map from the
sphere to `G`. -/
theorem sphereClass_const (hab : a < b) (g : G) :
    G.sphereClass a b (fun _ : E ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) μ =
      HomotopyClassGroup.mk _ G (ContinuousMap.const _ g) :=
  (hasSphereClass_const g).sphereClass_eq hab

/-- The class of a constant map is trivial only if its value lies in the identity component of `G`:
for `G = {1, -1}`, the constant map `-1` extends to the ball but its class is not `1`. -/
theorem sphereClass_const_eq_one_iff [Nontrivial E] (hab : a < b) (g : G) :
    G.sphereClass a b (fun _ : E ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) μ = 1 ↔
      g ∈ Subgroup.pathComponentOne G := by
  obtain ⟨q⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).2 zero_le_one |>.to_subtype
  rw [sphereClass_const hab, ← HomotopyClassGroup.const_mk, ← QuotientGroup.eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_one]⟩
  rw [← HomotopyClassGroup.eval_const q (g : G ⧸ Subgroup.pathComponentOne G), h, map_one]

end Continuous

/-! ### Limits of smooth maps -/

section Critical

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {Ω : Opens E}

-- As in `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`, weak derivatives of matrix-valued maps are
-- bound without a type ascription, so that their codomain carries the topology of the norm.

/-- **The class of a critical limit of `C¹` maps.** On an open set `U` containing the annulus
`a < ‖x‖ < b` let `V j` be `C¹` maps with values in `G` and derivatives `DV j`. Suppose that
`V j → O` and `DV j → D` in `Lᵖ(U)`, where `p > d - 1` in dimension `d`. Then `O` has a class, and
it is the class of `V j` for all large `j`. -/
theorem exists_hasSphereClass_of_tendsto_eLpNorm {p : ℝ≥0} (hp : (finrank ℝ E : ℝ≥0) < p + 1)
    (ha : 0 ≤ a)
    {U : Opens E} (hU : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ U) {V : ℕ → E → Matrix n n 𝕜}
    {DV : ℕ → E → _} {D : E → _} (hV : ∀ j, ContDiffOn ℝ 1 (V j) U)
    (hDV : ∀ j, TauCeti.HasWeakFDerivOn μ U (V j) (DV j))
    (hVG : ∀ j, ∀ x ∈ U, V j x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (hVO : Tendsto (fun j ↦ eLpNorm (V j - O) p (μ.restrict U)) atTop (𝓝 0))
    (hVD : Tendsto (fun j ↦ eLpNorm (fun x ↦ DV j x - D x) p (μ.restrict U)) atTop (𝓝 0)) :
    ∃ c, G.HasSphereClass a b O c μ ∧ ∀ᶠ j in atTop, G.HasSphereClass a b (V j) c μ := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨1, hasSphereClass_of_le hba, Eventually.of_forall fun _ ↦ hasSphereClass_of_le hba⟩
  have hle := Measure.restrict_mono_set μ hU
  choose c hc hcr using fun j ↦
    exists_hasSphereClass_of_continuousOn (μ := μ) ha hab ((hV j).continuousOn.mono hU)
      fun x hx ↦ hVG j x (hU hx)
  -- Along every subsequence, the classes of the `V j` are frequently that of `O`.
  have key : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
      ∃ c', G.HasSphereClass a b O c' μ ∧ ∃ j, c (ψ j) = c' := by
    intro ψ hψ
    obtain ⟨φ, -, hae⟩ := exists_tendsto_ae_exists_tendstoUniformly_sphere (μ := μ)
      (v := fun j ↦ V (ψ j)) (u := O) (D := D) hp ha
      (fun j ↦ (hV (ψ j)).mono hU)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hVO.comp hψ)
        (fun _ ↦ zero_le) fun j ↦ eLpNorm_mono_measure _ hle)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hVD.comp hψ)
        (fun _ ↦ zero_le) fun j ↦ (eLpNorm_congr_ae (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hU
            ((hDV (ψ j)).ae_eq (hV (ψ j)).hasWeakFDerivOn_fderiv)] with x hx
          rw [hx])).trans_le (eLpNorm_mono_measure _ hle))
    -- On a good sphere the limit is `G`-valued, and homotopic to `V j` for large `j`.
    have hgood : ∀ᵐ r ∂volume.restrict (Ioo a b), ∃ g : C(sphere (0 : E) 1, G),
        (∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere,
          O (r • (θ : E)) = ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) ∧
        ∀ᶠ j in atTop, c (ψ (φ j)) = HomotopyClassGroup.mk _ G g := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with r ⟨f, hOf, hf⟩ hr
      have hrA := norm_smul_mem_Ioo_of_mem_sphere (E := E) ha hr
      choose W hW using fun j ↦ exists_continuousMap_coe_eq (G := G)
        (((hV (ψ (φ j))).continuousOn.mono hU).comp_continuous
          (f := fun θ : sphere (0 : E) 1 ↦ r • (θ : E)) (by fun_prop) hrA)
        fun θ ↦ hVG _ _ (hU (hrA θ))
      obtain ⟨g, hg, hgc⟩ := exists_eventually_mk_eq_of_tendstoUniformly (W := W) (f := f)
        (by simp only [hW]; exact hf)
      exact ⟨g, hOf.mono fun θ h ↦ h.trans (hg θ).symm,
        hgc.mono fun j hj ↦ (hcr (ψ (φ j)) r hr (W j) (hW j)).symm.trans hj⟩
    have : (ae (volume.restrict (Ioo a b))).NeBot := by
      rw [ae_restrict_neBot]
      simpa using hab
    obtain ⟨r₀, g₀, -, hg₀⟩ := hgood.exists
    refine ⟨HomotopyClassGroup.mk _ G g₀, ?_, hg₀.exists.imp' φ fun _ h ↦ h⟩
    filter_upwards [hgood] with r ⟨g, hOg, hg⟩
    obtain ⟨j, hj, hj₀⟩ := (hg.and hg₀).exists
    exact ⟨g, hj.symm.trans hj₀, hOg⟩
  obtain ⟨c₀, hOc₀, -⟩ := key id tendsto_id
  refine ⟨c₀, hOc₀, ?_⟩
  have hev : ∀ᶠ j in atTop, c j = c₀ := by
    by_contra hne
    obtain ⟨ψ, hψ, hψc⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
    obtain ⟨c', hOc', j, hj⟩ := key ψ hψ.tendsto_atTop
    exact hψc j (hj.trans (hOc'.unique hOc₀ hab))
  exact hev.mono fun j hj ↦ hj ▸ hc j

/-- On a compactly contained annulus, a critical gauge transformation has a class, shared by `C¹`
maps with values in `G` that are arbitrarily close to it in `W^{1,p}`, where `d - 1 < p ≤ d`. -/
private theorem MemWkpLoc.exists_hasSphereClass_and_approx {p : ℝ≥0}
    (hp : (finrank ℝ E : ℝ≥0) < p + 1) (hpd : p ≤ finrank ℝ E)
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Icc a b ⊆ Ω) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    ∃ c, G.HasSphereClass a b O c μ ∧ ∀ ε > 0, ∃ (V : E → Matrix n n 𝕜) (DV : E → _),
      ContDiffOn ℝ 1 V (normShell E a b) ∧ TauCeti.HasWeakFDerivOn μ (normShell E a b) V DV ∧
      (∀ x ∈ normShell E a b, V x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) ∧
      eLpNorm (V - O) p (μ.restrict (normShell E a b)) < ε ∧
      eLpNorm (fun x ↦ DV x - D x) p (μ.restrict (normShell E a b)) < ε ∧
      G.HasSphereClass a b V c μ := by
  have hcpt : IsCompact (closure (normShell E a b : Set E)) := isCompact_closure_normShell
  obtain ⟨V, DV, hV, hDV, hVG, hVO, hVD⟩ := h.exists_seq_contDiffOn_tendsto le_rfl
    (ENNReal.natCast_ne_top _) hD (U := normShell E a b) hcpt
    (closure_normShell_subset.trans hΩ)
  have hV1 : ∀ j, ContDiffOn ℝ 1 (V j) (normShell E a b) := fun j ↦ (hV j).of_le (by simp)
  have : IsFiniteMeasure (μ.restrict (normShell E a b)) := isFiniteMeasure_restrict.2
    (measure_ne_top_of_subset subset_closure hcpt.measure_ne_top)
  rw [← ENNReal.coe_natCast] at hVO hVD
  -- On the shell, which has finite measure, the `Lᵖ` norms are bounded by the `Lᵈ` norms.
  obtain ⟨C₀, hC₀⟩ := MeasureTheory.exists_eLpNorm_le_mul_eLpNorm_of_le
    (μ := μ.restrict (normShell E a b)) (E := Matrix n n 𝕜) (ENNReal.coe_le_coe.2 hpd)
  -- The matrices carry the topology of the norm, as in the comment at the head of this section.
  obtain ⟨C₁, hC₁⟩ := MeasureTheory.exists_eLpNorm_le_mul_eLpNorm_of_le
    (μ := μ.restrict (normShell E a b))
    (E := @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _) (ENNReal.coe_le_coe.2 hpd)
  have hzero {C : ℝ≥0} {s t : ℕ → ℝ≥0∞} (hs : Tendsto s atTop (𝓝 0)) (hts : ∀ j, t j ≤ C * s j) :
      Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hs (.inr (ENNReal.coe_ne_top (r := C))))
      (fun _ ↦ zero_le) hts
  replace hVO := hzero hVO fun j ↦ hC₀ _
  replace hVD := hzero hVD fun j ↦ hC₁ _
  obtain ⟨c, hOc, hVc⟩ :=
    exists_hasSphereClass_of_tendsto_eLpNorm hp ha (coe_normShell E a b).superset hV1 hDV hVG
      hVO hVD
  refine ⟨c, hOc, fun ε hε ↦ ?_⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := ((hVO.eventually_lt_const hε).and
    ((hVD.eventually_lt_const hε).and hVc)).exists
  exact ⟨V j, DV j, hV1 j, hDV j, hVG j, h₁, h₂, h₃⟩

/-- **The homotopy class of a critical gauge transformation.** In dimension `d`, let
`O ∈ G^{1,d}_loc(Ω)`, where the open set `Ω` contains the annulus `a < ‖x‖ < b`, `0 ≤ a`. Then
for almost every `r ∈ (a, b)` the restriction of `O` to the sphere of radius `r` has a continuous
representative with values in `G`, and all of these have the class `G.sphereClass a b O`. -/
theorem MemWkpLoc.hasSphereClass_sphereClass (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) :
    G.HasSphereClass a b O (G.sphereClass a b O μ) μ := by
  rcases le_or_gt b a with hba | hab
  · exact hasSphereClass_of_le hba
  obtain ⟨D, hD, -⟩ := (h.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  obtain ⟨c, hc⟩ := exists_hasSphereClass_of_forall_Ioo (G := G) (O := O) (μ := μ)
    fun a' b' ha' _ hb' ↦ (h.exists_hasSphereClass_and_approx (lt_add_one _) le_rfl
      (ha.trans ha'.le) ((preimage_mono (Icc_subset_Ioo ha' hb')).trans hΩ) hD).imp fun _ hc ↦ hc.1
  rwa [hc.sphereClass_eq hab]

/-- The class on an annulus is the class on every smaller annulus. -/
theorem MemWkpLoc.sphereClass_eq_of_le (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ)
    (ha : 0 ≤ a) (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) (haa' : a ≤ a') (hab' : a' < b')
    (hbb' : b' ≤ b) : G.sphereClass a' b' O μ = G.sphereClass a b O μ :=
  ((h.hasSphereClass_sphereClass ha hΩ).mono haa' hbb').sphereClass_eq hab'

/-- **Multiplicativity**: `[O₁ O₂] = [O₁] [O₂]`. -/
theorem MemWkpLoc.sphereClass_mul (h₁ : G.MemWkpLoc 1 (finrank ℝ E) Ω O₁ μ)
    (h₂ : G.MemWkpLoc 1 (finrank ℝ E) Ω O₂ μ) (ha : 0 ≤ a)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) :
    G.sphereClass a b (O₁ * O₂) μ = G.sphereClass a b O₁ μ * G.sphereClass a b O₂ μ := by
  rcases le_or_gt b a with hba | hab
  · simp only [sphereClass_eq_one_of_le hba, one_mul]
  exact ((h₁.hasSphereClass_sphereClass ha hΩ).mul
    (h₂.hasSphereClass_sphereClass ha hΩ)).sphereClass_eq hab

/-- `ClosedSubgroup.MemWkpLoc.exists_pos_forall_sphereClass_eq_of_lt_add_one` for `a < a'`, `b' < b`
and `p ≤ d`. -/
private theorem MemWkpLoc.exists_pos_forall_sphereClass_eq_of_lt {p : ℝ≥0}
    (hp : (finrank ℝ E : ℝ≥0) < p + 1) (hpd : p ≤ finrank ℝ E)
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a) (haa' : a < a') (hab' : a' < b')
    (hbb' : b' < b) (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) (D : E → _) :
    ∃ ε > 0, ∀ {O' : E → Matrix n n 𝕜} {D'}, G.MemWkpLoc 1 (finrank ℝ E) Ω O' μ →
      TauCeti.HasWeakFDerivOn μ Ω O' D' →
      eLpNorm (O' - O) p (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
      eLpNorm (D' - D) p (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
        G.sphereClass a b O' μ = G.sphereClass a b O μ := by
  have ha' : 0 ≤ a' := ha.trans haa'.le
  have hΩ' : (fun x : E ↦ ‖x‖) ⁻¹' Icc a' b' ⊆ Ω :=
    (preimage_mono (Icc_subset_Ioo haa' hbb')).trans hΩ
  by_contra! hne
  -- Otherwise there are `O' k → O` with other classes; replace them by nearby `C¹` maps `V k`.
  have hεk : ∀ k : ℕ, (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := fun k ↦ by simp
  choose O' D' hO' hD' hOO' hDD' hclass using fun k : ℕ ↦ hne _ (hεk k)
  simp only [← coe_normShell] at hOO' hDD'
  choose c hc happ using fun k ↦
    (hO' k).exists_hasSphereClass_and_approx hp hpd ha' hΩ' (hD' k)
  choose V DV hV hDV hVG hVO hVD hVc using fun k ↦ happ k _ (hεk k)
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.LpAddConst p *
      (((k : ℝ≥0∞) + 1)⁻¹ + ((k : ℝ≥0∞) + 1)⁻¹)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    simpa using ENNReal.Tendsto.const_mul (h.add h) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  obtain ⟨c₀, hOc₀, hev⟩ := exists_hasSphereClass_of_tendsto_eLpNorm (μ := μ) (O := O) (D := D)
    hp ha' (coe_normShell E a' b').superset hV hDV hVG
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun k ↦
      (eLpNorm_sub_le_LpAddConst_mul_add _ _ _ _).trans
        (by gcongr; exacts [(hVO k).le, (hOO' k).le]))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun k ↦
      (eLpNorm_sub_le_LpAddConst_mul_add _ _ _ _).trans
        (by gcongr; exacts [(hVD k).le, (hDD' k).le]))
  obtain ⟨k, hk⟩ := hev.exists
  refine hclass k ?_
  rw [← (hO' k).sphereClass_eq_of_le ha hΩ haa'.le hab' hbb'.le,
    ← h.sphereClass_eq_of_le ha hΩ haa'.le hab' hbb'.le, (hc k).sphereClass_eq hab',
    hOc₀.sphereClass_eq hab', (hVc k).unique hk hab']

/-- **The class is locally constant in the topology of `W^{1,p}` for `p > d - 1`.** In dimension
`d`, let `O ∈ G^{1,d}_loc(Ω)`, where `Ω` contains the annulus `a < ‖x‖ < b`, and let
`a ≤ a' < b' ≤ b`. For every field `D` of linear maps on `E` (in applications, the weak derivative
of `O`) there is `ε > 0` such that every `O' ∈ G^{1,d}_loc(Ω)`, with weak derivative `D'`, for
which `O' - O` and `D' - D` have `Lᵖ` norm less than `ε` on the annulus `a' < ‖x‖ < b'` has the
same class as `O` on `a < ‖x‖ < b`. The case `p = d` is
`ClosedSubgroup.MemWkpLoc.exists_pos_forall_sphereClass_eq`. -/
theorem MemWkpLoc.exists_pos_forall_sphereClass_eq_of_lt_add_one {p : ℝ≥0∞}
    (hp : (finrank ℝ E : ℝ≥0∞) < p + 1)
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a) (haa' : a ≤ a') (hab' : a' < b')
    (hbb' : b' ≤ b) (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) (D : E → _) :
    ∃ ε > 0, ∀ {O' : E → Matrix n n 𝕜} {D'}, G.MemWkpLoc 1 (finrank ℝ E) Ω O' μ →
      TauCeti.HasWeakFDerivOn μ Ω O' D' →
      eLpNorm (O' - O) p (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
      eLpNorm (D' - D) p (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
        G.sphereClass a b O' μ = G.sphereClass a b O μ := by
  obtain ⟨a'', haa'', hab''⟩ := exists_between hab'
  obtain ⟨b'', hab''', hbb''⟩ := exists_between hab''
  -- Shrink the annulus and lower the exponent to `q = min p d`.
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, (q : ℝ≥0∞) = min p (finrank ℝ E) :=
    ⟨_, ENNReal.coe_toNNReal (min_lt_of_right_lt (ENNReal.natCast_lt_top _)).ne⟩
  have hqd : q ≤ finrank ℝ E := by exact_mod_cast hq.trans_le (min_le_right _ _)
  have hdq : (finrank ℝ E : ℝ≥0) < q + 1 := by
    have : (finrank ℝ E : ℝ≥0∞) < q + 1 := by
      rw [hq, ← min_add_add_right]
      exact lt_min hp (ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero)
    exact_mod_cast this
  have hfin : μ ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a'' b'') ≠ ∞ :=
    measure_ne_top_of_subset subset_closure isCompact_closure_preimage_norm_Ioo.measure_ne_top
  have hsub : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a'' b'' ⊆ (fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b' :=
    preimage_mono (Ioo_subset_Ioo haa''.le hbb''.le)
  obtain ⟨C₀, hC₀⟩ := MeasureTheory.exists_eLpNorm_restrict_le_mul_eLpNorm_restrict
    (E := Matrix n n 𝕜) hfin hsub (hq.trans_le (min_le_left _ _))
  -- The matrices carry the topology of the norm, as in the comment at the head of this section.
  obtain ⟨C₁, hC₁⟩ := MeasureTheory.exists_eLpNorm_restrict_le_mul_eLpNorm_restrict
    (E := @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _)
    hfin hsub (hq.trans_le (min_le_left _ _))
  obtain ⟨ε, hε, hεO⟩ := h.exists_pos_forall_sphereClass_eq_of_lt hdq hqd ha
    (haa'.trans_lt haa'') hab''' (hbb''.trans_le hbb') hΩ D
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.coe_ne_top (r := C₀ + C₁)) hε.ne'
  have hbound {C : ℝ≥0} (hC : C ≤ C₀ + C₁) {s : ℝ≥0∞} (hs : s < δ) : C * s < ε := by
    refine lt_of_le_of_lt ?_ hδε
    rw [mul_comm]
    gcongr
  exact ⟨δ, by exact_mod_cast hδ, fun hO' hD' h₀ h₁ ↦ hεO hO' hD'
    ((hC₀ _).trans_lt (hbound le_self_add h₀)) ((hC₁ _).trans_lt (hbound le_add_self h₁))⟩

/-- **The class is locally constant in the critical topology.** Let `O ∈ G^{1,d}_loc(Ω)`, where `Ω`
contains the annulus `a < ‖x‖ < b`, and let `a ≤ a' < b' ≤ b`. For every field `D` of linear maps on
`E` (in applications, the weak derivative of `O`) there is `ε > 0` such that every
`O' ∈ G^{1,d}_loc(Ω)`, with weak derivative `D'`, for which `O' - O` and `D' - D` have `Lᵈ` norm
less than `ε` on the annulus `a' < ‖x‖ < b'` has the same class as `O` on `a < ‖x‖ < b`. -/
theorem MemWkpLoc.exists_pos_forall_sphereClass_eq
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a) (haa' : a ≤ a') (hab' : a' < b')
    (hbb' : b' ≤ b) (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) (D : E → _) :
    ∃ ε > 0, ∀ {O' : E → Matrix n n 𝕜} {D'}, G.MemWkpLoc 1 (finrank ℝ E) Ω O' μ →
      TauCeti.HasWeakFDerivOn μ Ω O' D' →
      eLpNorm (O' - O) (finrank ℝ E) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
      eLpNorm (D' - D) (finrank ℝ E) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
        G.sphereClass a b O' μ = G.sphereClass a b O μ :=
  h.exists_pos_forall_sphereClass_eq_of_lt_add_one
    (ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero) ha haa' hab' hbb' hΩ D

/-- The inclusion `G^{2,d/2}_loc ⊆ G^{1,d}_loc` in dimension `d = 1`, which
`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank` does not cover: weak derivatives are locally
integrable. -/
private theorem MemWkpLoc.memWkpLoc_one_of_finrank_eq_one (hd : finrank ℝ E = 1)
    (h : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ := by
  obtain ⟨D, hD, -⟩ := (h.memW1pLoc one_le_two).exists_hasWeakFDerivOn
  have hD₁ : MemLpLoc (finrank ℝ E) Ω D μ := by
    rw [hd, Nat.cast_one]
    exact (memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2
      hD.locallyIntegrableOn_deriv
  exact memWkpLoc_one_iff.2 ⟨TauCeti.memW1pLoc_iff.2
    ⟨h.memLp_top.memLpLoc.mono_exponent le_top, D, hD, hD₁⟩, h.ae_mem⟩

/-- `ClosedSubgroup.MemWkpLoc.exists_pos_forall_sphereClass_eq_of_two` in dimension `d ≥ 2`. -/
private theorem MemWkpLoc.exists_pos_forall_sphereClass_eq_of_two_le (hd : 2 ≤ finrank ℝ E)
    (h : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (ha : 0 ≤ a) (haa' : a ≤ a') (hab' : a' < b')
    (hbb' : b' ≤ b) (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) {D D₂}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hD₂ : TauCeti.HasWeakFDerivOn μ Ω D D₂) :
    ∃ ε > 0, ∀ {O' : E → Matrix n n 𝕜} {D' D₂'}, G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O' μ →
      TauCeti.HasWeakFDerivOn μ Ω O' D' → TauCeti.HasWeakFDerivOn μ Ω D' D₂' →
      eLpNorm (O' - O) (finrank ℝ E / 2) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
      eLpNorm (D' - D) (finrank ℝ E / 2) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
      eLpNorm (D₂' - D₂) (finrank ℝ E / 2)
        (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
        G.sphereClass a b O' μ = G.sphereClass a b O μ := by
  obtain ⟨a'', haa'', hab''⟩ := exists_between hab'
  obtain ⟨b'', hab''', hbb''⟩ := exists_between hab''
  -- The `W^{2,d/2}` norm on `a' < ‖x‖ < b'` controls the `W^{1,d}` norm on `a'' < ‖x‖ < b''`.
  have hle {O : E → Matrix n n 𝕜} (hO : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) :
      G.MemWkpLoc 1 (finrank ℝ E) Ω O μ :=
    ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two hd hO
  obtain ⟨ε, hε, hεO⟩ := (hle h).exists_pos_forall_sphereClass_eq ha
    (haa'.trans haa''.le) hab''' (hbb''.le.trans hbb') hΩ D
  have hsub : (normShell E a' b' : Set E) ⊆ Ω :=
    (SetLike.coe_subset_coe.2 (normShell_mono haa' hbb')).trans
      ((coe_normShell E a b).subset.trans hΩ)
  have hcpt : IsCompact (closure (normShell E a'' b'' : Set E)) := isCompact_closure_normShell
  have hcl : closure (normShell E a'' b'' : Set E) ⊆ normShell E a' b' :=
    closure_normShell_subset_normShell haa'' hbb''
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_finrank_le_mul_eLpNorm_add_eLpNorm (μ := μ)
    (F := Matrix n n 𝕜) hd hcpt hcl
  -- The matrices carry the topology of the norm, as in the comment at the head of this section.
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_eLpNorm_finrank_le_mul_eLpNorm_add_eLpNorm (μ := μ)
    (F := @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n 𝕜)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _) hd hcpt hcl
  simp only [coe_normShell] at hC₀ hC₁
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.coe_ne_top (r := (C₀ + C₁) * 2)) hε.ne'
  have hbound {C : ℝ≥0} (hC : C ≤ C₀ + C₁) {s t : ℝ≥0∞} (hs : s < δ) (ht : t < δ) :
      C * (s + t) < ε := by
    refine lt_of_le_of_lt ?_ hδε
    calc (C : ℝ≥0∞) * (s + t) ≤ (C₀ + C₁ : ℝ≥0) * (δ + δ) := by gcongr
      _ = δ * ((C₀ + C₁) * 2 : ℝ≥0) := by push_cast; ring
  refine ⟨δ, by exact_mod_cast hδ, fun {O' D' D₂'} hO' hD' hD₂' h₀ h₁ h₂ ↦ ?_⟩
  exact hεO (hle hO') hD'
    ((hC₀ ((hD'.sub hD).mono hsub)).trans_lt (hbound le_self_add h₀ h₁))
    ((hC₁ ((hD₂'.sub hD₂).mono hsub)).trans_lt (hbound le_add_self h₁ h₂))

/-- **The class is locally constant in the topology of `W^{2,d/2}`.** In dimension `d`, let
`O ∈ G^{2,d/2}_loc(Ω)` have first and second weak derivatives `D` and `D₂`, where `Ω` contains the
annulus `a < ‖x‖ < b`, and let `a ≤ a' < b' ≤ b`. There is `ε > 0` such that every
`O' ∈ G^{2,d/2}_loc(Ω)`, with weak derivatives `D'` and `D₂'`, for which `O' - O`, `D' - D` and
`D₂' - D₂` have `L^{d/2}` norm less than `ε` on the annulus `a' < ‖x‖ < b'` has the same
class as `O` on `a < ‖x‖ < b`. -/
theorem MemWkpLoc.exists_pos_forall_sphereClass_eq_of_two
    (h : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (ha : 0 ≤ a) (haa' : a ≤ a') (hab' : a' < b')
    (hbb' : b' ≤ b) (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) {D D₂}
    (hD : TauCeti.HasWeakFDerivOn μ Ω O D) (hD₂ : TauCeti.HasWeakFDerivOn μ Ω D D₂) :
    ∃ ε > 0, ∀ {O' : E → Matrix n n 𝕜} {D' D₂'}, G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O' μ →
      TauCeti.HasWeakFDerivOn μ Ω O' D' → TauCeti.HasWeakFDerivOn μ Ω D' D₂' →
      eLpNorm (O' - O) (finrank ℝ E / 2) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
      eLpNorm (D' - D) (finrank ℝ E / 2) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
      eLpNorm (D₂' - D₂) (finrank ℝ E / 2)
        (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a' b')) < ε →
        G.sphereClass a b O' μ = G.sphereClass a b O μ := by
  rcases le_or_gt 2 (finrank ℝ E) with hd | hd
  · exact h.exists_pos_forall_sphereClass_eq_of_two_le hd ha haa' hab' hbb' hΩ hD hD₂
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨1, one_pos, fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
  -- In dimension one, `d/2 > d - 1`, and the norms of `O' - O` and `D' - D` suffice.
  have hd1 : finrank ℝ E = 1 := le_antisymm (by omega) finrank_pos
  have hp : (finrank ℝ E : ℝ≥0∞) < finrank ℝ E / 2 + 1 := by
    rw [hd1, Nat.cast_one, add_comm]
    exact ENNReal.lt_add_right ENNReal.one_ne_top (by simp)
  obtain ⟨ε, hε, hεO⟩ := (h.memWkpLoc_one_of_finrank_eq_one hd1)
    |>.exists_pos_forall_sphereClass_eq_of_lt_add_one hp ha haa' hab' hbb' hΩ D
  exact ⟨ε, hε, fun hO' hD' _ h₀ h₁ _ ↦
    hεO (hO'.memWkpLoc_one_of_finrank_eq_one hd1) hD' h₀ h₁⟩

/-- **The class is eventually constant along critical convergence.** For `1 ≤ k ≤ d` in dimension
`d`, let `O' i → O` in `W^{k,d/k}_loc(Ω)`, with `O` and eventually the `O' i` in `G^{k,d/k}_loc(Ω)`,
where `Ω` contains the annulus `a < ‖x‖ < b`. Then eventually the class of `O' i` on the annulus is
that of `O`. -/
theorem MemWkpLoc.eventually_sphereClass_eq_of_tendstoWkpLoc {k : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ finrank ℝ E) {ι : Type*} {l : Filter ι} {O' : ι → E → Matrix n n 𝕜}
    (hO' : ∀ᶠ i in l, G.MemWkpLoc k (finrank ℝ E / k) Ω (O' i) μ)
    (h : G.MemWkpLoc k (finrank ℝ E / k) Ω O μ)
    (hlim : TendstoWkpLoc k (finrank ℝ E / k) Ω O' O l μ) (ha : 0 ≤ a)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω) :
    ∀ᶠ i in l, G.sphereClass a b (O' i) μ = G.sphereClass a b O μ := by
  rcases le_or_gt b a with hba | hab
  · simp only [sphereClass_eq_one_of_le hba, Filter.eventually_true]
  -- The critical embedding reduces to `k = 1`.
  have hO'₁ := hO'.mono fun _ hi ↦ hi.memWkpLoc_one_finrank hk hkd
  have h₁ := h.memWkpLoc_one_finrank hk hkd
  have hlim₁ : TendstoWkpLoc (0 + 1) (finrank ℝ E) Ω O' O l μ := by
    simpa only [Nat.cast_one, div_one] using tendstoWkpLoc_critical_of_le le_rfl hk hkd hO' h hlim
  obtain ⟨D, hD, -⟩ := (h₁.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  have hex (i : ι) : ∃ D', G.MemWkpLoc 1 (finrank ℝ E) Ω (O' i) μ →
      TauCeti.HasWeakFDerivOn μ Ω (O' i) D' := by
    by_cases hi : G.MemWkpLoc 1 (finrank ℝ E) Ω (O' i) μ
    · obtain ⟨D', hD', -⟩ := (hi.memW1pLoc le_rfl).exists_hasWeakFDerivOn
      exact ⟨D', fun _ ↦ hD'⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose D' hD' using hex
  obtain ⟨a', haa', hab'⟩ := exists_between hab
  obtain ⟨b', hab'', hbb'⟩ := exists_between hab'
  obtain ⟨ε, hε, hεO⟩ := h₁.exists_pos_forall_sphereClass_eq ha haa'.le hab'' hbb'.le hΩ D
  have hcl : closure (normShell E a' b' : Set E) ⊆ Ω :=
    (closure_normShell_subset_normShell haa' hbb').trans ((coe_normShell E a b).subset.trans hΩ)
  have h0 := (hlim₁.tendstoWkp isCompact_closure_normShell hcl).tendsto_eLpNorm
  have h1 := ((hlim₁.of_hasWeakFDerivOn (hO'₁.mono hD') hD).tendstoWkp
    isCompact_closure_normShell hcl).tendsto_eLpNorm
  rw [coe_normShell] at h0 h1
  filter_upwards [hO'₁, h0.eventually_lt_const hε, h1.eventually_lt_const hε] with i hi hi₀ hi₁
  exact hεO hi (hD' i hi) hi₀ hi₁

/-- **A critical gauge transformation on the whole ball has the class of a constant map.** If
`O ∈ G^{1,d}_loc(Ω)` and the open set `Ω` contains the ball `‖x‖ < b`, then the class of `O` on
every annulus `a < ‖x‖ < b`, `0 ≤ a`, is in the image of `π₀(G) → [S, G]`. Since `G` may be
disconnected, the constant need not be homotopic to `1`. -/
theorem MemWkpLoc.exists_sphereClass_eq_mk_const
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a) (hΩ : ball (0 : E) b ⊆ Ω) :
    ∃ g : G, G.sphereClass a b O μ = HomotopyClassGroup.mk _ G (ContinuousMap.const _ g) := by
  rcases le_or_gt b a with hba | hab
  · exact ⟨1, (sphereClass_eq_one_of_le hba).trans (map_one _).symm⟩
  rcases subsingleton_or_nontrivial E with _ | _
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨b', hab', hb'⟩ := exists_between hab
  have hb0 : 0 < b' := ha.trans_lt hab'
  obtain ⟨D, hD, -⟩ := (h.memW1pLoc le_rfl).exists_hasWeakFDerivOn
  obtain ⟨V, DV, hV, hDV, hVG, hVO, hVD⟩ := h.exists_seq_contDiffOn_tendsto le_rfl
    (ENNReal.natCast_ne_top _) hD (U := ⟨ball 0 b', isOpen_ball⟩)
    ((isCompact_closedBall (0 : E) b').of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans ((closedBall_subset_ball hb').trans hΩ))
  have hV1 : ∀ j, ContDiffOn ℝ 1 (V j) (ball 0 b') := fun j ↦ (hV j).of_le (by simp)
  obtain ⟨c, hOc, hVc⟩ := exists_hasSphereClass_of_tendsto_eLpNorm
    (p := finrank ℝ E) (lt_add_one _) ha (fun x hx ↦ mem_ball_zero_iff.2 hx.2) hV1 hDV hVG
    (by simpa using hVO) (by simpa using hVD)
  obtain ⟨j, hj⟩ := hVc.exists
  obtain ⟨g, hg, hgV⟩ := hVG j 0 (mem_ball_self hb0)
  refine ⟨⟨g, hg⟩, ?_⟩
  rw [← h.sphereClass_eq_of_le ha (fun x hx ↦ hΩ (mem_ball_zero_iff.2 hx.2)) le_rfl hab' hb'.le,
    hOc.sphereClass_eq hab']
  exact hj.unique ((hasSphereClass_const_of_continuousOn_ball (hV1 j).continuousOn (hVG j)
    (g₀ := ⟨g, hg⟩) hgV).mono ha le_rfl) hab'

end Critical

end ClosedSubgroup

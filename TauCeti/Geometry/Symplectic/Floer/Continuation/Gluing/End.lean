/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The end of the moduli space of continuation cylinders at a once-broken cylinder

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `(J, 0, H)` be smooth homotopy
data from `(H₋, J₋)` to `(H₊, J₊)`, cylindrical near the ends. A continuation cylinder broken once
at its negative end consists of a nonstationary connecting trajectory `u` of `(H₋, J₋)` from `x₀` to
`x` and a continuation cylinder `v` of the homotopy from the orbit `x` of `H₋` to the orbit `x₁` of
`H₊`. When `(u, v)` is regular and rigid, that is, when the linearized operator `D_u` is onto with a
one-dimensional kernel and `D_v` is bijective, gluing corrects the pre-glued maps
`w_R = TauCeti.Floer.preglue x u v R` by small sections `ξ_R` in `W^{1,q}(ℝ × S¹, V)`. They are the
only small sections that satisfy one scalar constraint and make `(w_R + ξ_R)(s + R, t)` a
continuation cylinder from `x₀` to `x₁`.

This file proves that, given sections `ξ_R` with this property, the broken cylinder is the limit of
exactly one end of the moduli space `TauCeti.SymplecticForm.connectingCylinderSpace` of continuation
cylinders from `x₀` to `x₁`
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_connectingCylinderSpace`):

* the glued cylinders `G_R = (w_R + ξ_R)(s + R, t)`, for `R > R₁`, form an *open embedding* of the
  ray `(R₁, ∞)` into the moduli space;
* as `R → ∞` the `G_R` converge to `v` and their translates by `-2 R` to `u`, and the `G_R` leave
  every compact set of the moduli space;
* every continuation cylinder `w` from `x₀` to `x₁` near the broken one, in the sense that `w` is
  close to `v` and its translate by `-2 R` to `u` for some large `R`, is one of the `G_R`.

The existence and uniqueness of the `ξ_R` is a hypothesis here. The regularity and the index of `u`
and `v` enter only through it.

The third property is the surjectivity of gluing, from
`TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.Surjectivity`. The glued cylinders are
different for large `R` since `u` crosses the hyperplane of the constraint only once near the given
point. They depend continuously on `R` since limits of glued cylinders with bounded `R` are
continuation cylinders with the same ends, nondegenerate orbits being isolated, and are then glued
ones by the third property.

This is a gluing theorem behind the chain map equation `∂₋ Φ = Φ ∂₊` for the continuation map `Φ`.
By `TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_eq_iff` the equation says that the
numbers of once-broken continuation cylinders between orbits whose degrees differ by one are even;
these broken cylinders are to be the ends of a one-dimensional moduli space. Cylinders broken at
their positive end, and the statement that there are no other ends, are not treated here.

In contrast to `TauCeti.Geometry.Symplectic.Floer.Gluing.End` for connecting trajectories, the
moduli space is not divided by translations, and only `D_u` has a kernel. So a single scalar
constraint, on the side of `u`, fixes the glued cylinder for each `R`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing and on continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11, on the
  invariance of Floer homology.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

section Close

variable {V : Type*} [NormedAddCommGroup V] {u v : C(ℝ × ℝ, V)}
  {g : ℝ → C(ℝ × ℝ, V)}

/-- Translating by `-2 R` and then by `R` is translating by `-R`. -/
private theorem sub_two_mul_add (z : ℝ × ℝ) (R : ℝ) :
    z - (2 * R, 0) + (R, 0) = z - (R, 0) := by
  ext
  · simp
    ring
  · simp

/-- **Glued cylinders are uniformly close to the pieces.** If `ξ_R → 0`, the glued map
`(w_R + ξ_R)(s + R, t)` is uniformly close to `v` for `s ≥ 1 - R`, and its translate by `-2 R` to
`u` for `s ≤ R - 1`. -/
private theorem eventually_forall_norm_glued_sub_le [NormedSpace ℝ V] [CompleteSpace V] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {x : ℝ → V} {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0))
    (hg : ∀ R z, g R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, (∀ z : ℝ × ℝ, z.1 ≤ R - 1 → ‖g R (z - (2 * R, 0)) - u z‖ ≤ δ) ∧
      ∀ z : ℝ × ℝ, 1 - R ≤ z.1 → ‖g R z - v z‖ ≤ δ := by
  have h := (((continuousValue (V := V) q).continuous.tendsto 0).comp hξ).norm
  simp only [comp_apply, map_zero, norm_zero] at h
  filter_upwards [h.eventually_le_const hδ] with R hR
  have hR' (z : ℝ × ℝ) : ‖continuousValue q (ξ R) z‖ ≤ δ :=
    ((continuousValue q (ξ R)).norm_coe_le_norm z).trans hR
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hg, sub_two_mul_add, preglue_of_le_neg_one (by simp only [Prod.fst_sub]; linarith),
      sub_add_cancel, add_sub_cancel_left]
    exact hR' _
  · rw [hg, preglue_of_one_le (by simp only [Prod.fst_add]; linarith), add_sub_cancel_right,
      add_sub_cancel_left]
    exact hR' _

/-- **Glued cylinders satisfy the constraint of `u`**: near `zu` the translate of a glued cylinder
is `u` plus a correction on which `lu` vanishes. -/
private theorem eventually_apply_glued_eq [NormedSpace ℝ V] [CompleteSpace V] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {x : ℝ → V} {ξ : ℝ → CylinderSobolev.W1p V q}
    (hg : ∀ R z, g R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)))
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ}
    (hξ : ∀ᶠ R in atTop, lu (continuousValue q (ξ R) (zu - (R, 0))) = 0) :
    ∀ᶠ R in atTop, lu (g R (zu - (2 * R, 0))) = lu (u zu) := by
  filter_upwards [hξ, eventually_ge_atTop (zu.1 + 1)] with R hR hR'
  rw [hg, sub_two_mul_add, preglue_of_le_neg_one (by simp only [Prod.fst_sub]; linarith),
    sub_add_cancel, map_add, hR, add_zero]

/-- Translation by `-2R` in the `s` direction, evaluated at a point. -/
private theorem translationFlow_neg_two_mul_apply (R : ℝ) (w : C(ℝ × ℝ, V)) (z : ℝ × ℝ) :
    translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w z = w (z - (2 * R, 0)) := by
  rw [translationFlow_apply]
  congr 1
  ext <;> simp [sub_eq_add_neg]

/-- **Glued cylinders break at the end.** If `ξ_R → 0`, the glued maps `(w_R + ξ_R)(s + R, t)`
converge to `v` in the compact-open topology, and their translates by `-2 R` to `u`. -/
private theorem tendsto_glued [NormedSpace ℝ V] [CompleteSpace V] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {x : ℝ → V} {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0))
    (hg : ∀ R z, g R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0))) :
    Tendsto (fun R ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (g R)) atTop (𝓝 u) ∧
      Tendsto g atTop (𝓝 v) := by
  simp only [ContinuousMap.tendsto_iff_tendstoLocallyUniformly, translationFlow_neg_two_mul_apply,
    hg, sub_two_mul_add]
  exact ⟨tendstoLocallyUniformly_preglue_add_continuousValue_sub hξ,
    tendstoLocallyUniformly_preglue_add_continuousValue_add hξ⟩

end Close

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R₀ : ℝ} {B : Set V}
  {u₀ : ℝ × ℝ → V} {u v : C(ℝ × ℝ, V)} {x₀ x x₁ : ℝ → V} {Mm Mp : ℝ≥0}

variable
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R₀ u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t)
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t)
  (hu : ω.IsConnectingTrajectory Hm Jm B x₀ x u)
  (hv : ⇑v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x₁)

include hcyl hH hHper hJ hJper hB hJt hndm hndp hx₀ hx hx₁ hu hv in
/-- **Continuation cylinders near a broken one are glued ones**, in the form of neighbourhoods. A
continuation cylinder `w` close to `v`, whose translate by `-2 R` is close to `u`, is the glued
cylinder with parameter `R` if it satisfies the constraint for `R`, and in any case the glued
cylinder with a parameter at distance at most one from `R`. -/
private theorem exists_nhds_forall_eq_glued {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r)
    {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : CylinderSobolev.W1p V q,
      lu (continuousValue q η (zu - (R, 0))) = 0 → ‖η‖ ≤ r →
        (fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ → η = ξ R)
    {g : ℝ → C(ℝ × ℝ, V)}
    (hg : ∀ R z, g R z = preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0))) :
    ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ, ∀ w ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁,
      ∀ R ≥ ρ, translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w ∈ U → w ∈ W →
        (lu (w (zu - (2 * R, 0))) = lu (u zu) → w = g R) ∧ ∃ R', |R' - R| ≤ 1 ∧ w = g R' := by
  -- Pairs of a cylinder and a parameter, filtered by the convergence to the broken cylinder.
  let l : Filter (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁ × ℝ) :=
    comap (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * p.2)) p.1.val) (𝓝 u) ⊓
      comap (fun p ↦ p.1.val) (𝓝 v) ⊓ comap Prod.snd atTop
  have hR : Tendsto Prod.snd l atTop := tendsto_comap.mono_left inf_le_right
  have hwu : TendstoLocallyUniformly (fun p z ↦ p.1.val (z - (2 * p.2, 0))) u l := by
    simpa only [translationFlow_neg_two_mul_apply] using
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
        (tendsto_comap.mono_left (inf_le_left.trans inf_le_left) : Tendsto (fun p ↦
          translationFlow ((1, 0) : ℝ × ℝ) (-(2 * p.2)) p.1.val) l (𝓝 u))
  have hwv : TendstoLocallyUniformly
      (fun (p : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁ × ℝ) ↦ ⇑p.1.val) v l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (tendsto_comap.mono_left (inf_le_left.trans inf_le_right))
  have hmem (p : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁ × ℝ) :=
    mem_connectingCylinderSpace.1 p.1.property
  -- Where the constraint holds for the parameter itself, the cylinder is the glued one.
  have h₁ : ∀ᶠ p in l, lu (p.1.val (zu - (2 * p.2, 0))) = lu (u zu) → p.1.val = g p.2 :=
    eventually_inf_principal.1 <|
      (eventually_eq_preglue_add_continuousValue_of_mem_connectingCylinderSet hcyl hH hHper hJ hJper
        hB hJt hLm hLp hndm hndp hx₀ hx hx₁ hu hv hmem (l := l ⊓ 𝓟 {p | _})
        (hR.mono_left inf_le_left)
        (fun U hU z ↦ (hwu U hU z).imp fun _ h ↦ ⟨h.1, h.2.filter_mono inf_le_left⟩)
        (fun U hU z ↦ (hwv U hU z).imp fun _ h ↦ ⟨h.1, h.2.filter_mono inf_le_left⟩) hq hqt
        (mem_inf_of_right (mem_principal_self _)) hr hξ).mono
          fun p hp ↦ ContinuousMap.ext fun z ↦ (hp z).trans (hg _ z).symm
  -- In general a small change of the parameter makes the constraint hold.
  obtain ⟨s, hs, h₂⟩ :=
    exists_tendsto_zero_eventually_eq_preglue_sub_of_mem_connectingCylinderSet
      hcyl hH hHper hJ hJper hB hJt hLm hLp hndm hndp hx₀ hx hx₁ hu hv hmem hR hwu hwv hq hqt hlu hr
      hξ
  -- Read off the neighbourhoods and the threshold from a basis of the filter.
  obtain ⟨⟨⟨U, W⟩, ρ⟩, ⟨⟨hU, hW⟩, -⟩, hρ⟩ := ((((𝓝 u).basis_sets.comap _).inf
    ((𝓝 v).basis_sets.comap _)).inf (atTop_basis.comap Prod.snd)).eventually_iff.1
      (h₁.and (h₂.and (Metric.tendsto_nhds.1 hs 1 one_pos)))
  refine ⟨U, hU, W, hW, ρ, fun w hw R hRρ hwU hwW ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := @hρ (⟨w, hw⟩, R) ⟨⟨hwU, hwW⟩, hRρ⟩
  exact ⟨h₁, _, by simpa only [Real.dist_eq, sub_zero, sub_sub_cancel_left, abs_neg] using h₃.le,
    ContinuousMap.ext fun z ↦ (h₂ z).trans (hg _ z).symm⟩

/-- If the glued cylinders with parameters `R n < R' n` agree and `R n → ∞`, then `R' n - R n → 0`:
both translates to the left are uniformly close to `u` on half-cylinders, and `u` is not invariant
under any translation since its ends differ. -/
private theorem tendsto_sub_of_glued_eq (h₀ : x₀ ≠ x) (hu : ω.IsConnectingTrajectory Hm Jm B x₀ x u)
    {g : ℝ → C(ℝ × ℝ, V)}
    (hg : ∀ δ > 0, ∀ᶠ R in atTop,
      (∀ z : ℝ × ℝ, z.1 ≤ R - 1 → ‖g R (z - (2 * R, 0)) - u z‖ ≤ δ) ∧
        ∀ z : ℝ × ℝ, 1 - R ≤ z.1 → ‖g R z - v z‖ ≤ δ)
    (hgu : Tendsto (fun R ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (g R)) atTop (𝓝 u))
    {R R' : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRR' : ∀ n, R n < R' n)
    (h : ∀ n, g (R n) = g (R' n)) : Tendsto (fun n ↦ R' n - R n) atTop (𝓝 0) := by
  have hR' : Tendsto R' atTop atTop := tendsto_atTop_mono (fun n ↦ (hRR' n).le) hR
  have hz (n : ℕ) (z : ℝ × ℝ) :
      z + (-(2 * (R' n - R n)), 0) - (2 * R n, 0) = z - (2 * R' n, 0) := by
    ext
    · simp
      ring
    · simp
  have he : Tendsto (fun n ↦ -(2 * (R' n - R n))) atTop (𝓝 0) := by
    refine hu.tendsto_zero_of_tendsto_comp_add h₀ fun z ↦ ?_
    have hpt : Tendsto (fun n ↦ g (R' n) (z - (2 * R' n, 0))) atTop (𝓝 (u z)) := by
      simpa only [comp_def, translationFlow_neg_two_mul_apply] using
        (((continuous_eval_const (F := C(ℝ × ℝ, V)) z).tendsto u).comp hgu).comp
          hR'
    refine hpt.congr_dist (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    filter_upwards [hR.eventually (hg (ε / 2) (by positivity)),
      hR.eventually_ge_atTop (z.1 + 1)] with n hn hn'
    have h' := hn.1 (z + (-(2 * (R' n - R n)), 0)) (by
      simp only [Prod.fst_add]
      linarith [hRR' n])
    rw [hz, h] at h'
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact h'.trans_lt (half_lt_self hε)
  simpa using he.div_const (-2)

include hcyl hH hHper hJ hB hJt hx₀ hx₁ hu in
/-- **Glued cylinders with different long necks are different.** If two sequences of parameters gave
the same cylinders, their difference would tend to zero, and `u` would cross the hyperplane of the
constraint twice near `zu`, against `lu (∂s u zu) ≠ 0`. -/
private theorem exists_injOn_glued (hv : ContDiff ℝ 1 v) (h₀ : x₀ ≠ x) {g : ℝ → C(ℝ × ℝ, V)}
    (hgM : ∀ᶠ R in atTop, g R ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁)
    (hg : ∀ δ > 0, ∀ᶠ R in atTop,
      (∀ z : ℝ × ℝ, z.1 ≤ R - 1 → ‖g R (z - (2 * R, 0)) - u z‖ ≤ δ) ∧
        ∀ z : ℝ × ℝ, 1 - R ≤ z.1 → ‖g R z - v z‖ ≤ δ)
    (hgu : Tendsto (fun R ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (g R)) atTop (𝓝 u))
    (hgv : Tendsto g atTop (𝓝 v))
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    (hc : ∀ᶠ R in atTop, lu (g R (zu - (2 * R, 0))) = lu (u zu)) :
    ∃ ρ, InjOn g (Ioi ρ) := by
  by_contra! hcon
  -- Otherwise there are `R n < R' n` tending to infinity with the same glued cylinder.
  have hex (n : ℕ) : ∃ R R' : ℝ, n < R ∧ R < R' ∧ g R = g R' := by
    obtain ⟨R, hR, R', hR', h, hne⟩ :
        ∃ R ∈ Ioi (n : ℝ), ∃ R' ∈ Ioi (n : ℝ), g R = g R' ∧ R ≠ R' := by
      simpa [InjOn] using hcon n
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨R, R', hR, h', h⟩
    · exact ⟨R', R, hR', h', h.symm⟩
  choose R R' hR hRR' h using hex
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hR n).le) tendsto_natCast_atTop_atTop
  have hRt' : Tendsto R' atTop atTop := tendsto_atTop_mono (fun n ↦ (hRR' n).le) hRt
  have hpt (z : ℝ × ℝ) : Tendsto (fun n ↦ g (R' n) (z - (2 * R' n, 0))) atTop (𝓝 (u z)) := by
    simpa only [comp_def, translationFlow_neg_two_mul_apply] using
      (((continuous_eval_const (F := C(ℝ × ℝ, V)) z).tendsto u).comp hgu).comp hRt'
  have he := tendsto_sub_of_glued_eq h₀ hu hg hgu hRt hRR' h
  -- The derivatives converge too, so the constraint cannot hold twice near `zu`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hRt'.eventually hgM)
  have hshift := tendsto_add_atTop_nat N
  have hd := (tendstoLocallyUniformly_fderiv_of_mem_connectingCylinderSet hcyl hH hHper hJ hB hJt
    hx₀ hx₁ (hu.contDiff_nat 1) hv (l := atTop) (w := fun n ↦ g (R' (n + N)))
    (R := fun n ↦ R' (n + N))
    (fun n ↦ mem_connectingCylinderSpace.1 (hN _ (Nat.le_add_left N n))) (hRt'.comp hshift)
    (fun z ↦ (hpt z).comp hshift) fun z ↦
      (((continuous_eval_const (F := C(ℝ × ℝ, V)) z).tendsto v).comp hgv).comp (hRt'.comp hshift)).1
  have hd' (n : ℕ) (z : ℝ × ℝ) :
      fderiv ℝ (fun z ↦ g (R' (n + N)) (z - (2 * R' (n + N), 0))) z =
        fderiv ℝ (g (R' (n + N))) (z - (2 * R' (n + N), 0)) := fderiv_comp_sub _
  simp only [← hd'] at hd
  have hzero := hd.eventually_eq_zero_of_apply_add_smul_eq
    (((hu.contDiff_nat 1).continuous_fderiv one_ne_zero).continuousAt) hlu
    (a := fun n ↦ 2 * (R' (n + N) - R (n + N))) (by simpa using (he.comp hshift).const_mul 2) (by
      filter_upwards [hshift.eventually (hRt.eventually hc), hshift.eventually (hRt'.eventually hc)]
        with n hn hn'
      rw [hn', ← hn, h]
      congr 2
      ext
      · simp
        ring
      · simp)
  obtain ⟨n, hn⟩ := hzero.exists
  linarith [hRR' (n + N)]

include hcyl hH hHper hJ hJper hB hJt hndm hndp hx₀ hx₁ hu hv in
/-- **Limits of glued cylinders with bounded necks have the right ends.** The glued cylinders are
uniformly close to `u` and `v` near the ends, so the limit orbits are close to `x₀` and `x₁`, and
these are isolated since they are nondegenerate. -/
private theorem exists_forall_mem_connectingCylinderSet_of_tendsto_glued
    {g : ℝ → C(ℝ × ℝ, V)}
    (hg : ∀ δ > 0, ∀ᶠ R in atTop,
      (∀ z : ℝ × ℝ, z.1 ≤ R - 1 → ‖g R (z - (2 * R, 0)) - u z‖ ≤ δ) ∧
        ∀ z : ℝ × ℝ, 1 - R ≤ z.1 → ‖g R z - v z‖ ≤ δ) :
    ∃ ρ, ∀ R : ℕ → ℝ, (∀ n, ρ < R n) → ∀ a, Tendsto R atTop (𝓝 a) → ∀ E,
      ∀ f ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
        (∀ z, Tendsto (fun n ↦ g (R n) z) atTop (𝓝 (f z))) →
          f ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ := by
  obtain ⟨⟨Ev, hvE⟩, -, hvp⟩ := mem_connectingCylinderSet.1 hv
  have hx₁B := mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hvE hvp.tendsto_at
  have hx₁per := periodic_of_tendsto_of_mem_floerCylinderSet hvE hvp.tendsto_at
  -- The ends are nondegenerate, hence isolated among the one-periodic orbits.
  obtain ⟨ε₀, hε₀, h₀⟩ := ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hLm hx₀
    (hndm x₀ hu.left_periodic hx₀ (hu.left_mem hB.isClosed))
  obtain ⟨ε₁, hε₁, h₁⟩ := ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hLp hx₁
    (hndp x₁ hx₁per hx₁ hx₁B)
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 (hg (min ε₀ ε₁ / 3) (by positivity))
  refine ⟨ρ, fun R hR a ha E f hf hlim ↦ mem_connectingCylinderSet.2 ⟨⟨E, hf⟩, ?_, ?_⟩⟩
  · obtain ⟨y, hyper, hy, -, hfy⟩ := exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hJper hB hJt hLm hndm hf
    suffices y = x₀ from this ▸ hfy
    refine h₀ y hyper hy (lt_of_le_of_lt ?_ (show 2 * (min ε₀ ε₁ / 3) < ε₀ by
      linarith [min_le_left ε₀ ε₁, lt_min hε₀ hε₁]))
    refine le_of_tendsto ((hfy.tendsto_at 0).dist tendsto_const_nhds) ?_
    obtain ⟨S, hS⟩ := eventually_atBot.1 (Metric.tendstoUniformly_iff.1 hu.tendstoUniformly_atBot
      (min ε₀ ε₁ / 3) (by positivity))
    filter_upwards [eventually_le_atBot (S - 2 * (a + 1)), eventually_le_atBot (-(a + 1) - 1)]
      with s hs hs'
    refine le_of_tendsto ((hlim (s, 0)).dist tendsto_const_nhds) ?_
    filter_upwards [ha.eventually_lt_const (lt_add_one a)] with n hn
    have h₁ := (hρ (R n) (hR n).le).1 (s + 2 * R n, 0) (by simp only; linarith)
    have h₂ := hS (s + 2 * R n) (by linarith) 0
    simp only [Prod.mk_sub_mk, add_sub_cancel_right, sub_zero] at h₁
    rw [← dist_eq_norm] at h₁
    rw [dist_comm] at h₂
    linarith [dist_triangle (g (R n) (s, 0)) (u (s + 2 * R n, 0)) (x₀ 0)]
  · obtain ⟨y, hyper, hy, -, hfy⟩ := exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hJper hB hJt hLp hndp hf
    suffices y = x₁ from this ▸ hfy
    refine h₁ y hyper hy (lt_of_le_of_lt ?_ (show 2 * (min ε₀ ε₁ / 3) < ε₁ by
      linarith [min_le_right ε₀ ε₁, lt_min hε₀ hε₁]))
    refine le_of_tendsto ((hfy.tendsto_at 0).dist tendsto_const_nhds) ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hvp (min ε₀ ε₁ / 3) (by positivity),
      eventually_ge_atTop (1 - (a - 1))] with s hs hs'
    refine le_of_tendsto ((hlim (s, 0)).dist tendsto_const_nhds) ?_
    filter_upwards [ha.eventually_const_lt (sub_one_lt a)] with n hn
    have h₁ := (hρ (R n) (hR n).le).2 (s, 0) (by simp only; linarith)
    have h₂ := hs 0
    rw [← dist_eq_norm] at h₁
    rw [dist_comm] at h₂
    linarith [dist_triangle (g (R n) (s, 0)) (v (s, 0)) (x₁ 0)]

include hcyl hH hHper hJ hJper hB hJt hndm hndp hx₀ hx₁ hu hv in
/-- **The glued cylinders depend continuously on the neck.** By compactness, glued cylinders whose
parameters tend to `a` subconverge to a cylinder from `x₀` to `x₁`. It is near the broken one and
satisfies the constraint for `a`, so it is the glued cylinder with parameter `a`. -/
private theorem exists_continuousOn_glued {g : ℝ → C(ℝ × ℝ, V)}
    (hgM : ∀ᶠ R in atTop, g R ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁)
    (hg : ∀ δ > 0, ∀ᶠ R in atTop,
      (∀ z : ℝ × ℝ, z.1 ≤ R - 1 → ‖g R (z - (2 * R, 0)) - u z‖ ≤ δ) ∧
        ∀ z : ℝ × ℝ, 1 - R ≤ z.1 → ‖g R z - v z‖ ≤ δ)
    (hgu : Tendsto (fun R ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (g R)) atTop (𝓝 u))
    (hgv : Tendsto g atTop (𝓝 v))
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ}
    (hc : ∀ᶠ R in atTop, lu (g R (zu - (2 * R, 0))) = lu (u zu))
    (hnear : ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
      ∀ w ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁, ∀ R ≥ ρ,
        translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w ∈ U → w ∈ W →
          lu (w (zu - (2 * R, 0))) = lu (u zu) → w = g R) :
    ∃ ρ, ContinuousOn g (Ioi ρ) := by
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB hJt hx₀
    hx₁
  obtain ⟨ρ₁, hρ₁⟩ := exists_forall_mem_connectingCylinderSet_of_tendsto_glued hcyl hH hHper hJ
    hJper hB hJt hLm hLp hndm hndp hx₀ hx₁ hu hv hg
  obtain ⟨U, hU, W, hW, ρ₂, hρ₂⟩ := hnear
  -- Closed neighbourhoods contain the limits of the glued cylinders.
  obtain ⟨U', hU', hU'c, hU'U⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨W', hW', hW'c, hW'W⟩ := exists_mem_nhds_isClosed_subset hW
  obtain ⟨ρ₃, hρ₃⟩ := eventually_atTop.1
    (((hgM.and hc).and (hgu.eventually hU')).and (hgv.eventually hW'))
  refine ⟨max ρ₁ (max ρ₂ ρ₃), fun a ha ↦ tendsto_of_seq_tendsto fun R hR ↦ ?_⟩
  obtain ⟨hRa, hRmem⟩ := tendsto_nhdsWithin_iff.1 hR
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hRmem)
  let R' (n : ℕ) : ℝ := R (ns (n + N))
  have hR'a : Tendsto R' atTop (𝓝 a) := hRa.comp (hns.comp (tendsto_add_atTop_nat N))
  have hR'ρ (n : ℕ) : max ρ₁ (max ρ₂ ρ₃) < R' n := hN _ (Nat.le_add_left N n)
  have hR'₃ (n : ℕ) := hρ₃ (R' n)
    (((le_max_right _ _).trans (le_max_right _ _)).trans (hR'ρ n).le)
  -- A subsequence converges to a cylinder with the right ends, which is the glued one.
  obtain ⟨φ, hφ, f, hf, hlim, -⟩ := exists_subseq_tendstoLocallyUniformly_floerCylinderSet
    contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt fun n ↦
      hE (mem_connectingCylinderSpace.1 (hR'₃ n).1.1.1)
  let f' : C(ℝ × ℝ, V) := ⟨f, (contDiff_of_mem_floerCylinderSet (n := 1) hf).continuous⟩
  have hlim' : Tendsto (fun n ↦ g (R' (φ n))) atTop (𝓝 f') :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 hlim
  have hRφ : Tendsto (fun n ↦ R' (φ n)) atTop (𝓝 a) := hR'a.comp hφ.tendsto_atTop
  have hfM := hρ₁ _ (fun n ↦ (le_max_left _ _).trans_lt (hR'ρ (φ n))) a hRφ E f hf
    hlim.tendsto_at
  have hfa : f' = g a := by
    refine hρ₂ f' (mem_connectingCylinderSpace.2 hfM) a
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_of_lt ha))
      (hU'U (hU'c.mem_of_tendsto
        ((((translationFlow ((1, 0) : ℝ × ℝ)).continuous continuous_fst continuous_snd).tendsto
          (-(2 * a), f')).comp ((hRφ.const_mul 2).neg.prodMk_nhds hlim'))
        (.of_forall fun n ↦ (hR'₃ (φ n)).1.2)))
      (hW'W (hW'c.mem_of_tendsto hlim' (.of_forall fun n ↦ (hR'₃ (φ n)).2))) ?_
    refine tendsto_nhds_unique (((lu.continuous.comp continuous_eval).tendsto
      (f', zu - (2 * a, 0))).comp (hlim'.prodMk_nhds (tendsto_const_nhds.sub
        ((hRφ.const_mul 2).prodMk_nhds tendsto_const_nhds)))) ?_
    exact tendsto_const_nhds.congr fun n ↦ (hR'₃ (φ n)).1.1.2.symm
  exact ⟨fun n ↦ φ n + N, hfa ▸ hlim'⟩

/-- Continuation cylinders from `x₀` that converge to a map with another negative end leave every
compact subset of the moduli space. -/
private theorem tendsto_cocompact_of_tendsto_val (h₀ : x₀ ≠ x)
    (hv : TendstoUniformly (fun s t ↦ v (s, t)) x atBot) {ι : Type*} {l : Filter ι}
    {G : ι → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁}
    (hG : Tendsto (fun k ↦ (G k).val) l (𝓝 v)) : Tendsto G l (cocompact _) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun C hC ↦ ?_
  by_contra hcon
  obtain ⟨w, -, hw⟩ : v ∈ Subtype.val '' C :=
    (hC.image continuous_subtypeVal).isClosed.mem_of_frequently_of_tendsto
      ((not_eventually.1 hcon).mono fun k hk ↦ mem_image_of_mem _ (not_not.1 hk)) hG
  have h := (mem_connectingCylinderSet.1 (mem_connectingCylinderSpace.1 w.property)).2.1
  rw [hw] at h
  exact h₀ (funext fun t ↦ tendsto_nhds_unique (h.tendsto_at t) (hv.tendsto_at t))

/-- **The end of the moduli space from the glued family.** A family `g R` of continuation cylinders
that breaks into `(u, v)`, is injective and continuous for large `R`, and contains all cylinders
near the broken one, restricts to an open embedding of a ray that leaves every compact set. -/
private theorem exists_isOpenEmbedding_of_continuousOn_glued (h₀ : x₀ ≠ x)
    (hv : TendstoUniformly (fun s t ↦ v (s, t)) x atBot) {g : ℝ → C(ℝ × ℝ, V)}
    (hgM : ∀ᶠ R in atTop, g R ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁)
    (hgu : Tendsto (fun R ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (g R)) atTop (𝓝 u))
    (hgv : Tendsto g atTop (𝓝 v)) (hinj : ∃ ρ, InjOn g (Ioi ρ))
    (hcont : ∃ ρ, ContinuousOn g (Ioi ρ))
    (hnear : ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
      ∀ w ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁, ∀ R ≥ ρ,
        translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w ∈ U → w ∈ W →
          ∃ R', |R' - R| ≤ 1 ∧ w = g R') :
    ∃ (R₁ : ℝ) (G : Ioi R₁ → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁),
      (∀ R, (G R).val = g R) ∧ IsOpenEmbedding G ∧
      Tendsto (fun R : Ioi R₁ ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (G R).val) atTop
        (𝓝 u) ∧
      Tendsto (fun R ↦ (G R).val) atTop (𝓝 v) ∧ Tendsto G atTop (cocompact _) ∧
      ∀ r : ℝ, ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
        ∀ w : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁, ∀ R ≥ ρ,
          translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w.val ∈ U → w.val ∈ W →
            ∃ R' : Ioi R₁, r < R' ∧ G R' = w := by
  obtain ⟨ρ₁, hρ₁⟩ := hinj
  obtain ⟨ρ₂, hρ₂⟩ := hcont
  obtain ⟨ρ₃, hρ₃⟩ := eventually_atTop.1 hgM
  obtain ⟨U, hU, W, hW, ρ, hρ⟩ := hnear
  obtain ⟨ρ₄, hρ₄⟩ := eventually_atTop.1 ((hgu.eventually (eventually_mem_nhds_iff.2 hU)).and
    (hgv.eventually (eventually_mem_nhds_iff.2 hW)))
  let a := max ρ₁ (max ρ₂ ρ₃)
  obtain ⟨ha₁, ha₂, ha₃⟩ : ρ₁ ≤ a ∧ ρ₂ ≤ a ∧ ρ₃ ≤ a := by simp [a]
  let G : Ioi a → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁ := fun R ↦
    ⟨g R, hρ₃ R (ha₃.trans R.property.le)⟩
  have hGc : Continuous G := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (hρ₂.mono (Ioi_subset_Ioi ha₂))) _
  have hGi : Injective G := fun R R' h ↦ Subtype.ext (hρ₁ (ha₁.trans_lt R.property)
    (ha₁.trans_lt R'.property) (congrArg Subtype.val h))
  have hval {b : ℝ} : Tendsto (Subtype.val : Ioi b → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  -- Cylinders in the two neighbourhoods are glued ones.
  have hnear' (w : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁) {R : ℝ} (hRρ : ρ ≤ R)
      (hR : a + 1 < R) (hwU : translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w.val ∈ U)
      (hwW : w.val ∈ W) : ∃ R' : Ioi a, (R' : ℝ) ∈ Icc (R - 1) (R + 1) ∧ G R' = w := by
    obtain ⟨R', hR', h⟩ := hρ w w.property R hRρ hwU hwW
    obtain ⟨h₁, h₂⟩ := abs_le.1 hR'
    exact ⟨⟨R', show a < R' by linarith⟩, ⟨by linarith, by linarith⟩, Subtype.ext h.symm⟩
  let b := max (a + 1) (max ρ ρ₄)
  obtain ⟨hab, hρb, hρ₄b⟩ : a + 1 ≤ b ∧ ρ ≤ b ∧ ρ₄ ≤ b := by simp [b]
  let i : Ioi b → Ioi a := fun R ↦ ⟨R, (show a < b by linarith).trans R.property⟩
  have hi : IsOpenEmbedding i := .of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  refine ⟨b, G ∘ i, fun _ ↦ rfl, hGc.isOpenEmbedding_comp_of_isCompact_image_mem_nhds hGi hi
      (fun R ↦ ⟨Subtype.val ⁻¹' Icc (R - 1) (R + 1), ?_, ?_⟩), hgu.comp hval, hgv.comp hval,
    tendsto_cocompact_of_tendsto_val h₀ hv (hgv.comp hval),
    fun r ↦ ⟨U, hU, W, hW, max b r + 2, fun w R hR hwU hwW ↦ ?_⟩⟩
  · refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 isCompact_Icc
    rw [Subtype.range_coe]
    exact fun r hr ↦ show a < r by linarith [hr.1, mem_Ioi.1 R.property]
  · obtain ⟨hRU, hRW⟩ := hρ₄ R (hρ₄b.trans R.property.le)
    have hcu : Continuous fun w : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁ ↦
        translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w.val :=
      (translationFlow ((1, 0) : ℝ × ℝ)).continuous continuous_const continuous_subtypeVal
    filter_upwards [hcu.continuousAt.preimage_mem_nhds hRU,
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hRW] with w hwU hwW
    exact hnear' w (hρb.trans R.property.le) (hab.trans_lt R.property) hwU hwW
  · obtain ⟨hb, hr⟩ := max_le_iff.1 (le_sub_iff_add_le.2 hR)
    obtain ⟨R', hR', h⟩ := hnear' w (by linarith) (by linarith) hwU hwW
    exact ⟨⟨R', show b < R' by linarith [hR'.1]⟩, show r < R' by linarith [hR'.1], h⟩

include hcyl hH hHper hJ hJper hB hJt hndm hndp hx₀ hx hx₁ in
/-- **A once-broken continuation cylinder is one end of the moduli space.** Let `u` be a connecting
trajectory of the negative end `(H₋, J₋)` of a homotopy from `x₀` to `x`, and `v` a continuation
cylinder of the homotopy from `x` to `x₁`, both in a compact set `B` on which `ω` tames `J` and in
which all one-periodic orbits of `H₋` and `H₊` are nondegenerate. Let `lu (∂s u zu) ≠ 0`.

Suppose that `ξ_R → 0` in `W^{1,q}`, `2 < q < ∞`, and that for every large `R` the section `ξ_R` is
the only `η` with `‖η‖ ≤ r` and `lu (η (zu - (R, 0))) = 0` for which the map
`(w_R + η)(s + R, t)`, where `w_R = TauCeti.Floer.preglue x u v R`, is a continuation cylinder from
`x₀` to `x₁` in `B`. This is the conclusion of the gluing theorem for a broken cylinder with `D_u`
onto, `ker D_u` one-dimensional and `D_v` bijective.

Then, for some `R₁`, the glued cylinders `G R = (w_R + ξ_R)(s + R, t)`, `R > R₁`, form an open
embedding of the ray `(R₁, ∞)` into the moduli space of continuation cylinders from `x₀` to `x₁` in
`B`. As `R → ∞`, `G R` converges to `v`, its translate by `-2 R` to `u`, and `G R` leaves every
compact set of the moduli space. The `G R` are all the cylinders near the broken one: for each `r'`,
every `w` in the moduli space that is close enough to `v`, and whose translate by `-2 R` is close
enough to `u` for some large enough `R`, is `G R'` for some `R' > r'`. -/
theorem exists_isOpenEmbedding_connectingCylinderSpace {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞) (hu : ω.IsConnectingTrajectory Hm Jm B x₀ x u)
    (hv : ⇑v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x₁)
    {zu : ℝ × ℝ} {lu : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r)
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ0 : Tendsto ξ atTop (𝓝 0))
    (hξ : ∀ᶠ R in atTop, lu (continuousValue q (ξ R) (zu - (R, 0))) = 0 ∧
      ∀ η : CylinderSobolev.W1p V q, lu (continuousValue q η (zu - (R, 0))) = 0 → ‖η‖ ≤ r →
        ((fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q η (z + (R, 0))) ∈
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x₀ x₁ ↔ η = ξ R)) :
    ∃ (R₁ : ℝ) (G : Ioi R₁ → ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁),
      (∀ (R : Ioi R₁) (z : ℝ × ℝ), (G R).val z = preglue x u v R (z + ((R : ℝ), 0)) +
        continuousValue q (ξ R) (z + ((R : ℝ), 0))) ∧
      IsOpenEmbedding G ∧
      Tendsto (fun R : Ioi R₁ ↦ translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) (G R).val) atTop
        (𝓝 u) ∧
      Tendsto (fun R ↦ (G R).val) atTop (𝓝 v) ∧ Tendsto G atTop (cocompact _) ∧
      ∀ r' : ℝ, ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
        ∀ w : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁, ∀ R ≥ ρ,
          translationFlow ((1, 0) : ℝ × ℝ) (-(2 * R)) w.val ∈ U → w.val ∈ W →
            ∃ R' : Ioi R₁, r' < R' ∧ G R' = w := by
  obtain ⟨⟨E, hvE⟩, hvm, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  -- As `∂s u` does not vanish, the action increases along `u`, so its ends are different.
  have hnu : ∃ s t, u (s, t) ≠ u (0, t) := by
    by_contra! h
    refine hlu ?_
    have hc := ((hu.contDiff_nat 1).differentiable one_ne_zero zu).hasFDerivAt.comp_hasDerivAt zu.1
      ((hasDerivAt_id zu.1).prodMk (hasDerivAt_const zu.1 zu.2))
    simp only [comp_def, id, h] at hc
    rw [hc.unique (hasDerivAt_const _ _), map_zero]
  have h₀ : x₀ ≠ x := fun h ↦ (hu.hamiltonianAction_lt (hHm.of_le (by simp))
    (hcyl.periodic_hamiltonian_neg hHper) (hJm.of_le (by simp)) hB
    (hcyl.tames_almostComplex_neg hJt) hx₀ hx hnu).ne (congrArg _ h)
  let g (R : ℝ) : C(ℝ × ℝ, V) :=
    ⟨fun z ↦ preglue x u v R (z + (R, 0)) + continuousValue q (ξ R) (z + (R, 0)),
      ((continuous_uncurry_preglue (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
        u.continuous v.continuous).comp (continuous_const.prodMk (by fun_prop))).add
          ((continuousValue q (ξ R)).continuous.comp (by fun_prop))⟩
  have hgcl (δ : ℝ) (hδ : 0 < δ) := eventually_forall_norm_glued_sub_le (x := x) hξ0
    (g := g) (fun _ _ ↦ rfl) hδ
  obtain ⟨hgu, hgv⟩ := tendsto_glued (x := x) hξ0 (g := g) fun _ _ ↦ rfl
  have hgM : ∀ᶠ R in atTop, g R ∈ ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B x₀ x₁ := by
    filter_upwards [hξ, hξ0.norm.eventually_le_const (u := r) (by simpa using hr)] with R hR hRr
    exact mem_connectingCylinderSpace.2 ((hR.2 _ hR.1 hRr).2 rfl)
  have hc := eventually_apply_glued_eq (g := g) (fun _ _ ↦ rfl) (hξ.mono fun _ hR ↦ hR.1)
  obtain ⟨U, hU, W, hW, ρ, hρ⟩ := exists_nhds_forall_eq_glued hcyl hH hHper hJ hJper hB hJt hLm hLp
    hndm hndp hx₀ hx hx₁ hu hv hq hqt hlu hr
    (hξ.mono fun R hR η h0 hηr ↦ (hR.2 η h0 hηr).1) (g := g) fun _ _ ↦ rfl
  obtain ⟨R₁, G, hG, h⟩ := exists_isOpenEmbedding_of_continuousOn_glued h₀ hvm hgM hgu hgv
    (exists_injOn_glued hcyl hH hHper hJ hB hJt hx₀ hx₁ hu (contDiff_of_mem_floerCylinderSet hvE)
      h₀ hgM hgcl hgu hgv hlu hc)
    (exists_continuousOn_glued hcyl hH hHper hJ hJper hB hJt hLm hLp hndm hndp hx₀ hx₁ hu hv hgM
      hgcl hgu hgv hc ⟨U, hU, W, hW, ρ, fun w hw R hR hwU hwW ↦ (hρ w hw R hR hwU hwW).1⟩)
    ⟨U, hU, W, hW, ρ, fun w hw R hR hwU hwW ↦ (hρ w hw R hR hwU hwW).2⟩
  exact ⟨R₁, G, fun R z ↦ by rw [hG]; rfl, h⟩

end TauCeti.SymplecticForm

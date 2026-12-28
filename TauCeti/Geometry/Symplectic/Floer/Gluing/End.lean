/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.Gluing.ConnectingTrajectory
import TauCeti.Geometry.Symplectic.Floer.Gluing.Family
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Gluing.Surjectivity
import TauCeti.Geometry.Symplectic.Floer.Gluing.Translation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Topology.Maps.IsOpenMap

/-!
# The end of the moduli space of connecting trajectories at a broken trajectory

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `u` and `v` be nonstationary
connecting trajectories of the Floer equation from `x₀` to `x` and from `x` to `x₁`, between
nondegenerate one-periodic orbits. Suppose that `u` and `v` are regular and rigid: the linearized
operators `D_u` and `D_v` are onto, and their kernels are one-dimensional, spanned by the
infinitesimal translations. This file proves that the broken trajectory `(u, v)` is the limit of
exactly one end of the moduli space of connecting trajectories from `x₀` to `x₁` modulo translation
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_connectingModuliSpace`):

* there is a continuous family `G_R` of connecting trajectories from `x₀` to `x₁`, for `R > R₀`,
  whose classes form an *open embedding* of the ray `(R₀, ∞)` into the moduli space;
* as `R → ∞` the translates of `G_R` by `-R` and by `R` converge to `u` and to `v`, and the classes
  of the `G_R` leave every compact set of the moduli space;
* every connecting trajectory `w` from `x₀` to `x₁` near the broken one, in the sense that its
  translates by `-R` and by `R` are close to `u` and to `v` for some large `R`, is a translate of
  one of the `G_R`.

This is the gluing theorem behind `∂² = 0` for the Floer differential, which counts rigid
trajectories: the pairs `(u, v)` through all intermediate orbits `x` correspond to ends of the
one-dimensional moduli space of trajectories from `x₀` to `x₁`. If each trajectory from `x₀` to
`x₁` in `K` lies in a compact set of which `K` is a neighbourhood, and all of them are regular,
with linearized operators that are onto and kernels of the same dimension, that moduli space is a
manifold, by `TauCeti.SymplecticForm.nonempty_chartedSpace_connectingModuliSpace` in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Chart`. That there are no other ends uses
in addition compactness up to breaking, and is proved in the module
`TauCeti.Geometry.Symplectic.Floer.Gluing.Ends`.

The trajectories `u` and `v` lie in a compact set `K₀`, and those from `x₀` to `x₁` are considered
in a compact neighbourhood `K` of `K₀`, since the glued cylinders lie near `u` and `v`, not
necessarily in `K₀`. The theorem assumes that `ω` tames `J` on `K`, that every one-periodic orbit
in `K` is nondegenerate, and that the suspended Hamiltonian vector field of `H` is globally
Lipschitz, so that its flow, and with it the nondegeneracy of orbits, is defined.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  spaces of trajectories, their compactification and the gluing theorem.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

/-- **The glued cylinders break at the end.** The translates of the glued cylinders `w_R + ξ_R` by
`-R` and by `R` converge to `u` and to `v` in the compact-open topology, if `ξ_R → 0`. -/
private theorem tendsto_translationFlow_glued {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {q : ℝ≥0∞} [Fact (1 ≤ q)] {x : ℝ → V} {u v : C(ℝ × ℝ, V)}
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0)) {a : ℝ}
    {G : Ioi a → C(ℝ × ℝ, V)}
    (hG : ∀ R z, G R z = preglue x u v R z + continuousValue q (ξ R) z) :
    Tendsto (fun R : Ioi a ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R) (G R)) atTop (𝓝 u) ∧
      Tendsto (fun R : Ioi a ↦ translationFlow ((1, 0) : ℝ × ℝ) R (G R)) atTop (𝓝 v) := by
  have hval : Tendsto (Subtype.val : Ioi a → ℝ) atTop atTop :=
    tendsto_comp_val_Ioi_atTop.2 tendsto_id
  refine ⟨ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 fun s hs z ↦ ?_,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 fun s hs z ↦ ?_⟩
  · obtain ⟨t, ht, h⟩ := tendstoLocallyUniformly_preglue_add_continuousValue_sub (x := x) (u := u)
      (v := v) hξ s hs z
    refine ⟨t, ht, (hval.eventually h).mono fun R hR y hy ↦ ?_⟩
    have hy' : y + (-R : ℝ) • ((1, 0) : ℝ × ℝ) = y - ((R : ℝ), 0) := by
      ext <;> simp [sub_eq_add_neg]
    simpa only [translationFlow_apply, hy', hG] using hR y hy
  · obtain ⟨t, ht, h⟩ := tendstoLocallyUniformly_preglue_add_continuousValue_add (x := x) (u := u)
      (v := v) hξ s hs z
    refine ⟨t, ht, (hval.eventually h).mono fun R hR y hy ↦ ?_⟩
    have hy' : y + (R : ℝ) • ((1, 0) : ℝ × ℝ) = y + ((R : ℝ), 0) := by simp
    simpa only [translationFlow_apply, hy', hG] using hR y hy

section Proper

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The glued cylinders leave every compact set of the moduli space.** A limit of classes of
glued cylinders would lift to a limit of translates, which is a translate of `u` or of `v` or
stationary, and does not have the ends `x₀` and `x₁`. -/
private theorem tendsto_mk_cocompact (hu : ω.IsConnectingTrajectory H J K x₀ x u)
    (hv : ω.IsConnectingTrajectory H J K x x₁ v) (h₀ : x₀ ≠ x) (h₁ : x ≠ x₁) (h₀₁ : x₀ ≠ x₁)
    {ξ : ℝ → CylinderSobolev.W1p V q} (hξ : Tendsto ξ atTop (𝓝 0)) {R₀ : ℝ}
    {G : Ioi R₀ → ω.connectingTrajectorySpace H J K x₀ x₁}
    (hG : ∀ R z, (G R).val z = preglue x u v R z + continuousValue q (ξ R) z) :
    Tendsto (fun R ↦ (Quotient.mk _ (G R) : ω.ConnectingModuliSpace H J K x₀ x₁)) atTop
      (cocompact _) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun C hC ↦ ?_
  by_contra hcon
  have : (atTop ⊓ 𝓟 {R : Ioi R₀ | (Quotient.mk _ (G R) :
      ω.ConnectingModuliSpace H J K x₀ x₁) ∈ C}).NeBot :=
    frequently_iff_neBot.1 (by simpa [Filter.Frequently] using hcon)
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {R : Ioi R₀ | (Quotient.mk _ (G R) :
    ω.ConnectingModuliSpace H J K x₀ x₁) ∈ C})
  obtain ⟨m, -, hm⟩ := hC.ultrafilter_le_nhds' (l.map fun R ↦ Quotient.mk _ (G R))
    (hl (mem_inf_of_right (mem_principal_self _)))
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective m
  -- The projection is open, so translates of the `G R` accumulate at `w`.
  let l' : Filter (Ioi R₀ × ℝ) := comap Prod.fst (l : Filter _) ⊓
    comap (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) p.2 (G p.1).val) (𝓝 w.val)
  have : l'.NeBot := Flow.neBot_comap_fst_inf_comap_of_tendsto_quotient_mk
    isInvariant_translationFlow_connectingTrajectorySpace (by rwa [Ultrafilter.coe_map] at hm)
  let L := Ultrafilter.of l'
  have hL : (L : Filter _) ≤ l' := Ultrafilter.of_le _
  have hR : Tendsto (fun p : Ioi R₀ × ℝ ↦ (p.1 : ℝ)) L atTop :=
    (tendsto_comp_val_Ioi_atTop.2 tendsto_id).comp
      ((tendsto_comap.mono_left (hL.trans inf_le_left)).mono_right (hl.trans inf_le_left))
  have hw (z : ℝ × ℝ) : Tendsto (fun p : Ioi R₀ × ℝ ↦ preglue x u v p.1 (z + (p.2, 0)) +
      continuousValue q (ξ p.1) (z + (p.2, 0))) L (𝓝 (w.val z)) := by
    have h : Tendsto (fun p : Ioi R₀ × ℝ ↦ translationFlow ((1, 0) : ℝ × ℝ) p.2 (G p.1).val) L
        (𝓝 w.val) := tendsto_comap.mono_left (hL.trans inf_le_right)
    exact (((continuous_eval_const (F := C(ℝ × ℝ, V)) z).tendsto _).comp h).congr fun p ↦ by
      simp [hG]
  have hw' := isConnectingTrajectory_val w
  rcases eq_comp_add_or_eq_of_tendsto_preglue_add_continuousValue hu hv hξ hR hw with
    ⟨e, -, h⟩ | ⟨e, -, h⟩ | h | h | h
  · exact h₁ (hw'.ends_unique (funext h ▸ hu.comp_add_right e)).2.symm
  · exact h₀ (hw'.ends_unique (funext h ▸ hv.comp_add_right e)).1
  all_goals exact hw'.not_forall_eq_apply_snd h₀₁ h

end Proper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x x₁ : ℝ → V} {u v : C(ℝ × ℝ, V)} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Trajectories near the broken one are glued ones**, in the form of neighbourhoods. Let `ξ_R` be
the only small solutions of the Floer equation near the pre-glued maps that satisfy the neck
constraints. There are neighbourhoods `U` of `u` and `W` of `v` such that, for large `R`, every
connecting trajectory from `x₀` to `x₁` whose translates by `-R` and `R` lie in `U` and `W` is a
translate of `w_{R'} + ξ_{R'}` for some `R'` with `|R' - R| ≤ 1`. -/
private theorem exists_nhds_forall_exists_comp_add_eq (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0) {r : ℝ} (hr : 0 < r) {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : ∀ᶠ R in atTop, ∀ η : CylinderSobolev.W1p V q, neckConstraint q zu zv lu lv R η = 0 →
      ‖η‖ ≤ r → (∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J z.2 (preglue x u v R z + continuousValue q η z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) = 0) →
          η = ξ R) :
    ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ, ∀ w : ω.connectingTrajectorySpace H J K x₀ x₁, ∀ R ≥ ρ,
      translationFlow ((1, 0) : ℝ × ℝ) (-R) w.val ∈ U →
      translationFlow ((1, 0) : ℝ × ℝ) R w.val ∈ W →
        ∃ R' : ℝ, |R' - R| ≤ 1 ∧ ∃ a : ℝ, ∀ z,
          w.val (z + (a, 0)) = preglue x u v R' z + continuousValue q (ξ R') z := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hKc := hK.isClosed
  have hnd₀ := hnd x₀ hu.left_periodic hx₀ (hu.left_mem hKc)
  have hndx := hnd x hu.right_periodic hx (hu.right_mem hKc)
  have hnd₁ := hnd x₁ hv.right_periodic hx₁ (hv.right_mem hKc)
  obtain ⟨κ, hκ, C, hum, hux, hvx, hvp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp hu hv hH hHper hJ hJper hK hJt hL hx₀
      hnd₀ hx hndx hx₁ hnd₁
  -- Pairs of a trajectory and a parameter, filtered by the convergence of the two translates.
  let l : Filter (ω.connectingTrajectorySpace H J K x₀ x₁ × ℝ) :=
    comap (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) (-p.2) p.1.val) (𝓝 u) ⊓
      comap (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) p.2 p.1.val) (𝓝 v) ⊓ comap Prod.snd atTop
  have hR : Tendsto Prod.snd l atTop := tendsto_comap.mono_left inf_le_right
  obtain ⟨hwu, hdwu⟩ := tendstoLocallyUniformly_of_tendsto_translationFlow hH2 hHper hJ
    hJper hK hJt hx₀ hx₁ (l := l) (w := Prod.fst) (c := fun p ↦ -p.2) (hu.contDiff_nat 1)
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_left))
  obtain ⟨hwv, hdwv⟩ := tendstoLocallyUniformly_of_tendsto_translationFlow hH2 hHper hJ
    hJper hK hJt hx₀ hx₁ (l := l) (w := Prod.fst) (c := Prod.snd) (hv.contDiff_nat 1)
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_right))
  have hsub (z : ℝ × ℝ) (R : ℝ) : z + (-R, 0) = z - (R, 0) := by
    ext <;> simp [sub_eq_add_neg]
  simp only [hsub] at hwu hdwu
  obtain ⟨a, R', -, hR', h⟩ := exists_tendsto_eventually_comp_add_eq_preglue_add_continuousValue
    hH hHper isOpen_univ hJ.contDiffOn hJper hK (subset_univ _) hJt hL hnd hx hu.right_periodic
    (hu.right_mem hKc) hx₀ hu.left_periodic (hu.left_mem hKc) hx₁ hv.right_periodic
    (hv.right_mem hKc) (hu.contDiff_nat 2) (hv.contDiff_nat 2) hu.periodic hv.periodic hκ hux hum
    hvx hvp hR (w := fun p ↦ p.1.val) (fun p ↦ (isConnectingTrajectory_val p.1).contDiff_nat 3)
    (fun p ↦ (isConnectingTrajectory_val p.1).periodic)
    (fun p s t ↦ (isConnectingTrajectory_val p.1).mem (s, t))
    (fun p z _ ↦ (isConnectingTrajectory_val p.1).isComplexLinearMap z)
    (.of_forall fun p ↦
      (isConnectingTrajectory_val p.1).tendsto_hamiltonianAction_atBot hH2 hHper hJ hK hJt hx₀)
    (.of_forall fun p ↦
      (isConnectingTrajectory_val p.1).tendsto_hamiltonianAction_atTop hH2 hHper hJ hK hJt hx₁)
    hwu hdwu hwv hdwv hq hqt hlu hlv hr hξ
  -- Read off the neighbourhoods and the threshold from a basis of the filter.
  obtain ⟨⟨⟨U, W⟩, ρ⟩, ⟨⟨hU, hW⟩, -⟩, hρ⟩ := ((((𝓝 u).basis_sets.comap _).inf
    ((𝓝 v).basis_sets.comap _)).inf (atTop_basis.comap Prod.snd)).eventually_iff.1
      (h.and (Metric.tendsto_nhds.1 hR' 1 one_pos))
  refine ⟨U, hU, W, hW, ρ, fun w R hRρ hwU hwW ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hρ (mem_inter (x := (w, R)) (mem_inter hwU hwW) hRρ)
  exact ⟨R' (w, R), by simpa [Real.dist_eq] using h₂.le, a (w, R), h₁⟩

/-- **The end of the moduli space from the glued family.** The topological part of
`TauCeti.SymplecticForm.exists_isOpenEmbedding_connectingModuliSpace`: a continuous family of glued
connecting trajectories, no two of them translates of each other, that contains all trajectories
near the broken one up to translation, is an open embedding of a ray into the moduli space. -/
private theorem exists_isOpenEmbedding_of_continuousOn
    [T2Space (ω.ConnectingModuliSpace H J K x₀ x₁)] (hx : Continuous x)
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (h₀ : x₀ ≠ x) (h₁ : x ≠ x₁) (h₀₁ : x₀ ≠ x₁) {ξ : ℝ → CylinderSobolev.W1p V q}
    (hξ : Tendsto ξ atTop (𝓝 0)) {a : ℝ} (hξc : ContinuousOn ξ (Ioi a))
    (hG : ∀ R > a, ω.IsConnectingTrajectory H J K x₀ x₁
      fun z ↦ preglue x u v R z + continuousValue q (ξ R) z)
    (hinj : ∀ R > a, ∀ R' > a, ∀ c : ℝ,
      (∀ z, preglue x u v R' (z + (c, 0)) + continuousValue q (ξ R') (z + (c, 0)) =
        preglue x u v R z + continuousValue q (ξ R) z) → R = R')
    (hnear : ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ, ∀ w : ω.connectingTrajectorySpace H J K x₀ x₁, ∀ R ≥ ρ,
      translationFlow ((1, 0) : ℝ × ℝ) (-R) w.val ∈ U →
      translationFlow ((1, 0) : ℝ × ℝ) R w.val ∈ W →
        ∃ R' : ℝ, |R' - R| ≤ 1 ∧ ∃ c : ℝ, ∀ z,
          w.val (z + (c, 0)) = preglue x u v R' z + continuousValue q (ξ R') z) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.connectingTrajectorySpace H J K x₀ x₁), Continuous G ∧
      IsOpenEmbedding (fun R ↦ (Quotient.mk _ (G R) : ω.ConnectingModuliSpace H J K x₀ x₁)) ∧
      Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R) (G R).val) atTop (𝓝 u) ∧
      Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) R (G R).val) atTop (𝓝 v) ∧
      Tendsto (fun R ↦ (Quotient.mk _ (G R) : ω.ConnectingModuliSpace H J K x₀ x₁)) atTop
        (cocompact _) ∧
      ∀ r : ℝ, ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
        ∀ w : ω.connectingTrajectorySpace H J K x₀ x₁, ∀ R ≥ ρ,
        translationFlow ((1, 0) : ℝ × ℝ) (-R) w.val ∈ U →
        translationFlow ((1, 0) : ℝ × ℝ) R w.val ∈ W →
          ∃ R' : Ioi R₀, r < R' ∧
            (Quotient.mk _ (G R') : ω.ConnectingModuliSpace H J K x₀ x₁) = Quotient.mk _ w := by
  let G : Ioi a → ω.connectingTrajectorySpace H J K x₀ x₁ := fun R ↦
    ⟨⟨fun z ↦ preglue x u v R z + continuousValue q (ξ R) z, (hG R R.property).contDiff.continuous⟩,
      mem_connectingTrajectorySpace.2 (hG R R.property)⟩
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have hξ' : Continuous fun R : Ioi a ↦ continuousValue q (ξ R) :=
      (continuousValue q).continuous.comp (continuousOn_iff_continuous_domRestrict.1 hξc)
    exact ((continuous_uncurry_preglue hx u.continuous v.continuous).comp
      (continuous_subtypeVal.fst'.prodMk continuous_snd)).add
        ((hξ'.comp continuous_fst).eval continuous_snd)
  obtain ⟨hGu, hGv⟩ := tendsto_translationFlow_glued (x := x) hξ (G := fun R ↦ (G R).val)
    fun _ _ ↦ rfl
  obtain ⟨U, hU, W, hW, ρ, hρ⟩ := hnear
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((hGu.eventually (eventually_mem_nhds_iff.2 hU)).and
    (hGv.eventually (eventually_mem_nhds_iff.2 hW)))
  -- Trajectories in the two neighbourhoods are translates of glued ones.
  have hnear' (w : ω.connectingTrajectorySpace H J K x₀ x₁) {R : ℝ} (hRρ : ρ ≤ R) (hR : a + 1 < R)
      (hwU : translationFlow ((1, 0) : ℝ × ℝ) (-R) w.val ∈ U)
      (hwW : translationFlow ((1, 0) : ℝ × ℝ) R w.val ∈ W) :
      ∃ R' : Ioi a, (R' : ℝ) ∈ Icc (R - 1) (R + 1) ∧
        (Quotient.mk _ (G R') : ω.ConnectingModuliSpace H J K x₀ x₁) = Quotient.mk _ w := by
    obtain ⟨R', hR', c, hc⟩ := hρ w R hRρ hwU hwW
    obtain ⟨h₁, h₂⟩ := abs_le.1 hR'
    exact ⟨⟨R', show a < R' by linarith⟩, ⟨by linarith, by linarith⟩,
      ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨c, hc⟩⟩
  let b := max (a + 1) (max ρ (R₁ : ℝ))
  obtain ⟨hab, hρb, hR₁b⟩ : a + 1 ≤ b ∧ ρ ≤ b ∧ (R₁ : ℝ) ≤ b := by simp [b]
  let i : Ioi b → Ioi a := fun R ↦ ⟨R, (show a < b by linarith).trans R.property⟩
  have hi : IsOpenEmbedding i := .of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  have hib : Tendsto i atTop atTop := tendsto_Ioi_atTop.2 (tendsto_comp_val_Ioi_atTop.2 tendsto_id)
  have hco := tendsto_mk_cocompact hu hv h₀ h₁ h₀₁ hξ (G := G) fun _ _ ↦ rfl
  -- The classes of the `G R'` with `|R' - R| ≤ 1` form a neighbourhood of the class of `G R`.
  refine ⟨b, G ∘ i, hGc.comp hi.continuous,
    (continuous_quotient_mk'.comp hGc).isOpenEmbedding_comp_of_isCompact_image_mem_nhds
      (fun R R' h ↦ ?_) hi (fun R ↦ ⟨Subtype.val ⁻¹' Icc (R - 1) (R + 1), ?_, ?_⟩),
    hGu.comp hib, hGv.comp hib,
    hco.comp hib, fun r ↦ ⟨U, hU, W, hW, max b r + 2, fun w R hR hwU hwW ↦ ?_⟩⟩
  · exact Subtype.ext ((ConnectingModuliSpace.mk_eq_mk_iff.1 h).elim (hinj _ R.property R' R'.prop))
  · refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 isCompact_Icc
    rw [Subtype.range_coe]
    exact fun r hr ↦ show a < r by linarith [hr.1, mem_Ioi.1 R.property]
  · obtain ⟨hRU, hRW⟩ := hR₁ (i R) (hR₁b.trans R.property.le)
    filter_upwards [ConnectingModuliSpace.isOpenMap_mk.image_mem_nhds
      (inter_mem (preimage_translationFlow_mem_nhds hRU) (preimage_translationFlow_mem_nhds hRW))]
    rintro _ ⟨w, ⟨hwU, hwW⟩, rfl⟩
    exact hnear' w (hρb.trans R.property.le) (hab.trans_lt R.property) hwU hwW
  · obtain ⟨hb, hr⟩ := max_le_iff.1 (le_sub_iff_add_le.2 hR)
    obtain ⟨R', hR', h⟩ := hnear' w (by linarith) (by linarith) hwU hwW
    exact ⟨⟨R', show b < R' by linarith [hR'.1]⟩, show r < R' by linarith [hR'.1], h⟩

/-- **A broken trajectory is one end of the moduli space.** Let `H` and `J` be smooth of period one
in `t`, with a globally Lipschitz suspended Hamiltonian vector field, and let `K` be a compact set
on which `ω` tames `J` and in which all one-periodic orbits are nondegenerate. Let `u` and `v` be
nonstationary connecting trajectories from `x₀` to `x` and from `x` to `x₁`, between orbits, in a
compact set `K₀` of which `K` is a neighbourhood. Suppose that, for some `2 < q < ∞`, the linearized
operators `D_u` and `D_v` on `W^{1,q}(ℝ × S¹, V)` are onto with kernels of dimension one. Then there
is a continuous family `G_R`, `R > R₀`, of connecting trajectories in `K` from `x₀` to `x₁` such
that

* the classes of the `G_R` modulo translation define an open embedding of `(R₀, ∞)` into the moduli
  space `TauCeti.SymplecticForm.ConnectingModuliSpace`;
* the translates of `G_R` by `-R` and by `R` converge to `u` and to `v`, locally uniformly, as
  `R → ∞`, while the classes of the `G_R` leave every compact set of the moduli space;
* for every `r` there are neighbourhoods `U` of `u` and `W` of `v` such that every connecting
  trajectory `w` from `x₀` to `x₁` whose translates by `-R` and `R` lie in `U` and `W`, for some
  sufficiently large `R`, is a translate of some `G_{R'}` with `R' > r`. -/
theorem exists_isOpenEmbedding_connectingModuliSpace (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {K₀ : Set V} (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hu : ω.IsConnectingTrajectory H J K₀ x₀ x u) (hv : ω.IsConnectingTrajectory H J K₀ x x₁ v)
    (hnu : ∃ s t, u (s, t) ≠ u (0, t)) (hnv : ∃ s t, v (s, t) ≠ v (0, t))
    (hsu : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u))
    (hku : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u).ker = 1)
    (hsv : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker = 1) :
    ∃ (R₀ : ℝ) (G : Ioi R₀ → ω.connectingTrajectorySpace H J K x₀ x₁), Continuous G ∧
      IsOpenEmbedding (fun R ↦ (Quotient.mk _ (G R) : ω.ConnectingModuliSpace H J K x₀ x₁)) ∧
      Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R) (G R).val) atTop (𝓝 u) ∧
      Tendsto (fun R : Ioi R₀ ↦ translationFlow ((1, 0) : ℝ × ℝ) R (G R).val) atTop (𝓝 v) ∧
      Tendsto (fun R ↦ (Quotient.mk _ (G R) : ω.ConnectingModuliSpace H J K x₀ x₁)) atTop
        (cocompact _) ∧
      ∀ r : ℝ, ∃ U ∈ 𝓝 u, ∃ W ∈ 𝓝 v, ∃ ρ,
        ∀ w : ω.connectingTrajectorySpace H J K x₀ x₁, ∀ R ≥ ρ,
        translationFlow ((1, 0) : ℝ × ℝ) (-R) w.val ∈ U →
        translationFlow ((1, 0) : ℝ × ℝ) R w.val ∈ W →
          ∃ R' : Ioi R₀, r < R' ∧
            (Quotient.mk _ (G R') : ω.ConnectingModuliSpace H J K x₀ x₁) = Quotient.mk _ w := by
  have hK₀K' : K₀ ⊆ K := subset_of_mem_nhdsSet hK₀K
  have hJt₀ (t : ℝ) (y : V) (hy : y ∈ K₀) : ω.Tames (J t y) := hJt t y (hK₀K' hy)
  have hH3 : ContDiff ℝ 3 (uncurry H) := hH.of_le (WithTop.coe_le_coe.2 le_top)
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (WithTop.coe_le_coe.2 le_top)
  have hJ2 : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) :=
    hJ.of_le (WithTop.coe_le_coe.2 le_top)
  have hKu := hu.mono hK₀K'
  have hKv := hv.mono hK₀K'
  have hnd₀ := hnd x₀ hKu.left_periodic hx₀ (hKu.left_mem hK.isClosed)
  have hndx := hnd x hKu.right_periodic hx (hKu.right_mem hK.isClosed)
  have hnd₁ := hnd x₁ hKv.right_periodic hx₁ (hKv.right_mem hK.isClosed)
  -- The actions increase along the broken trajectory, so its three orbits are different.
  have hA₀ := hKu.hamiltonianAction_lt hH2 hHper hJ2 hK hJt hx₀ hx hnu
  have hA₁ := hKv.hamiltonianAction_lt hH2 hHper hJ2 hK hJt hx hx₁ hnv
  have h₀ : x₀ ≠ x := fun h ↦ hA₀.ne (congrArg _ h)
  have h₁ : x ≠ x₁ := fun h ↦ hA₁.ne (congrArg _ h)
  have h₀₁ : x₀ ≠ x₁ := fun h ↦ (hA₀.trans hA₁).ne (congrArg _ h)
  -- Choose hyperplanes transverse to `u` and `v`.
  obtain ⟨zu, hzu⟩ := hu.exists_fderiv_apply_one_zero_ne_zero hnu
  obtain ⟨zv, hzv⟩ := hv.exists_fderiv_apply_one_zero_ne_zero hnv
  have hlu : innerSL ℝ (fderiv ℝ u zu (1, 0)) (fderiv ℝ u zu (1, 0)) ≠ 0 := by simpa using hzu
  have hlv : innerSL ℝ (fderiv ℝ v zv (1, 0)) (fderiv ℝ v zv (1, 0)) ≠ 0 := by simpa using hzv
  obtain ⟨r, hr, R₁, ξ, hξ0, hξc, hξ⟩ :=
    exists_continuousOn_neckConstraint_eq_zero_ae_floer_preglue_add hq hqt hH3 hHper hJ2 hJper hK₀
      hJt₀ hL hx₀ hnd₀ hx hndx hx₁ hnd₁ hu hv hsu hku hsv hkv hlu hlv
  -- The glued cylinders are connecting trajectories in `K`.
  obtain ⟨r₂, hr₂, hmem⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK₀ hu.mem
    hv.mem hu.tendstoUniformly_atTop hv.tendstoUniformly_atBot hK₀K q
  have hG : ∀ᶠ R in atTop, ω.IsConnectingTrajectory H J K x₀ x₁
      fun z ↦ preglue x u v R z + continuousValue q (ξ R) z := by
    filter_upwards [hmem, eventually_gt_atTop R₁,
      hξ0.norm.eventually_le_const (u := r₂) (by simpa using hr₂)] with R hR hR₁ hRr
    obtain ⟨h0, hrR, h⟩ := hξ R hR₁
    exact isConnectingTrajectory_preglue_add_continuousValue hq hqt hH hHper hJ hJper hK hJt hKu
      hKv hx₀ hx hx₁ (hR _ hRr) ((h _ h0 hrR).2 rfl)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 hG
  obtain ⟨R₃, hR₃⟩ := exists_forall_eq_of_preglue_add_continuousValue_comp_add_eq hH2 hHper hJ2
    hJper hK hJt hx₀ hx₁ hKu hKv h₀ h₁ hlu hlv hξ0
    ((eventually_gt_atTop R₁).mono fun R hR ↦ (hξ R hR).1) hG
  have := t2Space_connectingModuliSpace hH3 hHper hJ2 hJper hK hJt hL hnd hx₀ hx₁ h₀₁
  refine exists_isOpenEmbedding_of_continuousOn
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hKu hKv h₀ h₁ h₀₁ hξ0
    (a := max R₁ (max R₂ R₃)) (hξc.mono (Ioi_subset_Ioi (le_max_left _ _)))
    (fun R hR ↦ hR₂ R (((le_max_left _ _).trans (le_max_right _ _)).trans hR.le))
    (fun R hR R' hR' ↦ hR₃ R (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR) R'
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR'))
    (exists_nhds_forall_exists_comp_add_eq hq hqt hH3 hHper hJ2 hJper hK hJt hL hnd hx₀ hx hx₁ hKu
      hKv hlu hlv hr ((eventually_gt_atTop R₁).mono fun R hR η h0 hηr ↦ ((hξ R hR).2.2 η h0 hηr).1))

end TauCeti.SymplecticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
public import TauCeti.Topology.Constructions.AdjoinPoints
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Breaking

/-!
# The compactified moduli space of connecting trajectories

Let `H` be a time-dependent Hamiltonian on a symplectic vector space `(V, ω)`, let `K` be a compact
set in which its one-periodic orbits are nondegenerate, and let `x₀ ≠ x₁` be two of them. The space
of connecting trajectories in `K` from `x₀` to `x₁` modulo translation is in general not compact: a
sequence of trajectories can converge to a broken trajectory, a pair of trajectories from `x₀` to an
intermediate orbit `x` and from `x` to `x₁`. This file adds the once-broken trajectories to the
moduli space.

* `TauCeti.SymplecticForm.breakingFilter` is the filter of the classes of trajectories converging
  to a once-broken trajectory `b`. A set belongs to it if it contains the class of every trajectory
  whose translates by `-R` and by `R` are close to representatives `u` and `v` of the members of
  `b`, for some large `R` (`TauCeti.SymplecticForm.mem_breakingFilter_iff`). The choice of `u` and
  `v` does not matter: replacing them by translates by `e` and `e'` amounts to translating the
  trajectory by `(e + e') / 2` and adding `(e' - e) / 2` to `R`.
* `TauCeti.SymplecticForm.CompactifiedModuliSpace` is the moduli space of connecting trajectories
  with a point adjoined for each once-broken trajectory `b`, to which `breakingFilter b` converges.
  The moduli space is an open subspace (`TauCeti.AdjoinPoints.isOpenEmbedding_of`).
* **Hausdorff.** The compactified moduli space is Hausdorff
  (`TauCeti.SymplecticForm.t2Space_compactifiedModuliSpace`), since broken limits are unique
  (`TauCeti.SymplecticForm.disjoint_breakingFilter`) and a family of trajectories converging to a
  broken trajectory does not converge to a connecting trajectory, even after other translations
  (`TauCeti.SymplecticForm.disjoint_breakingFilter_nhds`).
* **Compact.** If trajectories from `x₀` to `x₁` break at most once and there are finitely many
  once-broken trajectories, the compactified moduli space is compact
  (`TauCeti.SymplecticForm.compactSpace_compactifiedModuliSpace`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on convergence to broken trajectories.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  spaces of broken trajectories and their topology.
-/

public section

open Filter Function Set Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V}

variable (ω H J K x₀ x₁) in
/-- Pairs of a connecting trajectory `w` from `x₀` to `x₁` and a large number `R` such that the
translates of `w` by `-R` and by `R` are close to `u` and to `v`. -/
private noncomputable def breakingPairs (u v : C(ℝ × ℝ, V)) :
    Filter (ω.connectingTrajectorySpace H J K x₀ x₁ × ℝ) :=
  comap (fun p ↦ (translationFlow ((1, 0) : ℝ × ℝ) (-p.2) p.1.val,
    translationFlow ((1, 0) : ℝ × ℝ) p.2 p.1.val)) (𝓝 u ×ˢ 𝓝 v) ⊓ comap Prod.snd atTop

/-- Along the pairs `(w, R)` close to `u` and `v`, the translates of `w` by `-R` and `R` converge to
`u` and to `v`, and `R` tends to infinity. -/
private theorem tendsto_breakingPairs (u v : C(ℝ × ℝ, V)) :
    Tendsto (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) (-p.2) p.1.val)
        (breakingPairs ω H J K x₀ x₁ u v) (𝓝 u) ∧
      Tendsto (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) p.2 p.1.val)
        (breakingPairs ω H J K x₀ x₁ u v) (𝓝 v) ∧
      Tendsto Prod.snd (breakingPairs ω H J K x₀ x₁ u v) atTop :=
  have h := tendsto_prod_iff'.1 (tendsto_comap.mono_left (inf_le_left :
    breakingPairs ω H J K x₀ x₁ u v ≤ _))
  ⟨h.1, h.2, tendsto_comap.mono_left inf_le_right⟩

/-- The filter on the moduli space of connecting trajectories from `x₀` to `x₁` of the classes that
**converge to the once-broken trajectory** `b`. A set belongs to it if it contains the class of
every trajectory `w` whose translates by `-R` and by `R` are sufficiently close to the two members
of `b`, in the compact-open topology, for some sufficiently large `R`. This does not depend on the
representatives of the members of `b`; see `TauCeti.SymplecticForm.mem_breakingFilter_iff`. -/
noncomputable def breakingFilter (b : ω.BrokenModuliSpace H J K x₀ x₁) :
    Filter (ω.ConnectingModuliSpace H J K x₀ x₁) :=
  map (fun p ↦ Quotient.mk _ p.1) (breakingPairs ω H J K x₀ x₁ b.2.1.out.val b.2.2.out.val)

/-- Trajectories close to `u` and `v` have translates close to the translates of `u` and `v` by any
`e` and `e'`. -/
private theorem map_breakingPairs_le (u v : C(ℝ × ℝ, V)) (e e' : ℝ) :
    map (fun p ↦ (Quotient.mk _ p.1 : ω.ConnectingModuliSpace H J K x₀ x₁))
        (breakingPairs ω H J K x₀ x₁ u v) ≤
      map (fun p ↦ Quotient.mk _ p.1) (breakingPairs ω H J K x₀ x₁
        (translationFlow ((1, 0) : ℝ × ℝ) e u) (translationFlow ((1, 0) : ℝ × ℝ) e' v)) := by
  -- Translating by the mean of `e` and `e'` and changing `R` by half of their difference moves the
  -- two translates by `e` and by `e'`.
  let T := translationFlow (X := V) ((1, 0) : ℝ × ℝ)
  let φ (p : ω.connectingTrajectorySpace H J K x₀ x₁ × ℝ) :
      ω.connectingTrajectorySpace H J K x₀ x₁ × ℝ :=
    (⟨T ((e + e') / 2) p.1.val,
      isInvariant_translationFlow_connectingTrajectorySpace _ p.1.property⟩, p.2 + (e' - e) / 2)
  have hφ (p) : (Quotient.mk _ (φ p).1 : ω.ConnectingModuliSpace H J K x₀ x₁) = Quotient.mk _ p.1 :=
    ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.2 ⟨_, rfl⟩
  have hflow (d d' c c' : ℝ) (w : C(ℝ × ℝ, V)) (h : d + c = c' + d') :
      T d (T c w) = T c' (T d' w) := by
    rw [← Flow.map_add, ← Flow.map_add, h]
  have ht : Tendsto φ (breakingPairs ω H J K x₀ x₁ u v)
      (breakingPairs ω H J K x₀ x₁ (T e u) (T e' v)) := by
    obtain ⟨h₁, h₂, h₃⟩ := tendsto_breakingPairs (ω := ω) (H := H) (J := J) (K := K) (x₀ := x₀)
      (x₁ := x₁) u v
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (Tendsto.prodMk
      ((((T.continuous_toFun e).tendsto u).comp h₁).congr fun p ↦ ?_)
      ((((T.continuous_toFun e').tendsto v).comp h₂).congr fun p ↦ ?_)),
      tendsto_comap_iff.2 (tendsto_atTop_add_const_right _ _ h₃)⟩
    · exact hflow _ _ _ _ _ (by simp only [φ]; ring)
    · exact hflow _ _ _ _ _ (by simp only [φ]; ring)
  calc _ = map (fun p ↦ Quotient.mk _ p.1) (map φ (breakingPairs ω H J K x₀ x₁ u v)) :=
        (map_congr (.of_forall fun p ↦ (hφ p).symm)).trans map_map.symm
    _ ≤ _ := map_mono ht

/-- The filter of the classes converging to a broken trajectory, in terms of any representatives of
its members. -/
private theorem breakingFilter_eq_map {b : ω.BrokenModuliSpace H J K x₀ x₁}
    {u : ω.connectingTrajectorySpace H J K x₀ b.1} {v : ω.connectingTrajectorySpace H J K b.1 x₁}
    (hu : Quotient.mk _ u = b.2.1) (hv : Quotient.mk _ v = b.2.2) :
    breakingFilter b = map (fun p ↦ Quotient.mk _ p.1) (breakingPairs ω H J K x₀ x₁ u v) := by
  obtain ⟨e, he⟩ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1
    (hu.trans (Quotient.out_eq b.2.1).symm)
  obtain ⟨e', he'⟩ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1
    (hv.trans (Quotient.out_eq b.2.2).symm)
  have hinv {c : ℝ} {f g : C(ℝ × ℝ, V)} (h : translationFlow ((1, 0) : ℝ × ℝ) c f = g) :
      translationFlow ((1, 0) : ℝ × ℝ) (-c) g = f := by
    rw [← h, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  refine le_antisymm ?_ ?_
  · have h := map_breakingPairs_le (ω := ω) (H := H) (J := J) (K := K) (x₀ := x₀) (x₁ := x₁)
      b.2.1.out.val b.2.2.out.val e e'
    rwa [he, he'] at h
  · have h := map_breakingPairs_le (ω := ω) (H := H) (J := J) (K := K) (x₀ := x₀) (x₁ := x₁)
      u v (-e) (-e')
    rwa [hinv he, hinv he'] at h

/-- A set of classes belongs to the filter of a broken trajectory with members the classes of `u`
and `v` exactly when it contains the class of every trajectory whose translates by `-R` and `R` lie
in given neighbourhoods of `u` and `v`, for some sufficiently large `R`. -/
theorem mem_breakingFilter_iff {b : ω.BrokenModuliSpace H J K x₀ x₁}
    {u : ω.connectingTrajectorySpace H J K x₀ b.1} {v : ω.connectingTrajectorySpace H J K b.1 x₁}
    (hu : Quotient.mk _ u = b.2.1) (hv : Quotient.mk _ v = b.2.2)
    {s : Set (ω.ConnectingModuliSpace H J K x₀ x₁)} :
    s ∈ breakingFilter b ↔ ∃ U ∈ 𝓝 u.val, ∃ W ∈ 𝓝 v.val, ∃ ρ,
      ∀ w : ω.connectingTrajectorySpace H J K x₀ x₁, ∀ R ≥ ρ,
        translationFlow ((1, 0) : ℝ × ℝ) (-R) w.val ∈ U →
        translationFlow ((1, 0) : ℝ × ℝ) R w.val ∈ W → Quotient.mk _ w ∈ s := by
  rw [breakingFilter_eq_map hu hv, mem_map, breakingPairs,
    (((𝓝 u.val).basis_sets.prod (𝓝 v.val).basis_sets).comap _ |>.inf
      (atTop_basis.comap _)).mem_iff]
  constructor
  · rintro ⟨⟨⟨U, W⟩, ρ⟩, ⟨⟨hU, hW⟩, -⟩, h⟩
    exact ⟨U, hU, W, hW, ρ, fun w R hR hwU hwW ↦ h (a := (w, R)) ⟨⟨hwU, hwW⟩, hR⟩⟩
  · rintro ⟨U, hU, W, hW, ρ, h⟩
    exact ⟨⟨⟨U, W⟩, ρ⟩, ⟨⟨hU, hW⟩, trivial⟩, fun p hp ↦ h p.1 p.2 hp.2 hp.1.1 hp.1.2⟩

/-- The classes of trajectories whose translates by `-R` and `R`, as `R → ∞`, converge to the two
members of a broken trajectory converge to it. -/
theorem tendsto_mk_breakingFilter {b : ω.BrokenModuliSpace H J K x₀ x₁}
    {u : ω.connectingTrajectorySpace H J K x₀ b.1} {v : ω.connectingTrajectorySpace H J K b.1 x₁}
    (hu : Quotient.mk _ u = b.2.1) (hv : Quotient.mk _ v = b.2.2) {α : Type*} {l : Filter α}
    {w : α → ω.connectingTrajectorySpace H J K x₀ x₁} {R : α → ℝ} (hR : Tendsto R l atTop)
    (hwu : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (-R k) (w k).val) l (𝓝 u.val))
    (hwv : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (R k) (w k).val) l (𝓝 v.val)) :
    Tendsto (fun k ↦ Quotient.mk _ (w k)) l (breakingFilter b) := by
  intro s hs
  rw [mem_map]
  obtain ⟨U, hU, W, hW, ρ, h⟩ := (mem_breakingFilter_iff hu hv).1 hs
  filter_upwards [hwu hU, hwv hW, hR.eventually_ge_atTop ρ] with k hkU hkW hkR
  exact h (w k) (R k) hkR hkU hkW

/-- The filter of a broken trajectory has a basis of open sets: it contains the interiors of its
members. -/
theorem interior_mem_breakingFilter {b : ω.BrokenModuliSpace H J K x₀ x₁}
    {s : Set (ω.ConnectingModuliSpace H J K x₀ x₁)} (hs : s ∈ breakingFilter b) :
    interior s ∈ breakingFilter b := by
  have hu := Quotient.out_eq b.2.1
  have hv := Quotient.out_eq b.2.2
  obtain ⟨U, hU, W, hW, ρ, h⟩ := (mem_breakingFilter_iff hu hv).1 hs
  refine (mem_breakingFilter_iff hu hv).2 ⟨interior U, interior_mem_nhds.2 hU, interior W,
    interior_mem_nhds.2 hW, ρ, fun w R hR hwU hwW ↦ mem_interior_iff_mem_nhds.2 ?_⟩
  -- The conditions on the translates of `w` by `-R` and `R` are open, and the projection is open.
  refine mem_of_superset (ConnectingModuliSpace.isOpenMap_mk.image_mem_nhds
    (inter_mem (preimage_translationFlow_mem_nhds (mem_interior_iff_mem_nhds.1 hwU))
      (preimage_translationFlow_mem_nhds (mem_interior_iff_mem_nhds.1 hwW)))) ?_
  rintro _ ⟨w', ⟨hU', hW'⟩, rfl⟩
  exact h w' R hR hU' hW'

/-- If two families of trajectories do not have disjoint classes far out along their filters, then
along some filter the trajectories of the second family are translates of those of the first. -/
private theorem exists_neBot_eventually_translationFlow_eq {α β : Type*} {l : Filter α}
    {l' : Filter β} {w : α → ω.connectingTrajectorySpace H J K x₀ x₁}
    {w' : β → ω.connectingTrajectorySpace H J K x₀ x₁}
    (h : ¬ Disjoint (map (fun k ↦ (Quotient.mk _ (w k) : ω.ConnectingModuliSpace H J K x₀ x₁)) l)
      (map (fun k ↦ Quotient.mk _ (w' k)) l')) :
    ∃ (L : Filter (α × β)) (c : α × β → ℝ), L.NeBot ∧ L ≤ l ×ˢ l' ∧
      ∀ᶠ p in L, translationFlow ((1, 0) : ℝ × ℝ) (c p) (w p.1).val = (w' p.2).val := by
  have hc (p : α × β) : ∃ c : ℝ,
      (Quotient.mk _ (w' p.2) : ω.ConnectingModuliSpace H J K x₀ x₁) = Quotient.mk _ (w p.1) →
        translationFlow ((1, 0) : ℝ × ℝ) c (w p.1).val = (w' p.2).val := by
    by_cases hp : (Quotient.mk _ (w' p.2) : ω.ConnectingModuliSpace H J K x₀ x₁) =
      Quotient.mk _ (w p.1)
    · exact (ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.1 hp).imp fun _ h _ ↦ h
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose c hc using hc
  refine ⟨l ×ˢ l' ⊓ 𝓟 {p | Quotient.mk _ (w' p.2) = (Quotient.mk _ (w p.1) :
    ω.ConnectingModuliSpace H J K x₀ x₁)}, c, ⟨fun h₀ ↦ h ?_⟩, inf_le_left,
    mem_inf_of_right fun p hp ↦ hc p hp⟩
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (inf_principal_eq_bot.1 h₀)
  refine disjoint_of_disjoint_of_mem ?_ (image_mem_map hs) (image_mem_map ht)
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact hst (mk_mem_prod ha hb) hab

/-- The **compactified moduli space** of connecting trajectories in `K` from `x₀` to `x₁`: the
moduli space of connecting trajectories together with the once-broken trajectories, where the
classes of trajectories close to a broken trajectory `b`, in the sense of
`TauCeti.SymplecticForm.breakingFilter`, form the punctured neighbourhoods of `b`. Only trajectories
broken at one intermediate orbit are added, so the space is compact only when trajectories from
`x₀` to `x₁` break at most once; see
`TauCeti.SymplecticForm.compactSpace_compactifiedModuliSpace`. -/
abbrev CompactifiedModuliSpace (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (x₀ x₁ : ℝ → V) : Type _ :=
  AdjoinPoints (breakingFilter : ω.BrokenModuliSpace H J K x₀ x₁ → _)

end Defs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V}

section Hausdorff

variable (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
  (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
  (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)

include hH hHper hJ hJper hK hJt hx₀ hx₁

/-- **Different broken trajectories are separated.** Trajectories close to a once-broken trajectory
are not close to a different one, even after translation. -/
theorem disjoint_breakingFilter {b b' : ω.BrokenModuliSpace H J K x₀ x₁} (hbb' : b ≠ b') :
    Disjoint (breakingFilter b) (breakingFilter b') := by
  by_contra hcon
  obtain ⟨⟨x, hx, h₀, h₁⟩, p₀, p₁⟩ := b
  obtain ⟨⟨y, hy, h₀', h₁'⟩, p₀', p₁'⟩ := b'
  obtain ⟨u, rfl⟩ := Quotient.exists_rep p₀
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p₁
  obtain ⟨u', rfl⟩ := Quotient.exists_rep p₀'
  obtain ⟨v', rfl⟩ := Quotient.exists_rep p₁'
  rw [breakingFilter_eq_map (u := u) (v := v) rfl rfl,
    breakingFilter_eq_map (u := u') (v := v') rfl rfl] at hcon
  obtain ⟨l, c, hl, hle, hc⟩ := exists_neBot_eventually_translationFlow_eq hcon
  obtain ⟨hu, hv, -⟩ := tendsto_breakingPairs (ω := ω) (H := H) (J := J) (K := K) (x₀ := x₀)
    (x₁ := x₁) u.val v.val
  obtain ⟨hu', hv', -⟩ := tendsto_breakingPairs (ω := ω) (H := H) (J := J) (K := K) (x₀ := x₀)
    (x₁ := x₁) u'.val v'.val
  have h₁l := tendsto_fst.mono_left hle
  have h₂l := tendsto_snd.mono_left hle
  -- The trajectories of the first family also converge to the second broken trajectory.
  have hshift (d : _ × _ → ℝ) : ∀ᶠ p in l, translationFlow ((1, 0) : ℝ × ℝ) (d p) p.2.1.val =
      translationFlow ((1, 0) : ℝ × ℝ) (d p + c p) p.1.1.val :=
    hc.mono fun p hp ↦ by rw [Flow.map_add, hp]
  obtain ⟨rfl, ⟨e, he⟩, e', he'⟩ := exists_translationFlow_eq_and_of_tendsto hH hHper hJ hJper hK
    hJt hx₀ hx hx₁ h₀ h₁ hy h₀' h₁' (isConnectingTrajectory_val u) (isConnectingTrajectory_val v)
    (isConnectingTrajectory_val u') (isConnectingTrajectory_val v') (hu.comp h₁l) (hv.comp h₁l)
    ((hu'.comp h₂l).congr' (hshift _)) ((hv'.comp h₂l).congr' (hshift _))
  have h₂ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.2 ⟨e, he⟩
  have h₃ := ConnectingModuliSpace.mk_eq_mk_iff_translationFlow.2 ⟨e', he'⟩
  exact hbb' (by rw [h₂, h₃])

/-- **Broken trajectories are separated from connecting trajectories.** Trajectories from `x₀` to
`x₁` close to a once-broken trajectory are not close to any trajectory from `x₀` to `x₁`, even after
translation. -/
theorem disjoint_breakingFilter_nhds (hne : x₀ ≠ x₁) (b : ω.BrokenModuliSpace H J K x₀ x₁)
    (m : ω.ConnectingModuliSpace H J K x₀ x₁) : Disjoint (breakingFilter b) (𝓝 m) := by
  by_contra hcon
  obtain ⟨⟨x, hx, h₀, h₁⟩, p₀, p₁⟩ := b
  obtain ⟨u, rfl⟩ := Quotient.exists_rep p₀
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p₁
  obtain ⟨f, rfl⟩ := Quotient.exists_rep m
  rw [breakingFilter_eq_map (u := u) (v := v) rfl rfl,
    ← ConnectingModuliSpace.isOpenMap_mk.map_nhds_eq continuous_quotient_mk'.continuousAt] at hcon
  obtain ⟨l, c, hl, hle, hc⟩ := exists_neBot_eventually_translationFlow_eq (w' := id) hcon
  obtain ⟨hu, hv, -⟩ := tendsto_breakingPairs (ω := ω) (H := H) (J := J) (K := K) (x₀ := x₀)
    (x₁ := x₁) u.val v.val
  have h₁l := tendsto_fst.mono_left hle
  have hf : Tendsto (fun p ↦ translationFlow ((1, 0) : ℝ × ℝ) (c p) p.1.1.val) l (𝓝 f.val) :=
    ((continuous_subtypeVal.tendsto f).comp (tendsto_snd.mono_left hle)).congr'
      (hc.mono fun _ h ↦ h.symm)
  have hu' := isConnectingTrajectory_val u
  have hv' := isConnectingTrajectory_val v
  have hf' := isConnectingTrajectory_val f
  -- So `f` is a translate of `u` or of `v`, but these have other ends.
  have hends {z₀ z₁ : ℝ → V} (g : ω.connectingTrajectorySpace H J K z₀ z₁) (e : ℝ) :
      ω.IsConnectingTrajectory H J K z₀ z₁ (translationFlow ((1, 0) : ℝ × ℝ) e g.val) :=
    mem_connectingTrajectorySpace.1
      (isInvariant_translationFlow_connectingTrajectorySpace e g.property)
  rcases exists_translationFlow_eq_or_of_tendsto hH hHper hJ hJper hK hJt hx₀ hx hx₁ hx₀ hx₁ hu' hv'
    hf' (hf'.exists_apply_ne_apply_zero hne) (hu.comp h₁l) (hv.comp h₁l) hf with ⟨e, he⟩ | ⟨e, he⟩
  · exact h₁ (hf'.ends_unique (he ▸ hends u e)).2.symm
  · exact h₀ (hf'.ends_unique (he ▸ hends v e)).1

end Hausdorff

/-- **The compactified moduli space is Hausdorff.** Let `K` be a compact set on which `ω` tames `J`
and in which all one-periodic orbits are nondegenerate, for a Hamiltonian whose suspended vector
field is globally Lipschitz, and let `x₀ ≠ x₁` be orbits. Then the space of connecting trajectories
and once-broken trajectories in `K` from `x₀` to `x₁`, modulo translation, is Hausdorff. -/
theorem t2Space_compactifiedModuliSpace
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁) :
    T2Space (ω.CompactifiedModuliSpace H J K x₀ x₁) := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have := t2Space_connectingModuliSpace hH hHper hJ hJper hK hJt hL hnd hx₀ hx₁ hne
  exact AdjoinPoints.t2Space (fun _ _ ↦ interior_mem_breakingFilter)
    (fun _ _ ↦ disjoint_breakingFilter hH2 hHper hJ hJper hK hJt hx₀ hx₁)
    (disjoint_breakingFilter_nhds hH2 hHper hJ hJper hK hJt hx₀ hx₁ hne)

/-- **The compactified moduli space is compact.** Let `H` and `J` be smooth of period one in `t`,
with a globally Lipschitz suspended Hamiltonian vector field, and let `K` be a compact set on which
`ω` tames `J` and in which all one-periodic orbits are nondegenerate. Let `x₀ ≠ x₁` be orbits
between which trajectories break at most once: some function `μ` of loops increases by at least one
along every nonstationary connecting trajectory in `K` between orbits, and `μ x₁ < μ x₀ + 3`. If
there are finitely many once-broken trajectories in `K` from `x₀` to `x₁`, the space of connecting
trajectories and once-broken trajectories in `K` from `x₀` to `x₁`, modulo translation, is
compact. -/
theorem compactSpace_compactifiedModuliSpace
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    (hμx : μ x₁ < μ x₀ + 3) [Finite (ω.BrokenModuliSpace H J K x₀ x₁)] :
    CompactSpace (ω.CompactifiedModuliSpace H J K x₀ x₁) := by
  refine AdjoinPoints.compactSpace fun U hUo hU ↦ ?_
  refine isCompact_of_isClosed_of_forall_brokenModuliSpace hH hHper hJ hJper hK hJt hL hnd hx₀ hx₁
    hne μ hμ hμx (isOpen_iUnion hUo).isClosed_compl fun b ↦ ?_
  have hu := Quotient.out_eq b.2.1
  have hv := Quotient.out_eq b.2.2
  obtain ⟨A, hA, B, hB, ρ, h⟩ := (mem_breakingFilter_iff hu hv).1 (hU b)
  exact ⟨_, _, hu, hv, A, hA, B, hB, ρ, fun w R hR hwA hwB ↦
    notMem_compl_iff.2 (mem_iUnion.2 ⟨b, h w R hR hwA hwB⟩)⟩

end TauCeti.SymplecticForm

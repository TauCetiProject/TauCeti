/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Supported
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# One-cycles near a finite union of arcs

Let `γ a : I → X` be finitely many paths in a strongly locally contractible, completely regular
Hausdorff space, such that an interior point of one of them lies on no other and is passed only
once. They form a graph in `X`: the interiors of the arcs are disjoint and embedded, and only
endpoints may coincide. This file shows that the graph has a neighbourhood `U` in which every
singular `1`-cycle is homologous in `X` to a combination of the arcs
(`TauCeti.HurewiczOne.exists_isOpen_forall_exists_d_eq_sub_sum`); the homology can be taken in any
given open set containing the graph. No regularity of the arcs is needed, and `U` need not retract
onto the graph.

## The argument

Work modulo the boundaries and the chains of the arcs. Every point `v` of `U` is joined, by a short
path `h v`, to a point `γ a t` of the graph, and we let `L v` be the class of `h v` minus the part
of `γ a` from `0` to `t`. If a short path `β` runs from `v` to `w`, then `β + L w - L v` vanishes:
the points of the arcs near a point `z` of the graph are joined to `z` by short pieces of the arcs,
so `β`, `h v`, `h w` and two such pieces form a cycle in a contractible set, and what remains is the
difference of two initial pieces of arcs ending at the same point `z`. If `z` is interior to an arc
they are equal; otherwise each is constant or a whole arc. By subdivision `β + L w - L v` vanishes
for every path in `U`, so a cycle in `U` vanishes.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §2.1 (small chains) and
  Theorem 2A.1.
-/

public section

noncomputable section

open CategoryTheory Set Topology Uniformity unitInterval TauCeti.TopCat

universe u

namespace TauCeti.HurewiczOne

variable {ι : Type*} {X : Type u} [TopologicalSpace X]

/-- Near `x`, every point of the paths `γ a` in `O` is joined to `x` along the path inside `W`. -/
private theorem exists_isOpen_forall_uIcc_subset [T2Space X] [Finite ι]
    (γ : ι → C(I, X)) {x : X} {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧
      ∀ a t, γ a t ∈ O → ∃ t₀, γ a t₀ = x ∧ ∀ s ∈ uIcc t₀ t, γ a s ∈ W := by
  let N (a : ι) : Set I := ⋃ t₀ ∈ γ a ⁻¹' {x}, connectedComponentIn (γ a ⁻¹' interior W) t₀
  have hN (a) : IsOpen (N a) := isOpen_biUnion fun t₀ _ ↦
    (isOpen_interior.preimage (γ a).continuous).connectedComponentIn
  have hx : x ∈ interior W := mem_interior_iff_mem_nhds.2 hW
  refine ⟨interior W ∩ ⋂ a, (γ a '' (N a)ᶜ)ᶜ, isOpen_interior.inter (isOpen_iInter_of_finite
    fun a ↦ ((hN a).isClosed_compl.isCompact.image (γ a).continuous).isClosed.isOpen_compl),
    ⟨hx, mem_iInter.2 ?_⟩, fun y hy ↦ interior_subset hy.1, fun a t ht ↦ ?_⟩
  · rintro a ⟨s, hs, hsx⟩
    exact hs (mem_biUnion (x := s) hsx (mem_connectedComponentIn (by
      rw [mem_preimage, hsx]; exact hx)))
  · have ht' : t ∈ N a := by
      by_contra h
      exact mem_iInter.1 ht.2 a ⟨t, h, rfl⟩
    obtain ⟨t₀, ht₀, htc⟩ := mem_iUnion₂.1 ht'
    have ht₀x : γ a t₀ = x := ht₀
    refine ⟨t₀, ht₀x, fun s hs ↦ interior_subset (connectedComponentIn_subset
      (γ a ⁻¹' interior W) t₀ (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
        (mem_connectedComponentIn ?_) htc hs))⟩
    rw [mem_preimage, ht₀x]
    exact hx

/-- Points of a compact set `A` have path-connected neighbourhoods so small that the union of one
of them with two others meeting it lies in a single member of a given open cover. -/
private theorem exists_isPathConnected_subset [CompletelyRegularSpace X]
    [LocallyPathConnectedSpace X] {A : Set X} (hA : IsCompact A) {O : X → Set X}
    (hO : ∀ z, IsOpen (O z)) (hOz : ∀ z, z ∈ O z) :
    ∃ N : X → Set X, (∀ x, IsOpen (N x)) ∧ (∀ x, x ∈ N x) ∧ (∀ x, IsPathConnected (N x)) ∧
      ∀ x ∈ A, ∃ z, ∀ y, (N y ∩ N x).Nonempty → N y ⊆ O z := by
  obtain ⟨_, rfl⟩ := CompletelyRegularSpace.exists_uniformSpace (X := X)
  obtain ⟨V, hV, hVO⟩ := lebesgue_number_lemma hA hO fun z _ ↦ mem_iUnion.2 ⟨z, hOz z⟩
  obtain ⟨S, hS, hSV⟩ := comp3_mem_uniformity hV
  obtain ⟨S', hS', hsymm, hSS'⟩ := symm_of_uniformity hS
  have hb (x : X) : x ∈ interior (SetRel.ball S' x) :=
    mem_interior_iff_mem_nhds.2 (SetRel.ball_mem_nhds x hS')
  refine ⟨fun x ↦ pathComponentIn (interior (SetRel.ball S' x)) x,
    fun x ↦ isOpen_interior.pathComponentIn x, fun x ↦ mem_pathComponentIn_self (hb x),
    fun x ↦ isPathConnected_pathComponentIn (hb x), fun x hx ↦ ?_⟩
  have hsub (x y : X) (h : y ∈ pathComponentIn (interior (SetRel.ball S' x)) x) :
      (y, x) ∈ S' :=
    interior_subset (s := SetRel.ball S' x) (pathComponentIn_subset h)
  obtain ⟨z, hz⟩ := hVO x hx
  refine ⟨z, fun y ⟨v, hvy, hvx⟩ w hw ↦ hz (hSV ?_)⟩
  exact ⟨y, hSS' (hsub y w hw), v, hSS' (hsymm.symm _ _ (hsub y v hvy)), hSS' (hsub x v hvx)⟩

section Quotient

variable (k : Type u) [Ring k] (γ : ι → C(I, X))

/-- The boundary of the chain of a path is its endpoint minus its starting point. -/
private theorem d_pathChain_path {x y : X} (β : Path x y) :
    ((singularChains k).obj (TopCat.of X)).d 1 0
      (pathChain k (X := TopCat.of X) β.toContinuousMap) =
        pointChain k (X := TopCat.of X) y - pointChain k (X := TopCat.of X) x := by
  refine (singularChains_d_pathChain (X := TopCat.of X) β.toContinuousMap).trans ?_
  exact congrArg₂ (fun p q : X ↦ pointChain k (X := TopCat.of X) p -
    pointChain k (X := TopCat.of X) q) β.target β.source

/-- The boundaries and the chains of the arcs `γ a`. -/
private abbrev arcSpan : Submodule k (((singularChains k).obj (TopCat.of X)).X 1) :=
  boundaries₁ k (TopCat.of X) ⊔
    Submodule.span k (range fun a ↦ pathChain k (X := TopCat.of X) (γ a))

/-- The chain of a path, modulo boundaries and the chains of the arcs. -/
private def pathMk {x y : X} (β : Path x y) :
    ((singularChains k).obj (TopCat.of X)).X 1 ⧸ arcSpan k γ :=
  (arcSpan k γ).mkQ (pathChain k (X := TopCat.of X) β.toContinuousMap)

/-- An arc, as a path between its endpoints. -/
private abbrev arcPath (g : C(I, X)) : Path (g 0) (g 1) := ⟨g, rfl, rfl⟩

private theorem pathMk_subpath_add {x y : X} (β : Path x y) (r s t : I) :
    pathMk k γ (β.subpath r s) + pathMk k γ (β.subpath s t) = pathMk k γ (β.subpath r t) := by
  rw [← sub_eq_zero, pathMk, pathMk, pathMk, ← map_add, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left (pathChain_subpath_add_sub_mem_boundaries₁ k (X := TopCat.of X)
    β r s t)

private theorem pathMk_subpath_self {x y : X} (β : Path x y) (t : I) :
    pathMk k γ (β.subpath t t) = 0 := by
  rw [pathMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Path.subpath_self]
  exact Submodule.mem_sup_left (pathChain_const_mem_boundaries₁ k (X := TopCat.of X) (β t))

private theorem pathMk_arcPath_zero_one (a : ι) :
    pathMk k γ ((arcPath (γ a)).subpath 0 1) = 0 := by
  rw [pathMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Path.subpath_zero_one]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩)

/-- Two initial pieces of arcs ending at the same point agree modulo boundaries and arcs. -/
private theorem pathMk_arcPath_eq_of_eq
    (hγ : ∀ a a' t t', 0 < t → t < 1 → γ a' t' = γ a t → a' = a ∧ t' = t)
    {a a' : ι} {t t' : I} (h : γ a' t' = γ a t) :
    pathMk k γ ((arcPath (γ a')).subpath 0 t') = pathMk k γ ((arcPath (γ a)).subpath 0 t) := by
  -- The initial piece ending at an endpoint is constant or the whole arc.
  have hend (b : ι) (s : I) (hs : ¬(0 < s ∧ s < 1)) :
      pathMk k γ ((arcPath (γ b)).subpath 0 s) = 0 := by
    rcases eq_or_ne s 0 with rfl | h0
    · exact pathMk_subpath_self k γ _ 0
    · obtain rfl : s = 1 := by
        by_contra h1
        exact hs ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
      exact pathMk_arcPath_zero_one k γ b
  by_cases ht : 0 < t ∧ t < 1
  · obtain ⟨rfl, rfl⟩ := hγ a a' t t' ht.1 ht.2 h
    rfl
  by_cases ht' : 0 < t' ∧ t' < 1
  · obtain ⟨rfl, rfl⟩ := hγ a' a t' t ht'.1 ht'.2 h.symm
    rfl
  rw [hend a t ht, hend a' t' ht']

/-- **Short paths are determined by their endpoints.** Let `v` and `w` be joined to the points
`γ a t` and `γ a' t'` by paths in a contractible set `W`, and let the arcs `γ a` and `γ a'` be
joined to a common point `z` inside `W`. Then a path in `W` from `v` to `w` differs from the
difference of the resulting paths to the initial points of the arcs by boundaries and arcs. -/
private theorem pathMk_add_sub_sub_eq_zero
    (hγ : ∀ a a' t t', 0 < t → t < 1 → γ a' t' = γ a t → a' = a ∧ t' = t)
    {W : Set X} [ContractibleSpace W] {a a' : ι} {t t' t₀ t₀' : I} {v w : X}
    (hz : γ a' t₀' = γ a t₀) (ht : ∀ s ∈ uIcc t₀ t, γ a s ∈ W)
    (ht' : ∀ s ∈ uIcc t₀' t', γ a' s ∈ W) (β : Path v w) (hβ : ∀ s, β s ∈ W)
    (g : Path v (γ a t)) (hg : ∀ s, g s ∈ W) (g' : Path w (γ a' t')) (hg' : ∀ s, g' s ∈ W) :
    pathMk k γ β + (pathMk k γ g' - pathMk k γ ((arcPath (γ a')).subpath 0 t')) -
      (pathMk k γ g - pathMk k γ ((arcPath (γ a)).subpath 0 t)) = 0 := by
  have hsub (b : ι) {r s : I} (hs : ∀ q ∈ uIcc r s, γ b q ∈ W) (q : I) :
      (arcPath (γ b)).subpath r s q ∈ W := by
    obtain ⟨q', hq', h⟩ := (Path.range_subpath (arcPath (γ b)) r s).subset (mem_range_self q)
    exact h ▸ hs q' hq'
  let P {x y : X} (δ : Path x y) := pathChain k (X := TopCat.of X) δ.toContinuousMap
  have hP {x y : X} (δ : Path x y) (hδ : ∀ s, δ s ∈ W) : P δ ∈ singularChainsIn k W 1 :=
    pathChain_mem_singularChainsIn _ hδ
  have hd {x y : X} (δ : Path x y) : ((singularChains k).obj (TopCat.of X)).d 1 0 (P δ) =
      pointChain k (X := TopCat.of X) y - pointChain k (X := TopCat.of X) x :=
    d_pathChain_path k δ
  obtain ⟨c, -, hc⟩ := exists_mem_singularChainsIn_d_eq (k := k) (S := W) (n := 0)
    (z := P β + P g' - P ((arcPath (γ a')).subpath t₀' t') - P g +
      P ((arcPath (γ a)).subpath t₀ t))
    (add_mem (sub_mem (sub_mem (add_mem (hP β hβ) (hP g' hg')) (hP _ (hsub a' ht'))) (hP g hg))
      (hP _ (hsub a ht)))
    (by
      simp only [map_add, map_sub, hd]
      have : (arcPath (γ a')) t₀' = (arcPath (γ a)) t₀ := hz
      rw [this]
      change _ + (pointChain k (X := TopCat.of X) (γ a' t') - _) -
        (pointChain k (X := TopCat.of X) (γ a' t') - _) -
        (pointChain k (X := TopCat.of X) (γ a t) - _) +
        (pointChain k (X := TopCat.of X) (γ a t) - _) = _
      abel)
  have h := (Submodule.Quotient.mk_eq_zero (arcSpan k γ)).2
    (Submodule.mem_sup_left (mem_boundaries₁ c hc))
  rw [← Submodule.mkQ_apply] at h
  simp only [map_add, map_sub] at h
  change pathMk k γ β + pathMk k γ g' - pathMk k γ ((arcPath (γ a')).subpath t₀' t') -
    pathMk k γ g + pathMk k γ ((arcPath (γ a)).subpath t₀ t) = 0 at h
  rw [← pathMk_subpath_add k γ _ 0 t₀' t', ← pathMk_subpath_add k γ _ 0 t₀ t,
    pathMk_arcPath_eq_of_eq k γ hγ hz, ← h]
  abel

end Quotient

variable (k : Type u) [Ring k]

/-- A function on points whose differences compute the paths of an open cover computes all paths
in the union. -/
private theorem pathMk_add_sub_eq_zero (γ : ι → C(I, X)) {κ : Type*} {N : κ → Set X}
    (hN : ∀ i, IsOpen (N i))
    (L : X → ((singularChains k).obj (TopCat.of X)).X 1 ⧸ arcSpan k γ)
    (hL : ∀ i {v w : X} (β : Path v w), (∀ s, β s ∈ N i) → pathMk k γ β + L w - L v = 0)
    {v w : X} (β : Path v w) (hβ : ∀ s, β s ∈ ⋃ i, N i) : pathMk k γ β + L w - L v = 0 := by
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i ↦ β ⁻¹' N i) (fun i ↦ (hN i).preimage β.continuous)
    (fun s _ ↦ by simpa using hβ s)
  have key (m : ℕ) : pathMk k γ (β.subpath 0 (t m)) + L (β (t m)) - L v = 0 := by
    induction m with
    | zero => rw [ht0, pathMk_subpath_self, β.source, zero_add, sub_self]
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht m
      have h := hL i (β.subpath (t m) (t (m + 1))) fun s ↦ by
        obtain ⟨q, hq, h⟩ := (Path.range_subpath β _ _).subset (mem_range_self s)
        rw [uIcc_of_le (htm m.le_succ)] at hq
        exact h ▸ hi hq
      rw [← pathMk_subpath_add k γ β 0 (t m) (t (m + 1))]
      refine Eq.trans ?_ ((congrArg₂ (· + ·) ih h).trans (add_zero 0))
      abel
  have h := key n
  have hone : pathMk k γ (β.subpath 0 1) = pathMk k γ β := by
    rw [pathMk, pathMk, Path.subpath_zero_one]
    rfl
  rwa [hn n le_rfl, hone, β.target] at h

/-- The points of the arcs have open neighbourhoods `N q`, and there is a function `L` on `X` whose
differences compute, modulo boundaries and arcs, the paths in each `N q`. -/
private theorem exists_isOpen_exists_pathMk_add_sub_eq_zero [T2Space X] [CompletelyRegularSpace X]
    [StronglyLocallyContractibleSpace X] [Finite ι] (γ : ι → C(I, X))
    (hγ : ∀ a a' t t', 0 < t → t < 1 → γ a' t' = γ a t → a' = a ∧ t' = t) :
    ∃ (N : ι × I → Set X) (L : X → ((singularChains k).obj (TopCat.of X)).X 1 ⧸ arcSpan k γ),
      (∀ q, IsOpen (N q)) ∧ (∀ q, γ q.1 q.2 ∈ N q) ∧
        ∀ q {v w : X} (β : Path v w), (∀ s, β s ∈ N q) → pathMk k γ β + L w - L v = 0 := by
  classical
  choose W hW hWc using fun x : X ↦ (contractible_basis x).ex_mem
  choose O hO hOz hOW hOγ using fun x ↦ exists_isOpen_forall_uIcc_subset γ (hW x)
  have hA : IsCompact (⋃ a, range (γ a)) :=
    isCompact_iUnion fun a ↦ isCompact_range (γ a).continuous
  obtain ⟨N, hN, hxN, hNc, hNO⟩ := exists_isPathConnected_subset hA hO hOz
  have hmem (p : ι × I) : γ p.1 p.2 ∈ ⋃ a, range (γ a) := mem_iUnion.2 ⟨p.1, mem_range_self _⟩
  let U := ⋃ p : ι × I, N (γ p.1 p.2)
  -- Every point of `U` is joined to a point of an arc by a short path.
  have hsnap (v : U) : ∃ p : ι × I, ∃ g : Path (v : X) (γ p.1 p.2),
      ∀ s, g s ∈ N (γ p.1 p.2) := by
    obtain ⟨p, hp⟩ := mem_iUnion.1 v.property
    have := (hNc (γ p.1 p.2)).joinedIn _ hp _ (hxN _)
    exact ⟨p, this.somePath, this.somePath_mem⟩
  choose p g hg using hsnap
  let L (v : X) : ((singularChains k).obj (TopCat.of X)).X 1 ⧸ arcSpan k γ :=
    if hv : v ∈ U then pathMk k γ (g ⟨v, hv⟩) -
      pathMk k γ ((arcPath (γ (p ⟨v, hv⟩).1)).subpath 0 (p ⟨v, hv⟩).2) else 0
  refine ⟨fun q ↦ N (γ q.1 q.2), L, fun q ↦ hN _, fun q ↦ hxN _, fun q v w β hβ ↦ ?_⟩
  have hvN : v ∈ N (γ q.1 q.2) := by simpa using hβ 0
  have hwN : w ∈ N (γ q.1 q.2) := by simpa using hβ 1
  have hv : v ∈ U := mem_iUnion.2 ⟨q, hvN⟩
  have hw : w ∈ U := mem_iUnion.2 ⟨q, hwN⟩
  obtain ⟨z, hz⟩ := hNO _ (hmem q)
  have hvO := hz _ ⟨v, by simpa using hg ⟨v, hv⟩ 0, hvN⟩
  have hwO := hz _ ⟨w, by simpa using hg ⟨w, hw⟩ 0, hwN⟩
  obtain ⟨t₀, ht₀, ht⟩ := hOγ z _ _ (hvO (hxN _))
  obtain ⟨t₀', ht₀', ht'⟩ := hOγ z _ _ (hwO (hxN _))
  have := hWc z
  simp only [L, dite_eq_left hv, dite_eq_left hw]
  exact pathMk_add_sub_sub_eq_zero k γ hγ (ht₀'.trans ht₀.symm) ht ht' β
    (fun s ↦ hOW z (hz _ ⟨v, hvN, hvN⟩ (hβ s))) _ (fun s ↦ hOW z (hvO (hg _ s))) _
    (fun s ↦ hOW z (hwO (hg _ s)))

/-- Every cycle near the union of the arcs is a combination of the arcs up to a boundary in `X`. -/
private theorem exists_isOpen_forall_mem_boundaries₁_sup_span [T2Space X] [CompletelyRegularSpace X]
    [StronglyLocallyContractibleSpace X] [Finite ι] (γ : ι → C(I, X))
    (hγ : ∀ a a' t t', 0 < t → t < 1 → γ a' t' = γ a t → a' = a ∧ t' = t) :
    ∃ U : Set X, IsOpen U ∧ (⋃ a, range (γ a)) ⊆ U ∧
      ∀ y ∈ singularChainsIn k U 1, ((singularChains k).obj (TopCat.of X)).d 1 0 y = 0 →
        y ∈ boundaries₁ k (TopCat.of X) ⊔
          Submodule.span k (range fun a ↦ pathChain k (X := TopCat.of X) (γ a)) := by
  obtain ⟨N, L, hN, hγN, hL⟩ := exists_isOpen_exists_pathMk_add_sub_eq_zero k γ hγ
  refine ⟨⋃ q, N q, isOpen_iUnion hN, iUnion_subset fun a ↦ range_subset_iff.2 fun t ↦
    mem_iUnion.2 ⟨(a, t), hγN _⟩, fun y hy hdy ↦ ?_⟩
  obtain ⟨y, rfl⟩ := mem_singularChainsIn_iff.1 hy
  -- The function `L`, extended to `0`-chains, computes all chains supported in `U`.
  let Λ : ((singularChains k).obj (TopCat.of X)).X 0 →ₗ[k]
      ((singularChains k).obj (TopCat.of X)).X 1 ⧸ arcSpan k γ :=
    chainsDesc fun v ↦ L (TopCat.toSSetObj₀Equiv v)
  have hΛ (v : X) : Λ (pointChain k (X := TopCat.of X) v) = L v := by
    refine (chainsDesc_simplexChain_one _ _).trans ?_
    rw [Equiv.apply_symm_apply]
  let j := ((singularChains k).map (TopCat.ofHom (ContinuousMap.subtypeVal (⋃ q, N q)))).f 1
  have hzero : ((arcSpan k γ).mkQ + Λ ∘ₗ (((singularChains k).obj (TopCat.of X)).d 1 0).hom) ∘ₗ
      j.hom = 0 := by
    refine singularChains_linearMap_ext fun s ↦ ?_
    let β : Path (source₁ s : X) (target₁ s : X) := (path₁ s).map continuous_subtypeVal
    have h := pathMk_add_sub_eq_zero k γ hN L hL β fun r ↦ (path₁ s r).property
    have hs : j (simplexChain s 1) = pathChain k (X := TopCat.of X) β.toContinuousMap := by
      refine (congrArg (fun r ↦ j (simplexChain r 1)) (simplex₁_path₁ s).symm).trans ?_
      exact singularChains_map_f_pathChain _ _
    refine Eq.trans ?_ h
    rw [LinearMap.comp_apply, hs, LinearMap.add_apply, LinearMap.comp_apply,
      d_pathChain_path, map_sub, hΛ, hΛ, add_sub_assoc]
    rfl
  have h : (arcSpan k γ).mkQ (j y) +
      Λ (((singularChains k).obj (TopCat.of X)).d 1 0 (j y)) = 0 := LinearMap.congr_fun hzero y
  rw [hdy, map_zero, add_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).1 h

/-- **One-cycles near a finite union of arcs are combinations of the arcs.** Let `γ a : I → X` be
finitely many paths in a strongly locally contractible, completely regular Hausdorff space, such
that an interior point of one of them lies on no other and is passed only once, and let `G` be an
open set containing them. Then their union has an open neighbourhood `U ⊆ G` such that every
singular `1`-cycle supported in `U` is a linear combination of the chains of the paths `γ a`, up to
the boundary of a `2`-chain supported in `G`. -/
theorem exists_isOpen_forall_exists_d_eq_sub_sum [T2Space X] [CompletelyRegularSpace X]
    [StronglyLocallyContractibleSpace X] [Fintype ι] (γ : ι → C(I, X))
    (hγ : ∀ a a' t t', 0 < t → t < 1 → γ a' t' = γ a t → a' = a ∧ t' = t) {G : Set X}
    (hG : IsOpen G) (hγG : ∀ a t, γ a t ∈ G) :
    ∃ U ⊆ G, IsOpen U ∧ (∀ a t, γ a t ∈ U) ∧
      ∀ y ∈ singularChainsIn k U 1, ((singularChains k).obj (TopCat.of X)).d 1 0 y = 0 →
        ∃ c : ι → k, ∃ w ∈ singularChainsIn k G 2,
          ((singularChains k).obj (TopCat.of X)).d 2 1 w =
            y - ∑ a, c a • pathChain k (X := TopCat.of X) (γ a) := by
  have := hG.stronglyLocallyContractibleSpace
  let γG (a : ι) : C(I, G) := ⟨fun t ↦ ⟨γ a t, hγG a t⟩, by fun_prop⟩
  obtain ⟨U, hU, hγU, hUy⟩ := exists_isOpen_forall_mem_boundaries₁_sup_span k γG
    fun a a' t t' h₀ h₁ h ↦ hγ a a' t t' h₀ h₁ (congrArg Subtype.val h)
  refine ⟨Subtype.val '' U, Subtype.coe_image_subset G U, hG.isOpenMap_subtypeVal U hU,
    fun a t ↦ ⟨γG a t, hγU (mem_iUnion.2 ⟨a, mem_range_self t⟩), rfl⟩, fun y hy hdy ↦ ?_⟩
  -- The cycle `y` comes from a cycle of the subspace `G` supported in `U`.
  obtain ⟨e, rfl⟩ := mem_singularChainsIn_iff.1 hy
  have hUG (u : Subtype.val '' U) : (u : X) ∈ G := Subtype.coe_image_subset G U u.property
  let f : C(Subtype.val '' U, G) := ⟨fun u ↦ ⟨u, hUG u⟩, by fun_prop⟩
  have hf : ((singularChains k).map (TopCat.ofHom (ContinuousMap.subtypeVal G))).f 1
      (((singularChains k).map (TopCat.ofHom f)).f 1 e) =
      ((singularChains k).map (TopCat.ofHom (ContinuousMap.subtypeVal (Subtype.val '' U)))).f 1
        e := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]
    rfl
  have hfU (u : Subtype.val '' U) : f u ∈ U := by
    obtain ⟨v, hv, hvu⟩ := u.property
    exact (Subtype.ext hvu : v = f u) ▸ hv
  have hmem := hUy _ (map_f_mem_singularChainsIn_of_forall f hfU e)
    (singularChains_map_subtypeVal_f_injective G 0 (by
      rw [← HomologicalComplex.Hom.comm_apply, hf, hdy, map_zero]))
  obtain ⟨_, ⟨w, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hz
  refine ⟨c, _, mem_singularChainsIn_iff.2 ⟨w, rfl⟩, ?_⟩
  have hpath (a : ι) : ((singularChains k).map (TopCat.ofHom (ContinuousMap.subtypeVal G))).f 1
      (pathChain k (X := TopCat.of G) (γG a)) = pathChain k (X := TopCat.of X) (γ a) :=
    singularChains_map_f_pathChain _ _
  rw [HomologicalComplex.Hom.comm_apply, ← hf, ← hwz, map_add, map_sum, eq_sub_iff_add_eq]
  simp only [map_smul, hpath]

end TauCeti.HurewiczOne

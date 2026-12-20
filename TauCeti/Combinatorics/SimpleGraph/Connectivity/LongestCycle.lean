/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Separator
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Intersections of longest cycles

This file establishes intersection bounds for two longest cycles in a graph: any two longest cycles
in a `2`-vertex-connected finite graph share at least one vertex, two longest cycles meeting in a
single vertex make that vertex a cut vertex, two longest cycles meeting in two vertices make that
pair separate every other vertex of the first cycle from every other vertex of the second, and any
two longest cycles in a `3`-vertex-connected finite graph share at least three vertices.

## Main results

* `SimpleGraph.not_disjoint_of_longest_cycles`: any two longest cycles in a `2`-vertex-connected
  finite graph share at least one vertex.
* `SimpleGraph.isCutVertex_of_longest_cycles_inter_singleton`: if two longest cycles meet in a
  single vertex `x`, then `x` is a cut vertex.
* `SimpleGraph.isSeparator_of_longest_cycles_inter_two`: if two longest cycles meet in exactly
  two vertices `u` and `v`, then `{u, v}` separates every other vertex of the first cycle from
  every other vertex of the second.
* `SimpleGraph.three_le_card_inter_of_longest_cycles`: any two longest cycles in a
  `3`-vertex-connected finite graph share at least three vertices.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Chapter 3, Exercise 19.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Longest cycles in two-connected graphs -/

/-- Two vertex-disjoint longest cycles cannot exist in a `2`-vertex-connected finite graph: the
two connecting paths and the longer arcs of each cycle give a longer cycle. -/
theorem not_disjoint_of_longest_cycles [Finite V] (hG : G.IsVertexConnected 2)
    {u w : V} {c : G.Walk u u} {d : G.Walk w w} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (z : V) (e : G.Walk z z), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (z : V) (e : G.Walk z z), e.IsCycle → e.length ≤ d.length) :
    ¬ c.support.Disjoint d.support := by
  classical
  intro hdisj
  obtain ⟨a, b, P, ha', hb', hP, hint', hdisjP⟩ :=
    hG.exists_disjoint_paths (k := 2) (A := c.support.toFinset) (B := d.support.toFinset)
      (by rw [hc.card_support_toFinset]; have := hc.three_le_length; omega)
      (by rw [hd.card_support_toFinset]; have := hd.three_le_length; omega)
  have ha : ∀ i, a i ∈ c.support := fun i ↦ List.mem_toFinset.1 (ha' i)
  have hb : ∀ i, b i ∈ d.support := fun i ↦ List.mem_toFinset.1 (hb' i)
  have hint : ∀ i, ∀ x ∈ (P i).support, x ≠ a i → x ≠ b i → x ∉ c.support ∧ x ∉ d.support := by
    intro i x hx hxa hxb
    simpa only [List.mem_toFinset] using hint' i x hx hxa hxb
  have ha01 : a 0 ≠ a 1 := by
    intro h
    have h0 : a 0 ∈ (P 0).support := (P 0).start_mem_support
    have h1 : a 0 ∈ (P 1).support := by rw [h]; exact (P 1).start_mem_support
    exact hdisjP (by decide) h0 h1
  have hb01 : b 0 ≠ b 1 := by
    intro h
    have h0 : b 0 ∈ (P 0).support := (P 0).end_mem_support
    have h1 : b 0 ∈ (P 1).support := by rw [h]; exact (P 1).end_mem_support
    exact hdisjP (by decide) h0 h1
  obtain ⟨C₁, C₂, hC₁, hC₂, hCsum, hC₁c, hC₂c, -, -⟩ :=
    hc.exists_two_paths (ha 0) (ha 1) ha01
  obtain ⟨D₁, D₂, hD₁, hD₂, hDsum, hD₁d, hD₂d, -, -⟩ :=
    hd.exists_two_paths (hb 0) (hb 1) hb01
  -- Choose the longer arc of each cycle.
  wlog hClen : C₂.length ≤ C₁.length generalizing C₁ C₂
  · exact this C₂ C₁ hC₂ hC₁ (by omega) hC₂c hC₁c (by omega)
  wlog hDlen : D₂.length ≤ D₁.length generalizing D₁ D₂
  · exact this D₂ D₁ hD₂ hD₁ (by omega) hD₂d hD₁d (by omega)
  have hcd : ∀ z, z ∈ c.support → z ∈ d.support → False := fun z hz hz' ↦ hdisj hz hz'
  -- Vertices of the connecting paths other than their ends lie on neither cycle.
  have hPint : ∀ i, ∀ z ∈ (P i).support, (z ∉ c.support ∧ z ∉ d.support) ∨
      z = a i ∨ z = b i := by
    intro i z hz
    by_cases h1 : z = a i
    · exact .inr (.inl h1)
    by_cases h2 : z = b i
    · exact .inr (.inr h2)
    exact .inl (hint i z hz h1 h2)
  -- The two `a 0 ⇝ b 1` paths `C₁ ++ P 1` and `P 0 ++ D₁` are internally disjoint, so gluing them
  -- into `(C₁ ++ P 1) ++ (P 0 ++ D₁)⁻¹` gives a cycle longer than `c` or `d`.
  have hAB : ∀ z ∈ (C₁.append (P 1)).support, z ∈ ((P 0).append D₁).support →
      z = a 0 ∨ z = b 1 := by
    intro z hzA hzB
    rw [Walk.mem_support_append_iff] at hzA hzB
    rcases hzA with hzC | hzP1
    · have hzc : z ∈ c.support := hC₁c z hzC
      rcases hzB with hzP0 | hzD
      · rcases hPint 0 z hzP0 with ⟨hnc, -⟩ | h | h
        · exact (hnc hzc).elim
        · exact .inl h
        · subst h; exact (hcd _ hzc (hb 0)).elim
      · exact (hcd z hzc (hD₁d z hzD)).elim
    · rcases hzB with hzP0 | hzD
      · exact (hdisjP (by decide) hzP0 hzP1).elim
      · have hzd : z ∈ d.support := hD₁d z hzD
        rcases hPint 1 z hzP1 with ⟨-, hnd⟩ | h | h
        · exact (hnd hzd).elim
        · exact (hcd _ (h ▸ ha 1) hzd).elim
        · exact .inr h
  have hApath : (C₁.append (P 1)).IsPath :=
    hC₁.append_of_inter (hP 1) fun z hzC hzP ↦ by
      have hzc := hC₁c z hzC
      rcases hPint 1 z hzP with ⟨hnc, -⟩ | h | h
      · exact (hnc hzc).elim
      · exact h
      · exact (hcd _ hzc (h ▸ hb 1)).elim
  have hBpath : ((P 0).append D₁).IsPath :=
    (hP 0).append_of_inter hD₁ fun z hzP hzD ↦ by
      have hzd := hD₁d z hzD
      rcases hPint 0 z hzP with ⟨-, hnd⟩ | h | h
      · exact (hnd hzd).elim
      · exact (hcd _ (h ▸ ha 0) hzd).elim
      · exact h
  have hP0 : 0 < (P 0).length :=
    Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne fun h ↦ hcd (a 0) (ha 0) (h ▸ hb 0))
  have hP1 : 0 < (P 1).length :=
    Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne fun h ↦ hcd (a 1) (ha 1) (h ▸ hb 1))
  have hC1pos : 0 < C₁.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne ha01)
  have hD1pos : 0 < D₁.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hb01)
  have hcycle : ((C₁.append (P 1)).append ((P 0).append D₁).reverse).IsCycle :=
    hApath.isCycle_append_reverse_of_internallyDisjoint hBpath
      (Walk.internallyDisjoint_def.2 hAB) (by
      simp only [Walk.length_append]
      omega)
  have hle1 := hmax _ _ hcycle
  have hle2 := hmax' _ _ hcycle
  simp only [Walk.length_append, Walk.length_reverse] at hle1 hle2
  omega

/-- If two longest cycles meet in a single vertex `x`, then `x` is a cut vertex. -/
theorem isCutVertex_of_longest_cycles_inter_singleton {a b x : V}
    {c : G.Walk a a} {d : G.Walk b b} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length)
    (hx : x ∈ c.support ∧ x ∈ d.support)
    (hinter : ∀ z ∈ c.support, z ∈ d.support → z = x) :
    G.IsCutVertex x := by
  classical
  let c' : G.Walk x x := c.rotate x hx.1
  let d' : G.Walk x x := d.rotate x hx.2
  have hc' : c'.IsCycle := hc.rotate hx.1
  have hd' : d'.IsCycle := hd.rotate hx.2
  have hmax_c : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c'.length :=
    fun w e he ↦ by simpa [c', Walk.length_rotate] using hmax w e he
  have hmax_d : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d'.length :=
    fun w e he ↦ by simpa [d', Walk.length_rotate] using hmax' w e he
  have hinter' : ∀ z ∈ c'.support, z ∈ d'.support → z = x := fun z hzc hzd ↦
    hinter z ((Walk.mem_support_rotate_iff c x hx.1).1 hzc)
      ((Walk.mem_support_rotate_iff d x hx.2).1 hzd)
  have hy₀ : c'.snd ∈ c'.support := c'.getVert_mem_support 1
  have hy₀x : c'.snd ≠ x := (c'.adj_snd hc'.not_nil).ne'
  have hz₀ : d'.snd ∈ d'.support := d'.getVert_mem_support 1
  have hz₀x : d'.snd ≠ x := (d'.adj_snd hd'.not_nil).ne'
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨c'.snd, d'.snd, hy₀x, hz₀x,
    ⟨(c'.takeUntil c'.snd hy₀).reverse.append (d'.takeUntil d'.snd hz₀)⟩, fun q₀ ↦ ?_⟩
  by_contra hq₀
  obtain ⟨y, ⟨hy, hyx⟩, z, ⟨hz, hzx⟩, p, hp, hsub, hint⟩ :=
    q₀.exists_isPath_interior_notMem
      (A := {w | w ∈ c'.support ∧ w ≠ x}) (B := {w | w ∈ d'.support ∧ w ≠ x})
      ⟨hy₀, hy₀x⟩ ⟨hz₀, hz₀x⟩
  have hpx : x ∉ p.support := fun h ↦ hq₀ (hsub h)
  have hpc : ∀ w ∈ p.support, w ∈ c'.support → w = y := by
    intro w hw hwc
    by_contra hwy
    have hwx : w ≠ x := fun h ↦ hpx (h ▸ hw)
    have hwz : w ≠ z := fun h ↦ hwx (hinter' w hwc (h ▸ hz))
    exact (hint w hw hwy hwz).1 ⟨hwc, hwx⟩
  have hpd : ∀ w ∈ p.support, w ∈ d'.support → w = z := by
    intro w hw hwd
    by_contra hwz
    have hwx : w ≠ x := fun h ↦ hpx (h ▸ hw)
    have hwy : w ≠ y := fun h ↦ hwx (hinter' w (h ▸ hy) hwd)
    exact (hint w hw hwy hwz).2 ⟨hwd, hwx⟩
  have hp1 : 0 < p.length :=
    Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne fun h ↦ hyx (hinter' y hy (h ▸ hz)))
  -- Gluing any arc `C : x ⇝ y` of `c'`, the bridge `p : y ⇝ z`, and the reverse of any arc
  -- `D : x ⇝ z` of `d'` produces a cycle of length `C.length + p.length + D.length`.
  have hcyc : ∀ {C : G.Walk x y} {D : G.Walk x z}, C.IsPath → D.IsPath →
      (∀ w ∈ C.support, w ∈ c'.support) → (∀ w ∈ D.support, w ∈ d'.support) →
      ((C.append p).append D.reverse).IsCycle := by
    intro C D hC hD hCc hDd
    have hCp : (C.append p).IsPath :=
      hC.append_of_inter hp fun w hw hwp ↦ hpc w hwp (hCc w hw)
    have hintCD : (C.append p).InternallyDisjoint D :=
      Walk.internallyDisjoint_def.2 fun w hw1 hw2 ↦ by
        rw [Walk.mem_support_append_iff] at hw1
        rcases hw1 with hwc | hwp
        · exact .inl (hinter' w (hCc w hwc) (hDd w hw2))
        · exact .inr (hpd w hwp (hDd w hw2))
    refine hCp.isCycle_append_reverse_of_internallyDisjoint hD hintCD ?_
    simp only [Walk.length_append]
    have h1 : 0 < C.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hyx.symm)
    have h2 : 0 < D.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hzx.symm)
    omega
  have hcycU := hcyc (hc'.isPath_takeUntil hy)
    ((Walk.isPath_reverse_iff _).2 (hd'.isPath_dropUntil hz hzx.symm))
    (fun _ hw ↦ Walk.support_takeUntil_subset_support c' hy hw)
    (fun _ hw ↦ Walk.support_dropUntil_subset_support d' hz
      (by rwa [Walk.support_reverse, List.mem_reverse] at hw))
  have hcycW := hcyc ((Walk.isPath_reverse_iff _).2 (hc'.isPath_dropUntil hy hyx.symm))
    (hd'.isPath_takeUntil hz)
    (fun _ hw ↦ Walk.support_dropUntil_subset_support c' hy
      (by rwa [Walk.support_reverse, List.mem_reverse] at hw))
    (fun _ hw ↦ Walk.support_takeUntil_subset_support d' hz hw)
  have hleU := hmax_c _ _ hcycU
  have hleW := hmax_d _ _ hcycW
  simp only [Walk.length_append, Walk.length_reverse] at hleU hleW
  have hcs := Walk.length_takeUntil_add_length_dropUntil c' hy
  have hds := Walk.length_takeUntil_add_length_dropUntil d' hz
  omega

/-! ### Longest cycles meeting in two vertices -/

/-- Gluing a path `P₁ : x ⇝ v`, the reverse of `S : u ⇝ v`, a path `R₁ : u ⇝ y`, and the
reverse of a bridge `p : x ⇝ y` produces a cycle of length
`P₁.length + S.length + R₁.length + p.length`. -/
private theorem isCycle_of_bridge_arcs {u v x y : V}
    {P₁ : G.Walk x v} {S : G.Walk u v} {R₁ : G.Walk u y} {p : G.Walk x y}
    (hP₁ : P₁.IsPath) (hS : S.IsPath) (hR₁ : R₁.IsPath) (hp : p.IsPath)
    (huP₁ : u ∉ P₁.support) (hvR₁ : v ∉ R₁.support)
    (hP₁S : ∀ w ∈ P₁.support, w ∈ S.support → w = u ∨ w = v)
    (hP₁R₁ : ∀ w ∈ P₁.support, w ∈ R₁.support → w = u ∨ w = v)
    (hSR₁ : ∀ w ∈ S.support, w ∈ R₁.support → w = u ∨ w = v)
    (hpclean : ∀ w ∈ p.support, w ∈ P₁.support ∨ w ∈ S.support ∨ w ∈ R₁.support → w = x ∨ w = y)
    (hP₁len : 1 ≤ P₁.length) (hSlen : 1 ≤ S.length) (hR₁len : 1 ≤ R₁.length) :
    (((P₁.append S.reverse).append R₁).append p.reverse).IsCycle := by
  have hA : (P₁.append S.reverse).IsPath :=
    hP₁.append_of_inter ((Walk.isPath_reverse_iff _).2 hS) fun w hw1 hw2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw2
      exact (hP₁S w hw1 hw2).resolve_left fun h ↦ huP₁ (h ▸ hw1)
  have hZ : ((P₁.append S.reverse).append R₁).IsPath :=
    hA.append_of_inter hR₁ fun w hw1 hw2 ↦ by
      rw [Walk.mem_support_append_iff] at hw1
      rcases hw1 with hwP | hwS
      · exact (hP₁R₁ w hwP hw2).elim (fun h ↦ (huP₁ (h ▸ hwP)).elim)
          (fun h ↦ (hvR₁ (h ▸ hw2)).elim)
      · rw [Walk.support_reverse, List.mem_reverse] at hwS
        exact (hSR₁ w hwS hw2).resolve_right fun h ↦ hvR₁ (h ▸ hw2)
  refine hZ.isCycle_append_reverse_of_internallyDisjoint hp
    (Walk.internallyDisjoint_def.2 fun w hwZ hwp ↦ ?_) ?_
  · refine hpclean w hwp ?_
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.support_reverse, List.mem_reverse] at hwZ
    tauto
  · simp only [Walk.length_append, Walk.length_reverse]
    omega

/-- A bridge between the interiors of arcs `P` and `R` of two longest cycles of length `L`
meeting only in `u` and `v` yields two cycles whose lengths sum to `2L + 2|p|`, contradicting
maximality. -/
private theorem false_of_bridge_other_cycle {u v x y : V}
    {P Q R S : G.Walk u v} {p : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath) (hS : S.IsPath) (hp : p.IsPath)
    (hx : x ∈ P.interior) (hy : y ∈ R.interior)
    (hPQ : P.InternallyDisjoint Q)
    (hPR : P.InternallyDisjoint R)
    (hPS : P.InternallyDisjoint S)
    (hQR : Q.InternallyDisjoint R)
    (hRS : R.InternallyDisjoint S)
    (hpclean : ∀ w ∈ p.support,
      w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support ∨ w ∈ S.support → w = x ∨ w = y)
    (hQlen : 1 ≤ Q.length) (hSlen : 1 ≤ S.length)
    {L : ℕ} (hL : P.length + Q.length = L) (hL' : R.length + S.length = L)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ L) : False := by
  classical
  obtain ⟨hxP, hxu, hxv⟩ := Walk.mem_interior.1 hx
  obtain ⟨hyR, hyu, hyv⟩ := Walk.mem_interior.1 hy
  have hxy : x ≠ y := fun h ↦
    (Walk.internallyDisjoint_def.1 hPR x hxP (h ▸ hyR)).elim hxu hxv
  have hp1 : 1 ≤ p.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hxy)
  -- First cycle: `P[x..v] ++ S⁻¹ ++ R[u..y] ++ p⁻¹`.
  have hcyc1 : ((((P.dropUntil x hxP).append S.reverse).append (R.takeUntil y hyR)).append
      p.reverse).IsCycle := by
    refine isCycle_of_bridge_arcs (hP.dropUntil hxP) hS (hR.takeUntil hyR) hp
      (hP.start_notMem_support_dropUntil hxP hxu)
      (R.endpoint_notMem_support_takeUntil hR hyR hyv.symm)
      (fun w hw1 hw2 ↦ Walk.internallyDisjoint_def.1 hPS w
        (Walk.support_dropUntil_subset_support P hxP hw1) hw2)
      (fun w hw1 hw2 ↦ Walk.internallyDisjoint_def.1 hPR w
        (Walk.support_dropUntil_subset_support P hxP hw1)
        (Walk.support_takeUntil_subset_support R hyR hw2))
      (fun w hw1 hw2 ↦ Walk.internallyDisjoint_def.1 hRS.symm w hw1
        (Walk.support_takeUntil_subset_support R hyR hw2))
      (fun w hwp hw ↦ hpclean w hwp (by
        rcases hw with h | h | h
        · exact .inl (Walk.support_dropUntil_subset_support P hxP h)
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (Walk.support_takeUntil_subset_support R hyR h)))))
      (Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hxv)) hSlen
      (Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hyu.symm))
  -- Second cycle: `P[u..x]⁻¹ ++ Q ++ R[y..v]⁻¹ ++ p⁻¹`.
  have hcyc2 : (((((P.takeUntil x hxP).reverse).append Q).append
      (R.dropUntil y hyR).reverse).append p.reverse).IsCycle := by
    have hcyc2' := isCycle_of_bridge_arcs
      ((Walk.isPath_reverse_iff _).2 (hP.takeUntil hxP))
      ((Walk.isPath_reverse_iff _).2 hQ)
      ((Walk.isPath_reverse_iff _).2 (hR.dropUntil hyR))
      hp
      (by
        rw [Walk.support_reverse, List.mem_reverse]
        exact P.endpoint_notMem_support_takeUntil hP hxP hxv.symm)
      (by
        rw [Walk.support_reverse, List.mem_reverse]
        exact hR.start_notMem_support_dropUntil hyR hyu)
      (fun w hw1 hw2 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw1 hw2
        exact (Walk.internallyDisjoint_def.1 hPQ w
          (Walk.support_takeUntil_subset_support P hxP hw1) hw2).symm)
      (fun w hw1 hw2 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw1 hw2
        exact (Walk.internallyDisjoint_def.1 hPR w
          (Walk.support_takeUntil_subset_support P hxP hw1)
          (Walk.support_dropUntil_subset_support R hyR hw2)).symm)
      (fun w hw1 hw2 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw1 hw2
        exact (Walk.internallyDisjoint_def.1 hQR w hw1
          (Walk.support_dropUntil_subset_support R hyR hw2)).symm)
      (fun w hwp hw ↦ hpclean w hwp (by
        rcases hw with h | h | h
        · rw [Walk.support_reverse, List.mem_reverse] at h
          exact .inl (Walk.support_takeUntil_subset_support P hxP h)
        · rw [Walk.support_reverse, List.mem_reverse] at h
          exact .inr (.inl h)
        · rw [Walk.support_reverse, List.mem_reverse] at h
          exact .inr (.inr (.inl (Walk.support_dropUntil_subset_support R hyR h)))))
      (by
        rw [Walk.length_reverse]
        exact Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hxu.symm))
      (by rwa [Walk.length_reverse])
      (by
        rw [Walk.length_reverse]
        exact Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne hyv))
    simpa only [Walk.reverse_reverse] using hcyc2'
  have hle1 := hmax _ _ hcyc1
  have hle2 := hmax _ _ hcyc2
  simp only [Walk.length_append, Walk.length_reverse] at hle1 hle2
  have hsP := Walk.length_takeUntil_add_length_dropUntil P hxP
  have hsR := Walk.length_takeUntil_add_length_dropUntil R hyR
  omega

/-- **Two longest cycles meeting in exactly two vertices.** If two longest cycles meet exactly in
two vertices `u` and `v`, then `{u, v}` separates every other vertex of the first cycle from
every other vertex of the second. -/
theorem isSeparator_of_longest_cycles_inter_two
    {a b u v x y : V} {c : G.Walk a a} {d : G.Walk b b} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length)
    (hu : u ∈ c.support ∧ u ∈ d.support) (hv : v ∈ c.support ∧ v ∈ d.support) (huv : u ≠ v)
    (hinter : ∀ w ∈ c.support, w ∈ d.support → w = u ∨ w = v)
    (hx : x ∈ c.support) (hxu : x ≠ u) (hxv : x ≠ v)
    (hy : y ∈ d.support) (hyu : y ≠ u) (hyv : y ≠ v) :
    G.IsSeparator x y {u, v} := by
  classical
  rw [isSeparator_iff]
  refine ⟨by simp [hxu, hxv], by simp [hyu, hyv], fun q₀ ↦ ?_⟩
  by_contra hq₀
  push Not at hq₀
  obtain ⟨P, Q, hP, hQ, hPQlen, hPc, hQc, hPQc, hPQ⟩ := hc.exists_two_paths hu.1 hv.1 huv
  obtain ⟨R, S, hR, hS, hRSlen, hRd, hSd, hRSd, hRS⟩ := hd.exists_two_paths hu.2 hv.2 huv
  have hcross : ∀ {X Y : G.Walk u v}, (∀ w ∈ X.support, w ∈ c.support) →
      (∀ w ∈ Y.support, w ∈ d.support) → X.InternallyDisjoint Y :=
    fun hX hY ↦ Walk.internallyDisjoint_def.2 fun w hw hw' ↦ hinter w (hX w hw) (hY w hw')
  have hPR := hcross hPc hRd
  have hPS := hcross hPc hSd
  have hQR := hcross hQc hRd
  have hQS := hcross hQc hSd
  have hcd := hmax _ _ hd
  have hdc := hmax' _ _ hc
  have hPlen : 1 ≤ P.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne huv)
  have hQlen : 1 ≤ Q.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne huv)
  have hRlen : 1 ≤ R.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne huv)
  have hSlen : 1 ≤ S.length := Walk.not_nil_iff_lt_length.1 (Walk.not_nil_of_ne huv)
  have hL : P.length + Q.length = c.length := hPQlen
  have hL' : R.length + S.length = c.length := by omega
  let A : Set V := {w | w ∈ P.interior ∨ w ∈ Q.interior}
  let B : Set V := {w | w ∈ R.interior ∨ w ∈ S.interior}
  have hxA₀ : x ∈ A := (hPQc x hx).imp
    (fun h ↦ Walk.mem_interior.2 ⟨h, hxu, hxv⟩) (fun h ↦ Walk.mem_interior.2 ⟨h, hxu, hxv⟩)
  have hyB₀ : y ∈ B := (hRSd y hy).imp
    (fun h ↦ Walk.mem_interior.2 ⟨h, hyu, hyv⟩) (fun h ↦ Walk.mem_interior.2 ⟨h, hyu, hyv⟩)
  obtain ⟨x', hxA, y', hyB, p, hp, hsub, hint⟩ :=
    q₀.exists_isPath_interior_notMem (A := A) (B := B) hxA₀ hyB₀
  have hpclean : ∀ w ∈ p.support,
      w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support ∨ w ∈ S.support → w = x' ∨ w = y' := by
    intro w hw hwPQRS
    have hwu : w ≠ u := fun h ↦ hq₀ w (hsub hw) (by simp [h])
    have hwv : w ≠ v := fun h ↦ hq₀ w (hsub hw) (by simp [h])
    by_contra hne
    push Not at hne
    have hnot := hint w hw hne.1 hne.2
    rcases hwPQRS with h | h | h | h
    · exact hnot.1 (Or.inl (Walk.mem_interior.2 ⟨h, hwu, hwv⟩))
    · exact hnot.1 (Or.inr (Walk.mem_interior.2 ⟨h, hwu, hwv⟩))
    · exact hnot.2 (Or.inl (Walk.mem_interior.2 ⟨h, hwu, hwv⟩))
    · exact hnot.2 (Or.inr (Walk.mem_interior.2 ⟨h, hwu, hwv⟩))
  rcases hxA with hx' | hx' <;> rcases hyB with hy' | hy'
  · exact false_of_bridge_other_cycle hP hQ hR hS hp hx' hy' hPQ hPR hPS hQR hRS hpclean
      hQlen hSlen hL hL' hmax
  · exact false_of_bridge_other_cycle hP hQ hS hR hp hx' hy' hPQ hPS hPR hQS hRS.symm
      (fun w hw h ↦ hpclean w hw (by tauto)) hQlen hRlen hL (by omega) hmax
  · exact false_of_bridge_other_cycle hQ hP hR hS hp hx' hy' hPQ.symm hQR hQS hPR hRS
      (fun w hw h ↦ hpclean w hw (by tauto)) hPlen hSlen (by omega) hL' hmax
  · exact false_of_bridge_other_cycle hQ hP hS hR hp hx' hy' hPQ.symm hQS hQR hPS hRS.symm
      (fun w hw h ↦ hpclean w hw (by tauto)) hPlen hRlen (by omega) (by omega) hmax

/-- **Godsil–Royle, Chapter 3, Exercise 19.** Any two longest cycles in a `3`-vertex-connected
finite graph share at least three vertices. -/
theorem three_le_card_inter_of_longest_cycles [Finite V] [DecidableEq V]
    (hG : G.IsVertexConnected 3) {u v : V} {c : G.Walk u u} {d : G.Walk v v}
    (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length) :
    3 ≤ #(c.support.toFinset ∩ d.support.toFinset) := by
  have h2conn : G.IsVertexConnected 2 := hG.anti (by exact_mod_cast (by omega : 2 ≤ 3))
  set I := c.support.toFinset ∩ d.support.toFinset
  by_contra hlt
  push Not at hlt
  rcases (by omega : #I = 0 ∨ #I = 1 ∨ #I = 2) with h0 | h1 | h2
  · exact not_disjoint_of_longest_cycles h2conn hc hd hmax hmax'
      (List.disjoint_left.2 fun z hzc hzd ↦ by
        have : z ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 hzc, List.mem_toFinset.2 hzd⟩
        rw [Finset.card_eq_zero.1 h0] at this
        exact notMem_empty z this)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    have hxI : x ∈ I := by rw [hx]; exact mem_singleton_self x
    have hxc : x ∈ c.support := List.mem_toFinset.1 (mem_inter.1 hxI).1
    have hxd : x ∈ d.support := List.mem_toFinset.1 (mem_inter.1 hxI).2
    refine (isVertexConnected_two_iff.1 h2conn).2.2 x
      (isCutVertex_of_longest_cycles_inter_singleton hc hd hmax hmax' ⟨hxc, hxd⟩ fun z hzc hzd ↦ ?_)
    have hzI : z ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 hzc, List.mem_toFinset.2 hzd⟩
    rw [hx, mem_singleton] at hzI
    exact hzI
  · obtain ⟨x, y, hxy, hI⟩ := Finset.card_eq_two.1 h2
    have hxI : x ∈ I := by rw [hI]; simp
    have hyI : y ∈ I := by rw [hI]; simp
    obtain ⟨a, ha, haI⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := I)
      (t := c.support.toFinset)
      (by rw [hc.card_support_toFinset]; have := hc.three_le_length; omega)
    obtain ⟨b, hb, hbI⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := I)
      (t := d.support.toFinset)
      (by rw [hd.card_support_toFinset]; have := hd.three_le_length; omega)
    rw [hI, mem_insert, mem_singleton, not_or] at haI hbI
    have hsep := isSeparator_of_longest_cycles_inter_two hc hd hmax hmax'
      ⟨List.mem_toFinset.1 (mem_inter.1 hxI).1, List.mem_toFinset.1 (mem_inter.1 hxI).2⟩
      ⟨List.mem_toFinset.1 (mem_inter.1 hyI).1, List.mem_toFinset.1 (mem_inter.1 hyI).2⟩
      hxy
      (fun w hwc hwd ↦ by
        have hwI : w ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 hwc, List.mem_toFinset.2 hwd⟩
        rw [hI] at hwI
        simpa using hwI)
      (List.mem_toFinset.1 ha) haI.1 haI.2 (List.mem_toFinset.1 hb) hbI.1 hbI.2
    obtain ⟨q, hq⟩ := isVertexReachable_iff_exists_walk.1 (hG.isVertexReachable a b)
      (s := {x, y}) (by rw [Set.encard_pair hxy]; exact_mod_cast (by omega : 2 < 3))
      hsep.left_notMem hsep.right_notMem
    obtain ⟨w, hw, hwxy⟩ := hsep.exists_mem_support q
    exact hq w hw hwxy

end SimpleGraph

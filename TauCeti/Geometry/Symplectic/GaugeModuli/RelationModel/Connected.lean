/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.SO3
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Manifold.Algebra.CommutatorProduct
import TauCeti.Geometry.Manifold.NormalForm.Submersion
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Manifold
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.RepresentationTheory.SU2.ConjugacyClasses
import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne
import TauCeti.Topology.Algebra.Group.CommutatorProduct
import TauCeti.Topology.Algebra.Group.Preconnected
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Connected.Clopen

/-!
# The twisted `SU(2)` relation set is connected

The twisted relation set `TauCeti.relationSet 2 (-1) g` consists of the tuples
`(A₁, B₁, …, A_g, B_g)` in `SU(2)` with `⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = -1`. This file proves that it is
connected for `g ≥ 1` (`TauCeti.GaugeModuli.isConnected_relationSet_two_neg_one`); it is empty for
`g = 0`. Its image under the double cover, the set `TauCeti.relationSetSO3 (-1) g` of the `SO(3)`
holonomies with `w₂ ≠ 0`, is therefore connected as well
(`TauCeti.GaugeModuli.isConnected_relationSetSO3_neg_one`), and so are the quotients of both sets by
simultaneous conjugation.

**Proof.** The proof is by induction on `g`. For `g = 1` the relation set is a single conjugation
orbit of the connected group `SU(2)`. For the inductive step, write `F` for the commutator product
of genus `g ≥ 1`, and consider the solutions `(x, a, b)` of `F(x) ⁅a, b⁆ = -1`.

* The commutator product is open at every tuple with a noncommuting pair: the trace-free centralizer
  of such a tuple of `SU(2)` vanishes, so the commutator product is a submersion there
  (`TauCeti.GaugeModuli.map_nhds_commutatorProduct`).
* The pairs `(a, b)` with `⁅a, b⁆ ≠ -1` form a connected set, since `⁅a, b⁆ = -1` forces `a` to have
  trace `0`.
* Over these pairs `F(x) ≠ 1`, so the projection `(x, a, b) ↦ (a, b)` is open, and it is closed
  since `SU(2)` is compact. Its fibre over `(1, 1)` is the relation set of genus `g`, which is
  connected by induction. One connected fibre is enough for an open and closed map onto a connected
  space (`IsOpenMap.preconnectedSpace_of_isClosedMap`), so the solutions with `⁅a, b⁆ ≠ -1` form a
  connected set.
* These solutions are dense among all solutions: where `⁅a, b⁆ = -1` one has `F(x) = 1`, a value
  which `F` does not take on any open set, and `⁅·, ·⁆` is open at `(a, b)`.

## Main results

* `TauCeti.GaugeModuli.map_nhds_commutatorProduct`: the commutator product of `SU(r)` is open at
  every tuple with vanishing trace-free centralizer.
* `TauCeti.GaugeModuli.isPreconnected_relationSet_two_neg_one`,
  `TauCeti.GaugeModuli.isConnected_relationSet_two_neg_one`: connectedness of the twisted `SU(2)`
  relation set.
* `TauCeti.GaugeModuli.isPreconnected_relationSetSO3_neg_one`,
  `TauCeti.GaugeModuli.isConnected_relationSetSO3_neg_one`: connectedness of the `SO(3)` relation
  set of class `w₂ ≠ 0`.
* `TauCeti.GaugeModuli.instPreconnectedSpaceRelationModuliTwoNegOne`,
  `TauCeti.GaugeModuli.instPreconnectedSpaceRelationModuliSO3NegOne`: connectedness of the moduli
  spaces.

## References

* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607 (components of spaces of representations of surface groups and
  the obstruction class `w₂`).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (connectedness of the moduli spaces by equivariant
  Morse theory).
-/

public section

open Filter Matrix Set Topology
open scoped commutatorElement
open scoped ContDiff Manifold

namespace TauCeti

namespace GaugeModuli

/-! ### The commutator product is open at irreducible tuples -/

section Openness

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The commutator product is open at a tuple with vanishing trace-free centralizer.** If the only
trace-free matrix commuting with every entry of the tuple `x` in `SU(r)` is `0`, then the ordered
commutator product `SU(r)^{2g} → SU(r)` maps the neighbourhoods of `x` onto the neighbourhoods of
its value, since it is a submersion at `x`. -/
theorem map_nhds_commutatorProduct {r g : ℕ}
    {x : Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ}
    (hcent : ∀ Y : Matrix (Fin r) (Fin r) ℂ, (∀ j, Commute Y ((x j).1 : Matrix (Fin r) (Fin r) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin r) (Fin r) ℂ)) → Y.trace = 0 → Y = 0) :
    map (commutatorProduct g) (𝓝 x) = 𝓝 (commutatorProduct g x) := by
  have hsm := ((contMDiff_commutatorProduct (G := specialUnitaryGroup (Fin r) ℂ)
    (I := specialUnitaryGroup.model (Fin r) ℂ) (n := ∞) g).contMDiffOn
      |>.isSubmersionAt_iff_surjective_mfderiv isOpen_univ (mem_univ x) (by simp)).2
    (isRegularPoint_iff.1 (isRegularPoint_commutatorProduct hcent))
  obtain ⟨V, hV, hxV, himage⟩ := hsm.exists_isOpen_forall_isOpen_image
  refine le_antisymm (continuous_commutatorProduct g).continuousAt fun s hs ↦ ?_
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 (mem_map.1 hs)
  exact mem_of_superset ((himage _ inter_subset_right (ht.inter hV)).mem_nhds
    ⟨x, ⟨hxt, hxV⟩, rfl⟩) (image_subset_iff.2 fun y hy ↦ hts hy.1)

end Openness

variable {g : ℕ}

/-- In `SU(2)`, the trace-free centralizer of a tuple with a noncommuting pair vanishes: a nonzero
trace-free `2 × 2` matrix is not scalar, so its centralizer is commutative. -/
private theorem eq_zero_of_commute_of_not_commute {x : Fin g → SU2 × SU2}
    (hx : ∃ j, ¬Commute (x j).1 (x j).2) (Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hY : ∀ j, Commute Y ((x j).1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Commute Y ((x j).2 : Matrix (Fin 2) (Fin 2) ℂ)) (htr : Y.trace = 0) : Y = 0 := by
  obtain ⟨j, hj⟩ := hx
  by_contra h0
  refine hj (Subtype.ext ?_)
  refine (commute_of_commute_fin_two ?_ (hY j).1 (hY j).2).eq
  rintro ⟨c, rfl⟩
  have hc : c = 0 := by simpa [Matrix.trace_fin_two, ← two_mul] using htr
  exact h0 (by simp [hc])

/-- The commutator product of `SU(2)` is open at every tuple with a noncommuting pair. -/
private theorem map_nhds_commutatorProduct_of_not_commute {x : Fin g → SU2 × SU2}
    (hx : ∃ j, ¬Commute (x j).1 (x j).2) :
    map (commutatorProduct g) (𝓝 x) = 𝓝 (commutatorProduct g x) :=
  map_nhds_commutatorProduct (eq_zero_of_commute_of_not_commute hx)

/-- A tuple with nontrivial commutator product has a noncommuting pair. -/
private theorem exists_not_commute_of_commutatorProduct_ne_one {G : Type*} [Group G]
    {x : Fin g → G × G} (hx : commutatorProduct g x ≠ 1) : ∃ j, ¬Commute (x j).1 (x j).2 := by
  by_contra! h
  refine hx ?_
  rw [commutatorProduct_apply]
  exact List.prod_eq_one fun a ha ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    exact commutatorElement_eq_one_iff_commute.2 (h j)

/-- The commutator `SU(2) × SU(2) → SU(2)` is open at every noncommuting pair. -/
private theorem map_nhds_commutatorElement {p : SU2 × SU2} (hp : ¬Commute p.1 p.2) :
    map (fun q : SU2 × SU2 ↦ ⁅q.1, q.2⁆) (𝓝 p) = 𝓝 ⁅p.1, p.2⁆ := by
  have h := map_nhds_commutatorProduct_of_not_commute (x := fun _ : Fin 1 ↦ p) ⟨0, hp⟩
  have hnhds : map (fun (q : SU2 × SU2) (_ : Fin 1) ↦ q) (𝓝 p) = 𝓝 fun _ ↦ p :=
    (Homeomorph.funUnique (Fin 1) (SU2 × SU2)).symm.map_nhds_eq p
  have hone (q : SU2 × SU2) : commutatorProduct 1 (fun _ ↦ q) = ⁅q.1, q.2⁆ := by
    simp [commutatorProduct_apply]
  simpa only [← hnhds, Filter.map_map, Function.comp_def, hone] using h

/-- `SU(2)` has a noncommuting pair. -/
private theorem exists_not_commute_SU2 : ∃ a b : SU2, ¬Commute a b := by
  by_contra! h
  exact SU2.center_ne_top ((Subgroup.eq_top_iff' _).2 fun a ↦
    Subgroup.mem_center_iff.2 fun b ↦ h b a)

/-- In positive genus, the tuples of `SU(2)` with nontrivial commutator product are dense. Tuples
whose first pair does not commute are dense, and near such a tuple the commutator product is open,
so it is not locally constant. -/
private theorem dense_setOf_commutatorProduct_ne_one (hg : 1 ≤ g) :
    Dense {x : Fin g → SU2 × SU2 | commutatorProduct g x ≠ 1} := by
  obtain ⟨a, b, hab⟩ := exists_not_commute_SU2
  have : Nontrivial SU2 := ⟨a, 1, fun ha ↦ hab (ha ▸ Commute.one_left b)⟩
  have hd : Dense {x : Fin g → SU2 × SU2 | ¬Commute (x ⟨0, hg⟩).1 (x ⟨0, hg⟩).2} :=
    (dense_setOf_not_commute ⟨a, b, hab⟩).preimage (isOpenMap_eval (⟨0, hg⟩ : Fin g))
  refine dense_closure.1 (hd.mono fun x hx ↦ ?_)
  by_cases h1 : commutatorProduct g x = 1
  · have hne : (𝓝[≠] (1 : SU2)).NeBot := inferInstance
    have hfreq : ∃ᶠ y in map (commutatorProduct g) (𝓝 x), y ≠ 1 := by
      rw [map_nhds_commutatorProduct_of_not_commute ⟨_, hx⟩, h1]
      exact frequently_mem_iff_neBot.2 hne
    exact mem_closure_iff_frequently.2 (frequently_map.1 hfreq)
  · exact subset_closure h1

/-! ### Pairs with commutator different from `-1` -/

/-- The element `-1` of `SU(2)`. -/
private noncomputable abbrev negOne : SU2 := SU2.torusExp Real.pi

private theorem negOne_ne_one : negOne ≠ 1 := fun h ↦ by
  have := congrArg (fun u : SU2 ↦ (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [SU2.coe_torusExp_pi] at this
  norm_num at this

private theorem mem_relationSet_neg_one_iff {x : Fin g → SU2 × SU2} :
    x ∈ relationSet 2 (-1) g ↔ commutatorProduct g x = negOne := by
  rw [mem_relationSet, ← Subtype.coe_inj, SU2.coe_torusExp_pi, neg_one_smul]

private theorem commute_negOne (u : SU2) : Commute negOne u :=
  Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, SU2.coe_torusExp_pi, neg_one_mul, mul_neg_one])

/-- If `⁅a, b⁆ = -1` in `SU(2)`, then `a` is conjugate to `-a`, so its trace vanishes. -/
private theorem trace_eq_zero_of_commutatorElement_eq {a b : SU2} (h : ⁅a, b⁆ = negOne) :
    (a : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
  have hab : a = negOne * (b * a * b⁻¹) := by rw [← h, commutatorElement_def]; group
  have htr := congrArg (fun u : SU2 ↦ (u : Matrix (Fin 2) (Fin 2) ℂ).trace) hab
  have hconj : ((b * a * b⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (a : Matrix (Fin 2) (Fin 2) ℂ).trace :=
    (SU2.trace_eq_of_isConj (isConj_iff.2 ⟨b, rfl⟩)).symm
  simp only [Submonoid.coe_mul, SU2.coe_torusExp_pi, neg_mul, one_mul, trace_neg] at htr hconj
  rw [hconj] at htr
  exact self_eq_neg.1 htr

/-- The pairs `(a, b)` in `SU(2)` with `⁅a, b⁆ ≠ -1` form a preconnected set. The conjugacy angle of
`a` can be moved to `0` or `π` through elements of nonzero trace, which keeps `⁅a, b⁆ ≠ -1`. Then
`a = ±1` is central, so `b` and then `a` can be moved to `1`. -/
private theorem isPreconnected_setOf_commutatorElement_ne :
    IsPreconnected {p : SU2 × SU2 | ⁅p.1, p.2⁆ ≠ negOne} := by
  refine isPreconnected_of_forall (1, 1) fun ⟨a, b⟩ hab ↦ ?_
  obtain ⟨θ, hθ, hconj⟩ := SU2.exists_isConj_torusExp_mem_Icc a
  obtain ⟨h, hh⟩ := isConj_iff.1 hconj.symm
  -- An interval from `θ` to an end point of `[0, π]` which meets `π / 2` at most in `θ`.
  obtain ⟨J, e, hJ, hθJ, heJ, he, hJθ⟩ : ∃ (J : Set ℝ) (e : ℝ), IsPreconnected J ∧ θ ∈ J ∧ e ∈ J ∧
      (∀ u, Commute (SU2.torusExp e) u) ∧ ∀ s ∈ J, Real.cos s = 0 → s = θ := by
    have hcos {s : ℝ} (hs : s ∈ Icc 0 Real.pi) (h0 : Real.cos s = 0) : s = Real.pi / 2 :=
      Real.injOn_cos hs ⟨by positivity, by linarith [Real.pi_pos]⟩ (by simp [h0])
    rcases le_total θ (Real.pi / 2) with hle | hle
    · refine ⟨Icc 0 θ, 0, isPreconnected_Icc, ⟨hθ.1, le_rfl⟩, ⟨le_rfl, hθ.1⟩, fun u ↦ ?_,
        fun s hs h0 ↦ le_antisymm hs.2 (hcos ⟨hs.1, hs.2.trans hθ.2⟩ h0 ▸ hle)⟩
      rw [SU2.torusExp_zero]
      exact Commute.one_left u
    · exact ⟨Icc θ Real.pi, Real.pi, isPreconnected_Icc, ⟨le_rfl, hθ.2⟩, ⟨hθ.2, le_rfl⟩,
        commute_negOne, fun s hs h0 ↦ le_antisymm (hcos ⟨hθ.1.trans hs.1, hs.2⟩ h0 ▸ hle) hs.1⟩
  have hne {u v : SU2} (huv : Commute u v) : ⁅u, v⁆ ≠ negOne := by
    rw [commutatorElement_eq_one_iff_commute.2 huv]
    exact negOne_ne_one.symm
  -- The three pieces of the connected set joining `(a, b)` to `(1, 1)`.
  let S₁ : Set (SU2 × SU2) := (fun s ↦ (h * SU2.torusExp s * h⁻¹, b)) '' J
  let S₂ : Set (SU2 × SU2) := range fun v : SU2 ↦ (SU2.torusExp e, v)
  let S₃ : Set (SU2 × SU2) := range fun u : SU2 ↦ (u, 1)
  have hS₁ : IsPreconnected S₁ := hJ.image _ (by
    have := SU2.continuous_torusExp
    fun_prop)
  have hS₂ : IsPreconnected S₂ := isPreconnected_range (by fun_prop)
  have hS₃ : IsPreconnected S₃ := isPreconnected_range (by fun_prop)
  refine ⟨S₁ ∪ (S₂ ∪ S₃), ?_, .inr (.inr ⟨1, rfl⟩), .inl ⟨θ, hθJ, by simp [hh]⟩,
    hS₁.union (SU2.torusExp e, b) ⟨e, heJ, ?_⟩ (.inl ⟨b, rfl⟩)
      (hS₂.union (SU2.torusExp e, 1) ⟨1, rfl⟩ ⟨_, rfl⟩ hS₃)⟩
  · rintro _ (⟨s, hs, rfl⟩ | ⟨v, rfl⟩ | ⟨u, rfl⟩)
    · intro hs1
      have h0 := trace_eq_zero_of_commutatorElement_eq hs1
      rw [← SU2.trace_eq_of_isConj (isConj_iff.2 ⟨h, rfl⟩), SU2.trace_torusExp] at h0
      have hsθ := hJθ s hs (by exact_mod_cast (mul_eq_zero.1 h0).resolve_left two_ne_zero)
      exact hab (by simpa [hsθ, hh] using hs1)
    · exact hne (he v)
    · exact hne (Commute.one_right u)
  · simp [(he h).symm.eq]

/-! ### Connectedness of the relation set -/

/-- Let `F : X → G` be continuous on a compact space and `h : U → G` a continuous map from a
preconnected space. If `F` is open at the points of `X ×_G U` and one fibre `F⁻¹(h u₀)` is
preconnected, then `X ×_G U` is preconnected: its projection to `U` is open and closed. -/
private theorem preconnectedSpace_fibreProduct {X U G : Type*} [TopologicalSpace X]
    [TopologicalSpace U] [TopologicalSpace G] [CompactSpace X] [PreconnectedSpace U] [T2Space G]
    {F : X → G} {h : U → G} (hF : Continuous F) (hh : Continuous h)
    (hopen : ∀ x u, F x = h u → 𝓝 (F x) ≤ map F (𝓝 x)) {u₀ : U}
    (h₀ : IsPreconnected (F ⁻¹' {h u₀})) :
    PreconnectedSpace {q : X × U | F q.1 = h q.2} := by
  have hclosed : IsClosed {q : X × U | F q.1 = h q.2} := isClosed_eq (by fun_prop) (by fun_prop)
  refine IsOpenMap.preconnectedSpace_of_isClosedMap
    (f := fun q : {q : X × U | F q.1 = h q.2} ↦ q.val.2) ?_
    (isClosedMap_snd_of_compactSpace.comp hclosed.isClosedMap_subtypeVal) (b := u₀) ?_
  · refine IsOpenMap.of_nhds_le ?_
    rintro ⟨⟨x, u⟩, hxu⟩ s hs
    rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ht
    have hFA : F '' A ∈ 𝓝 (h u) := hxu ▸ hopen x u hxu (image_mem_map hA)
    filter_upwards [hB, hh.continuousAt hFA] with v hvB ⟨y, hyA, hy⟩
    exact hts (a := ⟨(y, v), hy⟩) (hAB ⟨hyA, hvB⟩)
  · have := isPreconnected_iff_preconnectedSpace.1 h₀
    convert isPreconnected_range (f := fun x : F ⁻¹' {h u₀} ↦
      (⟨(x, u₀), x.property⟩ : {q : X × U | F q.1 = h q.2})) (by fun_prop) using 1
    ext ⟨⟨x, u⟩, hxu⟩
    constructor
    · rintro rfl
      exact ⟨⟨x, hxu⟩, rfl⟩
    · rintro ⟨y, hy⟩
      exact (congrArg (fun q ↦ q.val.2) hy).symm

/-- In the solutions `(x, p)` of `F(x) ⁅p.1, p.2⁆ = -1`, with `F` the commutator product in positive
genus, those with `⁅p.1, p.2⁆ ≠ -1` are dense. If `⁅p.1, p.2⁆ = -1`, then `F(x) = 1`, and there are
`y` near `x` with `F(y) ≠ 1`. The commutator being open at `p`, some `p'` near `p` solves
`F(y) ⁅p'.1, p'.2⁆ = -1`. -/
private theorem mem_closure_setOf_commutatorProduct_mul_eq (hg : 1 ≤ g)
    {q : (Fin g → SU2 × SU2) × (SU2 × SU2)}
    (hq : commutatorProduct g q.1 * ⁅q.2.1, q.2.2⁆ = negOne) :
    q ∈ closure ({q | commutatorProduct g q.1 * ⁅q.2.1, q.2.2⁆ = negOne} ∩
      {q | ⁅q.2.1, q.2.2⁆ ≠ negOne}) := by
  obtain ⟨x, p⟩ := q
  by_cases hp : ⁅p.1, p.2⁆ = negOne
  swap
  · exact subset_closure ⟨hq, hp⟩
  have hx : commutatorProduct g x = 1 := by
    have hq' : commutatorProduct g x * ⁅p.1, p.2⁆ = negOne := hq
    rwa [hp, mul_eq_right] at hq'
  have hpc : ¬Commute p.1 p.2 := fun hc ↦
    negOne_ne_one (hp ▸ commutatorElement_eq_one_iff_commute.2 hc)
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ht
  have hκB : (fun q : SU2 × SU2 ↦ ⁅q.1, q.2⁆) '' B ∈ 𝓝 ((commutatorProduct g x)⁻¹ * negOne) := by
    rw [hx, inv_one, one_mul, ← hp, ← map_nhds_commutatorElement hpc]
    exact image_mem_map hB
  have hlim : ∀ᶠ y in 𝓝 x, (commutatorProduct g y)⁻¹ * negOne ∈
      (fun q : SU2 × SU2 ↦ ⁅q.1, q.2⁆) '' B :=
    ((continuous_commutatorProduct g).inv.mul continuous_const).continuousAt hκB
  obtain ⟨y, hy1, hyA, p', hp'B, hp'⟩ :=
    ((mem_closure_iff_frequently.1 (dense_setOf_commutatorProduct_ne_one hg x)).and_eventually
      ((eventually_mem_set.2 hA).and hlim)).exists
  refine ⟨(y, p'), hAB ⟨hyA, hp'B⟩, mul_eq_of_eq_inv_mul hp', fun h ↦ hy1 ?_⟩
  simpa [h] using hp'

/-- The inductive step: the solutions of the relation in genus `g + 1` are connected if those in
genus `g` are, by projecting to the last pair. -/
private theorem isPreconnected_relationSet_succ (hg : 1 ≤ g)
    (ih : IsPreconnected (relationSet 2 (-1) g)) :
    IsPreconnected (relationSet 2 (-1) (g + 1)) := by
  let U : Set (SU2 × SU2) := {p | ⁅p.1, p.2⁆ ≠ negOne}
  let Y : Set ((Fin g → SU2 × SU2) × (SU2 × SU2)) :=
    {q | commutatorProduct g q.1 * ⁅q.2.1, q.2.2⁆ = negOne}
  have hcomm : Continuous fun p : SU2 × SU2 ↦ ⁅p.1, p.2⁆ := by
    simp only [commutatorElement_def]
    fun_prop
  -- Away from the pairs with commutator `-1`, project to the last pair.
  have : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_setOf_commutatorElement_ne
  have h11 : ((1, 1) : SU2 × SU2) ∈ U := fun h ↦
    negOne_ne_one (h.symm.trans (commutatorElement_one_left 1))
  have hZ : PreconnectedSpace {q : (Fin g → SU2 × SU2) × U |
      commutatorProduct g q.1 = negOne * ⁅q.2.val.1, q.2.val.2⁆⁻¹} := by
    refine preconnectedSpace_fibreProduct (h := fun u : U ↦ negOne * ⁅u.val.1, u.val.2⁆⁻¹)
      (u₀ := ⟨(1, 1), h11⟩) (continuous_commutatorProduct g)
      (continuous_const.mul (hcomm.comp continuous_subtypeVal).inv) (fun x u hxu ↦ ?_) ?_
    · refine (map_nhds_commutatorProduct_of_not_commute
        (exists_not_commute_of_commutatorProduct_ne_one ?_)).ge
      rw [hxu, Ne, mul_inv_eq_one]
      exact u.property.symm
    · convert ih using 1
      ext x
      rw [mem_relationSet_neg_one_iff]
      simp
  have hW : IsPreconnected (Y ∩ {q | q.2 ∈ U}) := by
    convert isPreconnected_range (f := fun q : {q : (Fin g → SU2 × SU2) × U |
      commutatorProduct g q.1 = negOne * ⁅q.2.val.1, q.2.val.2⁆⁻¹} ↦
        ((q.val.1, q.val.2.val) : (Fin g → SU2 × SU2) × (SU2 × SU2))) (by fun_prop) using 1
    ext ⟨x, p⟩
    constructor
    · rintro ⟨hY, hp⟩
      exact ⟨⟨(x, ⟨p, hp⟩), eq_mul_inv_of_mul_eq hY⟩, rfl⟩
    · rintro ⟨q, hq⟩
      cases hq
      exact ⟨mul_eq_of_eq_mul_inv q.property, q.val.2.property⟩
  have hY : IsPreconnected Y := hW.subset_closure inter_subset_left fun _ hq ↦
    mem_closure_setOf_commutatorProduct_mul_eq hg hq
  convert hY.image (fun q ↦ (Fin.snoc q.1 q.2 : Fin (g + 1) → SU2 × SU2))
    (Continuous.continuousOn (by fun_prop)) using 1
  ext x
  rw [mem_relationSet_neg_one_iff]
  constructor
  · intro hx
    refine ⟨(Fin.init x, x (Fin.last g)), ?_, Fin.snoc_init_self x⟩
    rwa [← Fin.snoc_init_self x, commutatorProduct_snoc] at hx
  · rintro ⟨q, hq, rfl⟩
    rw [commutatorProduct_snoc]
    exact hq

/-- **The twisted `SU(2)` relation set is preconnected**: the solutions in `SU(2)^{2g}` of
`⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = -1` form a preconnected set, for every `g`. -/
theorem isPreconnected_relationSet_two_neg_one (g : ℕ) :
    IsPreconnected (relationSet 2 (-1) g) := by
  rcases g.eq_zero_or_pos with rfl | hg
  · rw [relationSet_zero_eq_empty two_ne_zero (by norm_num)]
    exact isPreconnected_empty
  induction g, hg using Nat.le_induction with
  | base =>
    have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
    have := isPretransitive_conjAct_relationSet_genus_one hζ
    obtain ⟨x⟩ := nonempty_relationSet_genus_one 2 (-1) hζ
    convert isPreconnected_range (f := fun u : SU2 ↦
      ConjAct.toConjAct u • (x : Fin 1 → SU2 × SU2)) ?_ using 1
    · ext y
      constructor
      · intro hy
        obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (ConjAct SU2) x ⟨y, hy⟩
        exact ⟨ConjAct.ofConjAct u, congrArg Subtype.val hu⟩
      · rintro ⟨u, rfl⟩
        exact conjAct_smul_mem_relationSet _ x.property
    · refine continuous_pi fun j ↦ ?_
      simp only [Pi.smul_apply, Prod.smul_def, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
      fun_prop
  | succ g hg ih => exact isPreconnected_relationSet_succ hg ih

/-- In positive genus, the twisted relation set of class `-1` in `SU(2)` is connected. -/
theorem isConnected_relationSet_two_neg_one (hg : 1 ≤ g) : IsConnected (relationSet 2 (-1) g) :=
  ⟨nonempty_coe_sort.1 (nonempty_relationSet_of_pos 2 (-1) (IsPrimitiveRoot.neg_one 0 (by norm_num))
    g hg), isPreconnected_relationSet_two_neg_one g⟩

instance instPreconnectedSpaceRelationSetTwoNegOne (g : ℕ) :
    PreconnectedSpace (relationSet 2 (-1) g) :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_relationSet_two_neg_one g)

/-- **The moduli space of the twisted `SU(2)` relation is preconnected**, as the orbit space of the
preconnected `relationSet 2 (-1) g`. It is empty in genus `0`. -/
instance instPreconnectedSpaceRelationModuliTwoNegOne (g : ℕ) :
    PreconnectedSpace (relationModuli 2 (-1) g) :=
  inferInstanceAs (PreconnectedSpace (Quotient _))

/-! ### The `SO(3)` holonomies of class `w₂ ≠ 0` -/

/-- **The `SO(3)` relation set of class `w₂ ≠ 0` is preconnected**, as the image of
`relationSet 2 (-1) g` under the double cover. -/
theorem isPreconnected_relationSetSO3_neg_one (g : ℕ) :
    IsPreconnected (relationSetSO3 (-1) g) := by
  have h : relationSetSO3 (-1) g = toSO3Tuple g '' relationSet 2 (-1) g :=
    Set.ext fun _ ↦ mem_relationSetSO3
  exact h ▸ (isPreconnected_relationSet_two_neg_one g).image _
    (continuous_toSO3Tuple g).continuousOn

/-- In positive genus, the `SO(3)` relation set of class `w₂ ≠ 0` is connected. -/
theorem isConnected_relationSetSO3_neg_one (hg : 1 ≤ g) : IsConnected (relationSetSO3 (-1) g) := by
  obtain ⟨x, hx⟩ := (isConnected_relationSet_two_neg_one hg).nonempty
  exact ⟨⟨_, toSO3Tuple_mem_relationSetSO3_iff.2 hx⟩, isPreconnected_relationSetSO3_neg_one g⟩

instance instPreconnectedSpaceRelationSetSO3NegOne (g : ℕ) :
    PreconnectedSpace (relationSetSO3 (-1) g) :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_relationSetSO3_neg_one g)

/-- **The `SO(3)` holonomy model of class `w₂ ≠ 0` is preconnected.** It is empty in genus `0`. -/
instance instPreconnectedSpaceRelationModuliSO3NegOne (g : ℕ) :
    PreconnectedSpace (relationModuliSO3 (-1) g) :=
  inferInstanceAs (PreconnectedSpace (Quotient _))

end GaugeModuli

end TauCeti

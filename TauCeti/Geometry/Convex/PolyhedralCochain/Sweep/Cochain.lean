/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Basic
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Basic
import TauCeti.Analysis.Convex.Sweep.Topology

/-!
# Sweeping transverse polyhedral cochains

Sweeping an oriented cell along a negative ray commutes with oriented subdivision.
The sweep therefore gives a linear map on transverse cochains, lowering codimension
by one and commuting with coefficient maps. Its output admits a finite presentation
by strictly outgoing cells, as needed to turn joint obstructions into wall corrections.

## Attribution

Adapted from `Geometry/Convex/PolyhedralCochain/Subdivision.lean` and
`Geometry/Convex/PolyhedralCochain/Sweep/{Map,Filling}.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright: Mei contributors. Original author: Codex.
See [Mandel, Theorem 2.6 and Lemma 2.9](https://arxiv.org/abs/1503.06183v5)
for the use of negative-ray sweeps in consistent completion.
-/

public section

open Set

noncomputable section

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}

namespace OrientedCell.IsOrientedSubdivision

variable {σ : OrientedCell h (k + 1)} {Q : Finset (OrientedCell h (k + 1))}

/-- Swept subdivision pieces are distinct because their bases are recovered in
the original transverse affine span. -/
def sweepEmbedding (hQ : IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) : Q ↪ OrientedCell h k where
  toFun τ := τ.val.sweep n (by rwa [hQ.direction_eq τ.property])
  inj' := by
    intro τ υ he
    have hc := (Set.sweep_eq_sweep_iff_of_subset (by simpa [direction_affineSpan] using hn)
      (hQ.carrier_subset τ.property) (hQ.carrier_subset υ.property)).mp
      (by simpa only [sweep_carrier] using congrArg OrientedCell.carrier he)
    exact Subtype.ext (OrientedCell.ext hc
      ((hQ.orientation_eq τ.val τ.property).trans (hQ.orientation_eq υ.val υ.property).symm))

/-- The embedding sweeps each subdivision piece with its inherited orientation. -/
@[simp]
theorem sweepEmbedding_apply (hQ : IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (τ : Q) :
    hQ.sweepEmbedding n hn τ = τ.val.sweep n (by rwa [hQ.direction_eq τ.property]) := (rfl)

/-- Sweeping every piece of an oriented subdivision gives an oriented
subdivision of the swept cell. -/
theorem sweep (hQ : IsOrientedSubdivision σ Q) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) :
    IsOrientedSubdivision (σ.sweep n hn) (Q.attach.map (hQ.sweepEmbedding n hn)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_map, Finset.mem_attach, true_and, iUnion_exists, iUnion_iUnion_eq',
      sweepEmbedding_apply, sweep_carrier]
    rw [← Set.sweep_iUnion]
    simpa only [iUnion_subtype] using congrArg (fun P => Set.sweep ℝ P (i n)) hQ.biUnion_carrier
  · intro τ hτ υ hυ hne
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hτ
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hυ
    simp only [Function.onFun, sweepEmbedding_apply, sweep_carrier]
    apply Set.disjoint_intrinsicInterior_sweep
      (fun hm => hn (by
        rw [direction_affineSpan]
        exact vectorSpan_mono ℝ
          (union_subset (hQ.carrier_subset p.property) (hQ.carrier_subset q.property)) hm))
    exact hQ.pairwiseDisjoint p.property q.property
      (fun he => hne (congrArg (hQ.sweepEmbedding n hn) (Subtype.ext he)))
  · intro τ hτ
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hτ
    simp only [sweepEmbedding_apply, sweep_orientation]
    exact Module.Ray.contract_congr _ _ _ _ _ _ _ _ _ (hQ.orientation_eq p.val p.property)

end OrientedCell.IsOrientedSubdivision

namespace PolyhedralCochain

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

open Classical in
private def sweepExtension (n : N) :
    PolyhedralCochain R h E (k + 1) →ₗ[R] PolyhedralCochain R h E k :=
  lift (fun σ => if hn : i n ∉ (affineSpan ℝ σ.carrier).direction then mk (σ.sweep n hn) else 0)
    (fun σ => by
      by_cases hn : i n ∈ (affineSpan ℝ σ.carrier).direction <;> ext c <;> simp [hn])
    (fun σ Q hQ => by
      by_cases hn : i n ∈ (affineSpan ℝ σ.carrier).direction
      · simp only [dite_eq_right (not_not.mpr hn)]
        exact (Finset.sum_eq_zero fun τ hτ =>
          dite_eq_right (not_not.mpr (hQ.direction_eq hτ ▸ hn))).symm
      · rw [dite_eq_left hn]
        ext c
        rw [LinearMap.sum_apply, mk_eq_sum_of_isOrientedSubdivision (hQ.sweep n hn) c,
          Finset.sum_map, ← Finset.sum_attach Q]
        apply Finset.sum_congr rfl
        intro τ _
        simp only [OrientedCell.IsOrientedSubdivision.sweepEmbedding_apply,
          dite_eq_left (fun hm => hn (hQ.direction_eq τ.property ▸ hm))])

private theorem sweepExtension_mk (n : N) (σ : OrientedCell h (k + 1))
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    sweepExtension n (mk (R := R) σ c) = mk (σ.sweep n hn) c := by
  simp only [sweepExtension, lift_mk, dite_eq_left hn]

/-- The negative-ray sweep on transverse cochains. It sweeps each support in
direction `-i n` and contracts each conormal orientation by `i n`. -/
def sweep (n : N) :
    transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n) →ₗ[R]
      PolyhedralCochain R h E k :=
  (sweepExtension n).domRestrict (transverseSubmodule (i n))

/-- Sweeping a transverse generator gives its oriented-cell sweep. -/
@[simp]
theorem sweep_mk (n : N) (σ : OrientedCell h (k + 1))
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    sweep n ⟨mk (R := R) σ c, mk_mem_transverseSubmodule (i n) σ hn c⟩ =
      mk (σ.sweep n hn) c := by
  rw [sweep, LinearMap.domRestrict_apply, sweepExtension_mk n σ hn c]

/-- Sweeping a transverse finite presentation sums the swept generators with
their original coefficients. -/
theorem sweep_ofFinsupp (n : N) (f : OrientedCell h (k + 1) →₀ E)
    (hf : ∀ σ ∈ f.support, i n ∉ (affineSpan ℝ σ.carrier).direction) :
    sweep n ⟨ofFinsupp (R := R) f,
        (mem_transverseSubmodule_iff_exists (i n) _).mpr ⟨f, hf, rfl⟩⟩ =
      ∑ σ : f.support, mk (σ.val.sweep n (hf σ.val σ.property)) (f σ.val) := by
  classical
  rw [sweep, LinearMap.domRestrict_apply]
  dsimp only [Subtype.coe_mk]
  have hsum : ofFinsupp (R := R) f = ∑ σ ∈ f.support, mk σ (f σ) := by
    conv_lhs => rw [← Finsupp.sum_single f]
    simp only [Finsupp.sum, map_sum, ofFinsupp_single]
  rw [hsum, map_sum, ← Finset.sum_attach f.support]
  apply Finset.sum_congr rfl
  intro σ _
  exact sweepExtension_mk n σ.val (hf σ.val σ.property) (f σ.val)

/-- The sweep has a finite presentation by strictly outgoing cells. In
particular, the positive sweeping vector is absent from the recession cone
of every cell with nonzero coefficient in this presentation. -/
theorem exists_outgoing_presentation_sweep (n : N)
    (C : transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n)) :
    ∃ g : OrientedCell h k →₀ E, ofFinsupp g = sweep n C ∧
      ∀ τ ∈ g.support, i n ∉ Set.recessionCone ℝ τ.carrier := by
  classical
  obtain ⟨f, hf, he⟩ := (mem_transverseSubmodule_iff_exists (i n) C.val).mp C.property
  have hc : C = ⟨ofFinsupp f, (mem_transverseSubmodule_iff_exists (i n) _).mpr ⟨f, hf, rfl⟩⟩ :=
    Subtype.ext he.symm
  let g : OrientedCell h k →₀ E :=
    ∑ σ : f.support, Finsupp.single (σ.val.sweep n (hf σ.val σ.property)) (f σ.val)
  refine ⟨g, ?_, ?_⟩
  · rw [hc, sweep_ofFinsupp n f hf]
    simp only [g, map_sum, ofFinsupp_single]
  · intro τ hτ
    obtain ⟨σ, _, hσ⟩ := Finsupp.mem_support_finsetSum τ hτ
    obtain ⟨rfl, _⟩ := (Finsupp.mem_support_single _ _ _).mp hσ
    exact σ.val.notMem_recessionCone_sweep_carrier n (hf σ.val σ.property)

/-- Sweeping commutes with linear maps on coefficients. -/
theorem map_sweep {E' : Type*} [AddCommGroup E'] [Module R E'] (f : E →ₗ[R] E') (n : N)
    (C : transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n)) :
    map f (sweep n C) = sweep n (transverseMap f (i n) C) := by
  have he : map f ∘ₗ sweep n = sweep n ∘ₗ transverseMap (h := h) (k := k + 1) f (i n) := by
    apply transverse_hom_ext (i n)
    intro σ hn c
    have hc : transverseMap f (i n) ⟨mk σ c, mk_mem_transverseSubmodule (i n) σ hn c⟩ =
        ⟨mk σ (f c), mk_mem_transverseSubmodule (i n) σ hn (f c)⟩ := by
      apply Subtype.ext
      simp
    simp [hc, hn]
  exact LinearMap.congr_fun he C

end PolyhedralCochain
end TauCeti

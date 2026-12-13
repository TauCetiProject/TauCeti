/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.Algebra.Module.GradedModule.NonTorsionDegree
import TauCeti.Algebra.Module.Torsion.Domain

/-!
# The towers of a graded `k[X]`-module and its maximal non-torsion degree

Let `k` be a domain and `M` a `ℤ`-graded `k[X]`-module on which `X` lowers degree by `d`, spanned
by cyclic submodules `k[X] ∙ t a` with homogeneous generators `t a` of degrees `deg a`. A generator
with zero annihilator spans a *tower* `k[X] ∙ t a ≅ k[X]`, with nonzero elements `X ^ n • t a` in
the degrees `deg a - n * d`; a generator with nonzero annihilator is torsion. This file shows that
the towers alone determine the degrees of the homogeneous non-torsion elements:

* a degree `p` carries a homogeneous non-torsion element exactly when `p = deg a - n * d` for a
  tower generator `t a` and some `n`
  (`TauCeti.InternalGrading.mem_nonTorsionDegrees_iff_of_iSup_span_singleton_eq_top`);
* hence the maximal non-torsion degree `G.supNonTorsionDegree` is the largest degree of a tower
  generator, both sides being `sSup ∅ = 0` when there is no tower
  (`TauCeti.InternalGrading.supNonTorsionDegree_eq_sSup_image_of_iSup_span_singleton_eq_top`).

The decompositions of the structure theorem
(`TauCeti.InternalGrading.exists_isInternal_span_singleton_of_not_isOfFinAddOrder`) are of this
kind, and there the number of towers is the rank of `M` over `k[X]`
(`TauCeti.finrank_eq_natCard_of_isInternal_span_singleton`).

For a bigraded `𝔽[U]`-module, with `U` of bidegree `(-2, -1)`, the Alexander grading is the
coarsening of the bigrading along the second projection, on which `U` lowers degree by one. The
largest Alexander degree of a tower generator is then the maximal non-torsion Alexander degree
(`TauCeti.InternalGrading.supNonTorsionDegree_coarsen_eq_sSup_image`, for the coarsening along any
additive map to `ℤ`). The unblocked grid homology `GH⁻(K)` of a knot has a single tower
(Ozsváth–Stipsicz–Szabó, Proposition 6.1.4); once that is known, this identifies `τ(K)`, defined as
minus the maximal non-torsion Alexander degree, with minus the Alexander degree of the tower
generator.

## Main results

* `TauCeti.InternalGrading.mem_nonTorsionDegrees_iff_of_iSup_span_singleton_eq_top`: the
  non-torsion degrees are the degrees below tower generators.
* `TauCeti.InternalGrading.supNonTorsionDegree_eq_sSup_image_of_iSup_span_singleton_eq_top`: the
  maximal non-torsion degree is the largest degree of a tower generator.
* `TauCeti.InternalGrading.supNonTorsionDegree_coarsen_eq_sSup_image`: the same for the coarsening
  of a grading by an abelian group along an additive map to `ℤ`.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Appendix A.4 (Proposition A.4.3) and Section 6.1 (the definition of
  `τ` through the tower of `GH⁻`).
-/

public section

open Polynomial

namespace TauCeti.InternalGrading

variable {k M α : Type*} [CommRing k] [IsDomain k] [AddCommGroup M] [Module k M] [Module k[X] M]
  [IsScalarTower k k[X] M] {t : α → M}

section Integer

variable {G : InternalGrading k M ℤ} {d : ℕ} {deg : α → ℤ}

/-- **The non-torsion degrees of a graded `k[X]`-module are those below its towers.** Let `X`
lower degree by `d` in a graded `k[X]`-module over a domain, spanned by cyclic submodules
`k[X] ∙ t a` with `t a` homogeneous of degree `deg a`. Then `M` has a homogeneous non-torsion
element of degree `p` exactly when `p = deg a - n * d` for some `n` and some generator `t a` with
zero annihilator. -/
theorem mem_nonTorsionDegrees_iff_of_iSup_span_singleton_eq_top
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d))
    (ht : ∀ a, t a ∈ G.piece (deg a)) (hspan : ⨆ a, k[X] ∙ t a = ⊤) {p : ℤ} :
    p ∈ G.nonTorsionDegrees ↔
      ∃ a, Ideal.torsionOf k[X] M (t a) = ⊥ ∧ ∃ n : ℕ, deg a - n * d = p := by
  rw [mem_nonTorsionDegrees]
  constructor
  · rintro ⟨x, hx, hxt⟩
    by_contra! hp
    refine hxt ?_
    -- The degree-`p` component of every element is torsion: its part in a tower summand vanishes,
    -- since no element of that tower has degree `p`, and the other summands are torsion.
    have key (y : M) : (DirectSum.decompose G.piece y p : M) ∈ Submodule.torsion k[X] M := by
      refine Submodule.iSup_induction _ (hspan ▸ Submodule.mem_top : y ∈ ⨆ a, k[X] ∙ t a)
        (motive := fun y ↦ (DirectSum.decompose G.piece y p : M) ∈ Submodule.torsion k[X] M)
        (fun a y hy ↦ ?_) (by simp) fun y z hy hz ↦ by simpa using add_mem hy hz
      obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [coe_decompose_smul_eq_sum_of_mem hX (ht a)]
      by_cases ha : Ideal.torsionOf k[X] M (t a) = ⊥
      · rw [Finset.sum_eq_zero fun n hn ↦ absurd (Finset.mem_filter.1 hn).2 (hp a ha n)]
        exact zero_mem _
      · exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_of_tower_mem _ _
          (Submodule.smul_mem _ _ (Ideal.torsionOf_ne_bot_iff_mem_torsion.1 ha))
    simpa [DirectSum.decompose_of_mem_same _ hx] using key x
  · rintro ⟨a, ha, n, rfl⟩
    refine ⟨(X ^ n : k[X]) • t a, X_pow_smul_mem_piece hX n (ht a), fun h ↦ ?_⟩
    -- A tower is torsion-free: `r • X ^ n • t a = 0` forces `r * X ^ n = 0`.
    obtain ⟨⟨r, hr⟩, hrx⟩ := (Submodule.mem_torsion_iff _).1 h
    have hmem : r * X ^ n ∈ Ideal.torsionOf k[X] M (t a) :=
      (Ideal.mem_torsionOf_iff _ _).2 (by rw [mul_smul]; exact hrx)
    rw [ha, Ideal.mem_bot] at hmem
    exact (mul_ne_zero (nonZeroDivisors.ne_zero hr) (pow_ne_zero n X_ne_zero)) hmem

/-- **The maximal non-torsion degree is the top of the towers.** Let `X` lower degree in a graded
`k[X]`-module over a domain, spanned by cyclic submodules `k[X] ∙ t a` with `t a` homogeneous of
degree `deg a`. Then the maximal degree of a homogeneous non-torsion element is the largest degree
of a generator with zero annihilator. Both sides are `sSup ∅ = 0` when there is no such generator,
and both are `0` as suprema of unbounded sets when the degrees of such generators are unbounded. -/
theorem supNonTorsionDegree_eq_sSup_image_of_iSup_span_singleton_eq_top
    (hX : ∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - d))
    (ht : ∀ a, t a ∈ G.piece (deg a)) (hspan : ⨆ a, k[X] ∙ t a = ⊤) :
    G.supNonTorsionDegree = sSup (deg '' {a | Ideal.torsionOf k[X] M (t a) = ⊥}) := by
  rw [supNonTorsionDegree_def]
  refine csSup_eq_csSup_of_forall_exists_le (fun p hp ↦ ?_) ?_
  · obtain ⟨a, ha, n, rfl⟩ :=
      (mem_nonTorsionDegrees_iff_of_iSup_span_singleton_eq_top hX ht hspan).1 hp
    exact ⟨deg a, ⟨a, ha, rfl⟩, sub_le_self _ (by positivity)⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨deg a, (mem_nonTorsionDegrees_iff_of_iSup_span_singleton_eq_top hX ht hspan).2
      ⟨a, ha, 0, by simp⟩, le_rfl⟩

end Integer

section Coarsen

variable {ι : Type*} [AddCommGroup ι] [DecidableEq ι] {G : InternalGrading k M ι} {δ : ι}
  {deg : α → ι}

/-- **The maximal non-torsion degree of a coarsened grading.** Let `X` lower degree by `δ` in a
`k[X]`-module over a domain graded by an abelian group `ι`, spanned by cyclic submodules
`k[X] ∙ t a` with `t a` homogeneous of degree `deg a`, and let `f : ι →+ ℤ` send `δ` to a natural
number `d`. Then the maximal non-torsion degree of the coarsened grading `G.coarsen f` is the
largest value of `f` on the degrees of the generators with zero annihilator. For a bigraded
`𝔽[U]`-module, `U` of bidegree `(-2, -1)`, and `f` the second projection, this is the statement for
the Alexander grading. -/
theorem supNonTorsionDegree_coarsen_eq_sSup_image (f : ι →+ ℤ) {d : ℕ} (hfδ : f δ = d)
    (hX : ∀ ⦃p : ι⦄ ⦃x : M⦄, x ∈ G.piece p → (X : k[X]) • x ∈ G.piece (p - δ))
    (ht : ∀ a, t a ∈ G.piece (deg a)) (hspan : ⨆ a, k[X] ∙ t a = ⊤) :
    (G.coarsen f).supNonTorsionDegree =
      sSup ((fun a ↦ f (deg a)) '' {a | Ideal.torsionOf k[X] M (t a) = ⊥}) := by
  have hXh : LinearMap.IsHomogeneous ((LinearMap.lsmul k[X] M X).restrictScalars k)
      G.piece G.piece (-δ) :=
    LinearMap.isHomogeneous_def.2 fun q y hy ↦ by simpa [sub_eq_add_neg] using hX hy
  refine supNonTorsionDegree_eq_sSup_image_of_iSup_span_singleton_eq_top (d := d)
    (fun q x hx ↦ ?_) (fun a ↦ G.mem_coarsen_of_mem f (ht a)) hspan
  simpa [hfδ, sub_eq_add_neg] using (hXh.coarsen f).map_mem hx

end Coarsen

end TauCeti.InternalGrading

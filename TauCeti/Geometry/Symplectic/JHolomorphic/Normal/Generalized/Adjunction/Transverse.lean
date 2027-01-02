/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Adjunction
import TauCeti.Data.Sym.Sym2.Card
import TauCeti.Geometry.Manifold.MFDeriv.DoublePoints
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.Transverse

/-!
# The adjunction formula for immersed curves with transverse double points

Let `N` be a closed connected four-manifold with an almost complex structure `J`, oriented by `J`,
and let `u : S → N` be an immersed `J`-holomorphic curve from a closed connected Riemann surface, in
the class `A = u_*[S]`. Suppose that the double points of `u` are transverse: whenever `u x = u y`
with `x ≠ y`, the tangent planes `du(T_x S)` and `du(T_y S)` together span the tangent space of `N`.
There are then finitely many double points, by
`IsCompact.finite_doublePoints_of_range_mfderiv_sup_eq_top` (in `MFDeriv/DoublePoints.lean`), and
this file proves that

`c₁(u) = χ(S) + A · A - 2 δ`,

where `δ` is the number of double points, the unordered pairs `{x, y}` with `x ≠ y` and `u x = u y`
(`TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_sub_two_mul_ncard`). In particular
`c₁(u) ≤ χ(S) + A · A`, with equality exactly when `u` is injective, that is, an embedding
(`TauCeti.curveChernNumber_le_eulerChar_add_intersectionForm_of_range_mfderiv_sup_eq_top`,
`curveChernNumber_eq_eulerChar_add_intersectionForm_iff_injective_of_range_mfderiv_sup_eq_top`).

**The proof.** In the adjunction formula for immersed curves
(`TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum`) every ordered double point
contributes the intersection index of the two branches of `u`, which is `1` when they are transverse
(`TauCeti.intersectionIndex_eq_one_of_range_mfderiv_sup_eq_top`). There are finitely many of them
by `IsCompact.finite_doublePoints_of_range_mfderiv_sup_eq_top`, and twice as many as unordered ones
(`Sym2.two_mul_ncard_fromRel`).

## Main results

* `TauCeti.curveChernNumber_eq_eulerChar_add_intersectionForm_sub_two_mul_ncard`: the adjunction
  formula, with the number of double points.
* `TauCeti.curveChernNumber_le_eulerChar_add_intersectionForm_of_range_mfderiv_sup_eq_top`,
  `curveChernNumber_eq_eulerChar_add_intersectionForm_iff_injective_of_range_mfderiv_sup_eq_top`:
  the adjunction inequality for transverse double points, and equality exactly for injective
  curves.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 and Appendix E.
-/

public section

noncomputable section

open AlgebraicTopology Filter Module Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure TauCeti.Manifold

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S]
  {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless]
  [TopologicalSpace N] [T2Space N] [ChartedSpace E N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N}

omit [T2Space S] [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ N] in
/-- An immersion of a closed surface in a four-manifold with transverse double points has finitely
many of them. -/
private theorem finite_doublePoints_of_surface {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hE : finrank ℝ E = 4)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (ht : ∀ x y, x ≠ y → u x = u y →
      ((mfderiv 𝓘(ℝ, ℂ) I u x).range : Submodule ℝ E) ⊔ (mfderiv 𝓘(ℝ, ℂ) I u y).range = ⊤) :
    {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.Finite := by
  simpa using isCompact_univ.finite_doublePoints_of_range_mfderiv_sup_eq_top (by simp [hE])
    (fun x _ ↦ (u.contMDiff.of_le (by simp)).contMDiffAt) (fun x _ ↦ himm x)
    fun q hq ↦ ht q.1 q.2 hq.2.2

section Adjunction

variable [PreconnectedSpace S] [Nonempty S] [CompactSpace N] [ConnectedSpace N]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

include hJu in
/-- **The adjunction formula for immersed curves with transverse double points.** Let `u : S → N` be
an immersed pseudoholomorphic curve from a nonempty closed connected Riemann surface, in the class
`A` of a closed connected almost complex four-manifold, oriented by its almost complex structure. If
the double points of `u` are transverse, then `c₁(u) = χ(S) + A · A - 2 δ`, where `δ` is the number
of double points: the unordered pairs of distinct points of `S` with the same image. -/
theorem curveChernNumber_eq_eulerChar_add_intersectionForm_sub_two_mul_ncard
    (hE : finrank ℝ E = 4) (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (ht : ∀ x y, x ≠ y → u x = u y →
      ((mfderiv 𝓘(ℝ, ℂ) I u x).range : Submodule ℝ E) ⊔ (mfderiv 𝓘(ℝ, ℂ) I u y).range = ⊤) :
    let oS := complexHomologicalOrientation S
    let oN := (J.orientation hE).toHomologicalOrientation hE
    let f : C(S, N) := ⟨u, u.contMDiff.continuous⟩
    curveChernNumber G' J u = eulerChar S +
      oN.intersectionForm hE rfl (oS.mapFundamentalClass Complex.finrank_real_complex f)
        (oS.mapFundamentalClass Complex.finrank_real_complex f) -
      2 * (Sym2.fromRel (r := fun x y ↦ x ≠ y ∧ u x = u y)
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩).ncard := by
  let _ : ChartedSpace (ℂ × ℂ) (S × S) := prodChartedSpace ℂ S ℂ S
  intro oS oN f
  have hD := finite_doublePoints_of_surface hE himm ht
  -- Every ordered double point has index `1`, so their indices add up to their number.
  have hsum : ∑ q ∈ hD.toFinset, (oS.prod Complex.finrank_real_complex oS).intersectionIndex oN
      (f.comp .fst) (f.comp .snd) q = {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.ncard := by
    rw [ncard_eq_toFinset_card _ hD, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq' := hD.mem_toFinset.1 hq
    exact intersectionIndex_eq_one_of_range_mfderiv_sup_eq_top hE (f := f) (g := f) hq'.2
      (hJu.isPseudoholomorphicAt q.1) (hJu.isPseudoholomorphicAt q.2) (ht _ _ hq'.1 hq'.2)
  refine (curveChernNumber_eq_eulerChar_add_intersectionForm_sub_sum hJu G' hE himm hD).trans ?_
  -- Every unordered double point gives two ordered ones.
  have : Std.Irrefl fun x y ↦ x ≠ y ∧ u x = u y := ⟨fun _ h ↦ h.1 rfl⟩
  have hδ : 2 * _ = {q : S × S | q.1 ≠ q.2 ∧ u q.1 = u q.2}.ncard :=
    Sym2.two_mul_ncard_fromRel (r := fun x y ↦ x ≠ y ∧ u x = u y)
      ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  rw [hsum, ← hδ]
  push_cast
  ring

include hJu in
/-- **The adjunction inequality for immersed curves with transverse double points.** Let `u : S → N`
be an immersed pseudoholomorphic curve with transverse double points, from a nonempty closed
connected Riemann surface, in the class `A` of a closed connected almost complex four-manifold,
oriented by its almost complex structure. Then `c₁(u) ≤ χ(S) + A · A`. -/
theorem curveChernNumber_le_eulerChar_add_intersectionForm_of_range_mfderiv_sup_eq_top
    (hE : finrank ℝ E = 4) (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (ht : ∀ x y, x ≠ y → u x = u y →
      ((mfderiv 𝓘(ℝ, ℂ) I u x).range : Submodule ℝ E) ⊔ (mfderiv 𝓘(ℝ, ℂ) I u y).range = ⊤) :
    let oS := complexHomologicalOrientation S
    let oN := (J.orientation hE).toHomologicalOrientation hE
    let f : C(S, N) := ⟨u, u.contMDiff.continuous⟩
    curveChernNumber G' J u ≤ eulerChar S +
      oN.intersectionForm hE rfl (oS.mapFundamentalClass Complex.finrank_real_complex f)
        (oS.mapFundamentalClass Complex.finrank_real_complex f) := by
  exact (curveChernNumber_eq_eulerChar_add_intersectionForm_sub_two_mul_ncard hJu G' hE himm
    ht).trans_le (sub_le_self _ (by positivity))

include hJu in
/-- **Equality in the adjunction inequality characterizes embeddings.** Let `u : S → N` be an
immersed pseudoholomorphic curve with transverse double points, from a nonempty closed connected
Riemann surface, in the class `A` of a closed connected almost complex four-manifold, oriented by
its almost complex structure. Then `c₁(u) = χ(S) + A · A` if and only if `u` is injective. Being an
immersion of a compact surface, `u` is then an embedding. -/
theorem curveChernNumber_eq_eulerChar_add_intersectionForm_iff_injective_of_range_mfderiv_sup_eq_top
    (hE : finrank ℝ E = 4) (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (ht : ∀ x y, x ≠ y → u x = u y →
      ((mfderiv 𝓘(ℝ, ℂ) I u x).range : Submodule ℝ E) ⊔ (mfderiv 𝓘(ℝ, ℂ) I u y).range = ⊤) :
    let oS := complexHomologicalOrientation S
    let oN := (J.orientation hE).toHomologicalOrientation hE
    let f : C(S, N) := ⟨u, u.contMDiff.continuous⟩
    curveChernNumber G' J u = eulerChar S +
      oN.intersectionForm hE rfl (oS.mapFundamentalClass Complex.finrank_real_complex f)
        (oS.mapFundamentalClass Complex.finrank_real_complex f) ↔ Function.Injective u := by
  intro oS oN f
  have hfin := (Sym2.finite_fromRel_iff (r := fun x y ↦ x ≠ y ∧ u x = u y)
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩).2 (finite_doublePoints_of_surface hE himm ht)
  rw [curveChernNumber_eq_eulerChar_add_intersectionForm_sub_two_mul_ncard hJu G' hE himm ht,
    sub_eq_self, mul_eq_zero_iff_left two_ne_zero, Nat.cast_eq_zero, ncard_eq_zero hfin]
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · exact eq_empty_iff_forall_notMem.1 h s(x, y) (Sym2.fromRel_prop.2 ⟨hne, hxy⟩)
  · exact eq_empty_of_forall_notMem (Sym2.ind fun x y hxy ↦ hxy.1 (h hxy.2))

end Adjunction

end TauCeti

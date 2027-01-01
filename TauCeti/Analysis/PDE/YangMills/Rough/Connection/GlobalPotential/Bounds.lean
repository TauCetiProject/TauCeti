/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SolidAlong
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.LocalPotential
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.InnerProductSpace.SolidAlong.Compression
import TauCeti.Analysis.Normed.Affine.AddTorsor.TangentBall
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding.Convex
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Bounds for global potentials of rough connections

In dimension `d ≥ 3`, let `D` be a rough connection on a ball `X`. Suppose that the cover of its
bundle has the Lebesgue number `ℓ > 0`: for every `x ∈ X`, some member of the cover contains
`B(x, ℓ) ∩ X`. Suppose also that its local potential is bounded by `M` there. Then `D` has a global
potential on `X` which is bounded by a constant that depends on `X`, `M` and `ℓ`, and on the
structure group, but not on `D`.

The number of the members of the cover and the multiplicity of their overlaps do not matter, and no
bound on the transition maps is assumed: as `O;x = Ad(O) A_j - A_i`, they are controlled by the
local potentials.

The bounds are first proved for the critical norm `‖A‖_{L^d} + ‖DA‖_{L^{d/2}}`
(`TauCeti.eLpNormW1`), and for all bounded open sets `X` which are *solid* in an orthonormal basis:
`X` contains the segment from each of its points to the projection of the point on each coordinate
hyperplane (`TauCeti.IsSolidAlong`). The steps are as follows.

* An open subset of `X` which is short in all coordinates lies in one member of the cover.
* A set `Y` which is long in the coordinate `t` is the union of two sets `{t < b'}` and `{t > a}`
  with `0 ≤ a < b'`. A map which decreases `t`, and fixes the other coordinates, sends the second
  into the intersection, and fixes the points with `t < b`, for some `b` between `a` and `b'`. So
  potentials on the two sets patch to one on `Y`, with a bound
  (`TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsPotentialOn.exists_sup`).
* So there are bounded potentials on sets that are long in more and more coordinates.

For a ball `X = B(c, R)`, the hypothesis and the conclusion can be stated for the `W^{1,d/2}` norm,
by the Sobolev inequality on the sets `B(x, ℓ) ∩ X`. Its constant is the same for all `x ∈ X`, as
these sets are convex, of bounded diameter, and contain balls of a fixed radius. Nothing is assumed
about the shape of the members of the cover.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup.RoughConnection`:

* `exists_forall_isPotentialOn_eLpNormW1_le`:
  the bound in the critical norm, on solid sets.
* `exists_forall_isEquivalent_ofPotential_le`:
  the bound in `W^{1,d/2}` on a ball, for covers with a Lebesgue number.
* `exists_forall_isEquivalent_ofPotential_le_of_half_ball`:
  the case of a cover by unit balls such that the concentric balls of radius `1/2` cover.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3, Propositions 3.9
  and 3.10.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TopologicalSpace ClosedSubgroup
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.CompactMatrixStructureGroup.RoughConnection

universe w w₁

/-! ### Families of connections with bounded potentials -/

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {X Y Y' : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝒟 : Set (RoughConnection.{w} S X μ)} {c e : E}

/-- All connections of the family `𝒟` have potentials over `Y` which are bounded in the critical
norm by one constant. -/
private def HasBoundedPotentials (𝒟 : Set (RoughConnection.{w} S X μ)) (Y : Opens E) : Prop :=
  ∃ C : ℝ≥0, ∀ D ∈ 𝒟, ∃ T A, D.connection.IsPotentialOn Y T A ∧
    eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Y A μ ≤ C

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem HasBoundedPotentials.mono (h : HasBoundedPotentials 𝒟 Y) (hY : Y' ≤ Y) :
    HasBoundedPotentials 𝒟 Y' :=
  let ⟨C, hC⟩ := h
  ⟨C, fun D hD => let ⟨T, A, hA, hAC⟩ := hC D hD
    ⟨T, A, hA.mono hY, (eLpNormW1_mono hY).trans hAC⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a bounded set, the coordinate `⟪e, x - c⟫` is bounded above. -/
private theorem exists_forall_inner_sub_le {Z : Set E} (hZ : IsBounded Z) (c e : E) :
    ∃ q : ℝ, ∀ x ∈ Z, ⟪e, x - c⟫ ≤ q := by
  obtain ⟨r, hr⟩ := hZ.subset_closedBall c
  exact ⟨‖e‖ * r, fun x hx => (real_inner_le_norm _ _).trans <| by
    gcongr
    exact mem_closedBall_iff_norm.1 (hr hx)⟩

/-- **Patching across a slab.** If there are bounded potentials over the parts `{t < b'}` and
`{a < t}` of a bounded set `Y`, where `t = ⟪e, x - c⟫` and `0 ≤ a < b'`, then there are bounded
potentials over `Y`. -/
private theorem hasBoundedPotentials_of_halfSpace (hd : 3 ≤ finrank ℝ E) (hYX : Y ≤ X)
    (hYb : IsBounded (Y : Set E)) (he : ‖e‖ = 1) (hY : IsSolidAlong c e Y) {a b' : ℝ} (ha : 0 ≤ a)
    (hab : a < b') (h₁ : HasBoundedPotentials 𝒟 (Y ⊓ affineOpenHalfSpace c e b'))
    (h₂ : HasBoundedPotentials 𝒟 (Y ⊓ affineOpenHalfSpace c (-e) (-a))) :
    HasBoundedPotentials 𝒟 Y := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨b, hab, hb⟩ := exists_between hab
  -- Compress the coordinate `t` by a map `Φ` which is the identity for `t < b`.
  obtain ⟨Φ, hΦ, hdet, hinj, hid, hΦmaps⟩ := hY.exists_contDiff_mapsTo
    (exists_forall_inner_sub_le hYb c e) he ha hab.le hb
  have hΦ₂ : ContDiff ℝ 2 Φ := contDiff_infty.1 hΦ 2
  have hΦmaps : MapsTo Φ (Y ⊓ affineOpenHalfSpace c (-e) (-a) : Opens E)
      (Y ⊓ affineOpenHalfSpace c e b' ⊓ (Y ⊓ affineOpenHalfSpace c (-e) (-a)) : Opens E) :=
    fun x hx => by
      have h := hΦmaps ⟨hx.1, mem_affineOpenHalfSpace_neg_neg.1 hx.2⟩
      exact ⟨⟨h.1, mem_affineOpenHalfSpace.2 h.2.2⟩, h.1, mem_affineOpenHalfSpace_neg_neg.2 h.2.1⟩
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  obtain ⟨K, hK⟩ := exists_eLpNormW1_comp_fderiv_le (F := S.NormedLieAlgebra) (μ := μ) hp
    ENNReal.half_le_self isOpen_univ hΦ₂.contDiffOn hYb.isCompact_closure (subset_univ _)
    (fun x _ => hdet x) hinj.injOn
  have hcover : Y ≤ Y ⊓ affineOpenHalfSpace c e b ⊔ Y ⊓ affineOpenHalfSpace c (-e) (-a) := by
    intro x hx
    rcases lt_or_ge ⟪e, x - c⟫ b with h | h
    · exact Opens.mem_sup.2 (.inl ⟨hx, mem_affineOpenHalfSpace.2 h⟩)
    · exact Opens.mem_sup.2 (.inr ⟨hx, mem_affineOpenHalfSpace_neg_neg.2 (hab.trans_le h)⟩)
  -- All the norms in `IsPotentialOn.exists_sup` are at most `M`.
  let M : ℝ≥0 := C₁ + C₂ + K * C₁ + K * C₂
  refine ⟨4 * M + 4 * ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * M ^ 2, fun D hD => ?_⟩
  obtain ⟨T₁, A₁, hA₁, hC₁⟩ := h₁ D hD
  obtain ⟨T₂, A₂, hA₂, hC₂⟩ := h₂ D hD
  have hV : Y ⊓ affineOpenHalfSpace c e b ≤ Y ⊓ affineOpenHalfSpace c e b' :=
    inf_le_inf_left _ fun x hx =>
      mem_affineOpenHalfSpace.2 ((mem_affineOpenHalfSpace.1 hx).trans hb)
  have hsub : ((Y ⊓ affineOpenHalfSpace c (-e) (-a) : Opens E) : Set E) ⊆ closure Y :=
    fun x hx => subset_closure hx.1
  have hM₁ : (C₁ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show C₁ ≤ M by simp only [M, add_assoc]; exact le_self_add)
  have hM₂ : (C₂ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show C₂ ≤ M from (le_add_self.trans le_self_add).trans le_self_add)
  have hM₃ : (K * C₁ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show K * C₁ ≤ M from le_add_self.trans le_self_add)
  have hM₄ : (K * C₂ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show K * C₂ ≤ M from le_add_self)
  obtain ⟨T, A, hA, -, -, hAM⟩ := hA₁.exists_sup hA₂ hd hV (inf_le_left.trans hYX)
    (inf_le_left.trans hYX) hΦ₂.contDiffOn (fun x _ => hdet x) hΦmaps
    (fun x hxV _ => hid x (mem_affineOpenHalfSpace.1 hxV.2).le)
    (((eLpNormW1_mono hV).trans hC₁).trans hM₁) (hC₂.trans hM₂)
    (((hK hsub (fun x hx => (hΦmaps hx).1) A₁).trans (by gcongr)).trans hM₃)
    (((hK hsub (fun x hx => (hΦmaps hx).2) A₂).trans (by gcongr)).trans hM₄)
  refine ⟨T, A, hA.mono hcover, (eLpNormW1_mono hcover).trans (hAM.trans_eq ?_)⟩
  push_cast
  ring

/-- **Patching along a coordinate.** If there are bounded potentials over the part `{t < δ}` of a
bounded set `Y`, where `t = ⟪e, x - c⟫`, and over the slabs `{a < t < a + δ}` with `a ≥ 0`, then
there are bounded potentials over `Y`. -/
private theorem hasBoundedPotentials_of_slabs (hd : 3 ≤ finrank ℝ E) (hYX : Y ≤ X)
    (hYb : IsBounded (Y : Set E)) (he : ‖e‖ = 1) (hY : IsSolidAlong c e Y) {δ : ℝ} (hδ : 0 < δ)
    (h₀ : HasBoundedPotentials 𝒟 (Y ⊓ affineOpenHalfSpace c e δ))
    (h : ∀ a, 0 ≤ a → HasBoundedPotentials 𝒟
      (Y ⊓ affineOpenHalfSpace c e (a + δ) ⊓ affineOpenHalfSpace c (-e) (-a))) :
    HasBoundedPotentials 𝒟 Y := by
  have key (m : ℕ) : HasBoundedPotentials 𝒟 (Y ⊓ affineOpenHalfSpace c e ((m + 2) * (δ / 2))) := by
    induction m with
    | zero => convert h₀ using 3; push_cast; ring
    | succ m ih =>
      have ha : (0 : ℝ) ≤ (m + 1) * (δ / 2) := by positivity
      refine hasBoundedPotentials_of_halfSpace hd (inf_le_left.trans hYX)
        (hYb.subset inf_le_left) he
        (hY.inter (isSolidAlong_affineOpenHalfSpace he.le c (by positivity))) ha
        (b' := (m + 2) * (δ / 2)) (by linarith) (ih.mono (inf_le_inf_right _ inf_le_left)) ?_
      convert h _ ha using 4
      push_cast
      ring
  obtain ⟨q, hq⟩ := exists_forall_inner_sub_le hYb c e
  obtain ⟨m, hm⟩ := exists_nat_gt (q / (δ / 2))
  refine (key m).mono fun x hx => ⟨hx, mem_affineOpenHalfSpace.2 ?_⟩
  calc ⟪e, x - c⟫ ≤ q := hq x hx
    _ < m * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).1 hm
    _ ≤ (m + 2) * (δ / 2) := by gcongr; linarith

/-- **Reduction to short sets.** Let `X` be bounded and solid in an orthonormal basis. If there are
bounded potentials over every open `Y ⊆ X` on which all coordinates vary by less than `ε`, then
there are bounded potentials over `X`. -/
private theorem hasBoundedPotentials_of_short {ι : Type*} [Fintype ι] (hd : 3 ≤ finrank ℝ E)
    (hXb : IsBounded (X : Set E)) (b : OrthonormalBasis ι ℝ E)
    (hX : ∀ i, IsSolidAlong c (b i) (X : Set E)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ Y ≤ X, (∀ i, ∀ x ∈ Y, ∀ y ∈ Y, ⟪b i, x - c⟫ - ⟪b i, y - c⟫ < ε) →
      HasBoundedPotentials 𝒟 Y) : HasBoundedPotentials 𝒟 X := by
  classical
  -- Allow more and more coordinates in which the set is long.
  have key (s : Finset ι) : ∀ Y ≤ X, (∀ i ∈ s, IsSolidAlong c (b i) (Y : Set E)) →
      (∀ i ∉ s, ∀ x ∈ Y, ∀ y ∈ Y, ⟪b i, x - c⟫ - ⟪b i, y - c⟫ < ε) →
      HasBoundedPotentials 𝒟 Y := by
    induction s using Finset.induction_on with
    | empty => exact fun Y hY _ hs => h Y hY fun i => hs i (Finset.notMem_empty i)
    | insert j s hj ih =>
      intro Y hY hsol hshort
      have hn : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
      have hn' : ‖-b j‖ = 1 := by rw [norm_neg, hn]
      have hYj := hsol j (Finset.mem_insert_self j s)
      have hYb := hXb.subset hY
      -- The part of `Y` between two hyperplanes orthogonal to `b j` at distance at most `ε`.
      have hslab {r r' : ℝ} (hr : r + r' ≤ ε) :
          HasBoundedPotentials 𝒟
            (Y ⊓ affineOpenHalfSpace c (b j) r ⊓ affineOpenHalfSpace c (-b j) r') := by
        refine ih _ (inf_le_left.trans (inf_le_left.trans hY)) (fun i hi => ?_)
          fun i hi x hx y hy => ?_
        · have hij : ⟪b j, b i⟫ = 0 := b.orthonormal.inner_eq_zero fun h => hj (h ▸ hi)
          exact ((hsol i (Finset.mem_insert_of_mem hi)).inter
            (isSolidAlong_affineOpenHalfSpace_of_inner_eq_zero hij c r)).inter
              (isSolidAlong_affineOpenHalfSpace_of_inner_eq_zero
                (by rw [inner_neg_left, hij, neg_zero]) c r')
        · rcases eq_or_ne i j with rfl | hij
          · have h₁ := mem_affineOpenHalfSpace.1 hx.1.2
            have h₂ := mem_affineOpenHalfSpace.1 hy.2
            rw [inner_neg_left] at h₂
            linarith
          · exact hshort i (by simp [hij, hi]) x hx.1.1 y hy.1.1
      have hslab' {r r' : ℝ} (hr : r + r' ≤ ε) :
          HasBoundedPotentials 𝒟
            (Y ⊓ affineOpenHalfSpace c (-b j) r' ⊓ affineOpenHalfSpace c (b j) r) :=
        inf_right_comm Y _ _ ▸ hslab hr
      refine hasBoundedPotentials_of_slabs hd hY hYb hn hYj (half_pos hε) ?_ fun a _ =>
        hslab (by linarith)
      refine hasBoundedPotentials_of_slabs hd (inf_le_left.trans hY) (hYb.subset inf_le_left) hn'
        (hYj.inter (isSolidAlong_affineOpenHalfSpace hn.le c (half_pos hε))).neg (half_pos hε)
        (hslab (by linarith)) fun a _ => ?_
      rw [neg_neg]
      exact (hslab' (r := -a) (r' := a + ε / 2) (by linarith)).mono
        (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left))
  exact key Finset.univ X le_rfl (fun i _ => hX i) fun i hi => absurd (Finset.mem_univ i) hi

/-! ### The bounds -/

/-- **Global potentials with bounds, in the critical norm.** In dimension `d ≥ 3`, let `X` be a
bounded open set which is solid along the vectors of an orthonormal basis `b`, with respect to a
point `c`: it contains the segment from each of its points `x` to the projection of `x` on each
hyperplane `⟪b i, x - c⟫ = 0`. Let `ℓ > 0` and `M` be given. There is a constant `C` such that every
rough connection on `X`

* whose cover has the Lebesgue number `ℓ`, that is, every `B(x, ℓ) ∩ X` with `x ∈ X` lies in some
  member `U i` of the cover,
* where `i` can be chosen such that the local potential `A i` has
  `‖A i‖_{L^d} + ‖D (A i)‖_{L^{d/2}} ≤ M` on `B(x, ℓ) ∩ X`,

has a potential over `X` with `‖A‖_{L^d(X)} + ‖DA‖_{L^{d/2}(X)} ≤ C`. -/
theorem exists_forall_isPotentialOn_eLpNormW1_le {ι : Type*} [Fintype ι] (hd : 3 ≤ finrank ℝ E)
    (hXb : IsBounded (X : Set E)) (b : OrthonormalBasis ι ℝ E) (c : E)
    (hX : ∀ i, IsSolidAlong c (b i) (X : Set E)) {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ D : RoughConnection.{w} S X μ,
      (∀ x ∈ X, ∃ i, ball x ℓ ∩ X ⊆ D.bundle.cover i ∧
        eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) (⟨ball x ℓ, isOpen_ball⟩ ⊓ X)
          (D.connection.potential i) μ ≤ M) →
      ∃ T A, D.connection.IsPotentialOn X T A ∧
        eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) X A μ ≤ C := by
  have hε : 0 < ℓ / (Fintype.card ι + 1) := by positivity
  obtain ⟨C, hC⟩ : HasBoundedPotentials {D : RoughConnection.{w} S X μ | ∀ x ∈ X, ∃ i,
      ball x ℓ ∩ X ⊆ D.bundle.cover i ∧ eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2)
        (⟨ball x ℓ, isOpen_ball⟩ ⊓ X) (D.connection.potential i) μ ≤ M} X := by
    refine hasBoundedPotentials_of_short hd hXb b hX hε fun Y hY hs =>
      ⟨M, fun D hD => ?_⟩
    rcases (Y : Set E).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [Opens.coe_eq_empty.1 he]
      exact ⟨0, 0, D.connection.isPotentialOn_bot 0 0, by simp⟩
    · obtain ⟨i, hi, hM⟩ := hD x (hY hx)
      have hYx : Y ≤ ⟨ball x ℓ, isOpen_ball⟩ ⊓ X := fun y hy => ⟨?_, hY hy⟩
      · exact ⟨_, _, (D.connection.isPotentialOn_transition i).mono (hYx.trans hi),
          (eLpNormW1_mono hYx).trans hM⟩
      · -- All coordinates of `y - x` are less than `ℓ / (d + 1)`.
        refine mem_ball_iff_norm.2 ?_
        calc ‖y - x‖ ≤ ∑ i : ι, ℓ / (Fintype.card ι + 1) := by
              refine (b.norm_le_sum_norm_inner (y - x)).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [Real.norm_eq_abs, ← sub_sub_sub_cancel_right y x c, inner_sub_right]
              exact (abs_sub_lt_iff.2 ⟨hs k y hy x hx, hs k x hx y hy⟩).le
          _ = Fintype.card ι * (ℓ / (Fintype.card ι + 1)) := by simp
          _ < ℓ := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              linarith
  exact ⟨C, fun D hD => hC D hD⟩

/-- **Global potentials with bounds, in `W^{1,d/2}` on a ball.** In dimension `d ≥ 3`, let `R`,
`ℓ > 0` and `M` be given. There is a constant `C`, depending also on the structure group, such that
every rough connection on the ball `B(c, R)`

* such that every `B(x, ℓ) ∩ B(c, R)` with `x ∈ B(c, R)` lies in some member `U i` of the cover,
* where `i` can be chosen such that the local potential `A i` has `W^{1,d/2}` norm at most `M` on
  `B(x, ℓ) ∩ B(c, R)`,

is equivalent to the connection of a global potential whose `W^{1,d/2}` norm on `B(c, R)` is at most
`C`. The members of the cover can be any open sets, and their number is not bounded. For example,
they can be the traces on `B(c, R)` of unit balls. The norm
`‖A‖_{L^{d/2}} + ‖DA‖_{L^{d/2}}` is `TauCeti.eLpNormW1 (d/2) (d/2)`. -/
theorem exists_forall_isEquivalent_ofPotential_le (hd : 3 ≤ finrank ℝ E) (c : E) (R : ℝ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ D : RoughConnection.{w} S ⟨ball c R, isOpen_ball⟩ μ,
      (∀ x ∈ ball c R, ∃ i, ball x ℓ ∩ ball c R ⊆ D.bundle.cover i ∧
        eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2)
          (⟨ball x ℓ, isOpen_ball⟩ ⊓ ⟨ball c R, isOpen_ball⟩) (D.connection.potential i) μ ≤ M) →
      ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra)
        (hA : S.IsRoughPotential ⟨ball c R, isOpen_ball⟩ A μ),
        D.IsEquivalent (ofPotential.{w₁} hA) ∧
          eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2) ⟨ball c R, isOpen_ball⟩ A μ ≤ C := by
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  have hexp : (finrank ℝ E : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (finrank ℝ E / 2 : ℝ≥0∞)⁻¹ := by
    have := ENNReal.HolderTriple.div_two (finrank ℝ E)
    exact ENNReal.HolderTriple.inv_add_inv_eq_inv _ _ _
  -- The Sobolev inequality, with one constant for all the sets `B(x, ℓ) ∩ B(c, R)`.
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ (0 < R → m ≤ μ.real (ball (0 : E) (min ℓ R / 2))) := by
    rcases lt_or_ge 0 R with hR | hR
    · exact ⟨_, measureReal_ball_pos μ 0 (by positivity), fun _ => le_rfl⟩
    · exact ⟨1, one_pos, fun h => absurd h hR.not_gt⟩
  obtain ⟨K, hK⟩ := exists_eLpNormW1_le_mul_eLpNormW1_of_convex (F := E →L[ℝ] S.NormedLieAlgebra)
    (μ := μ) hp (ENNReal.natCast_ne_top _) hexp hm (2 * ℓ)
  obtain ⟨C, hC⟩ := exists_forall_isPotentialOn_eLpNormW1_le.{w} (S := S) (μ := μ)
    (X := ⟨ball c R, isOpen_ball⟩) hd isBounded_ball (stdOrthonormalBasis ℝ E) c
    (fun i => isSolidAlong_ball ((stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i).le c R) hℓ
    (K * M)
  let C' : ℝ≥0∞ := (μ (ball c R) ^
    (1 / (finrank ℝ E / 2 : ℝ≥0∞).toReal - 1 / (finrank ℝ E : ℝ≥0∞).toReal) + 1) * C
  have hC' : C' ≠ ∞ := by
    have h := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg (one_pos.trans_le hp).ne'
      (ENNReal.half_le_self (a := finrank ℝ E))
    have := ENNReal.rpow_ne_top_of_nonneg h (measure_ball_lt_top (μ := μ) (x := c) (r := R)).ne
    simp only [C']
    finiteness
  refine ⟨C'.toNNReal, fun D hD => ?_⟩
  obtain ⟨T, A, hA, hAC⟩ := hC D fun x hx => by
    obtain ⟨i, hi, hM⟩ := hD x hx
    obtain ⟨y, hy⟩ := exists_ball_subset_ball_inter_ball E (ball_subset_closedBall hx) ℓ
    have hb : IsBounded (ball x ℓ ∩ ball c R) := isBounded_ball.subset inter_subset_left
    refine ⟨i, hi, ?_⟩
    rw [ENNReal.coe_mul]
    refine (hK (Ω := ⟨ball x ℓ, isOpen_ball⟩ ⊓ ⟨ball c R, isOpen_ball⟩)
      ((convex_ball x ℓ).inter (convex_ball c R)) hb
      ((diam_mono inter_subset_left isBounded_ball).trans (diam_ball hℓ.le)) ?_ _).trans
      (by gcongr)
    refine (hmle (pos_of_mem_ball hx)).trans ?_
    rw [← Measure.addHaar_real_ball_center μ y]
    exact measureReal_mono hy hb.measure_lt_top.ne
  refine ⟨A, hA.isRoughPotential hd le_rfl,
    (isEquivalent_ofPotential_iff_isPotentialOn _ hd).2 ⟨T, hA⟩, ?_⟩
  rw [ENNReal.coe_toNNReal hC']
  exact (eLpNormW1_le_mul_of_exponent_le ENNReal.half_le_self).trans (mul_le_mul' le_rfl hAC)

/-- **Covers by balls of radius `1/2`.** In dimension `d ≥ 3`, let `R` and `M` be given. There is a
constant `C`, depending also on the structure group, such that every rough connection on the ball
`B(c, R)`

* whose cover has members `U i ⊇ B(z_i, 1) ∩ B(c, R)`, for points `z_i` such that the balls
  `B(z_i, 1/2)` cover `B(c, R)`,
* and whose local potentials `A i` have `W^{1,d/2}` norms at most `M` on `B(z_i, 1) ∩ B(c, R)`,

is equivalent to the connection of a global potential whose `W^{1,d/2}` norm on `B(c, R)` is at most
`C`. This is
`TauCeti.CompactMatrixStructureGroup.RoughConnection.exists_forall_isEquivalent_ofPotential_le`, as
`1/2` is a Lebesgue number of such a cover. -/
theorem exists_forall_isEquivalent_ofPotential_le_of_half_ball (hd : 3 ≤ finrank ℝ E) (c : E)
    (R : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (D : RoughConnection.{w} S ⟨ball c R, isOpen_ball⟩ μ) (z : D.bundle.ι → E),
      (∀ i, ball (z i) 1 ∩ ball c R ⊆ D.bundle.cover i) →
      ball c R ⊆ ⋃ i, ball (z i) (1 / 2) →
      (∀ i, eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2)
        (⟨ball (z i) 1, isOpen_ball⟩ ⊓ ⟨ball c R, isOpen_ball⟩) (D.connection.potential i) μ ≤ M) →
      ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra)
        (hA : S.IsRoughPotential ⟨ball c R, isOpen_ball⟩ A μ),
        D.IsEquivalent (ofPotential.{w₁} hA) ∧
          eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2) ⟨ball c R, isOpen_ball⟩ A μ ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_isEquivalent_ofPotential_le.{w, w₁} (S := S) (μ := μ) hd c R
    (ℓ := 1 / 2) (by norm_num) M
  refine ⟨C, fun D z hcov hhalf hM => hC D fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hhalf hx)
  have hsub : ball x (1 / 2) ∩ ball c R ⊆ ball (z i) 1 ∩ ball c R :=
    inter_subset_inter_left _ (ball_subset_ball' (by linarith [mem_ball.1 hi]))
  exact ⟨i, hsub.trans (hcov i), (eLpNormW1_mono hsub).trans (hM i)⟩

end TauCeti.CompactMatrixStructureGroup.RoughConnection

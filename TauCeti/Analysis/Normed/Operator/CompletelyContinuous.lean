/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import TauCeti.Analysis.Normed.Operator.RingOpNorm
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# Completely continuous operators over a coefficient ring

A continuous linear map `u : M →L[R] N` between seminormed modules over a ring `R` is
*completely continuous* (`ContinuousLinearMap.IsCompletelyContinuous`) if it can be approximated
uniformly by continuous maps of finite rank: for every `ε > 0` there is a continuous `v` whose
range lies in a finitely generated submodule (`LinearMap.IsFiniteRank`) with
`‖u x - v x‖ ≤ ε * ‖x‖` for all `x`. These are the operators of Serre's and Coleman's
Fredholm theory over Banach algebras such as affinoid algebras, where the scalar ring is not a
field and finite rank must be read relative to that ring.

The approximation is phrased through uniform bounds rather than through the operator norm, so
that the definition carries no junk value over scalar rings where continuous maps need not be
bounded. Over Tate scalars (`TauCeti.NormedRing.IsTate`), in particular over every nontrivially
normed field, it is approximation in the operator norm `ContinuousLinearMap.ringOpNorm`
(`ContinuousLinearMap.isCompletelyContinuous_iff_ringOpNorm`).

Over Tate scalars complete continuity is also a condition on lattices rather than norms: for a
bounded neighbourhood `M₀` of zero in the source, such as a bounded open lattice, `u` is
completely continuous exactly when for every neighbourhood `V` of zero in the target some
continuous map `g` of finite rank satisfies `(u - g)(M₀) ⊆ V`. This is the form in which complete
continuity is stated for Banach modules given by lattices rather than by norms. The condition
involves only the set `M₀` and the neighbourhoods of zero in the target, so different bounded open
lattices give the same notion, and so do equivalent norms (complete continuity is invariant under
continuous linear equivalences).

Completely continuous maps are closed under addition, scalar multiplication and uniform
approximation, under composition on either side with bounded continuous linear maps, and over
Tate scalars under composition on either side with arbitrary continuous linear maps. The
identity of a complete normed module is completely continuous exactly when the module is finitely
generated. More generally, a completely continuous endomorphism `u` with `(1 - u) ^ n = 0`
forces finite generation over an arbitrary coefficient ring. Only the error in approximating
`u` by a finite-rank map needs a uniform norm bound.

Over an algebra `A` over a nontrivially normed field `K`, *strict* complete continuity
(`ContinuousLinearMap.IsStrictlyCompletelyContinuous`) also controls the approximants integrally:
after multiplication by one nonzero scalar of `K`, the same for all of them, each approximant maps
a lattice of the source into a finitely generated submodule of a lattice of the target.

## Main definitions

* `ContinuousLinearMap.IsCompletelyContinuous`: uniform approximability by continuous linear maps
  of finite rank, characterized by `ContinuousLinearMap.isCompletelyContinuous_iff`.
* `ContinuousLinearMap.IsStrictlyCompletelyContinuous`: uniform approximability by continuous
  linear maps that one common nonzero scalar carries into finitely generated integral submodules.

## Main results

* `LinearMap.IsFiniteRank.isCompletelyContinuous`: continuous maps of finite rank are completely
  continuous.
* `ContinuousLinearMap.isCompletelyContinuous_of_forall_approx`,
  `ContinuousLinearMap.isCompletelyContinuous_of_tendsto`,
  `ContinuousLinearMap.isClosed_setOf_isCompletelyContinuous`: complete continuity is closed under
  uniform approximation, under operator-norm limits over Tate scalars, and is a closed condition
  over a nontrivially normed field.
* `ContinuousLinearMap.isCompletelyContinuous_iff_forall_mapsTo`,
  `Filter.HasBasis.isCompletelyContinuous_iff_forall_mapsTo`: the lattice
  criterion over Tate scalars, for a bounded neighbourhood of zero in the source and all (or a
  basis of) neighbourhoods of zero in the target.
* `Filter.HasBasis.isCompletelyContinuous_iff_exists_fg_range_le_span`: in a scalar tower the
  lattice criterion can use approximants taking values in the coefficient-ring span of finitely
  many generators over the smaller ring.
* `ContinuousLinearMap.IsCompletelyContinuous.clm_comp`,
  `ContinuousLinearMap.IsCompletelyContinuous.comp_clm`: the ideal property over Tate scalars,
  and `ContinuousLinearEquiv.comp_isCompletelyContinuous_iff`,
  `ContinuousLinearEquiv.isCompletelyContinuous_comp_iff`: invariance under continuous
  linear equivalences, hence under equivalent norms.
* `ContinuousLinearMap.IsCompletelyContinuous.clm_comp_of_bound`,
  `ContinuousLinearMap.IsCompletelyContinuous.comp_clm_of_bound`: composition on either side with
  a bounded continuous linear map, over any ring.
* `ContinuousLinearMap.isCompletelyContinuous_id_iff`: the identity of a complete normed module is
  completely continuous if and only if the module is finitely generated.
* `ContinuousLinearMap.IsCompletelyContinuous.finite_of_one_sub_pow_eq_zero`: a completely
  continuous `u` with `(1 - u) ^ n = 0` forces the module to be finitely generated.
* `ContinuousLinearMap.IsStrictlyCompletelyContinuous.isCompletelyContinuous`: strict complete
  continuity implies complete continuity if `M₀` is a neighbourhood of zero.
* `ContinuousLinearMap.isStrictlyCompletelyContinuous_congr_lattice`: strict complete continuity
  does not depend on the bounded open lattices, nor on the bounded open coefficient ring.
* `ContinuousLinearMap.eventually_norm_sub_sum_smulRight_apply_le`,
  `ContinuousLinearMap.tendsto_norm_sub_sum_smulRight`: if `v i` is uniformly bounded, `n i` tends
  to zero in an ultrametric module and `∑ i, v i x • n i` converges to `u x` for every `x`, then
  the finite truncations converge to `u` uniformly and in the operator norm.
* `ContinuousLinearMap.isStrictlyCompletelyContinuous_tsum`: under the same hypotheses over a
  normed `K`-algebra, `u` is strictly completely continuous for bounded `M₀` and open `A₀`, `N₀`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §§2–3.
* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127** (1997),
  417–479, Appendix A.
* C. Johansson and J. Newton, *Extended eigenvarieties for overconvergent cohomology*,
  arXiv:1604.07739, §2.1.
* R. Kiehl, *Der Endlichkeitssatz für eigentliche Abbildungen in der nichtarchimedischen
  Funktionentheorie*, Invent. Math. **2** (1967), 191–214, §1, Definition 1.1.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics **2105** (2014),
  §6.4, Definition 1 and Proposition 2.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

section Ring

variable {R M N : Type*} [Ring R] [SeminormedAddCommGroup M] [Module R M]
  [SeminormedAddCommGroup N] [Module R N]

/-- A continuous linear map `u` is **completely continuous** if it is a uniform limit of
continuous linear maps of finite rank: for every `ε > 0` there is a continuous linear `v` whose
range lies in a finitely generated submodule with `‖u x - v x‖ ≤ ε * ‖x‖` for every `x`. -/
def IsCompletelyContinuous (u : M →L[R] N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : M →L[R] N, (v : M →ₗ[R] N).IsFiniteRank ∧
    ∀ x, ‖u x - v x‖ ≤ ε * ‖x‖

/-- Unfolding `ContinuousLinearMap.IsCompletelyContinuous`: `u` is completely continuous iff for
every `ε > 0` some continuous linear map of finite rank is uniformly `ε`-close to `u`. -/
theorem isCompletelyContinuous_iff {u : M →L[R] N} :
    u.IsCompletelyContinuous ↔ ∀ ε : ℝ, 0 < ε → ∃ v : M →L[R] N,
      (v : M →ₗ[R] N).IsFiniteRank ∧ ∀ x, ‖u x - v x‖ ≤ ε * ‖x‖ :=
  Iff.rfl

/-- A continuous linear map of finite rank is completely continuous. -/
theorem _root_.LinearMap.IsFiniteRank.isCompletelyContinuous {u : M →L[R] N}
    (hu : (u : M →ₗ[R] N).IsFiniteRank) : u.IsCompletelyContinuous :=
  fun ε hε ↦ ⟨u, hu, fun x ↦ by rw [sub_self, norm_zero]; positivity⟩

@[simp]
theorem isCompletelyContinuous_zero : (0 : M →L[R] N).IsCompletelyContinuous :=
  LinearMap.IsFiniteRank.zero.isCompletelyContinuous

/-- Every continuous linear map into a finitely generated module is completely continuous. -/
theorem isCompletelyContinuous_of_finite [Module.Finite R N] (u : M →L[R] N) :
    u.IsCompletelyContinuous :=
  LinearMap.IsFiniteRank.of_finite_rng.isCompletelyContinuous

/-- **Complete continuity is closed under uniform approximation.** A continuous linear map that
is, for every `ε > 0`, uniformly `ε`-close to a completely continuous map is completely
continuous. -/
theorem isCompletelyContinuous_of_forall_approx {u : M →L[R] N}
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : M →L[R] N, v.IsCompletelyContinuous ∧
      ∀ x, ‖u x - v x‖ ≤ ε * ‖x‖) :
    u.IsCompletelyContinuous := by
  intro ε hε
  obtain ⟨v, hv, huv⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨w, hw, hvw⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨w, hw, fun x ↦ ?_⟩
  calc ‖u x - w x‖ ≤ ‖u x - v x‖ + ‖v x - w x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 * ‖x‖ + ε / 2 * ‖x‖ := add_le_add (huv x) (hvw x)
    _ = ε * ‖x‖ := by ring

theorem IsCompletelyContinuous.add {u u' : M →L[R] N} (hu : u.IsCompletelyContinuous)
    (hu' : u'.IsCompletelyContinuous) : (u + u').IsCompletelyContinuous := by
  intro ε hε
  obtain ⟨v, hv, huv⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨v', hv', huv'⟩ := hu' (ε / 2) (half_pos hε)
  refine ⟨v + v', by simpa using hv.add hv', fun x ↦ ?_⟩
  calc ‖(u + u') x - (v + v') x‖ = ‖(u x - v x) + (u' x - v' x)‖ := by
        rw [add_apply, add_apply, add_sub_add_comm]
    _ ≤ ‖u x - v x‖ + ‖u' x - v' x‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖x‖ + ε / 2 * ‖x‖ := add_le_add (huv x) (huv' x)
    _ = ε * ‖x‖ := by ring

theorem IsCompletelyContinuous.neg {u : M →L[R] N} (hu : u.IsCompletelyContinuous) :
    (-u).IsCompletelyContinuous := by
  intro ε hε
  obtain ⟨v, hv, huv⟩ := hu ε hε
  refine ⟨-v, by simpa using hv.neg, fun x ↦ ?_⟩
  rw [neg_apply, neg_apply, neg_sub_neg, norm_sub_rev]
  exact huv x

/-- Complete continuity is invariant under negation. -/
@[simp]
theorem IsCompletelyContinuous.neg_iff {u : M →L[R] N} :
    (-u).IsCompletelyContinuous ↔ u.IsCompletelyContinuous :=
  ⟨fun hu ↦ by simpa using hu.neg, IsCompletelyContinuous.neg⟩

theorem IsCompletelyContinuous.sub {u u' : M →L[R] N} (hu : u.IsCompletelyContinuous)
    (hu' : u'.IsCompletelyContinuous) : (u - u').IsCompletelyContinuous :=
  sub_eq_add_neg u u' ▸ hu.add hu'.neg

theorem IsCompletelyContinuous.smul {S : Type*} [SeminormedRing S] [DistribMulAction S N]
    [IsBoundedSMul S N] [SMulCommClass R S N] {u : M →L[R] N} (hu : u.IsCompletelyContinuous)
    (c : S) : (c • u).IsCompletelyContinuous := by
  intro ε hε
  obtain ⟨v, hv, huv⟩ := hu (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨c • v, by simpa using hv.smul c, fun x ↦ ?_⟩
  calc ‖(c • u) x - (c • v) x‖ = ‖c • (u x - v x)‖ := by rw [smul_apply, smul_apply, smul_sub]
    _ ≤ ‖c‖ * ‖u x - v x‖ := norm_smul_le _ _
    _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1) * ‖x‖) :=
        mul_le_mul (by linarith) (huv x) (norm_nonneg _) (by positivity)
    _ = ε * ‖x‖ := by field_simp

/-- A completely continuous map is approximated on every bounded set `M₀` by continuous maps of
finite rank, up to an arbitrary neighbourhood `V` of zero: some `g` of finite rank maps `M₀` into
`V` after subtraction from `u`. -/
theorem IsCompletelyContinuous.exists_isFiniteRank_mapsTo {u : M →L[R] N}
    (hu : u.IsCompletelyContinuous) {M₀ : Set M} (hM₀ : Bornology.IsBounded M₀) {V : Set N}
    (hV : V ∈ 𝓝 0) :
    ∃ g : M →L[R] N, (g : M →ₗ[R] N).IsFiniteRank ∧ Set.MapsTo (u - g) M₀ V := by
  obtain ⟨C, hC⟩ := hM₀.exists_norm_le
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
  have hD : 0 < |C| + 1 := by positivity
  obtain ⟨g, hg, hug⟩ := hu (δ / (|C| + 1)) (div_pos hδ hD)
  refine ⟨g, hg, fun x hx ↦ hδV ?_⟩
  rw [mem_ball_zero_iff, sub_apply]
  calc ‖u x - g x‖ ≤ δ / (|C| + 1) * ‖x‖ := hug x
    _ < δ / (|C| + 1) * (|C| + 1) := by
        gcongr
        exact (hC x hx).trans_lt ((le_abs_self C).trans_lt (lt_add_one _))
    _ = δ := div_mul_cancel₀ δ hD.ne'

/-- Postcomposing a completely continuous map with a continuous linear map bounded by `C`, that is
with `‖g y‖ ≤ C * ‖y‖`, gives a completely continuous map. Over Tate scalars every continuous
linear map is bounded (`ContinuousLinearMap.IsCompletelyContinuous.clm_comp`). -/
theorem IsCompletelyContinuous.clm_comp_of_bound {P : Type*} [SeminormedAddCommGroup P]
    [Module R P] {u : M →L[R] N} (hu : u.IsCompletelyContinuous) (g : N →L[R] P) {C : ℝ}
    (hg : ∀ y, ‖g y‖ ≤ C * ‖y‖) : (g.comp u).IsCompletelyContinuous := by
  intro ε hε
  obtain ⟨D, hD, hg'⟩ := exists_pos_bound_of_bound C hg
  obtain ⟨v, hv, huv⟩ := hu (ε / D) (div_pos hε hD)
  refine ⟨g.comp v, by simpa using hv.comp_left (g : N →ₗ[R] P), fun x ↦ ?_⟩
  calc ‖g.comp u x - g.comp v x‖ = ‖g (u x - v x)‖ := by rw [comp_apply, comp_apply, map_sub]
    _ ≤ D * ‖u x - v x‖ := hg' _
    _ ≤ D * (ε / D * ‖x‖) := by gcongr; exact huv x
    _ = ε * ‖x‖ := by field_simp

/-- Precomposing a completely continuous map with a continuous linear map bounded by `C`, that is
with `‖f x‖ ≤ C * ‖x‖`, gives a completely continuous map. Over Tate scalars every continuous
linear map is bounded (`ContinuousLinearMap.IsCompletelyContinuous.comp_clm`). -/
theorem IsCompletelyContinuous.comp_clm_of_bound {L : Type*} [SeminormedAddCommGroup L]
    [Module R L] {u : M →L[R] N} (hu : u.IsCompletelyContinuous) (f : L →L[R] M) {C : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ C * ‖x‖) : (u.comp f).IsCompletelyContinuous := by
  intro ε hε
  obtain ⟨D, hD, hf'⟩ := exists_pos_bound_of_bound C hf
  obtain ⟨v, hv, huv⟩ := hu (ε / D) (div_pos hε hD)
  refine ⟨v.comp f, by simpa using hv.comp_right (f : L →ₗ[R] M), fun x ↦ ?_⟩
  calc ‖u.comp f x - v.comp f x‖ ≤ ε / D * ‖f x‖ := huv (f x)
    _ ≤ ε / D * (D * ‖x‖) := by gcongr; exact hf' x
    _ = ε * ‖x‖ := by field_simp

end Ring

section Tate

open scoped TauCeti.RingOpNorm

variable {R L M N P : Type*} [SeminormedRing R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup L] [Module R L] [IsBoundedSMul R L]
  [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]
  [SeminormedAddCommGroup N] [Module R N] [IsBoundedSMul R N]
  [SeminormedAddCommGroup P] [Module R P] [IsBoundedSMul R P]

/-- Over Tate scalars, a continuous linear map is completely continuous if and only if it is a
limit of continuous maps of finite rank in the operator norm. -/
theorem isCompletelyContinuous_iff_ringOpNorm {u : M →L[R] N} :
    u.IsCompletelyContinuous ↔
      ∀ ε : ℝ, 0 < ε → ∃ v : M →L[R] N, (v : M →ₗ[R] N).IsFiniteRank ∧ ‖u - v‖ < ε := by
  refine ⟨fun hu ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨v, hv, huv⟩ := hu (ε / 2) (half_pos hε)
    exact ⟨v, hv, (ringOpNorm_le_bound _ (half_pos hε).le (by simpa using huv)).trans_lt
      (half_lt_self hε)⟩
  · obtain ⟨v, hv, huv⟩ := h ε hε
    exact ⟨v, hv, fun x ↦ by simpa using le_of_ringOpNorm_le (u - v) huv.le x⟩

/-- Over Tate scalars, an operator-norm limit of completely continuous maps is completely
continuous. -/
theorem isCompletelyContinuous_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : M →L[R] N} {v : ι → M →L[R] N} (h : Tendsto (fun i ↦ ‖u - v i‖) l (𝓝 0))
    (hv : ∀ᶠ i in l, (v i).IsCompletelyContinuous) : u.IsCompletelyContinuous :=
  isCompletelyContinuous_of_forall_approx fun ε hε ↦
    have ⟨i, hvi, hi⟩ := (hv.and (h.eventually (gt_mem_nhds hε))).exists
    ⟨v i, hvi, fun x ↦ by simpa using le_of_ringOpNorm_le _ hi.le x⟩

/-- **The lattice criterion for complete continuity.** Over Tate scalars, let `M₀` be a bounded
neighbourhood of zero in `M`, such as a bounded open lattice. A continuous linear map `u` is
completely continuous if and only if for every neighbourhood `V` of zero in `N` some continuous
map `g` of finite rank satisfies `(u - g)(M₀) ⊆ V`.

The condition only involves the neighbourhoods of zero in `N` and the set `M₀`, so replacing `M₀`
by another bounded neighbourhood of zero does not change it. -/
theorem isCompletelyContinuous_iff_forall_mapsTo {u : M →L[R] N} {M₀ : Set M} (hM₀ : M₀ ∈ 𝓝 0)
    (hbdd : Bornology.IsBounded M₀) :
    u.IsCompletelyContinuous ↔ ∀ V ∈ 𝓝 (0 : N),
      ∃ g : M →L[R] N, (g : M →ₗ[R] N).IsFiniteRank ∧ Set.MapsTo (u - g) M₀ V := by
  refine ⟨fun hu V hV ↦ hu.exists_isFiniteRank_mapsTo hbdd hV, fun h ↦ ?_⟩
  obtain ⟨ϖ⟩ := TauCeti.NormedRing.IsTate.nonempty_pseudoUniformizer (R := R)
  obtain ⟨r, hr, hrM₀⟩ := Metric.mem_nhds_iff.mp hM₀
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr ϖ.norm_lt_one
  have hϖ : 0 < ‖(ϖ.unit : R)‖ ^ ((k : ℤ) + 1) := zpow_pos ϖ.norm_pos _
  refine isCompletelyContinuous_iff_ringOpNorm.mpr fun ε hε ↦ ?_
  -- Approximate `u` within `ε / 2 * ‖ϖ‖ ^ (k + 1)` on the ball of radius `r > ‖ϖ‖ ^ k`; rescaling
  -- by powers of `ϖ` turns this into the operator-norm bound `‖u - g‖ ≤ ε / 2`.
  obtain ⟨g, hg, hug⟩ := h _ (Metric.ball_mem_nhds 0 (mul_pos (half_pos hε) hϖ))
  refine ⟨g, hg, ?_⟩
  have hle := ϖ.ringOpNorm_le_of_forall_norm_lt (u - g) k (by rwa [zpow_natCast])
    fun x hx ↦
      (mem_ball_zero_iff.mp (hug (hrM₀ (mem_ball_zero_iff.mpr hx)))).le
  rw [mul_inv_cancel_right₀ hϖ.ne'] at hle
  exact hle.trans_lt (half_lt_self hε)

/-- The lattice criterion `ContinuousLinearMap.isCompletelyContinuous_iff_forall_mapsTo` with the
neighbourhoods of zero in `N` restricted to a basis, such as a basis of open lattices. -/
theorem _root_.Filter.HasBasis.isCompletelyContinuous_iff_forall_mapsTo {ι : Sort*} {p : ι → Prop}
    {V : ι → Set N} (hV : (𝓝 (0 : N)).HasBasis p V) {u : M →L[R] N} {M₀ : Set M}
    (hM₀ : M₀ ∈ 𝓝 0) (hbdd : Bornology.IsBounded M₀) :
    u.IsCompletelyContinuous ↔ ∀ i, p i →
      ∃ g : M →L[R] N, (g : M →ₗ[R] N).IsFiniteRank ∧ Set.MapsTo (u - g) M₀ (V i) := by
  rw [ContinuousLinearMap.isCompletelyContinuous_iff_forall_mapsTo hM₀ hbdd]
  exact hV.forall_iff fun _ _ hst ⟨g, hg, hug⟩ ↦ ⟨g, hg, hug.mono_right hst⟩

/-- The lattice criterion in a scalar tower: a map is completely continuous if and only if on
the bounded zero neighbourhood `M₀` it can be approximated, to each precision in the target
basis, by a continuous map whose image lies in the `R`-span of a finitely generated
`S`-submodule. In particular, `S` can be a ring of definition of the Tate coefficient ring `R`. -/
theorem _root_.Filter.HasBasis.isCompletelyContinuous_iff_exists_fg_range_le_span
    {ι : Sort*} {p : ι → Prop} {V : ι → Set N} (hV : (𝓝 (0 : N)).HasBasis p V)
    (S : Type*) [Semiring S] [SMul S R] [Module S N] [IsScalarTower S R N]
    {u : M →L[R] N} {M₀ : Set M} (hM₀ : M₀ ∈ 𝓝 0) (hbdd : Bornology.IsBounded M₀) :
    u.IsCompletelyContinuous ↔ ∀ i, p i →
      ∃ (g : M →L[R] N) (L : Submodule S N),
        L.FG ∧ LinearMap.range (g : M →ₗ[R] N) ≤ Submodule.span R (L : Set N) ∧
          Set.MapsTo (u - g) M₀ (V i) := by
  rw [hV.isCompletelyContinuous_iff_forall_mapsTo hM₀ hbdd]
  simp only [LinearMap.isFiniteRank_iff_exists_fg_range_le_span S, ← and_assoc, exists_and_right]

omit [IsBoundedSMul R M] in
/-- Over Tate scalars, postcomposing a completely continuous map with a continuous linear map
gives a completely continuous map. -/
theorem IsCompletelyContinuous.clm_comp {u : M →L[R] N} (hu : u.IsCompletelyContinuous)
    (g : N →L[R] P) : (g.comp u).IsCompletelyContinuous :=
  have ⟨_, _, hg⟩ := ringOpNorm_bound g
  hu.clm_comp_of_bound g hg

omit [IsBoundedSMul R N] in
/-- Over Tate scalars, precomposing a completely continuous map with a continuous linear map
gives a completely continuous map. -/
theorem IsCompletelyContinuous.comp_clm {u : M →L[R] N} (hu : u.IsCompletelyContinuous)
    (f : L →L[R] M) : (u.comp f).IsCompletelyContinuous :=
  have ⟨_, _, hf⟩ := ringOpNorm_bound f
  hu.comp_clm_of_bound f hf

omit [IsBoundedSMul R M] in
/-- Over Tate scalars, complete continuity is unchanged by postcomposition with a continuous linear
equivalence; in particular it does not depend on the choice of an equivalent norm on the
target. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.comp_isCompletelyContinuous_iff (e : N ≃L[R] P)
    {u : M →L[R] N} :
    ((e : N →L[R] P).comp u).IsCompletelyContinuous ↔ u.IsCompletelyContinuous :=
  ⟨fun h ↦ by simpa [← comp_assoc] using h.clm_comp (e.symm : P →L[R] N), fun h ↦ h.clm_comp _⟩

omit [IsBoundedSMul R N] in
/-- Over Tate scalars, complete continuity is unchanged by precomposition with a continuous linear
equivalence; in particular it does not depend on the choice of an equivalent norm on the
source. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isCompletelyContinuous_comp_iff (e : L ≃L[R] M)
    {u : M →L[R] N} :
    (u.comp (e : L →L[R] M)).IsCompletelyContinuous ↔ u.IsCompletelyContinuous :=
  ⟨fun h ↦ by simpa [comp_assoc] using h.comp_clm (e.symm : M →L[R] L), fun h ↦ h.comp_clm _⟩

end Tate

/-- Over a nontrivially normed field, the completely continuous maps form a closed subset of the
space of continuous linear maps. -/
theorem isClosed_setOf_isCompletelyContinuous {K M N : Type*} [NontriviallyNormedField K]
    [SeminormedAddCommGroup M] [NormedSpace K M] [SeminormedAddCommGroup N] [NormedSpace K N] :
    IsClosed {u : M →L[K] N | u.IsCompletelyContinuous} := by
  refine isClosed_of_closure_subset fun u hu ↦ isCompletelyContinuous_of_forall_approx fun ε hε ↦ ?_
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp hu ε hε
  rw [dist_eq_norm] at huv
  exact ⟨v, hv, fun x ↦ by simpa [dist_eq_norm] using (u - v).le_of_opNorm_le huv.le x⟩

section Strict

variable {A : Type*}

section Definition

variable (K : Type*) {S M N : Type*} [NormedField K] [Semiring S] [Ring A]
  [SeminormedAddCommGroup M] [Module A M]
  [SeminormedAddCommGroup N] [Module A N] [Module K N] [Module S N]

/-- A continuous `A`-linear map `u : M → N` is **strictly completely continuous** over `K` for a
subset `M₀` of `M` and an `S`-submodule `N₀` of `N` if there is one nonzero scalar `a : K` with
`‖a‖ ≤ 1` such that for every `ε > 0` some continuous `A`-linear `v` satisfies
`‖u x - v x‖ ≤ ε * ‖x‖` for all `x`, and `a • v` maps `M₀` into a finitely generated
`S`-submodule of `N₀`. The submodule may depend on `v`; the scalar `a` may not.

In the intended case `S` is an open bounded subring of a normed `K`-algebra `A`, and `M₀` and `N₀`
are open bounded `S`-lattices. -/
def IsStrictlyCompletelyContinuous (M₀ : Set M) (N₀ : Submodule S N) (u : M →L[A] N) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ‖a‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ v : M →L[A] N, (∀ x, ‖u x - v x‖ ≤ ε * ‖x‖) ∧
    ∃ L : Submodule S N, L.FG ∧ L ≤ N₀ ∧ Set.MapsTo (fun x ↦ a • v x) M₀ L

variable {K}

/-- Unfolding `ContinuousLinearMap.IsStrictlyCompletelyContinuous`. -/
theorem isStrictlyCompletelyContinuous_iff {M₀ : Set M} {N₀ : Submodule S N} {u : M →L[A] N} :
    u.IsStrictlyCompletelyContinuous K M₀ N₀ ↔
      ∃ a : K, a ≠ 0 ∧ ‖a‖ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ v : M →L[A] N,
        (∀ x, ‖u x - v x‖ ≤ ε * ‖x‖) ∧
          ∃ L : Submodule S N, L.FG ∧ L ≤ N₀ ∧ Set.MapsTo (fun x ↦ a • v x) M₀ L :=
  Iff.rfl

variable (K) in
/-- The zero map is strictly completely continuous for every `M₀` and `N₀`. -/
@[simp]
theorem isStrictlyCompletelyContinuous_zero (M₀ : Set M) (N₀ : Submodule S N) :
    (0 : M →L[A] N).IsStrictlyCompletelyContinuous K M₀ N₀ :=
  ⟨1, one_ne_zero, norm_one.le, fun ε hε ↦ ⟨0, fun x ↦ by simpa using by positivity,
    ⊥, Submodule.fg_bot, bot_le, fun x _ ↦ by simp⟩⟩

end Definition

variable {K M N : Type*} [NontriviallyNormedField K]
  [SeminormedAddCommGroup M] [SeminormedAddCommGroup N]

/-- **Strict complete continuity implies complete continuity**, if `M₀` is a neighbourhood of zero
in `M`. The scalars of `K` only need to act continuously on `M`. -/
theorem IsStrictlyCompletelyContinuous.isCompletelyContinuous {S : Type*} [Semiring S] [Ring A]
    [Algebra K A] [Module K M] [ContinuousSMul K M] [Module A M] [IsScalarTower K A M]
    [Module K N] [Module A N] [IsScalarTower K A N] [SMul S A] [Module S N] [IsScalarTower S A N]
    {M₀ : Set M} {N₀ : Submodule S N} {u : M →L[A] N}
    (hu : u.IsStrictlyCompletelyContinuous K M₀ N₀) (hM₀ : M₀ ∈ 𝓝 0) :
    u.IsCompletelyContinuous := by
  obtain ⟨a, ha, -, h⟩ := hu
  intro ε hε
  obtain ⟨v, huv, L, hL, -, hvL⟩ := h ε hε
  refine ⟨v, (LinearMap.isFiniteRank_iff_exists_fg_range_le_span S).mpr ⟨L, hL, ?_⟩, huv⟩
  rw [LinearMap.range_le_iff_comap, ← Submodule.restrictScalars_eq_top_iff K A M]
  exact ((absorbent_nhds_zero (𝕜 := K) hM₀).mono fun x hx ↦
    ((Submodule.span A (L : Set N)).smul_mem_iff ha).mp
      (Submodule.subset_span (hvL hx))).submodule_eq_top

/-- All small nonzero scalars carry two bounded sets into two given neighbourhoods of zero. -/
private theorem eventually_smul_mem_and_smul_mem {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace K E] [SeminormedAddCommGroup F] [NormedSpace K F] {s U : Set E} {t V : Set F}
    (hs : Bornology.IsBounded s) (hU : U ∈ 𝓝 0) (ht : Bornology.IsBounded t) (hV : V ∈ 𝓝 0) :
    ∀ᶠ c : K in 𝓝[≠] 0, c ≠ 0 ∧ ‖c‖ ≤ 1 ∧ (∀ x ∈ s, c • x ∈ U) ∧ ∀ y ∈ t, c • y ∈ V := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : K) one_pos),
    (NormedSpace.isVonNBounded_of_isBounded K hs hU).eventually_nhdsNE_zero,
    (NormedSpace.isVonNBounded_of_isBounded K ht hV).eventually_nhdsNE_zero] with c hc hc' hcs hct
  exact ⟨hc, by simpa using hc', hcs, hct⟩

section Lattice

variable [NormedSpace K M] [NormedSpace K N] [SeminormedRing A] [NormedAlgebra K A]
  [Module A M] [IsScalarTower K A M] [Module A N] [IsScalarTower K A N]

/-- Strict complete continuity passes from `M₀`, `N₀` and the coefficient ring `A₀` to `M₁`, `N₁`
and `A₁`, if `M₀`, `N₁` and `A₁` are neighbourhoods of zero and `M₁`, `N₀` and `A₀` are bounded. -/
theorem IsStrictlyCompletelyContinuous.change_lattice {A₀ A₁ : Subring A} {M₀ M₁ : Set M}
    {N₀ : Submodule A₀ N} {N₁ : Submodule A₁ N} {u : M →L[A] N}
    (hu : u.IsStrictlyCompletelyContinuous K M₀ N₀)
    (hA₀ : Bornology.IsBounded (A₀ : Set A)) (hA₁ : (A₁ : Set A) ∈ 𝓝 0)
    (hM₀ : M₀ ∈ 𝓝 0) (hM₁ : Bornology.IsBounded M₁)
    (hN₀ : Bornology.IsBounded (N₀ : Set N)) (hN₁ : (N₁ : Set N) ∈ 𝓝 0) :
    u.IsStrictlyCompletelyContinuous K M₁ N₁ := by
  obtain ⟨a, ha, ha', h⟩ := hu
  -- One small scalar `c` carries each bounded set into the matching neighbourhood of zero.
  obtain ⟨c, ⟨hc, hc', hcA, hcN⟩, hcM⟩ :=
    ((eventually_smul_mem_and_smul_mem (K := K) hA₀ hA₁ hN₀ hN₁).and
      (NormedSpace.isVonNBounded_of_isBounded K hM₁ hM₀).eventually_nhdsNE_zero).exists
  refine ⟨c * c * (a * c), by simp_all, ?_, fun ε hε ↦ ?_⟩
  · simpa using norm_mul_le_of_le (norm_mul_le_of_le hc' hc') (norm_mul_le_of_le ha' hc')
  obtain ⟨v, huv, _, ⟨t, rfl⟩, hL, hvL⟩ := h ε hε
  refine ⟨v, huv, .span A₁ ((c • ·) '' (t : Set N)),
    Submodule.fg_span (t.finite_toSet.image _), ?_, fun x hx ↦ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact hcN _ (hL (Submodule.subset_span hy))
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hvL (hcM hx))
  have hf' : ∑ y ∈ t, f y • y = (a * c) • v x := by
    simpa only [v.map_smul_of_tower, smul_smul] using hf
  simp only [mul_smul (c * c), ← hf', Finset.smul_sum]
  refine Submodule.sum_mem _ fun y hy ↦ ?_
  rw [Subring.smul_def, ← smul_eq_mul, smul_smul_smul_comm]
  exact Submodule.smul_mem _ (⟨_, hcA _ (f y).property⟩ : A₁) (Submodule.subset_span ⟨y, hy, rfl⟩)

/-- **Strict complete continuity does not depend on the lattices**: bounded neighbourhoods of zero
`M₀`, `M₁` in `M`, bounded open subrings `A₀`, `A₁` of `A`, and bounded open submodules `N₀`, `N₁`
of `N` over them give the same notion. -/
theorem isStrictlyCompletelyContinuous_congr_lattice {A₀ A₁ : Subring A} {M₀ M₁ : Set M}
    {N₀ : Submodule A₀ N} {N₁ : Submodule A₁ N} {u : M →L[A] N}
    (hA₀ : Bornology.IsBounded (A₀ : Set A)) (hA₀' : (A₀ : Set A) ∈ 𝓝 0)
    (hA₁ : Bornology.IsBounded (A₁ : Set A)) (hA₁' : (A₁ : Set A) ∈ 𝓝 0)
    (hM₀ : Bornology.IsBounded M₀) (hM₀' : M₀ ∈ 𝓝 0)
    (hM₁ : Bornology.IsBounded M₁) (hM₁' : M₁ ∈ 𝓝 0)
    (hN₀ : Bornology.IsBounded (N₀ : Set N)) (hN₀' : (N₀ : Set N) ∈ 𝓝 0)
    (hN₁ : Bornology.IsBounded (N₁ : Set N)) (hN₁' : (N₁ : Set N) ∈ 𝓝 0) :
    u.IsStrictlyCompletelyContinuous K M₀ N₀ ↔ u.IsStrictlyCompletelyContinuous K M₁ N₁ :=
  ⟨fun hu ↦ hu.change_lattice hA₀ hA₁' hM₀' hM₁ hN₀ hN₁',
    fun hu ↦ hu.change_lattice hA₁ hA₀' hM₁' hM₀ hN₁ hN₀'⟩

end Lattice

section Series

variable {ι : Type*} [SeminormedRing A] [Module A M] [Module A N] [IsBoundedSMul A N]
  [IsUltrametricDist N] {v : ι → M →L[A] A} {n : ι → N} {u : M →L[A] N} {C : ℝ}

/-- **The tail bound.** Let `∑ i, v i x • n i` converge to `u x` in an ultrametric module. If
`‖v i x‖ ≤ C * ‖x‖` and `‖n i‖ ≤ δ` for all `i` outside a finite set `s`, where `C` and `δ` are
nonnegative, then the truncation of the series to `s` is within `C * δ * ‖x‖` of `u` at `x`. -/
theorem norm_sub_sum_smulRight_apply_le {s : Finset ι} {δ : ℝ} {x : M} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hv : ∀ i ∉ s, ‖v i x‖ ≤ C * ‖x‖) (hn : ∀ i ∉ s, ‖n i‖ ≤ δ)
    (hu : HasSum (fun i ↦ v i x • n i) (u x)) :
    ‖u x - (∑ i ∈ s, (v i).smulRight (n i)) x‖ ≤ C * δ * ‖x‖ := by
  have hsum : HasSum (fun i : {i // i ∉ s} ↦ v i x • n i) (u x - ∑ i ∈ s, v i x • n i) :=
    (Finset.hasSum_compl_iff (f := fun i ↦ v i x • n i) s).mpr (by simpa using hu)
  have hle (i : {i // i ∉ s}) : ‖v i x • n i‖ ≤ C * δ * ‖x‖ :=
    calc ‖v i x • n i‖ ≤ C * ‖x‖ * δ := (norm_smul_le _ _).trans
          (mul_le_mul (hv i i.property) (hn i i.property) (norm_nonneg _) (by positivity))
      _ = C * δ * ‖x‖ := mul_right_comm _ _ _
  simpa [sum_apply] using le_of_tendsto' (Filter.Tendsto.norm hsum) fun t ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ hle i

/-- Let `v i : M →L[A] A` be uniformly bounded, let `n i` tend to zero in an ultrametric module,
and let `∑ i, v i x • n i` converge to `u x` for every `x`. Then all sufficiently large finite
truncations of the series are uniformly `ε`-close to `u`. -/
theorem eventually_norm_sub_sum_smulRight_apply_le (hv : ∀ i x, ‖v i x‖ ≤ C * ‖x‖)
    (hn : Tendsto n cofinite (𝓝 0)) (hu : ∀ x, HasSum (fun i ↦ v i x • n i) (u x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : Finset ι in atTop, ∀ x, ‖u x - (∑ i ∈ s, (v i).smulRight (n i)) x‖ ≤ ε * ‖x‖ := by
  have hD : 0 < |C| + 1 := by positivity
  have hfin := eventually_cofinite.mp
    (hn.norm.eventually (ge_mem_nhds (by simpa using div_pos hε hD)))
  filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs x
  have h := norm_sub_sum_smulRight_apply_le (s := s) hD.le (div_pos hε hD).le
    (fun i _ ↦ (hv i x).trans (by gcongr; linarith [le_abs_self C]))
    (fun i hi ↦ by simpa using mt (@hs i) hi) (hu x)
  rwa [mul_div_cancel₀ _ hD.ne'] at h

open scoped TauCeti.RingOpNorm in
/-- Let `v i : M →L[A] A` be uniformly bounded, let `n i` tend to zero in an ultrametric module,
and let `∑ i, v i x • n i` converge to `u x` for every `x`. Then the finite truncations of the
series converge to `u` in the operator norm. -/
theorem tendsto_norm_sub_sum_smulRight (hv : ∀ i x, ‖v i x‖ ≤ C * ‖x‖)
    (hn : Tendsto n cofinite (𝓝 0)) (hu : ∀ x, HasSum (fun i ↦ v i x • n i) (u x)) :
    Tendsto (fun s : Finset ι ↦ ‖u - ∑ i ∈ s, (v i).smulRight (n i)‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_norm_sub_sum_smulRight_apply_le hv hn hu (half_pos hε)] with s hs
  rw [Real.dist_0_eq_abs, abs_of_nonneg (ringOpNorm_nonneg _)]
  exact (ringOpNorm_le_bound _ (half_pos hε).le (by simpa using hs)).trans_lt (half_lt_self hε)

/-- Let `v i : M →L[A] A` be uniformly bounded, and let `n i` tend to zero in an ultrametric
module `N`. If `∑ i, v i x • n i` converges to `u x` for every `x`, then `u` is strictly completely
continuous, for every bounded `M₀`, every open subring `A₀` of `A`, and every open `A₀`-submodule
`N₀` of `N`. -/
theorem isStrictlyCompletelyContinuous_tsum [NormedAlgebra K A] [NormedSpace K N]
    [IsScalarTower K A N] (hv : ∀ i x, ‖v i x‖ ≤ C * ‖x‖) (hn : Tendsto n cofinite (𝓝 0))
    (hu : ∀ x, HasSum (fun i ↦ v i x • n i) (u x))
    {A₀ : Subring A} {M₀ : Set M} {N₀ : Submodule A₀ N} (hA₀ : (A₀ : Set A) ∈ 𝓝 0)
    (hM₀ : Bornology.IsBounded M₀) (hN₀ : (N₀ : Set N) ∈ 𝓝 0) :
    u.IsStrictlyCompletelyContinuous K M₀ N₀ := by
  -- The coefficients `v i x` for `x ∈ M₀` and the vectors `n i` form bounded sets.
  obtain ⟨B, hB⟩ := hM₀.exists_norm_le
  have hbA : Bornology.IsBounded {r : A | ∃ i, ∃ x ∈ M₀, v i x = r} :=
    isBounded_iff_forall_norm_le.mpr ⟨|C| * B, by
      rintro _ ⟨i, x, hx, rfl⟩
      exact (hv i x).trans (by gcongr; exacts [le_abs_self C, hB x hx])⟩
  obtain ⟨c, hc, hc', hcA, hcN⟩ := (eventually_smul_mem_and_smul_mem (K := K) hbA hA₀
    (Metric.isBounded_range_of_tendsto_cofinite hn) hN₀).exists
  refine ⟨c * c, mul_ne_zero hc hc, by simpa using norm_mul_le_of_le hc' hc', fun ε hε ↦ ?_⟩
  obtain ⟨s, hs⟩ := (eventually_norm_sub_sum_smulRight_apply_le hv hn hu hε).exists
  refine ⟨∑ i ∈ s, (v i).smulRight (n i), hs, .span A₀ ((fun i ↦ c • n i) '' (s : Set ι)),
    Submodule.fg_span (s.finite_toSet.image _), ?_, fun x hx ↦ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, -, rfl⟩
    exact hcN _ ⟨i, rfl⟩
  have hx' : (c * c) • (∑ i ∈ s, (v i).smulRight (n i)) x = ∑ i ∈ s, (c • v i x) • c • n i := by
    simp [sum_apply, Finset.smul_sum, smul_smul_smul_comm c _ c]
  simp only [hx']
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ (⟨_, hcA _ ⟨i, x, hx, rfl⟩⟩ : A₀) (Submodule.subset_span ⟨i, hi, rfl⟩)

end Series

end Strict

section Complete

variable {R M : Type*} [Ring R] [NormedAddCommGroup M] [Module R M] [CompleteSpace M]

/-- A complete normed module admitting a completely continuous endomorphism `u` with
`(1 - u) ^ n = 0` is finitely generated. -/
theorem IsCompletelyContinuous.finite_of_one_sub_pow_eq_zero {u : M →L[R] M}
    (hu : u.IsCompletelyContinuous) {n : ℕ} (hn : (1 - u) ^ n = 0) : Module.Finite R M := by
  obtain ⟨v, hv, huv⟩ := hu (1 / 2) one_half_pos
  let a := (1 - u : M →L[R] M).toLinearMap
  let b := a + v.toLinearMap
  -- The finite-rank perturbation b of a is within 1/2 of the identity, hence surjective.
  have hb : Function.Surjective b :=
    TauCeti.surjective_of_norm_sub_apply_le one_half_lt_one fun x ↦ by
      simpa [b, a, sub_add_eq_sub_sub] using huv x
  -- The same power that kills a therefore gives a surjective finite-rank map.
  have ha : a ^ n = 0 := by simp only [a, ← toLinearMap_pow, hn, toLinearMap_zero]
  have hba : (b - a).IsFiniteRank := by simpa [b] using hv
  have hbn : (b ^ n).IsFiniteRank := by simpa [ha] using hba.pow_sub_pow n
  exact hbn.finite_of_surjective (by simpa only [FunLike.coe_pow_eq_iterate] using hb.iterate n)

/-- **The identity criterion.** The identity of a complete normed module is completely continuous
if and only if the module is finitely generated. -/
theorem isCompletelyContinuous_id_iff :
    (ContinuousLinearMap.id R M).IsCompletelyContinuous ↔ Module.Finite R M :=
  ⟨fun h ↦ h.finite_of_one_sub_pow_eq_zero (n := 1) (by simp [one_def]),
    fun _ ↦ isCompletelyContinuous_of_finite _⟩

end Complete

end ContinuousLinearMap

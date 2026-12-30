/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.MulAction
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.Topology.Algebra.LinearTopology
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The open-ball ideal and Neumann estimates in ultrametric normed rings

Let `R` be an ultrametric seminormed ring with `‖1‖ = 1`, and let `R⁰ = Subring.unitClosedBall R`
be its closed unit ball. The elements of `R⁰` of norm less than one form an ideal
`R⁰⁰ = TauCeti.unitBallIdeal R` of `R⁰`. Its elements are topologically nilpotent in `R` (this is
Mathlib's `tendsto_pow_atTop_nhds_zero_of_norm_lt_one`); conversely, for a power-multiplicative
norm every topologically nilpotent element has norm less than one. Without
power-multiplicativity the converse fails (in the dual numbers over `ℚ_[p]` with the maximum
norm, `ε` is nilpotent of norm one), which is why the ideal is described by the norm.

If `R` is moreover a normed ring in which geometric series converge (for instance a complete
one), the inverse of `1 - x` for `‖x‖ < 1` is controlled exactly by the ultrametric inequality:
`‖(1 - x)⁻¹‖ = 1` and `‖(1 - x)⁻¹ - 1‖ = ‖x‖`. Consequently elements of `R⁰` within distance
less than one of `1` are units of `R⁰`, the ideal `R⁰⁰` lies in the Jacobson radical of `R⁰`,
and, when `R` is commutative, units of the reduction `R⁰ ⧸ R⁰⁰` lift to units of `R⁰`. When the
norm of `R` is multiplicative, the units of `R⁰` are exactly the units of `R` of norm one. For an
ultrametric normed field `K` the ring `K⁰` is local with maximal ideal `K⁰⁰`, so its reduction
is the residue field. These are the facts about the unit ball that underlie reduction arguments
for Banach modules over nonarchimedean Banach rings.

Conversely, a ring homomorphism into the closed unit ball of a seminormed ring with `‖1‖ = 1`
maps units to elements of norm one. If its source is a local ring and it maps the maximal ideal
into the open unit ball, it maps exactly the units to elements of norm one, and the maximal ideal
is the preimage of the open unit ball. This needs no ultrametric hypothesis; the model case is
the valuation ring of a nonarchimedean field.

## Main definitions

* `TauCeti.unitBallIdeal R`: the ideal of elements of norm less than one in the closed unit ball.

## Main results

* `TauCeti.exists_norm_lt_one_forall_norm_le_of_fg`: if the open-ball ideal is finitely
  generated, some element has the largest norm less than one.
* `IsPowMul.apply_lt_one_of_isTopologicallyNilpotent`: a power-multiplicative function which is
  less than one near zero is less than one at topologically nilpotent elements.
* `IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one`: if the topology near zero is that of a
  power-multiplicative seminorm `f`, the topologically nilpotent elements are those with `f < 1`.
* `IsPowMul.isTopologicallyNilpotent_subtype_iff_apply_lt_one`: the same for the elements of a
  subring.
* `IsNonarchimedean.isLinearTopology_of_forall_mem_apply_le_one`: if the topology near zero is that
  of a nonarchimedean ring seminorm `f`, the topology of every subring of `{f ≤ 1}` is linear.
* `IsPowMul.isLinearTopology_subalgebra`: the same for a power-multiplicative ring seminorm on an
  algebra over a local ring with finite residue field in which a generator of the maximal ideal
  vanishes.
* `Subring.isLinearTopology_unitClosedBall`: the norm topology of the closed unit ball is linear.
* `TauCeti.norm_algebraMap_le_one_of_norm_sub_le`: scalars approximated by elements of the closed
  unit ball lie in it.
* `TauCeti.isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul`: for a power-multiplicative
  norm, topological nilpotence is equivalent to norm less than one.
* `TauCeti.norm_map_lt_one_of_isTopologicallyNilpotent`: a monoid homomorphism with values of norm
  less than one near zero has such values at topologically nilpotent elements, when the target
  seminorm is power-multiplicative.
* `TauCeti.norm_map_lt_one_of_continuousAt_zero`: a zero-preserving monoid homomorphism continuous
  at zero preserves norm less than one when the target seminorm is power-multiplicative.
* `TauCeti.isLinearTopology_of_norm_le_one`: if every element of the ring has norm at most one,
  the norm topology of an ultrametric module over it is linear.
* `TauCeti.norm_inverse_one_sub` and `TauCeti.norm_inverse_one_sub_sub_one`: the ultrametric
  Neumann estimates `‖(1 - x)⁻¹‖ = 1` and `‖(1 - x)⁻¹ - 1‖ = ‖x‖` for `‖x‖ < 1`.
* `TauCeti.isUnit_unitClosedBall_of_norm_sub_one_lt`: perturbations of one are units of the
  unit ball.
* `TauCeti.unitBallIdeal_le_jacobson`: the open-ball ideal lies in the Jacobson radical of
  the unit ball, so the reduction map is a local homomorphism
  (`TauCeti.isLocalHom_quotientMk_unitBallIdeal`).
* `TauCeti.isUnit_unitClosedBall_iff`: for a multiplicative norm, the units of the unit ball are
  the units of norm one.
* `TauCeti.isUnit_unitClosedBall_iff_norm_eq_one`, `TauCeti.isLocalRing_unitClosedBall` and
  `TauCeti.maximalIdeal_unitClosedBall`: over an ultrametric normed division ring the unit ball
  is a local ring, and over an ultrametric normed field its maximal ideal is the open-ball ideal.
* `TauCeti.mk_unitBallIdeal_eq_mk_iff`, `TauCeti.mk_unitBallIdeal_eq_zero_iff` and
  `TauCeti.charP_quotient_unitBallIdeal`: over an ultrametric seminormed ring with `‖1‖ = 1`, two
  elements of `R⁰` have the same reduction exactly when their distance is less than one, an
  element reduces to zero exactly when its norm is less than one, and for a prime `p` with
  `‖p‖ < 1` the ring `R⁰ ⧸ R⁰⁰` has characteristic `p`.
* `TauCeti.isPrincipalIdealRing_unitClosedBall_of_norm_eq_zpow`: if the nonzero norms of `K` are
  the integer powers of `‖π‖` for some `0 < ‖π‖ < 1`, then `K⁰` is a principal ideal ring.
* `TauCeti.norm_map_eq_one_of_isUnit`: a ring homomorphism into the closed unit ball maps units
  to elements of norm one.
* `TauCeti.norm_map_le_norm_map_of_mem_span_singleton`: a ring homomorphism into the closed unit
  ball maps the ideal generated by `a` into the closed ball of radius `‖φ a‖`.
* `TauCeti.norm_map_eq_one_iff_isUnit` and `TauCeti.norm_map_lt_one_iff_mem_maximalIdeal`: a
  ring homomorphism from a local ring into the closed unit ball, mapping the maximal ideal into the
  open unit ball, maps exactly the units to norm one and pulls the open unit ball back to the
  maximal ideal.

## References

* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, Springer, 1984, §1.2.
* C. Johansson and J. Newton, *Extended eigenvarieties for overconvergent cohomology*,
  arXiv:1604.07739, §2.1.
-/

public section

open Filter Topology

namespace TauCeti

section UnitBallIdeal

variable (R : Type*) [SeminormedRing R] [IsUltrametricDist R] [NormOneClass R]

/-- **The open-ball ideal.** In an ultrametric seminormed ring with `‖1‖ = 1`, the elements of
norm less than one form an ideal of the closed unit ball `Subring.unitClosedBall R`. -/
def unitBallIdeal : Ideal (Subring.unitClosedBall R) where
  carrier := {x | ‖(x : R)‖ < 1}
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' a x hx := (norm_mul_le (a : R) x).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (Subring.mem_unitClosedBall.mp a.property)).trans_lt hx)

variable {R} in
/-- An element of the closed unit ball lies in the open-ball ideal exactly when its norm is less
than one. -/
@[simp]
theorem mem_unitBallIdeal {x : Subring.unitClosedBall R} :
    x ∈ unitBallIdeal R ↔ ‖(x : R)‖ < 1 :=
  Iff.rfl

/-- The open-ball ideal is proper, since `‖1‖ = 1`. -/
theorem unitBallIdeal_ne_top : unitBallIdeal R ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one, mem_unitBallIdeal]
  simp

/-- The open-ball ideal is two-sided, so `R⁰ ⧸ R⁰⁰` is a ring. -/
instance : (unitBallIdeal R).IsTwoSided := by
  refine ⟨fun {a} b ha ↦ ?_⟩
  rw [mem_unitBallIdeal] at ha ⊢
  rw [Subring.coe_mul]
  exact (norm_mul_le _ (b : R)).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (Subring.mem_unitClosedBall.mp b.property)).trans_lt
      ha)

variable {R} in
/-- Two elements of the unit ball `R⁰` have the same reduction in `R⁰ ⧸ R⁰⁰` exactly when their
distance is less than one. -/
@[simp]
theorem mk_unitBallIdeal_eq_mk_iff {x y : Subring.unitClosedBall R} :
    Ideal.Quotient.mk (unitBallIdeal R) x = Ideal.Quotient.mk (unitBallIdeal R) y ↔
      ‖(x : R) - y‖ < 1 := by
  rw [Ideal.Quotient.eq, mem_unitBallIdeal, AddSubgroupClass.coe_sub]

variable {R} in
/-- An element of the unit ball `R⁰` reduces to zero in `R⁰ ⧸ R⁰⁰` exactly when its norm is less
than one. -/
@[simp]
theorem mk_unitBallIdeal_eq_zero_iff {x : Subring.unitClosedBall R} :
    Ideal.Quotient.mk (unitBallIdeal R) x = 0 ↔ ‖(x : R)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_unitBallIdeal

variable {R} in
/-- If `‖p‖ < 1` for a prime `p`, the residue ring `R⁰ ⧸ R⁰⁰` has characteristic `p`. -/
theorem charP_quotient_unitBallIdeal {p : ℕ} (hp : p.Prime) (h : ‖(p : R)‖ < 1) :
    CharP (Subring.unitClosedBall R ⧸ unitBallIdeal R) p := by
  have : Nontrivial (Subring.unitClosedBall R ⧸ unitBallIdeal R) :=
    Ideal.Quotient.nontrivial_iff.mpr (unitBallIdeal_ne_top R)
  refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk _), mk_unitBallIdeal_eq_zero_iff]
  simpa using h

variable {R} in
/-- **A largest norm below one.** If the open-ball ideal is finitely generated, for instance when
the closed unit ball is noetherian, some `π` has the largest norm less than one: the generator of
largest norm bounds every combination of the generators, by the ultrametric inequality. -/
theorem exists_norm_lt_one_forall_norm_le_of_fg (h : (unitBallIdeal R).FG) :
    ∃ π : R, ‖π‖ < 1 ∧ ∀ a : R, ‖a‖ < 1 → ‖a‖ ≤ ‖π‖ := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Subring.unitClosedBall R),
      Submodule.span (Subring.unitClosedBall R) (S : Set _) = unitBallIdeal R := h
  obtain ⟨π, hπ, hπS⟩ : ∃ π ∈ unitBallIdeal R, ∀ b ∈ S, ‖(b : R)‖ ≤ ‖(π : R)‖ := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, zero_mem _, by simp⟩
    · obtain ⟨π, hπ, hmax⟩ := S.exists_max_image (fun b ↦ ‖(b : R)‖) hne
      exact ⟨π, hS ▸ Ideal.subset_span hπ, hmax⟩
  refine ⟨π, mem_unitBallIdeal.1 hπ, fun a ha ↦ ?_⟩
  have haS : (⟨a, Subring.mem_unitClosedBall.2 ha.le⟩ : Subring.unitClosedBall R) ∈
      Submodule.span (Subring.unitClosedBall R) (S : Set (Subring.unitClosedBall R)) :=
    hS ▸ mem_unitBallIdeal.2 ha
  refine Submodule.span_induction
    (p := fun (x : Subring.unitClosedBall R) _ ↦ ‖(x : R)‖ ≤ ‖(π : R)‖) hπS (by simp)
    (fun x y _ _ hx hy ↦ ?_) (fun b x _ hx ↦ ?_) haS
  · simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  · simpa using (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Subring.mem_unitClosedBall.1 b.property)).trans hx)

end UnitBallIdeal

/-- A power-multiplicative function which is less than one near zero is less than one at every
topologically nilpotent element. -/
theorem _root_.IsPowMul.apply_lt_one_of_isTopologicallyNilpotent {A : Type*} [MonoidWithZero A]
    [TopologicalSpace A] {f : A → ℝ} (hpow : IsPowMul f) (hf : ∀ᶠ a in 𝓝 0, f a < 1) {a : A}
    (ha : IsTopologicallyNilpotent a) : f a < 1 := by
  obtain ⟨n, hn, hn₀⟩ := ((ha.eventually hf).and (eventually_ge_atTop 1)).exists
  rw [hpow a hn₀] at hn
  exact lt_of_not_ge fun h ↦ hn.not_ge (one_le_pow₀ h)

/-- **Topological nilpotence for a power-multiplicative seminorm.** If the topology near zero is
that of a power-multiplicative ring seminorm `f`, then `a` is topologically nilpotent exactly when
`f a < 1`. Any nonnegative power-multiplicative function `f` is allowed. -/
theorem _root_.IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one {A F : Type*} [MonoidWithZero A]
    [TopologicalSpace A] [FunLike F A ℝ] [NonnegHomClass F A ℝ] {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {a : A} :
    IsTopologicallyNilpotent a ↔ f a < 1 := by
  refine ⟨hpow.apply_lt_one_of_isTopologicallyNilpotent (hf.mem_of_mem one_pos),
    fun ha ↦ hf.tendsto_right_iff.2 fun ε hε ↦ ?_⟩
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg f a) ha
  filter_upwards [hlim.eventually_lt_const hε, eventually_ge_atTop 1] with n hn hn₀
  exact (hpow a hn₀).trans_lt hn

/-- Let the topology of a ring near zero be that of a nonnegative power-multiplicative function `f`.
An element `a` of a subring is topologically nilpotent for the subspace topology exactly when
`f a < 1`. -/
theorem _root_.IsPowMul.isTopologicallyNilpotent_subtype_iff_apply_lt_one {A S F : Type*} [Ring A]
    [TopologicalSpace A] [SetLike S A] [SubringClass S A] [FunLike F A ℝ] [NonnegHomClass F A ℝ]
    {f : F} (hpow : IsPowMul f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {A' : S} {a : A'} :
    IsTopologicallyNilpotent a ↔ f (a : A) < 1 :=
  (IsInducing.subtypeVal.isTopologicallyNilpotent_map_iff
    (φ := SubringClass.subtype A')).symm.trans (hpow.isTopologicallyNilpotent_iff_apply_lt_one hf)

/-- Let `τ` be a map from an `O`-algebra to the closed unit ball of an ultrametric `O`-algebra which
is compatible with the scalars up to errors of norm at most one, for example a Teichmüller lift.
Then the scalars lie in the closed unit ball. -/
theorem norm_algebraMap_le_one_of_norm_sub_le {O S R : Type*} [CommSemiring O] [Semiring S]
    [Algebra O S] [SeminormedRing R] [IsUltrametricDist R] [Algebra O R] {τ : S → R}
    (hτ : ∀ a, ‖τ a‖ ≤ 1) (halg : ∀ a, ‖τ (algebraMap O S a) - algebraMap O R a‖ ≤ 1) (a : O) :
    ‖algebraMap O R a‖ ≤ 1 :=
  IsUltrametricDist.norm_le_of_norm_sub_le (hτ (algebraMap O S a))
    ((norm_sub_rev _ _).trans_le (halg a))

/-- **Topological nilpotence for power-multiplicative norms.** If `‖x ^ n‖ = ‖x‖ ^ n` for all
`n ≥ 1`, then `x` is topologically nilpotent exactly when `‖x‖ < 1`. The implication from right
to left holds for every seminormed ring (`tendsto_pow_atTop_nhds_zero_of_norm_lt_one`). -/
theorem isTopologicallyNilpotent_iff_norm_lt_one_of_isPowMul {R : Type*} [SeminormedRing R]
    (hR : IsPowMul (‖·‖ : R → ℝ)) {x : R} : IsTopologicallyNilpotent x ↔ ‖x‖ < 1 :=
  IsPowMul.isTopologicallyNilpotent_iff_apply_lt_one (f := normRingSeminorm R) hR
    -- by definition, `normRingSeminorm R` is the norm
    (Metric.nhds_basis_ball.congr (fun _ ↦ Iff.rfl) fun _ _ ↦ Set.ext fun _ ↦ mem_ball_zero_iff)

/-- Let `f` be a monoid homomorphism to a seminormed ring with power-multiplicative seminorm. If the
values of `f` near zero have norm less than one, then so does its value at every topologically
nilpotent element. -/
theorem norm_map_lt_one_of_isTopologicallyNilpotent {R S F : Type*} [MonoidWithZero R]
    [TopologicalSpace R] [SeminormedRing S] [FunLike F R S] [MonoidHomClass F R S] {f : F}
    (hS : IsPowMul (‖·‖ : S → ℝ)) (hf : ∀ᶠ x in 𝓝 0, ‖f x‖ < 1) {x : R}
    (hx : IsTopologicallyNilpotent x) : ‖f x‖ < 1 :=
  (hS.comp (IsPowMul.ofHom f)).apply_lt_one_of_isTopologicallyNilpotent hf hx

/-- A zero-preserving monoid homomorphism continuous at zero maps elements of norm less than one
to elements of norm less than one when the target seminorm is power-multiplicative. -/
theorem norm_map_lt_one_of_continuousAt_zero {R S F : Type*} [SeminormedRing R] [SeminormedRing S]
    [FunLike F R S] [MonoidWithZeroHomClass F R S] {f : F} (hS : IsPowMul (‖·‖ : S → ℝ))
    (hf : ContinuousAt f 0) {x : R} (hx : ‖x‖ < 1) : ‖f x‖ < 1 := by
  refine norm_map_lt_one_of_isTopologicallyNilpotent hS ?_
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)
  exact hf.norm.eventually_lt_const (by simp)

/-- **Linearity of the norm topology.** In an ultrametric seminormed module over a seminormed ring
in which every element has norm at most one, the open balls about zero are submodules, so the norm
topology is linear. For the ring acting on itself, the balls are left ideals. -/
theorem isLinearTopology_of_norm_le_one {R M : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M] [IsUltrametricDist M]
    (h : ∀ x : R, ‖x‖ ≤ 1) : IsLinearTopology R M :=
  IsNonarchimedean.isLinearTopology (f := (‖·‖ : M → ℝ)) IsUltrametricDist.norm_add_le_max
    (Metric.nhds_basis_ball.congr (fun _ ↦ Iff.rfl) fun _ _ ↦ Set.ext fun _ ↦ mem_ball_zero_iff)
    fun r ↦ norm_smul_le_of_norm_le_one (h r)

/-- Let the topology near zero of a ring be that of a nonarchimedean ring seminorm `f`. Then the
topology of every subring of `{f ≤ 1}` is linear: the sets `{f < ε}` are left ideals of the
subring. -/
theorem _root_.IsNonarchimedean.isLinearTopology_of_forall_mem_apply_le_one {A S F : Type*} [Ring A]
    [TopologicalSpace A] [SetLike S A] [SubringClass S A] [FunLike F A ℝ] [RingSeminormClass F A ℝ]
    {f : F} (hna : IsNonarchimedean f)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {A' : S}
    (hA' : ∀ a ∈ A', f a ≤ 1) : IsLinearTopology A' A' :=
  IsNonarchimedean.isLinearTopology (f := fun a : A' ↦ f a) (fun a b ↦ hna a b)
    (by rw [nhds_subtype_eq_comap]; exact hf.comap Subtype.val)
    fun a b ↦ (map_mul_le_mul f _ _).trans
      (mul_le_of_le_one_left (apply_nonneg f _) (hA' a a.property))

open IsLocalRing in
/-- Let `A` be an algebra over a local ring with finite residue field in which a generator of the
maximal ideal vanishes. If the topology near zero is that of a power-multiplicative ring seminorm
`f`, then the topology of every subalgebra of `{f ≤ 1}` is linear. -/
theorem _root_.IsPowMul.isLinearTopology_subalgebra {O A F : Type*} [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] [CommRing A] [Algebra O A] [TopologicalSpace A] [FunLike F A ℝ]
    [RingSeminormClass F A ℝ] {f : F} (hpow : IsPowMul f) {π : O}
    (hO : maximalIdeal O ≤ Ideal.span {π}) (hπ : algebraMap O A π = 0) {A' : Subalgebra O A}
    (hA' : ∀ a ∈ A', f a ≤ 1)
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) :
    IsLinearTopology A' A' :=
  (hpow.isNonarchimedean_of_algebraMap_eq_zero hO hπ).isLinearTopology_of_forall_mem_apply_le_one
    hf hA'

/-- The norm topology of the closed unit ball is linear. -/
instance _root_.Subring.isLinearTopology_unitClosedBall {R : Type*} [SeminormedRing R]
    [IsUltrametricDist R] [NormOneClass R] :
    IsLinearTopology (Subring.unitClosedBall R) (Subring.unitClosedBall R) :=
  isLinearTopology_of_norm_le_one fun x ↦
    (Subring.mem_unitClosedBall (x := (x : R))).1 x.property

section Neumann

variable {R : Type*} [NormedRing R] [NormOneClass R] [HasSummableGeomSeries R]
  [IsUltrametricDist R] {x : R}

/-- For `‖x‖ < 1`, the element `1 - x` is a multiplicative unit of norm one. -/
private theorem isNormMulUnit_one_sub (hx : ‖x‖ < 1) : IsNormMulUnit (1 - x) := by
  simpa [← sub_eq_add_neg] using isNormMulUnit_one_add (a := -x) (by simpa using hx)

/-- **Ultrametric Neumann estimate.** In a normed ring with `‖1‖ = 1`, convergent geometric
series and an ultrametric norm, the inverse of `1 - x` has norm one whenever `‖x‖ < 1`. -/
@[simp]
theorem norm_inverse_one_sub (hx : ‖x‖ < 1) : ‖Ring.inverse (1 - x)‖ = 1 := by
  obtain ⟨u, hu⟩ := (isNormMulUnit_one_sub hx).isUnit
  have h1 : ‖(u : R)‖ = 1 := by
    rw [hu, IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub 1 0 x (by simpa using
      hx.ne'), sub_zero, zero_sub, norm_one, norm_neg, max_eq_left hx.le]
  have hinv := (Units.isNormMulUnit_iff_norm_inv u).mp (hu ▸ isNormMulUnit_one_sub hx)
  rw [← hu, Ring.inverse_unit, hinv, h1, inv_one]

omit [NormOneClass R] in
/-- **Ultrametric Neumann estimate.** In a normed ring with convergent geometric series and an
ultrametric norm, `‖(1 - x)⁻¹ - 1‖ = ‖x‖` whenever `‖x‖ < 1`. -/
@[simp]
theorem norm_inverse_one_sub_sub_one (hx : ‖x‖ < 1) : ‖Ring.inverse (1 - x) - 1‖ = ‖x‖ := by
  -- multiplication by `1 - x` preserves norms
  have key (w : R) : ‖(1 - x) * w‖ = ‖w‖ := by
    simpa [sub_eq_add_neg] using norm_one_add_mul_of_norm_lt_one (a := -x) (by simpa using hx) w
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hx
  rw [← hu, Ring.inverse_unit]
  -- `u⁻¹ - 1 = u⁻¹ - u⁻¹ * (1 - x) = u⁻¹ * x`
  have hsub : ((u⁻¹ : Rˣ) : R) - 1 = ((u⁻¹ : Rˣ) : R) * x := by
    rw [← Units.inv_mul u, hu, mul_sub, mul_one, sub_sub_cancel]
  rw [hsub, ← key (((u⁻¹ : Rˣ) : R) * x), ← mul_assoc, ← hu, Units.mul_inv, one_mul]

/-- **Units of the unit ball.** In a normed ring with `‖1‖ = 1`, convergent geometric series and
an ultrametric norm, an element of the closed unit ball within distance less than one of `1` is
a unit of the closed unit ball: its inverse again has norm one. -/
theorem isUnit_unitClosedBall_of_norm_sub_one_lt {x : Subring.unitClosedBall R}
    (hx : ‖(x : R) - 1‖ < 1) : IsUnit x := by
  have hx' : ‖1 - (x : R)‖ < 1 := by rwa [norm_sub_rev]
  have hinv := norm_inverse_one_sub hx'
  obtain ⟨u, hu⟩ := (isNormMulUnit_one_sub hx').isUnit
  rw [sub_sub_cancel] at hu hinv
  rw [← hu, Ring.inverse_unit] at hinv
  exact ⟨⟨x, ⟨_, Subring.mem_unitClosedBall.mpr hinv.le⟩, Subtype.ext (by simp [← hu]),
    Subtype.ext (by simp [← hu])⟩, rfl⟩

end Neumann

section Jacobson

variable (R : Type*) [NormedRing R] [NormOneClass R] [HasSummableGeomSeries R]
  [IsUltrametricDist R]

/-- **The open-ball ideal lies in the Jacobson radical of the unit ball.** In a normed ring with
`‖1‖ = 1`, convergent geometric series and an ultrametric norm, every element `x` of norm less
than one makes `1 + x * y` a unit of the unit ball for each `y` in it. -/
theorem unitBallIdeal_le_jacobson :
    unitBallIdeal R ≤ Ring.jacobson (Subring.unitClosedBall R) := by
  intro x hx
  refine Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun y ↦
    isUnit_unitClosedBall_of_norm_sub_one_lt ?_
  rw [mem_unitBallIdeal] at hx
  simpa using (norm_mul_le (x : R) y).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (Subring.mem_unitClosedBall.mp y.property)).trans_lt
        hx)

end Jacobson

section JacobsonComm

variable (R : Type*) [NormedCommRing R] [NormOneClass R] [HasSummableGeomSeries R]
  [IsUltrametricDist R]

/-- **Unit lifting.** The reduction map from the unit ball to its quotient by the open-ball ideal
is a local homomorphism: an element of the unit ball whose reduction is a unit is itself a unit
of the unit ball. -/
instance isLocalHom_quotientMk_unitBallIdeal :
    IsLocalHom (Ideal.Quotient.mk (unitBallIdeal R)) :=
  _root_.isLocalHom_of_le_jacobson (unitBallIdeal_le_jacobson R)

end JacobsonComm

section NormMulClass

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R] [NormOneClass R] [NormMulClass R]

/-- **Units of the unit ball for a multiplicative norm.** An element of the closed unit ball is a
unit of the unit ball exactly when it is a unit of the ambient ring and has norm one. A unit of
norm less than one, such as a nonzero scalar of small norm, is therefore not a unit of the unit
ball. -/
theorem isUnit_unitClosedBall_iff {x : Subring.unitClosedBall R} :
    IsUnit x ↔ IsUnit (x : R) ∧ ‖(x : R)‖ = 1 := by
  have hx1 : ‖(x : R)‖ ≤ 1 := Subring.mem_unitClosedBall.mp x.property
  constructor
  · rintro ⟨v, rfl⟩
    have hb1 : ‖((v⁻¹ : (Subring.unitClosedBall R)ˣ) : R)‖ ≤ 1 :=
      Subring.mem_unitClosedBall.mp (v⁻¹ : (Subring.unitClosedBall R)ˣ).val.property
    have hmul : ‖(v : R)‖ * ‖((v⁻¹ : (Subring.unitClosedBall R)ˣ) : R)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, v.mul_inv, Subring.coe_one, norm_one]
    exact ⟨v.isUnit.map (Subring.unitClosedBall R).subtype,
      by nlinarith [norm_nonneg (v : R), norm_nonneg ((v⁻¹ : (Subring.unitClosedBall R)ˣ) : R)]⟩
  · rintro ⟨⟨u, hu⟩, hx⟩
    have hinv : ‖((u⁻¹ : Rˣ) : R)‖ = 1 := by
      have h := congrArg norm u.mul_inv
      rwa [norm_mul, hu, hx, one_mul, norm_one] at h
    refine isUnit_iff_exists.mpr
      ⟨⟨_, Subring.mem_unitClosedBall.mpr hinv.le⟩, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    simp only [Subring.coe_mul, Subring.coe_one, ← hu, u.mul_inv, u.inv_mul]

end NormMulClass

section DivisionRing

variable {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K]

/-- Over an ultrametric normed division ring, an element of the closed unit ball is a unit of the
unit ball exactly when its norm is one. -/
theorem isUnit_unitClosedBall_iff_norm_eq_one {x : Subring.unitClosedBall K} :
    IsUnit x ↔ ‖(x : K)‖ = 1 :=
  isUnit_unitClosedBall_iff.trans <| and_iff_right_of_imp fun hx ↦
    isUnit_iff_ne_zero.mpr <| norm_ne_zero_iff.mp (by simp [hx])

/-- **The unit ball of an ultrametric normed division ring is a local ring.** For `x` in the unit
ball, either `‖x‖ = 1` or `‖1 - x‖ = 1`, so `x` or `1 - x` is a unit. -/
instance isLocalRing_unitClosedBall : IsLocalRing (Subring.unitClosedBall K) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  simp only [isUnit_unitClosedBall_iff_norm_eq_one]
  push_cast
  have hx1 : ‖(x : K)‖ ≤ 1 := Subring.mem_unitClosedBall.mp x.property
  rcases hx1.eq_or_lt with hx | hx
  · exact .inl hx
  · exact .inr (norm_one_sub_of_norm_lt_one hx)

end DivisionRing

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The residue ring of an ultrametric normed field.** The maximal ideal of the unit ball is
the open-ball ideal, so the reduction `K⁰ ⧸ K⁰⁰` is the residue field of `K⁰`. -/
@[simp]
theorem maximalIdeal_unitClosedBall :
    IsLocalRing.maximalIdeal (Subring.unitClosedBall K) = unitBallIdeal K := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_unitClosedBall_iff_norm_eq_one,
    mem_unitBallIdeal, (Subring.mem_unitClosedBall.mp x.property).lt_iff_ne]

/-- Over an ultrametric normed field the open-ball ideal is maximal, so the reduction
`K⁰ ⧸ K⁰⁰` is a field (`Ideal.Quotient.field`). -/
instance isMaximal_unitBallIdeal : (unitBallIdeal K).IsMaximal :=
  maximalIdeal_unitClosedBall (K := K) ▸ IsLocalRing.maximalIdeal.isMaximal _

/-- **Discretely valued fields.** If every nonzero norm of `K` is an integer power of `‖π‖` for
some `0 < ‖π‖ < 1`, then the unit ball `K⁰` is a principal ideal ring, hence noetherian: a nonzero
ideal is generated by any of its elements of largest norm. -/
theorem isPrincipalIdealRing_unitClosedBall_of_norm_eq_zpow {π : K} (hπ0 : 0 < ‖π‖)
    (hπ1 : ‖π‖ < 1) (hdisc : ∀ x : K, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k) :
    IsPrincipalIdealRing (Subring.unitClosedBall K) := by
  -- Nonzero elements of `K⁰` have norm `‖π‖ ^ n` for a natural number `n`.
  have hnat (x : Subring.unitClosedBall K) (hx : x ≠ 0) : ∃ n : ℕ, ‖(x : K)‖ = ‖π‖ ^ n := by
    obtain ⟨k, hk⟩ := hdisc x fun h ↦ hx (Subtype.ext h)
    have hk0 : 0 ≤ k := (zpow_le_one_iff_right_of_lt_one₀ hπ0 hπ1).1
      (hk ▸ Subring.mem_unitClosedBall.1 x.property)
    exact ⟨k.toNat, by rw [hk, ← zpow_natCast, Int.toNat_of_nonneg hk0]⟩
  refine ⟨fun I ↦ ⟨?_⟩⟩
  classical
  by_cases hI : I = ⊥
  · exact ⟨0, by rw [hI, Submodule.span_zero_singleton]⟩
  have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ ‖(x : K)‖ = ‖π‖ ^ n := by
    obtain ⟨x, hxI, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨n, hn⟩ := hnat x hx
    exact ⟨n, x, hxI, hx, hn⟩
  obtain ⟨x, hxI, hx, hxn⟩ := Nat.find_spec hex
  refine ⟨x, le_antisymm (fun y hy ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).2 hxI)⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := hnat y hy0
  have hle : ‖(y : K)‖ ≤ ‖(x : K)‖ := by
    rw [hm, hxn]
    exact pow_le_pow_of_le_one hπ0.le hπ1.le (Nat.find_min' hex ⟨y, hy, hy0, hm⟩)
  have hx0 : (x : K) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  refine Ideal.mem_span_singleton'.2 ⟨⟨y / x, Subring.mem_unitClosedBall.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  · simp [hx0]

end Field

section Map

variable {O R : Type*} [Semiring O] [SeminormedRing R] [NormOneClass R] {φ : O →+* R}

/-- A ring homomorphism into the closed unit ball of a normed ring maps units to elements of norm
one. -/
theorem norm_map_eq_one_of_isUnit (hφ : ∀ x, ‖φ x‖ ≤ 1) {x : O} (hx : IsUnit x) : ‖φ x‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  refine le_antisymm (hφ _) ?_
  calc (1 : ℝ) = ‖φ ↑u * φ ↑u⁻¹‖ := by rw [← map_mul, Units.mul_inv, map_one, norm_one]
    _ ≤ ‖φ ↑u‖ * ‖φ ↑u⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖φ ↑u‖ * 1 := mul_le_mul_of_nonneg_left (hφ _) (norm_nonneg _)
    _ = ‖φ ↑u‖ := mul_one _

omit [NormOneClass R] in
/-- A ring homomorphism into the closed unit ball of a seminormed ring maps the ideal generated
by `a` into the closed ball of radius `‖φ a‖`. -/
theorem norm_map_le_norm_map_of_mem_span_singleton (hφ : ∀ x, ‖φ x‖ ≤ 1) {a x : O}
    (hx : x ∈ Ideal.span {a}) : ‖φ x‖ ≤ ‖φ a‖ := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [map_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ y))

end Map

section LocalRing

open IsLocalRing

variable {O R : Type*} [CommRing O] [IsLocalRing O] [SeminormedRing R] [NormOneClass R]
  {φ : O →+* R}

/-- A ring homomorphism from a local ring into the closed unit ball of a normed ring, mapping the
maximal ideal into the open unit ball, maps exactly the units to elements of norm one. -/
theorem norm_map_eq_one_iff_isUnit (hφ : ∀ x, ‖φ x‖ ≤ 1) (hm : ∀ x ∈ maximalIdeal O, ‖φ x‖ < 1)
    {x : O} : ‖φ x‖ = 1 ↔ IsUnit x :=
  ⟨fun h ↦ by_contra fun hx ↦ (hm x (by rwa [mem_maximalIdeal, mem_nonunits_iff])).ne h,
    norm_map_eq_one_of_isUnit hφ⟩

/-- A ring homomorphism from a local ring into the closed unit ball of a normed ring, mapping the
maximal ideal into the open unit ball, pulls the open unit ball back to the maximal ideal. -/
theorem norm_map_lt_one_iff_mem_maximalIdeal (hφ : ∀ x, ‖φ x‖ ≤ 1)
    (hm : ∀ x ∈ maximalIdeal O, ‖φ x‖ < 1) {x : O} : ‖φ x‖ < 1 ↔ x ∈ maximalIdeal O := by
  refine ⟨fun h ↦ ?_, hm x⟩
  rw [mem_maximalIdeal, mem_nonunits_iff, ← norm_map_eq_one_iff_isUnit hφ hm]
  exact h.ne

end LocalRing

end TauCeti

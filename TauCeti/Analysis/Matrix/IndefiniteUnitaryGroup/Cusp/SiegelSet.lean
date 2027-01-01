/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.SiegelSet
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Cusp.Heisenberg
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Displacement.Ray
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Displacement.Siegel
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Nilpotent
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Displacement
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Siegel.SiegelSet

/-!
# Cusp classes of a discrete subgroup of `PU(1, q)` covered by Siegel sets

Let `Γ` be a discrete subgroup of `PU(1, q)` and let `b₀` be the pole of the Siegel domain. Suppose
that there are a Siegel set `Σ`, over a compact set of Heisenberg translations, and a finite set `Ξ`
of elements of `PU(1, q)` such that the translates `γ ξ Σ`, for `γ ∈ Γ` and `ξ ∈ Ξ`, cover the ball.
Suppose also that `Γ` meets the Heisenberg group of `ξ • b₀` nontrivially for every `ξ ∈ Ξ`.
For a lattice `Γ` which is not cocompact, the existence of such `Ξ` and `Σ` is the theorem of
Garland and Raghunathan on fundamental domains. It is a hypothesis here.

Then the cusp points of `Γ` are the points `γ • ξ • b₀`, so there are at most `|Ξ|` cusp classes.
Indeed let `p ∈ Γ` be parabolic with fixed point `b`. Along a geodesic ray ending at `b` the
displacement of `p` tends to `0`, and the ray leaves every compact subset of the quotient. So some
point `x` of the ray, with arbitrarily small displacement, has the form `γ • ξ • y` with `y` high up
in `Σ`. There a nontrivial element of `Γ` in the Heisenberg group of `ξ • b₀` also has small
displacement at `ξ • y`. By the Margulis lemma it has the same fixed point as `γ⁻¹ p γ`.

If moreover `Γ` meets the Heisenberg group of each `ξ • b₀` in a lattice, it meets the Heisenberg
group of every cusp point in a lattice. All of this allows `Γ` to have torsion.

## Main results

* `Subgroup.isBallCuspPoint_iff_of_siegelSet`: the cusp points.
* `Subgroup.finite_ballCuspOrbit_of_siegelSet`, `Subgroup.natCard_ballCuspOrbit_le_of_siegelSet`:
  the number of cusp classes.
* `Subgroup.isLattice_subgroupOf_heisenbergSubgroup_of_siegelSet`: the unipotent part of the
  stabilizer of a cusp point.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), §3.4.
* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open Filter MeasureTheory Metric MulAction Set Topology
open TauCeti TauCeti.Matrix TauCeti.Matrix.indefiniteUnitaryGroup
open TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
open scoped Pointwise

namespace Subgroup

attribute [local instance] trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] [DecidableEq q]
  {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)}
  {b : sphere (0 : EuclideanSpace ℂ q) 1}

/-- Along the radius towards a cusp point, points covered by `γ ξ Σ` come from high up in `Σ`. -/
private theorem IsBallCuspPoint.exists_smul_smul_eq_of_siegelSet [DiscreteTopology Γ]
    (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ)) {Ω : Set (SiegelHeisenberg E)}
    (hΩ : IsCompact Ω) {c : ℝ} (hc : 0 < c)
    {Ξ : Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} (hΞ : Ξ.Finite)
    (hcover : ∀ x : HyperbolicBall ℂ q, ∃ γ ∈ Γ, ∃ ξ ∈ Ξ, ∃ y : HyperbolicBall ℂ q,
      siegelCayley (e y.toBall) ∈ siegelSet Ω c ∧ γ • ξ • y = x)
    {p : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} (hp : p ∈ Γ) (hpar : IsParabolic p)
    (hpb : p • b = b) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ γ ∈ Γ, ∃ ξ ∈ Ξ, ∃ y : HyperbolicBall ℂ q, siegelCayley (e y.toBall) ∈ siegelSet Ω c ∧
      C < siegelHeight (siegelCayley (e y.toBall)) ∧
        dist (p • γ • ξ • y) (γ • ξ • y) < ε := by
  let x (s : ℝ) := HyperbolicBall.radialLine b s
  have hd : Tendsto (fun s ↦ dist (p • x s) (x s)) atTop (𝓝 0) :=
    hpar.translationLength_eq_zero ▸ tendsto_dist_smul_radialLine hpb
  have hesc : Tendsto (fun s ↦ Quotient.mk (orbitRel Γ (ball (0 : EuclideanSpace ℂ q) 1))
      (x s).toBall) atTop (cocompact _) :=
    Γ.tendsto_quotientMk_cocompact_of_tendsto_ballDist_smul (γ := fun _ ↦ p)
      (.of_forall fun _ ↦ ⟨hp, hpar.fixedBy_ball_eq_empty⟩)
      (hd.congr fun s ↦ by rw [HyperbolicBall.dist_def, HyperbolicBall.toBall_smul])
  -- The image in the quotient of the part of height at most `C` of the sets `ξ Σ` is compact.
  have hK : IsCompact (⋃ ξ ∈ Ξ, (fun y : HyperbolicBall ℂ q ↦
      Quotient.mk (orbitRel Γ (ball (0 : EuclideanSpace ℂ q) 1)) (ξ • y).toBall) ''
        {y | siegelCayley (e y.toBall) ∈ siegelSet Ω c ∧
          siegelHeight (siegelCayley (e y.toBall)) ≤ C}) :=
    hΞ.isCompact_biUnion fun ξ _ ↦ (isCompact_setOf_siegelCayley_mem_siegelSet e hΩ hc C).image
      (continuous_quotient_mk'.comp ((HyperbolicBall.homeomorphBall.continuous.congr
        HyperbolicBall.homeomorphBall_apply).comp (continuous_const_smul ξ)))
  obtain ⟨s, hs, hsK⟩ :=
    ((hd.eventually_lt_const hε).and (hesc.eventually hK.compl_mem_cocompact)).exists
  obtain ⟨γ, hγ, ξ, hξ, y, hy, hx⟩ := hcover (x s)
  refine ⟨γ, hγ, ξ, hξ, y, hy, lt_of_not_ge fun hyC ↦ hsK ?_, hx ▸ hs⟩
  refine mem_iUnion₂.2 ⟨ξ, hξ, y, ⟨hy, hyC⟩, Quotient.sound (orbitRel_apply.2 ?_)⟩
  exact ⟨⟨γ⁻¹, inv_mem hγ⟩, by
    rw [← hx, HyperbolicBall.toBall_smul γ]
    simp only [Subgroup.smul_def, inv_smul_smul]⟩

variable [DiscreteTopology Γ] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))
  {Ω : Set (SiegelHeisenberg E)} (hΩ : IsCompact Ω) {c : ℝ} (hc : 0 < c)
  {Ξ : Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} (hΞ : Ξ.Finite)
  (hcover : ∀ x : HyperbolicBall ℂ q, ∃ γ ∈ Γ, ∃ ξ ∈ Ξ, ∃ y : HyperbolicBall ℂ q,
    siegelCayley (e y.toBall) ∈ siegelSet Ω c ∧ γ • ξ • y = x)
include hΩ hc hΞ hcover

/-- **The cusp points of a discrete subgroup covered by Siegel sets.** Let `Σ` be a Siegel set over
a compact set and `Ξ` a finite set such that the translates `γ ξ Σ` with `γ ∈ Γ` and `ξ ∈ Ξ` cover
the ball. If `Γ` meets the Heisenberg group of `ξ • b₀` nontrivially for every `ξ ∈ Ξ`, where `b₀`
is the pole of the Siegel domain, the cusp points of `Γ` are the points `γ • ξ • b₀`. -/
theorem isBallCuspPoint_iff_of_siegelSet
    (hN : ∀ ξ ∈ Ξ, Γ ⊓ heisenbergSubgroup (ξ • siegelPole e) ≠ ⊥) :
    Γ.IsBallCuspPoint b ↔ ∃ γ ∈ Γ, ∃ ξ ∈ Ξ, γ • ξ • siegelPole e = b := by
  refine ⟨fun hb ↦ ?_, ?_⟩
  swap
  · rintro ⟨γ, hγ, ξ, hξ, rfl⟩
    have h := (isBallCuspPoint_of_inf_heisenbergSubgroup_ne_bot (hN ξ hξ)).smul ⟨γ, hγ⟩
    rwa [Subgroup.smul_def] at h
  obtain ⟨p, hp, hpar, hpb⟩ := isBallCuspPoint_iff.1 hb
  obtain ⟨ε, hε, hmargulis⟩ :=
    exists_pos_forall_closure_le_stabilizer_of_isParabolic (𝕜 := ℂ) (q := q)
  obtain ⟨R, hR⟩ := exists_forall_mem_siegelSet_norm_le hΩ
  -- High up in `ξ Σ` some nontrivial Heisenberg translation in `Γ` has small displacement.
  have hsmall : ∀ᶠ C in atTop, ∀ ξ ∈ Ξ, ∃ k ∈ Γ, IsParabolic k ∧
      k • ξ • siegelPole e = ξ • siegelPole e ∧ ∀ y : HyperbolicBall ℂ q,
        siegelCayley (e y.toBall) ∈ siegelSet Ω c →
          C ≤ siegelHeight (siegelCayley (e y.toBall)) → dist (k • ξ • y) (ξ • y) < ε := by
    refine (eventually_all_finite hΞ).2 fun ξ hξ ↦ ?_
    obtain ⟨k, ⟨hk, hkN⟩, h1⟩ := (bot_or_exists_ne_one _).resolve_left (hN ξ hξ)
    obtain ⟨n, hn⟩ : ξ⁻¹ * k * ξ⁻¹⁻¹ ∈ (SiegelHeisenberg.toProjective e).range := by
      rw [SiegelHeisenberg.range_toProjective]
      exact (eq_conjAct_smul_iff.1 (by rw [conjAct_smul_heisenbergSubgroup, inv_smul_smul] :
        heisenbergSubgroup (siegelPole e) =
          ConjAct.toConjAct ξ⁻¹ • heisenbergSubgroup (ξ • siegelPole e)) k).2 hkN
    filter_upwards [SiegelHeisenberg.eventually_forall_dist_toProjective_smul_lt e n R hε]
      with C hC
    refine ⟨k, hk, isParabolic_of_mem_heisenbergSubgroup hkN h1,
      smul_eq_of_mem_heisenbergSubgroup hkN, fun y hy hyC ↦ ?_⟩
    have h := hC y (hR c _ hy) hyC
    rwa [hn, dist_conj_smul, inv_inv] at h
  obtain ⟨C, hC⟩ := hsmall.exists
  obtain ⟨γ, hγ, ξ, hξ, y, hy, hyC, hd⟩ :=
    IsBallCuspPoint.exists_smul_smul_eq_of_siegelSet e hΩ hc hΞ hcover hp hpar hpb hε C
  obtain ⟨k, hk, hkpar, hkξ, hkd⟩ := hC ξ hξ
  -- Both `k` and `γ⁻¹ p γ` have small displacement at `ξ • y`.
  have hkb : k • γ⁻¹ • b = γ⁻¹ • b := by
    refine hmargulis Γ inferInstance (ξ • y) (γ⁻¹ * p * γ⁻¹⁻¹)
      (mul_mem (mul_mem (inv_mem hγ) hp) (inv_mem (inv_mem hγ))) (isParabolic_conj_iff.2 hpar) ?_ _
      ?_ (subset_closure ⟨hk, hkd y hy hyC.le⟩)
    · rwa [dist_conj_smul, inv_inv]
    · rw [inv_inv, mul_smul, mul_smul, smul_inv_smul, hpb]
  exact ⟨γ, hγ, ξ, hξ, by rw [hkpar.eq_of_mem_fixedBy_sphere hkξ hkb, smul_inv_smul]⟩

/-- The cusp classes are represented by the points `ξ • b₀` with `ξ ∈ Ξ`. -/
private theorem exists_surjective_ballCuspOrbit_of_siegelSet
    (hN : ∀ ξ ∈ Ξ, Γ ⊓ heisenbergSubgroup (ξ • siegelPole e) ≠ ⊥) :
    ∃ f : Ξ → Γ.BallCuspOrbit, Function.Surjective f := by
  refine ⟨fun ξ ↦ Quotient.mk'' ⟨ξ.val • siegelPole e,
    mem_ballCuspPoints.2
      (isBallCuspPoint_of_inf_heisenbergSubgroup_ne_bot (hN ξ ξ.property))⟩, fun C ↦ ?_⟩
  induction C using Quotient.inductionOn with
  | h b =>
  obtain ⟨γ, hγ, ξ, hξ, hb⟩ :=
    (isBallCuspPoint_iff_of_siegelSet e hΩ hc hΞ hcover hN).1 (mem_ballCuspPoints.1 b.property)
  refine ⟨⟨ξ, hξ⟩, Quotient.sound' (orbitRel_apply.2 ⟨⟨γ⁻¹, inv_mem hγ⟩, Subtype.ext ?_⟩)⟩
  rw [SubMulAction.val_smul, ← hb, Subgroup.smul_def, inv_smul_smul]

/-- **Finiteness of the cusp classes of a discrete subgroup covered by Siegel sets.** Let `Σ` be a
Siegel set over a compact set and `Ξ` a finite set such that the translates `γ ξ Σ` with `γ ∈ Γ` and
`ξ ∈ Ξ` cover the ball. If `Γ` meets the Heisenberg group of `ξ • b₀` nontrivially for every
`ξ ∈ Ξ`, where `b₀` is the pole of the Siegel domain, then `Γ` has finitely many cusp classes. -/
theorem finite_ballCuspOrbit_of_siegelSet
    (hN : ∀ ξ ∈ Ξ, Γ ⊓ heisenbergSubgroup (ξ • siegelPole e) ≠ ⊥) : Finite Γ.BallCuspOrbit := by
  obtain ⟨f, hf⟩ := exists_surjective_ballCuspOrbit_of_siegelSet e hΩ hc hΞ hcover hN
  have := hΞ.to_subtype
  exact .of_surjective f hf

/-- **A bound for the number of cusp classes of a discrete subgroup covered by Siegel sets.** Let
`Σ` be a Siegel set over a compact set and `Ξ` a finite set such that the translates `γ ξ Σ` with
`γ ∈ Γ` and `ξ ∈ Ξ` cover the ball. If `Γ` meets the Heisenberg group of `ξ • b₀` nontrivially for
every `ξ ∈ Ξ`, where `b₀` is the pole of the Siegel domain, then `Γ` has at most `|Ξ|` cusp
classes. -/
theorem natCard_ballCuspOrbit_le_of_siegelSet
    (hN : ∀ ξ ∈ Ξ, Γ ⊓ heisenbergSubgroup (ξ • siegelPole e) ≠ ⊥) :
    Nat.card Γ.BallCuspOrbit ≤ Ξ.ncard := by
  obtain ⟨f, hf⟩ := exists_surjective_ballCuspOrbit_of_siegelSet e hΩ hc hΞ hcover hN
  have := hΞ.to_subtype
  exact Nat.card_le_card_of_surjective f hf

/-- **The unipotent part of the stabilizer of a cusp point is a lattice.** Let `Σ` be a Siegel set
over a compact set and `Ξ` a finite set such that the translates `γ ξ Σ` with `γ ∈ Γ` and `ξ ∈ Ξ`
cover the ball. If `Γ` meets the Heisenberg group of `ξ • b₀` in a lattice for every `ξ ∈ Ξ`, where
`b₀` is the pole of the Siegel domain, it meets the Heisenberg group of every cusp point in a
lattice. -/
theorem isLattice_subgroupOf_heisenbergSubgroup_of_siegelSet
    [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
    [BorelSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
    (hN : ∀ ξ ∈ Ξ, ∃ μ, (Γ.subgroupOf (heisenbergSubgroup (ξ • siegelPole e))).IsLattice μ)
    (hb : Γ.IsBallCuspPoint b) (ν : Measure (heisenbergSubgroup b)) [ν.IsHaarMeasure] :
    (Γ.subgroupOf (heisenbergSubgroup b)).IsLattice ν := by
  obtain ⟨γ, hγ, ξ, hξ, rfl⟩ := (isBallCuspPoint_iff_of_siegelSet e hΩ hc hΞ hcover
    fun ξ hξ h ↦ (hN ξ hξ).choose_spec.ne_bot (subgroupOf_eq_bot.2 (disjoint_iff.2 h))).1 hb
  obtain ⟨μ, hμ⟩ := hN ξ hξ
  have := hμ.isHaarMeasure
  exact (isLattice_subgroupOf_heisenbergSubgroup_smul_iff hγ).2 hμ

end Subgroup

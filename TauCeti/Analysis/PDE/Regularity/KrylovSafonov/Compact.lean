/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.Sobolev
import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Compactness.LocalComparison

/-!
# The Krylov–Safonov Harnack inequality on compact sets

The Harnack inequality of Krylov and Safonov for strong solutions
(`TauCeti.PDE.exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le_of_wkpLoc`)
is stated on concentric balls: a nonnegative strong solution `u` of `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu| ≤ f` on
`B(x₀, 2 r)`, with uniformly elliptic coefficients of ellipticity ratio at most `κ`, satisfies
`ū(x) ≤ C (ū(y) + r ‖f‖_{Lⁿ(B(x₀, 2 r))} / λ)` for `x, y ∈ B(x₀, r)`, where `ū` is the precise
representative of `u` and `C` depends only on the dimension `n` and on `κ`. This file proves the
form on compact subsets of a connected domain.

Let `Ω ⊆ ℝⁿ` be open and preconnected and `K ⊆ Ω` compact. There is `C > 0`, depending only on
`K`, `Ω`, `n` and `κ`, with the following property. Let `a` be uniformly elliptic on `Ω` with
constants `λ ≤ Λ ≤ κ λ`, let `f ∈ Lⁿ(Ω)`, and let `u ∈ W^{2,n}_loc(Ω)` be nonnegative almost
everywhere in `Ω` with `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu| ≤ f` almost everywhere in `Ω`. Then

`ū(x) ≤ C (ū(y) + ‖f‖_{Lⁿ(Ω)} / λ)` for all `x, y ∈ K`

(`IsCompact.exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le_of_wkpLoc`).
In particular `sup_K ū ≤ C (inf_K ū + ‖f‖_{Lⁿ(Ω)} / λ)`. The same holds for strong solutions of
the equation `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu = f`, and for `u ∈ W^{2,n}(Ω)`. The coefficients need no regularity,
not even measurability, and need not be symmetric.

Connectedness is needed: on the union of two disjoint balls, the function equal to `1` on one
and to `0` on the other solves `Δu = 0`, but no inequality `1 ≤ C · 0` holds. Since `C` depends on
`K` and `Ω`, the inequality is not scale invariant: the radius of the balls used to cover `K`
enters `C`.

## The argument

Every `z ∈ Ω` is the centre of a ball `B(z, 2 r) ⊆ Ω` with `r ≤ 1`. On `B(z, r)` the ball form
bounds `ū(x) ≤ C₀ (ū(y) + F)` with `F = ‖f‖_{Lⁿ(Ω)} / λ`, since `r ≤ 1` and the `Lⁿ` norm on the
ball is at most the one on `Ω`. As `ū ≥ 0` on `Ω`, the shifted function `w = ū + F` then satisfies
the multiplicative comparisons `w(x) ≤ (C₀ + 1) w(y)` on `B(z, r)`, with a constant uniform over
all admissible data. The covering argument of the harmonic Harnack inequality on compact sets
(`IsPreconnected.exists_eventually_forall_le_mul_of_locally`) propagates them across the
preconnected `Ω` to a comparison with a base point that is uniform over `K`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Corollary 9.25 (the Harnack inequality of Krylov and Safonov on balls) and the proof of
  Theorem 2.5 (the covering argument on compact sets).
* N. V. Krylov and M. V. Safonov, *A certain property of solutions of parabolic equations with
  measurable coefficients*, Izv. Akad. Nauk SSSR Ser. Mat. **44** (1980), 161–175.
-/

public section

open MeasureTheory Metric Set Filter TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fact (1 ≤ (Fintype.card ι : ℝ≥0∞))]

/-- The data of the Harnack inequality for a local strong solution `u ∈ W^{2,n}_loc(Ω)` of
`|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu| ≤ f` in `Ω`, with ellipticity constants `λ ≤ Λ ≤ κ λ`, and its hypotheses. -/
private structure HarnackDatum (Ω : Set (EuclideanSpace ℝ ι)) (κ : ℝ) where
  lam : ℝ
  Lam : ℝ
  a : EuclideanSpace ℝ ι → Matrix ι ι ℝ
  f : EuclideanSpace ℝ ι → ℝ
  u : EuclideanSpace ℝ ι → ℝ
  uniformlyEllipticOn : UniformlyEllipticOn Ω a lam Lam
  le_mul : Lam ≤ κ * lam
  wkpLoc : ∀ K ⊆ Ω, IsCompact K → ∃ (V : Opens (EuclideanSpace ℝ ι))
    (v : Wkp volume V (Fintype.card ι) 2), K ⊆ V ∧
    (Wkp.value 2 v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V] u ∧
    ∀ᵐ x ∂volume.restrict ((V : Set (EuclideanSpace ℝ ι)) ∩ Ω),
      |∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 v x (EuclideanSpace.single j 1) i| ≤ f x
  nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x
  memLp : MemLp f (Fintype.card ι) (volume.restrict Ω)

omit [DecidableEq ι] in
/-- A function that lies locally in `W^{2,n}` near every point of an open set `Ω` and is
nonnegative almost everywhere in `Ω` has a nonnegative precise representative on `Ω`. -/
private theorem preciseRepresentative_nonneg_of_wkpLoc {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ ι → ℝ}
    (hloc : ∀ K ⊆ Ω, IsCompact K → ∃ (V : Opens (EuclideanSpace ℝ ι))
      (v : Wkp volume V (Fintype.card ι) 2), K ⊆ V ∧
      (Wkp.value 2 v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V] u)
    (hnonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) {z : EuclideanSpace ℝ ι} (hz : z ∈ Ω) :
    0 ≤ preciseRepresentative volume u z := by
  obtain ⟨V, v, hzV, hvu⟩ := hloc {z} (singleton_subset_iff.2 hz) isCompact_singleton
  have hzV : z ∈ V := singleton_subset_iff.1 hzV
  have hn : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ≥0∞) < 2 * Fintype.card ι := by
    have h : 1 ≤ Fintype.card ι := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ Fintype.card ι)
    rw [finrank_euclideanSpace]
    exact_mod_cast (by omega : Fintype.card ι < 2 * Fintype.card ι)
  -- Near `z`, `ū` is the precise representative of `v`, which is continuous on `V`.
  rw [preciseRepresentative_congr_ae_nhds (V.isOpen.mem_nhds hzV) hvu.symm]
  have hvū := Wkp.ae_eq_preciseRepresentative 2 v
  refine ContinuousOn.le_of_ae_le (μ := volume) (V.isOpen.inter hΩ) continuousOn_const
    ((Wkp.continuousOn_preciseRepresentative hn v).mono inter_subset_left) ?_ z ⟨hzV, hz⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hvu.symm.trans hvū),
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hnonneg] with x hx hx0
  exact hx ▸ hx0

/-- The precise representative of the solution of a Harnack datum is nonnegative on `Ω`. -/
private theorem HarnackDatum.preciseRepresentative_nonneg {Ω : Opens (EuclideanSpace ℝ ι)}
    {κ : ℝ} (d : HarnackDatum (Ω : Set (EuclideanSpace ℝ ι)) κ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ Ω) : 0 ≤ preciseRepresentative volume d.u z :=
  preciseRepresentative_nonneg_of_wkpLoc Ω.isOpen
    (fun K hK hKc ↦ (d.wkpLoc K hK hKc).imp fun _ ⟨v, hKV, hvu, _⟩ ↦ ⟨v, hKV, hvu⟩) d.nonneg hz

/-- The arithmetic of the shift by `F`: from `a ≤ C (b + G)` with `G ≤ F` and `b ≥ 0` follows
`a + F ≤ (C + 1) (b + F)`. -/
private theorem add_le_add_one_mul_add_of_le_mul_add {a b C F G : ℝ} (hC : 0 < C) (hb : 0 ≤ b)
    (hGF : G ≤ F) (h : a ≤ C * (b + G)) : a + F ≤ (C + 1) * (b + F) := by
  nlinarith [mul_le_mul_of_nonneg_left hGF hC.le]

/-- The local step of the Harnack inequality on compact sets: on a ball `B(z, r)` with
`B(z, 2 r) ⊆ Ω` and `r ≤ 1`, the ball form of the Krylov–Safonov Harnack inequality with constant
`C₀` gives `ū(y) + F ≤ (C₀ + 1) (ū(x) + F)` for `F = ‖f‖_{Lⁿ(Ω)} / λ`. -/
private theorem HarnackDatum.add_le_add_one_mul_add {Ω : Opens (EuclideanSpace ℝ ι)}
    {κ C₀ r : ℝ} {z : EuclideanSpace ℝ ι} (hC₀ : 0 < C₀)
    (H : ∀ ⦃lam Lam r : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄
        ⦃f u : EuclideanSpace ℝ ι → ℝ⦄,
        UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam → Lam ≤ κ * lam →
        (∀ K ⊆ ball x₀ (2 * r), IsCompact K → ∃ (V : Opens (EuclideanSpace ℝ ι))
          (v : Wkp volume V (Fintype.card ι) 2), K ⊆ V ∧
          (Wkp.value 2 v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V] u ∧
          ∀ᵐ x ∂volume.restrict ((V : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (2 * r)),
            |∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 v x (EuclideanSpace.single j 1) i| ≤
              f x) →
        (∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), 0 ≤ u x) →
        MemLp f (Fintype.card ι) (volume.restrict (ball x₀ (2 * r))) →
        ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, preciseRepresentative volume u x ≤
          C₀ * (preciseRepresentative volume u y + r *
            (eLpNorm f (Fintype.card ι) (volume.restrict (ball x₀ (2 * r)))).toReal / lam))
    (d : HarnackDatum (Ω : Set (EuclideanSpace ℝ ι)) κ)
    (hB : ball z (2 * r) ⊆ Ω) (hr1 : r ≤ 1) {x y : EuclideanSpace ℝ ι} (hx : x ∈ ball z r)
    (hy : y ∈ ball z r) :
    preciseRepresentative volume d.u y +
        (eLpNorm d.f (Fintype.card ι) (volume.restrict Ω)).toReal / d.lam ≤
      (C₀ + 1) * (preciseRepresentative volume d.u x +
        (eLpNorm d.f (Fintype.card ι) (volume.restrict Ω)).toReal / d.lam) := by
  have hlam : 0 < d.lam := d.uniformlyEllipticOn.pos
  have hr : 0 < r := pos_of_mem_ball hx
  have hxB : x ∈ ball z (2 * r) := ball_subset_ball (by linarith) hx
  have hloc (K : Set (EuclideanSpace ℝ ι)) (hK : K ⊆ ball z (2 * r)) (hKc : IsCompact K) :
      ∃ (V : Opens (EuclideanSpace ℝ ι)) (v : Wkp volume V (Fintype.card ι) 2), K ⊆ V ∧
        (Wkp.value 2 v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V] d.u ∧
        ∀ᵐ x ∂volume.restrict ((V : Set (EuclideanSpace ℝ ι)) ∩ ball z (2 * r)),
          |∑ i, ∑ j, d.a x i j * Wkp.iteratedGradient 1 v x (EuclideanSpace.single j 1) i| ≤
            d.f x := by
    obtain ⟨V, v, hKV, hvu, hv⟩ := d.wkpLoc K (hK.trans hB) hKc
    exact ⟨V, v, hKV, hvu,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ hB) hv⟩
  have h := H (d.uniformlyEllipticOn.mono_set hB) d.le_mul hloc
    (ae_restrict_of_ae_restrict_of_subset hB d.nonneg)
    (d.memLp.mono_measure (Measure.restrict_mono hB le_rfl)) y hy x hx
  -- The datum term on the ball is at most `F`, since `r ≤ 1` and `B(z, 2 r) ⊆ Ω`.
  have hF : r * (eLpNorm d.f (Fintype.card ι) (volume.restrict (ball z (2 * r)))).toReal / d.lam ≤
      (eLpNorm d.f (Fintype.card ι) (volume.restrict Ω)).toReal / d.lam := by
    refine div_le_div_of_nonneg_right ?_ hlam.le
    calc r * (eLpNorm d.f (Fintype.card ι) (volume.restrict (ball z (2 * r)))).toReal
        ≤ 1 * (eLpNorm d.f (Fintype.card ι) (volume.restrict Ω)).toReal :=
          mul_le_mul hr1 (ENNReal.toReal_mono d.memLp.eLpNorm_ne_top
            (eLpNorm_mono_measure d.f (Measure.restrict_mono hB le_rfl))) ENNReal.toReal_nonneg
            zero_le_one
      _ = (eLpNorm d.f (Fintype.card ι) (volume.restrict Ω)).toReal := one_mul _
  exact add_le_add_one_mul_add_of_le_mul_add hC₀ (d.preciseRepresentative_nonneg (hB hxB)) hF h

end PDE

end TauCeti

namespace IsCompact

open TauCeti TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Fact (1 ≤ (Fintype.card ι : ℝ≥0∞))]

/-- **The Harnack inequality of Krylov and Safonov on compact sets, for local strong solutions**
(Gilbarg–Trudinger, Corollary 9.25, with the covering argument of the proof of Theorem 2.5). Let
`K` be a compact subset of a preconnected open set `Ω ⊆ ℝⁿ`, `n ≥ 1`. For every `κ` there is
`C > 0`, depending only on `K`, `Ω`, `n` and `κ`, with the following property. Let `a` be
uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ κ λ`, let `f ∈ Lⁿ(Ω)`, and let
`u ∈ W^{2,n}_loc(Ω)` be nonnegative almost everywhere in `Ω`, with `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu| ≤ f` almost
everywhere in `Ω` for the weak Hessian: every compact `L ⊆ Ω` lies in an open set `V` carrying
some `v ∈ W^{2,n}(V)` with value `u` almost everywhere on `V` and `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼv| ≤ f` almost
everywhere on `V ∩ Ω`. Then the precise representative `ū` of `u` satisfies, for all `x, y ∈ K`,

`ū(x) ≤ C (ū(y) + ‖f‖_{Lⁿ(Ω)} / λ)`.

The coefficients need no regularity, not even measurability, and need not be symmetric. -/
theorem exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le_of_wkpLoc
    {K : Set (EuclideanSpace ℝ ι)} {Ω : Opens (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι))) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam : ℝ⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃f u : EuclideanSpace ℝ ι → ℝ⦄,
        UniformlyEllipticOn Ω a lam Lam → Lam ≤ κ * lam →
        (∀ L ⊆ (Ω : Set (EuclideanSpace ℝ ι)), IsCompact L → ∃ (V : Opens (EuclideanSpace ℝ ι))
          (v : Wkp volume V (Fintype.card ι) 2), L ⊆ V ∧
          (Wkp.value 2 v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V] u ∧
          ∀ᵐ x ∂volume.restrict ((V : Set (EuclideanSpace ℝ ι)) ∩ Ω),
            |∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 v x (EuclideanSpace.single j 1) i| ≤
              f x) →
        (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
        MemLp f (Fintype.card ι) (volume.restrict Ω) →
        ∀ x ∈ K, ∀ y ∈ K, preciseRepresentative volume u x ≤
          C * (preciseRepresentative volume u y +
            (eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal / lam) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨C₀, hC₀, H⟩ :=
    TauCeti.PDE.exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le_of_wkpLoc
      (ι := ι) κ
  -- The shifted functions `w = ū + ‖f‖_{Lⁿ(Ω)} / λ` of the admissible data, to be compared.
  let w (d : HarnackDatum (Ω : Set (EuclideanSpace ℝ ι)) κ) (x : EuclideanSpace ℝ ι) : ℝ :=
    preciseRepresentative volume d.u x +
      (eLpNorm d.f (Fintype.card ι) (volume.restrict Ω)).toReal / d.lam
  have hw0 (d : HarnackDatum (Ω : Set (EuclideanSpace ℝ ι)) κ) {x : EuclideanSpace ℝ ι}
      (hx : x ∈ Ω) : 0 ≤ w d x := by
    have := d.uniformlyEllipticOn.pos
    have := d.preciseRepresentative_nonneg hx
    positivity
  -- Near every point of `Ω` the shifted functions are comparable, uniformly in the data.
  have hlocal (z : EuclideanSpace ℝ ι) (hz : z ∈ (Ω : Set (EuclideanSpace ℝ ι))) :
      ∃ V ∈ 𝓝[(Ω : Set (EuclideanSpace ℝ ι))] z, ∃ C : ℝ, 0 < C ∧
        ∀ᶠ d : HarnackDatum (Ω : Set (EuclideanSpace ℝ ι)) κ in ⊤,
          ∀ y ∈ V, w d y ≤ C * w d z ∧ w d z ≤ C * w d y := by
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen z hz
    set r := min (ε / 2) 1
    have hr : 0 < r := lt_min (by positivity) one_pos
    have hB : ball z (2 * r) ⊆ Ω :=
      (ball_subset_ball (by linarith [min_le_left (ε / 2) 1])).trans hεΩ
    have hzr : z ∈ ball z r := mem_ball_self hr
    exact ⟨ball z r, nhdsWithin_le_nhds (ball_mem_nhds z hr), C₀ + 1, by linarith,
      eventually_top.2 fun d y hy ↦
        ⟨d.add_le_add_one_mul_add hC₀ H hB (min_le_right _ _) hzr hy,
          d.add_le_add_one_mul_add hC₀ H hB (min_le_right _ _) hy hzr⟩⟩
  obtain ⟨C, hC, h⟩ := hΩ.exists_eventually_forall_le_mul_of_locally (u := w) (l := ⊤) hK hKΩ
    (hKΩ hp) (eventually_top.2 fun d ↦ hw0 d (hKΩ hp)) hlocal
  have hC₀' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C * C, mul_pos (one_pos.trans_le hC) (one_pos.trans_le hC), ?_⟩
  intro lam Lam a f u ha hLam hloc hnonneg hf x hx y hy
  let d : HarnackDatum (Ω : Set (EuclideanSpace ℝ ι)) κ :=
    ⟨lam, Lam, a, f, u, ha, hLam, hloc, hnonneg, hf⟩
  have hd := eventually_top.1 h d
  have hF : 0 ≤ (eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal / lam :=
    div_nonneg ENNReal.toReal_nonneg ha.pos.le
  calc preciseRepresentative volume u x ≤ w d x := le_add_of_nonneg_right hF
    _ ≤ C * w d p := (hd x hx).1
    _ ≤ C * (C * w d y) := mul_le_mul_of_nonneg_left (hd y hy).2 hC₀'
    _ = C * C * (preciseRepresentative volume u y +
          (eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal / lam) := by
      rw [← mul_assoc]

/-- **The Harnack inequality of Krylov and Safonov on compact sets, for local strong solutions of
the equation** (Gilbarg–Trudinger, Corollary 9.25, with the covering argument of the proof of
Theorem 2.5). Let `K` be a compact subset of a preconnected open set `Ω ⊆ ℝⁿ`, `n ≥ 1`. For every
`κ` there is `C > 0`, depending only on `K`, `Ω`, `n` and `κ`, with the following property. Let
`a` be uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ κ λ`, let `f ∈ Lⁿ(Ω)`, and let
`u ∈ W^{2,n}_loc(Ω)` be a strong solution of `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu = f` in `Ω`, nonnegative almost
everywhere there: every compact `L ⊆ Ω` lies in an open set `V` carrying some `v ∈ W^{2,n}(V)`
with value `u` almost everywhere on `V` and `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼv = f` almost everywhere on `V ∩ Ω`.
Then the precise representative `ū` of `u` satisfies, for all `x, y ∈ K`,

`ū(x) ≤ C (ū(y) + ‖f‖_{Lⁿ(Ω)} / λ)`.

The coefficients need no regularity, not even measurability, and need not be symmetric. -/
theorem exists_preciseRepresentative_le_mul_add_of_sum_mul_iteratedGradient_eq_of_wkpLoc
    {K : Set (EuclideanSpace ℝ ι)} {Ω : Opens (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι))) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam : ℝ⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃f u : EuclideanSpace ℝ ι → ℝ⦄,
        UniformlyEllipticOn Ω a lam Lam → Lam ≤ κ * lam →
        (∀ L ⊆ (Ω : Set (EuclideanSpace ℝ ι)), IsCompact L → ∃ (V : Opens (EuclideanSpace ℝ ι))
          (v : Wkp volume V (Fintype.card ι) 2), L ⊆ V ∧
          (Wkp.value 2 v : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict V] u ∧
          ∀ᵐ x ∂volume.restrict ((V : Set (EuclideanSpace ℝ ι)) ∩ Ω),
            ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 v x (EuclideanSpace.single j 1) i =
              f x) →
        (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) →
        MemLp f (Fintype.card ι) (volume.restrict Ω) →
        ∀ x ∈ K, ∀ y ∈ K, preciseRepresentative volume u x ≤
          C * (preciseRepresentative volume u y +
            (eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal / lam) := by
  obtain ⟨C, hC, H⟩ :=
    hK.exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le_of_wkpLoc
      hKΩ hΩ κ
  refine ⟨C, hC, fun lam Lam a f u ha hLam hloc hnonneg hf ↦ ?_⟩
  rw [← eLpNorm_norm f hf.aestronglyMeasurable]
  refine H ha hLam (fun L hL hLc ↦ ?_) hnonneg hf.norm
  obtain ⟨V, v, hLV, hvu, hv⟩ := hloc L hL hLc
  exact ⟨V, v, hLV, hvu, hv.mono fun x hx ↦ hx ▸ (Real.norm_eq_abs _).ge⟩

/-- **The Harnack inequality of Krylov and Safonov on compact sets** (Gilbarg–Trudinger,
Corollary 9.25, with the covering argument of the proof of Theorem 2.5). Let `K` be a compact
subset of a preconnected open set `Ω ⊆ ℝⁿ`, `n ≥ 1`. For every `κ` there is `C > 0`, depending
only on `K`, `Ω`, `n` and `κ`, with the following property. Let `a` be uniformly elliptic on `Ω`
with constants `λ ≤ Λ ≤ κ λ`, let `f ∈ Lⁿ(Ω)`, and let `u ∈ W^{2,n}(Ω)` be nonnegative almost
everywhere in `Ω`, with `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu| ≤ f` almost everywhere in `Ω` for the weak Hessian.
Then the precise representative `ū` of `u`, which is continuous on `Ω` and agrees with `u` almost
everywhere, satisfies, for all `x, y ∈ K`,

`ū(x) ≤ C (ū(y) + ‖f‖_{Lⁿ(Ω)} / λ)`.

The coefficients need no regularity, not even measurability, and need not be symmetric. -/
theorem exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le
    {K : Set (EuclideanSpace ℝ ι)} {Ω : Opens (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι))) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam : ℝ⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃f : EuclideanSpace ℝ ι → ℝ⦄
        (u : Wkp volume Ω (Fintype.card ι) 2),
        UniformlyEllipticOn Ω a lam Lam → Lam ≤ κ * lam →
        (∀ᵐ x ∂volume.restrict Ω, 0 ≤ Wkp.value 2 u x) →
        (∀ᵐ x ∂volume.restrict Ω,
          |∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 u x (EuclideanSpace.single j 1) i| ≤ f x) →
        MemLp f (Fintype.card ι) (volume.restrict Ω) →
        ∀ x ∈ K, ∀ y ∈ K, preciseRepresentative volume (Wkp.value 2 u) x ≤
          C * (preciseRepresentative volume (Wkp.value 2 u) y +
            (eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal / lam) := by
  obtain ⟨C, hC, H⟩ :=
    hK.exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le_of_wkpLoc
      hKΩ hΩ κ
  refine ⟨C, hC, fun lam Lam a f u ha hLam hnonneg habs hf ↦
    H ha hLam (fun L hL _ ↦ ⟨Ω, u, hL, EventuallyEq.rfl, ?_⟩) hnonneg hf⟩
  rwa [inter_self]

/-- **The Harnack inequality of Krylov and Safonov on compact sets, for strong solutions of the
equation** (Gilbarg–Trudinger, Corollary 9.25, with the covering argument of the proof of
Theorem 2.5). Let `K` be a compact subset of a preconnected open set `Ω ⊆ ℝⁿ`, `n ≥ 1`. For every
`κ` there is `C > 0`, depending only on `K`, `Ω`, `n` and `κ`, with the following property. Let
`a` be uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ κ λ`, let `f ∈ Lⁿ(Ω)`, and let
`u ∈ W^{2,n}(Ω)` be a strong solution of `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu = f` in `Ω`, nonnegative almost
everywhere there. Then the precise representative `ū` of `u` satisfies, for all `x, y ∈ K`,

`ū(x) ≤ C (ū(y) + ‖f‖_{Lⁿ(Ω)} / λ)`.

The coefficients need no regularity, not even measurability, and need not be symmetric. -/
theorem exists_preciseRepresentative_le_mul_add_of_sum_mul_iteratedGradient_eq
    {K : Set (EuclideanSpace ℝ ι)} {Ω : Opens (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι))) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃lam Lam : ℝ⦄ ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃f : EuclideanSpace ℝ ι → ℝ⦄
        (u : Wkp volume Ω (Fintype.card ι) 2),
        UniformlyEllipticOn Ω a lam Lam → Lam ≤ κ * lam →
        (∀ᵐ x ∂volume.restrict Ω, 0 ≤ Wkp.value 2 u x) →
        (∀ᵐ x ∂volume.restrict Ω,
          ∑ i, ∑ j, a x i j * Wkp.iteratedGradient 1 u x (EuclideanSpace.single j 1) i = f x) →
        MemLp f (Fintype.card ι) (volume.restrict Ω) →
        ∀ x ∈ K, ∀ y ∈ K, preciseRepresentative volume (Wkp.value 2 u) x ≤
          C * (preciseRepresentative volume (Wkp.value 2 u) y +
            (eLpNorm f (Fintype.card ι) (volume.restrict Ω)).toReal / lam) := by
  obtain ⟨C, hC, H⟩ :=
    hK.exists_preciseRepresentative_le_mul_add_of_abs_sum_mul_iteratedGradient_le hKΩ hΩ κ
  refine ⟨C, hC, fun lam Lam a f u ha hLam hnonneg heq hf ↦ ?_⟩
  rw [← eLpNorm_norm f hf.aestronglyMeasurable]
  exact H u ha hLam hnonneg (heq.mono fun x hx ↦ hx ▸ (Real.norm_eq_abs _).ge) hf.norm

end IsCompact

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.GroupTheory.Index
public import TauCeti.Combinatorics.Additive.GeneralizedProgression
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Module.ZLattice.Haar
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.NumberTheory.GeometryOfNumbers.ProperProgression
import TauCeti.Topology.Circle.AddCircle

/-!
# Bohr sets contain large proper progressions

Let `ψ i`, for `i` in a finite type of cardinality `d`, be characters of an abelian group `G` with
values in the unit circle, and let `w i ∈ [0, 2]` be widths. The Bohr set
`{x | ∀ i, ‖ψ i x - 1‖ ≤ w i}` contains the common kernel `H` of the characters. This file proves
that it contains a structured set: a sum `H + P`, where `P` is a symmetric generalized arithmetic
progression with `d` generators that is proper modulo `H`. When `H` has finite index, the image of
`P` in `G ⧸ H` has at least `(∏ i, w i / (2 π d)) * [G : H]` elements; when the index is infinite,
there is no bound on the size of `P`. In a finite group the set `H + P`, a proper coset progression
of rank `d`, therefore has at least `(∏ i, w i / (2 π d)) * #G` elements. This passage from Bohr
sets to progressions is a step in the proofs of Freiman-type theorems.

The characters define a homomorphism from `G` to the torus `(ℝ / ℤ)ᵈ`, and the Bohr set contains the
preimage of a box, because `‖e(θ) - 1‖ ≤ 2 π ‖θ‖`. The progression comes from Minkowski's second
theorem, applied to this box and to the lattice of all lifts to `ℝᵈ` of points of the image of `G`
(`AddMonoidHom.exists_isProperGAP_map_mem_image`).

## Main results

* `AddMonoidHom.exists_isProperGAP_forall_norm_le`: the statement for a homomorphism to the torus
  `(ℝ / ℤ)ᵈ` and the Bohr set `{x | ∀ i, ‖φ x i‖ ≤ r i}` defined by distances to the nearest
  integer.
* `TauCeti.exists_isProperGAP_forall_norm_sub_one_le`: the statement for characters with values in
  the unit circle.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Stud. Adv. Math. 105 (2006), Section 4.4.
* I. Z. Ruzsa, *Generalized arithmetical progressions and sumsets*, Acta Math. Hungar. 65 (1994),
  379–388.
-/

public section

open MeasureTheory Module TauCeti
open scoped Pointwise Real

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

omit [DecidableEq ι] in
/-- Clearing the denominators in the volume bound for a box with half-widths `r i`. -/
private theorem prod_div_card_mul_le {r : ι → ℝ} {a P : ℝ}
    (h : (∏ i, 2 * r i) * a ≤ (2 * Fintype.card ι) ^ Fintype.card ι * P) :
    (∏ i, r i / Fintype.card ι) * a ≤ P := by
  have hd : (0 : ℝ) < (2 * Fintype.card ι) ^ Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with h | h
    · simp
    · positivity
  refine le_of_mul_le_mul_left ?_ hd
  have hprod : (2 * Fintype.card ι : ℝ) ^ Fintype.card ι * ∏ i, r i / Fintype.card ι =
      ∏ i, 2 * r i := by
    conv_lhs => enter [1, 2]; rw [← Finset.card_univ]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i⟩).ne'
    field_simp
  rwa [← mul_assoc, hprod]

/-- **Bohr sets contain large proper progressions, for homomorphisms to a torus.** Let `φ` be a
homomorphism from an abelian group `G` to the torus `(ℝ / ℤ)ᵈ`, `d = card ι`, and let
`0 ≤ r i < 1 / 2`. Then there are `v i : G` and dimensions `N i` such that the progression
`{∑ i, n i • v i | |n i| ≤ N i}` is proper modulo `φ.ker`, every element `x` of its sum with
`φ.ker` satisfies `‖φ x i‖ ≤ r i` for all `i`, and `∏ i, (2 * N i + 1)` is at least
`(∏ i, r i / d) * [G : φ.ker]`.

If `φ.ker` has infinite index, then `φ.ker.index = 0` and the last bound is void. -/
theorem AddMonoidHom.exists_isProperGAP_forall_norm_le (φ : G →+ UnitAddTorus ι) {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : ∀ i, r i < 1 / 2) :
    ∃ (v : ι → G) (N : ι → ℕ), IsProperGAP (fun i ↦ (v i : G ⧸ φ.ker)) N ∧
      (∀ x ∈ (φ.ker : Set G) + (symmetricGAP v N : Set G), ∀ i, ‖φ x i‖ ≤ r i) ∧
      (∏ i, r i / Fintype.card ι) * φ.ker.index ≤ ∏ i, (2 * N i + 1 : ℝ) := by
  -- The torus is the quotient of `ι → ℝ` by the standard lattice `L`. The instances, the basis and
  -- the covolume of `L.toIntSubmodule` below are those of the span defining `L`, to which it
  -- reduces (`Submodule.toAddSubgroup_toIntSubmodule`): both conversions are structure projections.
  let L : AddSubgroup (ι → ℝ) := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))).toAddSubgroup
  have : DiscreteTopology L :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))
  have : IsZLattice ℝ L.toIntSubmodule :=
    inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))
  let b : Basis ι ℤ L.toIntSubmodule := (Pi.basisFun ℝ ι).restrictScalars ℤ
  have hb : b.ofZLatticeBasis ℝ L.toIntSubmodule = Pi.basisFun ℝ ι :=
    Basis.ofZLatticeBasis_restrictScalars _
  have hmk (x : ι → ℝ) (i : ι) : b.quotientLatticeEquiv (QuotientAddGroup.mk x) i = x i := by
    rw [Basis.quotientLatticeEquiv_apply_mk, hb, Pi.basisFun_repr]
  have hcov : ZLattice.covolume L.toIntSubmodule = 1 := by
    have h := ZLattice.covolume_span_addHaar (Pi.basisFun ℝ ι)
    rwa [Module.Basis.addHaar_basisFun] at h
  -- The box with side lengths `2 * r i < 1` embeds in the torus.
  let K : ConvexBody (ι → ℝ) :=
    ⟨Set.Icc (-r) r, convex_Icc _ _, isCompact_Icc, Set.nonempty_Icc.2 (neg_le_self hr₀)⟩
  have hK {x : ι → ℝ} (hx : x ∈ K) (i : ι) : |x i| ≤ r i := abs_le.2 ⟨hx.1 i, hx.2 i⟩
  have hKL : Set.InjOn (QuotientAddGroup.mk : (ι → ℝ) → (ι → ℝ) ⧸ L) K := by
    intro x hx y hy hxy
    ext i
    have h : (x i : UnitAddCircle) = y i := by rw [← hmk, hxy, hmk]
    have hmem {z : ι → ℝ} (hz : z ∈ K) : z i ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
      constructor <;> linarith [abs_le.1 (hK hz i), hr i]
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem hx) (hmem hy)).1 h
  let e := (b.quotientLatticeEquiv.symm : UnitAddTorus ι →+ (ι → ℝ) ⧸ L)
  have hker : (e.comp φ).ker = φ.ker := by
    ext x
    simp [AddMonoidHom.mem_ker, e]
  obtain ⟨v, N, hproper, hmem, hcard⟩ := (e.comp φ).exists_isProperGAP_map_mem_image
    (Module.finrank_fintype_fun_eq_card ℝ).symm volume (K := K)
    (fun x hx ↦ ⟨neg_le_neg hx.2, neg_le.1 hx.1⟩) hKL
  rw [hker] at hproper hmem hcard
  refine ⟨v, N, hproper, fun x hx i ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hmem x hx
    have : φ x i = y i := by
      rw [← hmk, hyx]
      simp [e]
    rw [this]
    refine ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 ?_).trans_le (hK hy i)
    rw [abs_one]
    exact (hK hy i).trans (hr i).le
  · have hvol : volume.real (K : Set (ι → ℝ)) = ∏ i, 2 * r i := by
      rw [measureReal_def, ConvexBody.coe_mk, Real.volume_Icc_pi_toReal (neg_le_self hr₀)]
      simp [two_mul]
    rw [hvol, hcov, mul_one] at hcard
    exact prod_div_card_mul_le hcard

namespace TauCeti

/-- **Bohr sets contain large proper coset progressions.** Let `ψ i` be characters of an abelian
group `G` with values in the unit circle, indexed by a finite type of cardinality `d`, let
`0 ≤ w i ≤ 2`, and let `H` be the common kernel of the `ψ i`. Then there are `v i : G` and
dimensions `N i` such that the progression `{∑ i, n i • v i | |n i| ≤ N i}` is proper modulo `H`,
its sum with `H` lies in the Bohr set `{x | ∀ i, ‖ψ i x - 1‖ ≤ w i}`, and `∏ i, (2 * N i + 1)` is at
least `(∏ i, w i / (2 * π * d)) * [G : H]`.

If `H` has infinite index, then `H.index = 0` and the last bound is void. -/
theorem exists_isProperGAP_forall_norm_sub_one_le (ψ : ι → AddChar G Circle) {w : ι → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ 2) :
    ∃ (v : ι → G) (N : ι → ℕ),
      IsProperGAP (fun i ↦ (v i : G ⧸ ⨅ i, (ψ i).toAddMonoidHom.ker)) N ∧
      (∀ x ∈ ((⨅ i, (ψ i).toAddMonoidHom.ker : AddSubgroup G) : Set G) + (symmetricGAP v N : Set G),
        ∀ i, ‖(ψ i x : ℂ) - 1‖ ≤ w i) ∧
      (∏ i, w i / (2 * π * Fintype.card ι)) * (⨅ i, (ψ i).toAddMonoidHom.ker).index ≤
        ∏ i, (2 * N i + 1 : ℝ) := by
  -- In circle coordinates the characters form a homomorphism `φ` to the torus.
  let φ : G →+ UnitAddTorus ι := (unitAddTorusEquivPiCircle (ι := ι)).symm.toAddMonoidHom.comp
    { toFun := fun x ↦ Additive.ofMul fun i ↦ ψ i x
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp [AddChar.map_add_eq_mul] }
  have hφ (x : G) (i : ι) : (φ x i).toCircle = ψ i x := by
    rw [← toMul_unitAddTorusEquivPiCircle_apply]
    simp [φ]
  have hker : φ.ker = ⨅ i, (ψ i).toAddMonoidHom.ker := by
    ext x
    simp [AddMonoidHom.mem_ker, AddSubgroup.mem_iInf, funext_iff, φ]
  obtain ⟨v, N, hproper, hmem, hcard⟩ := φ.exists_isProperGAP_forall_norm_le
    (r := fun i ↦ w i / (2 * π)) (fun i ↦ div_nonneg (hw₀ i) Real.two_pi_pos.le) fun i ↦ by
      rw [div_lt_iff₀ Real.two_pi_pos]
      linarith [hw i, Real.pi_gt_three]
  rw [hker] at hproper hmem hcard
  refine ⟨v, N, hproper, fun x hx i ↦ ?_, by simpa only [div_div] using hcard⟩
  calc ‖(ψ i x : ℂ) - 1‖ ≤ 2 * π * ‖φ x i‖ := by
        simpa [AddCircle.fourier_one, hφ, abs_of_pos Real.pi_pos] using
          norm_fourier_sub_one_le 1 (φ x i)
    _ ≤ 2 * π * (w i / (2 * π)) := by gcongr; exact hmem x hx i
    _ = w i := mul_div_cancel₀ _ Real.two_pi_pos.ne'

end TauCeti

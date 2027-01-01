/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import TauCeti.LinearAlgebra.Dual.GeneralPosition
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Vojta
import TauCeti.NumberTheory.UnitEquation.Approximation
import TauCeti.NumberTheory.UnitEquation.Coefficients
import TauCeti.NumberTheory.UnitEquation.CoordinateValues
import TauCeti.NumberTheory.UnitEquation.Homogeneous
import TauCeti.NumberTheory.UnitEquation.Induction
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.FiniteSupport

/-!
# The S-unit equation in several variables

Let `K` be a number field and `S` a finite set of finite places of `K`. For any coefficients
`a : ι → K`, the equation `∑ i, a i * x i = 1` has only finitely many solutions in `S`-units with
no vanishing nonempty subsum (`TauCeti.NumberField.finite_setOf_sum_unit_eq_one`). This is the
theorem of Evertse and of van der Poorten and Schlickewei.

Absorbing the coefficients into a larger `S` reduces to the equation `∑ i, y i = 1`. At an
`S`-unit solution of this equation, the coordinate forms and their sum have general approximation
product exactly `H(y) ^ (-card ι - 1)`
(`TauCeti.NumberField.generalProd_eq_mulHeight_rpow_of_sum_unit_eq_one`). Vojta's form of the
Subspace Theorem therefore puts the solutions in finitely many proper subspaces, and
`TauCeti.finite_setOf_isNondegenerateSolution_of_subspaceCover` turns such covers into finiteness
by induction on the number of unknowns.

## Main results

* `TauCeti.NumberField.finite_setOf_sum_unit_eq_one`: finitely many nondegenerate solutions in
  `S`-units.
* `TauCeti.NumberField.exists_finite_forall_exists_mul_mem`: for all solutions in `S`-units,
  degenerate or not, some term `a i * x i` lies in a fixed finite set.
* `TauCeti.NumberField.exists_finite_forall_exists_div_mem`: along the nondegenerate solutions in
  `S`-units of the homogeneous equation `∑ i, a i * x i = 0`, each ratio `x i / x j` takes only
  finitely many values.
* `Subgroup.FG.finite_setOf_isNondegenerateSolution`: finitely many nondegenerate solutions in a
  finitely generated subgroup of `Kˣ`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press,
  2006, Theorem 7.4.2 and Corollary 7.4.3.
* J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984).
* A. J. van der Poorten and H. P. Schlickewei, *The growth conditions for recurrence sequences*,
  Macquarie Univ. Math. Rep. 82-0041 (1982).
-/

public section

open Finset Height IsDedekindDomain Module _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The solutions in `S`-units of `∑ i, y i = 1` with at least two unknowns lie in finitely many
proper subspaces: Vojta's Subspace Theorem for the coordinate forms and their sum. -/
private theorem exists_finset_submodule_of_sum_unit_eq_one {κ : Type*} [Fintype κ] [Nontrivial κ]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ T : Finset (Submodule K (κ → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ y : κ → Kˣ, (∀ i, y i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        ∑ i, (y i : K) = 1 → ∃ W ∈ T, (fun i ↦ (y i : K)) ∈ W := by
  have hid (v : AbsoluteValue K ℝ) : (id v).LiesOver v :=
    ⟨AbsoluteValue.ext fun x ↦ by simp [AbsoluteValue.under_apply]⟩
  have hgen : Dual.IsGeneralPosition fun k : (univ : Finset (Option κ)) ↦
      (k : Option κ).elim (∑ i : κ, LinearMap.proj i) (LinearMap.proj (R := K)) :=
    Dual.isGeneralPosition_subtype_iff.mpr fun s _ hs ↦
      TauCeti.Module.Dual.isGeneralPosition_option_elim_sum_proj.linearIndepOn hs
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_generalProd_le univ
    (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) id
    (fun v _ ↦ hid v.val) (fun v _ ↦ hid v.val) (fun _ ↦ univ)
    (fun _ (o : Option κ) ↦ o.elim (∑ i : κ, LinearMap.proj i) LinearMap.proj)
    (fun _ _ ↦ hgen) (fun _ _ ↦ hgen) 1 one_pos
  refine ⟨T, hT, fun y hy hsum ↦ hcov _ (fun h ↦ ?_) ?_⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    exact (y i).ne_zero (congrFun h i)
  · rw [generalProd_eq_mulHeight_rpow_of_sum_unit_eq_one S hy hsum, one_mul]

/-- The nondegenerate solutions in `S`-units of `∑ i, b i * z i = 1` with at least two unknowns
lie in finitely many proper subspaces, for any coefficients `b`. -/
private theorem exists_finset_submodule_of_isNondegenerateSolution {κ : Type*} [Fintype κ]
    [Nontrivial κ] (S : Finset (HeightOneSpectrum (𝓞 K))) (b : κ → K) :
    ∃ T : Finset (Submodule K (κ → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ z : κ → Kˣ, (∀ j, z j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        IsNondegenerateSolution b (fun j ↦ (z j : K)) → ∃ W ∈ T, (fun j ↦ (z j : K)) ∈ W := by
  by_cases hb : ∃ j, b j = 0
  · -- A zero coefficient leaves no nondegenerate solution.
    obtain ⟨j, hj⟩ := hb
    exact ⟨∅, by simp, fun z _ hz ↦ (hz.ne_zero j (by simp [hj])).elim⟩
  push Not at hb
  let a (j : κ) : Kˣ := Units.mk0 (b j) (hb j)
  obtain ⟨S', -, -, hmaps⟩ := exists_finset_superset_mapsTo_mul_of_isNondegenerateSolution
    (𝓞 K) S a
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_sum_unit_eq_one (κ := κ) S'
  -- Multiplying by the coefficients is a linear automorphism carrying the solutions to `T`.
  let e : (κ → K) ≃ₗ[K] (κ → K) :=
    LinearEquiv.piCongrRight fun j ↦ LinearEquiv.smulOfNeZero K K (b j) (hb j)
  have he (z : κ → Kˣ) : e (fun j ↦ (z j : K)) = fun j ↦ ((a * z) j : K) := by
    funext j
    simp [e, a]
  refine ⟨T.image (Submodule.comap (e : (κ → K) →ₗ[K] κ → K)), ?_, fun z hz hzb ↦ ?_⟩
  · simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro W hW htop
    rw [← LinearMap.range_le_iff_comap, LinearEquiv.range, top_le_iff] at htop
    exact hT W hW htop
  have hy := hmaps ⟨hz, by simpa [a] using hzb⟩
  obtain ⟨W, hW, hyW⟩ := hcov _ hy.1 (by simpa using hy.2.sum_eq_one)
  exact ⟨_, mem_image_of_mem _ hW, by simpa [Submodule.mem_comap, he] using hyW⟩

/-- **The `S`-unit equation in several variables** (Evertse; van der Poorten–Schlickewei).
For any coefficients `a`, only finitely many tuples of `S`-units `x` satisfy
`∑ i, a i * x i = 1` with no vanishing nonempty subsum. -/
theorem finite_setOf_sum_unit_eq_one {ι : Type*} [Fintype ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    {x : ι → Kˣ | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
      IsNondegenerateSolution a (fun i ↦ (x i : K))}.Finite := by
  simpa only [SetLike.mem_coe] using finite_setOf_isNondegenerateSolution_of_subspaceCover
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K : Set Kˣ)
    (fun κ _ _ b ↦ by
      simpa only [SetLike.mem_coe] using exists_finset_submodule_of_isNondegenerateSolution S b) a

/-- **Finitely many terms** (Bombieri–Gubler, Corollary 7.4.3). There is a finite set `Φ` such
that every solution in `S`-units of `∑ i, a i * x i = 1`, degenerate or not, has some term
`a i * x i` in `Φ`. -/
theorem exists_finite_forall_exists_mul_mem {ι : Type*} [Fintype ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ,
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      ∑ i, a i * (x i : K) = 1 → ∃ i, a i * (x i : K) ∈ Φ :=
  exists_finite_forall_exists_mul_mem_of_finite_restrict fun I ↦
    finite_setOf_sum_unit_eq_one S fun j : I ↦ a j

/-- **Finitely many ratios** (Bombieri–Gubler, Corollary 7.4.3, homogeneous form). Along the
solutions in `S`-units of `∑ i, a i * x i = 0` with no vanishing nonempty proper subsum, each
ratio `x i / x j` takes only finitely many values. -/
theorem exists_finite_forall_exists_div_mem {ι : Type*} [Fintype ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) (i j : ι) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ,
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      IsNondegenerateHomogeneousSolution a (fun i ↦ (x i : K)) → (x i : K) / x j ∈ Φ := by
  classical
  let Γ := (S : Set (HeightOneSpectrum (𝓞 K))).unit K
  let b (k : {k : ι // k ≠ j}) : K := -a k / a j
  -- Tuples in the subgroup `Γ` are tuples of units with coordinates in `Γ`.
  have hfin : {z : {k : ι // k ≠ j} → Γ |
      IsNondegenerateSolution b (fun k ↦ ((z k : Kˣ) : K))}.Finite :=
    ((finite_setOf_sum_unit_eq_one S b).preimage
      (Subtype.val_injective.comp_left.injOn)).subset fun z hz ↦ ⟨fun k ↦ (z k).property, hz⟩
  refine ⟨_, Γ.finite_image_div_setOf_isNondegenerateHomogeneousSolution i j hfin,
    fun x hx hxa ↦ ⟨fun k ↦ ⟨x k, hx k⟩, hxa, rfl⟩⟩

end TauCeti.NumberField

namespace Subgroup.FG

open TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **The unit equation in a finitely generated group.** For a finitely generated subgroup `Γ`
of `Kˣ` and any coefficients `a`, only finitely many tuples `x` in `Γ` satisfy
`∑ i, a i * x i = 1` with no vanishing nonempty subsum. -/
theorem finite_setOf_isNondegenerateSolution {ι : Type*} [Fintype ι] {Γ : Subgroup Kˣ}
    (hΓ : Γ.FG) (a : ι → K) :
    {x : ι → Kˣ | (∀ i, x i ∈ Γ) ∧ IsNondegenerateSolution a (fun i ↦ (x i : K))}.Finite := by
  obtain ⟨S, hS⟩ := hΓ.exists_finset_le_unit (𝓞 K)
  exact (NumberField.finite_setOf_sum_unit_eq_one S a).subset fun x hx ↦
    ⟨fun i ↦ hS (hx.1 i), hx.2⟩

end Subgroup.FG

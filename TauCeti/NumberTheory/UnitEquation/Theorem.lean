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
# The unit equation in several variables over a number field

Let `K` be a number field, `S` a finite set of height-one primes of `𝓞 K`, and `a : ι → K` a
finite family of coefficients. The **unit equation theorem** (Evertse; van der
Poorten–Schlickewei; Bombieri–Gubler, Theorem 7.4.2) states that only finitely many tuples
`x : ι → Kˣ` of `S`-units are nondegenerate solutions of `∑ i, a i * x i = 1`, meaning that no
nonempty subsum vanishes (`TauCeti.NumberField.finite_setOf_sum_unit_eq_one`).

Two consequences follow without further Diophantine input (Bombieri–Gubler, Corollary 7.4.3):

* Dropping nondegeneracy, there is a finite set `Φ ⊆ K` such that every `S`-unit solution of
  `∑ i, a i * x i = 1` has a weighted term `a i * x i ∈ Φ`
  (`TauCeti.NumberField.exists_finite_forall_exists_mul_mem`).
* For nondegenerate `S`-unit solutions of the homogeneous equation `∑ i, a i * x i = 0`, every
  coordinate ratio `x i / x j` lies in a fixed finite set
  (`TauCeti.NumberField.exists_finite_forall_div_mem`).

Because every finitely generated subgroup `Γ ≤ Kˣ` lies in the `S`-units for some finite `S`
(`Subgroup.FG.exists_finset_le_unit`), all three theorems hold with `S`-units replaced by any
finitely generated subgroup of `Kˣ`.

The proof assembles three ingredients already in the library: absorbing nonzero coefficients into
an enlarged set of primes (`TauCeti.exists_finset_superset_mapsTo_mul_of_isNondegenerateSolution`),
covering the solutions of `∑ y i = 1` in at least two unknowns by finitely many proper subspaces
via the general-position Subspace Theorem
(`TauCeti.NumberField.exists_finset_submodule_of_generalProd_le` applied to
`TauCeti.NumberField.generalProd_eq_mulHeight_rpow_of_sum_unit_eq_one`), and the strong induction
on the number of unknowns (`TauCeti.finite_setOf_isNondegenerateSolution_of_subspaceCover`).

## Main results

* `TauCeti.NumberField.finite_setOf_sum_unit_eq_one`: finiteness of nondegenerate `S`-unit
  solutions of `∑ i, a i * x i = 1`.
* `TauCeti.NumberField.exists_finite_forall_exists_mul_mem`: every `S`-unit solution of
  `∑ i, a i * x i = 1` has some `a i * x i` in a fixed finite set.
* `TauCeti.NumberField.exists_finite_forall_div_mem`: every ratio `x i / x j` of nondegenerate
  `S`-unit solutions of `∑ i, a i * x i = 0` lies in a fixed finite set.
* `TauCeti.NumberField.finite_setOf_isNondegenerateSolution_of_fg`,
  `TauCeti.NumberField.exists_finite_forall_exists_mul_mem_of_fg`,
  `TauCeti.NumberField.exists_finite_forall_div_mem_of_fg`: the same three theorems for any
  finitely generated subgroup `Γ ≤ Kˣ`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Theorem 7.4.2 and Corollary 7.4.3.
* J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53 (1984),
  225–244.
* A. J. van der Poorten and H. P. Schlickewei, *Additive relations in fields*, J. Austral. Math.
  Soc. Ser. A 51 (1991), 154–170.
-/

public section

open Finset IsDedekindDomain _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- For `S`-units summing to one in at least two unknowns, the solutions lie in finitely many
proper subspaces of `ι → K`, by the general-position Subspace Theorem applied to the coordinate
forms and their sum. -/
private theorem exists_finset_submodule_of_sum_unit_eq_one [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → Kˣ, (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        ∑ i, (x i : K) = 1 → ∃ W ∈ T, (fun i ↦ (x i : K)) ∈ W := by
  let Sfin := S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding
  let L : AbsoluteValue K ℝ → Option ι → _root_.Module.Dual K (ι → K) :=
    fun _ o ↦ o.elim (∑ i : ι, LinearMap.proj i) LinearMap.proj
  have hgp (v : AbsoluteValue K ℝ) :
      _root_.Module.Dual.IsGeneralPosition fun k : (univ : Finset (Option ι)) ↦ L v k := by
    rw [_root_.Module.Dual.isGeneralPosition_subtype_iff]
    intro s _ hs
    exact (TauCeti.Module.Dual.isGeneralPosition_option_elim_sum_proj (F := K)
      (ι := ι)).linearIndepOn hs
  have hlo (v : AbsoluteValue K ℝ) : (id v).LiesOver v := ⟨by ext; simp⟩
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_generalProd_le (K := K) (F := K)
    univ Sfin id (fun v _ ↦ hlo v.val) (fun v _ ↦ hlo v.val) (fun _ ↦ univ) L
    (fun v _ ↦ hgp v.val) (fun v _ ↦ hgp v.val) (ε := 1) zero_lt_one
  refine ⟨T, hT, fun x hx hsum ↦ ?_⟩
  have hne : (fun i ↦ (x i : K)) ≠ 0 := fun h ↦ by simp [h] at hsum
  exact hcov _ hne (generalProd_eq_mulHeight_rpow_of_sum_unit_eq_one S hx hsum).le

/-- Nondegenerate `S`-unit solutions of a weighted equation in at least two unknowns lie in
finitely many proper subspaces, obtained by absorbing nonzero coefficients into a larger set of
primes and pulling back the cover for `∑ y i = 1`. -/
private theorem exists_finset_submodule_of_isNondegenerateSolution [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (b : ι → K) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ z : ι → Kˣ, (∀ i, z i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
        IsNondegenerateSolution b (fun i ↦ (z i : K)) → ∃ W ∈ T, (fun i ↦ (z i : K)) ∈ W := by
  classical
  by_cases hb : ∀ i, b i ≠ 0
  · let u : ι → Kˣ := fun i ↦ Units.mk0 (b i) (hb i)
    obtain ⟨S', -, -, hmaps⟩ := exists_finset_superset_mapsTo_mul_of_isNondegenerateSolution
      (𝓞 K) S u
    obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_sum_unit_eq_one (ι := ι) S'
    let e : (ι → K) ≃ₗ[K] (ι → K) :=
      LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfUnit (u i)
    refine ⟨T.image fun W ↦ W.comap e.toLinearMap, ?_, fun z hz hsol ↦ ?_⟩
    · simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro W hW htop
      refine hT W hW ?_
      rw [← top_le_iff, ← LinearEquiv.range e, LinearMap.range_le_iff_comap]
      exact htop
    · have hz' := hmaps ⟨hz, by simpa [u] using hsol⟩
      obtain ⟨W, hW, hmem⟩ := hcov (u * z) hz'.1 (by simpa using hz'.2.sum_eq_one)
      refine ⟨W.comap e.toLinearMap, mem_image_of_mem _ hW, Submodule.mem_comap.mpr ?_⟩
      have he : e.toLinearMap (fun i ↦ (z i : K)) = fun i ↦ ((u * z) i : K) := by
        ext i
        simp [e, LinearEquiv.smulOfUnit, u]
      rw [he]
      exact hmem
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    exact ⟨∅, by simp, fun z _ hsol ↦ (hsol.ne_zero i (by simp [hi])).elim⟩

/-- **The unit equation in several variables** (Evertse; van der Poorten–Schlickewei;
Bombieri–Gubler, Theorem 7.4.2). For a finite set `S` of height-one primes of a number field `K`
and coefficients `a : ι → K`, only finitely many tuples `x : ι → Kˣ` of `S`-units are
nondegenerate solutions of `∑ i, a i * x i = 1`. -/
theorem finite_setOf_sum_unit_eq_one (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    {x : ι → Kˣ | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) ∧
      IsNondegenerateSolution a (fun i ↦ (x i : K))}.Finite :=
  finite_setOf_isNondegenerateSolution_of_subspaceCover
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K : Set Kˣ)
    (fun _ _ _ b ↦ exists_finset_submodule_of_isNondegenerateSolution S b) a

/-- **Bombieri–Gubler, Corollary 7.4.3.** Without nondegeneracy, there is a finite set `Φ ⊆ K`
such that every `S`-unit solution of `∑ i, a i * x i = 1` has some weighted coordinate
`a i * x i ∈ Φ`. -/
theorem exists_finite_forall_exists_mul_mem (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ,
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      ∑ i, a i * (x i : K) = 1 → ∃ i, a i * (x i : K) ∈ Φ :=
  exists_finite_forall_exists_mul_mem_of_finite_restrict fun I ↦
    finite_setOf_sum_unit_eq_one S (fun j : I ↦ a j)

/-- **Homogeneous form of Bombieri–Gubler, Corollary 7.4.3.** For the nondegenerate `S`-unit
solutions of the homogeneous unit equation `∑ i, a i * x i = 0`, every ratio `x i / x j` takes
only finitely many values. -/
theorem exists_finite_forall_div_mem (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K)
    (i j : ι) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ,
      (∀ k, x k ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) →
      IsNondegenerateHomogeneousSolution a (fun k ↦ (x k : K)) → (x i : K) / x j ∈ Φ := by
  classical
  let Γ := (S : Set (HeightOneSpectrum (𝓞 K))).unit K
  have hfin : {z : {k : ι // k ≠ j} → Γ | IsNondegenerateSolution
      (fun k : {k : ι // k ≠ j} ↦ -a k / a j) (fun k ↦ ((z k : Kˣ) : K))}.Finite := by
    refine Set.Finite.of_injOn (f := fun (z : {k : ι // k ≠ j} → Γ) k ↦ (z k : Kˣ)) ?_ ?_
      (finite_setOf_sum_unit_eq_one S fun k : {k : ι // k ≠ j} ↦ -a k / a j)
    · exact fun z hz ↦ ⟨fun k ↦ (z k).property, hz⟩
    · exact fun _ _ _ _ h ↦ funext fun k ↦ Subtype.ext (congrFun h k)
  refine ⟨_, Γ.finite_image_div_setOf_isNondegenerateHomogeneousSolution i j hfin,
    fun x hx hsol ↦ ⟨fun k ↦ ⟨x k, hx k⟩, hsol, rfl⟩⟩

/-- **The unit equation in finitely generated groups** (Evertse; van der Poorten–Schlickewei;
Bombieri–Gubler, Theorem 7.4.2). For a finitely generated subgroup `Γ ≤ Kˣ` of a number field `K`
and coefficients `a : ι → K`, only finitely many tuples `x : ι → Kˣ` with entries in `Γ` are
nondegenerate solutions of `∑ i, a i * x i = 1`. -/
theorem finite_setOf_isNondegenerateSolution_of_fg {Γ : Subgroup Kˣ} (hΓ : Γ.FG) (a : ι → K) :
    {x : ι → Kˣ | (∀ i, x i ∈ Γ) ∧ IsNondegenerateSolution a (fun i ↦ (x i : K))}.Finite := by
  obtain ⟨S, hS⟩ := Subgroup.FG.exists_finset_le_unit (𝓞 K) hΓ
  exact (finite_setOf_sum_unit_eq_one S a).subset fun _ ⟨hxΓ, hsol⟩ ↦ ⟨fun i ↦ hS (hxΓ i), hsol⟩

/-- Without nondegeneracy, for any finitely generated subgroup `Γ ≤ Kˣ` of a number field `K`,
there is a finite set `Φ ⊆ K` such that every solution of `∑ i, a i * x i = 1` in `Γ` has some
weighted coordinate `a i * x i ∈ Φ`. -/
theorem exists_finite_forall_exists_mul_mem_of_fg {Γ : Subgroup Kˣ} (hΓ : Γ.FG) (a : ι → K) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ, (∀ i, x i ∈ Γ) →
      ∑ i, a i * (x i : K) = 1 → ∃ i, a i * (x i : K) ∈ Φ := by
  obtain ⟨S, hS⟩ := Subgroup.FG.exists_finset_le_unit (𝓞 K) hΓ
  obtain ⟨Φ, hΦ, hmem⟩ := exists_finite_forall_exists_mul_mem S a
  exact ⟨Φ, hΦ, fun x hx hsum ↦ hmem x (fun i ↦ hS (hx i)) hsum⟩

/-- For any finitely generated subgroup `Γ ≤ Kˣ` of a number field `K` and the nondegenerate
solutions of `∑ i, a i * x i = 0` in `Γ`, every ratio `x i / x j` takes only finitely many
values. -/
theorem exists_finite_forall_div_mem_of_fg {Γ : Subgroup Kˣ} (hΓ : Γ.FG) (a : ι → K) (i j : ι) :
    ∃ Φ : Set K, Φ.Finite ∧ ∀ x : ι → Kˣ, (∀ k, x k ∈ Γ) →
      IsNondegenerateHomogeneousSolution a (fun k ↦ (x k : K)) → (x i : K) / x j ∈ Φ := by
  obtain ⟨S, hS⟩ := Subgroup.FG.exists_finset_le_unit (𝓞 K) hΓ
  obtain ⟨Φ, hΦ, hmem⟩ := exists_finite_forall_div_mem S a i j
  exact ⟨Φ, hΦ, fun x hx hsol ↦ hmem x (fun k ↦ hS (hx k)) hsol⟩

end TauCeti.NumberField

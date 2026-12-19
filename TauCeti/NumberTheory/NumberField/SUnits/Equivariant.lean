/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
public import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
public import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.SUnits.Lattice

/-!
# The equivariant `S`-unit theorem

Let `L` be a number field and `T` a set of finite places of `L`. For each infinite place of `L`
and each place of `T`, the logarithm of the normalised absolute value is an additive form on the
`T`-units of `L` (`TauCeti.NumberField.SUnit.placeLog`). When `T` is finite, by the product formula
these forms add up to zero (`TauCeti.NumberField.SUnit.sum_placeLog`), so they are linearly
dependent. Adding the coordinate of `ℤ` to each of them gives forms on `T`-units `× ℤ`
(`TauCeti.NumberField.SUnit.placeLogForm`), one for each place in `Z = InfinitePlace L ⊕ T`. By
Dirichlet's `S`-unit theorem these are linearly independent over `ℝ`
(`TauCeti.NumberField.SUnit.linearIndependent_placeLogForm`), and for finite `T` the `ℤ`-rank of
`T`-units `× ℤ` is `#Z` (`TauCeti.NumberField.SUnit.finrank_additive_unit_prod_int`).

When `L` is an extension of a number field `K` and `T` is the set of places of `L` above a set `S`
of finite places of `K`, the group `Aut(L/K)` permutes `Z` and acts on the `T`-units, and the
forms are permuted as `Z` is (`TauCeti.NumberField.SUnit.placeLogForm_smul`), `Aut(L/K)` acting
trivially on `ℤ`. For finite `S` these are the hypotheses on the lattice `T`-units `× ℤ` of the
count
`TauCeti.IsHigmanProjective.natCard_equivariant_addMonoidHom_torsion_le_ker_eq_natCard_equivariant`
of equivariant maps into a Higman-projective module, which thereby compares the `S`-units with the
permutation lattice on `Z`.

## Main definitions

* `TauCeti.NumberField.SUnit.placeLog T z`: the logarithm of the absolute value at the place `z`,
  weighted by the multiplicity at an infinite place, as an additive form on the `T`-units.
* `TauCeti.NumberField.SUnit.placeLogForm T z`: the form `(u, n) ↦ placeLog T z u + n` on
  `T`-units `× ℤ`.

## Main results

* `TauCeti.NumberField.SUnit.sum_placeLog`: the product formula, `∑ z, placeLog T z u = 0`.
* `TauCeti.NumberField.SUnit.linearIndependent_placeLogForm`: the forms `placeLogForm T z` are
  linearly independent over `ℝ`.
* `TauCeti.NumberField.SUnit.finrank_additive_unit_prod_int`: `T`-units `× ℤ` have `ℤ`-rank equal
  to the number of infinite places of `L` plus `#T`.
* `TauCeti.NumberField.SUnit.placeLog_smul`, `TauCeti.NumberField.SUnit.placeLogForm_smul`: the
  forms are `Aut(L/K)`-equivariant on the units above `S`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §§7, 11 (Dirichlet's `S`-unit theorem).
* The forms and their use follow `New.linearIndependent_sUnit_log`,
  `New.IsLargeLevel.dirichlet_fixedSUnits`
  (`src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean`) and
  `New.card_hom_lattice_eq_card_equivariant`
  (`src/Lib/ClassField/GaloisCohomology/TateIndexFormula.lean`) in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  NumberField.Units.dirichletUnitTheorem Module

namespace TauCeti.NumberField.SUnit

section Field

variable {L : Type*} [Field L] [NumberField L] (T : Set (HeightOneSpectrum (𝓞 L)))

/-- The logarithm of the absolute value of a `T`-unit at a place of `L`, as an additive form on the
`T`-units: at an infinite place `w` it is `mult w * log w(u)`, and at a place `v` of `T` it is
`log ‖u‖_v` for the normalised absolute value `NumberField.FinitePlace.mk v`. -/
def placeLog : InfinitePlace L ⊕ T → Additive (T.unit L) →+ ℝ :=
  Sum.elim
    (fun w ↦
      { toFun u := w.mult * Real.log (w ((u.toMul : Lˣ) : L))
        map_zero' := by simp
        map_add' u v := by simp [Real.log_mul, mul_add] })
    (fun v ↦
      { toFun u := Real.log (FinitePlace.mk v.val ((u.toMul : Lˣ) : L))
        map_zero' := by simp
        map_add' u v := by simp [Real.log_mul] })

@[simp]
theorem placeLog_inl (w : InfinitePlace L) (u : Additive (T.unit L)) :
    placeLog T (.inl w) u = w.mult * Real.log (w ((u.toMul : Lˣ) : L)) :=
  (rfl)

@[simp]
theorem placeLog_inr (v : T) (u : Additive (T.unit L)) :
    placeLog T (.inr v) u = Real.log (FinitePlace.mk v.val ((u.toMul : Lˣ) : L)) :=
  (rfl)

/-- The form `(u, n) ↦ placeLog T z u + n` on `T`-units `× ℤ`. Unlike the forms `placeLog T z`,
which add up to zero, these are linearly independent
(`TauCeti.NumberField.SUnit.linearIndependent_placeLogForm`). -/
def placeLogForm (z : InfinitePlace L ⊕ T) : Additive (T.unit L) × ℤ →+ ℝ :=
  (placeLog T z).comp (AddMonoidHom.fst _ _) + (Int.castAddHom ℝ).comp (AddMonoidHom.snd _ _)

@[simp]
theorem placeLogForm_apply (z : InfinitePlace L ⊕ T) (a : Additive (T.unit L) × ℤ) :
    placeLogForm T z a = placeLog T z a.1 + a.2 :=
  (rfl)

section Fintype

variable [Fintype T]

/-- The `T`-units are the units of the `S`-unit theory for the finite set `T.toFinset`. -/
private def unitEquivToFinset :
    T.unit L ≃* (↑T.toFinset : Set (HeightOneSpectrum (𝓞 L))).unit L :=
  MulEquiv.subgroupCongr (by rw [Set.coe_toFinset])

private theorem coe_unitEquivToFinset (u : T.unit L) :
    ((unitEquivToFinset T u : Lˣ)) = (u : Lˣ) :=
  (rfl)

/-- The places of `T` as elements of `T.toFinset`. -/
private def placeEquivToFinset : T ≃ T.toFinset :=
  Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm

omit [NumberField L] in
private theorem coe_placeEquivToFinset (v : T) :
    ((placeEquivToFinset T v : HeightOneSpectrum (𝓞 L))) = v :=
  (rfl)

omit [NumberField L] in
private theorem coe_placeEquivToFinset_symm (v : T.toFinset) :
    (((placeEquivToFinset T).symm v : HeightOneSpectrum (𝓞 L))) = v :=
  (rfl)

/-- The logarithmic embedding of the `T`-units, read at an infinite place other than `w₀` or at a
place of `T`. -/
private theorem logEmbedding_unitEquivToFinset (u : T.unit L) :
    logEmbedding T.toFinset (Additive.ofMul (unitEquivToFinset T u)) =
      Sum.elim (fun w ↦ placeLog T (.inl w.val) (Additive.ofMul u))
        (fun v ↦ placeLog T (.inr ((placeEquivToFinset T).symm v)) (Additive.ofMul u)) := by
  ext (w | v)
  · rw [logEmbedding_apply_inl, Sum.elim_inl, placeLog_inl, toMul_ofMul, coe_unitEquivToFinset]
  · rw [logEmbedding_apply_inr, Sum.elim_inr, placeLog_inr, toMul_ofMul, coe_unitEquivToFinset,
      coe_placeEquivToFinset_symm]

/-- **The product formula**: the logarithms of the absolute values of a `T`-unit at the infinite
places of `L` and at the places of `T` add up to zero. -/
theorem sum_placeLog (u : Additive (T.unit L)) : ∑ z, placeLog T z u = 0 := by
  have h := sum_mult_mul_log_add_sum_log_finitePlace T.toFinset (unitEquivToFinset T u.toMul)
  rw [Fintype.sum_sum_type]
  simp only [coe_unitEquivToFinset] at h
  rw [← Fintype.sum_equiv (placeEquivToFinset T) (fun v ↦ placeLog T (.inr v) u)
    (fun v ↦ Real.log (FinitePlace.mk v.val ((u.toMul : Lˣ) : L)))
    fun v ↦ by simp only [placeLog_inr, coe_placeEquivToFinset]] at h
  exact h

/-- A real linear combination of the forms `placeLog T z` that vanishes on every `T`-unit has
constant coefficients. -/
private theorem eq_of_sum_mul_placeLog_eq_zero {g : InfinitePlace L ⊕ T → ℝ}
    (hg : ∀ u, ∑ z, g z * placeLog T z u = 0) (z : InfinitePlace L ⊕ T) : g z = g (.inl w₀) := by
  classical
  -- the coefficients `g`, read on the index set of the logarithmic embedding
  let g' : ({w : InfinitePlace L // w ≠ w₀} ⊕ T.toFinset) → ℝ :=
    Sum.elim (fun w ↦ g (.inl w.val)) (fun v ↦ g (.inr ((placeEquivToFinset T).symm v)))
  let φ : logSpace T.toFinset →ₗ[ℝ] ℝ := ∑ i, (g' i - g (.inl w₀)) • LinearMap.proj i
  have hφ_apply (y : logSpace T.toFinset) : φ y = ∑ i, (g' i - g (.inl w₀)) * y i := by
    simp [φ]
  -- `φ` vanishes on the `S`-unit lattice, by the product formula
  have hφ : φ = 0 := by
    refine LinearMap.ext_on (unitLattice_span_eq_top T.toFinset) fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := mem_unitLattice_iff.1 hy
    obtain ⟨u, rfl⟩ := (unitEquivToFinset T).surjective x
    have hsum := sum_logEmbedding T.toFinset (unitEquivToFinset T u)
    rw [logEmbedding_unitEquivToFinset, coe_unitEquivToFinset] at hsum
    have hu := hg (Additive.ofMul u)
    rw [Fintype.sum_sum_type, Fintype.sum_eq_add_sum_subtype_ne _ w₀,
      ← (placeEquivToFinset T).symm.sum_comp] at hu
    rw [LinearMap.zero_apply, hφ_apply, logEmbedding_unitEquivToFinset]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, g', placeLog_inl,
      toMul_ofMul] at hu ⊢
    linarith
  -- evaluating `φ` at the coordinate vectors gives the claim
  have hg' (i) : g' i = g (.inl w₀) := by
    have := congrArg (· (Pi.single i 1)) hφ
    simpa [hφ_apply, Pi.single_apply, sub_eq_zero] using this
  rcases z with w | v
  · by_cases hw : w = w₀
    · rw [hw]
    · exact hg' (.inl ⟨w, hw⟩)
  · simpa [g'] using hg' (.inr (placeEquivToFinset T v))

/-- Over `ℤ`, adding a factor `ℤ` raises the rank by one; `M` need not be free. This is
`TauCeti.rank_prod_of_hasRankNullity` with `ℤ` lifted to the universe of `M`. -/
private theorem rank_prod_int (M : Type*) [AddCommGroup M] :
    Module.rank ℤ (M × ℤ) = Module.rank ℤ M + 1 := by
  rw [← ((LinearEquiv.refl ℤ M).prodCongr ULift.moduleEquiv).rank_eq,
    rank_prod_of_hasRankNullity, rank_ulift, rank_self, Cardinal.lift_one]

/-- **The `S`-unit theorem, rank of `T`-units `× ℤ`**: it is the number of infinite places of `L`
and places of `T`, the number of the forms `placeLogForm T z`. -/
theorem finrank_additive_unit_prod_int :
    finrank ℤ (Additive (T.unit L) × ℤ) = Fintype.card (InfinitePlace L ⊕ T) := by
  have hrank : finrank ℤ (Additive (T.unit L)) + 1 = Fintype.card (InfinitePlace L ⊕ T) := by
    rw [finrank_sUnits_numberField, Units.rank, Fintype.card_sum, Nat.card_eq_fintype_card]
    have := Fintype.card_pos (α := InfinitePlace L)
    omega
  rw [← hrank]
  refine Module.finrank_eq_of_rank_eq ?_
  rw [rank_prod_int, Nat.cast_add, Module.finrank_eq_rank, Nat.cast_one]

end Fintype

/-- The case of `TauCeti.NumberField.SUnit.linearIndependent_placeLogForm` for finite `T`. -/
private theorem linearIndependent_placeLogForm_of_finite [Finite T] :
    LinearIndependent ℝ fun z ↦ ⇑(placeLogForm T z) := by
  have := Fintype.ofFinite T
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hval (a : Additive (T.unit L) × ℤ) : ∑ z, g z * placeLogForm T z a = 0 := by
    simpa using congrFun hg a
  have hconst := eq_of_sum_mul_placeLog_eq_zero T (g := g) fun u ↦ by simpa using hval (u, 0)
  have hsum : ∑ z, g z = 0 := by simpa using hval (0, 1)
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] at hsum
  intro z
  rw [hconst, hsum]

/-- **The `S`-unit theorem, linear independence**: the forms
`(u, n) ↦ placeLog T z u + n`, for `z` an infinite place of `L` or a place of `T`, are linearly
independent over `ℝ`. -/
theorem linearIndependent_placeLogForm : LinearIndependent ℝ fun z ↦ ⇑(placeLogForm T z) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  -- the finitely many places of `T` that the combination uses
  let T₀ : Set (HeightOneSpectrum (𝓞 L)) := {v | ∃ h : v ∈ T, .inr ⟨v, h⟩ ∈ s}
  have hT₀ : T₀ ⊆ T := fun _ ⟨h, _⟩ ↦ h
  have : Fintype T₀ := by
    refine Set.Finite.fintype (((s.finite_toSet.preimage
      (Sum.inr_injective (α := InfinitePlace L) (β := T)).injOn).image Subtype.val).subset ?_)
    rintro v ⟨h, hv⟩
    exact ⟨⟨v, h⟩, hv, rfl⟩
  let ι : Additive (T₀.unit L) →+ Additive (T.unit L) :=
    MonoidHom.toAdditive (Subgroup.inclusion (Set.unit_mono L hT₀))
  let j : InfinitePlace L ⊕ T₀ → InfinitePlace L ⊕ T := Sum.map id (Set.inclusion hT₀)
  have hj : Function.Injective j :=
    Sum.map_injective.2 ⟨Function.injective_id, Set.inclusion_injective hT₀⟩
  have hform (z : InfinitePlace L ⊕ T₀) (a : Additive (T₀.unit L) × ℤ) :
      placeLogForm T (j z) (ι a.1, a.2) = placeLogForm T₀ z a := by
    rcases z with w | v <;> simp [j, ι]
  have hrange (x) (hx : x ∈ s) : x ∈ Set.range j := by
    rcases x with w | ⟨v, h⟩
    · exact ⟨.inl w, rfl⟩
    · exact ⟨.inr ⟨v, h, hx⟩, rfl⟩
  -- the combination, read on the `T₀`-units, is a combination of the forms of `T₀`
  have h₀ := Fintype.linearIndependent_iff.1 (linearIndependent_placeLogForm_of_finite T₀)
    (fun z ↦ if j z ∈ s then g (j z) else 0) <| by
      ext a
      have hga := congrFun hg (ι a.1, a.2)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hga ⊢
      refine Eq.trans ?_ hga
      simp only [ite_mul, zero_mul, ← hform]
      rw [← Finset.sum_filter, ← Finset.sum_preimage j s hj.injOn _
        fun x hx hx' ↦ absurd (hrange x hx) hx']
      congr 1
      ext z
      simp
  obtain ⟨z, rfl⟩ := hrange i hi
  simpa [hi] using h₀ z

end Field

section Galois

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Set (HeightOneSpectrum (𝓞 K)))

omit [NumberField K] in
/-- The Galois action on a unit above `S`, read in `L`. -/
private theorem coe_toMul_smul (σ : L ≃ₐ[K] L)
    (u : Additive ((primesAbove (𝓞 K) (𝓞 L) S).unit L)) :
    (((σ • u).toMul : Lˣ) : L) = σ ((u.toMul : Lˣ) : L) := by
  simp

omit [NumberField K] [NumberField L] in
/-- The multiplicity of an infinite place is invariant under `Aut(L/K)`: `σ • w` is real exactly
when `w` is. -/
private theorem mult_smul (σ : L ≃ₐ[K] L) (w : InfinitePlace L) : (σ • w).mult = w.mult := by
  rw [mult, mult, isReal_smul_iff]

/-- **Equivariance**: the logarithm at a translated place of a Galois translate of a unit above
`S` is the logarithm at the original place. -/
@[simp]
theorem placeLog_smul (σ : L ≃ₐ[K] L) (z : InfinitePlace L ⊕ primesAbove (𝓞 K) (𝓞 L) S)
    (u : Additive ((primesAbove (𝓞 K) (𝓞 L) S).unit L)) :
    placeLog _ (σ • z) (σ • u) = placeLog _ z u := by
  rcases z with w | v
  · simp [mult_smul]
  · rw [Sum.smul_inr, placeLog_inr, placeLog_inr, coe_toMul_smul,
      finitePlace_mk_apply_eq_of_asIdeal_eq_smul σ
        (asIdeal_smul_primesAbove_ringOfIntegers K L S σ v)]

/-- **Equivariance**: the forms `placeLogForm` on units above `S` are permuted by `Aut(L/K)` as the
places are, `Aut(L/K)` acting trivially on `ℤ`. -/
theorem placeLogForm_smul (σ : L ≃ₐ[K] L) (z : InfinitePlace L ⊕ primesAbove (𝓞 K) (𝓞 L) S)
    (u : Additive ((primesAbove (𝓞 K) (𝓞 L) S).unit L)) (n : ℤ) :
    placeLogForm _ (σ • z) (σ • u, n) = placeLogForm _ z (u, n) := by
  simp only [placeLogForm_apply, placeLog_smul]

end Galois

end TauCeti.NumberField.SUnit

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Coproducts
import TauCeti.Algebra.AlgebraicGroup.Torus.DualAction
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
import TauCeti.NumberTheory.Padics.UnitsCharacter
import TauCeti.RepresentationTheory.Langlands.LHom.BaseChange
import TauCeti.RepresentationTheory.Langlands.LHom.Diagonalizable
import TauCeti.RepresentationTheory.Langlands.LHom.MultiplicativeGroup
import TauCeti.RepresentationTheory.Langlands.LHom.Profinite
import TauCeti.RepresentationTheory.Langlands.LHom.Unipotent.Padic
import TauCeti.RepresentationTheory.Langlands.LHom.Weil.Global
import TauCeti.RepresentationTheory.Langlands.LHom.Weil.Local
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-!
# Checks for L-homomorphisms

Checks for the L-homomorphisms `(f, a)` between L-groups over a topological group `W`.

* From the L-group of the trivial group to that of `GL₁` they are the continuous characters
  `W → Eˣ`. All are admissible in characteristic zero. If `W` is profinite and `E = ℂ`, they have
  finite order. For `E = ℚ_[p]` and the absolute Galois group of `ℚ` they need not have finite
  order: the `p`-adic cyclotomic character does not.
* For the dual group of a nonsplit torus of rank one, for example the norm-one torus of `ℂ/ℝ`, and
  coefficients of characteristic two, the identity takes some element `(1, w)` to an element that is
  not semisimple. So admissibility is defined only in characteristic zero.
* Over a finite field `E` with `q` elements, `z ↦ z ^ q` and the identity of `GL₁` give the same
  point homomorphism, but their base changes to extension fields are different. So `f` is not
  determined by the point homomorphism, and it must be part of the data.
* Over `ℂ`, the continuous homomorphism `(z, w) ↦ (conj z, w)` is not the point homomorphism of an
  L-homomorphism, because complex conjugation is not algebraic.
* If `W` is nontrivial, a homomorphism with trivial component in `W`, such as `(z, w) ↦ (z, 1)`, is
  not the point homomorphism of an L-homomorphism, because it does not lie over `W`.
* Inflation from the absolute Galois group of a nonarchimedean local field or a number field to its
  Weil group is injective on L-homomorphisms, and the inflations of L-homomorphisms with complex
  coefficients are admissible.
* Over the Weil group of a nonarchimedean local field or a number field, the L-homomorphism
  `w ↦ (!![1, log ‖w‖; 0, 1], w)` with complex coefficients is not admissible.
* With coefficients in the algebraic closure of `ℚ_[p]`, the L-homomorphism
  `w ↦ (!![1, log χ(w); 0, 1], w)` over the absolute Galois group of `ℚ` is not admissible, where
  `χ` is the cyclotomic character.

## References

* A. Borel, *Automorphic L-functions*, §§9, 15.1.
-/

namespace TauCeti.Langlands.LHom.Checks

open CategoryTheory SemidirectProduct WithConv TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup
open _root_.CommHopfAlgCat (of)

universe u

variable {W : Type*} [Group W] [TopologicalSpace W]

section Characters

/-- In characteristic zero the L-homomorphism of every character is admissible. -/
example {E : Type u} [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalSemiring E]
    {A : _root_.CommHopfAlgCat.{u} E} {σ : W →* Aut A} (hA : Limits.IsTerminal A)
    (χ : W →ₜ* Eˣ) : ((characterEquiv (σ := σ) hA).symm χ).IsAdmissible :=
  isAdmissible_of_diagonalizable _

/-- For a compact nonarchimedean group `W`, for example a profinite group such as an absolute Galois
group, and complex coefficients, the characters have finite order. -/
example [CompactSpace W] [NonarchimedeanGroup W]
    {A : _root_.CommHopfAlgCat ℂ} {σ : W →* Aut A} (hA : Limits.IsTerminal A)
    (φ : LHom σ (1 : W →* Aut (of ℂ (MonoidAlgebra ℂ (Multiplicative ℤ))))) :
    IsOfFinOrder (characterEquiv hA φ) :=
  (characterEquiv hA φ).isOfFinOrder_of_nonarchimedean (hasNoSmallSubgroups_units ℂ)

/-- For `p`-adic coefficients the characters of a profinite group need not have finite order: the
`p`-adic cyclotomic character of `ℚ` does not. -/
example (p : ℕ) [Fact p.Prime] :
    ∃ φ : LHom (1 : Field.absoluteGaloisGroup ℚ →* Aut (of ℚ_[p] ℚ_[p]))
        (1 : Field.absoluteGaloisGroup ℚ →*
          Aut (of ℚ_[p] (MonoidAlgebra ℚ_[p] (Multiplicative ℤ)))),
      ¬ IsOfFinOrder (characterEquiv _root_.CommHopfAlgCat.isTerminalSelf φ) := by
  refine ⟨(characterEquiv _root_.CommHopfAlgCat.isTerminalSelf).symm
    ((padicIntUnitsInclusion p).comp (continuousLocalCyclotomicCharacter p ℚ)), ?_⟩
  rw [Equiv.apply_symm_apply, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  obtain ⟨σ, hσ⟩ := exists_forall_localCyclotomicCharacter_zpow_ne_one p ℚ
  refine hσ n (by lia) <| Function.LeftInverse.injective (g := padicUnitPart p)
    padicUnitPart_padicIntUnitsInclusion ?_
  simpa using DFunLike.congr_fun h σ

end Characters

section Inflation

universe v

variable {E : Type v} [CommRing E] [TopologicalSpace E] [T2Space E]
  {A B : _root_.CommHopfAlgCat.{v} E}

/-- Inflation to the Weil group of a nonarchimedean local field is injective. -/
example (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (σ : Field.absoluteGaloisGroup K →* Aut A) (τ : Field.absoluteGaloisGroup K →* Aut B) :
    Function.Injective fun φ : LHom σ τ ↦
      φ.comap ⟨ClassFieldTheory.weilToAbsolute K, ClassFieldTheory.continuous_weilToAbsolute K⟩ :=
  comap_injective (ClassFieldTheory.denseRange_weilToAbsolute K)

/-- Inflation to the Weil group of a number field is injective. -/
example (K : Type) [Field K] [NumberField K] (σ : AbsoluteGaloisGroup K →* Aut A)
    (τ : AbsoluteGaloisGroup K →* Aut B) :
    Function.Injective fun φ : LHom σ τ ↦ φ.comap (ClassFieldTheory.globalWeilToAbsolute K) :=
  comap_injective (ClassFieldTheory.denseRange_globalWeilToAbsolute K)

/-- With complex coefficients, inflations to the Weil group of a nonarchimedean local field are
admissible. -/
example (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {A B : _root_.CommHopfAlgCat ℂ} [Algebra.FiniteType ℂ B]
    {σ : Field.absoluteGaloisGroup K →* Aut A} {τ : Field.absoluteGaloisGroup K →* Aut B}
    [Finite τ.range] [Finite (τ.comp (ClassFieldTheory.weilToAbsolute K)).range] (φ : LHom σ τ) :
    (φ.comap ⟨ClassFieldTheory.weilToAbsolute K,
      ClassFieldTheory.continuous_weilToAbsolute K⟩).IsAdmissible :=
  (isAdmissible_of_compactSpace φ).comap

/-- With complex coefficients, inflations to the Weil group of a number field are admissible. -/
example (K : Type) [Field K] [NumberField K] {A B : _root_.CommHopfAlgCat ℂ}
    [Algebra.FiniteType ℂ B] {σ : AbsoluteGaloisGroup K →* Aut A}
    {τ : AbsoluteGaloisGroup K →* Aut B} [Finite τ.range]
    [Finite (τ.comp (ClassFieldTheory.globalWeilToAbsolute K :
      ClassFieldTheory.GlobalWeilGroup K →* AbsoluteGaloisGroup K)).range]
    (φ : LHom σ τ) : (φ.comap (ClassFieldTheory.globalWeilToAbsolute K)).IsAdmissible :=
  (isAdmissible_of_compactSpace φ).comap

end Inflation

section Unipotent

open scoped NNReal

/-- **The logarithm of the local norm.** Over the Weil group of a nonarchimedean local field, the
L-homomorphism with complex coefficients and crossed cocycle `w ↦ !![1, log ‖w‖; 0, 1]` is not
admissible. -/
example (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ φ : LHom (1 : ClassFieldTheory.WeilGroup K →* Aut (of ℂ ℂ))
        (1 : ClassFieldTheory.WeilGroup K →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)),
      (∀ w, (GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1, (Real.log (ClassFieldTheory.weilAbsNorm K w : ℝˣ) : ℂ); 0, 1]) ∧
      ¬ φ.IsAdmissible := by
  refine ⟨ofUnipotent 1 rfl (GeneralLinear.rootSubgroupCoordinateMap (zero_ne_one' (Fin 2))) _,
    fun w ↦ ?_, not_isAdmissible_ofUnipotent_weilUnramifiedCharacter_log_natCard 1 rfl
      (GeneralLinear.rootSubgroupCoordinateMap_surjective _)⟩
  rw [pointsMulEquiv_ofUnipotent_cocycle, ← upperRightHom_eq_transvectionUnit,
    ClassFieldTheory.weilUnramifiedCharacter_log_natCard_apply]
  simp

/-- **The logarithm of the global norm.** Over the Weil group of a number field, the
L-homomorphism with complex coefficients and crossed cocycle `w ↦ !![1, log ‖w‖; 0, 1]` is not
admissible. -/
example (K : Type) [Field K] [NumberField K] :
    ∃ φ : LHom (1 : ClassFieldTheory.GlobalWeilGroup K →* Aut (of ℂ ℂ))
        (1 : ClassFieldTheory.GlobalWeilGroup K →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ 2)),
      (∀ w, (GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1, (Real.log (ClassFieldTheory.relativeGlobalWeilAbsNorm K K
          ((Algebra.ofId K (SeparableClosure K)).globalWeilToRelative w) : ℝ≥0) : ℂ); 0, 1]) ∧
      ¬ φ.IsAdmissible := by
  refine ⟨ofUnipotent 1 rfl (GeneralLinear.rootSubgroupCoordinateMap (zero_ne_one' (Fin 2)))
    ((nnrealLogUnitsHom ℂ).comp ((ClassFieldTheory.continuousRelativeGlobalWeilAbsNorm K K).comp
      (Algebra.ofId K (SeparableClosure K)).globalWeilToRelative)), fun w ↦ ?_,
    not_isAdmissible_ofUnipotent_relativeGlobalWeilAbsNorm 1 rfl
      (GeneralLinear.rootSubgroupCoordinateMap_surjective _) _
      (AlgHom.isOpenQuotientMap_globalWeilToRelative _).surjective⟩
  rw [pointsMulEquiv_ofUnipotent_cocycle, ← upperRightHom_eq_transvectionUnit]
  simp

/-- **The logarithm of the cyclotomic character.** With coefficients in the algebraic closure of
`ℚ_[p]`, the L-homomorphism over the absolute Galois group of `ℚ` with crossed cocycle
`w ↦ !![1, log χ(w); 0, 1]` is not admissible. -/
example (p : ℕ) [Fact p.Prime] :
    ∃ φ : LHom (1 : Field.absoluteGaloisGroup ℚ →* Aut (of (PadicAlgCl p) (PadicAlgCl p)))
        (1 : Field.absoluteGaloisGroup ℚ →*
          Aut (GeneralLinear.coordinateHopfAlgebra (PadicAlgCl p) 2)),
      (∀ w, (GeneralLinear.pointsMulEquiv 2 (φ.cocycle w) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) =
        !![1, algebraMap ℚ_[p] _ (padicUnitLog p (localCyclotomicCharacter p ℚ w)); 0, 1]) ∧
      ¬ φ.IsAdmissible := by
  refine ⟨ofUnipotent 1 rfl (GeneralLinear.rootSubgroupCoordinateMap (zero_ne_one' (Fin 2)))
    ((padicUnitLogHom p _).comp (continuousLocalCyclotomicCharacter p ℚ)), fun w ↦ ?_,
    not_isAdmissible_ofUnipotent_localCyclotomicCharacter_of_numberField 1 rfl
      (GeneralLinear.rootSubgroupCoordinateMap_surjective _)⟩
  rw [pointsMulEquiv_ofUnipotent_cocycle, ← upperRightHom_eq_transvectionUnit]
  simp

end Unipotent

section CharTwo

/-- In characteristic two the identity can fail the condition for admissibility: for a nonsplit
torus of rank one, some `w` acts on the dual group by inversion, and `(1, w)` is not semisimple. -/
example {k : Type u} [Field k] {T : TorusCommHopfAlgCat k}
    (hT : Module.finrank ℤ (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (TorusCommHopfAlgCat.toMultiplicativeTypeCommHopfAlgCat T)) ≤ 1)
    (hs : ¬ splitTorusCommHopfAlgProperty k T.obj) {E : Type u} [Field E] [CharP E 2]
    [TopologicalSpace E] [IsTopologicalSemiring E] :
    ∃ w, ¬ LGroup.IsSemisimple ((LHom.id (T.dualAction E)).pointHom (inr w)) := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (mt (T.dualAction_eq_one_iff (R := E)).1 hs)
  have h : orderOf (T.dualAction E w) = 2 := by
    refine orderOf_eq_prime ?_ hw
    rw [← map_pow]
    refine MonoidHom.mem_ker.1 (TorusCommHopfAlgCat.mem_ker_dualAction_iff.2 fun y ↦ ?_)
    rw [MultiplicativeTypeCommHopfAlgCat.cocharacterLattice_smul_def,
      TorusCommHopfAlgCat.cocharacterGaloisRepresentation_eq_dualSign_smul hT, map_pow,
      Int.units_sq, Units.val_one, one_smul]
  refine ⟨w, ?_⟩
  rw [pointHom_id, ContinuousMonoidHom.coe_id, id, LGroup.isSemisimple_inr_iff, h, not_not]
  exact CharTwo.two_eq_zero

end CharTwo

section MultiplicativeGroup

/-- Over a finite field with `q` elements, `(z ↦ z ^ q, 1)` and `(id, 1)` have the same point
homomorphism, but different base changes to every extension field. -/
example (E : Type u) [Field E] [Finite E] [TopologicalSpace E] [IsTopologicalSemiring E]
    (E' : Type u) [Field E'] [TopologicalSpace E'] [IsTopologicalSemiring E'] [Algebra E E']
    [ContinuousSMul E E'] :
    ∃ φ : LHom (1 : W →* Aut (of E (MonoidAlgebra E (Multiplicative ℤ)))) 1,
      φ.cocycle = 1 ∧ φ.pointHom = (LHom.id 1).pointHom ∧
        φ.baseChange E' ≠ (LHom.id 1).baseChange E' := by
  have := Fintype.ofFinite E
  let φ : LHom (1 : W →* Aut (of E (MonoidAlgebra E (Multiplicative ℤ)))) 1 :=
    multiplicativeGroupEquiv.symm (Nat.card E, 1)
  refine ⟨φ, CrossedCocycle.ext fun w ↦ by
    rw [multiplicativeGroupEquiv_symm_cocycle_apply]; simp, ContinuousMonoidHom.ext fun x ↦
    SemidirectProduct.ext ?_ (by simp), fun h ↦ ?_⟩
  · refine (unitsContinuousMulEquiv E E).injective (Units.ext ?_)
    rw [unitsContinuousMulEquiv_pointHom_left, Equiv.apply_symm_apply, zpow_natCast]
    simp [FiniteField.pow_card]
  · have h₁ : φ.hom = (LHom.id 1).hom := congrArg LHom.hom ((baseChange_inj E').mp h)
    have h₂ := ofAdd_multiplicativeGroupEquiv_fst φ
    rw [h₁, Equiv.apply_symm_apply] at h₂
    have h₃ : (Nat.card E : ℤ) = 1 := by simpa using h₂
    exact Finite.one_lt_card.ne' (by exact_mod_cast h₃)

/-- Over `ℂ` the map `(z, w) ↦ (conj z, w)` is a continuous homomorphism over `W`, but it is not the
point homomorphism of an L-homomorphism. -/
example : ∃ ρ : LGroup (1 : W →* Aut (of ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)))) ℂ →ₜ*
      LGroup (1 : W →* Aut (of ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)))) ℂ,
    (∀ x, (ρ x).right = x.right) ∧
      (∀ x, unitsContinuousMulEquiv ℂ ℂ (ρ x).left = star (unitsContinuousMulEquiv ℂ ℂ x.left)) ∧
        ∀ φ : LHom (1 : W →* Aut (of ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)))) 1,
          φ.pointHom ≠ ρ := by
  let e := unitsContinuousMulEquiv ℂ ℂ
  let c : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ : ℂ →* ℂ)
  have hc : Continuous c := Continuous.units_map _ Complex.continuous_conj
  let f := (e.symm.toMulEquiv.toMonoidHom.comp c).comp e.toMulEquiv.toMonoidHom
  let ρ : LGroup (1 : W →* Aut (of ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)))) ℂ →ₜ*
      LGroup (1 : W →* Aut (of ℂ (MonoidAlgebra ℂ (Multiplicative ℤ)))) ℂ :=
    ⟨SemidirectProduct.map f (.id W) fun w ↦ by ext; simp, SemidirectProduct.continuous_map
      (e.symm.continuous.comp (hc.comp e.continuous)) continuous_id⟩
  have hρ x : e (ρ x).left = star (e x.left) := by
    ext
    simp [ρ, f, c, e]
  refine ⟨ρ, fun x ↦ by simp [ρ], hρ, fun φ hφ ↦ ?_⟩
  -- If `φ` is `(n, χ)`, then `z ^ n = conj z` for all units `z`.
  have h (z : ℂˣ) : (z : ℂ) ^ (multiplicativeGroupEquiv φ).fst = star (z : ℂ) := by
    have := hρ (inl (e.symm z))
    rw [← hφ, unitsContinuousMulEquiv_pointHom_left] at this
    simpa [e] using congrArg Units.val this
  -- The value at `2` shows that `n = 1`, but conjugation does not fix `i`.
  have h₂ : (2 : ℝ) ^ (multiplicativeGroupEquiv φ).fst = 2 ^ (1 : ℤ) :=
    Complex.ofReal_injective (by simpa using h (Units.mk0 2 two_ne_zero))
  have hI := h (Units.mk0 Complex.I Complex.I_ne_zero)
  rw [zpow_right_injective₀ two_pos (by norm_num) h₂] at hI
  norm_num [Complex.ext_iff] at hI

/-- If `W` is nontrivial, a homomorphism such as `(z, w) ↦ (z, 1)`, whose component in `W` is
trivial, is not the point homomorphism of an L-homomorphism. -/
example {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E] [Nontrivial W]
    {A B : _root_.CommHopfAlgCat.{u} E} {σ : W →* Aut A} {τ : W →* Aut B}
    (φ : LHom σ τ) (ρ : LGroup σ E →ₜ* LGroup τ E) (hρ : ∀ x, (ρ x).right = 1) :
    φ.pointHom ≠ ρ := by
  rintro rfl
  obtain ⟨w, hw⟩ := exists_ne (1 : W)
  exact hw (by simpa using hρ (inr w))

end MultiplicativeGroup

end TauCeti.Langlands.LHom.Checks

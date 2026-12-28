/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.BaseChange
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.OperCharacter

/-!
# The critical categories of families of opers

Let `L` be a finite-dimensional Lie algebra over a field `K` of characteristic zero, with
nondegenerate Killing form, and let `Û` be its completed enveloping algebra at the critical level.
Suppose that the Segal--Sugawara modes `Sₙ` topologically generate the center `Z` of `Û`, as they do
when `L` is isomorphic to `sl₂`. A family of `PGL₂`-opers on the punctured disc over a commutative
`K`-algebra `R`, in canonical form, is a Laurent series `q` over `R`, and has a central character
`χ_q : Z → R` (`TauCeti.CurrentAlgebra.operCentralCharacter`).

This file studies the category `C_R(q)` of the modules over `R ⊗[K] Û` which are discrete over `Û`
and on which `Z` acts through `χ_q`. Membership is a condition on the modes alone: `1 ⊗ Sₙ` acts by
the scalar `(dim L / 6) q_{-n-2}` of `R`. Base change along `f : R → S` carries `C_R(q)` to
`C_S(f q)`, and for the constant family of an oper `q` over `K` the category `C_R(q)` consists of
the modules whose underlying `Û`-module lies in the critical category of `q`. If some coefficient of
`q - q'` is a unit, for instance if `R` is local and `q` and `q'` are different modulo the maximal
ideal, then `C_R(q)` and `C_R(q')` have only the zero modules in common.

## Main definitions

* `TauCeti.CurrentAlgebra.relativeOperModules`: the modules in `C_R(q)`.

## Main results

* `TauCeti.CurrentAlgebra.relativeOperModules_iff_sugawaraMode_smul`: membership in terms of the
  Segal--Sugawara modes.
* `TauCeti.CurrentAlgebra.relativeOperModules_moduleCatBaseChange`: base change in `R`.
* `TauCeti.CurrentAlgebra.relativeOperModules_map_ofId_iff`: constant families.
* `TauCeti.CurrentAlgebra.subsingleton_of_relativeOperModules`: disjointness.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules at the critical level over a base mapping to the space of
  opers.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.3 for the center and its characters, and §10.1 for the categories attached to opers.
-/

public section

noncomputable section

open CategoryTheory
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

namespace TauCeti.CurrentAlgebra

universe w u

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] [Nontrivial L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K L)
  (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

section

variable {R : Type*} [CommRing R] [Algebra K R]

/-- **The critical category `C_R(q)` of a family of `PGL₂`-opers** with coordinate `q ∈ R⸨X⸩`: the
modules over `R ⊗[K] Û` which are discrete over `Û` and on which the center of `Û` acts through the
central character `χ_q` with values in `R`. -/
abbrev relativeOperModules (q : R⸨X⸩) : ObjectProperty (ModuleCat.{w} (R ⊗[K] Û)) :=
  relativeDiscreteCentralCharacterModules (operCentralCharacter h hs q)

/-- **The critical category of a family of opers in terms of the Segal--Sugawara modes**: a module
over `R ⊗[K] Û` which is discrete over `Û` lies in `C_R(q)` exactly when `1 ⊗ Sₙ` acts by the scalar
`(dim L / 6) q_{-n-2}` for all `n`. -/
theorem relativeOperModules_iff_sugawaraMode_smul (q : R⸨X⸩) (M : ModuleCat.{w} (R ⊗[K] Û)) :
    relativeOperModules h hs q M ↔ relativeDiscreteModules K Û R M ∧
      ∀ (n : ℤ) (m : M), ((1 : R) ⊗ₜ[K] sugawaraMode Φ hΦ hΦs a n) • m =
        ((Module.finrank K L / 6 : K) • q.coeff (-n - 2)) • m := by
  rw [relativeOperModules, relativeDiscreteCentralCharacterModules_iff]
  refine and_congr_right fun hM ↦ ?_
  -- The statement does not involve a topology on `R`; the discrete one makes `χ_q` continuous.
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [relativeCentralCharacterModules_iff_of_dense_adjoin (continuous_operCentralCharacter h hs q)
    (dense_adjoin_range_sugawaraMode hs) hM, Set.forall_mem_range]
  simp

/-- If some coefficient of `q - q'` is a unit of `R`, then only the zero modules lie both in
`C_R(q)` and in `C_R(q')`. -/
theorem subsingleton_of_relativeOperModules {q q' : R⸨X⸩} {j : ℤ}
    (hj : IsUnit (q.coeff j - q'.coeff j)) {M : ModuleCat.{w} (R ⊗[K] Û)}
    (hM : relativeOperModules h hs q M) (hM' : relativeOperModules h hs q' M) :
    Subsingleton M := by
  have hL : (Module.finrank K L / 6 : K) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (by norm_num)
  refine subsingleton_of_relativeCentralCharacterModules
    ((relativeDiscreteCentralCharacterModules_iff _ M).1 hM).2
    ((relativeDiscreteCentralCharacterModules_iff _ M).1 hM').2
    (z := criticalSugawaraMode hΦ hΦs h (-j - 2)) ?_
  rw [operCentralCharacter_criticalSugawaraMode, operCentralCharacter_criticalSugawaraMode,
    ← smul_sub, show -(-j - 2) - 2 = j by ring]
  exact hj.smul (Units.mk0 _ hL)

/-- For the constant family of an oper `q` over `K`, a module over `R ⊗[K] Û` lies in the critical
category exactly when its underlying `Û`-module lies in the critical category of `q`. -/
theorem relativeOperModules_map_ofId_iff (q : K⸨X⸩) (M : ModuleCat.{w} (R ⊗[K] Û)) :
    relativeOperModules h hs (q.map (Algebra.ofId K R)) M ↔
      discreteCentralCharacterModules (operCentralCharacter h hs q)
        ((ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight : Û →ₐ[K] R ⊗[K] Û).toRingHom).obj M) := by
  rw [relativeOperModules, operCentralCharacter_map,
    relativeDiscreteCentralCharacterModules_ofId_comp_iff]

end

/-- **Base change of the critical categories**: for a homomorphism `f : R → S` of `K`-algebras, the
base change of a module in `C_R(q)` lies in `C_S(f q)`. -/
theorem relativeOperModules_moduleCatBaseChange {R S : CommAlgCat.{u} K} (f : R ⟶ S) {q : R⸨X⸩}
    {M : ModuleCat.{u} (R ⊗[K] Û)} (hM : relativeOperModules h hs q M) :
    relativeOperModules h hs (q.map f.hom) ((CommAlgCat.moduleCatBaseChange Û f).obj M) := by
  rw [relativeOperModules, operCentralCharacter_map]
  exact CommAlgCat.relativeDiscreteCentralCharacterModules_moduleCatBaseChange f hM

end TauCeti.CurrentAlgebra

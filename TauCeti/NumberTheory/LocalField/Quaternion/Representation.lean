/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.FiniteDimensional
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Representations of a quaternion division algebra over a local field

Let `D = ℍ[K,a,b,c]` be a quaternion division algebra over a nonarchimedean local field `K`, of any
characteristic. The group `Dˣ` is compact modulo the powers of a uniformizer of `K`, so its
irreducible smooth representations are finite-dimensional, over any field, and have a character
`u ↦ tr ρ(u)` in the elementary sense.

Let now `D` be central and the coefficients algebraically closed. The regular elliptic elements of
`Dˣ`, whose reduced characteristic polynomial is irreducible and separable, are dense. The local
Jacquet–Langlands correspondence relates `ρ` to a representation of `GL₂(K)` by an identity
`Θ(g) = -tr ρ(u)` at matching regular elliptic elements `u ∈ Dˣ` and `g ∈ GL₂(K)`. The results below
show what such an identity says about `ρ`, for an arbitrary function `Θ` on `GL₂(K)`: it determines
`ρ` up to equivalence, and it determines the central character of `ρ`.

## Main results

* `TauCeti.QuaternionAlgebra.exists_mem_center_compactSpace_quotient_zpowers`: `Dˣ` is compact
  modulo the powers of a central element.
* `TauCeti.QuaternionAlgebra.finiteDimensional_of_isNonarchimedeanLocalField`: irreducible smooth
  representations of `Dˣ` are finite-dimensional.
* `TauCeti.QuaternionAlgebra.nonempty_equiv_iff_forall_character_eq`: two of them are equivalent
  exactly when their characters agree at the regular elliptic elements.
* `TauCeti.QuaternionAlgebra.nonempty_equiv_ofLinearCharacter_normForm_iff`: such a representation
  is the composition of a character `χ` with the reduced norm exactly when its trace is `χ (nrd u)`
  at the regular elliptic elements.
* `TauCeti.QuaternionAlgebra.nonempty_equiv_of_forall_isMatching`: two of them are equivalent if
  their negated characters match the same function on `GL₂(K)`.
* `TauCeti.QuaternionAlgebra.apply_eq_smul_one_of_forall_isMatching`: if the negated character of
  `ρ` matches a function `Θ` that a scalar `z` translates by a factor `d`, then `z` acts on `ρ` by
  `d`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §4 and
  §15.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §54 and §56.
-/

public section

open Matrix Representation Topology
open scoped Quaternion
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {a b c : K} [TopologicalSpace ℍ[K,a,b,c]] [IsModuleTopology K ℍ[K,a,b,c]] [IsDomain ℍ[K,a,b,c]]

variable (a b c) in
/-- The unit group of a quaternion division algebra over a nonarchimedean local field is compact
modulo the powers of a central element, for instance of a uniformizer of the field. -/
theorem exists_mem_center_compactSpace_quotient_zpowers :
    ∃ z ∈ Subgroup.center ℍ[K,a,b,c]ˣ, CompactSpace (ℍ[K,a,b,c]ˣ ⧸ Subgroup.zpowers z) := by
  obtain ⟨y, hy0, hy1⟩ := Valuation.IsNontrivial.exists_lt_one (v := ValuativeRel.valuation K)
  exact ⟨_, Subgroup.mem_center_iff.2 fun _ ↦ Units.ext (Algebra.commutes _ _).symm,
    compactSpace_units_quotient_zpowers a b c (t := Units.mk0 y (by simpa using hy0))
      (isTopologicallyNilpotent_of_valuation_lt_one hy1)⟩

/-- The unit group of a quaternion division algebra over a nonarchimedean local field is compact
modulo its centre. -/
instance instCompactSpaceUnitsQuotientCenter :
    CompactSpace (ℍ[K,a,b,c]ˣ ⧸ Subgroup.center ℍ[K,a,b,c]ˣ) :=
  have ⟨_, hz, _⟩ := exists_mem_center_compactSpace_quotient_zpowers a b c
  Subgroup.compactSpace_quotient_of_le (Subgroup.zpowers_le.2 hz)

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- **The irreducible smooth representations of a quaternion division algebra are
finite-dimensional.** Here `K` is a nonarchimedean local field, and the field `k` of coefficients is
arbitrary. -/
theorem finiteDimensional_of_isNonarchimedeanLocalField
    (ρ : Representation k ℍ[K,a,b,c]ˣ V) [ρ.IsSmooth] [ρ.IsIrreducible] :
    FiniteDimensional k V := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  obtain ⟨z, hz, _⟩ := exists_mem_center_compactSpace_quotient_zpowers a b c
  exact IsIrreducible.finiteDimensional_of_compactSpace_quotient ρ (.zpowers z)
    (Subgroup.zpowers_le.2 hz)

variable [IsAlgClosed k] [Algebra.IsCentral K ℍ[K,a,b,c]]
  {ρ : Representation k ℍ[K,a,b,c]ˣ V} [ρ.IsSmooth] [ρ.IsIrreducible]
  {σ : Representation k ℍ[K,a,b,c]ˣ W} [σ.IsSmooth] [σ.IsIrreducible]

/-- **Characters at regular elliptic elements separate representations.** Two irreducible
smooth representations of the unit group of a central quaternion division algebra
over a nonarchimedean local field are equivalent exactly when their characters agree at the units
whose reduced characteristic polynomial is irreducible and separable. -/
theorem nonempty_equiv_iff_forall_character_eq :
    Nonempty (ρ.Equiv σ) ↔ ∀ u : ℍ[K,a,b,c]ˣ, Irreducible (reducedCharpoly a b c u) →
      (reducedCharpoly a b c u).Separable → ρ.character u = σ.character u := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  have := finiteDimensional_of_isNonarchimedeanLocalField ρ
  have := finiteDimensional_of_isNonarchimedeanLocalField σ
  rw [IsIrreducible.nonempty_equiv_iff_forall_mem_character_eq
    (dense_setOf_units_irreducible_and_separable_reducedCharpoly a b c)]
  exact forall_congr' fun _ ↦ and_imp

/-- A unit `z` acts by the scalar `d` on an irreducible smooth representation of
the unit group of a central quaternion division algebra over a nonarchimedean local field exactly
when `tr ρ (z * u) = d * tr ρ u` at the regular elliptic units `u`. -/
theorem apply_eq_smul_one_iff_forall_character_mul {z : ℍ[K,a,b,c]ˣ} {d : k} :
    ρ z = d • (1 : Module.End k V) ↔
      ∀ u : ℍ[K,a,b,c]ˣ, Irreducible (reducedCharpoly a b c u) →
        (reducedCharpoly a b c u).Separable →
          ρ.character (z * u) = d * ρ.character u := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  have := finiteDimensional_of_isNonarchimedeanLocalField ρ
  rw [IsIrreducible.apply_eq_smul_one_iff_forall_mem_character_mul
    (dense_setOf_units_irreducible_and_separable_reducedCharpoly a b c)]
  exact forall_congr' fun _ ↦ and_imp

/-- **Recognising the one-dimensional representations.** An irreducible smooth
representation `ρ` is `χ ∘ nrd`, for a character `χ` of `Kˣ`, exactly when `tr ρ u = χ (nrd u)` at
the regular elliptic units `u`; then `χ ∘ nrd` is automatically smooth. Under the local
Jacquet–Langlands correspondence these representations correspond to the twists of the Steinberg
representation. -/
theorem nonempty_equiv_ofLinearCharacter_normForm_iff {χ : Kˣ →* kˣ} :
    Nonempty (ρ.Equiv (ofLinearCharacter (χ.comp (Units.map (normFormMonoidHom a b c))))) ↔
      ∀ u : ℍ[K,a,b,c]ˣ, Irreducible (reducedCharpoly a b c u) →
        (reducedCharpoly a b c u).Separable →
          ρ.character u = χ (Units.map (normFormMonoidHom a b c) u) := by
  have := IsModuleTopology.isTopologicalRing K ℍ[K,a,b,c]
  have := finiteDimensional_of_isNonarchimedeanLocalField ρ
  rw [IsIrreducible.nonempty_equiv_ofLinearCharacter_iff_forall_mem
    ((isOpen_setOf_irreducible_and_separable_reducedCharpoly a b c).preimage Units.continuous_val)
    (dense_setOf_units_irreducible_and_separable_reducedCharpoly a b c)]
  exact forall_congr' fun _ ↦ and_imp

section Matching

variable {Θ : GL (Fin 2) K → k}

/-- **The character identity of the local Jacquet–Langlands correspondence determines the
quaternionic side.** Let `Θ` be a function on `GL₂(K)`, such as the character of a representation.
If `Θ g = -tr ρ u` and `Θ g = -tr σ u` at all matching regular elliptic elements `u` and `g`, then
`ρ` and `σ` are equivalent. -/
theorem nonempty_equiv_of_forall_isMatching
    (hρ : ∀ (u : ℍ[K,a,b,c]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,a,b,c]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → Θ g = -ρ.character u)
    (hσ : ∀ (u : ℍ[K,a,b,c]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,a,b,c]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → Θ g = -σ.character u) :
    Nonempty (ρ.Equiv σ) := by
  refine nonempty_equiv_iff_forall_character_eq.2 fun u hirr hsep ↦ ?_
  have h := isMatching_companionGL u
  rw [← h.charpoly_eq] at hirr hsep
  exact neg_injective ((hρ u _ h hirr hsep).symm.trans (hσ u _ h hirr hsep))

/-- **The character identity of the local Jacquet–Langlands correspondence determines the central
character.** Let `Θ` be a function on `GL₂(K)` with `Θ g = -tr ρ u` at all matching regular elliptic
elements `u` and `g`, and let `z ∈ Kˣ`. If `Θ (z g) = d * Θ g` at the regular elliptic elements `g`,
then `z` acts on `ρ` by the scalar `d`. So `ρ` has the central character of every representation of
`GL₂(K)` whose character is `Θ`. -/
theorem apply_eq_smul_one_of_forall_isMatching
    (hρ : ∀ (u : ℍ[K,a,b,c]ˣ) (g : GL (Fin 2) K), IsMatching (u : ℍ[K,a,b,c]) g.val →
      Irreducible g.val.charpoly → g.val.charpoly.Separable → Θ g = -ρ.character u)
    {z : Kˣ} {d : k}
    (hz : ∀ g : GL (Fin 2) K, Irreducible g.val.charpoly → g.val.charpoly.Separable →
      Θ (z • g) = d * Θ g) :
    ρ (Units.map (algebraMap K ℍ[K,a,b,c]).toMonoidHom z) = d • (1 : Module.End k V) := by
  refine apply_eq_smul_one_iff_forall_character_mul.2 fun u hirr hsep ↦ ?_
  -- The scalar multiple `z u` is again regular elliptic, and it matches `z g`.
  have hz2 := (separable_reducedCharpoly_iff hirr).1 hsep
  have hval : ((Units.map (algebraMap K ℍ[K,a,b,c]).toMonoidHom z * u : ℍ[K,a,b,c]ˣ) :
      ℍ[K,a,b,c]) = (z : K) • (u : ℍ[K,a,b,c]) := by simp [Algebra.smul_def]
  have hirr' : Irreducible (reducedCharpoly a b c ((z : K) • (u : ℍ[K,a,b,c]))) := by
    rw [irreducible_reducedCharpoly_iff] at hirr ⊢
    rintro ⟨r, hr⟩
    exact hirr ⟨(z : K)⁻¹ * r, by rw [map_mul, hr, ← Algebra.smul_def, inv_smul_smul₀ z.ne_zero]⟩
  have hsep' : (reducedCharpoly a b c ((z : K) • (u : ℍ[K,a,b,c]))).Separable :=
    (separable_reducedCharpoly_iff hirr').2 (by simpa using hz2)
  have h := isMatching_companionGL u
  have h' := h.smul (z : K)
  rw [← h.charpoly_eq] at hirr hsep
  rw [← h'.charpoly_eq] at hirr' hsep'
  have key := hz _ hirr hsep
  rw [hρ u _ h hirr hsep, hρ _ (z • _) (hval ▸ h') hirr' hsep'] at key
  linear_combination -key

end Matching

end TauCeti.QuaternionAlgebra

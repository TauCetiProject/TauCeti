/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.Matching.Basic
public import TauCeti.NumberTheory.LocalField.SteinbergCharacter

/-!
# The character identity between a quaternion algebra and `GL₂`

Let `D = ℍ[F,c₁,c₂,c₃]` be a quaternion algebra over a topological field `F`, let `ρ` be a
representation of `Dˣ` on a finite projective module and `π` a smooth representation of `GL₂(F)`.
The **character identity** is

`Θ_π(g) = -tr ρ(u)`

for all matching `u ∈ Dˣ` and `g ∈ GL₂(F)` with `g` regular elliptic, that is, with irreducible
separable characteristic polynomial. When `F` is a local field and `D` a division algebra, this is
the identity that characterizes the local Jacquet–Langlands correspondence `ρ ↦ π`.

The identity determines the traces of `ρ` at the elements with irreducible separable reduced
characteristic polynomial. It is compatible with twists by a character `χ` of `Fˣ`, through the
reduced norm on `Dˣ` and through the determinant on `GL₂(F)`. Over a nonarchimedean local field it
holds for the trivial representation and the Steinberg representation `St`, hence also for the
character `χ ∘ Nrd` and the twist `St ⊗ χ(det)`.

## Main definitions

* `TauCeti.QuaternionAlgebra.HasMatchingCharacter ρ π hG`: the character identity.

## Main results

* `TauCeti.QuaternionAlgebra.hasMatchingCharacter_iff_of_hasCharacterValueAt`: the character
  identity in terms of a function that gives the character values of `π`.
* `TauCeti.QuaternionAlgebra.HasMatchingCharacter.projectiveTrace_eq`: `π` determines the traces of
  `ρ` at the regular elliptic elements.
* `TauCeti.QuaternionAlgebra.HasMatchingCharacter.congr`: invariance under equivalence.
* `TauCeti.QuaternionAlgebra.HasMatchingCharacter.charTwist`: compatibility with twists.
* `TauCeti.QuaternionAlgebra.hasMatchingCharacter_trivial_steinberg`: the trivial representation and
  the Steinberg representation.
* `TauCeti.QuaternionAlgebra.hasMatchingCharacter_ofLinearCharacter_charTwist_steinberg`: the
  characters `χ ∘ Nrd` and the twists of the Steinberg representation.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §15.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §56.
-/

public section

open Matrix Representation _root_.QuaternionAlgebra
open scoped Quaternion ValuativeRel

namespace TauCeti.QuaternionAlgebra

section Field

variable {A F W V : Type*} [CommRing A] [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [T2Space F] {c₁ c₂ c₃ : F} [AddCommGroup W] [Module A W] [Module.Finite A W]
  [Module.Projective A W] [AddCommGroup V] [Module A V]

/-- **The character identity.** A representation `ρ` of the unit group of a quaternion algebra on a
finite projective module and a smooth representation `π` of `GL₂(F)` have matching characters when
`Θ_π(g) = -tr ρ(u)` for all matching elements `u` and `g` such that the characteristic polynomial of
`g` is irreducible and separable. The separability is automatic outside characteristic two. -/
def HasMatchingCharacter (ρ : Representation A ℍ[F,c₁,c₂,c₃]ˣ W)
    (π : Representation A (GL (Fin 2) F) V) [π.IsSmooth] [π.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A (GL (Fin 2) F)) : Prop :=
  ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F), IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val →
    Irreducible g.val.charpoly → g.val.charpoly.Separable →
      π.HasCharacterValueAt hG g (-LinearMap.projectiveTrace A W (ρ u))

variable {ρ : Representation A ℍ[F,c₁,c₂,c₃]ˣ W} {π : Representation A (GL (Fin 2) F) V}
  [π.IsSmooth] [π.HasFiniteProjectiveInvariants] {hG : HasCofinalUnitProOrder A (GL (Fin 2) F)}

theorem hasMatchingCharacter_iff :
    HasMatchingCharacter ρ π hG ↔
      ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F), IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val →
        Irreducible g.val.charpoly → g.val.charpoly.Separable →
          π.HasCharacterValueAt hG g (-LinearMap.projectiveTrace A W (ρ u)) :=
  .rfl

/-- If the character of `π` has the value `Θ g` at every regular elliptic element `g`, then the
character identity says that `Θ g = -tr ρ(u)` at all matching regular elliptic elements. -/
theorem hasMatchingCharacter_iff_of_hasCharacterValueAt {Θ : GL (Fin 2) F → A}
    (hΘ : ∀ g : GL (Fin 2) F, Irreducible g.val.charpoly → g.val.charpoly.Separable →
      π.HasCharacterValueAt hG g (Θ g)) :
    HasMatchingCharacter ρ π hG ↔
      ∀ (u : ℍ[F,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) F), IsMatching (u : ℍ[F,c₁,c₂,c₃]) g.val →
        Irreducible g.val.charpoly → g.val.charpoly.Separable →
          Θ g = -LinearMap.projectiveTrace A W (ρ u) :=
  ⟨fun h u g hug hg hs ↦ (hΘ g hg hs).unique (h u g hug hg hs),
    fun h u g hug hg hs ↦ h u g hug hg hs ▸ hΘ g hg hs⟩

namespace HasMatchingCharacter

/-- **`π` determines the character of `ρ`** at the elements whose reduced characteristic polynomial
is irreducible and separable. -/
theorem projectiveTrace_eq {W' : Type*} [AddCommGroup W'] [Module A W'] [Module.Finite A W']
    [Module.Projective A W'] {ρ' : Representation A ℍ[F,c₁,c₂,c₃]ˣ W'}
    (h : HasMatchingCharacter ρ π hG) (h' : HasMatchingCharacter ρ' π hG) {u : ℍ[F,c₁,c₂,c₃]ˣ}
    (hu : Irreducible (reducedCharpoly c₁ c₂ c₃ (u : ℍ[F,c₁,c₂,c₃])))
    (hs : (reducedCharpoly c₁ c₂ c₃ (u : ℍ[F,c₁,c₂,c₃])).Separable) :
    LinearMap.projectiveTrace A W (ρ u) = LinearMap.projectiveTrace A W' (ρ' u) := by
  obtain ⟨M, hM⟩ := exists_matrix_isMatching (u : ℍ[F,c₁,c₂,c₃])
  obtain ⟨g, rfl⟩ := hM.isUnit_iff.1 u.isUnit
  rw [← hM.charpoly_eq] at hu hs
  exact neg_injective ((h u g hM hu hs).unique (h' u g hM hu hs))

/-- The character identity only depends on the equivalence classes of `ρ` and `π`. -/
theorem congr {W' V' : Type*} [AddCommGroup W'] [Module A W'] [Module.Finite A W']
    [Module.Projective A W'] [AddCommGroup V'] [Module A V']
    {ρ' : Representation A ℍ[F,c₁,c₂,c₃]ˣ W'} {π' : Representation A (GL (Fin 2) F) V'}
    [π'.IsSmooth] [π'.HasFiniteProjectiveInvariants] (h : HasMatchingCharacter ρ π hG)
    (e : ρ.Equiv ρ') (e' : π.Equiv π') : HasMatchingCharacter ρ' π' hG := by
  intro u g hug hg hs
  rw [← e.conj_apply_self u, LinearMap.projectiveTrace_conj]
  exact (h u g hug hg hs).congr e'

/-- **The character identity is compatible with twists**: if it holds for `ρ` and `π`, then it holds
for `ρ ⊗ χ(Nrd)` and `π ⊗ χ(det)`. -/
theorem charTwist {χ : Fˣ →* Aˣ} (h : HasMatchingCharacter ρ π hG)
    (hχ : IsSmoothCharacter χ) :
    haveI hdet := hχ.comp (GeneralLinearGroup.continuous_det (n := Fin 2) (R := F))
    haveI := hdet.isSmooth_charTwist π
    haveI := HasFiniteProjectiveInvariants.charTwist (ρ := π) hdet
    HasMatchingCharacter
      (Representation.charTwist (χ.comp (Units.map (normFormMonoidHom c₁ c₂ c₃))) ρ)
      (Representation.charTwist (χ.comp GeneralLinearGroup.det) π) hG := by
  intro u g hug hg hs
  convert (h u g hug hg hs).charTwist (hχ.comp GeneralLinearGroup.continuous_det) using 1
  -- The twisting characters take the same value at matching elements.
  rw [charTwist_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, hug.det_units_eq, mul_neg,
    LinearMap.map_smul, smul_eq_mul]

end HasMatchingCharacter

end Field

/-! ### The Steinberg representation -/

section LocalField

variable {A K : Type*} [CommRing A] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {c₁ c₂ c₃ : K}

/-- **The trivial representation and the Steinberg representation satisfy the character identity**:
at a regular elliptic element of `GL₂(K)` the character of `St` is `-1`. -/
theorem hasMatchingCharacter_trivial_steinberg (hG : HasCofinalUnitProOrder A (GL (Fin 2) K)) :
    HasMatchingCharacter (trivial A ℍ[K,c₁,c₂,c₃]ˣ A)
      ((glTitsSystem K 1).generalizedSteinberg A A ∅) hG := fun u g _ hg _ ↦ by
  simpa using hasCharacterValueAt_steinberg_of_irreducible_charpoly hG hg

/-- **The character `χ ∘ Nrd` of `Dˣ` and the twist `St ⊗ χ(det)` satisfy the character
identity.** -/
theorem hasMatchingCharacter_ofLinearCharacter_charTwist_steinberg
    (hG : HasCofinalUnitProOrder A (GL (Fin 2) K)) {χ : Kˣ →* Aˣ}
    (hχ : IsSmoothCharacter χ) :
    haveI hdet := hχ.comp (GeneralLinearGroup.continuous_det (n := Fin 2) (R := K))
    haveI := hdet.isSmooth_charTwist ((glTitsSystem K 1).generalizedSteinberg A A ∅)
    haveI := HasFiniteProjectiveInvariants.charTwist
      (ρ := (glTitsSystem K 1).generalizedSteinberg A A ∅) hdet
    HasMatchingCharacter
      (ofLinearCharacter (χ.comp (Units.map (normFormMonoidHom c₁ c₂ c₃))))
      (charTwist (χ.comp GeneralLinearGroup.det)
        ((glTitsSystem K 1).generalizedSteinberg A A ∅)) hG := by
  rw [← charTwist_trivial]
  exact (hasMatchingCharacter_trivial_steinberg hG).charTwist hχ

end LocalField

end TauCeti.QuaternionAlgebra

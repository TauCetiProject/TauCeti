/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FiniteIsocrystal.StrictLift

/-!
# Isocrystals over `Breve E` and over ramified Witt vectors: sign and normalization checks

These examples transport isocrystals between `Breve E` and `F = S[1/π]`, for a strict lift `S` of
the residue field of `Breve E`. The equivalence is `E`-linear and symmetric monoidal, commutes with
duals, takes a direct sum of blocks to the direct sum of the same blocks, and takes the zero object
to the zero object. When `E = ℚ_p` the block `D(-2, 1)`, in which the Frobenius multiplies by
`p ^ (-2)`, becomes Mathlib's `StandardOneDimIsocrystal p k (-2)`, so slopes keep their sign.
-/

open TauCeti TauCeti.FiniteIsocrystal TauCeti.MaxUnramifiedCompletion
open CategoryTheory IsLocalRing Limits ValuativeRel
open scoped Isocrystal MonoidalCategory

universe u

section StrictLift

variable {E F : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} [Fact (𝓂[E] = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors 𝒪[E])] {S : Type*} [CommRing S] [Algebra 𝒪[E] S]
  {ρ : S →ₐ[𝒪[E]] 𝓀[Breve E]} (hρ : IsStrictLift π ρ) [Field F] [Algebra S F]
  [IsLocalization.Away (algebraMap 𝒪[E] S π) F] [Algebra 𝒪[E] F] [IsScalarTower 𝒪[E] S F]
  [Algebra E F] [IsScalarTower 𝒪[E] E F] {τ : F ≃ₐ[E] F}
  (hτ : ∀ x, hρ.breveEquiv F (τ x) = frobenius E (hρ.breveEquiv F x))

-- The equivalence and its inverse are `E`-linear, and the equivalence is symmetric monoidal.
example : (hρ.isocrystalEquivalence hτ : FiniteIsocrystal.{u} _ ≌ _).functor.Linear E :=
  inferInstance

example : (hρ.isocrystalEquivalence hτ : FiniteIsocrystal.{u} _ ≌ _).inverse.Linear E :=
  inferInstance

noncomputable example :
    (hρ.isocrystalEquivalence hτ : FiniteIsocrystal.{u} _ ≌ _).functor.Braided :=
  inferInstance

noncomputable example :
    (hρ.isocrystalEquivalence hτ : FiniteIsocrystal.{u} _ ≌ _).inverse.Braided :=
  inferInstance

-- The unit and counit of the equivalence respect the tensor structures.
example : (hρ.isocrystalEquivalence hτ : FiniteIsocrystal.{u} _ ≌ _).IsMonoidal :=
  inferInstance

-- The equivalence commutes with duals.
noncomputable example (D : FiniteIsocrystal.{u} (frobenius E)) :
    ((hρ.isocrystalEquivalence hτ).functor.obj D).dual ≅
      (hρ.isocrystalEquivalence hτ).functor.obj D.dual :=
  restrictScalarsOfRingEquivDualIso _ hτ D

-- The zero object goes to the zero object.
example {D : FiniteIsocrystal.{u} (frobenius E)} (hD : IsZero D) :
    IsZero ((hρ.isocrystalEquivalence hτ).functor.obj D) :=
  Functor.map_isZero _ hD

-- `D(1, 2) ⊕ D(0, 1)` goes to `D(1, 2) ⊕ D(0, 1)`.
example (hπ : algebraMap E (Breve E) π ≠ 0) (hπF : algebraMap 𝒪[E] F π ≠ 0) :
    Nonempty ((hρ.isocrystalEquivalence hτ).functor.obj
        (standardBlockSum (frobenius E) hπ {1 / 2, 0}) ≅ standardBlockSum τ hπF {1 / 2, 0}) :=
  (nonempty_restrictScalarsOfRingEquiv_iso_standardBlockSum_iff _ hτ hπF hπ
    (hρ.breveEquiv_algebraMap_integer π)).2 ⟨Iso.refl _⟩

end StrictLift

-- Over `K(p, k)`, the block in which the Frobenius multiplies by `p ^ (-2)` is Mathlib's
-- `StandardOneDimIsocrystal p k (-2)`.
noncomputable example {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {p : ℕ} [Fact p.Prime] [CharP 𝓀[E] p]
    [Fact (𝓂[E] = Ideal.span {(p : 𝒪[E])})] [Fact ((p : 𝒪[E]) ∈ nonZeroDivisors 𝒪[E])]
    [Algebra 𝒪[E] (WittVector p 𝓀[Breve E])] {ρ : WittVector p 𝓀[Breve E] →ₐ[𝒪[E]] 𝓀[Breve E]}
    (hρ : ∀ x, ρ x = x.coeff 0) (hf : Nat.card 𝓀[E] = p)
    {E₀ : Type*} [CommRing E₀] [Algebra E₀ K(p, 𝓀[Breve E])]
    {τ : K(p, 𝓀[Breve E]) ≃ₐ[E₀] K(p, 𝓀[Breve E])}
    (hτ : (τ : K(p, 𝓀[Breve E]) →+* K(p, 𝓀[Breve E])) = φ(p, 𝓀[Breve E]))
    (hp : (p : Breve E) ≠ 0) :
    (wittIsocrystalEquivalence hρ (hf.trans (pow_one p).symm) (RingHom.congr_fun hτ)).functor.obj
        (standardBlock (frobenius E) hp (-2) 1) ≅
      ofWitt τ hτ (WittVector.StandardOneDimIsocrystal p 𝓀[Breve E] (-2)) :=
  wittIsocrystalEquivalenceStandardBlockOneIso hρ hf hτ hp (-2)

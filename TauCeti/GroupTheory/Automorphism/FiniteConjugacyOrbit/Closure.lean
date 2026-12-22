/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.LinearAlgebra.ExteriorPower.GeneralLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker

/-!
# Closure properties of finite conjugacy orbits

A pair, or a finite family, of homomorphisms with finite conjugacy orbits under a subgroup of
source automorphisms gives a homomorphism into the product with finite conjugacy orbit: its
stabilizer contains the intersection of the finitely many stabilizers. Postcomposing with a
homomorphism of target groups preserves finite orbits, so finite orbits of matrix representations
pass to finite direct sums (`TauCeti.blockDiagonal'GL`), tensor products
(`Matrix.GeneralLinearGroup.kroneckerHom`), duals (`Matrix.GeneralLinearGroup.inverseTranspose`),
determinants and exterior powers (`LinearMap.GeneralLinearGroup.exteriorPowerHom`).

## Main declarations

* `TauCeti.HasFiniteConjugacyOrbitUnder.prod`: finiteness for the pair `ρ.prod σ`.
* `TauCeti.HasFiniteConjugacyOrbitUnder.pi`: finiteness for a finite family `MonoidHom.pi ρ`.
* `TauCeti.HasFiniteConjugacyOrbitUnder.directSum`, `.tensor`, `.dual`, `.det` and
  `.exteriorPower`: finiteness for the associated representations.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Definition 1.1.1 and Proposition 2.1.1 (closure properties of MCG-finite
  representations).
-/

public section

namespace TauCeti

open Matrix

section Prod

variable {G K K' : Type*} [Monoid G] [Group K] [Group K'] {H : Subgroup (MulAut G)}
  {ρ : G →* K} {σ : G →* K'}

/-- **Pairs of finite orbits.** If `ρ` and `σ` have finite conjugacy orbits under `H`, so does
the homomorphism `ρ.prod σ` into the product. -/
theorem HasFiniteConjugacyOrbitUnder.prod (hρ : HasFiniteConjugacyOrbitUnder H ρ)
    (hσ : HasFiniteConjugacyOrbitUnder H σ) : HasFiniteConjugacyOrbitUnder H (ρ.prod σ) := by
  obtain ⟨S, hS, hcS⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp hρ
  obtain ⟨T, hT, hcT⟩ := hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp hσ
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨(fun st ↦ st.1.prod st.2) '' S ×ˢ T, (hS.prod hT).image _, fun φ hφ ↦ ?_⟩
  obtain ⟨s, hs, k, hk⟩ := hcS φ hφ
  obtain ⟨t, ht, k', hk'⟩ := hcT φ hφ
  refine ⟨s.prod t, ⟨(s, t), ⟨hs, ht⟩, rfl⟩, (k, k'), ?_⟩
  ext x
  · simpa using DFunLike.congr_fun hk x
  · simpa using DFunLike.congr_fun hk' x

/-- **Finite families of finite orbits.** If each `ρ i` in a finite family has finite conjugacy
orbit under `H`, so does the homomorphism `MonoidHom.pi ρ` into the product. -/
theorem HasFiniteConjugacyOrbitUnder.pi {ι : Type*} [Finite ι] {L : ι → Type*}
    [∀ i, Group (L i)] {ρ : ∀ i, G →* L i} (h : ∀ i, HasFiniteConjugacyOrbitUnder H (ρ i)) :
    HasFiniteConjugacyOrbitUnder H (MonoidHom.pi ρ) := by
  choose S hS hcS using fun i ↦ hasFiniteConjugacyOrbitUnder_iff_exists_finite.mp (h i)
  refine hasFiniteConjugacyOrbitUnder_iff_exists_finite.mpr
    ⟨MonoidHom.pi '' Set.univ.pi S, (Set.Finite.pi hS).image _, fun φ hφ ↦ ?_⟩
  choose s hs k hk using fun i ↦ hcS i φ hφ
  refine ⟨MonoidHom.pi s, ⟨s, fun i _ ↦ hs i, rfl⟩, k, ?_⟩
  ext x i
  simpa using DFunLike.congr_fun (hk i) x

end Prod

namespace HasFiniteConjugacyOrbitUnder

variable {G : Type*} [Monoid G] {H : Subgroup (MulAut G)} {R : Type*}
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Finite direct sums of representations with finite conjugacy orbits have finite conjugacy
orbits. -/
theorem directSum [Semiring R] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {ρ : ∀ i, G →* GL (d i) R}
    (h : ∀ i, HasFiniteConjugacyOrbitUnder H (ρ i)) :
    HasFiniteConjugacyOrbitUnder H ((blockDiagonal'GL R d).comp (MonoidHom.pi ρ)) :=
  (HasFiniteConjugacyOrbitUnder.pi h).comp _

/-- Tensor products of representations with finite conjugacy orbits have finite conjugacy
orbits. -/
theorem tensor [CommSemiring R] {ρ : G →* GL m R} {σ : G →* GL n R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ)
    (hσ : HasFiniteConjugacyOrbitUnder H σ) :
    HasFiniteConjugacyOrbitUnder H (GeneralLinearGroup.kroneckerHom.comp (ρ.prod σ)) :=
  (hρ.prod hσ).comp _

/-- The dual of a representation with finite conjugacy orbit has finite conjugacy orbit. -/
theorem dual [CommSemiring R] {ρ : G →* GL m R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ) :
    HasFiniteConjugacyOrbitUnder H (GeneralLinearGroup.inverseTranspose.toMonoidHom.comp ρ) :=
  hρ.comp _

/-- The determinant of a representation with finite conjugacy orbit has finite orbit. -/
theorem det [CommRing R] {ρ : G →* GL m R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ) :
    HasFiniteConjugacyOrbitUnder H (GeneralLinearGroup.det.comp ρ) :=
  hρ.comp _

/-- Every exterior power of a representation with finite conjugacy orbit has finite conjugacy
orbit. -/
theorem exteriorPower [CommRing R] {ρ : G →* GL m R}
    (hρ : HasFiniteConjugacyOrbitUnder H ρ) (k : ℕ) :
    HasFiniteConjugacyOrbitUnder H
      (((LinearMap.GeneralLinearGroup.exteriorPowerHom R (m → R) k).comp
        GeneralLinearGroup.toLin.toMonoidHom).comp ρ) :=
  hρ.comp _

end HasFiniteConjugacyOrbitUnder

end TauCeti

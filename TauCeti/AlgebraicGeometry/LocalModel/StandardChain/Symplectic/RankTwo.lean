/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Basic
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Rank.One
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isotropic

/-!
# The symplectic incidence scheme in rank two

In rank two the symplectic group is the general linear group: `GSp₂ = GL₂`. Accordingly, for the
antidiagonal form `Q = TauCeti.JAntidiag 1` on `R^2` and every strictly increasing chain
`a : Fin r → Fin 2`, the annihilator conditions of the symplectic incidence scheme
`TauCeti.AlgebraicGeometry.standardSymplecticChainScheme R π 1 a` hold on every point of the
incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme R π 1 a` of the chain, so the
morphism forgetting them is an isomorphism
(`TauCeti.AlgebraicGeometry.isIso_pairingSchemeι_standardSymplecticChainScheme_one`). Indeed the
duality `j ↦ -j` is the identity on `Fin 2`, so each condition asks a single summand to be
isotropic, and a summand of rank one is isotropic for every alternating form
(`LinearMap.BilinForm.IsAlt.le_orthogonal_of_rankAtStalk_le_one`). No hypothesis on `2` is
needed.

Since the incidence scheme of quotient rank one is flat
(`TauCeti.AlgebraicGeometry.flat_standardChainScheme_one_hom`), so is the symplectic incidence
scheme in rank two, at every level and over every commutative ring, in particular in every residue
characteristic, `2` included
(`TauCeti.AlgebraicGeometry.flat_standardSymplecticChainScheme_one_hom`).

## Main results

* `TauCeti.AlgebraicGeometry.isIso_pairingSchemeι_standardSymplecticChainScheme_one`: in rank two
  the symplectic incidence scheme is the incidence scheme of the chain.
* `TauCeti.AlgebraicGeometry.flat_standardSymplecticChainScheme_one_hom`: in rank two the
  symplectic incidence scheme is flat over the base.

## References

* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the standard self-dual lattice chains and the symplectic local models.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Matrix Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {π : R} {r : ℕ} {a : Fin r → Fin (1 + 1)}

/-- **In rank two the annihilator conditions are automatic.** For a strictly increasing chain in
`Fin 2`, the morphism from the symplectic incidence scheme to the incidence scheme of the chain,
forgetting the annihilator conditions, is an isomorphism. -/
theorem isIso_pairingSchemeι_standardSymplecticChainScheme_one (ha : StrictMono a) :
    IsIso (pairingSchemeι R (Fin (1 + 1) → R) (fun _ ↦ 1) (finRotate r) id
      (standardChainTransition R π a)
      (fun p : {p : Fin r × Fin r // a p.2 = -a p.1} ↦ p.val.1) (fun p ↦ p.val.2)
      fun _ ↦ toBilin' (JAntidiag 1 R)) := by
  refine isIso_pairingSchemeι_of_forall fun A _ _ N _ p x hx y hy ↦ ?_
  have hrank (q : PrimeSpectrum A) :
      Module.rankAtStalk (R := A) (A ⊗[R] (Fin (1 + 1) → R)) q = 1 + 1 :=
    (Module.rankAtStalk_baseChange q).trans (Module.rankAtStalk_fin_fun _ _)
  -- the duality `j ↦ -j` is the identity of `Fin 2`, so the condition is about a single summand
  have hneg (j : Fin (1 + 1)) : -j = j := by fin_cases j <;> rfl
  have hp : p.val.2 = p.val.1 := ha.injective (p.property.trans (hneg _))
  rw [hp] at hy
  -- that summand has rank one, so it is isotropic for the alternating form
  exact LinearMap.BilinForm.mem_orthogonal_iff.mp
    ((isAlt_toBilin'_JAntidiag R).baseChange.le_orthogonal_of_rankAtStalk_le_one
      (fun q ↦ (rankAtStalk_toSubmodule hrank _ q).le) hy) x hx

/-- **Flatness of the symplectic local model in rank two.** For every strictly increasing chain in
`Fin 2`, the symplectic incidence scheme in rank two is flat over the base ring, for every
commutative ring `R` and every `π`. -/
theorem flat_standardSymplecticChainScheme_one_hom (ha : StrictMono a) :
    Flat (standardSymplecticChainScheme R π 1 a).hom := by
  have := isIso_pairingSchemeι_standardSymplecticChainScheme_one (π := π) ha
  rw [← Over.w (pairingSchemeι R (Fin (1 + 1) → R) (fun _ ↦ 1) (finRotate r) id
      (standardChainTransition R π a)
      (fun p : {p : Fin r × Fin r // a p.2 = -a p.1} ↦ p.val.1) (fun p ↦ p.val.2)
      fun _ ↦ toBilin' (JAntidiag 1 R))]
  have := flat_standardChainScheme_one_hom (O := R) (π := π) ha
  infer_instance

end TauCeti.AlgebraicGeometry

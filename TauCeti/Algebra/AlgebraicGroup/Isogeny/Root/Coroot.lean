/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Sl2Triple
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Coroot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot

/-!
# Coroots lift through isogenies

Let `G' → G` be an isogeny onto a reductive group over a field of characteristic zero, and let `T`
be a split maximal torus of `G`. The `sl₂`-triple of a root of `T` lifts to `G'`, because an isogeny
induces an isomorphism of Lie algebras. So there is a homomorphism `SL₂ → G'` lifting the one for
the root, and hence every coroot lifts to a cocharacter of `G'`. An arbitrary cocharacter of `T`
need not lift: the identity of `𝔾ₘ` does not lift through the isogeny `z ↦ z²` of `𝔾ₘ`.

## Main results

* `TauCeti.SplitMaximalTorus.exists_comp_eq_cocharacter_of_reflection`: coroots lift through
  isogenies.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.4 and Chapter 23.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [CharZero k] {H K : _root_.CommHopfAlgCat.{u} k} {f : H ⟶ K}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **Coroots lift through isogenies.** Let `T` be a split maximal torus of a reductive group `G`
over a field of characteristic zero, let `α` be a root, and let `β` be a cocharacter of `T` with
`β α = 2` such that the reflection `χ ↦ χ - β χ • α` is induced by a rational point normalizing `T`.
Then `β` lifts through every isogeny onto `G`. -/
theorem exists_comp_eq_cocharacter_of_reflection
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hf : CommHopfAlgCat.IsIsogeny f) (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ} (hβ : β α = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective)
    (hwα : ∀ χ, w (.ofAdd χ) = .ofAdd (χ - β χ • α)) :
    ∃ l : K →ₐc[k] LaurentPolynomial k,
      l.comp f.hom = T.coordinateMap.hom.cocharacter β.toAddMonoidHom.toMultiplicative := by
  obtain ⟨g, rfl⟩ := (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ _).mp hw
  obtain ⟨hα₀, hα⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα
  obtain ⟨h, -, y, hy, t⟩ :=
    T.exists_isSl2Triple_of_mem_adjointWeightSpace hH (ofAdd_eq_one.not.mp hα₀) hx hx₀
  rw [T.eq_tangentVector_of_isSl2Triple hH hβ hwα t hx hy] at t
  replace t := t.mapLieEquiv Derivation.cotangentDualLieEquiv
  -- The differential of an isogeny is an isomorphism, so the triple lifts to the cover.
  obtain ⟨N, hN⟩ := (hf.derivationCompLieHom_bijective_of_etaleKernel (B := k)
    hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero).surjective
      (Derivation.cotangentDualLieEquiv y)
  rw [← hN, derivationCompLieHom_apply] at t
  have := hf.finiteType_target
  obtain ⟨_, _, t', -, -, h⟩ := hf.exists_isSl2Triple t
  refine ⟨t'.cocharacter, h.trans (BialgHom.eq_of_derivationComp_eq ?_)⟩
  rw [t.derivationComp_cocharacter_unit,
    BialgHom.derivationComp_cocharacter_tangentLinearEquiv_symm_one,
    Derivation.cotangentDualLieEquiv_apply]

end TauCeti.SplitMaximalTorus

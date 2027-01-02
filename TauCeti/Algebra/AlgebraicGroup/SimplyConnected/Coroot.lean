/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Sl2Triple
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Coroot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# Semisimple groups whose coroots span the cocharacter lattice are simply connected

Let `G` be a semisimple group over a field of characteristic zero, with a split maximal torus `T`.
If the coroots span the cocharacter lattice of `T`, then `G` is simply connected: every central
isogeny `G' → G` from a semisimple group is an isomorphism.

The proof does not use the classification of semisimple groups. The `sl₂`-triple of a root lifts to
`G'`, because an isogeny induces an isomorphism of Lie algebras. So there is a homomorphism
`SL₂ → G'` lifting the one for the root, and hence **every coroot lifts to a cocharacter of `G'`**.
The simple coroots are a basis of the cocharacter lattice by assumption, so the inclusion of `T`
lifts to `G'`. An isogeny along which a maximal torus lifts is an isomorphism.

The assumption on the coroots cannot be omitted: the coroots of `PGL₂` have index two in the
cocharacter lattice, and `SL₂ → PGL₂` is a central isogeny which is not an isomorphism.

## Main results

* `TauCeti.SplitMaximalTorus.exists_comp_eq_cocharacter_of_reflection`: coroots lift through
  isogenies.
* `TauCeti.SplitMaximalTorus.simplyConnected_of_corootSpan_eq_top`: the criterion.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.4 and Chapter 23.
* T. A. Springer, *Reductive groups*, §2.15.
-/

public section

open CategoryTheory Module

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

/-- **A semisimple group whose coroots span the cocharacters of a maximal torus is simply
connected**, over a field of characteristic zero.

Here `T` is a split maximal torus and `P` is a root datum with base `b`, whose weight lattice is
identified with the characters of `T` by `e`. The simple roots are required to be adjoint weights of
`T`, and the simple reflections to be induced by rational points normalizing `T`. -/
theorem simplyConnected_of_corootSpan_eq_top {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} (b : P.Base)
    (hH : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ))
    (hroot : ∀ i ∈ b.support, Multiplicative.ofAdd (e (P.root i)) ∈
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    (hrefl : ∀ i ∈ b.support, ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
      ∀ x, w (.ofAdd (e x)) = .ofAdd (e (P.reflection i x)))
    (h : P.corootSpan ℤ = ⊤) :
    simplyConnectedSemisimpleCommHopfAlgProperty k ⟨FiniteTypeCommHopfAlgCat.of k H, hH⟩ := by
  classical
  have hred := hH.reductive
  rw [simplyConnectedSemisimpleCommHopfAlgProperty_iff_forall_surjective]
  intro K f hf
  -- The simple coroots are a basis of the cocharacter lattice; take the dual basis of the
  -- characters.
  let c : Basis b.support ℤ (ULift.{u} (Fin r) →₀ ℤ) :=
    ((b.corootSpanBasis.map (LinearEquiv.ofTop _ h)).map
      (P.equivMapDual (.refl ι) e).coweightEquiv.symm).dualBasis.map (evalEquiv ℤ _).symm
  have hc (i : b.support) : c.coord i = P.coroot' i ∘ₗ e.symm.toLinearMap := by
    ext x
    simp [c]
  have := CommHopfAlgCat.moduleFinite_quotient_kernelHopfIdeal hf.finite
  -- The simple coroots lift to `K`, hence so does the torus.
  obtain ⟨τ, hτ, -⟩ :=
    f.hom.hom.existsUnique_comp_eq_of_forall_cocharacter c T.coordinateMap.hom fun i ↦ by
      obtain ⟨w, hw, hwe⟩ := hrefl i i.property
      rw [hc]
      have hwe (χ) := hwe (e.symm χ)
      simp only [e.apply_symm_apply, RootPairing.reflection_apply, map_sub, map_smul] at hwe
      exact T.exists_comp_eq_cocharacter_of_reflection hred hf.isIsogeny (hroot i i.property)
        (by simp) hw hwe
  exact hf.isIsogeny.isIso_iff_surjective.mp <| hf.isIsogeny.isIso_of_comp_eq_coordinateMap hred T
    K.property.geometricallyConnected (τ := _root_.CommHopfAlgCat.ofHom τ)
    (_root_.CommHopfAlgCat.hom_ext hτ)

end TauCeti.SplitMaximalTorus

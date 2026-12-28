/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.BaseChange.DefinedOver
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Representations defined over a splitting field

Let `k` be a field and `H` a finite monoid such that every irreducible representation of `H` over
`k` is absolutely irreducible; for a finite group this says that `k` is a splitting field for `H`.
Then every representation of `H` over a field extension `K` of `k` that is irreducible, or
finite-dimensional and semisimple, is the extension of scalars of a representation over `k`
(`Representation.exists_equiv_baseChange_of_isIrreducible` and
`Representation.exists_equiv_baseChange_of_isSemisimpleRepresentation`).

For an irreducible representation `σ` on a `K`-vector space `W`, read `W` as a `k`-vector space.
The `k`-span of the orbit of a nonzero vector is finite-dimensional, as `H` is finite, so it
contains an irreducible `k`-subrepresentation `S`. By hypothesis `S` is absolutely irreducible, so
`K ⊗[k] S` is irreducible, and the `K`-linear extension `K ⊗[k] S → W` of the inclusion is a
nonzero intertwining map between irreducible representations, hence an equivalence. A semisimple
representation then descends summand by summand.

The splitting hypothesis is stated for representations on the coordinate spaces `Fin n → k`, so
that it does not depend on a universe; it applies to every finite-dimensional irreducible
representation (`Representation.IsIrreducible.isAbsolutelyIrreducible_of_forall_fin`). Finiteness
of `H` cannot be dropped: if `k` is algebraically closed, the hypothesis holds for the infinite
cyclic group, but its character on `K = k(t)` sending a generator to `t` is not defined over `k`.

## Main statements

* `Representation.isBaseChange_subtype_of_isAbsolutelyIrreducible`: in an irreducible
  representation over `K`, a stable `k`-subspace which is absolutely irreducible over `k` is a
  `k`-form.
* `Representation.exists_equiv_baseChange_of_isIrreducible`: an irreducible representation over
  `K` is the extension of scalars of an absolutely irreducible representation over `k`.
* `Representation.exists_equiv_baseChange_of_isSemisimpleRepresentation`: a finite-dimensional
  semisimple representation over `K` is the extension of scalars of a representation over `k`.

## References

* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  §29 (splitting fields).
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Chapter 9: splitting fields and scalar extension of simple modules.
-/

public section

open TensorProduct

namespace Representation

variable {k H : Type*} [Field k] [Monoid H]

variable {K : Type*} [Field K] [Algebra k K]

/-- **An absolutely irreducible `k`-subrepresentation is a `k`-form.** Let `σ` be an irreducible
representation over an extension `K` of `k`, and let `S` be a `k`-subspace of its space which is
stable under the action and absolutely irreducible over `k`. Then `K ⊗[k] S → W` is bijective. -/
theorem isBaseChange_subtype_of_isAbsolutelyIrreducible {W : Type*} [AddCommGroup W] [Module K W]
    [Module k W] [IsScalarTower k K W] {σ : Representation K H W} [σ.IsIrreducible]
    {S : Subrepresentation (σ.restrictScalars k)}
    (hS : S.toRepresentation.IsAbsolutelyIrreducible) :
    IsBaseChange K S.toSubmodule.subtype := by
  have : (S.toRepresentation.baseChange K).IsIrreducible :=
    (isAbsolutelyIrreducible_baseChange_iff (K := K) |>.mpr hS).isIrreducible
  -- The `K`-linear extension of the inclusion of `S` is a nonzero intertwining map.
  let f : IntertwiningMap (S.toRepresentation.baseChange K) σ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (S.toSubmodule.subtype.liftBaseChange K)
      ((LinearMap.isIntertwiningMap_liftBaseChange_iff _ σ _).mpr fun h x ↦ by
        simp [Subrepresentation.toRepresentation_apply]).isIntertwining
  have := hS.isIrreducible.nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : S.toSubmodule)
  have hf : f ≠ 0 := fun hf ↦ hs <| by
    have h1 : f (1 ⊗ₜ s) = 0 := by simp [hf]
    simpa [f] using h1
  exact IsBaseChange.iff_liftBaseChange_bijective.mpr
    ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)

variable [Finite H]

/-- **An irreducible representation descends to a splitting field.** Let `H` be a finite monoid
whose irreducible representations over `k` are absolutely irreducible. Then every irreducible
representation of `H` over a field extension `K` of `k` is equivalent to the extension of scalars
of an absolutely irreducible representation over `k`. -/
theorem exists_equiv_baseChange_of_isIrreducible
    (hsplit : ∀ (n : ℕ) (τ : Representation k H (Fin n → k)), τ.IsIrreducible →
      τ.IsAbsolutelyIrreducible)
    {W : Type*} [AddCommGroup W] [Module K W] (σ : Representation K H W) [hσ : σ.IsIrreducible] :
    ∃ (n : ℕ) (σ₀ : Representation k H (Fin n → k)), σ₀.IsAbsolutelyIrreducible ∧
      Nonempty ((σ₀.baseChange K).Equiv σ) := by
  -- Read `σ` as a representation over `k`; the orbit of a nonzero vector spans a
  -- finite-dimensional subspace, which contains an irreducible subrepresentation `S`.
  let : Module k W := Module.compHom W (algebraMap k K)
  have : IsScalarTower k K W := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := hσ.nontrivial
  obtain ⟨t, ht⟩ := exists_ne (0 : W)
  obtain ⟨S, -, hS⟩ :=
    exists_isIrreducible_subrepresentation_of_isGFinite (ρ := σ.restrictScalars k)
      ((isGFinite_iff _ _).mpr (FiniteDimensional.span_of_finite k (Set.finite_range _))) ht
  have : FiniteDimensional k S.toSubmodule :=
    hS.finiteDimensional_of_finite_range (Set.finite_range _)
  have hS' := hS.isAbsolutelyIrreducible_of_forall_fin hsplit
  -- Transport `S` to a coordinate space.
  let e := S.toRepresentation.transportEquiv (Module.finBasis k S.toSubmodule).equivFun
  exact ⟨_, _, e.isAbsolutelyIrreducible_iff.mp hS', ⟨(e.symm.baseChange K).trans
    (S.baseChangeEquivOfIsBaseChange (isBaseChange_subtype_of_isAbsolutelyIrreducible hS'))⟩⟩

/-- **A semisimple representation descends to a splitting field.** Let `H` be a finite monoid
whose irreducible representations over `k` are absolutely irreducible. Then every
finite-dimensional semisimple representation of `H` over a field extension `K` of `k` is
equivalent to the extension of scalars of a representation over `k`. -/
theorem exists_equiv_baseChange_of_isSemisimpleRepresentation
    (hsplit : ∀ (n : ℕ) (τ : Representation k H (Fin n → k)), τ.IsIrreducible →
      τ.IsAbsolutelyIrreducible)
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] (σ : Representation K H W)
    [σ.IsSemisimpleRepresentation] :
    ∃ (n : ℕ) (σ₀ : Representation k H (Fin n → k)), Nonempty ((σ₀.baseChange K).Equiv σ) := by
  induction hn : Module.finrank K W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  rcases subsingleton_or_nontrivial W with hW | hW
  · -- The zero representation is the extension of scalars of the zero representation.
    exact ⟨0, 1, ⟨.ofSubsingleton _ _⟩⟩
  -- Split off an irreducible summand `S` with complement `C`, descend `S`, and induct on `C`.
  obtain ⟨S, hS⟩ := exists_isAtom σ
  obtain ⟨C, hSC⟩ := exists_isCompl S
  have := isIrreducible_toRepresentation_of_isAtom hS
  obtain ⟨a, τ, -, ⟨eS⟩⟩ := exists_equiv_baseChange_of_isIrreducible hsplit S.toRepresentation
  have : C.toRepresentation.IsSemisimpleRepresentation :=
    C.subtype.isSemisimpleRepresentation_of_injective C.subtype_injective
  have hlt : Module.finrank K C.toSubmodule < n := by
    have hsum :=
      Submodule.finrank_add_eq_of_isCompl (Subrepresentation.isCompl_toSubmodule.mpr hSC)
    have hpos : 0 < Module.finrank K S.toSubmodule :=
      Submodule.one_le_finrank_iff.mpr fun h ↦ hS.1 (Subrepresentation.toSubmodule_injective
        (h.trans Subrepresentation.toSubmodule_bot.symm))
    omega
  obtain ⟨b, υ, ⟨eC⟩⟩ := ih _ hlt C.toRepresentation rfl
  let e' : ((Fin a → k) × (Fin b → k)) ≃ₗ[k] (Fin (a + b) → k) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) k k).symm.trans
      (LinearEquiv.funCongrLeft k k finSumFinEquiv.symm)
  exact ⟨a + b, (τ.prod υ).transport e', ⟨(((τ.prod υ).transportEquiv e').baseChange K).symm.trans
    ((baseChangeProdEquiv τ υ).trans ((eS.prodCongr eC).trans
      (Subrepresentation.equivProdOfIsCompl hSC).symm))⟩⟩

end Representation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cosets
public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Character.Padic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.BoundedIndex
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification.RestrictedRamification
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cohomology
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# A uniform finite test for p-adic characters

Fix a number field, a prime, a dimension bound and a finite set of allowed ramified
places. A single finite set of places outside that set detects equality of characters,
even when the dimensions differ. For semisimple representations the same test detects
isomorphism. The two traces at a place may use different arithmetic Frobenius lifts.

The bounded-index finiteness theorem
`TauCeti.RestrictedRamification.finite_setOf_isOpen_index_le` applies to the restricted
Galois group. The open subgroup detecting a difference of characters descends to
that group by `isUnramifiedOutside_iff_fixingSubgroup_le_ker`. The subgroup itself
need not be normal.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §2.3, Lemma 2.3.
-/

public section

open NumberField IsDedekindDomain Module

namespace TauCeti.ContinuousRep

open GaloisRep RestrictedRamification

universe u v

variable {K : Type*} [Field K]
  {T : Set (HeightOneSpectrum (𝓞 K))}

local notation "Γ" => Field.absoluteGaloisGroup K
local notation "Places" => HeightOneSpectrum (𝓞 K)

/-- The character of an unramified representation is constant on the set of
arithmetic Frobenius lifts at the given place. -/
theorem IsUnramifiedAt.character_eq_of_mem_frobeniusSet
    {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    [TopologicalSpace V] {ρ : ContinuousRep Γ A V}
    {v : Places} (h : ρ.IsUnramifiedAt v) {f g : Γ}
    (hf : f ∈ frobeniusSet {v}) (hg : g ∈ frobeniusSet {v}) :
    ρ.toRepresentation.character f = ρ.toRepresentation.character g := by
  have := RingOfIntegers.charZero_of_heightOneSpectrum v
  obtain ⟨_, rfl, Q, hQ, hv, h₁⟩ := mem_frobeniusSet.mp hf
  obtain ⟨_, rfl, Q', hQ', hv', h₂⟩ := mem_frobeniusSet.mp hg
  obtain ⟨τ, he⟩ := h.exists_apply_eq_conj hQ' hQ hv' hv h₂ h₁
  exact (congrArg (LinearMap.trace A V) he).trans (ρ.toRepresentation.char_conj g τ)

variable [NumberField K]

/-- A finite set of unramified places detects equality of characters for all
continuous p-adic representations unramified outside `T` with `finrank` at most `d`.
On infinite-dimensional spaces both the character and `finrank` vanish by convention. -/
theorem exists_finset_character_eq_iff (hT : T.Finite) (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∃ s : Finset Places, ↑s ⊆ Tᶜ ∧
      ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ_[p] V]
        [TopologicalSpace V] [IsModuleTopology ℚ_[p] V]
        [AddCommGroup W] [Module ℚ_[p] W]
        [TopologicalSpace W] [IsModuleTopology ℚ_[p] W]
        (ρ : ContinuousRep Γ ℚ_[p] V) (σ : ContinuousRep Γ ℚ_[p] W),
        ρ.IsUnramifiedOutside T → σ.IsUnramifiedOutside T →
        finrank ℚ_[p] V ≤ d → finrank ℚ_[p] W ≤ d →
        (ρ.toRepresentation.character = σ.toRepresentation.character ↔
          ∀ v ∈ s, ∃ f ∈ frobeniusSet {v}, ∃ g ∈ frobeniusSet {v},
            ρ.toRepresentation.character f = σ.toRepresentation.character g) := by
  let r := (restrictionS K (AlgebraicClosure K) T).toMonoidHom
  have hf := r.finite_setOf_isOpen_index_le_ker_le
    (restrictionS_surjective K (AlgebraicClosure K) T)
    (isOpenMap_restrictionS K (AlgebraicClosure K) T)
    (finite_setOf_isOpen_index_le (Ω := AlgebraicClosure K) T hT (p ^ (2 * d ^ 2)))
  have hd : NumberField.Set.HasDirichletDensity Tᶜ 1 :=
    NumberField.Set.hasDirichletDensity_one_of_finite_compl (by rwa [compl_compl])
  obtain ⟨s, hs, cover⟩ := exists_finset_frobenius_mul_inv_mem hd hf (fun _ h ↦ h.1)
  refine ⟨s, hs, ?_⟩
  intro V W _ _ _ _ _ _ _ _ ρ σ hρ hσ hV hW
  constructor
  · intro he v _
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    obtain ⟨x, hx⟩ := exists_mem_frobeniusSet_singleton v
    exact ⟨x, hx, x, hx, congrFun he x⟩
  intro he
  by_contra hn
  obtain ⟨H, ho, hi, hk, g, hg⟩ := Representation.exists_isOpen_character_ne_on_coset
    (continuous_trace_apply ρ) (continuous_trace_apply σ) hn
  have hind : H.index ≤ p ^ (2 * d ^ 2) := by
    refine hi.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_)
    rw [two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left hV _) (Nat.pow_le_pow_left hW _)
  have : T2Space V := TauCeti.ModuleTopology.t2Space (Module.Free.chooseBasis ℚ_[p] V)
  have : T2Space W := TauCeti.ModuleTopology.t2Space (Module.Free.chooseBasis ℚ_[p] W)
  have hc : r.ker ≤ H :=
    (ker_restrictionS K (AlgebraicClosure K) T).le.trans
      ((le_inf (isUnramifiedOutside_iff_fixingSubgroup_le_ker.mp hρ)
        (isUnramifiedOutside_iff_fixingSubgroup_le_ker.mp hσ)).trans hk)
  obtain ⟨v, hv, x, hx, hm⟩ := cover H ⟨ho, hind, hc⟩ g
  obtain ⟨f, hf, g, hg', hfg⟩ := he v hv
  have hu := isUnramifiedOutside_iff.mp hρ v (hs hv)
  have hu' := isUnramifiedOutside_iff.mp hσ v (hs hv)
  exact hg x hm ((hu.character_eq_of_mem_frobeniusSet hx hf).trans
    (hfg.trans (hu'.character_eq_of_mem_frobeniusSet hg' hx)))

/-- For semisimple representations of bounded dimension, agreement at finitely many
unramified places is equivalent to isomorphism. The places are uniform in the pair. -/
theorem exists_finset_nonempty_equiv_iff (hT : T.Finite) (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∃ s : Finset Places, ↑s ⊆ Tᶜ ∧
      ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ_[p] V]
        [FiniteDimensional ℚ_[p] V] [TopologicalSpace V] [IsModuleTopology ℚ_[p] V]
        [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
        [TopologicalSpace W] [IsModuleTopology ℚ_[p] W]
        (ρ : ContinuousRep Γ ℚ_[p] V) (σ : ContinuousRep Γ ℚ_[p] W),
        ρ.IsUnramifiedOutside T → σ.IsUnramifiedOutside T →
        finrank ℚ_[p] V ≤ d → finrank ℚ_[p] W ≤ d →
        ρ.toRepresentation.IsSemisimpleRepresentation →
        σ.toRepresentation.IsSemisimpleRepresentation →
        (Nonempty (ρ.toRepresentation.Equiv σ.toRepresentation) ↔
          ∀ v ∈ s, ∃ f ∈ frobeniusSet {v}, ∃ g ∈ frobeniusSet {v},
            ρ.toRepresentation.character f = σ.toRepresentation.character g) := by
  obtain ⟨s, hs, h⟩ := exists_finset_character_eq_iff.{u,v} hT p d
  refine ⟨s, hs, ?_⟩
  intro V W _ _ _ _ _ _ _ _ _ _ ρ σ hρ hσ hV hW _ _
  rw [← h ρ σ hρ hσ hV hW]
  exact ⟨fun ⟨e⟩ ↦ Representation.char_iso e,
    Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _⟩

end TauCeti.ContinuousRep

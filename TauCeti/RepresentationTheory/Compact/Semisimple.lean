/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Continuous.Character

import TauCeti.RepresentationTheory.Semisimple

/-!
# Complete reducibility for compact groups

A finite-dimensional representation of a compact group over `ℝ` or `ℂ` whose matrix coefficients
are continuous is semisimple: every subrepresentation has an invariant complement. This is
Maschke's theorem with Haar averaging in place of the average over a finite group.

The statement is about a plain `Representation` on a vector space without any chosen topology or
inner product, so that it applies to representations built algebraically, such as the restriction
of a rational representation of `GL n ℂ` to the unitary group. The continuity hypothesis is
stated through linear functionals: `g ↦ f (ρ g v)` is continuous for every vector `v` and every
linear functional `f`.

The proof transports the representation, along a basis, to a continuous representation on the
Euclidean space `EuclideanSpace 𝕜 (Fin d)`. The unitarian trick
(`ContRepresentation.exists_isUnitary_congr`) conjugates that one into a unitary representation,
in which the orthogonal complement of a subrepresentation is invariant
(`ContRepresentation.IsUnitary.isCompl_orthogonalSubrepresentation`); pulling that complement back
along the composite equivalence gives the complement in the original representation.

Combined with the fact that semisimple representations in characteristic zero are determined by
their characters (`Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation`),
complete reducibility shows that a continuous finite-dimensional representation of a compact group
is determined up to equivalence by its character.

## Main results

* `Representation.exists_equiv_contRepresentation_of_continuous`: a finite-dimensional
  representation with continuous matrix coefficients has an operator-norm continuous model on a
  Euclidean space.
* `Representation.isSemisimpleRepresentation_of_continuous`: a finite-dimensional representation
  of a compact group with continuous matrix coefficients is semisimple.
* `ContRepresentation.isSemisimpleRepresentation_of_continuous`: so is a representation on a
  finite-dimensional normed space that is continuous in operator norm.
* `ContRepresentation.exists_isCompl_contRepresentation_of_continuous`: an invariant submodule of
  such a representation has a complement on which the group acts by a continuous representation.
* `ContRepresentation.nonempty_equiv_iff_character_eq`: such representations are determined up to
  equivalence by their characters.

## References

* D. Bump, *Lie Groups*, second edition, Springer GTM 225 (2013), Chapter 2, Proposition 2.1.
-/

public section

open ContRepresentation

namespace Representation

/-- **A continuous Euclidean model.** A finite-dimensional representation whose matrix coefficients
`g ↦ f (ρ g v)` are continuous is transported by a linear equivalence to an operator-norm continuous
representation on a Euclidean space. -/
theorem exists_equiv_contRepresentation_of_continuous {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G]
    [TopologicalSpace G] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 G V)
    (hρ : ∀ (f : Module.Dual 𝕜 V) (v : V), Continuous fun g => f (ρ g v)) :
    ∃ (T : V ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)))
      (π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)))),
      Continuous π ∧ ∀ g v, π g (T v) = T (ρ g v) := by
  let b := Module.finBasis 𝕜 V
  let T : V ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V)) :=
    b.equivFun.trans (EuclideanSpace.equiv _ 𝕜).symm.toLinearEquiv
  let π : ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 V))) := .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (T.conj (ρ g))
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }
  refine ⟨T, π, continuous_clm_apply.mpr fun y => ?_, fun g v =>
    -- `π g` is `T ∘ ρ g ∘ T⁻¹` by definition.
    congrArg (fun w => T (ρ g w)) (T.symm_apply_apply v)⟩
  refine (EuclideanSpace.equiv _ 𝕜).symm.continuous.comp (continuous_pi fun i => ?_)
  exact hρ (b.coord i) (T.symm y)

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Complete reducibility for compact groups.** A finite-dimensional representation of a compact
group whose matrix coefficients `g ↦ f (ρ g v)` are continuous is semisimple: every
subrepresentation has an invariant complement. -/
theorem isSemisimpleRepresentation_of_continuous (ρ : Representation 𝕜 G V)
    (hρ : ∀ (f : Module.Dual 𝕜 V) (v : V), Continuous fun g => f (ρ g v)) :
    ρ.IsSemisimpleRepresentation := by
  obtain ⟨T, π, hπ, hπT⟩ := exists_equiv_contRepresentation_of_continuous ρ hρ
  obtain ⟨e, he⟩ := exists_isUnitary_congr π hπ
  -- The composite equivalence intertwines `ρ` with the unitary model `e.congr π`.
  let T' := T.trans (e : _ ≃L[𝕜] _).toLinearEquiv
  have hT' (g : G) (v : V) : e.congr π g (T' v) = T' (ρ g v) := by
    rw [ContinuousLinearEquiv.congr_apply]
    simp [T', hπT]
  refine ⟨fun p => ?_⟩
  let S : Subrepresentation (e.congr π).toRepresentation :=
    { toSubmodule := p.toSubmodule.map T'
      apply_mem_toSubmodule g := by
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨ρ g v, p.apply_mem_toSubmodule g hv, ?_⟩
        exact (hT' g v).symm }
  let q : Subrepresentation ρ :=
    { toSubmodule := (he.orthogonalSubrepresentation S).toSubmodule.comap (T' : V →ₗ[𝕜] _)
      apply_mem_toSubmodule g v hv := by
        simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap] at hv ⊢
        rw [← hT']
        exact (he.orthogonalSubrepresentation S).apply_mem_toSubmodule g hv }
  refine ⟨q, Subrepresentation.isCompl_toSubmodule.mp ?_⟩
  have hc := Subrepresentation.isCompl_toSubmodule.mpr (he.isCompl_orthogonalSubrepresentation S)
  simpa [S, q, Submodule.comap_map_eq_of_injective T'.injective] using
    (Submodule.orderIsoMapComap T').symm.isCompl hc

/-- **Complete reducibility for continuous representations of compact groups.** A representation
of a compact group on a finite-dimensional normed space over `ℝ` or `ℂ`, continuous in operator
norm, is semisimple. -/
theorem _root_.ContRepresentation.isSemisimpleRepresentation_of_continuous {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    π.toRepresentation.IsSemisimpleRepresentation :=
  Representation.isSemisimpleRepresentation_of_continuous _ fun f v ↦
    (LinearMap.continuous_of_finiteDimensional f).comp (continuous_clm_apply.mp hπ v)

/-- **Invariant complements for continuous representations of compact groups.** Let `π` be a
representation of a compact group on a finite-dimensional normed space over `ℝ` or `ℂ`, continuous
in operator norm. Then every invariant submodule `W` has a complement `Z` carrying a continuous
representation of the group that is the restriction of `π`. -/
theorem _root_.ContRepresentation.exists_isCompl_contRepresentation_of_continuous {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) {W : Submodule 𝕜 V}
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    ∃ (Z : Submodule 𝕜 V) (ρ : ContRepresentation 𝕜 G Z), Continuous ρ ∧ IsCompl W Z ∧
      ∀ g (z : Z), (ρ g z : V) = π g z := by
  have := π.isSemisimpleRepresentation_of_continuous hπ
  obtain ⟨Z, hZ⟩ := exists_isCompl
    (⟨W, fun g _ hv ↦ hW g _ hv⟩ : Subrepresentation π.toRepresentation)
  exact ⟨Z.toSubmodule, π.subrepresentation _ Z.contRepresentation_apply_mem_toSubmodule,
    continuous_subrepresentation hπ, Subrepresentation.isCompl_toSubmodule.mpr hZ,
    fun _ _ ↦ coe_subrepresentation_apply _ _⟩

/-- **Continuous representations of a compact group are determined by their characters.** Two
representations of a compact group on finite-dimensional normed spaces over `ℝ` or `ℂ`, continuous
in operator norm, are equivalent exactly when their characters agree: both are semisimple, and
semisimple representations in characteristic zero are determined by their characters. -/
theorem _root_.ContRepresentation.nonempty_equiv_iff_character_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] {π : ContRepresentation 𝕜 G V} (hπ : Continuous π)
    {σ : ContRepresentation 𝕜 G W} (hσ : Continuous σ) :
    Nonempty (π.toRepresentation.Equiv σ.toRepresentation) ↔ π.character hπ = σ.character hσ := by
  refine ⟨fun ⟨e⟩ ↦ character_eq_of_equiv hπ hσ e, fun h ↦ ?_⟩
  have := π.isSemisimpleRepresentation_of_continuous hπ
  have := σ.isSemisimpleRepresentation_of_continuous hσ
  refine Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ ?_
  rw [← coe_character π hπ, ← coe_character σ hσ, h]

end Representation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RepresentationTheory.AsModule.Projective
import TauCeti.RepresentationTheory.AsModule.Projective.BaseChange
import TauCeti.RepresentationTheory.BaseChange.Charpoly
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Injective
import TauCeti.RepresentationTheory.GroupAlgebra.ProjectiveLift

/-!
# Projective modules over `O[G]` are determined by their characters

Let `O` be a local ring and `G` a finite group, and let `ρ` and `σ` be representations of `G` on
finitely generated `O`-modules, projective over `O[G]`. This file proves that `ρ` and `σ` are
equivalent as soon as they have the same characteristic polynomials, and, when `O` has no additive
torsion, as soon as they have the same traces. More generally these can be compared after extending
scalars to any nontrivial commutative `O`-algebra `L`, without additive torsion in the case of
traces. The main case is that of a discrete valuation ring `O` of characteristic zero in its
fraction field `L = K`: two projective `O[G]`-modules are isomorphic exactly when their characters
over `K` are equal. For `O = ℤ_[p]` this is Swan's theorem
`TauCeti.nonempty_linearEquiv_of_projective_of_tensorRat`.

For lattices that are not projective this fails: over `O = ℤ₂`, the group `C₂` acts on `ℤ₂ ⊕ ℤ₂` by
the swap and by `diag (1, -1)`, with the same character `1 + sgn`, but the two lattices are not
isomorphic.

## Proof

Let `k` be the residue field of `O`. The reductions `k ⊗ ρ` and `k ⊗ σ` are projective over `k[G]`
and have the same characteristic polynomials, so they are equivalent
(`Representation.nonempty_equiv_iff_charpoly_eq_of_projective`, which rests on the nonsingularity of
the Cartan matrix). Since `ρ` is projective, an equivalence `k ⊗ ρ ≃ k ⊗ σ` is the reduction of an
intertwining map `ρ → σ`, which is an equivalence by Nakayama's lemma
(`Representation.nonempty_equiv_baseChange_residueField_iff_of_projective`). Completeness of `O` is
not needed. Equal characteristic polynomials over `L` give equal ones over `k`, since the kernel of
`O → L` lies in the maximal ideal. Equal characters over `L` give equal characteristic polynomials
over `L` by Newton's identities, if `L` has no additive torsion.

## Main results

* `Representation.nonempty_equiv_iff_charpoly_baseChange_eq_of_projective`: projective
  representations over `O` are equivalent if and only if their extensions to `L` have the same
  characteristic polynomials.
* `Representation.nonempty_equiv_iff_charpoly_eq_of_projective_of_isLocalRing`: the same for the
  characteristic polynomials over `O`.
* `Representation.nonempty_equiv_baseChange_iff_of_projective`: projective representations over `O`
  are equivalent if and only if their extensions to `L` are.
* `Representation.nonempty_equiv_iff_character_baseChange_eq_of_projective`: projective
  representations over `O` are equivalent if and only if their characters over `L` are equal, if `L`
  has no additive torsion.
* `Representation.nonempty_equiv_iff_trace_eq_of_projective`: the same for the traces over `O`, if
  `O` has no additive torsion.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Corollary 10.3.3.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §16.1.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {O G : Type*} [CommRing O] [IsLocalRing O] {V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module.Finite O V] [AddCommGroup W] [Module O W]
  [Module.Finite O W] (ρ : Representation O G V) (σ : Representation O G W)
  [Module.Projective O[G] ρ.asModule] [Module.Projective O[G] σ.asModule]

/-- **Projective representations over a local ring are determined by the characteristic polynomials
of a scalar extension.** Let `O` be a local ring and `L` a nontrivial commutative `O`-algebra, for
instance the fraction field or the residue field of `O`, of any characteristic. The modules are
automatically free over `O`, by `Representation.free_of_projective_asModule`; freeness is assumed so
that characteristic polynomials make sense. -/
theorem nonempty_equiv_iff_charpoly_baseChange_eq_of_projective [Module.Free O V] [Module.Free O W]
    (L : Type*) [CommRing L] [Nontrivial L] [Algebra O L] :
    Nonempty (ρ.Equiv σ) ↔
      ∀ g, (baseChange L ρ g).charpoly = (baseChange L σ g).charpoly := by
  refine ⟨fun ⟨e⟩ ↦ (e.baseChange L).charpoly_apply_eq, fun h ↦ ?_⟩
  rw [← nonempty_equiv_baseChange_residueField_iff_of_projective,
    nonempty_equiv_iff_charpoly_eq_of_projective]
  intro g
  have hL := h g
  rw [charpoly_baseChange_apply, charpoly_baseChange_apply] at hL ⊢
  ext i
  have hi := congrArg (fun P : Polynomial L ↦ P.coeff i) hL
  simp only [Polynomial.coeff_map] at hi ⊢
  -- The kernel of `O → L` lies in the maximal ideal.
  rw [← sub_eq_zero, ← map_sub] at hi ⊢
  exact (IsLocalRing.residue_eq_zero_iff _).mpr
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (algebraMap O L)) hi)

/-- **Projective representations over a local ring are determined by their characteristic
polynomials.** The modules are automatically free over the local ring, by
`Representation.free_of_projective_asModule`; freeness is assumed so that characteristic polynomials
make sense. -/
theorem nonempty_equiv_iff_charpoly_eq_of_projective_of_isLocalRing [Module.Free O V]
    [Module.Free O W] : Nonempty (ρ.Equiv σ) ↔ ∀ g, (ρ g).charpoly = (σ g).charpoly := by
  refine ⟨fun ⟨e⟩ ↦ e.charpoly_apply_eq, fun h ↦ ?_⟩
  rw [nonempty_equiv_iff_charpoly_baseChange_eq_of_projective ρ σ O]
  exact fun g ↦ by rw [charpoly_baseChange_apply, charpoly_baseChange_apply, h]

/-- **Projective `O[G]`-modules are determined by their scalar extensions.** Let `O` be a local ring
and `L` a nontrivial commutative `O`-algebra, for instance the fraction field of `O`, of any
characteristic. Two representations of a finite group on finitely generated `O`-modules, projective
over `O[G]`, are equivalent if and only if their scalar extensions to `L` are. -/
theorem nonempty_equiv_baseChange_iff_of_projective (L : Type*) [CommRing L] [Nontrivial L]
    [Algebra O L] :
    Nonempty ((baseChange L ρ).Equiv (baseChange L σ)) ↔ Nonempty (ρ.Equiv σ) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨e.baseChange L⟩⟩
  have := ρ.free_of_projective_asModule
  have := σ.free_of_projective_asModule
  exact (nonempty_equiv_iff_charpoly_baseChange_eq_of_projective ρ σ L).mpr e.charpoly_apply_eq

/-- **Projective `O[G]`-modules are determined by their characters** (Webb, Corollary 10.3.3). Let
`O` be a local ring, `L` a nontrivial commutative `O`-algebra without additive torsion, for instance
the fraction field of a discrete valuation ring of characteristic zero, and `G` a finite group. Two
representations of `G` on finitely generated `O`-modules, projective over `O[G]`, are equivalent if
and only if their scalar extensions to `L` have the same character. -/
theorem nonempty_equiv_iff_character_baseChange_eq_of_projective (L : Type*) [CommRing L]
    [Nontrivial L] [IsAddTorsionFree L] [Algebra O L] :
    Nonempty (ρ.Equiv σ) ↔ (baseChange L ρ).character = (baseChange L σ).character := by
  refine ⟨fun ⟨e⟩ ↦ char_iso (e.baseChange L), fun h ↦ ?_⟩
  have := ρ.free_of_projective_asModule
  have := σ.free_of_projective_asModule
  have : CharZero L := ⟨fun m n hmn ↦ IsAddTorsionFree.nsmul_left_injective
    (one_ne_zero (α := L)) (by simpa using hmn)⟩
  refine (nonempty_equiv_iff_charpoly_baseChange_eq_of_projective ρ σ L).mpr fun g ↦
    LinearMap.charpoly_eq_of_trace_pow_eq ?_ fun j _ _ ↦ ?_
  · simpa [character] using congrFun h 1
  · rw [← map_pow, ← map_pow]
    exact congrFun h (g ^ j)

/-- **Projective representations over a local ring without additive torsion are determined by their
traces.** -/
theorem nonempty_equiv_iff_trace_eq_of_projective [IsAddTorsionFree O] :
    Nonempty (ρ.Equiv σ) ↔
      ∀ g, LinearMap.trace O V (ρ g) = LinearMap.trace O W (σ g) := by
  have := ρ.free_of_projective_asModule
  have := σ.free_of_projective_asModule
  rw [nonempty_equiv_iff_character_baseChange_eq_of_projective ρ σ O, funext_iff]
  simp [character, LinearMap.trace_baseChange]

end Representation

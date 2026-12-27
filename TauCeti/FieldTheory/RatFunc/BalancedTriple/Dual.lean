/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basis
public import TauCeti.LinearAlgebra.Dual.Lattice
import TauCeti.FieldTheory.RatFunc.Laurent.Regular
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# The dual of a balanced triple

Let `(Q, L₀, L_∞)` be a balanced triple in a vector space `V` over `K(T)`, and let
`E = Q ∩ L₀ ∩ L_∞`. The functionals on `V` that take values in `K[T, T⁻¹]` on `Q`, in `A₀` on `L₀`,
and in `A_∞` on `L_∞` form the *dual triple* in the dual space of `V`. Its intersection consists of
the functionals that take values in `K` on `E`, because `E` generates all three members and
`K = K[T, T⁻¹] ∩ A₀ ∩ A_∞`.

If `V` is finite-dimensional, then the dual triple is balanced: a `K`-basis of `E` is a basis of
`V`, and its dual basis spans the three members of the dual triple. This fails if `V` is
infinite-dimensional, since the functionals that are integral on `Q` need not span the dual space.

## Main results

* `TauCeti.IsBalancedTriple.latticeSections_dualLattice`: the intersection of the dual triple is the
  `K`-dual of `E`.
* `TauCeti.IsBalancedTriple.dualLattice`: for finite-dimensional `V`, the dual triple is balanced.
* `TauCeti.IsBalancedTriple.latticeSections_dualLattice_eq_span_range_dualBasis`: the dual of a
  finite basis of `E` spans the intersection of the dual triple.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485,
  Lemma 2.2.3.
-/

public section

namespace TauCeti

open RationalSpecialization

namespace IsBalancedTriple

variable {K V : Type*} [Field K] [AddCommGroup V] [Module (RatFunc K) V] [Module K V]
  [IsScalarTower K (RatFunc K) V]
  {Q : Submodule (laurentToRatFunc K).range V} {L₀ : Submodule (regularSubring (0 : K)) V}
  {L_inf : Submodule (Place.infty K).integers V}

/-- For a balanced triple, a functional is integral on `Q`, on `L₀` and on `L_∞` exactly when it
takes values in `K` on `E = Q ∩ L₀ ∩ L_∞`. -/
theorem latticeSections_dualLattice (h : IsBalancedTriple Q L₀ L_inf) :
    latticeSections (Q.dualLattice (RatFunc K)) (L₀.dualLattice (RatFunc K))
      (L_inf.dualLattice (RatFunc K)) = (latticeSections Q L₀ L_inf).dualLattice (RatFunc K) := by
  ext φ
  have hQ : φ ∈ Q.dualLattice (RatFunc K) ↔ ∀ x ∈ latticeSections Q L₀ L_inf,
      φ x ∈ (1 : Submodule (laurentToRatFunc K).range (RatFunc K)) := by
    conv_lhs => rw [← h.span_latticeSections_eq_form]
    exact Submodule.mem_dualLattice_span_iff _ φ
  have h₀ : φ ∈ L₀.dualLattice (RatFunc K) ↔ ∀ x ∈ latticeSections Q L₀ L_inf,
      φ x ∈ (1 : Submodule (regularSubring (0 : K)) (RatFunc K)) := by
    conv_lhs => rw [← h.span_latticeSections_eq_zeroLattice]
    exact Submodule.mem_dualLattice_span_iff _ φ
  have h_inf : φ ∈ L_inf.dualLattice (RatFunc K) ↔ ∀ x ∈ latticeSections Q L₀ L_inf,
      φ x ∈ (1 : Submodule (Place.infty K).integers (RatFunc K)) := by
    conv_lhs => rw [← h.span_latticeSections_eq_inftyLattice]
    exact Submodule.mem_dualLattice_span_iff _ φ
  rw [mem_latticeSections, hQ, h₀, h_inf, Submodule.mem_dualLattice]
  simp only [← forall_and, Submodule.mem_one]
  -- An element of `K(T)` that lies in `K[T, T⁻¹]`, in `A₀` and in `A_∞` is a constant.
  refine forall₂_congr fun x _ => ⟨fun ⟨⟨p, hp⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [Subalgebra.algebraMap_def] at hp
    rw [Algebra.algebraMap_ofSubring, Subring.subtype_apply] at hr
    rw [ValuationSubring.algebraMap_apply] at hs
    exact exists_algebraMap_ratFunc_eq_iff.2 ⟨hp ▸ p.property, hr ▸ r.property, hs ▸ s.property⟩
  · exact ⟨⟨_, (IsScalarTower.algebraMap_apply K _ (RatFunc K) c).symm.trans hc⟩,
      ⟨_, (IsScalarTower.algebraMap_apply K _ (RatFunc K) c).symm.trans hc⟩,
      ⟨_, (IsScalarTower.algebraMap_apply K _ (RatFunc K) c).symm.trans hc⟩⟩

/-- **The dual of a balanced triple is balanced** (Kashiwara), if `V` is finite-dimensional over
`K(T)`. -/
protected theorem dualLattice [FiniteDimensional (RatFunc K) V] (h : IsBalancedTriple Q L₀ L_inf) :
    IsBalancedTriple (Q.dualLattice (RatFunc K)) (L₀.dualLattice (RatFunc K))
      (L_inf.dualLattice (RatFunc K)) := by
  classical
  let b := Module.Basis.ofVectorSpace K (latticeSections Q L₀ L_inf)
  have := Module.Finite.finite_basis (h.basis b)
  simpa only [← Module.Basis.dualLattice_span, h.span_range_basis_eq_form,
    h.span_range_basis_eq_zeroLattice, h.span_range_basis_eq_inftyLattice] using
    (h.basis b).dualBasis.isBalancedTriple_span_range

/-- For a balanced triple and a finite `K`-basis `b` of `E = Q ∩ L₀ ∩ L_∞`, the basis of the dual
space dual to `b` spans the intersection of the dual triple over `K`. -/
theorem latticeSections_dualLattice_eq_span_range_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    (h : IsBalancedTriple Q L₀ L_inf) (b : Module.Basis ι K (latticeSections Q L₀ L_inf)) :
    latticeSections (Q.dualLattice (RatFunc K)) (L₀.dualLattice (RatFunc K))
      (L_inf.dualLattice (RatFunc K)) = Submodule.span K (Set.range (h.basis b).dualBasis) := by
  rw [h.latticeSections_dualLattice, ← Module.Basis.dualLattice_span, funext (h.basis_apply b),
    b.span_range_coe]

end IsBalancedTriple

end TauCeti

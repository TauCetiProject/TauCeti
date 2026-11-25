/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Basic

/-!
# Faithful Chevalley line representations

For every closed subgroup of a finite-type affine group over a field, a faithful
finite-dimensional comodule contains a unimodular vector whose line stabilizer is that subgroup.
Take the Chevalley line in an exterior-power representation, add a faithful comodule, and embed
its generator as `(m, 0)`. This preserves the line stabilizer and makes the representation faithful.

Equality of Hopf ideals is recovered from points over all commutative value algebras, retaining
the subgroup's infinitesimal structure. Neither algebraic closedness nor reducedness is needed.

Faithfulness also realizes stabilizers of complete flags as closed subgroups of upper triangular
groups. Their solvability supplies the solvability argument in the proof of completeness of `G/B`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorems 4.9 and 4.27.
* J. E. Humphreys, *Linear Algebraic Groups*, §11.5 and §21.3.
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti.HopfIdeal

attribute [local instance] Comodule.exteriorPower Comodule.Prod

/-- **Chevalley's theorem in a faithful representation.** Every closed subgroup of a finite-type
affine group over a field is the scheme-theoretic stabilizer of a line in a faithful
finite-dimensional comodule. No algebraic closedness or reducedness is required. -/
theorem exists_isFaithful_line_stabilizer {k H : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] (I : HopfIdeal k H) :
    ∃ (M : FGComoduleCat.{u, u, u} k H) (m : M) (_hm : Module.IsUnimodular k m),
      Comodule.IsFaithful (k := k) (H := H) (V := M) ∧
        (Submodule.span k {m}).stabilizerHopfIdeal H = I := by
  let K := _root_.CommHopfAlgCat.of k H
  have := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨U, n, hU, m, hm, hLI⟩ :=
    I.exists_finite_subcomodule_exteriorPower_unimodular_line_stabilizer (H := K)
      (IsNoetherian.noetherian I.toIdeal)
  let : Module.Finite k U := hU
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup (⋀[k]^n U) := Module.addCommMonoidToAddCommGroup k
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let M := FGComoduleCat.of (R := k) (C := H) ((⋀[k]^n U) × V)
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm
  refine ⟨M, ((m : ⋀[k]^n U), 0),
    Module.isUnimodular_of_apply_eq_one (f := f.comp (LinearMap.fst k _ V)) hf,
    hV.prod_right, ?_⟩
  change (k ∙ (m, (0 : V))).stabilizerHopfIdeal H = I
  have hspan : k ∙ (m, (0 : V)) = (k ∙ m).prod (⊥ : Submodule k V) := by
    simpa only [Submodule.map_span, Set.image_singleton, LinearMap.inl_apply] using
      (Submodule.map_inl (k ∙ m) (M₂ := V))
  rw [hspan, Submodule.stabilizerHopfIdeal_prod_bot]
  exact hLI

end TauCeti.HopfIdeal

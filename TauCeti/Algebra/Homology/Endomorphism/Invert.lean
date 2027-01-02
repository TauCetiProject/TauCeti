/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Endomorphism.FixedPoints
public import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
public import TauCeti.CategoryTheory.Endofunctor.Invert
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Derived Frobenius fixed points after inverting an element

Let `M` be a complex with an endomorphism `φ`, as an algebra of the identity functor, and let `t`
and `w` be commuting endomorphisms of `M` with `w ∘ φ ∘ t = tᵏ ∘ φ`: the actions of `t, w ∈ B` for
a `σ`-semilinear `φ` with `σ(t) w = tᵏ`. The inversion `M[1/t]` with its extension of `φ` is
`CategoryTheory.Endofunctor.Algebra.invert`, built for any category in
`TauCeti.CategoryTheory.Endofunctor.Invert`. This file studies the derived Frobenius fixed points
`(M[1/t])^{φ=1}`.

For complexes in an abelian category whose sequential colimits are exact, such as modules over a
ring, inverting `t` preserves equivariant quasi-isomorphisms, so it induces isomorphisms of derived
fixed points (`CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_invertMap`). If `t`
already acts by a quasi-isomorphism, inverting it does not change the derived fixed points
(`CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_toInvert`), and if `t` is
nilpotent, for instance `t = 0`, the derived fixed points of `M[1/t]` vanish
(`CategoryTheory.Endofunctor.Algebra.isZero_fixedPoints_invert_of_isNilpotent`).

## Main results

* `CategoryTheory.Endofunctor.Algebra.quasiIso_invertMap_f` and
  `CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_invertMap`: inverting `t`
  preserves equivariant quasi-isomorphisms, and hence isomorphisms of derived fixed points.
* `CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_toInvert`: if `t` is a
  quasi-isomorphism then `M^{φ=1} ⟶ (M[1/t])^{φ=1}` is an isomorphism.
* `CategoryTheory.Endofunctor.Algebra.isZero_fixedPoints_invert_of_isNilpotent`: if `t` is
  nilpotent then `(M[1/t])^{φ=1} = 0`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, §9, Lemma 9.2.
-/

public section

noncomputable section

universe w₁ v u

open CategoryTheory Limits

namespace CategoryTheory.Endofunctor.Algebra

section FixedPoints

variable {C : Type u} [Category.{v} C] [Abelian C] {M N : Algebra (𝟭 (CochainComplex C ℤ))}
  {t w : End M.a} {k : ℕ} (htw : Commute t w)
  (h : w * (.of M.str : End M.a) * t = t ^ k * .of M.str)

section Exact

variable [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]

/-- If `t` acts on `M` by a quasi-isomorphism, then `M ⟶ M[1/t]` is a quasi-isomorphism, in an
abelian category with exact sequential colimits. -/
instance quasiIso_toInvert_f [QuasiIso t.asHom] : QuasiIso (M.toInvert htw h).f := by
  rw [toInvert_f]
  exact HomologicalComplex.quasiIso_ι_of_isColimit_of_quasiIso_map_succ (colimit.isColimit _)
    (m := 0) fun _ _ ↦ by
      rw [Functor.ofSequence_map_homOfLE_succ]
      infer_instance

variable {t' w' : End N.a} (htw' : Commute t' w')
  (h' : w' * (.of N.str : End N.a) * t' = t' ^ k * .of N.str) (f : M ⟶ N)
  (hft : t.asHom ≫ f.f = f.f ≫ t'.asHom) (hfw : w.asHom ≫ f.f = f.f ≫ w'.asHom)

/-- Inverting `t` preserves equivariant quasi-isomorphisms, in an abelian category with exact
sequential colimits. -/
instance quasiIso_invertMap_f [QuasiIso f.f] : QuasiIso (invertMap htw h htw' h' f hft hfw).f :=
  let α : t.iterateDiagram ⟶ t'.iterateDiagram :=
    NatTrans.ofSequence (fun _ ↦ f.f) fun _ ↦ by simpa using hft
  have : ∀ n, QuasiIso (α.app n) := fun _ ↦ ‹QuasiIso f.f›
  TauCeti.quasiIso_of_isColimit (colimit.isColimit _) (colimit.isColimit _) α _ fun n ↦ by
    simp [α]

variable [HasDerivedCategory.{w₁} C]

/-- If `t` acts on `M` by a quasi-isomorphism, then inverting `t` does not change the derived fixed
points: `M^{φ=1} ⟶ (M[1/t])^{φ=1}` is an isomorphism. -/
theorem isIso_fixedPointsFunctor_map_toInvert [QuasiIso t.asHom] :
    IsIso (TauCeti.fixedPointsFunctor.map (M.toInvert htw h)) :=
  inferInstance

/-- An equivariant quasi-isomorphism commuting with the actions of `t` and `w` induces an
isomorphism `(M[1/t])^{φ=1} ≅ (N[1/t])^{φ=1}` of derived fixed points. -/
theorem isIso_fixedPointsFunctor_map_invertMap [QuasiIso f.f] :
    IsIso (TauCeti.fixedPointsFunctor.map (invertMap htw h htw' h' f hft hfw)) :=
  inferInstance

end Exact

/-- If `t` is nilpotent, for instance `t = 0`, then `M[1/t]` is zero, and so are its derived fixed
points `(M[1/t])^{φ=1}`. -/
theorem isZero_fixedPoints_invert_of_isNilpotent [HasColimit t.iterateDiagram]
    [HasDerivedCategory.{w₁} C] (ht : IsNilpotent t) : IsZero (M.invert htw h).fixedPoints :=
  isZero_fixedPoints_of_isZero _
    (DerivedCategory.Q.map_isZero (End.isZero_iterateColimit_of_isNilpotent ht))

end FixedPoints

/-! The exactness hypotheses hold for complexes of modules over a ring, such as `ℤ/pⁿ`. -/

example (R : Type) [Ring R] : HasExactColimitsOfShape ℕ (ModuleCat.{0} R) :=
  inferInstance

end CategoryTheory.Endofunctor.Algebra

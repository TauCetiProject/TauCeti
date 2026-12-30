/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FrobeniusClass
public import TauCeti.RepresentationTheory.TwistDecomposition.Basic

/-!
# Twist classes of constant characters of an étale fundamental group

Let `f : X ⟶ Spec k` be a scheme over a finite field `k`, and choose a geometric Frobenius `Φ i` in
the étale fundamental group of `X` at each member of a family of points `z i`. Let `d i` be the
degree `[κ(z i) : k]`. A character `χ` of the étale fundamental group of `Spec k` with value `b` at
the geometric Frobenius pulls back to a character of the fundamental group of `X` with value
`b ^ d i` at `Φ i`, so the pullback has the twist class of `b`
(`TauCeti.FiniteEtaleScheme.hasTwistClass_ofLinearCharacter_comp_mapAutFiber`). This is the
geometric source of the twist classes of `Representation.HasTwistClass`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (1.2.7).
-/

public section

open AlgebraicGeometry CategoryTheory Representation

universe u

namespace TauCeti.FiniteEtaleScheme

variable {K : Type*} [Field K] [Algebra ℚ K] {q : ℝ}
  {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] {X : Scheme.{u}} {x : Spec (.of Ω) ⟶ X}

/-- **Constant characters have a twist class.** Let `Φ i` be a geometric Frobenius at the point
`z i`, of degree `d i` over the finite field `k`. The pullback to the fundamental group of `X` of a
character `χ` of the fundamental group of `Spec k` has the twist class of the value of `χ` at the
geometric Frobenius of `k`. -/
theorem hasTwistClass_ofLinearCharacter_comp_mapAutFiber (f : X ⟶ Spec (.of k))
    (h : x ≫ f = Spec.algebraMap k Ω) {ι : Type*} {z : ι → X}
    [∀ i, Finite (X.residueField (z i))] {Φ : ι → EtaleFundamentalGroup x}
    (hΦ : ∀ i, IsGeometricFrobenius (z i) (Φ i)) {d : ι → ℕ+}
    (hd : ∀ i, (d i : ℕ) = f.residueDegree (z i))
    (χ : EtaleFundamentalGroup (Spec.algebraMap k Ω) →* Kˣ) :
    (ofLinearCharacter (χ.comp (mapAutFiber f h : EtaleFundamentalGroup x →*
      EtaleFundamentalGroup (Spec.algebraMap k Ω)))).HasTwistClass Φ d
        (χ (geometricFrobenius k Ω) : TwistClass K q) :=
  hasTwistClass_ofLinearCharacter fun i ↦ by
    simp [(hΦ i).mapAutFiber_eq_geometricFrobenius_pow f h, hd i]

end TauCeti.FiniteEtaleScheme

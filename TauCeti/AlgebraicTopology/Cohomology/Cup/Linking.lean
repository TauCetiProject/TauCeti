/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.GroupTheory.Torsion
public import TauCeti.Algebra.Category.ModuleCat.RatAddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Injective
import TauCeti.Algebra.Module.Torsion.Free.Quotient
import TauCeti.AlgebraicTopology.Cohomology.Cup.Bockstein
import TauCeti.GroupTheory.Divisible.Extension

/-!
# The torsion linking pairing of integral cohomology

Let `X` be a space, write `Hⁿ(X; ℤ)` for its integral cohomology `TopCat.integralCohomology` and
`Hⁿ(X; ℚ/ℤ)` for its cohomology with values in the rational circle `ℚ/ℤ = AddCircle (1 : ℚ)`, and
let `β : Hᵖ(X; ℚ/ℤ) ⟶ Hᵖ⁺¹(X; ℤ)` be the Bockstein homomorphism of the coefficient sequence
`0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0` (`ModuleCat.ratAddCircleShortComplex`). For an integral homology class
`z ∈ Hₙ(X; ℤ)` and `p + q = n`, the **torsion linking pairing** against `z`
(`TopCat.torsionLinkingPairing`) is the biadditive map

`Tors Hᵖ⁺¹(X; ℤ) × Tors H^q(X; ℤ) ⟶ ℚ/ℤ`,   `(α, b) ↦ ⟨u ⌣ b, z⟩`   for any `u` with `β u = α`,

where `u ⌣ b ∈ Hⁿ(X; ℚ/ℤ)` is the cup product along the action of `ℤ` on `ℚ/ℤ` and `⟨-, z⟩` is the
Kronecker pairing. For a closed connected oriented `n`-manifold and `z` its fundamental class, this
is the Bockstein description of the linking form on the torsion of its homology, transported along
Poincaré duality (Conway–Friedl–Herrmann, Section 2).

Two facts make this well defined, both resting on the fact that `Hᵏ(X; ℚ)` has no torsion, since
multiplication by a nonzero integer is bijective on it
(`TopCat.eq_zero_of_isOfFinAddOrder_singularCohomology_rat`):

* every torsion class `α` is a Bockstein: its image in `Hᵖ⁺¹(X; ℚ)` is torsion, hence zero, so
  `α` lies in the image of `β` by exactness of the coefficient sequence
  (`TopCat.exists_singularCohomologyBockstein_eq_of_mem_torsion`);
* the product `u ⌣ b` does not depend on the choice of `u` when `b` is torsion: two choices differ
  by the reduction of a rational class `r`, and `r ⌣ b ∈ Hⁿ(X; ℚ)` is torsion, hence zero
  (`TopCat.singularCup_eq_of_singularCohomologyBockstein_eq`).

The pairing is natural in the space (`TopCat.torsionLinkingPairing_naturality`), and it satisfies
the **symmetry law** (`TopCat.torsionLinkingPairing_symm`): for torsion classes
`α ∈ Hᵖ⁺¹(X; ℤ)` and `b ∈ H^(q+1)(X; ℤ)` with `p + q + 1 = n`,

`L(α, b) = (-1)^((p + 1)(q + 1)) L(b, α)`.

Indeed, for Bockstein lifts `β u = α` and `β v = b`, the mixed-coefficient Bockstein identity
`β u ⌣ v = (-1)^(p + 1) u ⌣ β v` (`TopCat.singularCup_singularCohomologyBockstein_eq_zsmul`, for the
pairing `ModuleCat.ratAddCircleMul` of `ℚ` with itself) and graded commutativity
`v ⌣ α = (-1)^((p + 1) q) α ⌣ v` (`TopCat.singularCup_gradedComm`) combine to
`u ⌣ b = (-1)^((p + 1)(q + 1)) v ⌣ α` in `Hⁿ(X; ℚ/ℤ)`.

**Nonsingularity.** By graded commutativity and the identity `⟨b ⌣ u, z⟩ = ⟨u, z ⌢ b⟩`, the
pairing is a Kronecker pairing with a cap product, `L(α, b) = (-1)^(p q) ⟨u, z ⌢ b⟩` for `β u = α`
(`TopCat.torsionLinkingPairing_eq_singularKronecker_singularCapAddHom`). Suppose `Hₚ(X; ℤ)` finitely
generated. As `ℚ` and `ℚ/ℤ` are injective, `Hᵖ(X; ℚ) = Hom(Hₚ(X; ℤ), ℚ)` and
`Hᵖ(X; ℚ/ℤ) = Hom(Hₚ(X; ℤ), ℚ/ℤ)` through the Kronecker pairing. Then:

* a class `u ∈ Hᵖ(X; ℚ/ℤ)` pairing trivially with the torsion of `Hₚ(X; ℤ)` factors through the
  free group `Hₚ(X; ℤ) ⧸ torsion`, so it lifts to a rational class and `β u = 0`
  (`TopCat.singularCohomologyBockstein_eq_zero_of_singularKronecker_eq_zero`);
* every character of the torsion of `Hₚ(X; ℤ)` extends to `Hₚ(X; ℤ)`, as `ℚ/ℤ` is divisible, and is
  the pairing with a class whose Bockstein is torsion
  (`TopCat.exists_singularCohomologyBockstein_mem_torsion_and_singularKronecker_eq`).

Consequently, when capping with `z` is a bijection `H^q(X; ℤ) → Hₚ(X; ℤ)`, as for the fundamental
class of a closed oriented manifold, the pairing is **nonsingular**: `α ↦ L(α, -)` is a bijection
from `Tors Hᵖ⁺¹(X; ℤ)` onto the characters `Tors H^q(X; ℤ) → ℚ/ℤ`
(`TopCat.bijective_torsionLinkingPairing`). This is the classical identification
`Tors Hᵖ⁺¹(X; ℤ) ≅ Ext(Hₚ(X; ℤ), ℤ) ≅ Hom(Tors Hₚ(X; ℤ), ℚ/ℤ)` of the universal coefficient theorem,
read through the Bockstein.

## Main definitions and results

* `TopCat.torsionLinkingPairing`: the torsion linking pairing against an integral homology class,
  with `TopCat.torsionLinkingPairing_apply` its value through any Bockstein lift.
* `TopCat.exists_singularCohomologyBockstein_eq_of_mem_torsion`: a torsion class of integral
  cohomology is the Bockstein of a class with values in `ℚ/ℤ`.
* `TopCat.singularCup_eq_of_singularCohomologyBockstein_eq`: classes with values in `ℚ/ℤ` with the
  same Bockstein have the same cup product with a torsion integral class.
* `TopCat.torsionLinkingPairing_naturality`: naturality along continuous maps.
* `TopCat.torsionLinkingPairing_symm`: the symmetry law.
* `TopCat.torsionLinkingPairing_eq_singularKronecker_singularCapAddHom`: the pairing as a
  Kronecker pairing with a cap product.
* `TopCat.singularCohomologyBockstein_eq_zero_of_singularKronecker_eq_zero` and
  `TopCat.exists_singularCohomologyBockstein_mem_torsion_and_singularKronecker_eq`: the Bockstein
  against the torsion of homology, for finitely generated homology.
* `TopCat.bijective_torsionLinkingPairing`: nonsingularity, when capping with `z` is bijective.

## References

* A. Conway, S. Friedl and G. Herrmann, *Linking forms revisited*, Pure Appl. Math. Q. 12 (2016),
  Section 2, equation (2.2) and Lemmas 2.5 and 2.6.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2 (the universal coefficient theorem), Section 3.3 (the identity
  `⟨ψ, x ⌢ φ⟩ = ⟨φ ⌣ ψ, x⟩`), and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti ModuleCat

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopCat

variable {X : TopCat.{0}}

/-- **Torsion integral classes are Bocksteins**: a torsion class `α ∈ Hᵖ⁺¹(X; ℤ)` is the Bockstein
`β u` of a class `u ∈ Hᵖ(X; ℚ/ℤ)`, for the coefficient sequence `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0`. -/
theorem exists_singularCohomologyBockstein_eq_of_mem_torsion {p : ℕ}
    {α : X.integralCohomology (p + 1)}
    (hα : α ∈ AddCommGroup.torsion (X.integralCohomology (p + 1))) :
    ∃ u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p,
      X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α := by
  -- The image of `α` in `Hᵖ⁺¹(X; ℚ)` is torsion, hence zero.
  exact (ShortComplex.moduleCat_exact_iff _).1 (X.singularCohomology_exact_coefficient₁
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ ratAddCircleShortComplex_shortExact p (p + 1) rfl) α <|
    eq_zero_of_isOfFinAddOrder_singularCohomology_rat <| (AddCommGroup.mem_torsion _).1 <|
      AddSubgroup.mem_comap.1 <|
        AddCommGroup.le_comap_torsion (ModuleCat.Hom.hom _).toAddMonoidHom hα

/-- **The cup product with a torsion class only sees the Bockstein**: if `u, u' ∈ Hᵖ(X; ℚ/ℤ)` have
the same Bockstein in `Hᵖ⁺¹(X; ℤ)` and `b ∈ H^q(X; ℤ)` is torsion, then `u ⌣ b = u' ⌣ b` in
`Hⁿ(X; ℚ/ℤ)`, `p + q = n`, the cup products being taken along the action of `ℤ` on `ℚ/ℤ`. -/
theorem singularCup_eq_of_singularCohomologyBockstein_eq {p q n : ℕ} (h : p + q = n)
    {u u' : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p}
    (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ratAddCircleShortComplex_shortExact p (p + 1) rfl u =
      X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ratAddCircleShortComplex_shortExact p (p + 1) rfl u')
    {b : X.integralCohomology q} (hb : b ∈ AddCommGroup.torsion (X.integralCohomology q)) :
    X.singularCup ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u b =
      X.singularCup ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u'
        b := by
  -- `u - u'` is the reduction of a rational class `r`, by exactness of the coefficient sequence.
  obtain ⟨r, hr⟩ := (ShortComplex.moduleCat_exact_iff _).1 (X.singularCohomology_exact_coefficient₃
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ ratAddCircleShortComplex_shortExact p (p + 1) rfl) (u - u')
    (by rw [map_sub, hu, sub_self])
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  dsimp only at hr
  -- The reduction of `r` cupped with `b` is the reduction of the rational class `r ⌣ b`.
  rw [← hr, singularCup_homologyMap_linearYonedaObjMap_left,
    MonoidalCategory.rightUnitor_naturality, ← homologyMap_linearYonedaObjMap_singularCup]
  suffices hz : X.singularCup ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ ℚ)).hom p q n h r b = 0 by
    rw [hz, map_zero]
  -- `r ⌣ b` is torsion, hence zero.
  exact eq_zero_of_isOfFinAddOrder_singularCohomology_rat <| (AddCommGroup.mem_torsion _).1 <|
    AddSubgroup.mem_comap.1 <| AddCommGroup.le_comap_torsion (X.singularCup ℤ integralCoeffComul
      (ρ_ (ModuleCat.of ℤ ℚ)).hom p q n h r).toAddMonoidHom hb

/-- The value `⟨u ⌣ b, z⟩` of the torsion linking pairing, for the chosen Bockstein lift `u` of
`α`. -/
private def torsionLinkingValue (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1))) (b : X.integralCohomology q) :
    AddCircle (1 : ℚ) :=
  (X.singularKronecker ℤ n (X.singularCup ℤ integralCoeffComul
    (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h
    (exists_singularCohomologyBockstein_eq_of_mem_torsion α.property).choose b)).hom z

/-- The value of the torsion linking pairing can be computed with any Bockstein lift. -/
private lemma torsionLinkingValue_eq (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1))) {b : X.integralCohomology q}
    (hb : b ∈ AddCommGroup.torsion (X.integralCohomology q))
    (u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p)
    (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α) :
    torsionLinkingValue p q n h z α b =
      (X.singularKronecker ℤ n (X.singularCup ℤ integralCoeffComul
        (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u b)).hom z := by
  rw [torsionLinkingValue, singularCup_eq_of_singularCohomologyBockstein_eq h (u' := u) _ hb]
  rw [(exists_singularCohomologyBockstein_eq_of_mem_torsion α.property).choose_spec, hu]

/-- **The torsion linking pairing** of the integral cohomology of `X` against an integral homology
class `z ∈ Hₙ(X; ℤ)`, for `p + q = n`: the biadditive map
`Tors Hᵖ⁺¹(X; ℤ) × Tors H^q(X; ℤ) ⟶ ℚ/ℤ` sending `(α, b)` to `⟨u ⌣ b, z⟩` for any
`u ∈ Hᵖ(X; ℚ/ℤ)` whose Bockstein is `α` (`TopCat.torsionLinkingPairing_apply`). -/
def torsionLinkingPairing (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    AddCommGroup.torsion (X.integralCohomology (p + 1)) →+
      AddCommGroup.torsion (X.integralCohomology q) →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk'
    (fun α ↦ AddMonoidHom.mk' (fun b ↦ torsionLinkingValue p q n h z α b) (fun b b' ↦ by
      rw [torsionLinkingValue, torsionLinkingValue, torsionLinkingValue]
      simp only [AddSubgroup.coe_add, map_add, ModuleCat.hom_add, LinearMap.add_apply]))
    (fun α α' ↦ AddMonoidHom.ext fun b ↦ by
      -- Compute all three values with the sum of the chosen lifts of `α` and `α'`.
      obtain ⟨u, hu⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α.property
      obtain ⟨u', hu'⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α'.property
      simp only [AddMonoidHom.mk'_apply, add_apply]
      rw [torsionLinkingValue_eq p q n h z _ b.property (u + u')
          (by rw [map_add, hu, hu', AddSubgroup.coe_add]),
        torsionLinkingValue_eq p q n h z α b.property u hu,
        torsionLinkingValue_eq p q n h z α' b.property u' hu']
      simp only [map_add, ModuleCat.hom_add, LinearMap.add_apply])

/-- **The value of the torsion linking pairing**: if `u ∈ Hᵖ(X; ℚ/ℤ)` has Bockstein `α`, then the
torsion linking pairing of `α` and `b` against `z` is `⟨u ⌣ b, z⟩`. -/
theorem torsionLinkingPairing_apply (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1)))
    (b : AddCommGroup.torsion (X.integralCohomology q))
    (u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p)
    (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α) :
    X.torsionLinkingPairing p q n h z α b =
      (X.singularKronecker ℤ n (X.singularCup ℤ integralCoeffComul
        (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom p q n h u b)).hom z :=
  torsionLinkingValue_eq p q n h z α b.property u hu

/-- **Naturality of the torsion linking pairing**: for a continuous map `f : X ⟶ Y`, the pairing
of the pullbacks `f^* α` and `f^* b` against `z` is the pairing of `α` and `b` against `f_* z`. -/
theorem torsionLinkingPairing_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (Y.integralCohomology (p + 1)))
    (b : AddCommGroup.torsion (Y.integralCohomology q)) :
    X.torsionLinkingPairing p q n h z
        ⟨TopCat.singularCohomologyMap f (p + 1) α, AddSubgroup.mem_comap.1 <|
          AddCommGroup.le_comap_torsion (TopCat.singularCohomologyMap f (p + 1)).hom.toAddMonoidHom
            α.property⟩
        ⟨TopCat.singularCohomologyMap f q b, AddSubgroup.mem_comap.1 <|
          AddCommGroup.le_comap_torsion (TopCat.singularCohomologyMap f q).hom.toAddMonoidHom
            b.property⟩ =
      Y.torsionLinkingPairing p q n h
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map f z) α b := by
  obtain ⟨u, hu⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α.property
  rw [Y.torsionLinkingPairing_apply p q n h _ α b u hu,
    X.torsionLinkingPairing_apply p q n h z _ _ (TopCat.singularCohomologyMap f p u) (by
      rw [← ConcreteCategory.comp_apply, ← singularCohomologyBockstein_naturality
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ ratAddCircleShortComplex_shortExact f p (p + 1) rfl,
        ConcreteCategory.comp_apply, hu])]
  -- Pull the cup product back along `f`, then push the homology class forward.
  refine (congrArg (fun c : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) n ↦ (X.singularKronecker ℤ n c).hom z)
    (singularCup_naturality f ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom
      p q n h u (b : Y.integralCohomology q))).trans ?_
  rw [singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **Symmetry of the torsion linking pairing**: for torsion classes `α ∈ Hᵖ⁺¹(X; ℤ)` and
`b ∈ H^(q+1)(X; ℤ)` and an integral homology class `z ∈ Hₙ(X; ℤ)`, `n = p + q + 1`,

`L(α, b) = (-1)^((p + 1)(q + 1)) L(b, α)`. -/
theorem torsionLinkingPairing_symm (p q n : ℕ) (h : p + (q + 1) = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1)))
    (b : AddCommGroup.torsion (X.integralCohomology (q + 1))) :
    X.torsionLinkingPairing p (q + 1) n h z α b =
      ((-1 : ℤ) ^ ((p + 1) * (q + 1))) • X.torsionLinkingPairing q (p + 1) n (by omega) z b α := by
  obtain ⟨u, hu⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α.property
  obtain ⟨v, hv⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion b.property
  rw [X.torsionLinkingPairing_apply p (q + 1) n h z α b u hu,
    X.torsionLinkingPairing_apply q (p + 1) n (by omega) z b α v hv]
  -- `β u ⌣ v = (-1)^(p + 1) u ⌣ β v`, by the mixed-coefficient Bockstein identity.
  have hB := X.singularCup_singularCohomologyBockstein_eq_zsmul ℤ integralCoeffComul
    ratAddCircleShortComplex_shortExact ratAddCircleShortComplex_shortExact ratAddCircleMul
    (λ_ _).hom (ρ_ _).hom whiskerRight_ratAddCircleShortComplex_f_comp_ratAddCircleMul
    whiskerLeft_ratAddCircleShortComplex_f_comp_ratAddCircleMul p q (p + 1) (q + 1) n rfl rfl
    (by omega) h u v
  -- `v ⌣ β u = (-1)^((p + 1) q) β u ⌣ v`, by graded commutativity.
  have hC := X.singularCup_gradedComm ℤ integralCoeffComul_comm (braiding_rightUnitor _)
    (by omega : (p + 1) + q = n) (α : X.integralCohomology (p + 1)) v
  rw [hu, hv] at hB
  -- The two signs combine to `(-1)^((p + 1)(q + 1))` squared, which is `1`.
  have hsign : ((-1 : ℤ) ^ ((p + 1) * (q + 1)) * ((-1) ^ ((p + 1) * q) * (-1) ^ (p + 1))) = 1 := by
    rw [← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨(p + 1) * (q + 1), by ring⟩
  rw [hC, hB]
  simp [smul_smul, hsign]

/-! ### Nonsingularity -/

section Nonsingular

/-- Capping along the diagonal of `ULift ℤ` and the left unitor, into homology with chain
coefficients `ULift ℤ`, is capping along the right unitors, into homology with chain coefficients
`ℤ`, followed by the coefficient change `ℤ ≅ ULift ℤ`. -/
private lemma singularCap_integralCoeffComul {p q n : ℕ} (h : q + p = n)
    (b : X.integralCohomology q) :
    X.singularCap ℤ integralCoeffComul (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom q p n h b =
      X.singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom q p n h
          b ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).map integralCoeffIso.inv).app X := by
  have := X.singularCap_coefficient_naturality ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
    integralCoeffComul (ρ_ (ModuleCat.of ℤ ℤ)).hom (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
    (𝟙 _) integralCoeffIso.hom (𝟙 _) (𝟙 (ModuleCat.of ℤ ℤ)) integralCoeffIso.inv ?_ ?_ q p n h b
  · simpa using this
  · -- The diagonal `n ↦ n (1 ⊗ 1)`, followed by `ULift ℤ ≅ ℤ` on the second factor, is `n ↦ n ⊗ 1`.
    ext x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, integralCoeffComul_apply,
      map_smul, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply, integralCoeffIso_hom_apply,
      ConcreteCategory.id_apply, ConcreteCategory.id_apply, TensorProduct.smul_tmul']
    congr 1
    ext
    simp
  · -- Both pairings `ℤ ⊗ ULift ℤ ⟶ ULift ℤ` are the action `m ⊗ s ↦ m s`.
    refine MonoidalCategory.tensor_ext fun m s ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, integralCoeffIso_hom_apply,
      integralCoeffIso_inv_apply, ConcreteCategory.id_apply]
    ext
    simp [mul_comm]

/-- **The torsion linking pairing is a Kronecker pairing with a cap product**: if `u ∈ Hᵖ(X; ℚ/ℤ)`
has Bockstein `α`, then the torsion linking pairing of `α` and `b` against `z` is
`(-1)^(p q) ⟨u, z ⌢ b⟩`, where `z ⌢ b ∈ Hₚ(X; ℤ)` is the cap product along the right unitors
(`TopCat.singularCapAddHom`), read with chain coefficients `ULift ℤ`. -/
theorem torsionLinkingPairing_eq_singularKronecker_singularCapAddHom (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    (α : AddCommGroup.torsion (X.integralCohomology (p + 1)))
    (b : AddCommGroup.torsion (X.integralCohomology q))
    (u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p)
    (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α) :
    X.torsionLinkingPairing p q n h z α b =
      ((-1 : ℤ) ^ (p * q)) • (X.singularKronecker ℤ p u).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).map integralCoeffIso.inv).app X).hom
          (X.singularCapAddHom ℤ (ρ_ _).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom (by omega : q + p = n)
            z b)) := by
  -- `u ⌣ b = (-1)^(p q) b ⌣ u`, by graded commutativity, and `⟨b ⌣ u, z⟩ = ⟨u, z ⌢ b⟩`.
  have hC : X.singularCup ℤ integralCoeffComul (ρ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom
      p q n h u b = ((-1 : ℤ) ^ (p * q)) • X.singularCup ℤ integralCoeffComul
        (λ_ (ModuleCat.of ℤ (AddCircle (1 : ℚ)))).hom q p n (by omega) b u := by
    rw [X.singularCup_gradedComm ℤ integralCoeffComul_comm (braiding_leftUnitor _) h u
      (b : X.integralCohomology q), smul_smul, ← pow_add, Even.neg_one_pow ⟨p * q, rfl⟩, one_smul]
  have hK := X.singularCap_comp_singularKronecker ℤ integralCoeffComul q p n (by omega)
    (b : X.integralCohomology q) u
  rw [singularCap_integralCoeffComul, Category.assoc] at hK
  rw [X.torsionLinkingPairing_apply p q n h z α b u hu, hC, map_zsmul, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, ← hK, singularCapAddHom_apply]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **A class of `Hᵖ(X; ℚ/ℤ)` pairing trivially with torsion has vanishing Bockstein**, when
`Hₚ(X; ℤ)` is finitely generated: if `⟨u, y⟩ = 0` for every torsion class `y ∈ Hₚ(X; ℤ)`, then
`u` is the reduction of a rational class, so its Bockstein in `Hᵖ⁺¹(X; ℤ)` vanishes. -/
theorem singularCohomologyBockstein_eq_zero_of_singularKronecker_eq_zero {p : ℕ}
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)]
    {u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p}
    (hu : ∀ y ∈ AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X), (X.singularKronecker ℤ p u).hom y = 0) :
    X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ratAddCircleShortComplex_shortExact p (p + 1) rfl u = 0 := by
  have : Injective (ModuleCat.of ℤ ℚ) := Module.injective_object_of_injective_module ℤ _
    (inj := (Module.Baer.of_isDivisibleBy ℚ).injective)
  have : Injective (ModuleCat.of ℤ (AddCircle (1 : ℚ))) :=
    Module.injective_object_of_injective_module ℤ _
      (inj := (Module.Baer.of_isDivisibleBy (AddCircle (1 : ℚ))).injective)
  -- `⟨u, -⟩` kills the torsion of `Hₚ(X; ℤ)`, so it lifts along the reduction `ℚ → ℚ/ℤ`.
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_comp_eq_of_torsion_le_ker
    (g := ratAddCircleShortComplex.g.hom) (QuotientAddGroup.mk'_surjective _)
    (φ := (X.singularKronecker ℤ p u).hom) fun y hy ↦ by
      obtain ⟨⟨a, ha⟩, hay⟩ := (Submodule.mem_torsion_iff y).1 hy
      refine hu y (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨a, nonZeroDivisors.coe_ne_zero ⟨a, ha⟩, ?_⟩)
      rw [← Int.cast_smul_eq_zsmul ℤ a y, Int.cast_id]
      exact hay
  -- The lift is the Kronecker pairing of a rational class `r`, whose reduction is `u`.
  obtain ⟨r, hr⟩ := (X.singularKronecker_bijective ℤ p).2 (ModuleCat.ofHom ψ)
  have hru : HomologicalComplex.homologyMap (((toSSet.obj X).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).linearYonedaObjMap ℤ ratAddCircleShortComplex.g) p r = u := by
    refine (X.singularKronecker_bijective ℤ p).1 ?_
    rw [X.singularKronecker_coefficient_naturality ℤ, hr]
    exact ModuleCat.hom_ext hψ
  rw [← hru, ← ConcreteCategory.comp_apply, X.comp_singularCohomologyBockstein
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ ratAddCircleShortComplex_shortExact p (p + 1) rfl]
  simp

/-- **Every character of the torsion of `Hₚ(X; ℤ)` is a Kronecker pairing with a Bockstein
lift**, when `Hₚ(X; ℤ)` is finitely generated: for `φ : Tors Hₚ(X; ℤ) → ℚ/ℤ` there is
`u ∈ Hᵖ(X; ℚ/ℤ)` with `⟨u, y⟩ = φ y` for every torsion class `y`, whose Bockstein in `Hᵖ⁺¹(X; ℤ)`
is a torsion class. -/
theorem exists_singularCohomologyBockstein_mem_torsion_and_singularKronecker_eq {p : ℕ}
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)]
    (φ : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) →+ AddCircle (1 : ℚ)) :
    ∃ u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p,
      X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          ratAddCircleShortComplex_shortExact p (p + 1) rfl u ∈
        AddCommGroup.torsion (X.integralCohomology (p + 1)) ∧
      ∀ y : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X), (X.singularKronecker ℤ p u).hom y = φ y := by
  have : Injective (ModuleCat.of ℤ (AddCircle (1 : ℚ))) :=
    Module.injective_object_of_injective_module ℤ _
      (inj := (Module.Baer.of_isDivisibleBy (AddCircle (1 : ℚ))).injective)
  -- Extend `φ` to `Hₚ(X; ℤ)`, as `ℚ/ℤ` is divisible, and realize the extension as `⟨u, -⟩`.
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_isDivisibleBy
    (f := (AddCommGroup.torsion _).subtype) Subtype.val_injective φ
  obtain ⟨u, hu⟩ := (X.singularKronecker_bijective ℤ p).2 (ModuleCat.ofHom
    { toFun := ψ, map_add' := map_add ψ
      map_smul' := fun a y ↦
        (congrArg ψ (Int.cast_smul_eq_zsmul ℤ a y)).trans (map_zsmul ψ a y) })
  refine ⟨u, ?_, fun y ↦ by rw [hu]; exact DFunLike.congr_fun hψ y⟩
  -- Some `a ≠ 0` kills the torsion of `Hₚ(X; ℤ)`, so `a • u` pairs trivially with torsion and
  -- `a` kills the Bockstein of `u`.
  obtain ⟨a, ha, g, hg⟩ := TauCeti.exists_comp_mkQ_torsion_eq_smul (R := ℤ)
    (M := ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨a, nonZeroDivisors.coe_ne_zero ⟨a, ha⟩, ?_⟩
  rw [← map_zsmul]
  refine singularCohomologyBockstein_eq_zero_of_singularKronecker_eq_zero fun y hy ↦ ?_
  obtain ⟨m, hm, hmy⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 hy
  -- `y` is torsion, so `a • y = 0`.
  have hy' : y ∈ Submodule.torsion ℤ _ := (Submodule.mem_torsion_iff y).2
    ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, (Int.cast_smul_eq_zsmul ℤ m y).trans hmy⟩
  have hay := LinearMap.congr_fun hg y
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy',
    map_zero] at hay
  rw [map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ← map_zsmul (X.singularKronecker ℤ p u).hom, ← Int.cast_smul_eq_zsmul ℤ a y, Int.cast_id]
  exact (congrArg _ hay.symm).trans (map_zero _)

/-- **Nonsingularity of the torsion linking pairing.** Let `z ∈ Hₙ(X; ℤ)` be a class such that
capping with `z` is a bijection `H^q(X; ℤ) → Hₚ(X; ℤ)`, `p + q = n`, as capping with the
fundamental class of a closed oriented manifold is, and suppose `Hₚ(X; ℤ)` finitely generated.
Then the torsion linking pairing against `z` is nonsingular: `α ↦ L(α, -)` is a bijection from
`Tors Hᵖ⁺¹(X; ℤ)` onto the characters `Tors H^q(X; ℤ) → ℚ/ℤ`. -/
theorem bijective_torsionLinkingPairing (p q n : ℕ) (h : p + q = n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X)]
    (hz : Function.Bijective (X.singularCapAddHom ℤ (ρ_ _).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom
      (by omega : q + p = n) z)) :
    Function.Bijective (X.torsionLinkingPairing p q n h z) := by
  -- Capping with `z`, read with chain coefficients `ULift ℤ`, restricts to an isomorphism `D` of
  -- torsion subgroups, and `L(α, b) = s ⟨u, D b⟩` for `s = (-1)^(p q)` and `β u = α`.
  let e := AddEquiv.ofBijective _ hz |>.trans
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).mapIso integralCoeffIso.symm).app X
      |>.toLinearEquiv.toAddEquiv)
  let D := (e.addSubgroupMap _).trans (AddEquiv.addSubgroupCongr e.map_torsion)
  have hL (α : AddCommGroup.torsion (X.integralCohomology (p + 1)))
      (b : AddCommGroup.torsion (X.integralCohomology q))
      (u : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (AddCircle (1 : ℚ))) p)
      (hu : X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ratAddCircleShortComplex_shortExact p (p + 1) rfl u = α) :
      X.torsionLinkingPairing p q n h z α b =
        ((-1 : ℤ) ^ (p * q)) • (X.singularKronecker ℤ p u).hom (D b) :=
    X.torsionLinkingPairing_eq_singularKronecker_singularCapAddHom p q n h z α b u hu
  have hs : ((-1 : ℤ) ^ (p * q)) * (-1) ^ (p * q) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨p * q, rfl⟩]
  refine ⟨(injective_iff_map_eq_zero _).2 fun α hα ↦ ?_, fun φ ↦ ?_⟩
  · -- If `L(α, -) = 0`, a Bockstein lift `u` of `α` pairs trivially with torsion, so `α = 0`.
    obtain ⟨u, hu⟩ := exists_singularCohomologyBockstein_eq_of_mem_torsion α.property
    refine Subtype.ext (hu.symm.trans
      (singularCohomologyBockstein_eq_zero_of_singularKronecker_eq_zero fun y hy ↦ ?_))
    obtain ⟨b, hb⟩ := D.surjective ⟨y, hy⟩
    have := congrArg (((-1 : ℤ) ^ (p * q)) • ·) ((hL α b u hu).symm.trans
      (DFunLike.congr_fun hα b))
    simpa [smul_smul, hs, hb] using this
  · -- A Bockstein lift `u` with `⟨u, -⟩ = s φ ∘ D⁻¹` on torsion has `L(β u, -) = φ`.
    obtain ⟨u, hu, hφ⟩ := exists_singularCohomologyBockstein_mem_torsion_and_singularKronecker_eq
      (((-1 : ℤ) ^ (p * q)) • φ.comp D.symm.toAddMonoidHom)
    refine ⟨⟨_, hu⟩, AddMonoidHom.ext fun b ↦ ?_⟩
    rw [hL ⟨_, hu⟩ b u rfl, hφ]
    simp [smul_smul, hs]

end Nonsingular

end TopCat

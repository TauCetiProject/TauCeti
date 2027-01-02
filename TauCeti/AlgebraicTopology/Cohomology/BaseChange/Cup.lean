/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
import TauCeti.AlgebraicTopology.Cohomology.CochainValues

/-!
# Change of the coefficient ring and the cup product

For a homomorphism `f : R →+* k` of commutative rings, the change of coefficients
`f_* : Hⁿ(X; R) → Hⁿ(X; k)` (`TopCat.singularCohomologyRingCoefficientMap`) sends the class of a
cocycle `φ` to the class of `σ ↦ f (φ σ)`. Using the cocycle description in BaseChange
(`TopCat.exists_cocycle_singularCohomologyRingCoefficientMap`), this file proves that `f_*`
preserves the cup product and the unit class. So the maps in all degrees form a ring homomorphism

`TopCat.singularCohomologyRingCoefficientHom f : H*(X; R) →+* H*(X; k)`,

natural in `X`. For `f : ℤ →+* ℤ/2` this is the reduction mod `2`, which compares the Chern classes
of a complex vector bundle with Stiefel–Whitney classes.

## Main definitions and results

* `TopCat.singularCohomologyRingCoefficientMap_singularCup`: `f_*(a ⌣ b) = f_* a ⌣ f_* b`.
* `TopCat.singularCohomologyRingCoefficientMap_singularCohomologyZeroOne`: `f_* 1 = 1`.
* `TopCat.singularCohomologyRingCoefficientHom`: the homomorphism of cohomology rings.
* `TopCat.singularCohomologyRingCoefficientHom_apply`: its components are the maps `f_*`.
* `TopCat.singularCohomologyRingCoefficientHom_singularCohomologyAlgHom`: it commutes with
  pullbacks.
* `TopCat.singularCohomologyRingCoefficientHom_id` and
  `TopCat.singularCohomologyRingCoefficientHom_comp`: identity and composition on the graded ring.

In particular, extending scalars along `ℚ → ℝ → ℂ` gives the same homomorphism of
cohomology rings as extending along `ℚ → ℂ`.

* Complex conjugation on complex singular cohomology is the semilinear map
  `TopCat.singularCohomologyRingCoefficientMap (starRingEnd ℂ)`. Its scalar law is
  `map_smulₛₗ` and its compatibility with pullback is
  `TopCat.singularCohomologyRingCoefficientMap_naturality`. It is an involution and fixes
  classes from real coefficients.

## References

* [HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L822-L851),
  by the HodgeConjecture contributors, for the comparison of rational, real and complex
  coefficient maps in the Hodge filtration.
* [HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L857-L879),
  by the HodgeConjecture contributors, for conjugation on constant complex coefficients.

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cup product with coefficients in a ring).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Simplicial HomologicalComplex AlgebraicTopology

universe w

namespace TopCat

variable (X : TopCat.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)

/-- **Change of coefficients is multiplicative**: `f_*(a ⌣ b) = f_* a ⌣ f_* b`. -/
theorem singularCohomologyRingCoefficientMap_singularCup {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q) :
    X.singularCohomologyRingCoefficientMap f n
        (X.singularCup R (λ_ _).inv (λ_ _).hom p q n h a b) =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q n h
        (X.singularCohomologyRingCoefficientMap f p a)
        (X.singularCohomologyRingCoefficientMap f q b) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ b
  obtain ⟨a', ha, ha'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f p a
  obtain ⟨b', hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f q b
  rw [← ha', ← hb', singularCup_homologyπ, singularCup_homologyπ]
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f n
    (TauCeti.ChainComplex.cupCycles R (X.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom
      p q n h a b)
  rw [← hc']
  refine congrArg _ (singularCocycle_ext fun σ ↦ ?_)
  rw [hc, TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.ChainComplex.iCycles_cupCycles]
  refine (congrArg f (X.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal R p q n h _ _
    σ)).trans (Eq.trans ?_ (X.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal k p q n h _ _
    σ).symm)
  rw [map_mul]
  exact (congrArg₂ (· * ·) (ha _) (hb _)).symm

/-- **Change of coefficients preserves the unit class.** -/
@[simp]
theorem singularCohomologyRingCoefficientMap_singularCohomologyZeroOne :
    X.singularCohomologyRingCoefficientMap f 0 X.singularCohomologyZeroOne =
      X.singularCohomologyZeroOne := by
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f 0
    (X.constSingularCocycle R (𝟙 (𝟙_ (ModuleCat.{w} R))))
  rw [singularCohomologyZeroOne_def, singularCohomologyZeroOne_def, ← hc']
  refine congrArg _ (singularCocycle_ext fun σ ↦ ?_)
  rw [hc, iCycles_constSingularCocycle, iCycles_constSingularCocycle]
  have h (S : Type w) [CommRing S] : TauCeti.cochainValuesEquiv S (𝟙_ (ModuleCat.{w} S))
      (toSSet.obj X) 0 ((toSSet.obj X).constCochain (𝟙 _)) σ = 1 :=
    (TauCeti.cochainValuesEquiv_apply S (𝟙_ (ModuleCat.{w} S)) (toSSet.obj X) 0 _ σ).trans
      (ConcreteCategory.congr_hom ((toSSet.obj X).ιChainComplex_constCochain
        (𝟙 (𝟙_ (ModuleCat.{w} S))) σ) (1 : S))
  exact (congrArg f (h R)).trans ((map_one f).trans (h k).symm)

/-- **The change of coefficients on cohomology rings**, `H*(X; R) → H*(X; k)`. -/
def singularCohomologyRingCoefficientHom :
    (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n : Type w)) →+*
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w) :=
  toSemiring (fun n ↦ (DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) n : Type w)) n).comp
        (X.singularCohomologyRingCoefficientMap f n).toAddMonoidHom)
    (by
      rw [singularCohomologyGRing_gOne]
      exact (congrArg (DirectSum.of _ 0)
        (X.singularCohomologyRingCoefficientMap_singularCohomologyZeroOne f)).trans
          (one_singularCohomology X).symm)
    (fun {p q} a b ↦ by
      rw [singularCohomologyGRing_gMul]
      exact (congrArg (DirectSum.of _ (p + q))
        (X.singularCohomologyRingCoefficientMap_singularCup f rfl a b)).trans
          (X.of_singularCup rfl _ _))

/-- The change of coefficients on cohomology rings sends a class `a` of degree `n` to `f_* a`. -/
@[simp]
theorem singularCohomologyRingCoefficientHom_of {n : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientHom f (DirectSum.of _ n a) =
      DirectSum.of _ n (X.singularCohomologyRingCoefficientMap f n a) :=
  toSemiring_of (A := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
    (𝟙_ (ModuleCat.{w} R)) n : Type w)) _ _ _ n a

/-- The component of degree `n` of the change of coefficients of a class `x` of the cohomology ring
is `f_*` of its component of degree `n`. -/
@[simp]
theorem singularCohomologyRingCoefficientHom_apply
    (x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n : Type w))
    (n : ℕ) :
    X.singularCohomologyRingCoefficientHom f x n =
      X.singularCohomologyRingCoefficientMap f n (x n) := by
  have h : (X.singularCohomologyRingCoefficientHom f).toAddMonoidHom =
      DirectSum.map fun n ↦ (X.singularCohomologyRingCoefficientMap f n).toAddMonoidHom :=
    DirectSum.addHom_ext fun n a ↦ by simp
  exact (congrArg (· n) (DFunLike.congr_fun h x)).trans (DirectSum.map_apply _ n x)

/-- The change of coefficients on cohomology rings commutes with the pullback along a continuous
map. -/
theorem singularCohomologyRingCoefficientHom_singularCohomologyAlgHom {X Y : TopCat.{w}}
    (g : X ⟶ Y)
    (y : ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n :
      Type w)) :
    X.singularCohomologyRingCoefficientHom f (singularCohomologyAlgHom g y) =
      singularCohomologyAlgHom g (Y.singularCohomologyRingCoefficientHom f y) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | of n a =>
    simp only [singularCohomologyAlgHom_of, singularCohomologyRingCoefficientHom_of,
      singularCohomologyRingCoefficientMap_naturality]

variable {S K : Type w} [CommRing S] [CommRing K]

/-- The identity change of coefficients acts as the identity on the graded cohomology ring. -/
@[simp]
theorem singularCohomologyRingCoefficientHom_id :
    X.singularCohomologyRingCoefficientHom (RingHom.id R) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply DirectSum.ext
  intro n
  simp only [singularCohomologyRingCoefficientHom_apply, singularCohomologyRingCoefficientMap_id,
    RingHom.id_apply]

/-- Composition of changes of coefficients on the graded cohomology ring. -/
theorem singularCohomologyRingCoefficientHom_comp (f : R →+* S) (g : S →+* K) :
    X.singularCohomologyRingCoefficientHom (g.comp f) =
      (X.singularCohomologyRingCoefficientHom g).comp
        (X.singularCohomologyRingCoefficientHom f) := by
  apply RingHom.ext
  intro x
  apply DirectSum.ext
  intro n
  simp only [singularCohomologyRingCoefficientHom_apply, singularCohomologyRingCoefficientMap_comp,
    RingHom.comp_apply]

end TopCat

/-! ## Complex conjugation

The coefficient involution is the change of coefficients along `starRingEnd ℂ`. It is
conjugate-linear for the existing complex module structure. The cocycle description shows
that it squares to the identity and fixes classes coming from real coefficients. -/

namespace TopCat

/-- Complex conjugation on singular cohomology is an involution. -/
@[simp]
theorem singularCohomologyRingCoefficientMap_conj_conj (X : TopCat.{0}) (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) n) :
    X.singularCohomologyRingCoefficientMap (starRingEnd ℂ) n
        (X.singularCohomologyRingCoefficientMap (starRingEnd ℂ) n a) = a := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (starRingEnd ℂ) n a
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (starRingEnd ℂ) n b
  have h : c = a := by
    apply singularCocycle_ext
    intro σ
    rw [hc, hb]
    simp only [starRingEnd_apply, star_star]
  rw [← hb', ← hc', h]

/-- Complex conjugation fixes classes obtained from real coefficients. -/
@[simp]
theorem singularCohomologyRingCoefficientMap_conj_ofReal (X : TopCat.{0}) (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat ℝ)) ℝ (𝟙_ (ModuleCat ℝ)) n) :
    X.singularCohomologyRingCoefficientMap (starRingEnd ℂ) n
        (X.singularCohomologyRingCoefficientMap Complex.ofRealHom n a) =
      X.singularCohomologyRingCoefficientMap Complex.ofRealHom n a := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap Complex.ofRealHom n a
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (starRingEnd ℂ) n b
  have h : c = b := by
    apply singularCocycle_ext
    intro σ
    rw [hc, hb]
    exact Complex.conj_ofReal _
  rw [← hb', ← hc', h]

end TopCat

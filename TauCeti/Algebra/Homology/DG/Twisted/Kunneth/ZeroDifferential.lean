/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Homology.DG.Module.Right.LaurentPolynomial
public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain
public import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# Twisted complexes with coefficients of zero differential

Let `m` be a twisting cocycle on a finite set `P` graded by `ind`, with values in a differential
graded algebra `A` over a commutative ring `R`, and let `(ℳ, dM)` be a differential graded right
module over `A` on which every entry of `m` acts by a scalar, `α · m x y = c x y • α`. The twisted
complex `ℳ ⊗ ⟨P⟩` is then the tensor product `𝒞 ⊗ 𝒦_c` of the underlying complex `𝒞` of the
coefficients with the complex `𝒦_c` of free modules on `P` whose differential has the matrix `c`
(`TauCeti.TwistingCocycle.twistedCochainComplexMatrixTensorIso`). When the coefficients have zero
differential and flat terms, the Künneth map is an isomorphism over every commutative ring
(`CochainComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat`), so
(`TauCeti.TwistingCocycle.twistedHomologyKunnethIso`)

`⨁_{p + q = n} Hᵖ(𝒞) ⊗ H^q(𝒦_c) ≅ Hⁿ(ℳ ⊗ ⟨P⟩)`,

with no `Tor` correction and no hypothesis on the ring or on the cohomology of the coefficients.

The main example is the module `⊕_{k ∈ ℤ} R[k]` with zero differential, one copy of `R` in every
degree: the Laurent polynomials `R[T;T⁻¹]` graded by the exponent, acted on through an augmentation
`ε : A → R` (`TauCeti.DGAlgAugmentation.isDGRightModule_laurentPolynomial`). Its cohomology is `R`
in every degree (`TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso`), so it is bounded
neither below nor above. Its twisted complex is nevertheless computed directly: in every degree
`n`, its cohomology is the coproduct of the cohomology `H^q(𝒦_ε)` of the augmented complex of `m`
(`TauCeti.TwistingCocycle.augmentedCochainComplex`) in all degrees `q`
(`TauCeti.TwistingCocycle.twistedHomologyLaurentPolynomialIso`),

`Hⁿ(R[T;T⁻¹] ⊗ ⟨P⟩) ≅ ∐_q H^q(𝒦_ε)`.

When the chain system gives every trajectory the coefficient `1`, the augmented complex `𝒦_ε` of
the Barraud–Cornea cocycle of a Morse function is the mod-two Morse complex, reindexed
cohomologically
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.augmentedCochainComplexIsoMorseComplex`), so DG
Morse homology with these coefficients is then the total mod-two Morse homology in every degree.

Over a DG algebra concentrated in nonpositive cohomological degrees, such as the chains on Moore
loops, the canonical truncation `τ^{≤ k}` of `⊕_k R[k]` (`TauCeti.DGRightModuleCat.truncLE`) is
`⊕_{j ≤ k} R[j]`, with cohomology `R` in the degrees `j ≤ k` and `0` above, and its twisted complex
is computed in the same way: in degree `n` its cohomology is the coproduct of the `H^q(𝒦_ε)` with
`n - q ≤ k` (`TauCeti.TwistingCocycle.twistedHomologyTruncLELaurentPolynomialIso`),

`Hⁿ(τ^{≤ k} R[T;T⁻¹] ⊗ ⟨P⟩) ≅ ∐_{q ≥ n - k} H^q(𝒦_ε)`.

The inclusion of the truncation induces the inclusion of these partial coproducts into the full
one (`homologyMap_twistedCochainComplexMap_ιTruncLE_comp_twistedHomologyLaurentPolynomialIso_hom`,
in the namespace `TauCeti.TwistingCocycle`), so they increase to it as `k → ∞`. In the homological
grading of DG local systems, the good truncation `τ_{≥ m}` of `⊕_k R[k]` is `R` in each degree
`≥ m`, and in degree `n` its twisted homology is the classical homology in degrees at most `n - m`.
This is the passage from coefficients with homology bounded below to arbitrary coefficients, in
an example where both ends are computed.

These coefficients are the test case for statements about DG coefficients whose cohomology is
bounded on neither side. Barraud, Damian, Humilière and Oancea prove their Viterbo isomorphism with
DG coefficients (Theorem K) for coefficients with homology bounded below, and apply it to arbitrary
coefficients (Corollary 4.17). For the coefficients here both sides of that comparison are tensor
products of the coefficients with complexes of free modules, and the computation above is the Morse
side.

## Main definitions

* `TauCeti.TwistingCocycle.twistedHomologyLaurentPolynomialIso`: with coefficients `⊕_k R[k]`
  acted on through an augmentation, the twisted cohomology in every degree is the total cohomology
  of the augmented complex.
* `TauCeti.TwistingCocycle.twistedHomologyTruncLELaurentPolynomialIso`: with coefficients the
  truncation `τ^{≤ k}` of `⊕_k R[k]`, the twisted cohomology in degree `n` is the cohomology of the
  augmented complex in the degrees `q` with `n - q ≤ k`.

## Main results

* `TauCeti.TwistingCocycle.op_m_smul_laurentPolynomial`: the entries of `m` act on `⊕_k R[k]` by
  the scalars of the augmented matrix.
* `TauCeti.TwistingCocycle.homologyCross_comp_twistedHomologyLaurentPolynomialIso_hom`: on cross
  products, `twistedHomologyLaurentPolynomialIso` multiplies the class of `𝒦_ε` by the class of
  `⊕_k R[k]`, read in `R`, and includes the result in the summand of degree `q`.
* `TauCeti.TwistingCocycle.op_m_smul_truncLE_laurentPolynomial`: the entries of `m` act on the
  truncations of `⊕_k R[k]` by the scalars of the augmented matrix.
* `TauCeti.TwistingCocycle.homologyCross_comp_twistedHomologyTruncLELaurentPolynomialIso_hom`: on
  cross products, `twistedHomologyTruncLELaurentPolynomialIso` is the product, in the summand of
  degree `q`.
* `homologyMap_twistedCochainComplexMap_ιTruncLE_comp_twistedHomologyLaurentPolynomialIso_hom`, in
  the namespace `TauCeti.TwistingCocycle`: the inclusion of a truncation induces the inclusion of
  the partial coproduct.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem K and Corollary 4.17.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 7.
* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MulOpposite HomologicalComplex
open scoped LaurentPolynomial

namespace TauCeti

universe u uA

/-! ### The coefficients `⊕_k R[k]` -/

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (e : DGAlgAugmentation h) {P : Type u} [Fintype P] {ind : P → ℤ}
  (m : TwistingCocycle 𝒜 d P ind)

/-- The entries of `m` act on `⊕_k R[k]`, restricted along the augmentation, by the scalars of the
augmented matrix. -/
theorem op_m_smul_laurentPolynomial (x y : P) (α : DGRightModule.RestrictScalars e R[T;T⁻¹]) :
    op (m.m x y) • α = m.augmentedMatrix e x y • α := by
  rw [e.op_smul_laurentPolynomial, augmentedMatrix_apply]

/-- The underlying cochain complex of `⊕_k R[k]` acted on through the augmentation. -/
local notation "𝒞" => gradedCochainComplex _ _
  (IsDGRightModule.isHomogeneous e.isDGRightModule_laurentPolynomial)
  fun _ x ↦ IsDGRightModule.sq_zero e.isDGRightModule_laurentPolynomial x

/-- The Künneth map of `⊕_k R[k]` with any cochain complex is an isomorphism: the differential of
`⊕_k R[k]` vanishes and its terms are flat. -/
instance (L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) : IsIso (homologyKunneth 𝒞 L n) :=
  have : ∀ p, Module.Flat R ((𝒞).X p) := fun p ↦
    Module.Flat.of_linearEquiv (gradedCochainComplexXEquiv p)
  CochainComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat _ _ e.laurentPolynomial_d_eq_zero n

/-- **The twisted cohomology with coefficients `⊕_k R[k]` acted on through an augmentation.** For
every twisting cocycle `m`, in every degree `n`, the cohomology of the twisted complex with
coefficients the Laurent polynomials `R[T;T⁻¹]`, one copy of `R` in each degree, on which `a` acts
by `ε(a)`, is the coproduct of the cohomology `H^q(𝒦_ε)` of the augmented complex of `m` in all
degrees `q`: the summand `H^{n - q}(⊕_k R[k]) ⊗ H^q(𝒦_ε) ≅ R ⊗ H^q(𝒦_ε)` of the Künneth
isomorphism (`twistedHomologyKunnethIso`) goes to `H^q(𝒦_ε)`. -/
def twistedHomologyLaurentPolynomialIso (n : ℤ) :
    (m.twistedCochainComplex _ e.isDGRightModule_laurentPolynomial).homology n ≅
      ∐ fun q ↦ (m.augmentedCochainComplex e).homology q :=
  (twistedHomologyKunnethIso e.isDGRightModule_laurentPolynomial m (m.augmentedMatrix e)
      (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
      (m.op_m_smul_laurentPolynomial e) n).symm ≪≫
    GradedObject.Monoidal.tensorObjIsoSigmaOfIsoTensorUnit _ _
      e.laurentPolynomialHomologyIso n

/-- On the cross product of a class of degree `p` of `⊕_k R[k]` with a class of degree `q` of the
augmented complex, `twistedHomologyLaurentPolynomialIso` multiplies the second class by the first,
read in `R` through `DGAlgAugmentation.laurentPolynomialHomologyIso`, in the summand of degree
`q`. -/
@[reassoc (attr := simp)]
theorem homologyCross_comp_twistedHomologyLaurentPolynomialIso_hom (p q n : ℤ) (hpq : p + q = n) :
    homologyCross 𝒞 (m.augmentedCochainComplex e) p q n hpq ≫
        homologyMap (twistedCochainComplexMatrixTensorIso e.isDGRightModule_laurentPolynomial m
          (m.augmentedMatrix e) (fun _ _ ↦ m.augmentedMatrix_degree e)
          (m.augmentedMatrix_mul_self e)
          (m.op_m_smul_laurentPolynomial e)).hom n ≫
        (m.twistedHomologyLaurentPolynomialIso e n).hom =
      (e.laurentPolynomialHomologyIso p).hom ▷ (m.augmentedCochainComplex e).homology q ≫
        (λ_ _).hom ≫ Sigma.ι (fun q ↦ (m.augmentedCochainComplex e).homology q) q := by
  rw [← ι_twistedHomologyKunnethIso_hom_assoc]
  simp [twistedHomologyLaurentPolynomialIso]

/-! ### The truncations of `⊕_k R[k]` -/

section Truncation

variable (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- `⊕_k R[k]`, restricted along the augmentation, as a bundled DG right module. -/
local notation "𝓛'" => DGRightModuleCat.of e.isDGRightModule_laurentPolynomial

/-- The entries of `m` act on the truncation `τ^{≤ k}` of `⊕_k R[k]` by the scalars of the
augmented matrix. -/
theorem op_m_smul_truncLE_laurentPolynomial (k : ℤ) (x y : P) (α : (𝓛').truncLE h𝒜 k) :
    op (m.m x y) • α = m.augmentedMatrix e x y • α :=
  ((𝓛').truncLEEquiv h𝒜 k).injective <| Subtype.ext <| by
    rw [LinearEquiv.map_smul, Submodule.coe_smul,
      ← LinearEquiv.coe_toLinearMap, LinearMap.map_smul_of_tower, Submodule.coe_smul_of_tower]
    exact m.op_m_smul_laurentPolynomial e x y _

/-- The Künneth map of the truncation `τ^{≤ k}` of `⊕_k R[k]` with any cochain complex is an
isomorphism: the differential of the truncation vanishes and its terms are flat. -/
instance (k : ℤ) (L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    IsIso (homologyKunneth ((𝓛').truncLE h𝒜 k).toCochainComplex L n) :=
  CochainComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat _ _
    (e.truncLE_laurentPolynomial_d_eq_zero h𝒜 k) n

/-- **The twisted cohomology with coefficients a truncation of `⊕_k R[k]`.** For every twisting
cocycle `m`, in every degree `n`, the cohomology of the twisted complex with coefficients the
truncation `τ^{≤ k}` of `⊕_k R[k]`, one copy of `R` in each degree `≤ k`, on which `a` acts by
`ε(a)`, is the coproduct of the cohomology `H^q(𝒦_ε)` of the augmented complex of `m` in the
degrees `q` with `n - q ≤ k`: the summand `H^{n - q}(τ^{≤ k}) ⊗ H^q(𝒦_ε) ≅ R ⊗ H^q(𝒦_ε)` of the
Künneth isomorphism goes to `H^q(𝒦_ε)`, and the other summands vanish. -/
def twistedHomologyTruncLELaurentPolynomialIso (k n : ℤ) :
    (m.twistedCochainComplex _ ((𝓛').truncLE h𝒜 k).isDGRightModule).homology n ≅
      ∐ fun q : {q : ℤ // n - q ≤ k} ↦ (m.augmentedCochainComplex e).homology q :=
  (twistedHomologyKunnethIso ((𝓛').truncLE h𝒜 k).isDGRightModule m (m.augmentedMatrix e)
      (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
      (m.op_m_smul_truncLE_laurentPolynomial e h𝒜 k) n).symm ≪≫
    GradedObject.Monoidal.tensorObjIsoSigmaOfIsoTensorUnitOfIsZero _ _ (· ≤ k) n
      (fun _ hp ↦ e.truncLELaurentPolynomialHomologyIso h𝒜 hp)
      (fun _ hp ↦ e.isZero_truncLE_laurentPolynomial_homology h𝒜 (not_le.1 hp))

/-- On the cross product of a class of degree `p ≤ k` of the truncation `τ^{≤ k}` with a class of
degree `q` of the augmented complex, `twistedHomologyTruncLELaurentPolynomialIso` multiplies the
second class by the first, read in `R` through
`DGAlgAugmentation.truncLELaurentPolynomialHomologyIso`, in the summand of degree `q`. -/
@[reassoc (attr := simp)]
theorem homologyCross_comp_twistedHomologyTruncLELaurentPolynomialIso_hom {k p q n : ℤ}
    (hpq : p + q = n) (hp : p ≤ k) :
    homologyCross ((𝓛').truncLE h𝒜 k).toCochainComplex (m.augmentedCochainComplex e) p q n hpq ≫
        homologyMap (twistedCochainComplexMatrixTensorIso ((𝓛').truncLE h𝒜 k).isDGRightModule m
          (m.augmentedMatrix e) (fun _ _ ↦ m.augmentedMatrix_degree e)
          (m.augmentedMatrix_mul_self e)
          (m.op_m_smul_truncLE_laurentPolynomial e h𝒜 k)).hom n ≫
        (m.twistedHomologyTruncLELaurentPolynomialIso e h𝒜 k n).hom =
      (e.truncLELaurentPolynomialHomologyIso h𝒜 hp).hom ▷ (m.augmentedCochainComplex e).homology q ≫
        (λ_ _).hom ≫
          Sigma.ι (fun q : {q : ℤ // n - q ≤ k} ↦ (m.augmentedCochainComplex e).homology q)
            ⟨q, by omega⟩ := by
  rw [← ι_twistedHomologyKunnethIso_hom_assoc]
  simp [twistedHomologyTruncLELaurentPolynomialIso, hp]

/-- **The truncations give the partial coproducts.** The map on twisted cohomology induced by the
inclusion of the truncation `τ^{≤ k}` into `⊕_k R[k]` is, through
`twistedHomologyTruncLELaurentPolynomialIso` and `twistedHomologyLaurentPolynomialIso`, the
inclusion of the coproduct of the `H^q(𝒦_ε)` with `n - q ≤ k` into the coproduct of all of them. -/
@[reassoc]
theorem homologyMap_twistedCochainComplexMap_ιTruncLE_comp_twistedHomologyLaurentPolynomialIso_hom
    (k n : ℤ) :
    homologyMap (m.twistedCochainComplexMap _ _ ((𝓛').ιTruncLE h𝒜 k)) n ≫
        (m.twistedHomologyLaurentPolynomialIso e n).hom =
      (m.twistedHomologyTruncLELaurentPolynomialIso e h𝒜 k n).hom ≫
        Sigma.desc fun q ↦
          Sigma.ι (fun q : ℤ ↦ (m.augmentedCochainComplex e).homology q) q.val := by
  rw [← cancel_epi (twistedHomologyKunnethIso ((𝓛').truncLE h𝒜 k).isDGRightModule m
      (m.augmentedMatrix e) (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
      (m.op_m_smul_truncLE_laurentPolynomial e h𝒜 k) n).hom]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  rcases le_or_gt p k with hp | hp
  · -- On a summand of degree `p ≤ k`, move the inclusion across the Künneth isomorphism.
    rw [ι_twistedHomologyKunnethIso_hom_assoc, ← homologyMap_comp_assoc,
      ← tensorHom_toCochainMap_twistedCochainComplexMatrixTensorIso_hom
        (hmcN := m.op_m_smul_laurentPolynomial e), homologyMap_comp_assoc,
      ← homologyCross_naturality_assoc, homologyMap_id, MonoidalCategory.tensorHom_id,
      homologyCross_comp_twistedHomologyLaurentPolynomialIso_hom]
    simp [twistedHomologyTruncLELaurentPolynomialIso, hp,
      DGAlgAugmentation.truncLELaurentPolynomialHomologyIso_hom]
  · -- The summands of degree `p > k` vanish.
    exact ((tensorRight _).map_isZero
      (e.isZero_truncLE_laurentPolynomial_homology h𝒜 hp)).eq_of_src _ _

end Truncation

end TwistingCocycle

end TauCeti

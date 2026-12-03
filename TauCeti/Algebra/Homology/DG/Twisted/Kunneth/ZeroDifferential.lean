/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain
public import TauCeti.Algebra.MonoidAlgebra.Grading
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
(`TauCeti.TwistingCocycle.twistedHomologyKunnethIsoOfFlat`)

`⨁_{p + q = n} Hᵖ(𝒞) ⊗ H^q(𝒦_c) ≅ Hⁿ(ℳ ⊗ ⟨P⟩)`,

with no `Tor` correction and no hypothesis on the ring or on the cohomology of the coefficients.

The main example is the module `⊕_{k ∈ ℤ} R[k]` with zero differential, one copy of `R` in every
degree. It is the ring `R[T;T⁻¹]` of Laurent polynomials graded by the exponent
(`AddMonoidAlgebra.grade`), with zero differential, a differential graded right module over the
trivially graded ring `R` (`TauCeti.isDGRightModule_laurentPolynomial`). Restricted along an
augmentation `ε : A → R`, it is a differential graded right module over `A` on which `a` acts by
the scalar `ε(a)` (`TauCeti.DGAlgAugmentation.isDGRightModule_laurentPolynomial`,
`TauCeti.DGAlgAugmentation.op_smul_laurentPolynomial`). For the chains on the Moore loops of a
space and their augmentation, this is a DG local system on which the loops act trivially. Its
cohomology is `R` in every degree (`TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso`), so it
is bounded neither below nor above. Its twisted complex is nevertheless computed directly: in
every degree `n`, its cohomology is the coproduct of the cohomology `H^q(𝒦_ε)` of the augmented
complex of `m` (`TauCeti.TwistingCocycle.augmentedCochainComplex`) in all degrees `q`
(`TauCeti.TwistingCocycle.twistedHomologyLaurentPolynomialIso`),

`Hⁿ(R[T;T⁻¹] ⊗ ⟨P⟩) ≅ ∐_q H^q(𝒦_ε)`.

For the Barraud–Cornea cocycle of a Morse function, `𝒦_ε` is the classical Morse complex, so DG
Morse homology with these coefficients is the total classical Morse homology in every degree.

These coefficients are the test case for statements about DG coefficients whose cohomology is
bounded on neither side. The second page of the index spectral sequence of such a twisted complex is
the classical homology with coefficients in the cohomology of `⊕_k R[k]`, which is the classical
homology in every row, so each total degree meets infinitely many nonzero terms, and convergence
arguments for coefficients with cohomology bounded on one side do not apply. Barraud, Damian,
Humilière and Oancea prove their Viterbo isomorphism with DG coefficients (Theorem K) for
coefficients with homology bounded below, and apply it to arbitrary coefficients (Corollary 4.17);
for the coefficients here both sides are tensor products of the coefficients with classical
complexes, and the computation above is the Morse side of that comparison.

## Main definitions

* `TauCeti.TwistingCocycle.twistedHomologyKunnethIsoOfFlat`: the Künneth isomorphism of a twisted
  complex whose coefficients have zero differential and flat terms.
* `TauCeti.DGAlgAugmentation.laurentPolynomialHomologyIso`: the cohomology of `⊕_k R[k]` is `R` in
  every degree.
* `TauCeti.TwistingCocycle.twistedHomologyLaurentPolynomialIso`: with coefficients `⊕_k R[k]`
  acted on through an augmentation, the twisted cohomology in every degree is the total cohomology
  of the augmented complex.

## Main results

* `TauCeti.isDGRightModule_laurentPolynomial`: Laurent polynomials graded by the exponent, with zero
  differential, form a differential graded right module over the trivially graded ring.
* `TauCeti.DGAlgAugmentation.isDGRightModule_laurentPolynomial`: their restriction along an
  augmentation.
* `TauCeti.TwistingCocycle.homologyCross_comp_twistedHomologyLaurentPolynomialIso_hom`: on cross
  products, `twistedHomologyLaurentPolynomialIso` is the inclusion of the summand of degree `q`.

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

/-! ### The Künneth isomorphism for coefficients of zero differential -/

namespace TwistingCocycle

section Flat

variable {R : Type u} {A : Type uA} {M : Type u}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)
  {P : Type u} [Fintype P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)
  (c : Matrix P P R) (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒞" => gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x

/-- The complex of the graded matrix `c`. -/
local notation "𝒦" => gradedMatrixComplex (fun x ↦ -ind x) c hc hcc

/-- **The Künneth theorem for a twisted complex with coefficients of zero differential.** If every
entry of the twisting cocycle `m` acts on the coefficients `(ℳ, dM)` by a scalar,
`α · m x y = c x y • α`, and the coefficients have zero differential and flat terms, then over
every commutative ring the cross products assemble into an isomorphism
`⨁_{p + q = n} Hᵖ(ℳ) ⊗ H^q(𝒦_c) ≅ Hⁿ(ℳ ⊗ ⟨P⟩)`: the Künneth map
`HomologicalComplex.homologyKunneth`, followed by the map in cohomology of
`twistedCochainComplexMatrixTensorIso`. -/
def twistedHomologyKunnethIsoOfFlat [∀ p, Module.Flat R (ℳ p)] (hdM : dM = 0)
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (𝒞).homology p) (fun q ↦ (𝒦).homology q) n ≅
      (m.twistedCochainComplex dM hM).homology n :=
  have : ∀ p, Module.Flat R ((𝒞).X p) := fun p ↦
    Module.Flat.of_linearEquiv (gradedCochainComplexXEquiv p)
  have : IsIso (homologyKunneth 𝒞 𝒦 n) :=
    CochainComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat _ _
      (gradedCochainComplex_d_eq_zero_of_eq_zero hdM) n
  asIso (homologyKunneth 𝒞 𝒦 n) ≪≫
    homologyMapIso (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc) n

/-- On the summand `Hᵖ(ℳ) ⊗ H^q(𝒦_c)`, the Künneth isomorphism is the cross product followed by the
map in cohomology of `twistedCochainComplexMatrixTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_twistedHomologyKunnethIsoOfFlat_hom [∀ p, Module.Flat R (ℳ p)] (hdM : dM = 0)
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (𝒞).homology p) (fun q ↦ (𝒦).homology q) p q n hpq ≫
        (twistedHomologyKunnethIsoOfFlat hM m c hc hcc hdM hmc n).hom =
      homologyCross 𝒞 𝒦 p q n hpq ≫
        homologyMap (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).hom n := by
  simp [twistedHomologyKunnethIsoOfFlat]

end Flat

end TwistingCocycle

/-! ### The coefficients `⊕_k R[k]` -/

section LaurentPolynomial

variable (R : Type u) [CommRing R]

/-- The trivially graded ring `R` acts on its Laurent polynomials, graded by the exponent,
compatibly with the gradings. -/
instance : SetLike.GradedSMul (InternalGrading.ofDecomposition (trivialGrading R R)).opposite.piece
    (AddMonoidAlgebra.grade R : ℤ → Submodule R R[T;T⁻¹]) where
  smul_mem {i j a x} ha hx := by
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece,
      mem_trivialGrading_iff, unop_eq_zero_iff] at ha
    rcases ha with rfl | rfl
    · rw [← op_unop a, op_smul_eq_smul, vadd_eq_add, zero_add]
      exact Submodule.smul_mem _ _ hx
    · rw [zero_smul]
      exact zero_mem _

/-- **The module `⊕_{k ∈ ℤ} R[k]`.** The Laurent polynomials `R[T;T⁻¹]`, graded by the exponent
(`AddMonoidAlgebra.grade`), with zero differential, form a differential graded right module over
the trivially graded ring `R`: a copy of `R`, spanned by `T ^ k`, in every degree `k`. -/
theorem isDGRightModule_laurentPolynomial :
    IsDGRightModule (isDGAlgebra_trivialGrading R)
      (AddMonoidAlgebra.grade R : ℤ → Submodule R R[T;T⁻¹]) 0 where
  isHomogeneous := LinearMap.isHomogeneous_def.2 fun _ _ _ ↦ zero_mem _
  sq_zero _ := rfl
  leibniz _ _ := by simp

end LaurentPolynomial

namespace DGAlgAugmentation

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (e : DGAlgAugmentation h)

/-- The Laurent polynomials restricted along the augmentation. -/
local notation "𝓛" => DGRightModule.RestrictScalars e R[T;T⁻¹]

/-- Their grading by the exponent. -/
local notation "ℒ" => IsDGRightModule.restrictScalarsGrading
  (ℳ := (AddMonoidAlgebra.grade R : ℤ → Submodule R R[T;T⁻¹])) e

/-- Their zero differential. -/
local notation "δ" => IsDGRightModule.restrictScalarsDifferential
  (dM := (0 : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹])) e

/-- **The module `⊕_{k ∈ ℤ} R[k]` acted on through an augmentation.** Restricting the Laurent
polynomials `R[T;T⁻¹]`, graded by the exponent with zero differential, along an augmentation
`ε : A → R` makes them a differential graded right module over `A`, on which `a` acts by the scalar
`ε(a)` (`TauCeti.DGAlgAugmentation.op_smul_laurentPolynomial`). -/
theorem isDGRightModule_laurentPolynomial : IsDGRightModule h ℒ δ :=
  (TauCeti.isDGRightModule_laurentPolynomial R).restrictScalars e

/-- An element `a` acts on `⊕_k R[k]` restricted along the augmentation by the scalar `ε(a)`. -/
theorem op_smul_laurentPolynomial (a : A) (α : 𝓛) : op a • α = e a • α :=
  DGRightModule.RestrictScalars.ext <| by
    rw [DGRightModule.RestrictScalars.val_op_smul, DGRightModule.RestrictScalars.val_smul]
    exact op_smul_eq_smul _ _

/-- Every term of `⊕_k R[k]` is a copy of `R`. -/
instance (q : ℤ) : Module.Flat R (ℒ q) :=
  Module.Flat.of_linearEquiv ((IsDGRightModule.restrictScalarsGradingEquiv e q).trans
    (AddMonoidAlgebra.gradeLinearEquiv R q))

/-- The underlying cochain complex of `⊕_k R[k]`. -/
local notation "𝒞" => gradedCochainComplex ℒ δ
  (IsDGRightModule.isHomogeneous (isDGRightModule_laurentPolynomial e))
  fun _ x ↦ IsDGRightModule.sq_zero (isDGRightModule_laurentPolynomial e) x

/-- **The cohomology of `⊕_k R[k]` is `R` in every degree**: the differential vanishes and the term
of degree `p` is spanned by `T ^ p`. So this cohomology is bounded neither below nor above. -/
def laurentPolynomialHomologyIso (p : ℤ) : (𝒞).homology p ≅ ModuleCat.of R R :=
  have hd (i j : ℤ) : (𝒞).d i j = 0 :=
    gradedCochainComplex_d_eq_zero_of_eq_zero
      (IsDGRightModule.restrictScalarsDifferential_zero e) i j
  ((𝒞).XIsoHomologyOfDEqZero p (hd _ _) (hd _ _)).symm ≪≫
    ((gradedCochainComplexXEquiv p).trans ((IsDGRightModule.restrictScalarsGradingEquiv e p).trans
      (AddMonoidAlgebra.gradeLinearEquiv R p))).toModuleIso

end DGAlgAugmentation

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (e : DGAlgAugmentation h) {P : Type u} [Fintype P] {ind : P → ℤ}
  (m : TwistingCocycle 𝒜 d P ind)

/-- **The twisted cohomology with coefficients `⊕_k R[k]` acted on through an augmentation.** For
every twisting cocycle `m`, in every degree `n`, the cohomology of the twisted complex with
coefficients the Laurent polynomials `R[T;T⁻¹]`, one copy of `R` in each degree, on which `a` acts
by `ε(a)`, is the coproduct of the cohomology `H^q(𝒦_ε)` of the augmented complex of `m` in all
degrees `q`: the summand `H^{n - q}(⊕_k R[k]) ⊗ H^q(𝒦_ε) ≅ R ⊗ H^q(𝒦_ε)` of the Künneth
isomorphism (`twistedHomologyKunnethIsoOfFlat`) goes to `H^q(𝒦_ε)`. -/
def twistedHomologyLaurentPolynomialIso (n : ℤ) :
    (m.twistedCochainComplex _ e.isDGRightModule_laurentPolynomial).homology n ≅
      ∐ fun q ↦ (m.augmentedCochainComplex e).homology q :=
  (twistedHomologyKunnethIsoOfFlat e.isDGRightModule_laurentPolynomial m (m.augmentedMatrix e)
      (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
      (IsDGRightModule.restrictScalarsDifferential_zero e)
      (fun x y α ↦ by rw [e.op_smul_laurentPolynomial, augmentedMatrix_apply]) n).symm ≪≫
    GradedObject.Monoidal.tensorObjIsoSigmaOfIsoTensorUnit _ _
      e.laurentPolynomialHomologyIso n

/-- The underlying cochain complex of `⊕_k R[k]` acted on through the augmentation. -/
local notation "𝒞" => gradedCochainComplex _ _
  (IsDGRightModule.isHomogeneous e.isDGRightModule_laurentPolynomial)
  fun _ x ↦ IsDGRightModule.sq_zero e.isDGRightModule_laurentPolynomial x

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
          (fun x y α ↦ by rw [e.op_smul_laurentPolynomial, augmentedMatrix_apply])).hom n ≫
        (m.twistedHomologyLaurentPolynomialIso e n).hom =
      (e.laurentPolynomialHomologyIso p).hom ▷ (m.augmentedCochainComplex e).homology q ≫
        (λ_ _).hom ≫ Sigma.ι (fun q ↦ (m.augmentedCochainComplex e).homology q) q := by
  rw [← ι_twistedHomologyKunnethIsoOfFlat_hom_assoc (hdM :=
    IsDGRightModule.restrictScalarsDifferential_zero e)]
  simp [twistedHomologyLaurentPolynomialIso]

end TwistingCocycle

end TauCeti

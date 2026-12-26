/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex, Richard Eager
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ScalarConjugation
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# Base change of a cocharacter

A cocharacter `𝔾ₘ → G` of an affine group `G = Spec H` over `R` is given by its coordinate map
`l : H →ₐc[R] LaurentPolynomial R`. For a commutative `R`-algebra `S`, its base change
`BialgHom.baseChangeCocharacter` is the cocharacter of `Spec (S ⊗[R] H)` obtained by extending
scalars and identifying `S ⊗[R] R[T;T⁻¹]` with `S[T;T⁻¹]`. It is compatible with composition with a
homomorphism `G → G'` (`BialgHom.baseChangeCocharacter_comp`).

When Laurent polynomials are read as the group algebra of `Multiplicative ℤ`, the coefficients of
the base-changed cocharacter at `1 ⊗ h` are the images in `S` of those of `l` at `h`
(`BialgHom.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul`). This is the
hypothesis under which the weight spaces of a coalgebra morphism to a group algebra commute with
base change.

Conversely, if `K → S` is injective and the Laurent polynomials `l (1 ⊗ h)` of a cocharacter `l` of
`Spec (S ⊗[R] H)` have coefficients in `K`, then `l` is the base change of a cocharacter of
`Spec (K ⊗[R] H)` (`BialgHom.exists_baseChangeCocharacter_comp_eq`).

An automorphism `σ` of `S` over `R` acts on the cocharacters of `Spec (S ⊗[R] H)` through the
coefficients of the Laurent polynomials (`BialgHom.scalarConjCocharacter`). This is an action
(`BialgHom.scalarConjCocharacter_one`, `BialgHom.scalarConjCocharacter_mul`), it is compatible with
homomorphisms of groups over `S` (`BialgHom.scalarConjCocharacter_comp`), and it fixes the
cocharacters defined over `R` (`BialgHom.scalarConjCocharacter_baseChangeCocharacter`). In
particular it fixes the trivial cocharacter `TauCeti.trivialCocharacter`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open scoped TensorProduct

namespace TauCeti

section Trivial

variable (R A : Type*) [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- The trivial cocharacter of the affine group with coordinate algebra `A` over `R`. -/
noncomputable def trivialCocharacter : A →ₐc[R] LaurentPolynomial R :=
  (Bialgebra.unitBialgHom R (LaurentPolynomial R)).comp (Bialgebra.counitBialgHom R A)

/-- The trivial cocharacter is the counit followed by the unit. -/
theorem trivialCocharacter_def : trivialCocharacter R A =
    (Bialgebra.unitBialgHom R (LaurentPolynomial R)).comp (Bialgebra.counitBialgHom R A) :=
  (rfl)

variable {R A}

/-- The trivial cocharacter on coordinates is the counit. -/
@[simp]
theorem trivialCocharacter_apply (a : A) :
    trivialCocharacter R A a = LaurentPolynomial.C (Coalgebra.counit a) := by
  rw [trivialCocharacter, BialgHom.comp_apply, Bialgebra.unitBialgHom_apply,
    Bialgebra.counitBialgHom_apply, LaurentPolynomial.C_eq_algebraMap]

/-- The image of the trivial cocharacter under a homomorphism of affine groups is trivial. -/
@[simp]
theorem trivialCocharacter_comp {A' : Type*} [Semiring A'] [Bialgebra R A'] (f : A' →ₐc[R] A) :
    (trivialCocharacter R A).comp f = trivialCocharacter R A' := by
  ext a : 1
  simp

end Trivial

end TauCeti

namespace BialgHom

variable {R H : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [Semiring H] [Bialgebra R H]

/-- Extend a cocharacter along a homomorphism of base semirings, using the canonical
identification of the scalar-extended Laurent coordinate algebra. -/
noncomputable def baseChangeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    S ⊗[R] H →ₐc[S] LaurentPolynomial S :=
  (AddMonoidAlgebra.scalarTensorBialgEquiv R S (G := ℤ)).toBialgHom.comp
    (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) l)

/-- The base-changed cocharacter on a pure tensor. -/
@[simp]
theorem baseChangeCocharacter_tmul (l : H →ₐc[R] LaurentPolynomial R) (s : S) (h : H) :
    l.baseChangeCocharacter S (s ⊗ₜ[R] h) =
      s • _root_.AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S) (l h) := by
  simp [baseChangeCocharacter]

/-- The base change of the composite of a cocharacter with a homomorphism is the composite of the
base changes. -/
theorem baseChangeCocharacter_comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    (l : H →ₐc[R] LaurentPolynomial R) (f : H' →ₐc[R] H) :
    (l.comp f).baseChangeCocharacter S =
      (l.baseChangeCocharacter S).comp
        (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) f) :=
  coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s h ↦ by simp)

/-- After relabelling the exponents by `Multiplicative ℤ`, the coefficients of the base-changed
cocharacter at `1 ⊗ h` are the images in `S` of the coefficients of the cocharacter at `h`. -/
theorem coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) (n : Multiplicative ℤ) :
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv S S ℤ
        (l.baseChangeCocharacter S (1 ⊗ₜ[R] h))).coeff n =
      algebraMap R S ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ (l h)).coeff n) := by
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
  simp [AddMonoidAlgebra.coeff_toMultiplicativeBialgEquiv_apply,
    Finsupp.mapDomain_apply_of_injective Multiplicative.ofAdd.injective]

variable {S} in
/-- **Descent of a cocharacter along its coefficients.** Let `S` be an algebra over `K` with
`K → S` injective. A cocharacter `l` of `Spec (S ⊗[R] H)` is the base change of a cocharacter of
`Spec (K ⊗[R] H)` if the Laurent polynomials `l (1 ⊗ h)` have coefficients in `K`, by way of an
algebra homomorphism `f`. -/
theorem exists_baseChangeCocharacter_comp_eq {K : Type*} [CommSemiring K] [Algebra R K]
    [Algebra K S] [IsScalarTower R K S] (hK : Function.Injective (algebraMap K S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) (f : H →ₐ[R] LaurentPolynomial K)
    (hf : ∀ h, AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K S) (f h) = l (1 ⊗ₜ h)) :
    ∃ l₀ : K ⊗[R] H →ₐc[K] LaurentPolynomial K, (l₀.baseChangeCocharacter S).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom = l := by
  let f' : K ⊗[R] H →ₐ[K] LaurentPolynomial K := AlgHom.liftEquiv R K H _ f
  let F : S ⊗[K] (K ⊗[R] H) →ₐc[S] S ⊗[K] LaurentPolynomial K :=
    ((AddMonoidAlgebra.scalarTensorBialgEquiv K S (G := ℤ)).symm.toBialgHom.comp l).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).toBialgHom
  have hl (x : K ⊗[R] H) :
      l (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S (1 ⊗ₜ x)) =
        AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K S) (f' x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a x =>
      rw [TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul,
        ← Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_eq_smul_one_tmul, map_smul]
      simp [f', hf]
  have hF (x : K ⊗[R] H) : F (1 ⊗ₜ x) = 1 ⊗ₜ f' x := by
    apply EquivLike.injective (AddMonoidAlgebra.scalarTensorBialgEquiv K S (G := ℤ))
    rw [AddMonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul, ← hl]
    simp only [F, comp_apply, BialgEquiv.coe_toBialgHom, BialgEquiv.apply_symm_apply]
  refine ⟨ofBaseChange hK f' F hF, ?_⟩
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  simp [f', hf]

/-! ### Automorphisms of the scalars -/

section ScalarConj

variable {S} (σ τ : S ≃ₐ[R] S) (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S)

/-- An automorphism `σ` of `S` over `R` acts on the cocharacters `l` of `Spec (S ⊗[R] H)`. The
cocharacter `σ l` is obtained by applying `σ` to the coefficients of the Laurent polynomials
`l (1 ⊗ h)`. -/
noncomputable def scalarConjCocharacter : S ⊗[R] H →ₐc[S] LaurentPolynomial S :=
  (AddMonoidAlgebra.scalarTensorBialgEquiv R S (G := ℤ)).toBialgHom.comp
    (((AddMonoidAlgebra.scalarTensorBialgEquiv R S (G := ℤ)).symm.toBialgHom.comp l).scalarConj σ)

/-- On the original coordinate algebra, `σ` acts on the coefficients of a cocharacter. -/
@[simp]
theorem scalarConjCocharacter_one_tmul (h : H) :
    l.scalarConjCocharacter σ (1 ⊗ₜ h) =
      AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv (l (1 ⊗ₜ h)) := by
  simpa [scalarConjCocharacter] using
    AddMonoidAlgebra.scalarTensorBialgEquiv_smul_symm σ (l (1 ⊗ₜ h))

/-- The identity automorphism fixes every cocharacter. -/
@[simp]
theorem scalarConjCocharacter_one : l.scalarConjCocharacter 1 = l := by
  ext x : 1
  simp [scalarConjCocharacter]

/-- A product of automorphisms acts on cocharacters by successive transport. -/
theorem scalarConjCocharacter_mul :
    l.scalarConjCocharacter (σ * τ) =
      (l.scalarConjCocharacter τ).scalarConjCocharacter σ := by
  ext x : 1
  simp [scalarConjCocharacter, ← BialgHom.comp_assoc, BialgHom.scalarConj_mul]

/-- A cocharacter fixed by `σ` is fixed by every power of `σ`. -/
theorem scalarConjCocharacter_pow_eq_self {σ : S ≃ₐ[R] S}
    {l : S ⊗[R] H →ₐc[S] LaurentPolynomial S} (h : l.scalarConjCocharacter σ = l) (n : ℕ) :
    l.scalarConjCocharacter (σ ^ n) = l := by
  induction n with
  | zero => rw [pow_zero, scalarConjCocharacter_one]
  | succ n ih => rw [pow_succ, scalarConjCocharacter_mul, h, ih]

/-- A cocharacter that is defined over `R` is fixed by the automorphisms of `S` over `R`. -/
@[simp]
theorem scalarConjCocharacter_baseChangeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    (l.baseChangeCocharacter S).scalarConjCocharacter σ = l.baseChangeCocharacter S := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  ext n
  simp [Algebra.ofId_apply]

/-- The trivial cocharacter is fixed by the automorphisms of `S` over `R`. -/
@[simp]
theorem scalarConjCocharacter_trivialCocharacter :
    (TauCeti.trivialCocharacter S (S ⊗[R] H)).scalarConjCocharacter σ =
      TauCeti.trivialCocharacter S (S ⊗[R] H) := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  have h₀ (r : R) : AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv
      (LaurentPolynomial.C (algebraMap R S r)) = LaurentPolynomial.C (algebraMap R S r) := by
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingEquiv_single]
    simp
  simp [Algebra.smul_def, h₀]

/-- The action of `σ` on cocharacters is compatible with a homomorphism of groups over `S`: it
transports both the cocharacter and the homomorphism. -/
theorem scalarConjCocharacter_comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    (f : S ⊗[R] H' →ₐc[S] S ⊗[R] H) :
    (l.comp f).scalarConjCocharacter σ = (l.scalarConjCocharacter σ).comp (f.scalarConj σ) := by
  rw [scalarConjCocharacter, scalarConjCocharacter, BialgHom.comp_assoc, ← scalarConj_comp,
    BialgHom.comp_assoc]

end ScalarConj

end BialgHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex, Richard Eager
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.ScalarConjugation
public import TauCeti.Algebra.Bialgebra.ScalarConjugation
import TauCeti.Algebra.Bialgebra.Hom.Descend

/-!
# Base change of a cocharacter

A cocharacter `𝔾ₘ → G` of an affine group `G = Spec H` over `R` is given by its coordinate map
`l : H →ₐc[R] LaurentPolynomial R`. For a commutative `R`-algebra `S`, its base change
`BialgHom.baseChangeCocharacter` is the cocharacter of `Spec (S ⊗[R] H)` obtained by extending
scalars and identifying `S ⊗[R] R[T;T⁻¹]` with `S[T;T⁻¹]`. It is compatible with composition with a
homomorphism `G → G'` (`BialgHom.baseChangeCocharacter_comp`) and with composition of scalar
extensions (`BialgHom.baseChangeCocharacter_baseChangeCocharacter`), and the base change of the
trivial cocharacter is trivial (`BialgHom.baseChangeCocharacter_trivialCocharacter`). It commutes
with passing to the opposite cocharacter (`BialgHom.oppositeCocharacter_baseChangeCocharacter`).

When Laurent polynomials are read as the group algebra of `Multiplicative ℤ`, the coefficients of
the base-changed cocharacter at `1 ⊗ h` are the images in `S` of those of `l` at `h`
(`BialgHom.coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul`). This is the
hypothesis under which the weight spaces of a coalgebra morphism to a group algebra commute with
base change.

Conversely, if `K → S` is injective and the Laurent polynomials `l (1 ⊗ h)` of a cocharacter `l` of
`Spec (S ⊗[R] H)` have coefficients in `K`, then `l` is the base change of a cocharacter of
`Spec (K ⊗[R] H)` (`BialgHom.exists_baseChangeCocharacter_comp_eq`), which is unique
(`BialgHom.baseChangeCocharacter_tower_injective`). It suffices to consider generators `h` of `H`
(`BialgHom.exists_baseChangeCocharacter_comp_eq_of_adjoin_eq_top`). The base change from `K` to `S`
is compatible with homomorphisms of groups over `R` (`BialgHom.baseChangeCocharacter_tower_comp`),
and it is determined by its values on `H`, which arise by applying `K → S` to the coefficients
(`BialgHom.baseChangeCocharacter_tower_eq_of_apply_one_tmul`). It is also compatible with
automorphisms of `K` that extend to `S`, for the action described next
(`BialgHom.scalarConjCocharacter_baseChangeCocharacter_tower`). For an injective scalar extension
`R → S`, a cocharacter over `S` of a closed subgroup is the base change of one over `R` as soon as
its composite with the inclusion is a base change
(`BialgHom.exists_baseChangeCocharacter_eq_of_surjective`).

An automorphism `σ` of `S` over `R` acts on the cocharacters of `Spec (S ⊗[R] H)` through the
coefficients of the Laurent polynomials (`BialgHom.scalarConjCocharacter`, the case `X = ℤ` of
`BialgHom.scalarConjCoeff`). This is an action
(`BialgHom.scalarConjCocharacter_one`, `BialgHom.scalarConjCocharacter_mul`), it is compatible with
homomorphisms of groups over `S` (`BialgHom.scalarConjCocharacter_comp`), and it fixes the
cocharacters defined over `R` (`BialgHom.scalarConjCocharacter_baseChangeCocharacter`). Over a
domain it preserves the pairing with the characters of `Spec (S ⊗[R] H)`, which are the group-like
elements of `S ⊗[R] H` (`BialgHom.scalarConjCocharacter_smul_of_isGroupLikeElem`).

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open scoped TensorProduct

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

/-- Scalar extension over the ground semiring recovers the original cocharacter after
identifying the scalar extension of its domain with the domain. -/
@[simp]
theorem baseChangeCocharacter_comp_lid_symm (l : H →ₐc[R] LaurentPolynomial R) :
    (l.baseChangeCocharacter R).comp
      (_root_.Bialgebra.TensorProduct.lid R H).symm.toBialgHom = l := by
  refine DFunLike.ext _ _ fun h ↦ ?_
  simp

/-- Extending a cocharacter along `R → S → K` agrees with extending it directly to `K` after
identifying the two scalar extensions of the bialgebra by the tower equivalence. -/
@[simp]
theorem baseChangeCocharacter_baseChangeCocharacter (K : Type*) [CommSemiring K] [Algebra R K]
    [Algebra S K] [IsScalarTower R S K] (l : H →ₐc[R] LaurentPolynomial R) :
    ((l.baseChangeCocharacter S).baseChangeCocharacter K).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H K).symm.toBialgHom =
        l.baseChangeCocharacter K := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s h ↦ ?_)
  ext n
  simp [IsScalarTower.algebraMap_apply R S K]

variable (R H) in
/-- The base change of the trivial cocharacter is trivial. -/
@[simp]
theorem baseChangeCocharacter_trivialCocharacter :
    (TauCeti.trivialCocharacter R H).baseChangeCocharacter S =
      TauCeti.trivialCocharacter S (S ⊗[R] H) := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  simp [Algebra.smul_def]

/-- Scalar extension of cocharacters commutes with passing to the opposite cocharacter. -/
@[simp]
theorem oppositeCocharacter_baseChangeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    (l.baseChangeCocharacter S).oppositeCocharacter =
      l.oppositeCocharacter.baseChangeCocharacter S := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  ext n
  simp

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

variable {S} in
/-- **Descent of a cocharacter along its coefficients on generators.** Let `S` be an algebra over
`K` with `K → S` injective. A cocharacter `l` of `Spec (S ⊗[R] H)` is the base change of a
cocharacter of `Spec (K ⊗[R] H)` if, for `h` in a set of generators of the algebra `H`, the Laurent
polynomial `l (1 ⊗ h)` has coefficients in `K`. -/
theorem exists_baseChangeCocharacter_comp_eq_of_adjoin_eq_top {K : Type*} [CommSemiring K]
    [Algebra R K] [Algebra K S] [IsScalarTower R K S] (hK : Function.Injective (algebraMap K S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) {s : Set H} (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ x ∈ s, ∀ n, (l (1 ⊗ₜ x)).coeff n ∈ Set.range (algebraMap K S)) :
    ∃ l₀ : K ⊗[R] H →ₐc[K] LaurentPolynomial K, (l₀.baseChangeCocharacter S).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom = l := by
  let P : H →ₐ[R] LaurentPolynomial S :=
    ((l : S ⊗[R] H →ₐ[S] LaurentPolynomial S).restrictScalars R).comp
      Algebra.TensorProduct.includeRight
  let φ : LaurentPolynomial K →ₐ[R] LaurentPolynomial S :=
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K S)).restrictScalars R
  have hfun : ⇑φ = AddMonoidAlgebra.map (algebraMap K S : K →+ S) := by
    ext p n
    simp [φ, Algebra.ofId_apply]
  have hP : ⊤ ≤ φ.range.comap P := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro x hx
    rw [Subalgebra.coe_comap, Set.mem_preimage, AlgHom.coe_range, hfun, AddMonoidAlgebra.range_map]
    exact h x hx
  obtain ⟨f, hf⟩ := (AlgHom.mem_mrange_mapValue_iff (hfun ▸ AddMonoidAlgebra.map_injective _ hK)
    (f := .toConv P)).mpr fun _ ↦ hP trivial
  exact exists_baseChangeCocharacter_comp_eq hK l f.ofConv fun x ↦ by
    simpa [φ, P] using congr(($hf).ofConv x)

variable {S} in
/-- **Descent of a cocharacter along a closed immersion.** Let `f` be a surjective homomorphism of
bialgebras and let `R → S` be injective. If the composite of a cocharacter `l` over `S` with `f`
is the base change of a cocharacter over `R`, then so is `l`. -/
theorem exists_baseChangeCocharacter_eq_of_surjective {H' : Type*} [Semiring H'] [Bialgebra R H']
    (hS : Function.Injective (algebraMap R S)) {f : H' →ₐc[R] H} (hf : Function.Surjective f)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) (l' : H' →ₐc[R] LaurentPolynomial R)
    (h : l'.baseChangeCocharacter S =
      l.comp (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) f)) :
    ∃ l₀ : H →ₐc[R] LaurentPolynomial R, l₀.baseChangeCocharacter S = l := by
  have key (a : H') : AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S) (l' a) = l (1 ⊗ₜ f a) := by
    simpa using DFunLike.congr_fun h (1 ⊗ₜ a)
  have hinj : Function.Injective (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R S)) :=
    AddMonoidAlgebra.map_injective _ hS
  refine ⟨f.descend hf l' fun a b hab ↦ hinj (by rw [key, key, hab]), ?_⟩
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  obtain ⟨a, rfl⟩ := hf x
  simpa using key a

/-- **Base change in a tower.** The base change to `S` of the base change to `K` of a cocharacter
over `R` is its base change to `S`. -/
@[simp]
theorem baseChangeCocharacter_baseChangeCocharacter (K : Type*) [CommSemiring K] [Algebra R K]
    [Algebra K S] [IsScalarTower R K S] (l : H →ₐc[R] LaurentPolynomial R) :
    ((l.baseChangeCocharacter K).baseChangeCocharacter S).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom =
      l.baseChangeCocharacter S := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  ext n
  simp [Algebra.ofId_apply]

variable {S} in
/-- If `K → S` is injective, a cocharacter of `Spec (K ⊗[R] H)` is determined by its base
change to `S`. -/
theorem baseChangeCocharacter_tower_injective (K : Type*) [CommSemiring K] [Algebra R K]
    [Algebra K S] [IsScalarTower R K S] (hK : Function.Injective (algebraMap K S)) :
    Function.Injective fun l : K ⊗[R] H →ₐc[K] LaurentPolynomial K ↦
      (l.baseChangeCocharacter S).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom := by
  intro l l' h
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  ext n
  apply hK
  simpa [Algebra.ofId_apply] using congrArg (fun p ↦ p.coeff n) (DFunLike.congr_fun h (1 ⊗ₜ x))

/-- **Base change in a tower is compatible with homomorphisms.** For a homomorphism of bialgebras
`f` over `R` and a cocharacter `l` of `Spec (K ⊗[R] H)`, the composite of the base change of `l` to
`S` with the base change of `f` is the base change to `S` of the composite over `K`. -/
theorem baseChangeCocharacter_tower_comp {K : Type*} [CommSemiring K] [Algebra R K]
    [Algebra K S] [IsScalarTower R K S] {H' : Type*} [Semiring H'] [Bialgebra R H']
    (l : K ⊗[R] H →ₐc[K] LaurentPolynomial K) (f : H' →ₐc[R] H) :
    ((l.baseChangeCocharacter S).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom).comp
        (_root_.Bialgebra.TensorProduct.map (BialgHom.id S S) f) =
      ((l.comp (_root_.Bialgebra.TensorProduct.map (BialgHom.id K K) f)).baseChangeCocharacter
        S).comp
          (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H' S).symm.toBialgHom := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  simp

variable {S} in
/-- If the values of the cocharacter `l'` over `S` on `H` arise from those of the cocharacter `l`
over `K` by applying `K → S` to the coefficients, then `l'` is the base change of `l` to `S`. -/
theorem baseChangeCocharacter_tower_eq_of_apply_one_tmul {K : Type*} [CommSemiring K] [Algebra R K]
    [Algebra K S] [IsScalarTower R K S] (l : K ⊗[R] H →ₐc[K] LaurentPolynomial K)
    (l' : S ⊗[R] H →ₐc[S] LaurentPolynomial S)
    (h : ∀ x, l' (1 ⊗ₜ x) = AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K S) (l (1 ⊗ₜ x))) :
    (l.baseChangeCocharacter S).comp
      (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom = l' := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  simp [h]

/-! ### Automorphisms of the scalars -/

section ScalarConj

variable {S} (σ τ : S ≃ₐ[R] S) (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S)

/-- An automorphism `σ` of `S` over `R` acts on the cocharacters `l` of `Spec (S ⊗[R] H)`. The
cocharacter `σ l` is obtained by applying `σ` to the coefficients of the Laurent polynomials
`l (1 ⊗ h)`. -/
noncomputable def scalarConjCocharacter : S ⊗[R] H →ₐc[S] LaurentPolynomial S :=
  l.scalarConjCoeff σ

/-- For `X = ℤ`, the action on the coefficients is the action on cocharacters. -/
@[simp]
theorem scalarConjCoeff_eq_scalarConjCocharacter :
    l.scalarConjCoeff σ = l.scalarConjCocharacter σ :=
  (rfl)

/-- On the original coordinate algebra, `σ` acts on the coefficients of a cocharacter. -/
@[simp]
theorem scalarConjCocharacter_one_tmul (h : H) :
    l.scalarConjCocharacter σ (1 ⊗ₜ h) =
      AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv (l (1 ⊗ₜ h)) :=
  scalarConjCoeff_one_tmul σ l h

/-- **Evaluation is equivariant** under simultaneous transport of the cocharacter and its
argument: the value of `σ l` at `σ • x` is `σ` applied to the coefficients of the value of `l`
at `x`. -/
@[simp]
theorem scalarConjCocharacter_smul (x : S ⊗[R] H) :
    l.scalarConjCocharacter σ (σ • x) =
      AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv (l x) :=
  scalarConjCoeff_smul σ l x

/-- **Automorphisms preserve the pairing of cocharacters and characters.** Over a domain `S`, the
transported cocharacter takes the same value at the image `σ • x` of a group-like element `x` as
`l` takes at `x`. -/
theorem scalarConjCocharacter_smul_of_isGroupLikeElem {S : Type*} [CommRing S] [IsDomain S]
    [Algebra R S] (σ : S ≃ₐ[R] S) (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) {x : S ⊗[R] H}
    (hx : IsGroupLikeElem S x) : l.scalarConjCocharacter σ (σ • x) = l x := by
  obtain ⟨n, hn⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 (hx.map l)
  rw [scalarConjCocharacter_smul, ← hn, AddMonoidAlgebra.mapRingEquiv_single, map_one]

/-- The identity automorphism fixes every cocharacter. -/
@[simp]
theorem scalarConjCocharacter_one : l.scalarConjCocharacter 1 = l :=
  scalarConjCoeff_one l

/-- A product of automorphisms acts on cocharacters by successive transport. -/
theorem scalarConjCocharacter_mul :
    l.scalarConjCocharacter (σ * τ) =
      (l.scalarConjCocharacter τ).scalarConjCocharacter σ :=
  scalarConjCoeff_mul σ τ l

/-- A cocharacter fixed by `σ` is fixed by every power of `σ`. -/
theorem scalarConjCocharacter_pow_eq_self {σ : S ≃ₐ[R] S}
    {l : S ⊗[R] H →ₐc[S] LaurentPolynomial S} (h : l.scalarConjCocharacter σ = l) (n : ℕ) :
    l.scalarConjCocharacter (σ ^ n) = l := by
  induction n with
  | zero => rw [pow_zero, scalarConjCocharacter_one]
  | succ n ih => rw [pow_succ, scalarConjCocharacter_mul, h, ih]

/-- If a cocharacter `l` is fixed by the stabilizer of a point `x`, its conjugate `σ l` depends only
on `σ • x`. -/
theorem scalarConjCocharacter_eq_of_smul_eq {X : Type*} [MulAction (S ≃ₐ[R] S) X] {x : X}
    {l : S ⊗[R] H →ₐc[S] LaurentPolynomial S}
    (hl : ∀ σ : S ≃ₐ[R] S, σ • x = x → l.scalarConjCocharacter σ = l) {σ τ : S ≃ₐ[R] S}
    (h : σ • x = τ • x) : l.scalarConjCocharacter σ = l.scalarConjCocharacter τ := by
  have := hl (τ⁻¹ * σ) (by rw [mul_smul, h, inv_smul_smul])
  rw [← mul_inv_cancel_left τ σ, scalarConjCocharacter_mul, this]

/-- A cocharacter that is defined over `R` is fixed by the automorphisms of `S` over `R`. -/
@[simp]
theorem scalarConjCocharacter_baseChangeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    (l.baseChangeCocharacter S).scalarConjCocharacter σ = l.baseChangeCocharacter S := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  ext n
  simp [Algebra.ofId_apply]

/-- If the automorphism `σ` of `S` extends the automorphism `τ` of `K`, then the base change of
cocharacters from `K` to `S` carries the action of `τ` to that of `σ`. -/
theorem scalarConjCocharacter_baseChangeCocharacter_tower (K : Type*) [CommSemiring K]
    [Algebra R K] [Algebra K S] [IsScalarTower R K S] {τ : K ≃ₐ[R] K} {σ : S ≃ₐ[R] S}
    (hσ : ∀ x, σ (algebraMap K S x) = algebraMap K S (τ x))
    (l : K ⊗[R] H →ₐc[K] LaurentPolynomial K) :
    ((l.baseChangeCocharacter S).comp (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv
        R K H S).symm.toBialgHom).scalarConjCocharacter σ =
      ((l.scalarConjCocharacter τ).baseChangeCocharacter S).comp
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  ext n
  simp [Algebra.ofId_apply, hσ]

/-- The action of `σ` on cocharacters is compatible with a homomorphism of groups over `S`: it
transports both the cocharacter and the homomorphism. -/
theorem scalarConjCocharacter_comp {H' : Type*} [Semiring H'] [Bialgebra R H']
    (f : S ⊗[R] H' →ₐc[S] S ⊗[R] H) :
    (l.comp f).scalarConjCocharacter σ = (l.scalarConjCocharacter σ).comp (f.scalarConj σ) :=
  scalarConjCoeff_comp σ l f

end ScalarConj

end BialgHom

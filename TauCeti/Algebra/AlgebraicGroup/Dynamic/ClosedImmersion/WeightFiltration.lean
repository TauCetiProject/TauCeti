/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient

/-!
# Weight filtrations under closed immersions

Let `K = Spec A` be an affine group, `G = Spec H` an affine group or monoid, and `K → G` a closed
immersion, given by a surjection `φ : H → A` of coordinate rings. A cocharacter `μ` of `K` gives the
cocharacter `μ ∘ φ` of `G`, whose weight filtration on a representation of `G` is that of `μ` on the
restriction to `K` (`BialgHom.weightFiltration_corestrict`).

The representations of `K` that extend to `G` are in general not all of them. They still decide
whether two cocharacters `μ` and `ν` of `K` define the same filtrations. Let `H` be projective over
the base, as it is over a field. If the filtrations agree on the finite representations of `G`,
they agree on every representation of `K`, and a rational point of the dynamic parabolic of `μ` in
`K` conjugates `μ` to `ν`. Similarly for containment and the dynamic unipotent subgroup.

It is also enough to test one representation of `G` whose matrix coefficients generate `H`,
without assuming that `H` is projective over the base. For the closed immersion of `SLₙ` in the
monoid of `n × n` matrices, the standard representation is one.

Closedness cannot be dropped. Over a nonzero base, the cocharacters `t` and `t⁻¹` of `𝔾ₘ` become
equal in the trivial group, but define different filtrations of the representation of `𝔾ₘ` of
weight one.

## Main results

* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff_weightFiltration_comp_le`: a unique
  point of the subgroup `U(μ)` of `K` conjugates `μ` to `ν` exactly when each step of the filtration
  of `μ` lies in the corresponding step for `ν` on one representation of `G` whose matrix
  coefficients generate `H`.
* `BialgHom.forall_regular_weightFiltration_comp_le_iff`: containment on the regular representation
  of `G` is equivalent to containment on that of `K`, and implies containment on every
  representation of `K` (`BialgHom.weightFiltration_le_of_forall_regular_weightFiltration_comp_le`).
  Here and in the next item `K` may be a monoid too.
* `BialgHom.weightFiltration_le_of_forall_weightFiltration_comp_le` and
  `BialgHom.weightFiltration_eq_of_forall_weightFiltration_comp_eq`: for `H` projective, containment
  or equality on the finite representations of `G` gives the same on every representation of `K`.
  In particular equality on the finite representations of `G` and of `K` are equivalent
  (`BialgHom.forall_weightFiltration_comp_eq_iff`).
* `BialgHom.existsUnique_mem_unipotent_conjCocharacter_eq_iff_forall_weightFiltration_comp_le` and
  `BialgHom.forall_weightFiltration_comp_eq_iff_exists_mem_parabolic_conjCocharacter_eq`: for `H`
  projective, the criteria for containment and for equality on the finite representations of `G`.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, the uniqueness part of the proof of Lemma 5.42, for the identity component of
  a group with reductive identity component in characteristic 0.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v w

section Bialgebra

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K]
  [Bialgebra R K] {φ : H →ₐc[R] K}

/-- If the filtrations of `μ` on the restriction of a comodule `V` over `H` lie in those of `ν`,
then `ν(T) μ(T⁻¹)` has no negative coefficients on the images in `K` of the matrix coefficients of
`V`. -/
private theorem coeff_genericPoint_mul_oppositeCocharacter_map_matrixCoefficient_eq_zero
    (μ ν : K →ₐc[R] LaurentPolynomial R) {V : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R H V]
    (h : ∀ a, (μ.comp φ).weightFiltration V a ≤ (ν.comp φ).weightFiltration V a)
    (f : Module.Dual R V) (v : V) {n : ℤ} (hn : n < 0) :
    ((genericPoint R ν * genericPoint R μ.oppositeCocharacter).ofConv
      (φ (Comodule.matrixCoefficient (C := H) f v))).coeff n = 0 := by
  let : Comodule R K V := Comodule.Corestrict φ.toCoalgHom
  have hc := μ.coeff_genericPoint_mul_oppositeCocharacter_matrixCoefficient_eq_zero (V := V)
    (l' := ν) (fun a ↦ by simpa only [weightFiltration_corestrict] using h a) f v hn
  rwa [φ.toCoalgHom.matrixCoefficient_corestrict] at hc

/-- If `φ` is surjective and each step of the filtration of `μ` on the regular comodule of `H` lies
in the corresponding step for `ν`, then this holds on every comodule over `K`. -/
theorem weightFiltration_le_of_forall_regular_weightFiltration_comp_le
    (hφ : Function.Surjective φ) {μ ν : K →ₐc[R] LaurentPolynomial R}
    (h : ∀ a, (μ.comp φ).weightFiltration H a ≤ (ν.comp φ).weightFiltration H a)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R K V] (a : ℤ) :
    μ.weightFiltration V a ≤ ν.weightFiltration V a := by
  obtain ⟨F, hF⟩ := exists_ofPolyPoint_eq_iff.mpr (hφ.forall.mpr fun x n hn ↦ by
    obtain ⟨f, m, rfl⟩ := (Comodule.mem_matrixCoefficientSet_iff x).mp
      (Comodule.mem_regular_matrixCoefficientSet (R := R) x)
    exact coeff_genericPoint_mul_oppositeCocharacter_map_matrixCoefficient_eq_zero μ ν h f m hn)
  exact μ.weightFiltration_le_of_ofPolyPoint_eq hF V a

/-- For `φ` surjective, each step of the filtration of `μ` lies in the corresponding step for `ν` on
the regular comodule of `H` exactly when this holds on the regular comodule of `K`. -/
theorem forall_regular_weightFiltration_comp_le_iff (hφ : Function.Surjective φ)
    (μ ν : K →ₐc[R] LaurentPolynomial R) :
    (∀ a, (μ.comp φ).weightFiltration H a ≤ (ν.comp φ).weightFiltration H a) ↔
      ∀ a, μ.weightFiltration K a ≤ ν.weightFiltration K a := by
  refine ⟨fun h a ↦ weightFiltration_le_of_forall_regular_weightFiltration_comp_le hφ h K a,
    fun h a ↦ ?_⟩
  let : Comodule R K H := Comodule.Corestrict φ.toCoalgHom
  simpa only [weightFiltration_corestrict] using
    weightFiltration_le_of_forall_regular_weightFiltration_comp_le (φ := BialgHom.id R K)
      Function.surjective_id (by simpa only [BialgHom.comp_id] using h) H a

end Bialgebra

section

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring K]
  [HopfAlgebra R K] {φ : H →ₐc[R] K}

/-- **Comparison on one comodule over `H`.** Let `φ` be surjective, and let `V` be
a comodule over `H` whose matrix coefficients generate `H` as an algebra. A unique point of `U(μ)`
conjugates `μ` to `ν` exactly when each step of the filtration of `μ` on the restriction of `V` lies
in the corresponding step for `ν`. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_iff_weightFiltration_comp_le
    (hφ : Function.Surjective φ) (μ ν : K →ₐc[R] LaurentPolynomial R)
    {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]
    (hV : Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := V) = ⊤) :
    (∃! u, u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν) ↔
      ∀ a, (μ.comp φ).weightFiltration V a ≤ (ν.comp φ).weightFiltration V a := by
  let : Comodule R K V := Comodule.Corestrict φ.toCoalgHom
  rw [μ.existsUnique_mem_unipotent_conjCocharacter_eq_iff_weightFiltration_le ν (V := V)]
  · simp only [weightFiltration_corestrict]
  · rw [matrixCoefficientSubalgebra_corestrict, hV, Algebra.map_top]
    exact (AlgHom.range_eq_top _).mpr hφ

end

section Finite

variable {R : Type u} {H : Type v} {K : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Module.Projective R H]

section Bialgebra

variable [Semiring K] [Bialgebra R K] {φ : H →ₐc[R] K}

/-- **Containment for comodules over `H` and `K`.** Let `φ` be surjective and `H`
projective over `R`. If on every finite comodule over `H` each step of the filtration of `μ` lies in
the corresponding step for `ν`, then this holds on every comodule over `K`, finite or not. Nothing
is assumed about `K` as a module. -/
theorem weightFiltration_le_of_forall_weightFiltration_comp_le (hφ : Function.Surjective φ)
    {μ ν : K →ₐc[R] LaurentPolynomial R}
    (h : ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      (μ.comp φ).weightFiltration M a ≤ (ν.comp φ).weightFiltration M a)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R K V] (a : ℤ) :
    μ.weightFiltration V a ≤ ν.weightFiltration V a := by
  -- Every function on `K` is a matrix coefficient of the restriction of a finite comodule.
  obtain ⟨F, hF⟩ := exists_ofPolyPoint_eq_iff.mpr (hφ.forall.mpr fun x n hn ↦ by
    obtain ⟨M, f, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := R) x
    exact coeff_genericPoint_mul_oppositeCocharacter_map_matrixCoefficient_eq_zero μ ν (h M) f m hn)
  exact μ.weightFiltration_le_of_ofPolyPoint_eq hF V a

/-- Let `φ` be surjective and `H` projective over `R`. If the filtrations of `μ` and `ν` agree on
every finite comodule over `H`, then they agree on every comodule over `K`, finite or not. -/
theorem weightFiltration_eq_of_forall_weightFiltration_comp_eq (hφ : Function.Surjective φ)
    {μ ν : K →ₐc[R] LaurentPolynomial R}
    (h : ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      (μ.comp φ).weightFiltration M a = (ν.comp φ).weightFiltration M a)
    (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R K V] (a : ℤ) :
    μ.weightFiltration V a = ν.weightFiltration V a :=
  le_antisymm
    (weightFiltration_le_of_forall_weightFiltration_comp_le hφ (fun M a ↦ (h M a).le) V a)
    (weightFiltration_le_of_forall_weightFiltration_comp_le hφ (fun M a ↦ (h M a).ge) V a)

/-- **Equality on finite comodules over `H` and `K`.** Let `φ` be
surjective and `H` projective over `R`. The filtrations of `μ` and `ν` agree on every finite
comodule over `H` exactly when they agree on every finite comodule over `K`. -/
theorem forall_weightFiltration_comp_eq_iff (hφ : Function.Surjective φ)
    (μ ν : K →ₐc[R] LaurentPolynomial R) :
    (∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      (μ.comp φ).weightFiltration M a = (ν.comp φ).weightFiltration M a) ↔
      ∀ (M : FGComoduleCat.{u, w, v} R K) (a : ℤ),
        μ.weightFiltration M a = ν.weightFiltration M a := by
  refine ⟨fun h M a ↦ weightFiltration_eq_of_forall_weightFiltration_comp_eq hφ h M a,
    fun h M a ↦ ?_⟩
  let : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
  simpa only [weightFiltration_corestrict] using h (FGComoduleCat.of (R := R) (C := K) M) a

end Bialgebra

variable [CommSemiring K] [HopfAlgebra R K] {φ : H →ₐc[R] K}

/-- **Containment on finite comodules over `H`.** Let `φ` be surjective and
`H` projective over `R`. A unique point of `U(μ)` conjugates `μ` to `ν` exactly when, on every
finite comodule over `H`, each step of the filtration of `μ` lies in the corresponding step for `ν`.
Nothing is assumed about `K` as a module. -/
theorem existsUnique_mem_unipotent_conjCocharacter_eq_iff_forall_weightFiltration_comp_le
    (hφ : Function.Surjective φ) (μ ν : K →ₐc[R] LaurentPolynomial R) :
    (∃! u, u ∈ unipotent R μ ∧ μ.conjCocharacter u = ν) ↔
      ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
        (μ.comp φ).weightFiltration M a ≤ (ν.comp φ).weightFiltration M a := by
  constructor
  · rintro ⟨u, ⟨hu, rfl⟩, -⟩ M a
    let : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
    simpa only [weightFiltration_corestrict] using
      (μ.weightFiltration_conjCocharacter_of_mem_parabolic (unipotent_le_parabolic hu) M a).ge
  · -- Containment then holds on the regular comodule of `K`.
    exact fun h ↦ (μ.existsUnique_mem_unipotent_conjCocharacter_eq_iff_regular_weightFiltration_le
      ν).mpr fun a ↦ weightFiltration_le_of_forall_weightFiltration_comp_le hφ h K a

/-- **Equality on finite comodules over `H`.** Let `φ` be surjective and `H`
projective over `R`. The filtrations of `μ` and `ν` agree on every finite comodule over `H` exactly
when a rational point of the dynamic parabolic `P(μ)` of `K` conjugates `μ` to `ν`. -/
theorem forall_weightFiltration_comp_eq_iff_exists_mem_parabolic_conjCocharacter_eq
    (hφ : Function.Surjective φ) (μ ν : K →ₐc[R] LaurentPolynomial R) :
    (∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      (μ.comp φ).weightFiltration M a = (ν.comp φ).weightFiltration M a) ↔
      ∃ p ∈ parabolic R μ, μ.conjCocharacter p = ν := by
  constructor
  · intro h
    obtain ⟨u, ⟨hu, hconj⟩, -⟩ :=
      (existsUnique_mem_unipotent_conjCocharacter_eq_iff_forall_weightFiltration_comp_le
        hφ μ ν).mpr fun M a ↦ (h M a).le
    exact ⟨u, unipotent_le_parabolic hu, hconj⟩
  · rintro ⟨p, hp, rfl⟩ M a
    let : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
    simpa only [weightFiltration_corestrict] using
      (μ.weightFiltration_conjCocharacter_of_mem_parabolic hp M a).symm

end Finite

end BialgHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Vector
public import TauCeti.RepresentationTheory.RestrictScalars

import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.Basis.SpanExtend
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Cocharacter

/-!
# The Hodge–Tate cocharacter in an affine group

Let `R` be a `ℚ_p`-algebra with a map `i : R → ℂ_p`, let `G` be an affine group over `R` with
commutative coordinate ring `H`, and let `V` be a representation of `G`. Let `Γ` be a monoid with a
homomorphism `j : Γ → G_{ℚ_p} = Gal(PadicAlgCl p / ℚ_p)` whose image is a neighbourhood of `1`, and
let `ρ` be a representation of `Γ` on `V` such that `ρ g` is the action of a point of `G(R)` for `g`
near `1`. For instance `Γ` is the absolute Galois group of a finite extension of `ℚ_p` inside
`PadicAlgCl p`, `R` is a finite extension of `ℚ_p`, and `ρ` comes from a homomorphism
`Γ → G'(R)`, where `G'` contains `G` as an open subgroup.

For `m : ℤ` the *labelled Hodge–Tate space* `D_m(i)` is the `ℂ_p`-span in `ℂ_p ⊗[R] V` of the
projections of the vectors `y ∈ ℂ_p ⊗[ℚ_p] V` with `(j g ⊗ ρ g) y = χ(j g) ^ m • y` for `g` near
`1`, where `χ` is the cyclotomic character. The label is the map `i`. The eigenvector equation is
imposed before the projection, since `j g ⊗ ρ g` need not descend to `ℂ_p ⊗[R] V`. A cocharacter `μ`
of `G` over `ℂ_p` is the *Hodge–Tate cocharacter* of `ρ` if its weight-`m` space on `ℂ_p ⊗[R] V` is
`D_m(i)` for every `m`.

We prove that if `V` is faithful, then `ρ` has a Hodge–Tate cocharacter if and only if the spaces
`D_m(i)` span `ℂ_p ⊗[R] V`, that is, if and only if `ρ` is Hodge–Tate at `i`. The cocharacter is
then unique, and it is also the Hodge–Tate cocharacter of `ρ` on every other representation of `G`
on which `ρ` is Hodge–Tate at `i`. So it depends only on the homomorphism to `G`, not on `V`.

## Conventions

The cyclotomic character has weight `1`: if `Γ` acts on `V` near `1` through the composite of `χ`
and a cocharacter `l` of `G`, the Hodge–Tate cocharacter is `l`
(`PadicComplex.isHodgeTateCocharacter_baseChangeCocharacter`). The weight of a cocharacter is the
opposite of the index of `PadicComplex.hodgeTateVectors`, for which `ℂ_p(1)` is spanned by a vector
of index `-1`: the space `D_m(i)` is spanned by the projections of the vectors in
`hodgeTateVectors j ρ (-m)`, so `D_m(i)` sits in filtration degree `-m`.

## Main definitions

* `PadicComplex.labeledHodgeTateSpace j ρ m`: the space `D_m(i)`.
* `PadicComplex.IsHodgeTateCocharacter j ρ μ`: the cocharacter `μ` is the Hodge–Tate cocharacter of
  `ρ`.

## Main results

* `PadicComplex.iSupIndep_labeledHodgeTateSpace`: the spaces `D_m(i)` are independent.
* `PadicComplex.span_image_eq_labeledHodgeTateSpace`: the spaces `D_m(i)` can be computed from
  smaller sets of eigenvectors, as long as these span; for instance from the vectors for which the
  eigenvector equation holds for all `g`.
* `PadicComplex.existsUnique_isHodgeTateCocharacter_iff`: in a faithful representation, there is
  a unique Hodge–Tate cocharacter if and only if the spaces `D_m(i)` span.
* `PadicComplex.IsHodgeTateCocharacter.labeledHodgeTateSpace_le` and
  `PadicComplex.IsHodgeTateCocharacter.of_iSup_eq_top`: the Hodge–Tate cocharacter of a faithful
  representation computes the spaces `D_m(i)` of every other representation.
* `PadicComplex.isHodgeTateCocharacter_baseChangeCocharacter`: the Hodge–Tate cocharacter of the
  composite of the cyclotomic character with a cocharacter `l` is `l`.

## Implementation notes

The proof uses neither Sen's operator nor the Zariski closure of the image of `ρ`. Write an
eigenvector `y` of weight `m` as `∑ r, a r ⊗ v r`. Applying `(j g)⁻¹ ⊗ 1` to the eigenvector
equation gives `(1 ⊗ ρ g) y = χ(j g) ^ m • ∑ r, (j g)⁻¹ (a r) ⊗ v r`. So the matrix coefficients of
the `ℂ_p`-linear operators `1 ⊗ ρ g` at the vectors `y` are combinations of twisted Galois
translates of fixed elements of `ℂ_p`. By the Hodge–Tate cocharacter in coordinates
(`PadicComplex.aeval_C_mul_T_eq_zero_of_eventually_eval_twist_eq_zero`), a polynomial relation
between matrix coefficients which holds at `ρ g` for all `g` near `1` also holds after replacing the
coefficient of `y` by its value at the identity times `T ^ m`. Apply this to the equations of `G` in
`GLₙ`, in a basis of eigenvectors: the diagonal matrix `diag(T ^ m i)` satisfies them, so it is a
cocharacter of `G` (`Module.Basis.exists_forall_mem_cocharacterWeightSpace_iff`).

As the equation of an eigenvector is used on `ℂ_p ⊗[ℚ_p] V`, it does not matter whether the elements
of `R` have algebraic image in `ℂ_p`.

## References

* J.-P. Serre, *Groupes algébriques associés aux modules de Hodge–Tate*, Astérisque 65 (1979),
  §1.
* S. Sen, *Lie algebras of Galois groups arising from Hodge–Tate modules*, Ann. of Math. 97
  (1973), 160–170.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.4, for the Hodge–Tate cocharacter of a homomorphism to an `L`-group.
-/

public section

open Filter Topology TensorProduct Module TauCeti TauCeti.Comodule LaurentPolynomial

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-! ### Functions with a Hodge–Tate expansion -/

section Expansion

/-- A function `u` on `Γ` *has a Hodge–Tate expansion of weight `m` and value `z`* if there are
finite families `c`, `a` in `ℂ_p` with `z = ∑ r, c r * a r` and
`u g = ∑ r, c r * (χ(j g) ^ m * (j g)⁻¹ (a r))` for `g` near `1`. -/
private def HasExpansion (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℤ) (u : Γ → ℂ_[p])
    (z : ℂ_[p]) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (c a : κ → ℂ_[p]), z = ∑ r, c r * a r ∧
    ∀ᶠ g in comap j (𝓝 1), u g = ∑ r, c r * (twist m (j g).toRingEquiv * (j g)⁻¹ • a r)

private theorem HasExpansion.add {m : ℤ} {u u' : Γ → ℂ_[p]} {z z' : ℂ_[p]}
    (h : HasExpansion j m u z) (h' : HasExpansion j m u' z') :
    HasExpansion j m (fun g ↦ u g + u' g) (z + z') := by
  obtain ⟨κ, _, c, a, rfl, hu⟩ := h
  obtain ⟨κ', _, c', a', rfl, hu'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim a a', by simp, ?_⟩
  filter_upwards [hu, hu'] with g hg hg'
  simp [hg, hg']

private theorem HasExpansion.const_mul {m : ℤ} {u : Γ → ℂ_[p]} {z : ℂ_[p]} (b : ℂ_[p])
    (h : HasExpansion j m u z) : HasExpansion j m (fun g ↦ b * u g) (b * z) := by
  obtain ⟨κ, _, c, a, rfl, hu⟩ := h
  refine ⟨κ, inferInstance, fun r ↦ b * c r, a, by simp only [Finset.mul_sum, mul_assoc], ?_⟩
  filter_upwards [hu] with g hg
  simp only [hg, Finset.mul_sum, mul_assoc]

/-- A polynomial relation which holds near `1` between functions with Hodge–Tate expansions of
values `z t` and weights `m t` holds between the Laurent monomials `z t * T ^ m t`. -/
private theorem aeval_eq_zero_of_hasExpansion (hj : Set.range j ∈ 𝓝 1) {τ : Type*} {m : τ → ℤ}
    {u : τ → Γ → ℂ_[p]} {z : τ → ℂ_[p]} (hu : ∀ t, HasExpansion j (m t) (u t) (z t))
    {F : MvPolynomial τ ℂ_[p]}
    (hF : ∀ᶠ g in comap j (𝓝 1), MvPolynomial.eval (fun t ↦ u t g) F = 0) :
    MvPolynomial.aeval (fun t ↦ (C (z t) * T (m t) : ℂ_[p][T;T⁻¹])) F = 0 := by
  choose κ _ c a hz hu using hu
  -- Substitute the expansions into `F`: this gives a relation between twisted translates of `a`.
  let L : τ → MvPolynomial (Σ t, κ t) ℂ_[p] :=
    fun t ↦ ∑ r, MvPolynomial.C (c t r) * MvPolynomial.X ⟨t, r⟩
  -- Only finitely many expansions matter, so they hold on a common neighbourhood of `1`.
  have hvars : ∀ᶠ g in comap j (𝓝 1), ∀ t ∈ F.vars,
      u t g = ∑ r, c t r * (twist (m t) (j g).toRingEquiv * (j g)⁻¹ • a t r) :=
    (Filter.eventually_all_finset _).mpr fun t _ ↦ hu t
  have hrel : ∀ᶠ g in comap j (𝓝 1), MvPolynomial.eval
      (fun s : Σ t, κ t ↦ twist (-m s.1) (j g)⁻¹.toRingEquiv * (j g)⁻¹ • a s.1 s.2)
        (MvPolynomial.aeval L F) = 0 := by
    filter_upwards [hF, hvars] with g hg hgu
    refine Eq.trans ?_ hg
    rw [MvPolynomial.map_aeval, ← MvPolynomial.eval₂_id]
    refine MvPolynomial.eval₂Hom_congr' (RingHom.ext fun _ ↦ by simp) (fun t ht _ ↦ ?_) rfl
    simp [L, hgu t ht]
  have hrel' : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), MvPolynomial.eval
      (fun s : Σ t, κ t ↦ twist (-m s.1) σ.toRingEquiv * σ • a s.1 s.2)
        (MvPolynomial.aeval L F) = 0 := by
    have hinv : Tendsto (fun σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦ σ⁻¹) (𝓝 1) (𝓝 1) :=
      continuous_inv.tendsto' _ _ inv_one
    have hrel₁ := Filter.eventually_map (m := j) (P := fun σ ↦ MvPolynomial.eval
      (fun s : Σ t, κ t ↦ twist (-m s.1) σ⁻¹.toRingEquiv * σ⁻¹ • a s.1 s.2)
        (MvPolynomial.aeval L F) = 0) |>.mpr hrel
    rw [map_comap_of_mem hj] at hrel₁
    simpa only [inv_inv] using hinv.eventually hrel₁
  have h : MvPolynomial.aeval (fun s : Σ t, κ t ↦
      (C (a s.1 s.2) * T (m s.1) : ℂ_[p][T;T⁻¹])) (MvPolynomial.aeval L F) = 0 :=
    aeval_C_mul_T_eq_zero_of_eventually_eval_twist_eq_zero hrel'
  rw [MvPolynomial.comp_aeval_apply] at h
  convert h using 3
  funext t
  simp only [L, hz t, map_sum, map_mul, MvPolynomial.aeval_X, Finset.sum_mul, mul_assoc,
    MvPolynomial.aeval_C, LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- Applying a linear functional to the Galois translates `(σ ⊗ 1) y` of a fixed tensor `y` gives a
combination of Galois translates of fixed elements of `ℂ_p`. -/
private theorem exists_forall_apply_map_smul_eq {M : Type*} [AddCommMonoid M] [Module ℚ_[p] M]
    (f : ℂ_[p] ⊗[ℚ_[p]] M →ₗ[ℂ_[p]] ℂ_[p]) (y : ℂ_[p] ⊗[ℚ_[p]] M) :
    ∃ (κ : Type) (_ : Fintype κ) (c a : κ → ℂ_[p]), f y = ∑ r, c r * a r ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        f (TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] σ).toLinearMap .id y) =
          ∑ r, c r * σ • a r := by
  induction y using TensorProduct.inductionOn with
  | tmul b x =>
    have hf (b : ℂ_[p]) : f (b ⊗ₜ x) = f (1 ⊗ₜ x) * b := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact ⟨Unit, inferInstance, fun _ ↦ f (1 ⊗ₜ x), fun _ ↦ b, by simp [hf b], fun σ ↦ by
      simp [hf (σ • b)]⟩
  | add y y' hy hy' =>
    obtain ⟨κ, _, c, a, h, hσ⟩ := hy
    obtain ⟨κ', _, c', a', h', hσ'⟩ := hy'
    exact ⟨κ ⊕ κ', inferInstance, Sum.elim c c', Sum.elim a a', by simp [h, h'], fun σ ↦ by
      simp [hσ, hσ']⟩

/-- If `(j g ⊗ ρ g) y = χ(j g) ^ m • y` near `1`, the matrix coefficients `g ↦ f ((1 ⊗ ρ g) y)` have
Hodge–Tate expansions of weight `m`. -/
private theorem hasExpansion_of_mem_hodgeTateVectors {M : Type*} [AddCommMonoid M]
    [Module ℚ_[p] M] {ρ : Representation ℚ_[p] Γ M} {m : ℤ} {y : ℂ_[p] ⊗[ℚ_[p]] M}
    (hy : y ∈ hodgeTateVectors j ρ (-m)) (f : ℂ_[p] ⊗[ℚ_[p]] M →ₗ[ℂ_[p]] ℂ_[p]) :
    HasExpansion j m (fun g ↦ f ((ρ g).baseChange ℂ_[p] y)) (f y) := by
  obtain ⟨κ, _, c, a, h, hσ⟩ := exists_forall_apply_map_smul_eq f y
  refine ⟨κ, inferInstance, c, a, h, ?_⟩
  filter_upwards [mem_hodgeTateVectors.mp hy] with g hg
  -- `(j g)⁻¹ ⊗ 1` is a left inverse of `j g ⊗ 1`; apply it to the eigenvector equation for `y`.
  have hinv (z : ℂ_[p] ⊗[ℚ_[p]] M) :
      TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)⁻¹).toLinearMap .id
        (TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) z) =
        (ρ g).baseChange ℂ_[p] z := by
    induction z using TensorProduct.inductionOn with
    | tmul b x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hsmul (b : ℂ_[p]) (z : ℂ_[p] ⊗[ℚ_[p]] M) :
      TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)⁻¹).toLinearMap .id
        (b • z) = ((j g)⁻¹ • b) • TensorProduct.map
          (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)⁻¹).toLinearMap .id z := by
    induction z using TensorProduct.inductionOn with
    | tmul b' x => simp [TensorProduct.smul_tmul', algEquiv_smul_mul]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  rw [← hinv, hg, neg_neg, hsmul, smul_twist, map_smul, hσ, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ mul_left_comm _ _ _

end Expansion

/-! ### Labelled Hodge–Tate spaces -/

section Labeled

variable {R V : Type*} [CommSemiring R] [Algebra ℚ_[p] R] [Algebra R ℂ_[p]]
  [IsScalarTower ℚ_[p] R ℂ_[p]] [AddCommMonoid V] [Module R V] [Module ℚ_[p] V]
  [IsScalarTower ℚ_[p] R V]

variable (j) in
/-- The *labelled Hodge–Tate space of weight `m`* of a representation `ρ` on an `R`-module `V`, for
a `ℚ_p`-algebra `R` with a map to `ℂ_p`: the `ℂ_p`-span in `ℂ_p ⊗[R] V` of the projections of the
`y ∈ ℂ_p ⊗[ℚ_p] V` with `(j g ⊗ ρ g) y = χ(j g) ^ m • y` for `g` near `1`. These are the vectors in
`hodgeTateVectors` of index `-m`: the cyclotomic character has weight `1` here, and its line sits in
filtration degree `-1`. -/
noncomputable def labeledHodgeTateSpace (ρ : Representation R Γ V) (m : ℤ) :
    Submodule ℂ_[p] (ℂ_[p] ⊗[R] V) :=
  Submodule.span ℂ_[p] (mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V ''
    hodgeTateVectors j (ρ.restrictScalars ℚ_[p]) (-m))

variable {ρ : Representation R Γ V}

/-- The labelled Hodge–Tate space of weight `m` as the span of the projections of the Hodge–Tate
vectors of index `-m`. -/
theorem labeledHodgeTateSpace_def (m : ℤ) :
    labeledHodgeTateSpace j ρ m = Submodule.span ℂ_[p]
      (mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V ''
        hodgeTateVectors j (ρ.restrictScalars ℚ_[p]) (-m)) :=
  (rfl)

/-- The projection of a Hodge–Tate vector of index `-m` lies in the labelled Hodge–Tate space of
weight `m`. -/
theorem mapOfCompatibleSMul_mem_labeledHodgeTateSpace {m : ℤ} {y : ℂ_[p] ⊗[ℚ_[p]] V}
    (hy : y ∈ hodgeTateVectors j (ρ.restrictScalars ℚ_[p]) (-m)) :
    mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V y ∈ labeledHodgeTateSpace j ρ m := by
  rw [labeledHodgeTateSpace_def]
  exact Submodule.subset_span (Set.mem_image_of_mem _ hy)

/-- The matrix coefficients `g ↦ f ((1 ⊗ ρ g) v)` of a vector `v` of the labelled Hodge–Tate space
of weight `m` have Hodge–Tate expansions of weight `m`. -/
private theorem hasExpansion_of_mem_labeledHodgeTateSpace {m : ℤ} {v : ℂ_[p] ⊗[R] V}
    (hv : v ∈ labeledHodgeTateSpace j ρ m) (f : Module.Dual ℂ_[p] (ℂ_[p] ⊗[R] V)) :
    HasExpansion j m (fun g ↦ f ((ρ g).baseChange ℂ_[p] v)) (f v) := by
  rw [labeledHodgeTateSpace_def] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    -- The projection `ℂ_p ⊗[ℚ_p] V → ℂ_p ⊗[R] V` commutes with `1 ⊗ ρ g`.
    have hproj (g : Γ) (y : ℂ_[p] ⊗[ℚ_[p]] V) : (ρ g).baseChange ℂ_[p]
        (mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V y) = mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V
          ((ρ.restrictScalars ℚ_[p] g).baseChange ℂ_[p] y) := by
      induction y using TensorProduct.inductionOn with
      | tmul a v => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    simpa only [LinearMap.comp_apply, hproj] using
      hasExpansion_of_mem_hodgeTateVectors hy (f ∘ₗ mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V)
  | zero =>
    simp only [map_zero]
    exact ⟨Empty, inferInstance, nofun, nofun, by simp, by simp⟩
  | add v w _ _ hv hw => simpa only [map_add] using hv.add hw
  | smul b v _ hv => simpa only [map_smul, smul_eq_mul] using hv.const_mul b

/-- **The labelled Hodge–Tate spaces of different weights are independent.** -/
theorem iSupIndep_labeledHodgeTateSpace (hj : Set.range j ∈ 𝓝 1) :
    iSupIndep (labeledHodgeTateSpace j ρ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum m hm
  refine (Module.forall_dual_apply_eq_zero_iff ℂ_[p] _).mp fun f ↦ ?_
  -- The relation `∑ m, f ((1 ⊗ ρ g) (v m)) = 0` gives `∑ m, f (v m) * T ^ m = 0`.
  have h := aeval_eq_zero_of_hasExpansion hj (τ := s) (m := (↑))
    (fun t ↦ hasExpansion_of_mem_labeledHodgeTateSpace (hv t t.property) f)
    (F := ∑ t, MvPolynomial.X t) (Eventually.of_forall fun g ↦ by
      simp only [map_sum, MvPolynomial.eval_X]
      rw [Finset.sum_coe_sort s fun t ↦ f ((ρ g).baseChange ℂ_[p] (v t)), ← map_sum, ← map_sum,
        hsum, map_zero, map_zero])
  simp only [map_sum, MvPolynomial.aeval_X] at h
  rw [Finset.sum_coe_sort s fun t ↦ (C (f (v t)) * T t : ℂ_[p][T;T⁻¹])] at h
  -- Compare the coefficients of `T ^ m`.
  have hcoeff := congrArg (LaurentPolynomial.lcoeff ℂ_[p] m) h
  simpa [← single_eq_C_mul_T, Finsupp.single_apply, hm] using hcoeff

/-- **Labelled Hodge–Tate spaces from fewer eigenvectors.** Let `S m` be a set of vectors `y` with
`(j g ⊗ ρ g) y = χ(j g) ^ m • y` for `g` near `1`, for each `m`. If the projections of all these
vectors span `ℂ_p ⊗[R] V`, then the projections of `S m` span the labelled Hodge–Tate space of
weight `m`. One can take for `S m` the vectors which satisfy the equation for every `g`. -/
theorem span_image_eq_labeledHodgeTateSpace (hj : Set.range j ∈ 𝓝 1)
    {S : ℤ → Set (ℂ_[p] ⊗[ℚ_[p]] V)}
    (hS : ∀ m, S m ⊆ hodgeTateVectors j (ρ.restrictScalars ℚ_[p]) (-m))
    (hspan : ⨆ m, Submodule.span ℂ_[p] (mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V '' S m) = ⊤)
    (m : ℤ) :
    Submodule.span ℂ_[p] (mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V '' S m) =
      labeledHodgeTateSpace j ρ m :=
  congrFun (((iSupIndep_labeledHodgeTateSpace hj).le_iff_eq_of_iSup_eq_top hspan).mp fun m ↦ by
    rw [labeledHodgeTateSpace_def]
    exact Submodule.span_mono (Set.image_mono (hS m))) m

/-- If `ρ g v = χ(j g) ^ m • v` for `g` near `1`, then `1 ⊗ v` lies in the labelled Hodge–Tate space
of weight `m`. -/
theorem one_tmul_mem_labeledHodgeTateSpace {m : ℤ} {v : V}
    (hv : ∀ᶠ g in comap j (𝓝 1), ρ g v =
      (((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv ^ m : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
        v) :
    (1 : ℂ_[p]) ⊗ₜ[R] v ∈ labeledHodgeTateSpace j ρ m := by
  refine mapOfCompatibleSMul_mem_labeledHodgeTateSpace (y := 1 ⊗ₜ v) ?_
  rw [mem_hodgeTateVectors]
  filter_upwards [hv] with g hg
  rw [TensorProduct.map_tmul, Representation.restrictScalars_apply, hg, neg_neg, twist_def,
    algebraMap_smul, TensorProduct.tmul_smul]
  simp

/-- For `R = ℚ_p` the labelled Hodge–Tate space of weight `m` is the span of the Hodge–Tate vectors
of index `-m`. -/
@[simp]
theorem labeledHodgeTateSpace_padic {M : Type*} [AddCommMonoid M] [Module ℚ_[p] M]
    {ρ : Representation ℚ_[p] Γ M} (m : ℤ) :
    labeledHodgeTateSpace j ρ m =
      Submodule.span ℂ_[p] (hodgeTateVectors j ρ (-m) : Set (ℂ_[p] ⊗[ℚ_[p]] M)) := by
  have hid : ⇑(mapOfCompatibleSMul ℚ_[p] ℚ_[p] ℂ_[p] ℂ_[p] M) = id := by
    funext y
    induction y using TensorProduct.inductionOn with
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, hx, hy, id_eq]
  have hρ : ρ.restrictScalars ℚ_[p] = ρ := by ext; simp
  rw [labeledHodgeTateSpace_def, hid, hρ, Set.image_id]

end Labeled

/-! ### The Hodge–Tate cocharacter -/

section AffineGroup

variable {R H V W : Type*} [CommRing R] [Algebra ℚ_[p] R] [Algebra R ℂ_[p]]
  [IsScalarTower ℚ_[p] R ℂ_[p]] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Module ℚ_[p] W] [IsScalarTower ℚ_[p] R W] [Comodule R H W]
  {ρ : Representation R Γ V} {σ : Representation R Γ W} {n : ℕ}

-- The scalar extension `ℂ_p ⊗[R] V` of a representation of `G`, as a representation of the scalar
-- extension of `G`.
attribute [local instance] Comodule.baseChange

variable (j ρ) in
/-- Let `V` be a representation of the affine group `G` with coordinate ring `H` over `R`. A
cocharacter `μ` of `G` over `ℂ_p` *is the Hodge–Tate cocharacter* of a representation `ρ` of `Γ` on
`V`, at the given map `R → ℂ_p`, if for every `m` the vectors of `ℂ_p ⊗[R] V` on which `μ t` acts by
`t ^ m` form the labelled Hodge–Tate space of weight `m`. This is the span of the projections of the
`y ∈ ℂ_p ⊗[ℚ_p] V` with `(j g ⊗ ρ g) y = χ(j g) ^ m • y` for `g` near `1`: the cyclotomic character
has weight `1`, and weight `m` sits in filtration degree `-m`. -/
def IsHodgeTateCocharacter (μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]) : Prop :=
  ∀ m : ℤ, μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m = labeledHodgeTateSpace j ρ m

/-- `μ` is the Hodge–Tate cocharacter of `ρ` if and only if its weight spaces are the labelled
Hodge–Tate spaces of `ρ`. -/
theorem isHodgeTateCocharacter_iff {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} :
    IsHodgeTateCocharacter j ρ μ ↔
      ∀ m : ℤ, μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m = labeledHodgeTateSpace j ρ m :=
  Iff.rfl

/-- If `ρ` has a Hodge–Tate cocharacter, its labelled Hodge–Tate spaces span. -/
theorem IsHodgeTateCocharacter.iSup_labeledHodgeTateSpace_eq_top
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ) :
    ⨆ m, labeledHodgeTateSpace j ρ m = ⊤ := by
  simp only [← isHodgeTateCocharacter_iff.mp hμ]
  exact μ.iSup_cocharacterWeightSpace_eq_top _

variable (ρ) in
/-- A faithful representation whose labelled Hodge–Tate spaces span has a basis of vectors of these
spaces after extension of scalars to `ℂ_p`, and the coordinate morphism of this basis is
surjective. -/
private theorem exists_basis_mem_labeledHodgeTateSpace {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b))
    (hρ : ⨆ m, labeledHodgeTateSpace j ρ m = ⊤) :
    ∃ (e : Basis (Fin n) ℂ_[p] (ℂ_[p] ⊗[R] V)) (m : Fin n → ℤ),
      Function.Surjective (coordinateBialgHom (H := ℂ_[p] ⊗[R] H) e) ∧
        ∀ i, e i ∈ labeledHodgeTateSpace j ρ (m i) := by
  obtain ⟨e, he⟩ := (b.baseChange ℂ_[p]).exists_forall_mem_of_span_eq_top
    (s := ⋃ m, (labeledHodgeTateSpace j ρ m : Set (ℂ_[p] ⊗[R] V))) (by
      rw [Submodule.span_iUnion, ← hρ]
      simp)
  choose m hm using fun i ↦ Set.mem_iUnion.mp (he i)
  exact ⟨e, m, (coordinateBialgHom_surjective_iff_of_bases _ e).mp
    (coordinateBialgHom_baseChange_surjective hb), hm⟩

/-- **Uniqueness of the Hodge–Tate cocharacter** in a faithful representation. -/
theorem IsHodgeTateCocharacter.eq {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b))
    {μ μ' : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ)
    (hμ' : IsHodgeTateCocharacter j ρ μ') : μ = μ' := by
  obtain ⟨e, m, he, hem⟩ :=
    exists_basis_mem_labeledHodgeTateSpace ρ hb hμ.iSup_labeledHodgeTateSpace_eq_top
  exact e.eq_of_forall_mem_cocharacterWeightSpace he
    (fun i ↦ (isHodgeTateCocharacter_iff.mp hμ _).ge (hem i))
    fun i ↦ (isHodgeTateCocharacter_iff.mp hμ' _).ge (hem i)

omit [Algebra ℚ_[p] R] [IsScalarTower ℚ_[p] R ℂ_[p]] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] R V]
  [Module ℚ_[p] W] [IsScalarTower ℚ_[p] R W] in
/-- A point `x ∈ G(R)`, viewed in `G(ℂ_p)`, takes the value `f ((1 ⊗ x) v)` at the matrix
coefficient of `f` and `v`, simultaneously in two representations. -/
private theorem exists_algHom_apply_matrixCoefficient (x : WithConv (H →ₐ[R] R)) :
    ∃ X : ℂ_[p] ⊗[R] H →ₐ[ℂ_[p]] ℂ_[p],
      (∀ (f : Module.Dual ℂ_[p] (ℂ_[p] ⊗[R] V)) (v : ℂ_[p] ⊗[R] V),
        X (matrixCoefficient (C := ℂ_[p] ⊗[R] H) f v) =
          f ((basePointsRepresentation V x).baseChange ℂ_[p] v)) ∧
      ∀ (f : Module.Dual ℂ_[p] (ℂ_[p] ⊗[R] W)) (v : ℂ_[p] ⊗[R] W),
        X (matrixCoefficient (C := ℂ_[p] ⊗[R] H) f v) =
          f ((basePointsRepresentation W x).baseChange ℂ_[p] v) := by
  refine ⟨(AlgHom.baseChangePointsMulEquiv (K := ℂ_[p])
    (AlgHom.mapValue (Algebra.ofId R ℂ_[p]) x)).ofConv, fun f v ↦ ?_, fun f v ↦ ?_⟩ <;>
  rw [apply_matrixCoefficient, basePointsRepresentation_baseChangePointsMulEquiv,
    endOfPoint_mapValue_algebraOfId]

/-- In a basis `e` of vectors of the labelled Hodge–Tate spaces of weights `m i`, there is a
cocharacter of `G` for which each `e i` has weight `m i`. -/
private theorem exists_forall_mem_cocharacterWeightSpace (hj : Set.range j ∈ 𝓝 1)
    (hρ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R), ρ g = basePointsRepresentation V x)
    {e : Basis (Fin n) ℂ_[p] (ℂ_[p] ⊗[R] V)}
    (he : Function.Surjective (coordinateBialgHom (H := ℂ_[p] ⊗[R] H) e)) {m : Fin n → ℤ}
    (hem : ∀ i, e i ∈ labeledHodgeTateSpace j ρ (m i)) :
    ∃ μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹],
      ∀ i, e i ∈ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) (m i) := by
  rw [e.exists_forall_mem_cocharacterWeightSpace_iff he]
  intro F hF
  -- `F` vanishes at the matrices of `1 ⊗ ρ g` in the basis `e`, for `g` near `1`.
  have h := aeval_eq_zero_of_hasExpansion hj (τ := Fin n × Fin n) (m := fun q ↦ m q.2)
    (fun q ↦ hasExpansion_of_mem_labeledHodgeTateSpace (hem q.2) (e.coord q.1)) (F := F) ?_
  · convert h using 3
    funext q
    rw [e.coord_apply, e.repr_self_apply, Matrix.diagonal_apply]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  · filter_upwards [hρ] with g ⟨x, hx⟩
    obtain ⟨X, hX, -⟩ := exists_algHom_apply_matrixCoefficient (p := p) (V := V) (W := V) x
    have hXF := congrArg X hF
    rw [map_zero, MvPolynomial.comp_aeval_apply] at hXF
    simpa only [hx, ← hX, coefficientMatrix_apply, MvPolynomial.aeval_eq_eval] using hXF

omit [Algebra ℚ_[p] R] [IsScalarTower ℚ_[p] R ℂ_[p]] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] R V] in
/-- If each `e i` has weight `m i` for `μ`, then `μ` sends the entry `(i, k)` of the coefficient
matrix of `e` to the `i`-th coordinate of `e k` times `T ^ m k`. -/
private theorem map_aeval_coefficientMatrix {e : Basis (Fin n) ℂ_[p] (ℂ_[p] ⊗[R] V)}
    {m : Fin n → ℤ} {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]}
    (hμ : ∀ i, e i ∈ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) (m i))
    (G : MvPolynomial (Fin n × Fin n) ℂ_[p]) :
    μ (MvPolynomial.aeval (fun q ↦ coefficientMatrix (C := ℂ_[p] ⊗[R] H) e q.1 q.2) G) =
      MvPolynomial.aeval (fun q ↦
        (C (e.coord q.1 (e q.2)) * T (m q.2) : ℂ_[p][T;T⁻¹])) G := by
  rw [← BialgHom.coe_toAlgHom, MvPolynomial.comp_aeval_apply]
  congr 2
  funext q
  rw [BialgHom.coe_toAlgHom,
    (e.mem_cocharacterWeightSpace_iff_coefficientMatrix μ).mp (hμ q.2) q.1,
    e.coord_apply, e.repr_self_apply]
  split_ifs with h₁ h₂ h₂ <;> simp_all

/-- Let `e` be a basis of a faithful representation `V` consisting of vectors of the labelled
Hodge–Tate spaces of weights `m i`, and `μ` a cocharacter for which each `e i` has weight `m i`.
Then the vectors of the labelled Hodge–Tate space of weight `r` of any representation `W` have
weight `r` for `μ`. -/
private theorem labeledHodgeTateSpace_le_cocharacterWeightSpace (hj : Set.range j ∈ 𝓝 1)
    (hρσ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x ∧ σ g = basePointsRepresentation W x)
    {e : Basis (Fin n) ℂ_[p] (ℂ_[p] ⊗[R] V)}
    (he : Function.Surjective (coordinateBialgHom (H := ℂ_[p] ⊗[R] H) e)) {m : Fin n → ℤ}
    (hem : ∀ i, e i ∈ labeledHodgeTateSpace j ρ (m i))
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]}
    (hμ : ∀ i, e i ∈ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) (m i)) (r : ℤ) :
    labeledHodgeTateSpace j σ r ≤ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] W) r := by
  intro w hw
  rw [(Basis.ofVectorSpace ℂ_[p] _).mem_cocharacterWeightSpace_iff_matrixCoefficient]
  intro k
  rw [← Basis.coord_apply]
  set f := (Basis.ofVectorSpace ℂ_[p] (ℂ_[p] ⊗[R] W)).coord k
  -- Write the matrix coefficient `c` of `f` and `w` as a quotient `F / D` of polynomials in the
  -- entries of the coefficient matrix of `e`. Then `c * D = F` is a polynomial relation between
  -- matrix coefficients.
  obtain ⟨F, D, hD, hFD⟩ := e.exists_isUnit_mul_aeval_coefficientMatrix_eq he
    (matrixCoefficient (C := ℂ_[p] ⊗[R] H) f w)
  have h := aeval_eq_zero_of_hasExpansion hj (τ := Option (Fin n × Fin n))
    (m := fun t ↦ t.elim r fun q ↦ m q.2)
    (u := fun t g ↦ t.elim (f ((σ g).baseChange ℂ_[p] w))
      fun q ↦ e.coord q.1 ((ρ g).baseChange ℂ_[p] (e q.2)))
    (z := fun t ↦ t.elim (f w) fun q ↦ e.coord q.1 (e q.2))
    (by
      rintro (_ | q)
      · exact hasExpansion_of_mem_labeledHodgeTateSpace hw f
      · exact hasExpansion_of_mem_labeledHodgeTateSpace (hem q.2) (e.coord q.1))
    (F := MvPolynomial.X none * MvPolynomial.rename some D - MvPolynomial.rename some F) ?_
  · rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
      MvPolynomial.aeval_rename, sub_eq_zero] at h
    have hμFD := congrArg μ hFD
    rw [map_mul] at hμFD
    refine (hD.map μ).mul_right_cancel (hμFD.trans ?_)
    rw [map_aeval_coefficientMatrix hμ, map_aeval_coefficientMatrix hμ,
      LaurentPolynomial.smul_eq_C_mul]
    exact h.symm
  · filter_upwards [hρσ] with g ⟨x, hx, hx'⟩
    obtain ⟨X, hX, hX'⟩ := exists_algHom_apply_matrixCoefficient (p := p) (V := V) (W := W) x
    have hXF := congrArg X hFD
    rw [map_mul, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply, hX'] at hXF
    rw [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
      sub_eq_zero]
    simpa only [Function.comp_def, Option.elim, hx, hx', ← hX, coefficientMatrix_apply,
      MvPolynomial.aeval_eq_eval] using hXF

/-- **The Hodge–Tate cocharacter grades every representation.** Let `μ` be the Hodge–Tate
cocharacter of `ρ` on a faithful representation `V` of `G`. Let `W` be any representation of `G`, on
which `Γ` acts by `σ`, through the same points of `G` as on `V` near `1`. Then `μ` acts with weight
`m` on the labelled Hodge–Tate space of weight `m` of `σ`. -/
theorem IsHodgeTateCocharacter.labeledHodgeTateSpace_le {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b)) (hj : Set.range j ∈ 𝓝 1)
    (hρσ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x ∧ σ g = basePointsRepresentation W x)
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ) (m : ℤ) :
    labeledHodgeTateSpace j σ m ≤ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] W) m := by
  obtain ⟨e, w, he, hew⟩ :=
    exists_basis_mem_labeledHodgeTateSpace ρ hb hμ.iSup_labeledHodgeTateSpace_eq_top
  exact labeledHodgeTateSpace_le_cocharacterWeightSpace hj hρσ he hew
    (fun i ↦ (isHodgeTateCocharacter_iff.mp hμ _).ge (hew i)) m

/-- If the labelled Hodge–Tate spaces span, a cocharacter whose weight spaces contain them is the
Hodge–Tate cocharacter. -/
theorem isHodgeTateCocharacter_of_labeledHodgeTateSpace_le
    (hρ : ⨆ m, labeledHodgeTateSpace j ρ m = ⊤) {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]}
    (hμ : ∀ m, labeledHodgeTateSpace j ρ m ≤ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m) :
    IsHodgeTateCocharacter j ρ μ :=
  isHodgeTateCocharacter_iff.mpr fun m ↦ (congrFun (((iSupIndep.le_iff_eq_of_iSup_eq_top
    (μ.isInternal_cocharacterWeightSpace (ℂ_[p] ⊗[R] V)).submodule_iSupIndep hρ).mp hμ)) m).symm

/-- A cocharacter whose weight spaces are contained in the labelled Hodge–Tate spaces is the
Hodge–Tate cocharacter. -/
theorem isHodgeTateCocharacter_of_cocharacterWeightSpace_le (hj : Set.range j ∈ 𝓝 1)
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]}
    (hμ : ∀ m, μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m ≤ labeledHodgeTateSpace j ρ m) :
    IsHodgeTateCocharacter j ρ μ :=
  isHodgeTateCocharacter_iff.mpr <| congrFun <|
    ((iSupIndep_labeledHodgeTateSpace hj).le_iff_eq_of_iSup_eq_top
      (μ.iSup_cocharacterWeightSpace_eq_top _)).mp hμ

/-- **The Hodge–Tate cocharacter of `l ∘ χ` is `l`.** Let `l` be a cocharacter of `G` over `R`. If
`Γ` acts on `V` near `1` through the composite of the cyclotomic character `χ` with `l`, that is, by
`χ ^ m` on the space of weight `m` of `l`, then the scalar extension of `l` to `ℂ_p` is the
Hodge–Tate cocharacter. For `l = 1` this says that the Hodge–Tate cocharacter is trivial if `Γ` acts
trivially near `1`, as it does for a representation of a Galois group with finite image. -/
theorem isHodgeTateCocharacter_baseChangeCocharacter (hj : Set.range j ∈ 𝓝 1)
    (l : H →ₐc[R] R[T;T⁻¹])
    (hρ : ∀ m, ∀ v ∈ l.cocharacterWeightSpace V m, ∀ᶠ g in comap j (𝓝 1), ρ g v =
      (((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv ^ m : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
        v) :
    IsHodgeTateCocharacter j ρ (l.baseChangeCocharacter ℂ_[p]) := by
  refine isHodgeTateCocharacter_of_cocharacterWeightSpace_le hj fun m ↦ ?_
  rw [BialgHom.cocharacterWeightSpace_baseChange, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact one_tmul_mem_labeledHodgeTateSpace (hρ m v hv)

/-- **The Hodge–Tate cocharacter does not depend on the representation.** Let `μ` be the Hodge–Tate
cocharacter of `ρ` on a faithful representation `V` of `G`. Let `W` be any representation of `G`, on
which `Γ` acts by `σ`, through the same points of `G` as on `V` near `1`. If the labelled Hodge–Tate
spaces of `σ` span, then `μ` is also the Hodge–Tate cocharacter of `σ`. -/
theorem IsHodgeTateCocharacter.of_iSup_eq_top {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b)) (hj : Set.range j ∈ 𝓝 1)
    (hρσ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x ∧ σ g = basePointsRepresentation W x)
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ)
    (hσ : ⨆ m, labeledHodgeTateSpace j σ m = ⊤) : IsHodgeTateCocharacter j σ μ :=
  isHodgeTateCocharacter_of_labeledHodgeTateSpace_le hσ
    (hμ.labeledHodgeTateSpace_le hb hj hρσ)

/-- **Existence and uniqueness of the Hodge–Tate cocharacter.** Let `V` be a faithful representation
of an affine group `G` over `R`: the map `O(GLₙ) → H` given by a basis of `V` is surjective. Let `ρ`
be a representation of `Γ` on `V` such that `ρ g` is the action of a point of `G(R)` for `g` near
`1`, and suppose that the image of `j : Γ → Gal(PadicAlgCl p / ℚ_p)` is a neighbourhood of `1`. Then
there is a unique Hodge–Tate cocharacter of `ρ`, defined over `ℂ_p` and with values in `G`, if and
only if the labelled Hodge–Tate spaces of `ρ` span `ℂ_p ⊗[R] V`. -/
theorem existsUnique_isHodgeTateCocharacter_iff {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b)) (hj : Set.range j ∈ 𝓝 1)
    (hρ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x) :
    (∃! μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹], IsHodgeTateCocharacter j ρ μ) ↔
      ⨆ m, labeledHodgeTateSpace j ρ m = ⊤ := by
  refine ⟨fun ⟨μ, hμ, _⟩ ↦ hμ.iSup_labeledHodgeTateSpace_eq_top, fun hspan ↦ ?_⟩
  obtain ⟨e, m, he, hem⟩ := exists_basis_mem_labeledHodgeTateSpace ρ hb hspan
  obtain ⟨μ, hμ⟩ := exists_forall_mem_cocharacterWeightSpace hj hρ he hem
  have hHT : IsHodgeTateCocharacter j ρ μ :=
    isHodgeTateCocharacter_of_labeledHodgeTateSpace_le hspan
      (labeledHodgeTateSpace_le_cocharacterWeightSpace hj
        (hρ.mono fun _ ⟨x, hx⟩ ↦ ⟨x, hx, hx⟩) he hem hμ)
  exact ⟨μ, hHT, fun _ hμ' ↦ hμ'.eq hb hHT⟩

end AffineGroup

end PadicComplex

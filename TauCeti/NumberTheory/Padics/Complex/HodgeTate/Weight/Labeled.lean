/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Vector
public import TauCeti.RepresentationTheory.RestrictScalars

import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Cocharacter

/-!
# Labelled Hodge–Tate spaces

Let `R` be a `ℚ_p`-algebra with a map `i : R → ℂ_p`, let `Γ` be a monoid with a homomorphism
`j : Γ → G_{ℚ_p} = Gal(PadicAlgCl p / ℚ_p)`, let `χ` be the cyclotomic character, and let `ρ` be a
representation of `Γ` on an `R`-module `V`. For `m : ℤ` the *labelled Hodge–Tate space* `D_m(i)` is
the `ℂ_p`-span in `ℂ_p ⊗[R] V` of the projections of the vectors `y ∈ ℂ_p ⊗[ℚ_p] V` with
`(j g ⊗ ρ g) y = χ(j g) ^ m • y` for `g` near `1`. The label is the map `i`. The eigenvector
equation is imposed before the projection, since `j g ⊗ ρ g` need not descend to `ℂ_p ⊗[R] V`.

The cyclotomic character has weight `1` here. This is the opposite of the index of
`PadicComplex.hodgeTateVectors`: the space `D_m(i)` is spanned by the projections of the vectors in
`hodgeTateVectors j ρ (-m)`.

The matrix coefficients `g ↦ f ((1 ⊗ ρ g) v)` of a vector `v` of `D_m(i)` are, near `1`,
combinations of the twisted Galois translates `χ(j g) ^ m * (j g)⁻¹ (a r)` of fixed elements `a r`
of `ℂ_p`. We say that such a function *has a Hodge–Tate expansion of weight `m`*, with value `f v`.
If the image of `j` is a neighbourhood of `1`, a polynomial relation between such functions which
holds near `1` also holds between the Laurent monomials `f v * T ^ m`. This is the Hodge–Tate
cocharacter in coordinates (`PadicComplex.aeval_C_mul_T_eq_zero_of_eventually_eval_twist_eq_zero`),
and it shows that the spaces `D_m(i)` are independent.

## Main definitions

* `PadicComplex.HasHodgeTateExpansion j m u z`: the function `u` on `Γ` has a Hodge–Tate expansion
  of weight `m` and value `z`.
* `PadicComplex.labeledHodgeTateSpace j ρ m`: the space `D_m(i)`.

## Main results

* `PadicComplex.aeval_eq_zero_of_hasHodgeTateExpansion`: polynomial relations between functions with
  Hodge–Tate expansions hold between the corresponding Laurent monomials.
* `PadicComplex.mem_labeledHodgeTateSpace_iff` and `PadicComplex.labeledHodgeTateSpace_le_iff`: the
  elements of `D_m(i)`, and the subspaces containing it.
* `PadicComplex.hasHodgeTateExpansion_of_mem_labeledHodgeTateSpace`: the matrix coefficients of a
  vector of `D_m(i)` have Hodge–Tate expansions of weight `m`.
* `PadicComplex.iSupIndep_labeledHodgeTateSpace`: the spaces `D_m(i)` are independent.
* `PadicComplex.span_image_eq_labeledHodgeTateSpace`: the spaces `D_m(i)` can be computed from
  smaller sets of eigenvectors, as long as these span; for instance from the vectors for which the
  eigenvector equation holds for all `g`.

## References

* J.-P. Serre, *Groupes algébriques associés aux modules de Hodge–Tate*, Astérisque 65 (1979),
  §1.
* S. Sen, *Lie algebras of Galois groups arising from Hodge–Tate modules*, Ann. of Math. 97
  (1973), 160–170.
-/

public section

open Filter Topology TensorProduct Module TauCeti LaurentPolynomial

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-! ### Functions with a Hodge–Tate expansion -/

section Expansion

/-- A function `u` on `Γ` *has a Hodge–Tate expansion of weight `m` and value `z`* if there are
finite families `c`, `a` in `ℂ_p` with `z = ∑ r, c r * a r` and
`u g = ∑ r, c r * (χ(j g) ^ m * (j g)⁻¹ (a r))` for `g` near `1`. For `g = 1` the sum is `z`. -/
def HasHodgeTateExpansion (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (m : ℤ)
    (u : Γ → ℂ_[p]) (z : ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (c a : Fin k → ℂ_[p]), z = ∑ r, c r * a r ∧
    ∀ᶠ g in comap j (𝓝 1), u g = ∑ r, c r * (twist m (j g).toRingEquiv * (j g)⁻¹ • a r)

/-- The defining condition of a Hodge–Tate expansion of weight `m` and value `z`. -/
theorem hasHodgeTateExpansion_iff {m : ℤ} {u : Γ → ℂ_[p]} {z : ℂ_[p]} :
    HasHodgeTateExpansion j m u z ↔
      ∃ (k : ℕ) (c a : Fin k → ℂ_[p]), z = ∑ r, c r * a r ∧
        ∀ᶠ g in comap j (𝓝 1), u g = ∑ r, c r * (twist m (j g).toRingEquiv * (j g)⁻¹ • a r) :=
  Iff.rfl

variable (j) in
/-- The zero function has a Hodge–Tate expansion of every weight, with value `0`. -/
theorem hasHodgeTateExpansion_zero (m : ℤ) : HasHodgeTateExpansion j m (fun _ ↦ 0) 0 :=
  ⟨0, nofun, nofun, by simp, by simp⟩

/-- Functions with Hodge–Tate expansions of the same weight can be added. -/
theorem HasHodgeTateExpansion.add {m : ℤ} {u u' : Γ → ℂ_[p]} {z z' : ℂ_[p]}
    (h : HasHodgeTateExpansion j m u z) (h' : HasHodgeTateExpansion j m u' z') :
    HasHodgeTateExpansion j m (fun g ↦ u g + u' g) (z + z') := by
  obtain ⟨k, c, a, rfl, hu⟩ := h
  obtain ⟨k', c', a', rfl, hu'⟩ := h'
  refine ⟨k + k', Fin.append c c', Fin.append a a', by simp [Fin.sum_univ_add], ?_⟩
  filter_upwards [hu, hu'] with g hg hg'
  simp [hg, hg', Fin.sum_univ_add]

/-- Functions with a Hodge–Tate expansion can be multiplied by a constant. -/
theorem HasHodgeTateExpansion.const_mul {m : ℤ} {u : Γ → ℂ_[p]} {z : ℂ_[p]} (b : ℂ_[p])
    (h : HasHodgeTateExpansion j m u z) : HasHodgeTateExpansion j m (fun g ↦ b * u g) (b * z) := by
  obtain ⟨k, c, a, rfl, hu⟩ := h
  refine ⟨k, fun r ↦ b * c r, a, by simp only [Finset.mul_sum, mul_assoc], ?_⟩
  filter_upwards [hu] with g hg
  simp only [hg, Finset.mul_sum, mul_assoc]

/-- A polynomial relation which holds near `1` between functions with Hodge–Tate expansions of
values `z t` and weights `m t` holds between the Laurent monomials `z t * T ^ m t`. -/
theorem aeval_eq_zero_of_hasHodgeTateExpansion (hj : Set.range j ∈ 𝓝 1) {τ : Type*} {m : τ → ℤ}
    {u : τ → Γ → ℂ_[p]} {z : τ → ℂ_[p]} (hu : ∀ t, HasHodgeTateExpansion j (m t) (u t) (z t))
    {F : MvPolynomial τ ℂ_[p]}
    (hF : ∀ᶠ g in comap j (𝓝 1), MvPolynomial.eval (fun t ↦ u t g) F = 0) :
    MvPolynomial.aeval (fun t ↦ (C (z t) * T (m t) : ℂ_[p][T;T⁻¹])) F = 0 := by
  choose k c a hz hu using hu
  -- Substitute the expansions into `F`: this gives a relation between twisted translates of `a`.
  let L : τ → MvPolynomial (Σ t, Fin (k t)) ℂ_[p] :=
    fun t ↦ ∑ r, MvPolynomial.C (c t r) * MvPolynomial.X ⟨t, r⟩
  -- Only finitely many expansions matter, so they hold on a common neighbourhood of `1`.
  have hvars : ∀ᶠ g in comap j (𝓝 1), ∀ t ∈ F.vars,
      u t g = ∑ r, c t r * (twist (m t) (j g).toRingEquiv * (j g)⁻¹ • a t r) :=
    (Filter.eventually_all_finset _).mpr fun t _ ↦ hu t
  have hrel : ∀ᶠ g in comap j (𝓝 1), MvPolynomial.eval
      (fun s : Σ t, Fin (k t) ↦ twist (-m s.1) (j g)⁻¹.toRingEquiv * (j g)⁻¹ • a s.1 s.2)
        (MvPolynomial.aeval L F) = 0 := by
    filter_upwards [hF, hvars] with g hg hgu
    refine Eq.trans ?_ hg
    rw [MvPolynomial.map_aeval, ← MvPolynomial.eval₂_id]
    refine MvPolynomial.eval₂Hom_congr' (RingHom.ext fun _ ↦ by simp) (fun t ht _ ↦ ?_) rfl
    simp [L, hgu t ht]
  have hrel' : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), MvPolynomial.eval
      (fun s : Σ t, Fin (k t) ↦ twist (-m s.1) σ.toRingEquiv * σ • a s.1 s.2)
        (MvPolynomial.aeval L F) = 0 := by
    have hinv : Tendsto (fun σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦ σ⁻¹) (𝓝 1) (𝓝 1) :=
      continuous_inv.tendsto' _ _ inv_one
    have hrel₁ := Filter.eventually_map (m := j) (P := fun σ ↦ MvPolynomial.eval
      (fun s : Σ t, Fin (k t) ↦ twist (-m s.1) σ⁻¹.toRingEquiv * σ⁻¹ • a s.1 s.2)
        (MvPolynomial.aeval L F) = 0) |>.mpr hrel
    rw [map_comap_of_mem hj] at hrel₁
    simpa only [inv_inv] using hinv.eventually hrel₁
  have h : MvPolynomial.aeval (fun s : Σ t, Fin (k t) ↦
      (C (a s.1 s.2) * T (m s.1) : ℂ_[p][T;T⁻¹])) (MvPolynomial.aeval L F) = 0 :=
    aeval_C_mul_T_eq_zero_of_eventually_eval_twist_eq_zero hrel'
  rw [MvPolynomial.comp_aeval_apply] at h
  convert h using 3
  funext t
  simp only [L, hz t, map_sum, map_mul, MvPolynomial.aeval_X, Finset.sum_mul, mul_assoc,
    MvPolynomial.aeval_C, LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- If `(j g ⊗ ρ g) y = χ(j g) ^ m • y` near `1`, the matrix coefficients `g ↦ f ((1 ⊗ ρ g) y)` have
Hodge–Tate expansions of weight `m`. -/
theorem hasHodgeTateExpansion_of_mem_hodgeTateVectors {M : Type*} [AddCommMonoid M]
    [Module ℚ_[p] M] {ρ : Representation ℚ_[p] Γ M} {m : ℤ} {y : ℂ_[p] ⊗[ℚ_[p]] M}
    (hy : y ∈ hodgeTateVectors j ρ (-m)) (f : Module.Dual ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] M)) :
    HasHodgeTateExpansion j m (fun g ↦ f ((ρ g).baseChange ℂ_[p] y)) (f y) := by
  obtain ⟨k, a, c, hσ⟩ := f.exists_forall_apply_rTensor_eq_sum y
  refine ⟨k, c, a, by simpa [mul_comm] using hσ .id, ?_⟩
  filter_upwards [mem_hodgeTateVectors.mp hy] with g hg
  set τ := MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)⁻¹
  -- `(j g)⁻¹ ⊗ 1` is a left inverse of `j g ⊗ 1`; apply it to the eigenvector equation for `y`.
  have hinv : (ρ g).baseChange ℂ_[p] y = τ.toLinearMap.rTensor M (TensorProduct.map
      (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) y) := by
    rw [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.id_comp,
      LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_def]
    congr 2
    ext b
    simp [τ]
  -- `(j g)⁻¹ ⊗ 1` is semilinear over `ℂ_p` along `(j g)⁻¹`.
  have hsmul (b : ℂ_[p]) (z : ℂ_[p] ⊗[ℚ_[p]] M) :
      τ.toLinearMap.rTensor M (b • z) = ((j g)⁻¹ • b) • τ.toLinearMap.rTensor M z := by
    have h := LinearMap.coe_baseChangeₛₗ_id (M := M) (τ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p])
    exact (congrFun h _).symm.trans ((map_smulₛₗ _ b z).trans (congrArg _ (congrFun h z)))
  rw [hinv, hg, neg_neg, hsmul, smul_twist, map_smul, hσ, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [τ, AlgEquiv.toLinearMap_apply, MulSemiringAction.toAlgEquiv_apply, smul_eq_mul]
  ring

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

/-- The labelled Hodge–Tate space of weight `m` is contained in a subspace if and only if the
projections of the Hodge–Tate vectors of index `-m` are. -/
theorem labeledHodgeTateSpace_le_iff {m : ℤ} {P : Submodule ℂ_[p] (ℂ_[p] ⊗[R] V)} :
    labeledHodgeTateSpace j ρ m ≤ P ↔
      ∀ y ∈ hodgeTateVectors j (ρ.restrictScalars ℚ_[p]) (-m),
        mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V y ∈ P := by
  simp only [labeledHodgeTateSpace_def, Submodule.span_le, Set.subset_def, Set.forall_mem_image,
    SetLike.mem_coe]

/-- The vectors of the labelled Hodge–Tate space of weight `m` are the finite `ℂ_p`-linear
combinations of projections of Hodge–Tate vectors of index `-m`. -/
theorem mem_labeledHodgeTateSpace_iff {m : ℤ} {v : ℂ_[p] ⊗[R] V} :
    v ∈ labeledHodgeTateSpace j ρ m ↔
      ∃ (k : ℕ) (c : Fin k → ℂ_[p]) (y : Fin k → ℂ_[p] ⊗[ℚ_[p]] V),
        (∀ r, y r ∈ hodgeTateVectors j (ρ.restrictScalars ℚ_[p]) (-m)) ∧
          ∑ r, c r • mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V (y r) = v := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rw [labeledHodgeTateSpace_def, Submodule.mem_span_set'] at hv
    obtain ⟨k, c, w, rfl⟩ := hv
    choose y hy hyw using fun r ↦ (w r).property
    exact ⟨k, c, y, hy, by simp only [hyw]⟩
  · rintro ⟨k, c, y, hy, rfl⟩
    exact sum_mem fun r _ ↦ Submodule.smul_mem _ _
      (mapOfCompatibleSMul_mem_labeledHodgeTateSpace (hy r))

/-- The matrix coefficients `g ↦ f ((1 ⊗ ρ g) v)` of a vector `v` of the labelled Hodge–Tate space
of weight `m` have Hodge–Tate expansions of weight `m`. -/
theorem hasHodgeTateExpansion_of_mem_labeledHodgeTateSpace {m : ℤ} {v : ℂ_[p] ⊗[R] V}
    (hv : v ∈ labeledHodgeTateSpace j ρ m) (f : Module.Dual ℂ_[p] (ℂ_[p] ⊗[R] V)) :
    HasHodgeTateExpansion j m (fun g ↦ f ((ρ g).baseChange ℂ_[p] v)) (f v) := by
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
      hasHodgeTateExpansion_of_mem_hodgeTateVectors hy
        (f ∘ₗ mapOfCompatibleSMul R ℚ_[p] ℂ_[p] ℂ_[p] V)
  | zero =>
    simpa only [map_zero] using hasHodgeTateExpansion_zero j m
  | add v w _ _ hv hw => simpa only [map_add] using hv.add hw
  | smul b v _ hv => simpa only [map_smul, smul_eq_mul] using hv.const_mul b

/-- **The labelled Hodge–Tate spaces of different weights are independent.** -/
theorem iSupIndep_labeledHodgeTateSpace (hj : Set.range j ∈ 𝓝 1) :
    iSupIndep (labeledHodgeTateSpace j ρ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum m hm
  refine (Module.forall_dual_apply_eq_zero_iff ℂ_[p] _).mp fun f ↦ ?_
  -- The relation `∑ m, f ((1 ⊗ ρ g) (v m)) = 0` gives `∑ m, f (v m) * T ^ m = 0`.
  have h := aeval_eq_zero_of_hasHodgeTateExpansion hj (τ := s) (m := (↑))
    (fun t ↦ hasHodgeTateExpansion_of_mem_labeledHodgeTateSpace (hv t t.property) f)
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

end PadicComplex

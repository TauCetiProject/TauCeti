/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Relative

import all TauCeti.AlgebraicTopology.AlexanderSpanier.Basic
import all TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy
import all TauCeti.AlgebraicTopology.AlexanderSpanier.Relative
import TauCeti.Data.Fin.Rev

/-!
# The order-reversing operator on Alexander–Spanier cochains

Let `X` be a topological space and `M` a module over a ring `R`. The **order-reversing operator**
`ρ` (`TauCeti.AlexanderSpanier.reverse`) reads every Alexander–Spanier cochain backwards: for a
function `φ : X^{n+1} → M`,

`(ρ φ)(x₀, …, xₙ) = (-1) ^ (n (n + 1) / 2) φ(xₙ, …, x₀)`

(`TauCeti.AlexanderSpanier.reverse_f_cochainClass`). The sign, written `(-1) ^ (n + 1).choose 2`,
is the sign of the permutation reversing `n + 1` vertices; with it `ρ` commutes with the
coboundary, so it is a cochain map. It is an involution
(`TauCeti.AlexanderSpanier.reverse_comp_reverse`) and natural under continuous maps
(`TauCeti.AlexanderSpanier.cochainComplexMap_comp_reverse`).

The operator `ρ` is homotopic to the identity (`TauCeti.AlexanderSpanier.reverseHomotopy`), so it
induces the identity on Alexander–Spanier cohomology
(`TauCeti.AlexanderSpanier.homologyMap_reverse`): the class of a cocycle and the class of its
reversal agree. The homotopy `H` is an explicit operator on functions on tuples, built by the cone
construction at the first vertex. For `φ` on `(n + 3)`-tuples and `y = (y₀, …, y_{n+1})`, write
`φ_y(z) = φ(y₀, z)` for the cone of `φ` at `y₀`; then `H₀ = 0` and

`(H_{n+1} φ)(y) = (ρ φ_y)(y) - φ_y(y) - (δ (H_n φ_y))(y)`.

Every tuple at which `H φ` evaluates `φ` has its entries among those of `y`, so `H` preserves
locally zero functions and descends to cochains. By the cone identity
`(δ φ)(x, z) = φ(z) - (δ φ_x)(z)`
(`TauCeti.AlexanderSpanier.sum_neg_one_pow_smul_cons_comp_succAbove`) and induction on the
degree, `δ H + H δ = ρ - 1` on functions. This is the dual of the acyclic models argument for the
chain complex of tuples, with the first vertex of each tuple as the cone point.

The operator `ρ` and the homotopy `H` commute with pullback along continuous maps
(`TauCeti.AlexanderSpanier.reverseHomotopy_hom_comp_cochainComplexMap_f`), in particular with
restriction to a subspace `A`. So they preserve the relative cochains of `(X, A)`, and `ρ` induces
the identity on relative cohomology too (`TauCeti.AlexanderSpanier.relativeReverse`,
`TauCeti.AlexanderSpanier.relativeReverseHomotopy`).

Reversing the vertices exchanges the front and back faces used by the cup product, which is how
`ρ` makes the cup product graded commutative on cohomology
(`TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Commutativity`).

The operator, its sign and its interaction with the cup product follow the Čech version
`TauCeti.CategoryTheory.cechReverse`. The homotopy is different: there it comes from the
alternating Čech complex, here from the cone construction above, which needs no ordering of `X`.
The identity `δ δ = 0` on functions on tuples is read off from the complex of
`TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy`.

## Main definitions

* `TauCeti.AlexanderSpanier.reverse R X M`: the order-reversing cochain map of `C^*(X; M)`.
* `TauCeti.AlexanderSpanier.reverseHomotopy R X M`: a homotopy from `reverse R X M` to the
  identity.
* `TauCeti.AlexanderSpanier.relativeReverse R M A`,
  `TauCeti.AlexanderSpanier.relativeReverseHomotopy R M A`: the same for the relative cochains of a
  pair `(X, A)`.

## Main results

* `TauCeti.AlexanderSpanier.reverse_f_cochainClass`: the reversal of the class of a function.
* `TauCeti.AlexanderSpanier.reverse_comp_reverse`: `ρ` is an involution.
* `TauCeti.AlexanderSpanier.cochainComplexMap_comp_reverse`: naturality of `ρ`.
* `TauCeti.AlexanderSpanier.homologyMap_reverse`: `ρ` induces the identity on cohomology.
* `TauCeti.AlexanderSpanier.homologyπ_cyclesMap_reverse`: a cocycle and its reversal have the same
  class.
* `TauCeti.AlexanderSpanier.reverseHomotopy_hom_comp_cochainComplexMap_f`: naturality of the
  homotopy.
* `TauCeti.AlexanderSpanier.homologyMap_relativeReverse`,
  `TauCeti.AlexanderSpanier.homologyπ_cyclesMap_relativeReverse`: the relative versions.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4 and 6.5.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 3.11, for the
  order-reversing operator on singular chains and its homotopy to the identity.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex AlgebraicTopology

universe w u v

namespace TauCeti.AlexanderSpanier

/-! ### Operators on functions on tuples -/

section Fun

variable {X : Type u} {M : Type v} [AddCommGroup M]

/-- The alternating face sum of a function on `(n + 1)`-tuples:
`(δ φ)(y₀, …, y_{n+1}) = ∑ᵢ (-1)ⁱ φ(y₀, …, yᵢ₋₁, yᵢ₊₁, …, y_{n+1})`. -/
private def cob {n : ℕ} (φ : (Fin (n + 1) → X) → M) (y : Fin (n + 2) → X) : M :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ (y ∘ Fin.succAbove i)

/-- The reversal of a function on `(n + 1)`-tuples:
`(ρ φ)(y₀, …, yₙ) = (-1) ^ (n (n + 1) / 2) φ(yₙ, …, y₀)`. -/
private def revFun {n : ℕ} (φ : (Fin (n + 1) → X) → M) (y : Fin (n + 1) → X) : M :=
  (-1 : ℤ) ^ (n + 1).choose 2 • φ (y ∘ Fin.rev)

/-- The homotopy from the reversal to the identity, on functions on tuples: `H₀ = 0` and
`(H_{n+1} φ)(y) = (ρ φ_y)(y) - φ_y(y) - (δ (H_n φ_y))(y)`, for the cone `φ_y(z) = φ(y₀, z)` of `φ`
at the first entry of `y`. -/
private def htpy : (n : ℕ) → ((Fin (n + 2) → X) → M) → (Fin (n + 1) → X) → M
  | 0, _ => 0
  | n + 1, φ => fun y ↦
      revFun (fun z ↦ φ (Fin.cons (y 0) z)) y - φ (Fin.cons (y 0) y) -
        cob (htpy n fun z ↦ φ (Fin.cons (y 0) z)) y

private lemma htpy_zero (φ : (Fin 2 → X) → M) : htpy 0 φ = 0 :=
  rfl

private lemma htpy_succ_apply {n : ℕ} (φ : (Fin (n + 3) → X) → M) (y : Fin (n + 2) → X) :
    htpy (n + 1) φ y = revFun (fun z ↦ φ (Fin.cons (y 0) z)) y - φ (Fin.cons (y 0) y) -
      cob (htpy n fun z ↦ φ (Fin.cons (y 0) z)) y :=
  rfl

private lemma cob_add {n : ℕ} (φ ψ : (Fin (n + 1) → X) → M) : cob (φ + ψ) = cob φ + cob ψ := by
  funext y
  simp [cob, Finset.sum_add_distrib]

private lemma cob_sub {n : ℕ} (φ ψ : (Fin (n + 1) → X) → M) : cob (φ - ψ) = cob φ - cob ψ := by
  funext y
  simp [cob, Finset.sum_sub_distrib, smul_sub]

private lemma cob_smul {R : Type w} [Ring R] [Module R M] {n : ℕ} (c : R)
    (φ : (Fin (n + 1) → X) → M) : cob (c • φ) = c • cob φ := by
  funext y
  simp [cob, Finset.smul_sum, smul_comm c]

private lemma revFun_add {n : ℕ} (φ ψ : (Fin (n + 1) → X) → M) :
    revFun (φ + ψ) = revFun φ + revFun ψ := by
  funext y
  simp [revFun]

private lemma revFun_sub {n : ℕ} (φ ψ : (Fin (n + 1) → X) → M) :
    revFun (φ - ψ) = revFun φ - revFun ψ := by
  funext y
  simp [revFun, smul_sub]

private lemma revFun_smul {R : Type w} [Ring R] [Module R M] {n : ℕ} (c : R)
    (φ : (Fin (n + 1) → X) → M) : revFun (c • φ) = c • revFun φ := by
  funext y
  simp [revFun, smul_comm c]

/-- On one-element tuples the reversal is the identity. -/
private lemma revFun_zero (φ : (Fin 1 → X) → M) : revFun φ = φ := by
  funext y
  simp [revFun, show y ∘ Fin.rev = y from
    funext fun i ↦ congrArg y (Fin.ext (by rw [Fin.val_rev]; omega))]

private lemma htpy_add : ∀ (n : ℕ) (φ ψ : (Fin (n + 2) → X) → M),
    htpy n (φ + ψ) = htpy n φ + htpy n ψ
  | 0, _, _ => (add_zero 0).symm
  | n + 1, φ, ψ => by
    funext y
    have h : (fun z ↦ (φ + ψ) (Fin.cons (y 0) z)) =
        (fun z ↦ φ (Fin.cons (y 0) z)) + fun z ↦ ψ (Fin.cons (y 0) z) :=
      rfl
    rw [Pi.add_apply, htpy_succ_apply, htpy_succ_apply, htpy_succ_apply, h, htpy_add n,
      revFun_add, cob_add]
    simp only [Pi.add_apply]
    abel

private lemma htpy_sub (n : ℕ) (φ ψ : (Fin (n + 2) → X) → M) :
    htpy n (φ - ψ) = htpy n φ - htpy n ψ :=
  eq_sub_of_add_eq (by rw [← htpy_add, sub_add_cancel])

private lemma htpy_smul {R : Type w} [Ring R] [Module R M] (c : R) :
    ∀ (n : ℕ) (φ : (Fin (n + 2) → X) → M), htpy n (c • φ) = c • htpy n φ
  | 0, _ => (smul_zero c).symm
  | n + 1, φ => by
    funext y
    have h : (fun z ↦ (c • φ) (Fin.cons (y 0) z)) = c • fun z ↦ φ (Fin.cons (y 0) z) :=
      rfl
    rw [Pi.smul_apply, htpy_succ_apply, htpy_succ_apply, h, htpy_smul c n, revFun_smul,
      cob_smul]
    simp only [Pi.smul_apply, smul_sub]

/-- The alternating face sum squares to zero on functions on tuples: this is `d ∘ d = 0` for the
complex of all functions on tuples (`tupleFunctions` of
`TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy`), before passing to the quotient by the
locally zero functions. -/
private lemma cob_cob {n : ℕ} (φ : (Fin (n + 1) → X) → M) : cob (cob φ) = 0 := by
  have h := congrArg (fun f ↦ f.unop.hom φ)
    (((alternatingFaceMapComplex _).obj (tupleFunctions ℤ M X)).d_comp_d (n + 2) (n + 1) n)
  simp only [unop_comp, ModuleCat.hom_comp, unop_zero, ModuleCat.hom_zero, unop_hom_d] at h
  exact (coboundary_apply (n + 1) (cob φ)).symm.trans
    ((congrArg _ (coboundary_apply n φ).symm).trans h)

/-- The reversal commutes with the alternating face sum. -/
private lemma cob_revFun {n : ℕ} (φ : (Fin (n + 1) → X) → M) : cob (revFun φ) = revFun (cob φ) := by
  funext y
  simp only [cob, revFun, Finset.smul_sum, smul_smul]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hσ : (y ∘ j.rev.succAbove) ∘ Fin.rev = (y ∘ Fin.rev) ∘ j.succAbove :=
    funext fun x ↦ congrArg y (Fin.rev_succAbove j x).symm
  rw [Fin.revPerm_apply, hσ, Fin.neg_one_pow_val_rev_mul]

/-- One step of the homotopy identity: if `δ (H_n (δ φ')) = ρ (δ φ') - δ φ'` for all `φ'` of
degree `n`, then `δ H + H δ = ρ - 1` on functions of degree `n + 1`. The cone identity rewrites
`H_{n+1} (δ φ)` at `y` in terms of `φ` and of `δ φ'` for the cone `φ'` of `φ` at `y₀`. -/
private lemma cob_htpy_add_htpy_cob_of_forall {n : ℕ}
    (hkey : ∀ φ' : (Fin (n + 1) → X) → M, cob (htpy n (cob φ')) = revFun (cob φ') - cob φ')
    (φ : (Fin (n + 2) → X) → M) : cob (htpy n φ) + htpy (n + 1) (cob φ) = revFun φ - φ := by
  funext y
  have hcone (z : Fin (n + 2) → X) :
      cob φ (Fin.cons (y 0) z) = φ z - cob (fun w ↦ φ (Fin.cons (y 0) w)) z :=
    sum_neg_one_pow_smul_cons_comp_succAbove φ (y 0) z
  have hφ : (fun z ↦ cob φ (Fin.cons (y 0) z)) = φ - cob fun w ↦ φ (Fin.cons (y 0) w) :=
    funext hcone
  have hk := congrFun (hkey fun w ↦ φ (Fin.cons (y 0) w)) y
  rw [Pi.add_apply, htpy_succ_apply, hcone y, hφ, revFun_sub, htpy_sub, cob_sub]
  simp only [Pi.sub_apply] at hk ⊢
  rw [hk]
  abel

/-- **The homotopy identity on functions.** `δ H + H δ = ρ - 1` on functions on tuples, in every
positive degree. -/
private lemma cob_htpy_add_htpy_cob : ∀ (n : ℕ) (φ : (Fin (n + 2) → X) → M),
    cob (htpy n φ) + htpy (n + 1) (cob φ) = revFun φ - φ
  | 0, φ => cob_htpy_add_htpy_cob_of_forall (fun φ' ↦ by
      -- In degree `0`, `H₀ = 0` and `ρ` is the identity.
      rw [htpy_zero, ← cob_revFun, revFun_zero, sub_self]
      funext y
      simp [cob]) φ
  | n + 1, φ => cob_htpy_add_htpy_cob_of_forall (fun φ' ↦ by
      -- In degree `n + 1`, apply `δ` to the identity in degree `n` and use `δ δ = 0`.
      have h := cob_htpy_add_htpy_cob n φ'
      rw [← eq_sub_iff_add_eq'] at h
      rw [h, cob_sub, cob_sub, cob_cob, sub_zero, cob_revFun]) φ

/-- In degree `0`, `H δ = ρ - 1 = 0`. -/
private lemma htpy_zero_cob (φ : (Fin 1 → X) → M) : htpy 0 (cob φ) = revFun φ - φ := by
  rw [htpy_zero, revFun_zero, sub_self]

/-- If `φ` vanishes on all tuples of points of `U`, then so does `H φ`: every tuple at which
`H φ` evaluates `φ` has its entries among those of its argument. -/
private lemma htpy_eq_zero {U : Set X} :
    ∀ (n : ℕ) {φ : (Fin (n + 2) → X) → M}, (∀ z, (∀ i, z i ∈ U) → φ z = 0) →
      ∀ y : Fin (n + 1) → X, (∀ i, y i ∈ U) → htpy n φ y = 0
  | 0, _, _, _, _ => rfl
  | n + 1, φ, hφ, y, hy => by
    have hcons {z : Fin (n + 2) → X} (hz : ∀ i, z i ∈ U) :
        ∀ i, (Fin.cons (y 0) z : _ → X) i ∈ U :=
      Fin.cases (hy 0) hz
    have hφ' : ∀ z : Fin (n + 2) → X, (∀ i, z i ∈ U) → φ (Fin.cons (y 0) z) = 0 :=
      fun z hz ↦ hφ _ (hcons hz)
    rw [htpy_succ_apply, revFun, hφ' (y ∘ Fin.rev) fun i ↦ hy _, hφ' y hy, smul_zero, sub_zero,
      zero_sub, neg_eq_zero, cob]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [htpy_eq_zero n hφ' (y ∘ i.succAbove) fun j ↦ hy _, smul_zero]

private lemma isLocallyZero_revFun [TopologicalSpace X] {n : ℕ} {φ : (Fin (n + 1) → X) → M}
    (hφ : IsLocallyZero φ) : IsLocallyZero (revFun φ) := fun x ↦ by
  obtain ⟨U, hU, hφU⟩ := hφ x
  exact ⟨U, hU, fun y hy ↦ by rw [revFun, hφU (y ∘ Fin.rev) fun i ↦ hy _, smul_zero]⟩

private lemma isLocallyZero_htpy [TopologicalSpace X] {n : ℕ} {φ : (Fin (n + 2) → X) → M}
    (hφ : IsLocallyZero φ) : IsLocallyZero (htpy n φ) := fun x ↦ by
  obtain ⟨U, hU, hφU⟩ := hφ x
  exact ⟨U, hU, htpy_eq_zero n hφU⟩

/-- Pulling back along a map of spaces commutes with the homotopy operator `H`. -/
private lemma htpy_comp {Y : Type*} (f : Y → X) :
    ∀ (n : ℕ) (φ : (Fin (n + 2) → X) → M) (y : Fin (n + 1) → Y),
      htpy n (fun z ↦ φ (f ∘ z)) y = htpy n φ (f ∘ y)
  | 0, _, _ => rfl
  | n + 1, φ, y => by
    have h : (fun z ↦ φ (f ∘ (Fin.cons (y 0) z : Fin (n + 3) → Y))) =
        fun z ↦ (fun w ↦ φ (Fin.cons (f (y 0)) w)) (f ∘ z) :=
      funext fun z ↦ by rw [Fin.comp_cons]
    simp only [htpy_succ_apply, Function.comp_apply]
    rw [h]
    simp only [revFun, cob, Fin.comp_cons]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg _ (htpy_comp f n (fun w ↦ φ (Fin.cons (f (y 0)) w)) _)

end Fun

/-! ### The order-reversing cochain map -/

section Reverse

variable (R : Type w) [Ring R] (X : Type u) [TopologicalSpace X] (M : Type v) [AddCommGroup M]
  [Module R M]

/-- The reversal `φ ↦ (-1) ^ (n (n + 1) / 2) φ ∘ rev` as a linear map of functions on
`(n + 1)`-tuples. -/
private def revLinearMap (n : ℕ) : ((Fin (n + 1) → X) → M) →ₗ[R] (Fin (n + 1) → X) → M :=
  (-1 : ℤ) ^ (n + 1).choose 2 • LinearMap.funLeft R M fun y ↦ y ∘ Fin.rev

omit [TopologicalSpace X] in
private lemma revLinearMap_apply (n : ℕ) (φ : (Fin (n + 1) → X) → M) :
    revLinearMap R X M n φ = revFun φ :=
  rfl

private lemma locallyZero_le_comap_revLinearMap (n : ℕ) :
    locallyZero R X M (Fin (n + 1)) ≤
      (locallyZero R X M (Fin (n + 1))).comap (revLinearMap R X M n) :=
  fun φ hφ ↦ by
    rw [Submodule.mem_comap, revLinearMap_apply]
    exact isLocallyZero_revFun hφ

/-- The degree `n` component of the order-reversing operator. -/
private def reverseX (n : ℕ) : (cochainComplex R X M).X n ⟶ (cochainComplex R X M).X n :=
  ModuleCat.ofHom (Submodule.mapQ _ _ (revLinearMap R X M n)
    (locallyZero_le_comap_revLinearMap R X M n))

variable {R X M} in
private lemma reverseX_cochainClass (n : ℕ) (φ : (Fin (n + 1) → X) → M) :
    (reverseX R X M n).hom (cochainClass R X M n φ) = cochainClass R X M n (revFun φ) :=
  rfl

/-- The **order-reversing operator** `ρ` on Alexander–Spanier cochains: the class of
`φ : X^{n+1} → M` goes to the class of `(x₀, …, xₙ) ↦ (-1) ^ (n (n + 1) / 2) φ(xₙ, …, x₀)`
(`reverse_f_cochainClass`). The sign is that of the permutation reversing `n + 1` vertices, and
it makes `ρ` a cochain map. It is an involution (`reverse_comp_reverse`), natural in `X`
(`cochainComplexMap_comp_reverse`), and homotopic to the identity (`reverseHomotopy`). -/
def reverse : cochainComplex R X M ⟶ cochainComplex R X M where
  f := reverseX R X M
  comm' := by
    rintro n _ rfl
    refine ModuleCat.hom_ext (cochainComplex_linearMap_ext fun φ ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, reverseX_cochainClass,
      cochainComplex_d_cochainClass]
    exact congrArg (cochainClass R X M (n + 1)) (cob_revFun φ)

/-- The reversal of the class of `φ : X^{n+1} → M` is the class of
`(x₀, …, xₙ) ↦ (-1) ^ (n (n + 1) / 2) φ(xₙ, …, x₀)`. -/
@[simp]
theorem reverse_f_cochainClass (n : ℕ) (φ : (Fin (n + 1) → X) → M) :
    ((reverse R X M).f n).hom (cochainClass R X M n φ) =
      cochainClass R X M n fun y ↦ (-1 : ℤ) ^ (n + 1).choose 2 • φ (y ∘ Fin.rev) :=
  (rfl)

variable {R X M} in
private lemma reverse_f_cochainClass_eq_revFun (n : ℕ) (φ : (Fin (n + 1) → X) → M) :
    ((reverse R X M).f n).hom (cochainClass R X M n φ) = cochainClass R X M n (revFun φ) :=
  rfl

/-- The order-reversing operator is an involution. -/
@[reassoc (attr := simp)]
theorem reverse_comp_reverse : reverse R X M ≫ reverse R X M = 𝟙 _ := by
  ext n : 2
  refine cochainComplex_linearMap_ext fun φ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply, reverse_f_cochainClass, HomologicalComplex.id_f, ModuleCat.hom_id,
    LinearMap.id_coe, id_eq, smul_smul, ← mul_pow]
  congr 1
  funext y
  simp [Function.comp_assoc, Fin.rev_involutive.comp_self]

/-- **Naturality** of the order-reversing operator: it commutes with the pullback along a
continuous map. -/
@[reassoc]
theorem cochainComplexMap_comp_reverse {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) :
    cochainComplexMap R M f ≫ reverse R Y M = reverse R X M ≫ cochainComplexMap R M f := by
  ext n : 2
  refine cochainComplex_linearMap_ext fun φ ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply, reverse_f_cochainClass, cochainComplexMap_f_cochainClass,
    Function.comp_assoc]

/-! ### The homotopy to the identity -/

/-- The homotopy operator `H` as a linear map from functions on `(n + 2)`-tuples to functions on
`(n + 1)`-tuples. -/
private def htpyLinearMap (n : ℕ) : ((Fin (n + 2) → X) → M) →ₗ[R] (Fin (n + 1) → X) → M where
  toFun := htpy n
  map_add' := htpy_add n
  map_smul' c := htpy_smul c n

/-- The degree `n + 1` component of the homotopy from the order-reversing operator to the
identity. -/
private def reverseHomotopyX (n : ℕ) :
    (cochainComplex R X M).X (n + 1) ⟶ (cochainComplex R X M).X n :=
  ModuleCat.ofHom (Submodule.mapQ _ _ (htpyLinearMap R X M n) fun _ hφ ↦ isLocallyZero_htpy hφ)

variable {R X M} in
private lemma reverseHomotopyX_cochainClass (n : ℕ) (φ : (Fin (n + 2) → X) → M) :
    (reverseHomotopyX R X M n).hom (cochainClass R X M (n + 1) φ) =
      cochainClass R X M n (htpy n φ) :=
  rfl

/-- **The order-reversing operator is homotopic to the identity.** The homotopy is the cone
construction at the first vertex: `H₀ = 0` and
`(H_{n+1} φ)(y) = (ρ φ_y)(y) - φ_y(y) - (δ (H_n φ_y))(y)` for `φ_y(z) = φ(y₀, z)`. -/
def reverseHomotopy : Homotopy (reverse R X M) (𝟙 _) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkCochainComplex _ (reverseHomotopyX R X M)
    (by
      refine ModuleCat.hom_ext (cochainComplex_linearMap_ext fun φ ↦ ?_)
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, ModuleCat.hom_sub,
        ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
        LinearMap.coe_comp, Function.comp_apply, cochainComplex_d_cochainClass]
      rw [reverse_f_cochainClass_eq_revFun, reverseHomotopyX_cochainClass, ← map_sub]
      exact congrArg (cochainClass R X M 0) (htpy_zero_cob φ).symm)
    (fun n ↦ by
      refine ModuleCat.hom_ext (cochainComplex_linearMap_ext fun φ ↦ ?_)
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, ModuleCat.hom_sub,
        ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_add, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply,
        cochainComplex_d_cochainClass]
      rw [reverse_f_cochainClass_eq_revFun, ← map_sub, reverseHomotopyX_cochainClass,
        reverseHomotopyX_cochainClass, cochainComplex_d_cochainClass, ← map_add]
      exact congrArg (cochainClass R X M (n + 1))
        ((add_comm _ _).trans (cob_htpy_add_htpy_cob n φ)).symm)

/-- The order-reversing operator induces the identity on Alexander–Spanier cohomology. -/
@[simp]
theorem homologyMap_reverse (n : ℕ) : homologyMap (reverse R X M) n = 𝟙 _ := by
  rw [(reverseHomotopy R X M).homologyMap_eq, homologyMap_id]

variable {R X M} in
/-- **The reversal of a cocycle has the same class.** -/
@[simp]
theorem homologyπ_cyclesMap_reverse {n : ℕ} (z : (cochainComplex R X M).cycles n) :
    ((cochainComplex R X M).homologyπ n).hom ((cyclesMap (reverse R X M) n).hom z) =
      ((cochainComplex R X M).homologyπ n).hom z := by
  rw [← ConcreteCategory.comp_apply, ← homologyπ_naturality, homologyMap_reverse,
    Category.comp_id]

private lemma reverseHomotopy_hom_succ (n : ℕ) :
    (reverseHomotopy R X M).hom (n + 1) n = reverseHomotopyX R X M n :=
  Homotopy.mkCochainComplex_hom_succ _ _ _ _ n

/-- **Naturality** of the homotopy from the order-reversing operator to the identity: its
components commute with the pullback along a continuous map. -/
@[reassoc]
theorem reverseHomotopy_hom_comp_cochainComplexMap_f {Y : Type u} [TopologicalSpace Y]
    (f : C(Y, X)) (i j : ℕ) :
    (reverseHomotopy R X M).hom i j ≫ (cochainComplexMap R M f).f j =
      (cochainComplexMap R M f).f i ≫ (reverseHomotopy R Y M).hom i j := by
  by_cases hij : j + 1 = i
  · subst hij
    rw [reverseHomotopy_hom_succ, reverseHomotopy_hom_succ]
    refine ModuleCat.hom_ext (cochainComplex_linearMap_ext fun φ ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      reverseHomotopyX_cochainClass, cochainComplexMap_f_cochainClass]
    exact congrArg (cochainClass R Y M j) (funext fun y ↦ (htpy_comp f j φ y).symm)
  · rw [(reverseHomotopy R X M).zero i j hij, (reverseHomotopy R Y M).zero i j hij, zero_comp,
      comp_zero]

/-! ### Relative cochains -/

section Relative

variable {X} (A : Set X)

/-- The **order-reversing operator on relative cochains** of `(X, A)`: the restriction of
`reverse R X M` to the relative cochains, which it preserves because it commutes with the
restriction to `A` (`relativeReverse_comp_relativeCochainComplexι`). -/
def relativeReverse : relativeCochainComplex R M A ⟶ relativeCochainComplex R M A :=
  kernel.map (restriction R M A) (restriction R M A) (reverse R X M) (reverse R A M)
    (cochainComplexMap_comp_reverse R X M (ContinuousMap.subtypeVal A))

/-- The order-reversing operator on relative cochains is the restriction of the absolute one. -/
@[reassoc (attr := simp)]
theorem relativeReverse_comp_relativeCochainComplexι :
    relativeReverse R M A ≫ relativeCochainComplexι R M A =
      relativeCochainComplexι R M A ≫ reverse R X M :=
  kernel.lift_ι _ _ _

/-- Elementwise form of `relativeReverse_comp_relativeCochainComplexι`. -/
@[simp]
theorem relativeCochainComplexι_f_relativeReverse_f_apply (n : ℕ)
    (c : (relativeCochainComplex R M A).X n) :
    ((relativeCochainComplexι R M A).f n).hom (((relativeReverse R M A).f n).hom c) =
      ((reverse R X M).f n).hom (((relativeCochainComplexι R M A).f n).hom c) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, relativeReverse_comp_relativeCochainComplexι]

/-- The homotopy from the order-reversing operator to the identity preserves relative cochains,
since it commutes with the restriction to `A`. -/
private lemma reverseHomotopy_hom_relativeCochainComplexι_mem (i j : ℕ)
    (c : (relativeCochainComplex R M A).X i) :
    ((reverseHomotopy R X M).hom i j).hom (((relativeCochainComplexι R M A).f i).hom c) ∈
      LinearMap.range ((relativeCochainComplexι R M A).f j).hom := by
  have hc : ((restriction R M A).f i).hom (((relativeCochainComplexι R M A).f i).hom c) = 0 := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      relativeCochainComplexι_comp_restriction]
    simp
  rw [range_relativeCochainComplexι_f, LinearMap.mem_ker, ← ModuleCat.comp_apply,
    reverseHomotopy_hom_comp_cochainComplexMap_f, ModuleCat.comp_apply, hc, map_zero]

/-- The components of the homotopy from the order-reversing operator to the identity, restricted
to relative cochains. -/
private def relativeReverseHomotopyHom (i j : ℕ) :
    (relativeCochainComplex R M A).X i ⟶ (relativeCochainComplex R M A).X j :=
  ModuleCat.ofHom <|
    (LinearEquiv.ofInjective _ (relativeCochainComplexι_f_injective R M A j)).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict _
        (((reverseHomotopy R X M).hom i j).hom ∘ₗ ((relativeCochainComplexι R M A).f i).hom)
        (reverseHomotopy_hom_relativeCochainComplexι_mem R M A i j)

private lemma relativeReverseHomotopyHom_comp (i j : ℕ) :
    relativeReverseHomotopyHom R M A i j ≫ (relativeCochainComplexι R M A).f j =
      (relativeCochainComplexι R M A).f i ≫ (reverseHomotopy R X M).hom i j := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  simp [relativeReverseHomotopyHom]

/-- **The order-reversing operator on relative cochains is homotopic to the identity**, by the
restriction of `reverseHomotopy R X M`. -/
def relativeReverseHomotopy : Homotopy (relativeReverse R M A) (𝟙 _) :=
  haveI : ∀ i, Mono ((relativeCochainComplexι R M A).f i) := fun i ↦
    (ModuleCat.mono_iff_injective _).2 (relativeCochainComplexι_f_injective R M A i)
  (reverseHomotopy R X M).restrict (relativeCochainComplexι R M A) (relativeCochainComplexι R M A)
    (relativeReverse_comp_relativeCochainComplexι R M A) (by simp)
    (relativeReverseHomotopyHom R M A) (relativeReverseHomotopyHom_comp R M A)

/-- The order-reversing operator induces the identity on relative Alexander–Spanier
cohomology. -/
@[simp]
theorem homologyMap_relativeReverse (n : ℕ) : homologyMap (relativeReverse R M A) n = 𝟙 _ := by
  rw [(relativeReverseHomotopy R M A).homologyMap_eq, homologyMap_id]

variable {R M A} in
/-- **The reversal of a relative cocycle has the same relative class.** -/
@[simp]
theorem homologyπ_cyclesMap_relativeReverse {n : ℕ}
    (z : (relativeCochainComplex R M A).cycles n) :
    ((relativeCochainComplex R M A).homologyπ n).hom ((cyclesMap (relativeReverse R M A) n).hom z) =
      ((relativeCochainComplex R M A).homologyπ n).hom z := by
  rw [← ConcreteCategory.comp_apply, ← homologyπ_naturality, homologyMap_relativeReverse,
    Category.comp_id]

end Relative

end Reverse

end TauCeti.AlexanderSpanier

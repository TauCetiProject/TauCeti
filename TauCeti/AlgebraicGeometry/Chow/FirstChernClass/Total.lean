/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.FinRange
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ChowGroup
public import TauCeti.AlgebraicGeometry.Chow.Total
public import TauCeti.AlgebraicGeometry.LineBundle.RealPicard
public import TauCeti.LinearAlgebra.Multilinear.BaseChange

/-!
# Products of first Chern classes on the total Chow group

Let `X` be a scheme locally of finite type over a field. The first Chern classes of line bundles act
on the total Chow group `CH_*(X)` by commuting endomorphisms `c₁(L) ∩ -` which lower the dimension
by one, and `L ↦ c₁(L) ∩ -` is a homomorphism `Chow.TotalChowGroup.c1`. This file defines the
products

`c₁(L₁) ∩ ⋯ ∩ c₁(L_r) ∩ - : CH_{k+r}(X) → CH_k(X)`

as a multilinear map `Chow.TotalChowGroup.c1Prod` in the `Lᵢ`, and proves that they are symmetric in
the `Lᵢ` and satisfy the projection formula for proper morphisms.

For a commutative ring `R`, for instance `R = ℝ`, the action extends `R`-linearly to an action of
`R ⊗ Pic(X)` on `R ⊗ CH_*(X)`, `Chow.TotalChowGroup.c1BaseChange`, with products
`Chow.TotalChowGroup.c1ProdBaseChange`. The degree of zero-cycles extends to
`Chow.TotalChowGroup.degreeBaseChange`.

## Main declarations

* `Chow.TotalChowGroup.c1`: the action of `Pic(X)`, with `Chow.TotalChowGroup.commute_c1`.
* `Chow.TotalChowGroup.c1Prod`: the products, with the splitting `c1Prod_append`, the symmetry
  `c1Prod_comp_perm` and the projection formula `properPushforward_c1Prod`.
* `Chow.TotalChowGroup.exists_c1Prod_of_eq_of`: the products lower the dimension by `r`.
* `Chow.TotalChowGroup.c1BaseChange`, `Chow.TotalChowGroup.c1ProdBaseChange` and
  `Chow.TotalChowGroup.degreeBaseChange`: the extension of scalars, with the projection formula
  `baseChange_properPushforward_c1ProdBaseChange` and the invariance of the degree
  `degreeBaseChange_baseChange_properPushforward`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.5, Proposition 2.5.
-/

public section

open AlgebraicGeometry DirectSum CategoryTheory TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.Chow.TotalChowGroup

section C1

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  [X.Over (Spec (.of κ))] [Y.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]

/-- The **action of the Picard group on the total Chow group** by first Chern classes: the
endomorphism `c₁(L) ∩ -` of `CH_*(X)`, additive in `L`. It sends `CH_{k+1}(X)` to `CH_k(X)`
(`Chow.TotalChowGroup.c1_of`). -/
noncomputable def c1 : Additive (LineBundleClass X) →ₗ[ℤ] Module.End ℤ (TotalChowGroup X) :=
  (AddMonoidHom.mk' (fun a ↦ toModule ℤ ℤ (TotalChowGroup X) fun k ↦
      lof ℤ ℤ (ChowGroup X) (k - 1) ∘ₗ ((c1Hom κ (k - 1) a).comp
        (ChowGroup.congr (sub_add_cancel k 1).symm).toAddMonoidHom).toIntLinearMap)
    fun a b ↦ linearMap_ext ℤ fun k ↦ LinearMap.ext fun α ↦ by simp).toIntLinearMap

/-- On `CH_{k+1}(X)`, the action of `L` is `c₁(L) ∩ - : CH_{k+1}(X) → CH_k(X)`. -/
@[simp]
theorem c1_of (a : Additive (LineBundleClass X)) (k : ℤ) (α : ChowGroup X (k + 1)) :
    c1 κ a (of (ChowGroup X) (k + 1) α) = of (ChowGroup X) k (Chow.c1 κ k a.toMul α) := by
  rw [← lof_eq_of ℤ, c1, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, toModule_lof]
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, lof_eq_of, c1Hom_apply]
  rw [c1_congr κ (sub_add_cancel (k + 1) 1).symm, ChowGroup.of_congr]

/-- The actions of two line bundles commute. -/
theorem commute_c1 (a b : Additive (LineBundleClass X)) : Commute (c1 κ a) (c1 κ b) := by
  refine linearMap_ext_add_one fun k α ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (sub_add_cancel k 1).symm⟩
  simp only [mul_apply_eq_comp, c1_of]
  rw [c1_comm]

/-- **The projection formula** on total Chow groups: `f_* (c₁(f^* L) ∩ α) = c₁(L) ∩ f_* α` for a
proper morphism `f`. -/
theorem properPushforward_c1 (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    (a : Additive (LineBundleClass Y)) (α : TotalChowGroup X) :
    properPushforward κ f (c1 κ (f.picardPullbackLinearMap a) α) =
      c1 κ a (properPushforward κ f α) := by
  suffices h : properPushforward κ f ∘ₗ c1 κ (f.picardPullbackLinearMap a) =
      c1 κ a ∘ₗ properPushforward κ f from LinearMap.congr_fun h α
  refine linearMap_ext_add_one fun k α ↦ ?_
  simp only [LinearMap.comp_apply, c1_of, properPushforward_of]
  rw [Scheme.Hom.toMul_picardPullbackLinearMap_apply, Chow.properPushforward_c1]

/-! ### Products -/

/-- The **product of first Chern classes** `c₁(L₁) ∩ ⋯ ∩ c₁(L_r) ∩ -`, an endomorphism of the total
Chow group which is multilinear in `L₁, …, L_r`. -/
noncomputable def c1Prod (r : ℕ) :
    (Fin r → Additive (LineBundleClass X)) →ₘₗ[ℤ] Module.End ℤ (TotalChowGroup X) :=
  (MultilinearMap.mkPiAlgebraFin ℤ r _).compLinearMap fun _ ↦ c1 κ

variable {r : ℕ} (a : Fin r → Additive (LineBundleClass X))

/-- The product of first Chern classes is the composite of the endomorphisms `c₁(Lᵢ) ∩ -`. -/
theorem c1Prod_apply : c1Prod κ r a = (List.ofFn fun i ↦ c1 κ (a i)).prod := by
  simp [c1Prod]

/-- The empty product is the identity. -/
@[simp]
theorem c1Prod_zero (a : Fin 0 → Additive (LineBundleClass X)) : c1Prod κ 0 a = 1 := by
  simp [c1Prod_apply]

/-- The product of one first Chern class. -/
@[simp]
theorem c1Prod_one (a : Fin 1 → Additive (LineBundleClass X)) : c1Prod κ 1 a = c1 κ (a 0) := by
  simp [c1Prod_apply]

/-- The product for the concatenation of two families is the product of the two products. -/
theorem c1Prod_append {s : ℕ} (b : Fin s → Additive (LineBundleClass X)) :
    c1Prod κ (r + s) (Fin.append a b) = c1Prod κ r a * c1Prod κ s b := by
  rw [c1Prod_apply, c1Prod_apply, c1Prod_apply, ← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

/-- The last factor of a product acts first. -/
theorem c1Prod_succ_last (a : Fin (r + 1) → Additive (LineBundleClass X)) :
    c1Prod κ (r + 1) a = c1Prod κ r (fun i ↦ a i.castSucc) * c1 κ (a (Fin.last r)) := by
  rw [c1Prod_apply, c1Prod_apply, List.ofFn_succ_last, List.prod_append, List.prod_singleton]

/-- **Symmetry.** Permuting the line bundles does not change the product of their first Chern
classes. -/
theorem c1Prod_comp_perm (σ : Equiv.Perm (Fin r)) :
    c1Prod κ r (fun i ↦ a (σ i)) = c1Prod κ r a := by
  rw [c1Prod_apply, c1Prod_apply]
  refine (σ.ofFn_comp_perm fun i ↦ c1 κ (a i)).prod_eq' ?_
  exact List.pairwise_ofFn.mpr fun _ _ _ ↦ commute_c1 κ _ _

/-- The product of `r` first Chern classes maps `CH_{k+r}(X)` to `CH_k(X)`. -/
theorem exists_c1Prod_of_eq_of {n k : ℤ} (h : n = k + r) (α : ChowGroup X n) :
    ∃ β : ChowGroup X k, c1Prod κ r a (of (ChowGroup X) n α) = of (ChowGroup X) k β := by
  induction r generalizing n with
  | zero =>
    obtain rfl : n = k := by simpa using h
    exact ⟨α, by simp⟩
  | succ r ih =>
    obtain rfl : n = k + r + 1 := by rw [h]; push_cast; ring
    rw [c1Prod_succ_last, mul_apply_eq_comp, c1_of]
    exact ih _ rfl _

/-- **The projection formula for products**:
`f_* (c₁(f^* L₁) ∩ ⋯ ∩ c₁(f^* L_r) ∩ α) = c₁(L₁) ∩ ⋯ ∩ c₁(L_r) ∩ f_* α` for a proper morphism `f`.
-/
theorem properPushforward_c1Prod (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    (a : Fin r → Additive (LineBundleClass Y)) (α : TotalChowGroup X) :
    properPushforward κ f (c1Prod κ r (fun i ↦ f.picardPullbackLinearMap (a i)) α) =
      c1Prod κ r a (properPushforward κ f α) := by
  induction r generalizing α with
  | zero => simp
  | succ r ih =>
    rw [c1Prod_succ_last, c1Prod_succ_last, mul_apply_eq_comp, mul_apply_eq_comp,
      ← properPushforward_c1]
    exact ih _ _

/-! ### Extension of scalars -/

section BaseChange

variable (R : Type*) [CommRing R]

/-- The `R`-linear extension of the action of the Picard group on the total Chow group: an action of
`R ⊗ Pic(X)` on `R ⊗ CH_*(X)` by first Chern classes. -/
noncomputable def c1BaseChange :
    R ⊗[ℤ] Additive (LineBundleClass X) →ₗ[R] Module.End R (R ⊗[ℤ] TotalChowGroup X) :=
  (LinearMap.baseChangeHom ℤ R (TotalChowGroup X) (TotalChowGroup X) ∘ₗ c1 κ).liftBaseChange R

/-- The class `t ⊗ L` acts by `t` times the extension of `c₁(L) ∩ -`. -/
@[simp]
theorem c1BaseChange_tmul (t : R) (a : Additive (LineBundleClass X)) :
    c1BaseChange κ R (t ⊗ₜ a) = t • (c1 κ a).baseChange R := by
  simp [c1BaseChange]

/-- The actions of two classes with coefficients in `R` commute. -/
theorem commute_c1BaseChange (x y : R ⊗[ℤ] Additive (LineBundleClass X)) :
    Commute (c1BaseChange κ R x) (c1BaseChange κ R y) := by
  induction x with
  | add x x' hx hx' => rw [map_add]; exact hx.add_left hx'
  | tmul s a =>
    induction y with
    | add y y' hy hy' => rw [map_add]; exact hy.add_right hy'
    | tmul t b =>
      rw [c1BaseChange_tmul, c1BaseChange_tmul]
      refine Commute.smul_left (Commute.smul_right ?_ t) s
      rw [commute_iff_eq, ← LinearMap.baseChange_mul, (commute_c1 κ a b).eq,
        LinearMap.baseChange_mul]

/-- The product `c₁(x₁) ∩ ⋯ ∩ c₁(x_r) ∩ -` on `R ⊗ CH_*(X)`, multilinear in the classes `xᵢ` in
`R ⊗ Pic(X)`. -/
noncomputable def c1ProdBaseChange (r : ℕ) :
    (Fin r → R ⊗[ℤ] Additive (LineBundleClass X)) →ₘₗ[R]
      Module.End R (R ⊗[ℤ] TotalChowGroup X) :=
  (MultilinearMap.mkPiAlgebraFin R r _).compLinearMap fun _ ↦ c1BaseChange κ R

/-- The product with coefficients in `R` is the composite of the endomorphisms `c₁(xᵢ) ∩ -`. -/
theorem c1ProdBaseChange_apply (x : Fin r → R ⊗[ℤ] Additive (LineBundleClass X)) :
    c1ProdBaseChange κ R r x = (List.ofFn fun i ↦ c1BaseChange κ R (x i)).prod := by
  simp [c1ProdBaseChange]

/-- The empty product with coefficients in `R` is the identity. -/
@[simp]
theorem c1ProdBaseChange_zero (x : Fin 0 → R ⊗[ℤ] Additive (LineBundleClass X)) :
    c1ProdBaseChange κ R 0 x = 1 := by
  simp [c1ProdBaseChange_apply]

/-- The product of one first Chern class with coefficients in `R`. -/
@[simp]
theorem c1ProdBaseChange_one (x : Fin 1 → R ⊗[ℤ] Additive (LineBundleClass X)) :
    c1ProdBaseChange κ R 1 x = c1BaseChange κ R (x 0) := by
  simp [c1ProdBaseChange_apply]

/-- With coefficients in `R`, the product for the concatenation of two families is the product of
the two products. -/
theorem c1ProdBaseChange_append {s : ℕ} (x : Fin r → R ⊗[ℤ] Additive (LineBundleClass X))
    (y : Fin s → R ⊗[ℤ] Additive (LineBundleClass X)) :
    c1ProdBaseChange κ R (r + s) (Fin.append x y) =
      c1ProdBaseChange κ R r x * c1ProdBaseChange κ R s y := by
  rw [c1ProdBaseChange_apply, c1ProdBaseChange_apply, c1ProdBaseChange_apply, ← List.prod_append,
    ← List.ofFn_fin_append]
  congr 2
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

/-- The last factor of a product with coefficients in `R` acts first. -/
theorem c1ProdBaseChange_succ_last (x : Fin (r + 1) → R ⊗[ℤ] Additive (LineBundleClass X)) :
    c1ProdBaseChange κ R (r + 1) x =
      c1ProdBaseChange κ R r (fun i ↦ x i.castSucc) * c1BaseChange κ R (x (Fin.last r)) := by
  rw [c1ProdBaseChange_apply, c1ProdBaseChange_apply, List.ofFn_succ_last, List.prod_append,
    List.prod_singleton]

/-- **Symmetry.** Permuting the classes does not change the product of their first Chern classes. -/
theorem c1ProdBaseChange_comp_perm (x : Fin r → R ⊗[ℤ] Additive (LineBundleClass X))
    (σ : Equiv.Perm (Fin r)) :
    c1ProdBaseChange κ R r (fun i ↦ x (σ i)) = c1ProdBaseChange κ R r x := by
  rw [c1ProdBaseChange_apply, c1ProdBaseChange_apply]
  refine (σ.ofFn_comp_perm fun i ↦ c1BaseChange κ R (x i)).prod_eq' ?_
  exact List.pairwise_ofFn.mpr fun _ _ _ ↦ commute_c1BaseChange κ R _ _

/-- For classes of line bundles, the product on `R ⊗ CH_*(X)` is the `R`-linear extension of the
product on `CH_*(X)`. -/
@[simp]
theorem c1ProdBaseChange_one_tmul :
    c1ProdBaseChange κ R r (fun i ↦ 1 ⊗ₜ a i) = (c1Prod κ r a).baseChange R := by
  induction r with
  | zero => rw [c1ProdBaseChange_zero, c1Prod_zero, LinearMap.baseChange_one]
  | succ r ih =>
    rw [c1ProdBaseChange_succ_last, c1Prod_succ_last, LinearMap.baseChange_mul, ih,
      c1BaseChange_tmul, one_smul]

/-- The products on `R ⊗ CH_*(X)`, evaluated at the extension of a class of `CH_*(X)`, are the
multilinear extension of those on `CH_*(X)`. -/
theorem c1ProdBaseChange_apply_one_tmul (x : Fin r → R ⊗[ℤ] Additive (LineBundleClass X))
    (α : TotalChowGroup X) :
    c1ProdBaseChange κ R r x (1 ⊗ₜ α) =
      ((TensorProduct.mk ℤ R (TotalChowGroup X) 1 ∘ₗ LinearMap.applyₗ α).compMultilinearMap
        (c1Prod κ r)).liftBaseChange R x := by
  suffices h : (LinearMap.applyₗ (1 ⊗ₜ α)).compMultilinearMap (c1ProdBaseChange κ R r) = _ from
    congrArg (fun φ ↦ φ x) h
  exact MultilinearMap.ext_one_tmul fun a ↦ by simp

/-- **The projection formula with coefficients** in `R`: `f_* (c₁(f^* x) ∩ α) = c₁(x) ∩ f_* α` for a
proper morphism `f`, a class `x` in `R ⊗ Pic(Y)` and `α` in `R ⊗ CH_*(X)`. -/
theorem baseChange_properPushforward_c1BaseChange (f : X ⟶ Y) [f.IsOver (Spec (.of κ))]
    [IsProper f] (x : R ⊗[ℤ] Additive (LineBundleClass Y)) (α : R ⊗[ℤ] TotalChowGroup X) :
    (properPushforward κ f).baseChange R
        (c1BaseChange κ R (f.picardPullbackLinearMap.baseChange R x) α) =
      c1BaseChange κ R x ((properPushforward κ f).baseChange R α) := by
  induction x with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul s a =>
    induction α with
    | add α β hα hβ => simp only [map_add, hα, hβ]
    | tmul t α => simp [properPushforward_c1]

/-- **The projection formula for products with coefficients** in `R`:
`f_* (c₁(f^* x₁) ∩ ⋯ ∩ c₁(f^* x_r) ∩ α) = c₁(x₁) ∩ ⋯ ∩ c₁(x_r) ∩ f_* α` for a proper morphism `f`,
classes `xᵢ` in `R ⊗ Pic(Y)` and `α` in `R ⊗ CH_*(X)`. -/
theorem baseChange_properPushforward_c1ProdBaseChange (f : X ⟶ Y) [f.IsOver (Spec (.of κ))]
    [IsProper f] (x : Fin r → R ⊗[ℤ] Additive (LineBundleClass Y))
    (α : R ⊗[ℤ] TotalChowGroup X) :
    (properPushforward κ f).baseChange R
        (c1ProdBaseChange κ R r (fun i ↦ f.picardPullbackLinearMap.baseChange R (x i)) α) =
      c1ProdBaseChange κ R r x ((properPushforward κ f).baseChange R α) := by
  induction r generalizing α with
  | zero => simp
  | succ r ih =>
    rw [c1ProdBaseChange_succ_last, c1ProdBaseChange_succ_last, mul_apply_eq_comp,
      mul_apply_eq_comp, ← baseChange_properPushforward_c1BaseChange]
    exact ih _ _

end BaseChange

end C1

section DegreeBaseChange

variable (κ : Type u) [Field κ] (X : Scheme.{u}) [IsLocallyNoetherian X] [X.Over (Spec (.of κ))]
  [IsProper (X ↘ Spec (.of κ))] (R : Type*) [CommRing R]

/-- The `R`-linear extension `R ⊗ CH_*(X) → R` of the degree of zero-cycles. -/
noncomputable def degreeBaseChange : R ⊗[ℤ] TotalChowGroup X →ₗ[R] R :=
  ((Algebra.linearMap ℤ R) ∘ₗ degree κ X).liftBaseChange R

/-- The degree with coefficients in `R` at a pure tensor. -/
@[simp]
theorem degreeBaseChange_tmul (t : R) (α : TotalChowGroup X) :
    degreeBaseChange κ X R (t ⊗ₜ α) = t * (degree κ X α : R) := by
  simp [degreeBaseChange]

variable {X} in
/-- Proper pushforward preserves the degree with coefficients in `R`. -/
@[simp]
theorem degreeBaseChange_baseChange_properPushforward {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [Y.Over (Spec (.of κ))] [IsProper (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [f.IsOver (Spec (.of κ))]
    [IsProper f] (α : R ⊗[ℤ] TotalChowGroup X) :
    degreeBaseChange κ Y R ((properPushforward κ f).baseChange R α) =
      degreeBaseChange κ X R α := by
  induction α with
  | add α β hα hβ => simp only [map_add, hα, hβ]
  | tmul t α => simp

end DegreeBaseChange

end TauCeti.AlgebraicGeometry.Chow.TotalChowGroup

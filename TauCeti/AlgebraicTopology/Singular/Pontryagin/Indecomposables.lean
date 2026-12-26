/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Basic
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.HSpace
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Integral indecomposables of the homology of an H-space

Let `X` be an H-space, `k` a commutative ring and `ϖ ∈ k` an element that is not a zero divisor. The
main example is `k = ℤ_p` and `ϖ = p`, for which `k/ϖ^s` is `ℤ/p^s`. Let `I ⊆ H_*(X; k)` and
`I_s ⊆ H_*(X; k/ϖ^s)` be the classes of positive degree, with the Pontryagin products
`TauCeti.HSpace.pontryaginMul`, and let `β_s : Hₙ₊₁(X; k/ϖ^s) → Hₙ(X; k)` be the Bockstein
homomorphism `TopCat.singularHomologyBocksteinPow` of `0 → k → k → k/ϖ^s → 0`. The
**integral decomposables** are

`D = I² + ∑ₛ β_s (I_s²) ⊆ I`

(`TauCeti.HSpace.integralDecomposables`), and the **integral indecomposables** are the graded
`k`-module `Q_*(X) = I / D` (`TauCeti.HSpace.IntegralIndecomposables`). The usual indecomposables
`I / I²` are too large to be additive in `X` when the homology has torsion: a class of
`H_*(X × Y; k)` coming from the torsion product of `H_*(X; k)` and `H_*(Y; k)` is not a product, but
it is a Bockstein of one.

For `k = ℤ_p` and `ϖ = p` the hypothesis `IsSMulRegular k ϖ` is `IsSMulRegular.of_ne_zero`, and the
map `PadicInt.toZModPow s` identifies `k/ϖ^s` with `ℤ/p^s` (`PadicInt.ker_toZModPow`).
The sum defining `D` runs over all `s ≥ 0`; the term `s = 0` is zero, because `k/ϖ^0 = 0`.

## Main definitions

* `TauCeti.HSpace.positiveProducts`: the span of the products of two classes of positive degree.
* `TauCeti.HSpace.integralDecomposables`: the submodule `D`, in each degree.
* `TauCeti.HSpace.IntegralIndecomposables`: the quotient `Qₙ(X)`, with projection
  `TauCeti.HSpace.toIntegralIndecomposables`. It is zero for `n = 0`.
* `TauCeti.HSpace.mapIntegralIndecomposables`: the map `Qₙ(X) → Qₙ(Y)` induced by an H-map.
* `TauCeti.HSpace.primitiveCohomology`: the primitive cohomology classes, and
  `TauCeti.HSpace.integralIndecomposablesPairing`, their pairing with `Qₙ(X)`, both natural in
  H-maps.
* `TauCeti.HSpace.hurewiczIntegralIndecomposables`: the Hurewicz map
  `πₙ₊₁(X, x) → Qₙ₊₁(X)`, with `k`-linear extensions
  `TauCeti.HSpace.hurewiczIntegralIndecomposablesBaseChange` in degrees at least two and
  `TauCeti.HSpace.hurewiczIntegralIndecomposablesOneBaseChange` in degree one.

## Main results

* `TauCeti.HSpace.map_integralDecomposables_le`: H-maps send decomposables to decomposables.
* `TauCeti.HSpace.homologyOneEquivIntegralIndecomposables`: `H₁(X; k) → Q₁(X)` is an isomorphism.
* `TauCeti.HSpace.liftIntegralIndecomposables`: a linear map from `Hₙ(X; k)`, `n ≠ 0`, to a
  module without `ϖ`-torsion that vanishes on `I²` factors through `Qₙ(X)`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math. 230
  (2022), Section 8.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TensorProduct
open CartesianMonoidalCategory (fst snd)
open scoped Pointwise

universe w

namespace TauCeti.HSpace

/-! ### Products of classes of positive degree -/

section PositiveProducts

variable (k : Type w) [CommRing k] (A : Type w) [Ring A] [Algebra k A]
  (X : Type w) [TopologicalSpace X] [HSpace X]

/-- The degree-`n` part of `I²`, where `I` is the positive-degree part of `H_*(X; A)`: the
`k`-submodule of `Hₙ(X; A)` spanned by the Pontryagin products of two classes of positive degree. -/
def positiveProducts (n : ℕ) : Submodule k (singularHomologyModule k A X n) :=
  Submodule.span k {z | ∃ (p q : ℕ) (h : p + q = n) (a : singularHomologyModule k A X p)
    (b : singularHomologyModule k A X q), p ≠ 0 ∧ q ≠ 0 ∧ pontryaginMul k A X p q n h a b = z}

variable {k A X}

/-- A product of two classes of positive degree is in `TauCeti.HSpace.positiveProducts`. -/
theorem pontryaginMul_mem_positiveProducts {p q n : ℕ} (h : p + q = n) (hp : p ≠ 0) (hq : q ≠ 0)
    (a : singularHomologyModule k A X p) (b : singularHomologyModule k A X q) :
    pontryaginMul k A X p q n h a b ∈ positiveProducts k A X n :=
  Submodule.subset_span ⟨p, q, h, a, b, hp, hq, rfl⟩

/-- A submodule contains `TauCeti.HSpace.positiveProducts` exactly when it contains every product of
two classes of positive degree. -/
theorem positiveProducts_le_iff {n : ℕ} {N : Submodule k (singularHomologyModule k A X n)} :
    positiveProducts k A X n ≤ N ↔ ∀ (p q : ℕ) (h : p + q = n), p ≠ 0 → q ≠ 0 →
      ∀ (a : singularHomologyModule k A X p) (b : singularHomologyModule k A X q),
        pontryaginMul k A X p q n h a b ∈ N := by
  refine ⟨fun hN p q h hp hq a b ↦ hN (pontryaginMul_mem_positiveProducts h hp hq a b),
    fun hN ↦ Submodule.span_le.2 ?_⟩
  rintro _ ⟨p, q, h, a, b, hp, hq, rfl⟩
  exact hN p q h hp hq a b

/-- There are no products of two classes of positive degree below degree two. -/
theorem positiveProducts_eq_bot {n : ℕ} (hn : n < 2) : positiveProducts k A X n = ⊥ :=
  le_bot_iff.1 <| positiveProducts_le_iff.2 fun _ _ _ _ _ ↦ by omega

/-- An H-map sends products of classes of positive degree to such products. -/
theorem map_positiveProducts_le {Y : Type w} [TopologicalSpace Y] [HSpace Y] {f : C(X, Y)}
    (hf : f.IsHMap) (n : ℕ) :
    (positiveProducts k A X n).map (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k A)).map (TopCat.ofHom f)).hom ≤ positiveProducts k A Y n :=
  Submodule.map_le_iff_le_comap.2 <| positiveProducts_le_iff.2 fun p q h hp hq a b ↦
    Submodule.mem_comap.2 <| (singularHomologyFunctor_map_pontryaginMul hf p q n h a b).symm ▸
      pontryaginMul_mem_positiveProducts h hp hq _ _

end PositiveProducts

/-! ### Integral decomposables -/

section Decomposables

variable {k : Type w} [CommRing k] {ϖ : k} (hϖ : IsSMulRegular k ϖ)
  (X : Type w) [TopologicalSpace X] [HSpace X]

/-- **The integral decomposables** `D = I² + ∑ₛ β_s (I_s²)` in degree `n`: the submodule of
`Hₙ(X; k)` spanned by the products of two classes of positive degree and by the Bocksteins of such
products with coefficients in the rings `k/ϖ^s`. -/
def integralDecomposables (n : ℕ) : Submodule k (singularHomologyModule k k X n) :=
  positiveProducts k k X n ⊔
    ⨆ s : ℕ, (positiveProducts k (QuotSMulTop (ϖ ^ s) k) X (n + 1)).map
      ((TopCat.of X).singularHomologyBocksteinPow (M := ModuleCat.of k k) hϖ s n)

variable {X}

/-- A submodule contains the integral decomposables exactly when it contains the products of two
classes of positive degree and the Bocksteins of such products. -/
theorem integralDecomposables_le_iff {n : ℕ} {N : Submodule k (singularHomologyModule k k X n)} :
    integralDecomposables hϖ X n ≤ N ↔
      (∀ (p q : ℕ) (h : p + q = n), p ≠ 0 → q ≠ 0 → ∀ (a : singularHomologyModule k k X p)
        (b : singularHomologyModule k k X q), pontryaginMul k k X p q n h a b ∈ N) ∧
      ∀ (s p q : ℕ) (h : p + q = n + 1), p ≠ 0 → q ≠ 0 →
        ∀ (a : singularHomologyModule k (QuotSMulTop (ϖ ^ s) k) X p)
          (b : singularHomologyModule k (QuotSMulTop (ϖ ^ s) k) X q),
          (TopCat.of X).singularHomologyBocksteinPow (M := ModuleCat.of k k) hϖ s n
            (pontryaginMul k _ X p q (n + 1) h a b) ∈ N := by
  simp only [integralDecomposables, sup_le_iff, iSup_le_iff, Submodule.map_le_iff_le_comap,
    positiveProducts_le_iff, Submodule.mem_comap]

/-- A product of two classes of positive degree is decomposable. -/
theorem pontryaginMul_mem_integralDecomposables {p q n : ℕ} (h : p + q = n) (hp : p ≠ 0)
    (hq : q ≠ 0) (a : singularHomologyModule k k X p) (b : singularHomologyModule k k X q) :
    pontryaginMul k k X p q n h a b ∈ integralDecomposables hϖ X n :=
  ((integralDecomposables_le_iff hϖ).1 le_rfl).1 p q h hp hq a b

/-- The Bockstein of a product of two classes of positive degree is decomposable. -/
theorem singularHomologyBocksteinPow_pontryaginMul_mem_integralDecomposables {s p q n : ℕ}
    (h : p + q = n + 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (a : singularHomologyModule k (QuotSMulTop (ϖ ^ s) k) X p)
    (b : singularHomologyModule k (QuotSMulTop (ϖ ^ s) k) X q) :
    (TopCat.of X).singularHomologyBocksteinPow (M := ModuleCat.of k k) hϖ s n
        (pontryaginMul k _ X p q (n + 1) h a b) ∈ integralDecomposables hϖ X n :=
  ((integralDecomposables_le_iff hϖ).1 le_rfl).2 s p q h hp hq a b

/-- An H-map sends integral decomposables to integral decomposables. -/
theorem map_integralDecomposables_le {Y : Type w} [TopologicalSpace Y] [HSpace Y] {f : C(X, Y)}
    (hf : f.IsHMap) (n : ℕ) :
    (integralDecomposables hϖ X n).map (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k k)).map (TopCat.ofHom f)).hom ≤ integralDecomposables hϖ Y n := by
  refine Submodule.map_le_iff_le_comap.2 <| (integralDecomposables_le_iff hϖ).2
    ⟨fun p q h hp hq a b ↦ Submodule.mem_comap.2 ?_,
      fun s p q h hp hq a b ↦ Submodule.mem_comap.2 ?_⟩
  · rw [singularHomologyFunctor_map_pontryaginMul hf]
    exact pontryaginMul_mem_integralDecomposables hϖ h hp hq _ _
  · rw [TopCat.singularHomologyFunctor_map_singularHomologyBocksteinOfRegular,
      singularHomologyFunctor_map_pontryaginMul hf]
    exact singularHomologyBocksteinPow_pontryaginMul_mem_integralDecomposables hϖ h hp hq _ _

variable (X)

/-- There are no integral decomposables in degree zero: all products involved have factors of
positive degree. -/
@[simp]
theorem integralDecomposables_zero : integralDecomposables hϖ X 0 = ⊥ :=
  le_bot_iff.1 <| (integralDecomposables_le_iff hϖ).2
    ⟨fun _ _ _ _ _ ↦ by omega, fun _ _ _ _ _ _ ↦ by omega⟩

/-- **There are no integral decomposables in degree one.** A Bockstein of a product in degree one
is `β (a · b)` with `a` and `b` of degree one, and `β a` and `β b` vanish: they are torsion classes
of `H₀(X; k)`, which is free. -/
@[simp]
theorem integralDecomposables_one : integralDecomposables hϖ X 1 = ⊥ := by
  refine le_bot_iff.1 <| (integralDecomposables_le_iff hϖ).2
    ⟨fun _ _ _ _ _ ↦ by omega, fun s p q h hp hq a b ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 1 := by omega
  have hreg : IsSMulRegular (singularHomologyModule k k X 0) (ϖ ^ s) :=
    Module.Flat.isSMulRegular_of_isRegular
      ((Commute.isRegular_iff (Commute.all _)).2 (hϖ.pow s).isLeftRegular)
  have hβ (a : singularHomologyModule k (QuotSMulTop (ϖ ^ s) k) X 1) :
      (TopCat.of X).singularHomologyBocksteinPow (M := ModuleCat.of k k) hϖ s 0 a = 0 :=
    TopCat.map_singularHomologyBocksteinOfRegular_eq_zero (M := ModuleCat.of k k) (hϖ.pow s) hreg
      (TopCat.of X) 1 0 rfl LinearMap.id a
  exact (Submodule.mem_bot k).2 <|
    singularHomologyBocksteinOfRegular_pontryaginMul_eq_zero (hϖ.pow s) h rfl rfl rfl (hβ a) (hβ b)

end Decomposables

/-! ### Integral indecomposables -/

section Indecomposables

variable {k : Type w} [CommRing k] {ϖ : k} (hϖ : IsSMulRegular k ϖ)
  (X : Type w) [TopologicalSpace X] [HSpace X]

/-- The classes of `Hₙ(X; k)` that vanish in the integral indecomposables: the integral
decomposables if `n ≠ 0`, and every class if `n = 0`, since `I`, the positive-degree part, is zero
in degree zero. -/
def integralIndecomposablesRelations (n : ℕ) : Submodule k (singularHomologyModule k k X n) :=
  integralDecomposables hϖ X n ⊔ ⨆ _ : n = 0, ⊤

/-- In degree zero every class vanishes in the integral indecomposables. -/
@[simp]
theorem integralIndecomposablesRelations_zero : integralIndecomposablesRelations hϖ X 0 = ⊤ := by
  simp [integralIndecomposablesRelations]

/-- In positive degree the classes that vanish in the integral indecomposables are the integral
decomposables. -/
theorem integralIndecomposablesRelations_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    integralIndecomposablesRelations hϖ X n = integralDecomposables hϖ X n := by
  simp [integralIndecomposablesRelations, hn]

/-- **The integral indecomposables** `Qₙ(X) = I / D` in degree `n`: the classes of positive degree
modulo the integral decomposables. It is `Hₙ(X; k) / D` for `n ≠ 0`, and zero for `n = 0`. -/
abbrev IntegralIndecomposables (n : ℕ) : Type w :=
  singularHomologyModule k k X n ⧸ integralIndecomposablesRelations hϖ X n

/-- The projection `Hₙ(X; k) → Qₙ(X)`. -/
def toIntegralIndecomposables (n : ℕ) :
    singularHomologyModule k k X n →ₗ[k] IntegralIndecomposables hϖ X n :=
  (integralIndecomposablesRelations hϖ X n).mkQ

/-- Every element of `Qₙ(X)` is the class of a homology class. -/
theorem toIntegralIndecomposables_surjective (n : ℕ) :
    Function.Surjective (toIntegralIndecomposables hϖ X n) :=
  Submodule.mkQ_surjective _

/-- The kernel of the projection `Hₙ(X; k) → Qₙ(X)`. -/
@[simp]
theorem ker_toIntegralIndecomposables (n : ℕ) :
    LinearMap.ker (toIntegralIndecomposables hϖ X n) = integralIndecomposablesRelations hϖ X n :=
  Submodule.ker_mkQ _

variable {X} in
/-- The projection `Hₙ(X; k) → Qₙ(X)` is the simp normal form for the class of a homology class. -/
@[simp]
theorem mk_eq_toIntegralIndecomposables {n : ℕ} (x : singularHomologyModule k k X n) :
    (Submodule.Quotient.mk x : IntegralIndecomposables hϖ X n) =
      toIntegralIndecomposables hϖ X n x :=
  (rfl)

variable {X} in
/-- Two linear maps out of `Qₙ(X)` are equal if their composites with the projection
`Hₙ(X; k) → Qₙ(X)` are equal. -/
@[ext high + 1]
theorem integralIndecomposables_linearMap_ext {n : ℕ} {M : Type*} [AddCommMonoid M] [Module k M]
    {φ ψ : IntegralIndecomposables hϖ X n →ₗ[k] M}
    (h : φ ∘ₗ toIntegralIndecomposables hϖ X n = ψ ∘ₗ toIntegralIndecomposables hϖ X n) : φ = ψ :=
  (LinearMap.cancel_right (toIntegralIndecomposables_surjective hϖ X n)).1 h

/-- The integral indecomposables vanish in degree zero. -/
instance subsingleton_integralIndecomposables_zero :
    Subsingleton (IntegralIndecomposables hϖ X 0) :=
  Submodule.Quotient.subsingleton_iff.2 (integralIndecomposablesRelations_zero hϖ X)

/-- The integral indecomposables of a contractible H-space, such as a point, are zero in every
degree. -/
instance subsingleton_integralIndecomposables_of_contractibleSpace [ContractibleSpace X] (n : ℕ) :
    Subsingleton (IntegralIndecomposables hϖ X n) :=
  match n with
  | 0 => inferInstance
  | n + 1 => (toIntegralIndecomposables_surjective hϖ X (n + 1)).subsingleton

variable {X}

/-- In positive degree a class vanishes in the indecomposables exactly when it is decomposable. -/
theorem toIntegralIndecomposables_eq_zero_iff {n : ℕ} (hn : n ≠ 0)
    (x : singularHomologyModule k k X n) :
    toIntegralIndecomposables hϖ X n x = 0 ↔ x ∈ integralDecomposables hϖ X n := by
  rw [← integralIndecomposablesRelations_of_ne_zero hϖ X hn, ← LinearMap.mem_ker,
    ker_toIntegralIndecomposables]

/-- Products of classes of positive degree vanish in the integral indecomposables. -/
@[simp]
theorem toIntegralIndecomposables_pontryaginMul_eq_zero {p q n : ℕ} (h : p + q = n) (hp : p ≠ 0)
    (hq : q ≠ 0) (a : singularHomologyModule k k X p) (b : singularHomologyModule k k X q) :
    toIntegralIndecomposables hϖ X n (pontryaginMul k k X p q n h a b) = 0 :=
  (toIntegralIndecomposables_eq_zero_iff hϖ (by omega) _).2
    (pontryaginMul_mem_integralDecomposables hϖ h hp hq a b)

/-- Bocksteins of products of classes of positive degree vanish in the integral indecomposables. -/
@[simp]
theorem toIntegralIndecomposables_singularHomologyBocksteinPow_pontryaginMul_eq_zero {s p q n : ℕ}
    (h : p + q = n + 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (a : singularHomologyModule k (QuotSMulTop (ϖ ^ s) k) X p)
    (b : singularHomologyModule k (QuotSMulTop (ϖ ^ s) k) X q) :
    toIntegralIndecomposables hϖ X n
      ((TopCat.of X).singularHomologyBocksteinPow (M := ModuleCat.of k k) hϖ s n
        (pontryaginMul k _ X p q (n + 1) h a b)) = 0 :=
  (toIntegralIndecomposables_eq_zero_iff hϖ (by omega) _).2
    (singularHomologyBocksteinPow_pontryaginMul_mem_integralDecomposables hϖ h hp hq a b)

variable (X) in
/-- **In degree one every homology class is indecomposable**: the projection
`H₁(X; k) → Q₁(X)` is an isomorphism. -/
def homologyOneEquivIntegralIndecomposables :
    singularHomologyModule k k X 1 ≃ₗ[k] IntegralIndecomposables hϖ X 1 :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [integralIndecomposablesRelations_of_ne_zero hϖ X one_ne_zero,
      integralDecomposables_one])).symm

/-- The isomorphism `H₁(X; k) ≃ Q₁(X)` is the projection. -/
@[simp]
theorem homologyOneEquivIntegralIndecomposables_apply (x : singularHomologyModule k k X 1) :
    homologyOneEquivIntegralIndecomposables hϖ X x = toIntegralIndecomposables hϖ X 1 x :=
  (rfl)

/-- The inverse of the isomorphism `H₁(X; k) ≃ Q₁(X)` sends the class of `x` to `x`. -/
@[simp]
theorem homologyOneEquivIntegralIndecomposables_symm_toIntegralIndecomposables
    (x : singularHomologyModule k k X 1) :
    (homologyOneEquivIntegralIndecomposables hϖ X).symm (toIntegralIndecomposables hϖ X 1 x) =
      x := by
  rw [← homologyOneEquivIntegralIndecomposables_apply, LinearEquiv.symm_apply_apply]

/-- The inverse of the isomorphism `H₁(X; k) ≃ Q₁(X)` is a section of the projection. -/
@[simp]
theorem toIntegralIndecomposables_homologyOneEquivIntegralIndecomposables_symm
    (y : IntegralIndecomposables hϖ X 1) :
    toIntegralIndecomposables hϖ X 1 ((homologyOneEquivIntegralIndecomposables hϖ X).symm y) =
      y := by
  rw [← homologyOneEquivIntegralIndecomposables_apply, LinearEquiv.apply_symm_apply]

/-! ### Functoriality -/

section Map

variable {Y Z : Type w} [TopologicalSpace Y] [HSpace Y] [TopologicalSpace Z] [HSpace Z]

/-- The map `Qₙ(X) → Qₙ(Y)` induced by an H-map `f : X → Y`. -/
def mapIntegralIndecomposables {f : C(X, Y)} (hf : f.IsHMap) (n : ℕ) :
    IntegralIndecomposables hϖ X n →ₗ[k] IntegralIndecomposables hϖ Y n :=
  Submodule.mapQ _ _ (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k k)).map (TopCat.ofHom f)).hom <| by
    obtain rfl | hn := eq_or_ne n 0
    · rw [integralIndecomposablesRelations_zero hϖ Y, Submodule.comap_top]
      exact le_top
    · rw [integralIndecomposablesRelations_of_ne_zero hϖ X hn,
        integralIndecomposablesRelations_of_ne_zero hϖ Y hn]
      exact Submodule.map_le_iff_le_comap.1 (map_integralDecomposables_le hϖ hf n)

/-- The induced map on integral indecomposables sends the class of `x` to the class of `f_* x`. -/
@[simp]
theorem mapIntegralIndecomposables_toIntegralIndecomposables {f : C(X, Y)} (hf : f.IsHMap) (n : ℕ)
    (x : singularHomologyModule k k X n) :
    mapIntegralIndecomposables hϖ hf n (toIntegralIndecomposables hϖ X n x) =
      toIntegralIndecomposables hϖ Y n (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
        (ModuleCat.of k k)).map (TopCat.ofHom f) x) :=
  (rfl)

/-- The identity induces the identity on integral indecomposables. -/
@[simp]
theorem mapIntegralIndecomposables_id (n : ℕ) :
    mapIntegralIndecomposables hϖ (ContinuousMap.isHMap_id X) n = LinearMap.id := by
  simp only [mapIntegralIndecomposables, TopCat.ofHom_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, Submodule.mapQ_id]

/-- The map induced on integral indecomposables by a composite is the composite of the induced
maps. -/
theorem mapIntegralIndecomposables_comp {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsHMap) (hf : f.IsHMap)
    (n : ℕ) :
    mapIntegralIndecomposables hϖ (hg.comp hf) n =
      mapIntegralIndecomposables hϖ hg n ∘ₗ mapIntegralIndecomposables hϖ hf n := by
  simp only [mapIntegralIndecomposables, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp]
  exact Submodule.mapQ_comp ..

/-- Homotopic H-maps induce the same map on integral indecomposables. -/
theorem mapIntegralIndecomposables_eq_of_homotopic {f g : C(X, Y)} (hf : f.IsHMap) (hg : g.IsHMap)
    (h : f.Homotopic g) (n : ℕ) :
    mapIntegralIndecomposables hϖ hf n = mapIntegralIndecomposables hϖ hg n := by
  simp only [mapIntegralIndecomposables,
    ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of k k) n h]

end Map

/-! ### Linear maps out of the indecomposables, and primitive cohomology classes -/

section Lift

variable {M : Type*} [AddCommGroup M] [Module k M] (hM : IsSMulRegular M ϖ) {n : ℕ} (hn : n ≠ 0)

/-- A linear map from `Hₙ(X; k)`, `n ≠ 0`, to a module without `ϖ`-torsion which vanishes on the
products of two classes of positive degree descends to the integral indecomposables: it vanishes on
Bocksteins because they are killed by a power of `ϖ`. -/
def liftIntegralIndecomposables (φ : singularHomologyModule k k X n →ₗ[k] M)
    (hφ : ∀ (p q : ℕ) (h : p + q = n), p ≠ 0 → q ≠ 0 → ∀ (a : singularHomologyModule k k X p)
      (b : singularHomologyModule k k X q), φ (pontryaginMul k k X p q n h a b) = 0) :
    IntegralIndecomposables hϖ X n →ₗ[k] M :=
  Submodule.liftQ _ φ <| by
    rw [integralIndecomposablesRelations_of_ne_zero hϖ X hn, integralDecomposables_le_iff]
    exact ⟨hφ, fun s p q h _ _ a b ↦ LinearMap.mem_ker.2 <|
      TopCat.map_singularHomologyBocksteinOfRegular_eq_zero _ (hM.pow s) _ _ _ _ φ _⟩

/-- The descended map sends the class of `x` to `φ x`. -/
@[simp]
theorem liftIntegralIndecomposables_toIntegralIndecomposables
    (φ : singularHomologyModule k k X n →ₗ[k] M) (hφ) (x : singularHomologyModule k k X n) :
    liftIntegralIndecomposables hϖ hM hn φ hφ (toIntegralIndecomposables hϖ X n x) = φ x :=
  (rfl)

end Lift

section Primitive

variable (X) in
/-- **The primitive cohomology classes** of an H-space `X` in degree `n`, with values in a module
`M`: the classes `c ∈ Hⁿ(X; M)` with `μ^* c = pr₁^* c + pr₂^* c` in `Hⁿ(X × X; M)`, where `μ` is the
multiplication of `X` and `pr₁`, `pr₂` are the projections of `X × X`. -/
def primitiveCohomology (M : ModuleCat.{w} k) (n : ℕ) :
    Submodule k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k M n) :=
  LinearMap.ker ((TopCat.singularCohomologyMap (hmulHom X) n).hom -
    ((TopCat.singularCohomologyMap (fst (TopCat.of X) (TopCat.of X)) n).hom +
      (TopCat.singularCohomologyMap (snd (TopCat.of X) (TopCat.of X)) n).hom))

variable {M : ModuleCat.{w} k} {n : ℕ}
  {c : (TopCat.of X).singularCohomology (ModuleCat.of k k) k M n}

/-- A class `c` is primitive exactly when `μ^* c = pr₁^* c + pr₂^* c`. -/
@[simp]
theorem mem_primitiveCohomology_iff :
    c ∈ primitiveCohomology X M n ↔ TopCat.singularCohomologyMap (hmulHom X) n c =
      TopCat.singularCohomologyMap (fst (TopCat.of X) (TopCat.of X)) n c +
        TopCat.singularCohomologyMap (snd (TopCat.of X) (TopCat.of X)) n c := by
  rw [primitiveCohomology, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.add_apply]

/-- An H-map pulls primitive cohomology classes back to primitive cohomology classes. -/
theorem singularCohomologyMap_mem_primitiveCohomology {Y : Type w} [TopologicalSpace Y] [HSpace Y]
    {f : C(X, Y)} (hf : f.IsHMap)
    {c : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k M n}
    (hc : c ∈ primitiveCohomology Y M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) n c ∈ primitiveCohomology X M n := by
  have hμ := TopCat.Homotopy.congr_singularCohomologyMap (homotopic_hmulHom hf).some
    (ModuleCat.of k k) k M n
  rw [mem_primitiveCohomology_iff] at hc ⊢
  simp only [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp] at hc ⊢
  rw [hμ, TopCat.singularCohomologyMap_comp, CategoryTheory.comp_apply, hc, map_add]
  simp only [← CategoryTheory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.tensorHom_snd]

/-- **A primitive class pairs to zero with products** of two classes of positive degree. -/
theorem singularKronecker_pontryaginMul_eq_zero (hc : c ∈ primitiveCohomology X M n) {p q : ℕ}
    (h : p + q = n) (hp : p ≠ 0) (hq : q ≠ 0)
    (a : singularHomologyModule k k X p) (b : singularHomologyModule k k X q) :
    (TopCat.of X).singularKronecker k n c (pontryaginMul k k X p q n h a b) = 0 := by
  let z : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj
    (TopCat.of X ⊗ TopCat.of X) :=
      TopCat.singularHomologyCrossBilinear k (TopCat.of X) (TopCat.of X) p q n h a b
  have hmul : pontryaginMul k k X p q n h a b =
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map (hmulHom X) z :=
    pontryaginMul_eq_map_singularHomologyCrossBilinear p q n h a b
  -- the maps induced by the projections of `X × X` are by definition those of the morphisms `fst`
  -- and `snd` of the cartesian structure of `TopCat`
  have hfst : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map
      (fst (TopCat.of X) (TopCat.of X)) z = 0 :=
    TopCat.singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero k h hq a b
  have hsnd : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map
      (snd (TopCat.of X) (TopCat.of X)) z = 0 :=
    TopCat.singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero k h hp a b
  rw [hmul, ← CategoryTheory.comp_apply, ← TopCat.singularKronecker_naturality,
    mem_primitiveCohomology_iff.1 hc]
  simp [TopCat.singularKronecker_naturality, hfst, hsnd]

/-- **The pairing of primitive cohomology classes with the integral indecomposables**, for `n ≠ 0`
and values in a module `M` without `ϖ`-torsion: the Kronecker pairing `Hⁿ(X; M) → Hom(Hₙ(X; k), M)`
of a primitive class descends to `Qₙ(X)`. -/
def integralIndecomposablesPairing (hM : IsSMulRegular M ϖ) (hn : n ≠ 0) :
    primitiveCohomology X M n →ₗ[k] IntegralIndecomposables hϖ X n →ₗ[k] M where
  toFun c := liftIntegralIndecomposables hϖ hM hn ((TopCat.of X).singularKronecker k n c.val).hom
    fun _ _ h hp hq a b ↦ singularKronecker_pontryaginMul_eq_zero c.property h hp hq a b
  map_add' c d := by
    ext x
    simp
  map_smul' r c := by
    ext x
    simp

/-- The pairing of a primitive class `c` with the class of `x` is the Kronecker pairing `⟨c, x⟩`. -/
@[simp]
theorem integralIndecomposablesPairing_toIntegralIndecomposables (hM : IsSMulRegular M ϖ)
    (hn : n ≠ 0) (c : primitiveCohomology X M n) (x : singularHomologyModule k k X n) :
    integralIndecomposablesPairing hϖ hM hn c (toIntegralIndecomposables hϖ X n x) =
      (TopCat.of X).singularKronecker k n c.val x :=
  (rfl)

/-- **Naturality of the pairing** in H-maps: `⟨f^* c, y⟩ = ⟨c, f_* y⟩` for a primitive class `c`. -/
theorem integralIndecomposablesPairing_mapIntegralIndecomposables {Y : Type w} [TopologicalSpace Y]
    [HSpace Y] {f : C(X, Y)} (hf : f.IsHMap) (hM : IsSMulRegular M ϖ) (hn : n ≠ 0)
    (c : primitiveCohomology Y M n) (y : IntegralIndecomposables hϖ X n) :
    integralIndecomposablesPairing hϖ hM hn c (mapIntegralIndecomposables hϖ hf n y) =
      integralIndecomposablesPairing hϖ hM hn
        ⟨_, singularCohomologyMap_mem_primitiveCohomology hf c.property⟩ y := by
  obtain ⟨x, rfl⟩ := toIntegralIndecomposables_surjective hϖ X n y
  rw [mapIntegralIndecomposables_toIntegralIndecomposables,
    integralIndecomposablesPairing_toIntegralIndecomposables,
    integralIndecomposablesPairing_toIntegralIndecomposables,
    TopCat.singularKronecker_naturality, CategoryTheory.comp_apply]

end Primitive

/-! ### The Hurewicz map to the indecomposables -/

section Hurewicz

open scoped Topology.Homotopy

variable (x : X) (n : ℕ)

/-- **The Hurewicz map to the integral indecomposables** `πₙ₊₁(X, x) → Qₙ₊₁(X)`: the Hurewicz
homomorphism with coefficients in `k`, evaluated at `1 : k`, followed by the projection from
homology. -/
def hurewiczIntegralIndecomposables :
    Additive (HomotopyGroup (Fin (n + 1)) X x) →+ IntegralIndecomposables hϖ X (n + 1) where
  toFun a := toIntegralIndecomposables hϖ X (n + 1)
    ((HomotopyGroup.hurewiczHom (ModuleCat.of k k) n a).hom (1 : k))
  map_zero' := by rw [map_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  map_add' a b := by rw [map_add, ModuleCat.hom_add, LinearMap.add_apply, map_add]

/-- The Hurewicz map to the integral indecomposables sends `a` to the class of its Hurewicz
class. -/
@[simp]
theorem hurewiczIntegralIndecomposables_apply (a : Additive (HomotopyGroup (Fin (n + 1)) X x)) :
    hurewiczIntegralIndecomposables hϖ x n a = toIntegralIndecomposables hϖ X (n + 1)
      ((HomotopyGroup.hurewicz (ModuleCat.of k k) n a.toMul).hom (1 : k)) :=
  congrArg (fun f ↦ toIntegralIndecomposables hϖ X (n + 1) (ModuleCat.Hom.hom f (1 : k)))
    (HomotopyGroup.hurewiczHom_apply (ModuleCat.of k k) n a)

/-- **Naturality of the Hurewicz map to the integral indecomposables** in based H-maps. -/
theorem mapIntegralIndecomposables_hurewiczIntegralIndecomposables {Y : Type w}
    [TopologicalSpace Y] [HSpace Y] {f : C(X, Y)} (hf : f.IsHMap) {y : Y} (hy : f x = y)
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    mapIntegralIndecomposables hϖ hf (n + 1) (hurewiczIntegralIndecomposables hϖ x n (.ofMul a)) =
      hurewiczIntegralIndecomposables hϖ y n (.ofMul (HomotopyGroup.map f hy a)) := by
  rw [hurewiczIntegralIndecomposables_apply, hurewiczIntegralIndecomposables_apply, toMul_ofMul,
    toMul_ofMul, HomotopyGroup.hurewicz_map, mapIntegralIndecomposables_toIntegralIndecomposables,
    ModuleCat.comp_apply]

/-- The Hurewicz map to the integral indecomposables in degree `n + 2`, extended `k`-linearly:
`k ⊗ πₙ₊₂(X, x) → Qₙ₊₂(X)`. -/
def hurewiczIntegralIndecomposablesBaseChange :
    k ⊗[ℤ] Additive (HomotopyGroup (Fin (n + 2)) X x) →ₗ[k]
      IntegralIndecomposables hϖ X (n + 2) :=
  (hurewiczIntegralIndecomposables hϖ x (n + 1)).toIntLinearMap.liftBaseChange k

/-- The `k`-linear extension sends `r ⊗ a` to `r` times the Hurewicz class of `a`. -/
@[simp]
theorem hurewiczIntegralIndecomposablesBaseChange_tmul (r : k)
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    hurewiczIntegralIndecomposablesBaseChange hϖ x n (r ⊗ₜ a) =
      r • hurewiczIntegralIndecomposables hϖ x (n + 1) a :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The Hurewicz map to the integral indecomposables in degree one, extended `k`-linearly to
`k ⊗ π₁(X, x)ᵃᵇ → Q₁(X)`. When `X` is path-connected its fundamental group is commutative, by the
Eckmann–Hilton argument, so the abelianization is `π₁(X, x)` itself; it is needed for the tensor
product over `ℤ` because away from the component of the unit `π₁(X, x)` can be any group. -/
def hurewiczIntegralIndecomposablesOneBaseChange :
    k ⊗[ℤ] Additive (Group.Abelianization (HomotopyGroup (Fin 1) X x)) →ₗ[k]
      IntegralIndecomposables hϖ X 1 :=
  (MonoidHom.toAdditiveLeft (Group.Abelianization.lift
    (AddMonoidHom.toMultiplicativeRight
      (hurewiczIntegralIndecomposables hϖ x 0)))).toIntLinearMap.liftBaseChange k

/-- The `k`-linear extension in degree one sends `r ⊗ [a]` to `r` times the Hurewicz class of
`a`. -/
@[simp]
theorem hurewiczIntegralIndecomposablesOneBaseChange_tmul (r : k) (a : HomotopyGroup (Fin 1) X x) :
    hurewiczIntegralIndecomposablesOneBaseChange hϖ x (r ⊗ₜ .ofMul (Group.Abelianization.of a)) =
      r • hurewiczIntegralIndecomposables hϖ x 0 (.ofMul a) := by
  simp [hurewiczIntegralIndecomposablesOneBaseChange]

end Hurewicz

end Indecomposables

end TauCeti.HSpace

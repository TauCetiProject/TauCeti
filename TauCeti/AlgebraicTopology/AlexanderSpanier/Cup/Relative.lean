/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Basic
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Relative

import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.AlexanderSpanier.Excision

/-!
# The relative cup product in Alexander–Spanier cohomology

Let `A` be a subspace of a topological space `X` and `Λ` an algebra over a commutative ring `R`.
The cup product `a ⌣ b` of an Alexander–Spanier cochain `a` of `X` with a relative cochain `b` of
`(X, A)` is again a relative cochain: if `b` is represented by a function `ψ` whose restriction to
`A` is locally zero on `A`, then so is the restriction of `φ ⌣ ψ`, since restriction to `A`
commutes with the cup product (`TauCeti.AlexanderSpanier.cochainComplexMap_f_cup`). This defines
the **relative cup product** of cochains `C^p(X; Λ) × C^q(X, A; Λ) → C^{p+q}(X, A; Λ)`
(`TauCeti.AlexanderSpanier.relativeCup`), characterized by
`ι (a ⌣ b) = a ⌣ ι b` for the inclusion `ι : C^*(X, A; Λ) ⟶ C^*(X; Λ)`
(`TauCeti.AlexanderSpanier.relativeCochainComplexι_f_relativeCup`). It inherits from the absolute
cup product the Leibniz rule (`TauCeti.AlexanderSpanier.d_relativeCup`), associativity with the
absolute cup product (`TauCeti.AlexanderSpanier.relativeCup_assoc`), the unit
(`TauCeti.AlexanderSpanier.oneCochain_relativeCup`), and naturality under maps of pairs
(`TauCeti.AlexanderSpanier.relativeCochainComplexMap_f_relativeCup`).

By the Leibniz rule it descends to the **relative cup product in cohomology**

`Hᵖ(X; Λ) × H^q(X, A; Λ) → H^{p+q}(X, A; Λ)`

(`TauCeti.AlexanderSpanier.relativeCohomologyCup`), which makes the relative cohomology of `(X, A)`
a module over the cohomology ring of `X`: it is associative with respect to the absolute cup
product (`TauCeti.AlexanderSpanier.relativeCohomologyCup_assoc`) and the unit class acts as the
identity (`TauCeti.AlexanderSpanier.cohomologyOne_relativeCohomologyCup`). It is compatible with
the absolute cup product along the map `H^*(X, A; Λ) → H^*(X; Λ)`
(`TauCeti.AlexanderSpanier.relativeCohomologyMap_relativeCohomologyCup`), and natural under maps
of pairs `f : (Y, B) → (X, A)`
(`TauCeti.AlexanderSpanier.homologyMap_relativeCochainComplexMap_relativeCohomologyCup`).
Consequently, if `π : X → Y` is continuous and cup product `v ↦ π^* v ⌣ u` with a class
`u ∈ H^K(X, A; Λ)` is a bijection `Hʲ(Y; Λ) → H^{j+K}(X, A; Λ)`, then so is its pullback along a
homotopy equivalence of pairs of compact spaces with closed subspaces
(`TauCeti.AlexanderSpanier.bijective_relativeCohomologyCup_homologyMap_of_homotopicWith`).

The cup product with the relative cochain on the left, `C^p(X, A; Λ) × C^q(X; Λ) → C^{p+q}(X, A; Λ)`
(`TauCeti.AlexanderSpanier.relativeCupRight`), is a relative cochain for the same reason. It
descends to the product `H^p(X, A; Λ) × H^q(X; Λ) → H^{p+q}(X, A; Λ)`
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight`), the right action of the cohomology ring of
`X`: it is associative with respect to the absolute cup product
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_assoc`), natural under maps of pairs, and
has the unit class as right unit
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_cohomologyOne`). For commutative coefficients
it differs from the left action by the Koszul sign
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`).

Combined with excision, naturality shows that the relative cup product `α ⌣ β` vanishes as soon as
`α` restricts to zero on a subset `B` such that the interiors of `A` and `B` cover `X` and `B ∩ A`
is closed in `B`
(`TauCeti.AlexanderSpanier.relativeCohomologyCup_eq_zero_of_cohomologyMap_subtypeVal_eq_zero`):
excision restricts `α ⌣ β` injectively to `(B, B ∩ A)`, where it becomes `α|_B ⌣ β|_B = 0`.

**Cup products vanish on unions.** If `α` restricts to zero on an open set `U` and `β` restricts to
zero on an open set `V`, then `α ⌣ β` restricts to zero on `U ∪ V`
(`TauCeti.AlexanderSpanier.cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero`). A class that
restricts to zero on `U` is represented by a cocycle which is itself locally zero on `U`
(`TauCeti.AlexanderSpanier.exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero`), and the cup
product of a cocycle locally zero on `U` with one locally zero on `V` is locally zero on `U ∪ V`.
Consequently a class which restricts to zero on a clopen set and on its complement is zero
(`TauCeti.AlexanderSpanier.eq_zero_of_cohomologyMap_subtypeVal_eq_zero_of_isClopen`).

**The connecting morphism** `δ : H^q(A; Λ) → H^{q+1}(X, A; Λ)` of the pair is linear over the
cohomology ring of `X` up to sign: `δ(α|_A ⌣ β) = (-1) ^ p α ⌣ δβ` for `α ∈ Hᵖ(X; Λ)`
(`TauCeti.AlexanderSpanier.connectingHom_cohomologyCup`).

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4 and 6.5.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Set.Notation

universe w u v

namespace TauCeti.AlexanderSpanier

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {Λ : Type v} [Ring Λ]
  [Algebra R Λ] (A : Set X)

section Cochain

variable {p q n : ℕ} (h : p + q = n)

/-- The cup product of a cochain with a relative cochain is a relative cochain. -/
private lemma cup_mem_range_relativeCochainComplexι (a : (cochainComplex R X Λ).X p)
    (b : (relativeCochainComplex R Λ A).X q) :
    cup R X Λ p q n h a (((relativeCochainComplexι R Λ A).f q).hom b) ∈
      LinearMap.range ((relativeCochainComplexι R Λ A).f n).hom := by
  have hb : ((restriction R Λ A).f q).hom (((relativeCochainComplexι R Λ A).f q).hom b) = 0 :=
    LinearMap.mem_ker.1 (range_relativeCochainComplexι_f R Λ A q ▸ LinearMap.mem_range_self _ b)
  rw [range_relativeCochainComplexι_f, LinearMap.mem_ker]
  simp [restriction, hb]

variable (R Λ) (p q n) in
/-- The **relative cup product** of Alexander–Spanier cochains
`C^p(X; Λ) × C^q(X, A; Λ) → Cⁿ(X, A; Λ)`, for `p + q = n`: the cup product of a cochain of `X`
with a relative cochain of `(X, A)`, which is again a relative cochain
(`relativeCochainComplexι_f_relativeCup`). -/
def relativeCup :
    (cochainComplex R X Λ).X p →ₗ[R] (relativeCochainComplex R Λ A).X q →ₗ[R]
      (relativeCochainComplex R Λ A).X n :=
  LinearMap.codRestrict₂ ((cup R X Λ p q n h).compl₂ ((relativeCochainComplexι R Λ A).f q).hom)
    ((relativeCochainComplexι R Λ A).f n).hom (relativeCochainComplexι_f_injective R Λ A n)
    (cup_mem_range_relativeCochainComplexι A h)

/-- The relative cup product `a ⌣ b`, viewed as an absolute cochain, is the cup product of `a` with
`b` viewed as an absolute cochain. -/
@[simp]
theorem relativeCochainComplexι_f_relativeCup (a : (cochainComplex R X Λ).X p)
    (b : (relativeCochainComplex R Λ A).X q) :
    ((relativeCochainComplexι R Λ A).f n).hom (relativeCup R Λ A p q n h a b) =
      cup R X Λ p q n h a (((relativeCochainComplexι R Λ A).f q).hom b) :=
  LinearMap.codRestrict₂_apply _ _ _ _ a b

/-- The **Leibniz rule** for the relative cup product:
`δ(a ⌣ b) = δa ⌣ b + (-1) ^ p a ⌣ δb` for a cochain `a` of degree `p`. -/
theorem d_relativeCup (a : (cochainComplex R X Λ).X p) (b : (relativeCochainComplex R Λ A).X q) :
    ((relativeCochainComplex R Λ A).d n (n + 1)).hom (relativeCup R Λ A p q n h a b) =
      relativeCup R Λ A (p + 1) q (n + 1) (by omega) (((cochainComplex R X Λ).d p (p + 1)).hom a)
          b +
        (-1 : ℤ) ^ p • relativeCup R Λ A p (q + 1) (n + 1) (by omega) a
          (((relativeCochainComplex R Λ A).d q (q + 1)).hom b) := by
  apply relativeCochainComplexι_f_injective R Λ A (n + 1)
  simp [← HomologicalComplex.Hom.comm_apply, d_cup]

/-- **Associativity** of the relative cup product with respect to the absolute cup product:
`(a ⌣ b) ⌣ c = a ⌣ (b ⌣ c)` for cochains `a`, `b` of `X` and a relative cochain `c`. -/
theorem relativeCup_assoc {r m l : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l)
    (h₄ : p + l = n) (a : (cochainComplex R X Λ).X p) (b : (cochainComplex R X Λ).X q)
    (c : (relativeCochainComplex R Λ A).X r) :
    relativeCup R Λ A m r n h₂ (cup R X Λ p q m h₁ a b) c =
      relativeCup R Λ A p l n h₄ a (relativeCup R Λ A q r l h₃ b c) := by
  apply relativeCochainComplexι_f_injective R Λ A n
  simp [cup_assoc h₁ h₂ h₃ h₄]

/-- The unit cochain is a unit for the relative cup product. -/
@[simp]
theorem oneCochain_relativeCup (c : (relativeCochainComplex R Λ A).X q) :
    relativeCup R Λ A 0 q q (zero_add q) (oneCochain R X Λ) c = c := by
  apply relativeCochainComplexι_f_injective R Λ A q
  simp

/-- **Naturality** of the relative cup product under maps of pairs `f : (Y, B) → (X, A)`. -/
@[simp]
theorem relativeCochainComplexMap_f_relativeCup {Y : Type u} [TopologicalSpace Y] (B : Set Y)
    (f : C(Y, X)) (hf : Set.MapsTo f B A) (a : (cochainComplex R X Λ).X p)
    (b : (relativeCochainComplex R Λ A).X q) :
    ((relativeCochainComplexMap R Λ A B f hf).f n).hom (relativeCup R Λ A p q n h a b) =
      relativeCup R Λ B p q n h (((cochainComplexMap R Λ f).f p).hom a)
        (((relativeCochainComplexMap R Λ A B f hf).f q).hom b) := by
  apply relativeCochainComplexι_f_injective R Λ B n
  simp

/-- A relative cochain cupped with a cochain is a relative cochain. -/
private lemma cup_mem_range_relativeCochainComplexι' (b : (relativeCochainComplex R Λ A).X p)
    (a : (cochainComplex R X Λ).X q) :
    cup R X Λ p q n h (((relativeCochainComplexι R Λ A).f p).hom b) a ∈
      LinearMap.range ((relativeCochainComplexι R Λ A).f n).hom := by
  have hb : ((restriction R Λ A).f p).hom (((relativeCochainComplexι R Λ A).f p).hom b) = 0 :=
    LinearMap.mem_ker.1 (range_relativeCochainComplexι_f R Λ A p ▸ LinearMap.mem_range_self _ b)
  rw [range_relativeCochainComplexι_f, LinearMap.mem_ker]
  simp [restriction, hb]

variable (R Λ) (p q n) in
/-- The **relative cup product with the relative cochain on the left**
`C^p(X, A; Λ) × C^q(X; Λ) → Cⁿ(X, A; Λ)`, for `p + q = n`: the cup product of a relative cochain
of `(X, A)` with a cochain of `X`, which is again a relative cochain
(`relativeCochainComplexι_f_relativeCupRight`). It is the right action of the cochains of `X` on
the relative cochains; `relativeCup` is the left action. -/
def relativeCupRight :
    (relativeCochainComplex R Λ A).X p →ₗ[R] (cochainComplex R X Λ).X q →ₗ[R]
      (relativeCochainComplex R Λ A).X n :=
  LinearMap.codRestrict₂ ((cup R X Λ p q n h).comp ((relativeCochainComplexι R Λ A).f p).hom)
    ((relativeCochainComplexι R Λ A).f n).hom (relativeCochainComplexι_f_injective R Λ A n)
    (cup_mem_range_relativeCochainComplexι' A h)

/-- The relative cup product `b ⌣ a`, viewed as an absolute cochain, is the cup product of `b`
viewed as an absolute cochain with `a`. -/
@[simp]
theorem relativeCochainComplexι_f_relativeCupRight (b : (relativeCochainComplex R Λ A).X p)
    (a : (cochainComplex R X Λ).X q) :
    ((relativeCochainComplexι R Λ A).f n).hom (relativeCupRight R Λ A p q n h b a) =
      cup R X Λ p q n h (((relativeCochainComplexι R Λ A).f p).hom b) a :=
  LinearMap.codRestrict₂_apply _ _ _ _ b a

/-- The **Leibniz rule** for the relative cup product with the relative cochain on the left:
`δ(b ⌣ a) = δb ⌣ a + (-1) ^ p b ⌣ δa` for a relative cochain `b` of degree `p`. -/
theorem d_relativeCupRight (b : (relativeCochainComplex R Λ A).X p)
    (a : (cochainComplex R X Λ).X q) :
    ((relativeCochainComplex R Λ A).d n (n + 1)).hom (relativeCupRight R Λ A p q n h b a) =
      relativeCupRight R Λ A (p + 1) q (n + 1) (by omega)
          (((relativeCochainComplex R Λ A).d p (p + 1)).hom b) a +
        (-1 : ℤ) ^ p • relativeCupRight R Λ A p (q + 1) (n + 1) (by omega) b
          (((cochainComplex R X Λ).d q (q + 1)).hom a) := by
  apply relativeCochainComplexι_f_injective R Λ A (n + 1)
  simp [← HomologicalComplex.Hom.comm_apply, d_cup]

/-- **Associativity** of the relative cup product with the relative cochain on the left with
respect to the absolute cup product: `(c ⌣ a) ⌣ b = c ⌣ (a ⌣ b)` for a relative cochain `c` of
`(X, A)` and cochains `a`, `b` of `X`. -/
theorem relativeCupRight_assoc {r m l : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l)
    (h₄ : p + l = n) (c : (relativeCochainComplex R Λ A).X p) (a : (cochainComplex R X Λ).X q)
    (b : (cochainComplex R X Λ).X r) :
    relativeCupRight R Λ A m r n h₂ (relativeCupRight R Λ A p q m h₁ c a) b =
      relativeCupRight R Λ A p l n h₄ c (cup R X Λ q r l h₃ a b) := by
  apply relativeCochainComplexι_f_injective R Λ A n
  simp [cup_assoc h₁ h₂ h₃ h₄]

/-- **Naturality** of the relative cup product with the relative cochain on the left under maps of
pairs `f : (Y, B) → (X, A)`. -/
@[simp]
theorem relativeCochainComplexMap_f_relativeCupRight {Y : Type u} [TopologicalSpace Y]
    (B : Set Y) (f : C(Y, X)) (hf : Set.MapsTo f B A) (c : (relativeCochainComplex R Λ A).X p)
    (a : (cochainComplex R X Λ).X q) :
    ((relativeCochainComplexMap R Λ A B f hf).f n).hom (relativeCupRight R Λ A p q n h c a) =
      relativeCupRight R Λ B p q n h (((relativeCochainComplexMap R Λ A B f hf).f p).hom c)
        (((cochainComplexMap R Λ f).f q).hom a) := by
  apply relativeCochainComplexι_f_injective R Λ B n
  simp

/-- The unit cochain is a right unit for the relative cup product with the relative cochain on the
left. -/
@[simp]
theorem relativeCupRight_oneCochain (c : (relativeCochainComplex R Λ A).X p) :
    relativeCupRight R Λ A p 0 p (add_zero p) c (oneCochain R X Λ) = c := by
  apply relativeCochainComplexι_f_injective R Λ A p
  simp

end Cochain

section Cohomology

variable (R Λ) in
/-- The **relative cup product in Alexander–Spanier cohomology**
`Hᵖ(X; Λ) × H^q(X, A; Λ) → Hⁿ(X, A; Λ)`, for `p + q = n`: the class of the relative cup product of
representing cocycles (`relativeCohomologyCup_homologyπ`). -/
def relativeCohomologyCup (p q n : ℕ) (h : p + q = n) :
    cohomology R X Λ p →ₗ[R] relativeCohomology R Λ A q →ₗ[R] relativeCohomology R Λ A n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (relativeCup R Λ A)
    (fun _ _ _ h a b ↦ d_relativeCup A h a b) p q n h

variable (R Λ) in
/-- The relative cup product in cohomology is the product on cohomology induced by the relative
cup product of cochains. -/
theorem relativeCohomologyCup_def (p q n : ℕ) (h : p + q = n) :
    relativeCohomologyCup R Λ A p q n h =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (relativeCup R Λ A)
        (fun _ _ _ h a b ↦ d_relativeCup A h a b) p q n h :=
  (rfl)

/-- The relative cup product of the classes of two cocycles is the class of their relative cup
product. -/
@[simp]
theorem relativeCohomologyCup_homologyπ {p q n : ℕ} (h : p + q = n)
    (a : (cochainComplex R X Λ).cycles p) (b : (relativeCochainComplex R Λ A).cycles q) :
    relativeCohomologyCup R Λ A p q n h (((cochainComplex R X Λ).homologyπ p).hom a)
        (((relativeCochainComplex R Λ A).homologyπ q).hom b) =
      ((relativeCochainComplex R Λ A).homologyπ n).hom
        (TauCeti.CochainComplex.moduleCatCyclesMap₂ (relativeCup R Λ A)
          (fun _ _ _ h a b ↦ d_relativeCup A h a b) p q n h a b) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ p q n h a b

/-- The map `H^*(X, A; Λ) → H^*(X; Λ)` intertwines the relative and the absolute cup products:
`j (α ⌣ β) = α ⌣ j β`. -/
@[simp]
theorem relativeCohomologyMap_relativeCohomologyCup {p q n : ℕ} (h : p + q = n)
    (α : cohomology R X Λ p) (β : relativeCohomology R Λ A q) :
    (relativeCohomologyMap R Λ A n).hom (relativeCohomologyCup R Λ A p q n h α β) =
      cohomologyCup R X Λ p q n h α ((relativeCohomologyMap R Λ A q).hom β) := by
  have := TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _
    (fun _ _ _ h a b ↦ d_relativeCup A h a b) (cup R X Λ) (fun _ _ _ h a b ↦ d_cup h a b)
    (𝟙 _) (relativeCochainComplexι R Λ A) (relativeCochainComplexι R Λ A)
    (fun _ _ _ h a b ↦ relativeCochainComplexι_f_relativeCup A h a b) p q n h α β
  rwa [homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply, ← cohomologyCup_def] at this

/-- **Associativity** of the relative cup product in cohomology with respect to the absolute cup
product: `(α ⌣ β) ⌣ γ = α ⌣ (β ⌣ γ)` for `α`, `β` in the cohomology of `X` and `γ` in the relative
cohomology of `(X, A)`. -/
theorem relativeCohomologyCup_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n)
    (h₃ : q + r = l) (h₄ : p + l = n) (α : cohomology R X Λ p) (β : cohomology R X Λ q)
    (γ : relativeCohomology R Λ A r) :
    relativeCohomologyCup R Λ A m r n h₂ (cohomologyCup R X Λ p q m h₁ α β) γ =
      relativeCohomologyCup R Λ A p l n h₄ α (relativeCohomologyCup R Λ A q r l h₃ β γ) := by
  rw [cohomologyCup_def]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (relativeCup_assoc A h₁ h₂ h₃ h₄) α β γ

/-- The unit class is a unit for the relative cup product in cohomology. -/
@[simp]
theorem cohomologyOne_relativeCohomologyCup {q : ℕ} (γ : relativeCohomology R Λ A q) :
    relativeCohomologyCup R Λ A 0 q q (zero_add q) (cohomologyOne R X Λ) γ = γ := by
  rw [cohomologyOne_def]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_left _ _ _ d_oneCochain
    (oneCochain_relativeCup A) γ

/-- **Naturality** of the relative cup product in cohomology under maps of pairs
`f : (Y, B) → (X, A)`: `f^* (α ⌣ β) = f^* α ⌣ f^* β`. -/
@[simp]
theorem homologyMap_relativeCochainComplexMap_relativeCohomologyCup {Y : Type u}
    [TopologicalSpace Y] (B : Set Y) (f : C(Y, X)) (hf : Set.MapsTo f B A) {p q n : ℕ}
    (h : p + q = n) (α : cohomology R X Λ p) (β : relativeCohomology R Λ A q) :
    (homologyMap (relativeCochainComplexMap R Λ A B f hf) n).hom
        (relativeCohomologyCup R Λ A p q n h α β) =
      relativeCohomologyCup R Λ B p q n h ((cohomologyMap R Λ f p).hom α)
        ((homologyMap (relativeCochainComplexMap R Λ A B f hf) q).hom β) :=
  TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _
    (fun _ _ _ h a b ↦ d_relativeCup B h a b) _ _ _
    (fun _ _ _ h a b ↦ relativeCochainComplexMap_f_relativeCup A h B f hf a b) p q n h α β

variable (R Λ) in
/-- The **relative cup product in cohomology with the relative class on the left**
`Hᵖ(X, A; Λ) × H^q(X; Λ) → Hⁿ(X, A; Λ)`, for `p + q = n`: the class of the relative cup product of
representing cocycles (`relativeCohomologyCupRight_homologyπ`). For commutative coefficients it
differs from `relativeCohomologyCup` by the Koszul sign
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`). -/
def relativeCohomologyCupRight (p q n : ℕ) (h : p + q = n) :
    relativeCohomology R Λ A p →ₗ[R] cohomology R X Λ q →ₗ[R] relativeCohomology R Λ A n :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂ (relativeCupRight R Λ A)
    (fun _ _ _ h b a ↦ d_relativeCupRight A h b a) p q n h

variable (R Λ) in
/-- The relative cup product in cohomology with the relative class on the left is the product on
cohomology induced by the corresponding product of cochains. -/
theorem relativeCohomologyCupRight_def (p q n : ℕ) (h : p + q = n) :
    relativeCohomologyCupRight R Λ A p q n h =
      TauCeti.CochainComplex.moduleCatHomologyMap₂ (relativeCupRight R Λ A)
        (fun _ _ _ h b a ↦ d_relativeCupRight A h b a) p q n h :=
  (rfl)

/-- The relative cup product, with the relative class on the left, of the classes of two cocycles
is the class of their relative cup product. -/
@[simp]
theorem relativeCohomologyCupRight_homologyπ {p q n : ℕ} (h : p + q = n)
    (b : (relativeCochainComplex R Λ A).cycles p) (a : (cochainComplex R X Λ).cycles q) :
    relativeCohomologyCupRight R Λ A p q n h (((relativeCochainComplex R Λ A).homologyπ p).hom b)
        (((cochainComplex R X Λ).homologyπ q).hom a) =
      ((relativeCochainComplex R Λ A).homologyπ n).hom
        (TauCeti.CochainComplex.moduleCatCyclesMap₂ (relativeCupRight R Λ A)
          (fun _ _ _ h b a ↦ d_relativeCupRight A h b a) p q n h b a) :=
  TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ _ _ p q n h b a

/-- The map `H^*(X, A; Λ) → H^*(X; Λ)` intertwines the relative and the absolute cup products:
`j (β ⌣ α) = j β ⌣ α`. -/
@[simp]
theorem relativeCohomologyMap_relativeCohomologyCupRight {p q n : ℕ} (h : p + q = n)
    (β : relativeCohomology R Λ A p) (α : cohomology R X Λ q) :
    (relativeCohomologyMap R Λ A n).hom (relativeCohomologyCupRight R Λ A p q n h β α) =
      cohomologyCup R X Λ p q n h ((relativeCohomologyMap R Λ A p).hom β) α := by
  have := TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _
    (fun _ _ _ h b a ↦ d_relativeCupRight A h b a) (cup R X Λ) (fun _ _ _ h a b ↦ d_cup h a b)
    (relativeCochainComplexι R Λ A) (𝟙 _) (relativeCochainComplexι R Λ A)
    (fun _ _ _ h b a ↦ relativeCochainComplexι_f_relativeCupRight A h b a) p q n h β α
  rwa [homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply, ← cohomologyCup_def] at this

/-- **Associativity** of the relative cup product in cohomology with the relative class on the
left with respect to the absolute cup product: `(γ ⌣ α) ⌣ β = γ ⌣ (α ⌣ β)` for `γ` in the
relative cohomology of `(X, A)` and `α`, `β` in the cohomology of `X`. -/
theorem relativeCohomologyCupRight_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n)
    (h₃ : q + r = l) (h₄ : p + l = n) (γ : relativeCohomology R Λ A p) (α : cohomology R X Λ q)
    (β : cohomology R X Λ r) :
    relativeCohomologyCupRight R Λ A m r n h₂ (relativeCohomologyCupRight R Λ A p q m h₁ γ α) β =
      relativeCohomologyCupRight R Λ A p l n h₄ γ (cohomologyCup R X Λ q r l h₃ α β) := by
  rw [cohomologyCup_def]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (relativeCupRight_assoc A h₁ h₂ h₃ h₄) γ α β

/-- **Naturality** of the relative cup product in cohomology with the relative class on the left
under maps of pairs `f : (Y, B) → (X, A)`: `f^* (β ⌣ α) = f^* β ⌣ f^* α`. -/
@[simp]
theorem homologyMap_relativeCochainComplexMap_relativeCohomologyCupRight {Y : Type u}
    [TopologicalSpace Y] (B : Set Y) (f : C(Y, X)) (hf : Set.MapsTo f B A) {p q n : ℕ}
    (h : p + q = n) (β : relativeCohomology R Λ A p) (α : cohomology R X Λ q) :
    (homologyMap (relativeCochainComplexMap R Λ A B f hf) n).hom
        (relativeCohomologyCupRight R Λ A p q n h β α) =
      relativeCohomologyCupRight R Λ B p q n h
        ((homologyMap (relativeCochainComplexMap R Λ A B f hf) p).hom β)
        ((cohomologyMap R Λ f q).hom α) :=
  TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _
    (fun _ _ _ h b a ↦ d_relativeCupRight B h b a) _ _ _
    (fun _ _ _ h b a ↦ relativeCochainComplexMap_f_relativeCupRight A h B f hf b a) p q n h β α

/-- The unit class is a right unit for the relative cup product in cohomology with the relative
class on the left. -/
@[simp]
theorem relativeCohomologyCupRight_cohomologyOne {p : ℕ} (γ : relativeCohomology R Λ A p) :
    relativeCohomologyCupRight R Λ A p 0 p (add_zero p) γ (cohomologyOne R X Λ) = γ := by
  rw [cohomologyOne_def]
  exact TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_right _ _ _ d_oneCochain
    (relativeCupRight_oneCochain A) γ

variable {A} in
/-- **Shifted cup modules transport along homotopy equivalences of pairs.** Let
`f : (X', A') → (X, A)` be a homotopy equivalence of pairs of compact spaces with closed
subspaces, let `π : X → Y` be continuous, and let `u ∈ H^K(X, A; Λ)` be such that
`v ↦ π^* v ⌣ u` is a bijection `Hʲ(Y; Λ) → H^{j+K}(X, A; Λ)`. Then
`v ↦ (π ∘ f)^* v ⌣ f^* u` is a bijection `Hʲ(Y; Λ) → H^{j+K}(X', A'; Λ)`. -/
theorem bijective_relativeCohomologyCup_homologyMap_of_homotopicWith {Y X' : Type u}
    [TopologicalSpace Y] [TopologicalSpace X'] [CompactSpace X] [CompactSpace X'] {A' : Set X'}
    (hA : IsClosed A) (hA' : IsClosed A') {f : C(X', X)} {g : C(X, X')} (hf : Set.MapsTo f A' A)
    (hg : Set.MapsTo g A A')
    (hgf : (g.comp f).HomotopicWith (ContinuousMap.id X') fun k ↦ Set.MapsTo k A' A')
    (hfg : (f.comp g).HomotopicWith (ContinuousMap.id X) fun k ↦ Set.MapsTo k A A)
    (π : C(X, Y)) {K : ℕ} (u : relativeCohomology R Λ A K) {j : ℕ}
    (hu : Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u) :
    Function.Bijective fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A' j K (j + K) rfl ((cohomologyMap R Λ (π.comp f) j).hom v)
        ((homologyMap (relativeCochainComplexMap R Λ A A' f hf) K).hom u) := by
  have key : (fun v : cohomology R Y Λ j ↦
      relativeCohomologyCup R Λ A' j K (j + K) rfl ((cohomologyMap R Λ (π.comp f) j).hom v)
        ((homologyMap (relativeCochainComplexMap R Λ A A' f hf) K).hom u)) =
      (homologyMap (relativeCochainComplexMap R Λ A A' f hf) (j + K)).hom ∘ fun v ↦
        relativeCohomologyCup R Λ A j K (j + K) rfl ((cohomologyMap R Λ π j).hom v) u := by
    funext v
    rw [Function.comp_apply, homologyMap_relativeCochainComplexMap_relativeCohomologyCup,
      cohomologyMap_comp_apply]
  have : IsIso (homologyMap (relativeCochainComplexMap R Λ A A' f hf) (j + K)) := by
    rw [← relativeCohomologyIsoOfHomotopicWith_hom (R := R) (M := Λ) hA' hA hf hg hgf hfg]
    infer_instance
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso _).comp hu

/-- **The relative cup product vanishes by excision.** Let `A` and `B` be subsets of `X` whose
interiors cover `X`, with `B ∩ A` closed in `B` (for instance, `A` closed). If a class `α` of
`Hᵖ(X; Λ)` restricts to zero on `B`, then `α ⌣ β = 0` in `Hⁿ(X, A; Λ)` for every class `β` of
`H^q(X, A; Λ)`. -/
theorem relativeCohomologyCup_eq_zero_of_cohomologyMap_subtypeVal_eq_zero {B : Set X}
    (hA : IsClosed (B ↓∩ A)) (hAB : interior A ∪ interior B = Set.univ) {p q n : ℕ}
    (h : p + q = n) {α : cohomology R X Λ p}
    (hα : (cohomologyMap R Λ (ContinuousMap.subtypeVal B) p).hom α = 0)
    (β : relativeCohomology R Λ A q) : relativeCohomologyCup R Λ A p q n h α β = 0 := by
  refine (injective_iff_map_eq_zero (excisionIso R Λ hA hAB n).hom.hom).1
    ((ModuleCat.mono_iff_injective _).1 inferInstance) _ ?_
  rw [excisionIso_hom]
  exact (homologyMap_relativeCochainComplexMap_relativeCohomologyCup A (B ↓∩ A)
    (ContinuousMap.subtypeVal B) (fun _ h ↦ h) h α β).trans (by rw [hα, LinearMap.map_zero₂])

end Cohomology

/-! ### The connecting morphism -/

section Connecting

/-- **The connecting morphism is linear over the cohomology of `X`**, up to the Koszul sign:
`δ(α|_A ⌣ β) = (-1) ^ p α ⌣ δβ` for `α ∈ Hᵖ(X; Λ)` and `β ∈ H^q(A; Λ)`. -/
theorem connectingHom_cohomologyCup {p q n : ℕ} (h : p + q = n) (α : cohomology R X Λ p)
    (β : cohomology R A Λ q) :
    (connectingHom R Λ A n).hom (cohomologyCup R A Λ p q n h
        ((cohomologyMap R Λ (ContinuousMap.subtypeVal A) p).hom α) β) =
      (-1 : ℤ) ^ p • relativeCohomologyCup R Λ A p (q + 1) (n + 1) (by omega) α
        ((connectingHom R Λ A q).hom β) := by
  -- On cochains, if `x` lifts a cocycle `b` of `A`, then `a ⌣ x` lifts `a|_A ⌣ b`, and the Leibniz
  -- rule gives `δ(a ⌣ x) = (-1) ^ p a ⌣ δx` for a cocycle `a`.
  obtain ⟨a, rfl⟩ := (cochainComplex R X Λ).moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := (cochainComplex R A Λ).moduleCat_homologyπ_surjective q β
  obtain ⟨x, hx⟩ := restriction_f_surjective R Λ A q (((cochainComplex R A Λ).iCycles q).hom b)
  -- The coboundary of the lift `x` of `b` vanishes on `A`, so it is a relative cocycle `y`.
  obtain ⟨y, hy⟩ : ((cochainComplex R X Λ).d q (q + 1)).hom x ∈
      LinearMap.range ((relativeCochainComplexι R Λ A).f (q + 1)).hom := by
    rw [range_relativeCochainComplexι_f, LinearMap.mem_ker, ← Hom.comm_apply, hx]
    simp
  have hdy : ((relativeCochainComplex R Λ A).d (q + 1) (q + 2)).hom y = 0 := by
    apply relativeCochainComplexι_f_injective R Λ A (q + 2)
    rw [← Hom.comm_apply, hy, ← ConcreteCategory.comp_apply, d_comp_d]
    simp
  set z := (relativeCochainComplex R Λ A).moduleCatCyclesMk y (q + 2) (by simp) hdy
  have hz : ((relativeCochainComplex R Λ A).iCycles (q + 1)).hom z = y :=
    iCycles_moduleCatCyclesMk _ _ _ _ _ _
  rw [connectingHom_homologyπ b x hx z (by rw [hz, hy]), moduleCat_homologyMap_homologyπ,
    cohomologyCup_homologyπ, relativeCohomologyCup_homologyπ, ← map_zsmul]
  refine connectingHom_homologyπ _ (cup R X Λ p q n h (((cochainComplex R X Λ).iCycles p).hom a) x)
    ?_ _ ?_
  · rw [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, moduleCat_iCycles_cyclesMap_apply,
      ← hx]
    exact cochainComplexMap_f_cup h _ _ _
  · subst h
    rw [d_cup]
    simp [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, hz, hy]
end Connecting

/-! ### Cup products vanish on unions -/

section Union

/-- **Cup products vanish on unions.** If a class `α` restricts to zero on an open set `U` and a
class `β` restricts to zero on an open set `V`, then their cup product `α ⌣ β` restricts to zero
on `U ∪ V`. -/
theorem cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) {p q n : ℕ} (h : p + q = n) {α : cohomology R X Λ p}
    {β : cohomology R X Λ q} (hα : (cohomologyMap R Λ (ContinuousMap.subtypeVal U) p).hom α = 0)
    (hβ : (cohomologyMap R Λ (ContinuousMap.subtypeVal V) q).hom β = 0) :
    (cohomologyMap R Λ (ContinuousMap.subtypeVal (U ∪ V)) n).hom
      (cohomologyCup R X Λ p q n h α β) = 0 := by
  obtain ⟨z, φ, rfl, hzφ, hφ⟩ := exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero α hα
  obtain ⟨w, ψ, rfl, hwψ, hψ⟩ := exists_isLocallyZero_restrict_of_cohomologyMap_eq_zero β hβ
  rw [cohomologyCup_homologyπ, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  -- The restriction of the product cocycle is already zero as a cochain on `U ∪ V`.
  have hzw : ((cochainComplex R X Λ).iCycles n).hom
      (TauCeti.CochainComplex.moduleCatCyclesMap₂ (cup R X Λ) (fun _ _ _ h a b ↦ d_cup h a b)
        p q n h z w) =
        cochainClass R X Λ n fun y ↦ φ (y ∘ Fin.castLE (by omega)) *
          ψ (y ∘ fun i ↦ Fin.cast (by omega) (Fin.natAdd p i)) := by
    rw [TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂, hzφ, hwψ, cup_cochainClass]
  suffices hc : (HomologicalComplex.cyclesMap
      (cochainComplexMap R Λ (ContinuousMap.subtypeVal (U ∪ V))) n).hom
        (TauCeti.CochainComplex.moduleCatCyclesMap₂ (cup R X Λ) (fun _ _ _ h a b ↦ d_cup h a b)
          p q n h z w) = 0 by
    rw [hc, map_zero]
  refine HomologicalComplex.moduleCat_iCycles_injective (cochainComplex R (U ∪ V : Set X) Λ) n ?_
  rw [iCycles_cyclesMap_apply_of_eq_cochainClass _ hzw, map_zero, cochainClass_eq_zero_iff]
  refine isLocallyZero_iff.2 fun x ↦ ?_
  rcases x.property with hxU | hxV
  · obtain ⟨N, hN, hφN⟩ := exists_mem_nhds_of_isLocallyZero_restrict (hU.mem_nhds hxU) hφ
    refine ⟨Subtype.val ⁻¹' N, continuous_subtypeVal.continuousAt.preimage_mem_nhds hN,
      fun y hy ↦ ?_⟩
    exact mul_eq_zero_of_left (hφN _ fun i ↦ hy _) _
  · obtain ⟨N, hN, hψN⟩ := exists_mem_nhds_of_isLocallyZero_restrict (hV.mem_nhds hxV) hψ
    refine ⟨Subtype.val ⁻¹' N, continuous_subtypeVal.continuousAt.preimage_mem_nhds hN,
      fun y hy ↦ ?_⟩
    exact mul_eq_zero_of_right _ (hψN _ fun i ↦ hy _)


/-- **A class is determined by its restrictions to a clopen set and its complement.** If a class
restricts to zero on a clopen set `U` and on its complement, then it is zero. -/
theorem eq_zero_of_cohomologyMap_subtypeVal_eq_zero_of_isClopen {U : Set X} (hU : IsClopen U)
    {n : ℕ} {c : cohomology R X Λ n}
    (hcU : (cohomologyMap R Λ (ContinuousMap.subtypeVal U) n).hom c = 0)
    (hcU' : (cohomologyMap R Λ (ContinuousMap.subtypeVal Uᶜ) n).hom c = 0) : c = 0 := by
  classical
  -- The class `χ` of the characteristic function of `U` vanishes on `Uᶜ`, and `1 - χ` on `U`.
  set χ : cohomology R X Λ 0 := (cohomologyZeroIso R X Λ).inv.hom (LocallyConstant.charFn Λ hU)
  have hχ : (cohomologyMap R Λ (ContinuousMap.subtypeVal Uᶜ) 0).hom χ = 0 := by
    have : (LocallyConstant.charFn Λ hU).comap (ContinuousMap.subtypeVal Uᶜ) = 0 := by
      ext z
      simp [LocallyConstant.coe_charFn, Set.indicator_of_notMem z.property]
    rw [cohomologyMap_cohomologyZeroIso_inv_apply, this, map_zero]
  have hχ' : (cohomologyMap R Λ (ContinuousMap.subtypeVal U) 0).hom (cohomologyOne R X Λ - χ) =
      0 := by
    have : (1 - LocallyConstant.charFn Λ hU).comap (ContinuousMap.subtypeVal U) = 0 := by
      ext z
      simp [LocallyConstant.sub_apply, LocallyConstant.coe_charFn]
    rw [← cohomologyZeroIso_inv_one (R := R), ← map_sub, cohomologyMap_cohomologyZeroIso_inv_apply,
      this, map_zero]
  -- So `c = c ⌣ χ + c ⌣ (1 - χ)` is a sum of two cup products vanishing on `U ∪ Uᶜ`.
  have huniv : (Set.univ : Set X) ⊆ U ∪ Uᶜ := by simp
  have h₁ := cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ huniv
    (cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero hU.isOpen hU.isClosed.isOpen_compl
      (add_zero n) hcU hχ)
  have h₂ := cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ (Set.union_comm U Uᶜ ▸ huniv)
    (cohomologyMap_subtypeVal_union_cohomologyCup_eq_zero hU.isClosed.isOpen_compl hU.isOpen
      (add_zero n) hcU' hχ')
  rw [cohomologyMap_subtypeVal_univ_apply_eq_zero_iff] at h₁ h₂
  rw [← cohomologyCup_cohomologyOne (R := R) c, ← sub_add_cancel (cohomologyOne R X Λ) χ, map_add,
    h₁, h₂, add_zero]

end Union

end TauCeti.AlexanderSpanier

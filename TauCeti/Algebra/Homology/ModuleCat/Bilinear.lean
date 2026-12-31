/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# Products on the cohomology of cochain complexes of modules

Let `K₁`, `K₂` and `K₀` be `ℕ`-indexed cochain complexes of modules over a commutative ring `R`,
and let `μ p q n h : K₁ᵖ → K₂^q → K₀ⁿ`, for `h : p + q = n`, be a family of bilinear maps obeying
the **Leibniz rule**

`d (μ a b) = μ (d a) b + (-1) ^ p μ a (d b)`  for `a` of degree `p`.

Such families are the products of cochains: cup products of singular, Čech or Hochschild cochains,
and the multiplication of a differential graded algebra. The Leibniz rule makes the product of two
cocycles a cocycle (`TauCeti.CochainComplex.moduleCatCyclesMap₂`), and the product of a coboundary
and a cocycle, in either order, a coboundary. So the product descends to an `R`-bilinear map
`Hᵖ(K₁) × H^q(K₂) → Hⁿ(K₀)` on cohomology (`TauCeti.CochainComplex.moduleCatHomologyMap₂`),
computed on classes of cocycles by the product of representatives
(`TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ`). Associativity, units and graded
commutativity of products of cochains pass to the products on cohomology, and cochain maps which
intertwine two such products intertwine the products on cohomology
(`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂`), as do cochain maps intertwining them
up to coboundaries on cocycles, as provided by a cochain homotopy
(`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range`). Associativity up
to coboundaries on cocycles, as provided by an associativity homotopy, is enough for associativity
on cohomology (`TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc_of_sub_mem_range`), and
commutativity up to coboundaries on cocycles, as provided by a commutativity homotopy such as
Steenrod's cup-one product, for commutativity on cohomology
(`TauCeti.CochainComplex.moduleCatHomologyMap₂_comm_of_sub_mem_range`).

Connecting maps of short exact sequences are derivations of compatible products
(`TauCeti.CochainComplex.δ_moduleCatHomologyMap₂`). If a product of the middle terms of three
short exact sequences `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` induces a product of the quotients, and its
products with elements of the kernels lie in the kernel, then

`δ (x y) = (δ x) y + (-1)ᵖ x (δ y)`  for `x` of degree `p`.

Two cases of this are the Leibniz rule for the Bockstein homomorphism of a sequence of
coefficients, and the Leibniz rule for the differential `d₁` of the spectral sequence of a
multiplicatively filtered complex `K`, which is the connecting map of the sequence
`0 ⟶ F^(s+1) K / F^(s+2) K ⟶ F^s K / F^(s+2) K ⟶ F^s K / F^(s+1) K ⟶ 0`.

## Main definitions

* `TauCeti.CochainComplex.moduleCatCyclesMap₂`: the product of cocycles.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂`: the product on cohomology.

## Main results

* `TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂`: the product of cocycles is the product of
  the underlying cochains.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ`: the product of the classes of two
  cocycles is the class of their product.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk`: the same for cocycles
  given as elements of the cochain modules.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_moduleCatKerHomologyClass`: the same for cocycles
  given as elements of the kernels of the differentials.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_left_eq_homologyMap`,
  `TauCeti.CochainComplex.moduleCatHomologyMap₂_right_eq_homologyMap`: when multiplying cocycles by
  a `0`-cocycle is a cochain map, multiplying by its class is the induced map on cohomology.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_left`,
  `TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_right`: the class of a `0`-cocycle which is a
  unit for the product of cochains is a unit for the product on cohomology.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc`: associativity of products of cochains gives
  associativity of the products on cohomology.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc_of_sub_mem_range`: so does associativity up
  to coboundaries on cocycles.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_comm`: two products of cochains related by
  `μ' b a = c • μ a b` induce products on cohomology related in the same way.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_comm_of_sub_mem_range`: so does that relation up
  to coboundaries on cocycles.
* `TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂`: naturality under cochain maps
  intertwining the products.
* `TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range`: so does naturality
  up to coboundaries on cocycles.
* `TauCeti.CochainComplex.δ_moduleCatHomologyMap₂`: the connecting map of a short exact sequence
  is a derivation of compatible products.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Lemma 3.6 (the coboundary of a cup product).
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14, whose differentials are
  derivations.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace TauCeti.CochainComplex

variable {R : Type u} [CommRing R] {K₁ K₂ K₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₀.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))

include hμ in
/-- The product of two cocycles is a cocycle. -/
private lemma d_apply_μ_iCycles {p q n : ℕ} (h : p + q = n) (a : K₁.cycles p) (b : K₂.cycles q) :
    (K₀.d n (n + 1)).hom (μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b)) = 0 := by
  rw [hμ]
  simp

/-- **The product of cocycles**: for a family of products obeying the Leibniz rule, the product of
the underlying cochains of two cocycles, as a cocycle. -/
def moduleCatCyclesMap₂ (p q n : ℕ) (h : p + q = n) :
    K₁.cycles p →ₗ[R] K₂.cycles q →ₗ[R] K₀.cycles n :=
  LinearMap.mk₂ R
    (fun a b ↦ K₀.moduleCatCyclesMk (μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b))
      (n + 1) (by simp) (d_apply_μ_iCycles μ hμ h a b))
    (fun a a' b ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun r a b ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun a b b' ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun r a b ↦ K₀.moduleCat_iCycles_injective n (by simp))

/-- On underlying cochains, the product of cocycles is the product of cochains. -/
@[simp]
theorem iCycles_moduleCatCyclesMap₂ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    (K₀.iCycles n).hom (moduleCatCyclesMap₂ μ hμ p q n h a b) =
      μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) := by
  simp [moduleCatCyclesMap₂]

include hμ in
/-- A coboundary times a cocycle has zero class. -/
private lemma homologyπ_moduleCatCyclesMap₂_toCycles_left {p q n : ℕ} (h : p + q = n) (i : ℕ)
    (y : K₁.X i) (b : K₂.cycles q) :
    (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ p q n h ((K₁.toCycles i p).hom y) b) = 0 := by
  by_cases hip : (ComplexShape.up ℕ).Rel i p
  · obtain rfl : i + 1 = p := hip
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i + q, by omega⟩
    -- by the Leibniz rule, `d y ⌣ b = d (y ⌣ b)`
    have key : moduleCatCyclesMap₂ μ hμ (i + 1) q (m + 1) h ((K₁.toCycles i (i + 1)).hom y) b =
        (K₀.toCycles m (m + 1)).hom (μ i q m (by omega) y ((K₂.iCycles q).hom b)) := by
      apply K₀.moduleCat_iCycles_injective
      have hd := hμ i q m (by omega) y ((K₂.iCycles q).hom b)
      simp only [moduleCat_d_iCycles_apply, map_zero, smul_zero, add_zero] at hd
      simp [hd]
    rw [key]
    exact (K₀.moduleCat_homologyπ_eq_zero_iff (m := m) (by simp) _).2 ⟨_, rfl⟩
  · rw [K₁.toCycles_eq_zero hip]
    simp

include hμ in
/-- A cocycle times a coboundary has zero class. -/
private lemma homologyπ_moduleCatCyclesMap₂_toCycles_right {p q n : ℕ} (h : p + q = n)
    (a : K₁.cycles p) (i : ℕ) (y : K₂.X i) :
    (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ p q n h a ((K₂.toCycles i q).hom y)) = 0 := by
  by_cases hiq : (ComplexShape.up ℕ).Rel i q
  · obtain rfl : i + 1 = q := hiq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + i, by omega⟩
    -- by the Leibniz rule, `a ⌣ d y = (-1) ^ p d (a ⌣ y)`
    have key : moduleCatCyclesMap₂ μ hμ p (i + 1) (m + 1) h a ((K₂.toCycles i (i + 1)).hom y) =
        (-1 : ℤ) ^ p •
          (K₀.toCycles m (m + 1)).hom (μ p i m (by omega) ((K₁.iCycles p).hom a) y) := by
      apply K₀.moduleCat_iCycles_injective
      have hd := hμ p i m (by omega) ((K₁.iCycles p).hom a) y
      simp only [moduleCat_d_iCycles_apply, map_zero, LinearMap.zero_apply, zero_add] at hd
      simp [hd, smul_smul, ← mul_pow]
    rw [key, map_zsmul, (K₀.moduleCat_homologyπ_eq_zero_iff (m := m) (by simp) _).2 ⟨_, rfl⟩,
      smul_zero]
  · rw [K₂.toCycles_eq_zero hiq]
    simp

/-- **The product on cohomology** `Hᵖ(K₁) × H^q(K₂) → Hⁿ(K₀)`, `p + q = n`, of a family of products
of cochains obeying the Leibniz rule: the class of the product of representing cocycles
(`TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ`). -/
def moduleCatHomologyMap₂ (p q n : ℕ) (h : p + q = n) :
    K₁.homology p →ₗ[R] K₂.homology q →ₗ[R] K₀.homology n :=
  LinearMap.liftOfSurjective₂ (K₁.homologyπ p).hom (K₁.moduleCat_homologyπ_surjective p)
    (K₂.homologyπ q).hom (K₂.moduleCat_homologyπ_surjective q)
    ((moduleCatCyclesMap₂ μ hμ p q n h).compr₂ (K₀.homologyπ n).hom)
    (by
      intro a ha
      obtain ⟨y, rfl⟩ := (K₁.moduleCat_homologyπ_eq_zero_iff rfl a).1 ha
      exact LinearMap.ext fun b ↦ homologyπ_moduleCatCyclesMap₂_toCycles_left μ hμ h _ y b)
    (by
      intro b hb
      obtain ⟨y, rfl⟩ := (K₂.moduleCat_homologyπ_eq_zero_iff rfl b).1 hb
      exact LinearMap.ext fun a ↦ homologyπ_moduleCatCyclesMap₂_toCycles_right μ hμ h a _ y)

/-- **The product on classes**: the product of the classes of two cocycles is the class of their
product. -/
@[simp]
theorem moduleCatHomologyMap₂_homologyπ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    moduleCatHomologyMap₂ μ hμ p q n h ((K₁.homologyπ p).hom a) ((K₂.homologyπ q).hom b) =
      (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ p q n h a b) := by
  rw [moduleCatHomologyMap₂, LinearMap.liftOfSurjective₂_apply, LinearMap.compr₂_apply]

/-- **The product on classes of elements**: the product of the classes of two cocycles given as
elements of the cochain modules is the class of their product. -/
theorem moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk {p q n : ℕ} (h : p + q = n)
    (x : K₁.X p) (m₁ : ℕ) (hm₁ : (ComplexShape.up ℕ).next p = m₁) (hx : (K₁.d p m₁).hom x = 0)
    (y : K₂.X q) (m₂ : ℕ) (hm₂ : (ComplexShape.up ℕ).next q = m₂) (hy : (K₂.d q m₂).hom y = 0) :
    moduleCatHomologyMap₂ μ hμ p q n h ((K₁.homologyπ p).hom (K₁.moduleCatCyclesMk x m₁ hm₁ hx))
        ((K₂.homologyπ q).hom (K₂.moduleCatCyclesMk y m₂ hm₂ hy)) =
      (K₀.homologyπ n).hom (K₀.moduleCatCyclesMk (μ p q n h x y) (n + 1) (by simp)
        (by subst hm₁ hm₂; rw [CochainComplex.next] at hx hy; simp [hμ, hx, hy])) := by
  rw [moduleCatHomologyMap₂_homologyπ]
  congr 1
  apply K₀.moduleCat_iCycles_injective
  simp

/-- **The product on classes of kernel elements**: the product of the classes of two elements of the
kernels of the differentials is the class of their product. -/
theorem moduleCatHomologyMap₂_moduleCatKerHomologyClass {p q n : ℕ} (h : p + q = n)
    (x : LinearMap.ker (K₁.d p (p + 1)).hom) (y : LinearMap.ker (K₂.d q (q + 1)).hom) :
    moduleCatHomologyMap₂ μ hμ p q n h
        (K₁.moduleCatKerHomologyClass (CochainComplex.next ℕ p) x)
        (K₂.moduleCatKerHomologyClass (CochainComplex.next ℕ q) y) =
      K₀.moduleCatKerHomologyClass (CochainComplex.next ℕ n) ⟨μ p q n h x y, by
        rw [LinearMap.mem_ker, hμ, LinearMap.mem_ker.1 x.property, LinearMap.mem_ker.1 y.property]
        simp⟩ := by
  simp only [HomologicalComplex.moduleCatKerHomologyClass_apply]
  exact moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk μ hμ h _ _ _ _ _ _ _ _

section DegreeZero

/-- **Multiplying by a class of degree zero on the left.** If multiplying on the left by a
`0`-cocycle `e` agrees with a cochain map `φ : K₂ ⟶ K₀` on the cocycles of degree `q`, then
multiplying by the class of `e` is the map induced by `φ` on cohomology. -/
theorem moduleCatHomologyMap₂_left_eq_homologyMap (φ : K₂ ⟶ K₀) (e : K₁.X 0)
    (he : (K₁.d 0 1).hom e = 0) {q : ℕ}
    (heφ : ∀ b : K₂.cycles q, μ 0 q q (zero_add q) e ((K₂.iCycles q).hom b) =
      (φ.f q).hom ((K₂.iCycles q).hom b)) (β : K₂.homology q) :
    moduleCatHomologyMap₂ μ hμ 0 q q (zero_add q)
      ((K₁.homologyπ 0).hom (K₁.moduleCatCyclesMk e 1 (by simp) he)) β =
        (homologyMap φ q).hom β := by
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  rw [moduleCatHomologyMap₂_homologyπ, moduleCat_homologyMap_homologyπ]
  congr 1
  apply K₀.moduleCat_iCycles_injective
  simp [heφ]

/-- **Multiplying by a class of degree zero on the right.** If multiplying on the right by a
`0`-cocycle `e` agrees with a cochain map `φ : K₁ ⟶ K₀` on the cocycles of degree `p`, then
multiplying by the class of `e` is the map induced by `φ` on cohomology. -/
theorem moduleCatHomologyMap₂_right_eq_homologyMap (φ : K₁ ⟶ K₀) (e : K₂.X 0)
    (he : (K₂.d 0 1).hom e = 0) {p : ℕ}
    (heφ : ∀ a : K₁.cycles p, μ p 0 p (add_zero p) ((K₁.iCycles p).hom a) e =
      (φ.f p).hom ((K₁.iCycles p).hom a)) (α : K₁.homology p) :
    moduleCatHomologyMap₂ μ hμ p 0 p (add_zero p) α
      ((K₂.homologyπ 0).hom (K₂.moduleCatCyclesMk e 1 (by simp) he)) =
        (homologyMap φ p).hom α := by
  obtain ⟨a, rfl⟩ := K₁.moduleCat_homologyπ_surjective p α
  rw [moduleCatHomologyMap₂_homologyπ, moduleCat_homologyMap_homologyπ]
  congr 1
  apply K₀.moduleCat_iCycles_injective
  simp [heφ]

end DegreeZero

section Unit

variable
  (ε : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₂.X n)
  (hε : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₂.d n (n + 1)).hom (ε p q n h a b) =
      ε (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ε p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))

/-- **Left unit on cohomology.** If a `0`-cocycle `e` is a left unit for a product of cochains
`K₁ × K₂ → K₂`, then its class is a left unit for the product on cohomology. -/
theorem moduleCatHomologyMap₂_unit_left (e : K₁.X 0) (he : (K₁.d 0 1).hom e = 0) {q : ℕ}
    (heε : ∀ b : K₂.X q, ε 0 q q (zero_add q) e b = b) (β : K₂.homology q) :
    moduleCatHomologyMap₂ ε hε 0 q q (zero_add q)
      ((K₁.homologyπ 0).hom (K₁.moduleCatCyclesMk e 1 (by simp) he)) β = β := by
  simpa using moduleCatHomologyMap₂_left_eq_homologyMap ε hε (𝟙 K₂) e he (by simp [heε]) β

end Unit

section Unit

variable
  (ε : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₁.X n)
  (hε : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₁.d n (n + 1)).hom (ε p q n h a b) =
      ε (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ε p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))

/-- **Right unit on cohomology.** If a `0`-cocycle `e` is a right unit for a product of cochains
`K₁ × K₂ → K₁`, then its class is a right unit for the product on cohomology. -/
theorem moduleCatHomologyMap₂_unit_right (e : K₂.X 0) (he : (K₂.d 0 1).hom e = 0) {p : ℕ}
    (heε : ∀ a : K₁.X p, ε p 0 p (add_zero p) a e = a) (α : K₁.homology p) :
    moduleCatHomologyMap₂ ε hε p 0 p (add_zero p) α
      ((K₂.homologyπ 0).hom (K₂.moduleCatCyclesMk e 1 (by simp) he)) = α := by
  simpa using moduleCatHomologyMap₂_right_eq_homologyMap ε hε (𝟙 K₁) e he (by simp [heε]) α

end Unit

section Assoc

variable {K₃ K₁₂ K₂₃ : CochainComplex (ModuleCat.{v} R) ℕ}
  (μ₁₂ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₁₂.X n)
  (hμ₁₂ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₁₂.d n (n + 1)).hom (μ₁₂ p q n h a b) =
      μ₁₂ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (μ₂₃ : ∀ p q n : ℕ, p + q = n → K₂.X p →ₗ[R] K₃.X q →ₗ[R] K₂₃.X n)
  (hμ₂₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₂.X p) (b : K₃.X q),
    (K₂₃.d n (n + 1)).hom (μ₂₃ p q n h a b) =
      μ₂₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₂₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₃.d q (q + 1)).hom b))
  (μ₁₂₃ : ∀ p q n : ℕ, p + q = n → K₁₂.X p →ₗ[R] K₃.X q →ₗ[R] K₀.X n)
  (hμ₁₂₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁₂.X p) (b : K₃.X q),
    (K₀.d n (n + 1)).hom (μ₁₂₃ p q n h a b) =
      μ₁₂₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₃.d q (q + 1)).hom b))
  (μ₁₂₃' : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂₃.X q →ₗ[R] K₀.X n)
  (hμ₁₂₃' : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂₃.X q),
    (K₀.d n (n + 1)).hom (μ₁₂₃' p q n h a b) =
      μ₁₂₃' (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂₃' p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂₃.d q (q + 1)).hom b))

/-- **Associativity on cohomology, up to coboundaries.** Products of cochains
`μ₁₂ : K₁ × K₂ → K₁₂`, `μ₂₃ : K₂ × K₃ → K₂₃`, `μ₁₂₃ : K₁₂ × K₃ → K₀` and
`μ₁₂₃' : K₁ × K₂₃ → K₀` such that, for all cocycles `a`, `b` and `c`, the difference
`μ₁₂₃ (μ₁₂ a b) c - μ₁₂₃' a (μ₂₃ b c)` is a coboundary `d x`, induce products on cohomology with
`μ₁₂₃ (μ₁₂ α β) γ = μ₁₂₃' α (μ₂₃ β γ)`. This is the case when the two bracketings are related by
a cochain homotopy `H` of degree `-1`, with
`μ₁₂₃ (μ₁₂ a b) c - μ₁₂₃' a (μ₂₃ b c) = d H(a, b, c) ± H(d a, b, c) ± H(a, d b, c) ± H(a, b, d c)`.
The coboundary may be taken from any degree `k`; the differential `d k n` vanishes unless
`k + 1 = n`. -/
theorem moduleCatHomologyMap₂_assoc_of_sub_mem_range {p q r m l n : ℕ} (k : ℕ) (h₁ : p + q = m)
    (h₂ : m + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (hassoc : ∀ (a : K₁.X p) (b : K₂.X q) (c : K₃.X r), (K₁.d p (p + 1)).hom a = 0 →
      (K₂.d q (q + 1)).hom b = 0 → (K₃.d r (r + 1)).hom c = 0 →
      μ₁₂₃ m r n h₂ (μ₁₂ p q m h₁ a b) c - μ₁₂₃' p l n h₄ a (μ₂₃ q r l h₃ b c) ∈
        LinearMap.range (K₀.d k n).hom)
    (α : K₁.homology p) (β : K₂.homology q) (γ : K₃.homology r) :
    moduleCatHomologyMap₂ μ₁₂₃ hμ₁₂₃ m r n h₂ (moduleCatHomologyMap₂ μ₁₂ hμ₁₂ p q m h₁ α β) γ =
      moduleCatHomologyMap₂ μ₁₂₃' hμ₁₂₃' p l n h₄ α
        (moduleCatHomologyMap₂ μ₂₃ hμ₂₃ q r l h₃ β γ) := by
  obtain ⟨a, rfl⟩ := K₁.moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  obtain ⟨c, rfl⟩ := K₃.moduleCat_homologyπ_surjective r γ
  obtain ⟨x, hx⟩ := hassoc ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) ((K₃.iCycles r).hom c)
    (by simp) (by simp) (by simp)
  simp only [moduleCatHomologyMap₂_homologyπ]
  exact K₀.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d x (by simp [hx])

/-- **Associativity on cohomology.** Products of cochains `μ₁₂ : K₁ × K₂ → K₁₂`,
`μ₂₃ : K₂ × K₃ → K₂₃`, `μ₁₂₃ : K₁₂ × K₃ → K₀` and `μ₁₂₃' : K₁ × K₂₃ → K₀` with
`μ₁₂₃ (μ₁₂ a b) c = μ₁₂₃' a (μ₂₃ b c)` induce products on cohomology satisfying the same
identity. -/
theorem moduleCatHomologyMap₂_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n)
    (h₃ : q + r = l) (h₄ : p + l = n)
    (hassoc : ∀ (a : K₁.X p) (b : K₂.X q) (c : K₃.X r),
      μ₁₂₃ m r n h₂ (μ₁₂ p q m h₁ a b) c = μ₁₂₃' p l n h₄ a (μ₂₃ q r l h₃ b c))
    (α : K₁.homology p) (β : K₂.homology q) (γ : K₃.homology r) :
    moduleCatHomologyMap₂ μ₁₂₃ hμ₁₂₃ m r n h₂ (moduleCatHomologyMap₂ μ₁₂ hμ₁₂ p q m h₁ α β) γ =
      moduleCatHomologyMap₂ μ₁₂₃' hμ₁₂₃' p l n h₄ α
        (moduleCatHomologyMap₂ μ₂₃ hμ₂₃ q r l h₃ β γ) :=
  moduleCatHomologyMap₂_assoc_of_sub_mem_range μ₁₂ hμ₁₂ μ₂₃ hμ₂₃ μ₁₂₃ hμ₁₂₃ μ₁₂₃' hμ₁₂₃' n h₁ h₂
    h₃ h₄ (fun a b c _ _ _ ↦ by simp [hassoc]) α β γ

end Assoc

section Comm

variable
  (μ' : ∀ p q n : ℕ, p + q = n → K₂.X p →ₗ[R] K₁.X q →ₗ[R] K₀.X n)
  (hμ' : ∀ (p q n : ℕ) (h : p + q = n) (b : K₂.X p) (a : K₁.X q),
    (K₀.d n (n + 1)).hom (μ' p q n h b a) =
      μ' (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₂.d p (p + 1)).hom b) a +
        (-1 : ℤ) ^ p • μ' p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) b
          ((K₁.d q (q + 1)).hom a))

/-- **Commutativity on cohomology, up to coboundaries.** If products of cochains
`μ : K₁ × K₂ → K₀` and `μ' : K₂ × K₁ → K₀` are such that, for all cocycles `a` of degree `p` and
`b` of degree `q`, the difference `μ' b a - c • μ a b` is a coboundary `d x`, then the induced
products on cohomology satisfy `μ' β α = c • μ α β` on classes of the same degrees. This is the
case when the two products are related by a cochain homotopy `H` of degree `-1`, such as
Steenrod's cup-one product for the cup product, with `c = (-1) ^ (p q)`. The coboundary may be
taken from any degree `k`; the differential `d k n` vanishes unless `k + 1 = n`. -/
theorem moduleCatHomologyMap₂_comm_of_sub_mem_range {p q n : ℕ} (k : ℕ) (h : p + q = n) (c : R)
    (hcomm : ∀ (a : K₁.X p) (b : K₂.X q), (K₁.d p (p + 1)).hom a = 0 →
      (K₂.d q (q + 1)).hom b = 0 →
      μ' q p n ((add_comm q p).trans h) b a - c • μ p q n h a b ∈ LinearMap.range (K₀.d k n).hom)
    (α : K₁.homology p) (β : K₂.homology q) :
    moduleCatHomologyMap₂ μ' hμ' q p n ((add_comm q p).trans h) β α =
      c • moduleCatHomologyMap₂ μ hμ p q n h α β := by
  obtain ⟨a, rfl⟩ := K₁.moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  obtain ⟨x, hx⟩ := hcomm ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) (by simp) (by simp)
  simp only [moduleCatHomologyMap₂_homologyπ, ← map_smul]
  exact K₀.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d x (by simp [hx])

/-- **Commutativity on cohomology.** If products of cochains `μ : K₁ × K₂ → K₀` and
`μ' : K₂ × K₁ → K₀` satisfy `μ' b a = c • μ a b` on cochains `a` of degree `p` and `b` of degree
`q`, then the induced products on cohomology satisfy `μ' β α = c • μ α β` on classes of the same
degrees. For `c = (-1) ^ (p q)` this is graded commutativity. -/
theorem moduleCatHomologyMap₂_comm {p q n : ℕ} (h : p + q = n) (c : R)
    (hcomm : ∀ (a : K₁.X p) (b : K₂.X q),
      μ' q p n ((add_comm q p).trans h) b a = c • μ p q n h a b)
    (α : K₁.homology p) (β : K₂.homology q) :
    moduleCatHomologyMap₂ μ' hμ' q p n ((add_comm q p).trans h) β α =
      c • moduleCatHomologyMap₂ μ hμ p q n h α β :=
  moduleCatHomologyMap₂_comm_of_sub_mem_range μ hμ μ' hμ' n h c
    (fun a b _ _ ↦ by simp [hcomm]) α β

end Comm

section Naturality

variable {L₁ L₂ L₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  (ν : ∀ p q n : ℕ, p + q = n → L₁.X p →ₗ[R] L₂.X q →ₗ[R] L₀.X n)
  (hν : ∀ (p q n : ℕ) (h : p + q = n) (a : L₁.X p) (b : L₂.X q),
    (L₀.d n (n + 1)).hom (ν p q n h a b) =
      ν (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((L₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ν p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((L₂.d q (q + 1)).hom b))
  (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (f₀ : K₀ ⟶ L₀)

/-- **Naturality of the product on cohomology, up to coboundaries.** Cochain maps `f₁`, `f₂` and
`f₀` such that, for all cocycles `a` and `b`, the difference `f₀ (μ a b) - ν (f₁ a) (f₂ b)` is a
coboundary `d x` intertwine the induced products on cohomology. This is the case when the two
composites are related by a cochain homotopy `K` of degree `-1`, with
`f₀ (μ a b) - ν (f₁ a) (f₂ b) = d K(a, b) ± K(d a, b) ± K(a, d b)`. The coboundary may be taken from
any degree `k`; the differential `d k n` vanishes unless `k + 1 = n`. -/
theorem homologyMap_moduleCatHomologyMap₂_of_sub_mem_range {p q n : ℕ} (k : ℕ) (h : p + q = n)
    (hf : ∀ (a : K₁.X p) (b : K₂.X q), (K₁.d p (p + 1)).hom a = 0 → (K₂.d q (q + 1)).hom b = 0 →
      (f₀.f n).hom (μ p q n h a b) - ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b) ∈
        LinearMap.range (L₀.d k n).hom)
    (α : K₁.homology p) (β : K₂.homology q) :
    (homologyMap f₀ n).hom (moduleCatHomologyMap₂ μ hμ p q n h α β) =
      moduleCatHomologyMap₂ ν hν p q n h ((homologyMap f₁ p).hom α) ((homologyMap f₂ q).hom β) := by
  obtain ⟨a, rfl⟩ := K₁.moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  obtain ⟨x, hx⟩ := hf ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) (by simp) (by simp)
  simp only [moduleCat_homologyMap_homologyπ, moduleCatHomologyMap₂_homologyπ]
  exact L₀.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d x (by simp [hx])

/-- **Naturality of the product on cohomology.** Cochain maps `f₁`, `f₂` and `f₀` such that
`f₀ (μ a b) = ν (f₁ a) (f₂ b)` on cochains intertwine the induced products on cohomology. -/
theorem homologyMap_moduleCatHomologyMap₂
    (hf : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
      (f₀.f n).hom (μ p q n h a b) = ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b))
    (p q n : ℕ) (h : p + q = n) (α : K₁.homology p) (β : K₂.homology q) :
    (homologyMap f₀ n).hom (moduleCatHomologyMap₂ μ hμ p q n h α β) =
      moduleCatHomologyMap₂ ν hν p q n h ((homologyMap f₁ p).hom α) ((homologyMap f₂ q).hom β) :=
  homologyMap_moduleCatHomologyMap₂_of_sub_mem_range μ hμ ν hν f₁ f₂ f₀ n h
    (fun a b _ _ ↦ by simp [hf]) α β

end Naturality

section Connecting

variable {S₁ S₂ S₀ : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)}
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (hS₀ : S₀.ShortExact)
  (μ₂₂ : ∀ p q n : ℕ, p + q = n → S₁.X₂.X p →ₗ[R] S₂.X₂.X q →ₗ[R] S₀.X₂.X n)
  (hμ₂₂ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₂.X p) (b : S₂.X₂.X q),
    (S₀.X₂.d n (n + 1)).hom (μ₂₂ p q n h a b) =
      μ₂₂ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₂₂ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₂.d q (q + 1)).hom b))
  (μ₃₃ : ∀ p q n : ℕ, p + q = n → S₁.X₃.X p →ₗ[R] S₂.X₃.X q →ₗ[R] S₀.X₃.X n)
  (hμ₃₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₃.X p) (b : S₂.X₃.X q),
    (S₀.X₃.d n (n + 1)).hom (μ₃₃ p q n h a b) =
      μ₃₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₃.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₃₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₃.d q (q + 1)).hom b))
  (μ₁₃ : ∀ p q n : ℕ, p + q = n → S₁.X₁.X p →ₗ[R] S₂.X₃.X q →ₗ[R] S₀.X₁.X n)
  (hμ₁₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₁.X p) (b : S₂.X₃.X q),
    (S₀.X₁.d n (n + 1)).hom (μ₁₃ p q n h a b) =
      μ₁₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₃.d q (q + 1)).hom b))
  (μ₃₁ : ∀ p q n : ℕ, p + q = n → S₁.X₃.X p →ₗ[R] S₂.X₁.X q →ₗ[R] S₀.X₁.X n)
  (hμ₃₁ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₃.X p) (b : S₂.X₁.X q),
    (S₀.X₁.d n (n + 1)).hom (μ₃₁ p q n h a b) =
      μ₃₁ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₃.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₃₁ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₁.d q (q + 1)).hom b))

include hμ₂₂ in
/-- **The connecting map is a derivation.** Let `0 ⟶ S₁.X₁ ⟶ S₁.X₂ ⟶ S₁.X₃ ⟶ 0`,
`0 ⟶ S₂.X₁ ⟶ S₂.X₂ ⟶ S₂.X₃ ⟶ 0` and `0 ⟶ S₀.X₁ ⟶ S₀.X₂ ⟶ S₀.X₃ ⟶ 0` be short exact sequences of
cochain complexes of modules, with connecting maps `δ`. Let `μ₂₂ : S₁.X₂ × S₂.X₂ → S₀.X₂` be a
product of cochains obeying the Leibniz rule which is compatible with three further such
products: it induces `μ₃₃ : S₁.X₃ × S₂.X₃ → S₀.X₃` on the quotients, and its products with an
element of a kernel lie in the kernel `S₀.X₁`, through `μ₁₃ : S₁.X₁ × S₂.X₃ → S₀.X₁` on the left and
`μ₃₁ : S₁.X₃ × S₂.X₁ → S₀.X₁` on the right. Then for `x ∈ Hᵖ(S₁.X₃)` and `y ∈ H^q(S₂.X₃)`,

`δ (x y) = (δ x) y + (-1)ᵖ x (δ y)`   in `H^(p + q + 1)(S₀.X₁)`,

the three products on cohomology being induced by `μ₃₃`, `μ₁₃` and `μ₃₁`. -/
theorem δ_moduleCatHomologyMap₂
    (hg : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₂.X p) (b : S₂.X₂.X q),
      (S₀.g.f n).hom (μ₂₂ p q n h a b) = μ₃₃ p q n h ((S₁.g.f p).hom a) ((S₂.g.f q).hom b))
    (hf₁ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₁.X p) (b : S₂.X₂.X q),
      μ₂₂ p q n h ((S₁.f.f p).hom a) b = (S₀.f.f n).hom (μ₁₃ p q n h a ((S₂.g.f q).hom b)))
    (hf₂ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₂.X p) (b : S₂.X₁.X q),
      μ₂₂ p q n h a ((S₂.f.f q).hom b) = (S₀.f.f n).hom (μ₃₁ p q n h ((S₁.g.f p).hom a) b))
    (p q n : ℕ) (h : p + q = n) (x : S₁.X₃.homology p) (y : S₂.X₃.homology q) :
    (hS₀.δ n (n + 1) rfl).hom (moduleCatHomologyMap₂ μ₃₃ hμ₃₃ p q n h x y) =
      moduleCatHomologyMap₂ μ₁₃ hμ₁₃ (p + 1) q (n + 1) (by omega)
          ((hS₁.δ p (p + 1) rfl).hom x) y +
        (-1 : ℤ) ^ p • moduleCatHomologyMap₂ μ₃₁ hμ₃₁ p (q + 1) (n + 1) (by omega) x
          ((hS₂.δ q (q + 1) rfl).hom y) := by
  -- Represent `δ x` by a cocycle `α` and lift `x` to a cochain `b₁` whose coboundary is `α` on the
  -- nose; likewise `δ y`, `β` and `b₂`.
  obtain ⟨α, hα⟩ := S₁.X₁.moduleCat_homologyπ_surjective (p + 1) ((hS₁.δ p (p + 1) rfl).hom x)
  obtain ⟨b₁, z₁, hdb₁, hgb₁, rfl⟩ := hS₁.moduleCat_exists_d_eq_of_δ_eq p (p + 1) rfl x α hα.symm
  obtain ⟨β, hβ⟩ := S₂.X₁.moduleCat_homologyπ_surjective (q + 1) ((hS₂.δ q (q + 1) rfl).hom y)
  obtain ⟨b₂, z₂, hdb₂, hgb₂, rfl⟩ := hS₂.moduleCat_exists_d_eq_of_δ_eq q (q + 1) rfl y β hβ.symm
  rw [← hα, ← hβ, moduleCatHomologyMap₂_homologyπ, moduleCatHomologyMap₂_homologyπ,
    moduleCatHomologyMap₂_homologyπ, ← map_zsmul, ← map_add]
  -- The product `b₁ b₂` lifts `z₁ z₂`, and by the Leibniz rule its coboundary is the image of
  -- `α z₂ + (-1)ᵖ z₁ β`.
  refine hS₀.moduleCat_δ_homologyπ n (n + 1) rfl _ (μ₂₂ p q n h b₁ b₂) ?_ _ ?_
  · rw [hg, hgb₁, hgb₂, iCycles_moduleCatCyclesMap₂]
  · rw [map_add, map_zsmul, iCycles_moduleCatCyclesMap₂, iCycles_moduleCatCyclesMap₂, map_add,
      map_zsmul, hμ₂₂, hdb₁, hdb₂, hf₁, hf₂, hgb₁, hgb₂]

end Connecting

end TauCeti.CochainComplex

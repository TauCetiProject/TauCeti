/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.InducedFiltration

/-!
# Unit and associativity laws for the products on the pages of a filtration

A bilinear product `μ : K₁ × K₂ → K₀` of cochain complexes of `R`-modules satisfying the Leibniz
rule and carrying `F^s × F^t` into `F^{s+t}` induces products
`CochainComplex.SubmoduleFiltration.pageProduct` on the pages `E_r^{s,n}` of the filtrations. They
apply `μ` to representatives, so the unit and associativity laws of products of cochains pass to
every page.

## Main results

* `CochainComplex.SubmoduleFiltration.pageProduct_unit_left`,
  `CochainComplex.SubmoduleFiltration.pageProduct_unit_right`: the class in `E_r^{0,0}` of a unit
  `0`-cocycle of filtration `0` is a unit on page `r`.
* `CochainComplex.SubmoduleFiltration.pageProduct_assoc`: products of cochains satisfying an
  associativity law induce products on page `r` satisfying it.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapter 2: the spectral sequence
  of a filtered differential graded module, and its products for a filtered differential graded
  algebra.
* J. P. May, *A primer on spectral sequences*: products on the pages of the spectral sequence of
  a multiplicatively filtered complex.
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

section Unit

variable {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℕ} {𝓕₁ : SubmoduleFiltration K₁}
  {𝓕₂ : SubmoduleFiltration K₂}

section Left

variable (ε : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₂.X n)
  (hε : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₂.d n (n + 1)).hom (ε p q n h a b) =
      ε (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ε p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (hεF : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂.F t q → ε p q n h a b ∈ 𝓕₂.F (s + t) n)

/-- **Left unit on the pages.** If a `0`-cocycle `e` of filtration `0` is a left unit for a
multiplicative product `K₁ × K₂ → K₂` in degree `q`, then its class in `E_r^{0,0}` is a left unit
for the product on page `r` in degree `q`. -/
theorem pageProduct_unit_left (e : 𝓕₁.filtrationCycles 0 0) {q : ℕ}
    (heε : ∀ b : K₂.X q, ε 0 q q (zero_add q) e b = b) (r t : ℤ) (y : 𝓕₂.page r t q) :
    pageProduct ε hε hεF r 0 t t (zero_add t) 0 q q (zero_add q)
      (Submodule.Quotient.mk (Submodule.inclusion (𝓕₁.filtrationCycles_le_almostCycles r 0 0) e))
      y = y := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [Submodule.mkQ_apply, pageProduct_mk]
  exact congrArg _ (Subtype.ext (by simp [heε]))

end Left

section Right

variable (ε : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₁.X n)
  (hε : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₁.d n (n + 1)).hom (ε p q n h a b) =
      ε (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ε p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (hεF : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂.F t q → ε p q n h a b ∈ 𝓕₁.F (s + t) n)

/-- **Right unit on the pages.** If a `0`-cocycle `e` of filtration `0` is a right unit for a
multiplicative product `K₁ × K₂ → K₁` in degree `p`, then its class in `E_r^{0,0}` is a right unit
for the product on page `r` in degree `p`. -/
theorem pageProduct_unit_right (e : 𝓕₂.filtrationCycles 0 0) {p : ℕ}
    (heε : ∀ a : K₁.X p, ε p 0 p (add_zero p) a e = a) (r s : ℤ) (x : 𝓕₁.page r s p) :
    pageProduct ε hε hεF r s 0 s (add_zero s) p 0 p (add_zero p) x
      (Submodule.Quotient.mk (Submodule.inclusion (𝓕₂.filtrationCycles_le_almostCycles r 0 0) e)) =
        x := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, pageProduct_mk]
  exact congrArg _ (Subtype.ext (by simp [heε]))

end Right

end Unit

section Assoc

variable {K₁ K₂ K₃ K₁₂ K₂₃ K₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  {𝓕₁ : SubmoduleFiltration K₁} {𝓕₂ : SubmoduleFiltration K₂} {𝓕₃ : SubmoduleFiltration K₃}
  {𝓕₁₂ : SubmoduleFiltration K₁₂} {𝓕₂₃ : SubmoduleFiltration K₂₃} {𝓕₀ : SubmoduleFiltration K₀}
  (μ₁₂ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₁₂.X n)
  (hμ₁₂ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₁₂.d n (n + 1)).hom (μ₁₂ p q n h a b) =
      μ₁₂ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (hμ₁₂F : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂.F t q → μ₁₂ p q n h a b ∈ 𝓕₁₂.F (s + t) n)
  (μ₂₃ : ∀ p q n : ℕ, p + q = n → K₂.X p →ₗ[R] K₃.X q →ₗ[R] K₂₃.X n)
  (hμ₂₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₂.X p) (b : K₃.X q),
    (K₂₃.d n (n + 1)).hom (μ₂₃ p q n h a b) =
      μ₂₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₂₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₃.d q (q + 1)).hom b))
  (hμ₂₃F : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₂.X p} {b : K₃.X q},
    a ∈ 𝓕₂.F s p → b ∈ 𝓕₃.F t q → μ₂₃ p q n h a b ∈ 𝓕₂₃.F (s + t) n)
  (μ₁₂₃ : ∀ p q n : ℕ, p + q = n → K₁₂.X p →ₗ[R] K₃.X q →ₗ[R] K₀.X n)
  (hμ₁₂₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁₂.X p) (b : K₃.X q),
    (K₀.d n (n + 1)).hom (μ₁₂₃ p q n h a b) =
      μ₁₂₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₃.d q (q + 1)).hom b))
  (hμ₁₂₃F : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁₂.X p} {b : K₃.X q},
    a ∈ 𝓕₁₂.F s p → b ∈ 𝓕₃.F t q → μ₁₂₃ p q n h a b ∈ 𝓕₀.F (s + t) n)
  (μ₁₂₃' : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂₃.X q →ₗ[R] K₀.X n)
  (hμ₁₂₃' : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂₃.X q),
    (K₀.d n (n + 1)).hom (μ₁₂₃' p q n h a b) =
      μ₁₂₃' (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂₃' p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂₃.d q (q + 1)).hom b))
  (hμ₁₂₃'F : ∀ (s t : ℤ) (p q n : ℕ) (h : p + q = n) {a : K₁.X p} {b : K₂₃.X q},
    a ∈ 𝓕₁.F s p → b ∈ 𝓕₂₃.F t q → μ₁₂₃' p q n h a b ∈ 𝓕₀.F (s + t) n)

/-- **Associativity on the pages.** Multiplicative products `μ₁₂ : K₁ × K₂ → K₁₂`,
`μ₂₃ : K₂ × K₃ → K₂₃`, `μ₁₂₃ : K₁₂ × K₃ → K₀` and `μ₁₂₃' : K₁ × K₂₃ → K₀` with
`μ₁₂₃ (μ₁₂ a b) c = μ₁₂₃' a (μ₂₃ b c)` induce products on page `r` satisfying the same identity. -/
theorem pageProduct_assoc (r : ℤ) {s t u s' t' v : ℤ} (hs' : s + t = s') (hv : s' + u = v)
    (ht' : t + u = t') (hv' : s + t' = v) {p q m l k n : ℕ} (h₁ : p + q = l) (h₂ : l + m = n)
    (h₃ : q + m = k) (h₄ : p + k = n)
    (hassoc : ∀ (a : K₁.X p) (b : K₂.X q) (c : K₃.X m),
      μ₁₂₃ l m n h₂ (μ₁₂ p q l h₁ a b) c = μ₁₂₃' p k n h₄ a (μ₂₃ q m k h₃ b c))
    (x : 𝓕₁.page r s p) (y : 𝓕₂.page r t q) (z : 𝓕₃.page r u m) :
    pageProduct μ₁₂₃ hμ₁₂₃ hμ₁₂₃F r s' u v hv l m n h₂
        (pageProduct μ₁₂ hμ₁₂ hμ₁₂F r s t s' hs' p q l h₁ x y) z =
      pageProduct μ₁₂₃' hμ₁₂₃' hμ₁₂₃'F r s t' v hv' p k n h₄ x
        (pageProduct μ₂₃ hμ₂₃ hμ₂₃F r t u t' ht' q m k h₃ y z) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  simp only [Submodule.mkQ_apply, pageProduct_mk]
  exact congrArg _ (Subtype.ext (by simp [hassoc]))

end Assoc

end SubmoduleFiltration

end CochainComplex

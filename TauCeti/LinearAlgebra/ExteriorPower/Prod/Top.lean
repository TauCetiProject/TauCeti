/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import TauCeti.LinearAlgebra.ExteriorPower.Localization
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The top exterior power of a product

Let `M` and `N` be modules over a commutative ring `R` whose exterior powers vanish above the
degrees `p` and `q`. Then the wedge product `a ⊗ b ↦ a ∧ b` is an isomorphism

`⋀ᵖ M ⊗ ⋀^q N ≃ ⋀^{p + q} (M × N)`,

because every other summand of the exterior sum comparison
`⋀ⁿ (M × N) ≃ ⨁ᵢ ⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N` (`TauCeti.exteriorPower.prodEquivTensor`) vanishes. This applies
to finitely generated projective modules over a domain, in their ranks: an exterior power of such
a module above its rank vanishes, since it is torsion-free and vanishes generically. For these
modules it is the identification `det (M ⊕ N) ≅ det M ⊗ det N` of determinant lines.

## Main declarations

* `TauCeti.exteriorPower.subsingleton_of_finrank_lt`: over a domain, the exterior powers of a
  finitely generated projective module above its rank vanish.
* `TauCeti.exteriorPower.wedgeTensor_bijective`: the wedge product
  `⋀ᵖ M ⊗ ⋀^q N → ⋀^{p + q} (M × N)` is bijective when the exterior powers of `M` and `N` vanish
  above the degrees `p` and `q`.
* `TauCeti.exteriorPower.wedgeTensorEquiv`: the wedge product as a linear equivalence.
* `TauCeti.exteriorPower.wedgeTensorEquivOfFinrank`: the wedge product
  `⋀ᵖ M ⊗ ⋀^q N ≃ ⋀^{p + q} (M × N)` for finitely generated projective modules over a domain
  of ranks `p` and `q`.
-/

public section

noncomputable section

open scoped DirectSum TensorProduct

namespace TauCeti

namespace exteriorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Over a domain, the exterior powers of a finitely generated projective module above its rank
vanish. The exterior power is projective, hence embeds into its scalar extension to the fraction
field, which is an exterior power of a vector space above its dimension. -/
theorem subsingleton_of_finrank_lt [IsDomain R] [Module.Finite R M] [Module.Projective R M]
    {n : ℕ} (hn : Module.finrank R M < n) : Subsingleton (⋀[R]^n M) := by
  let L := FractionRing R
  have hinj : Function.Injective ((Algebra.linearMap R L).rTensor (⋀[R]^n M)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective R L)
  have hrank : Module.finrank L (L ⊗[R] M) < n := by
    rwa [(TensorProduct.isBaseChange R M L).finrank_eq]
  have : Subsingleton (⋀[L]^n (L ⊗[R] M)) :=
    ⟨fun x y ↦ (_root_.exteriorPower.eq_zero_of_finrank_lt n hrank x).trans
      (_root_.exteriorPower.eq_zero_of_finrank_lt n hrank y).symm⟩
  have : Subsingleton (L ⊗[R] ⋀[R]^n M) := (equivBaseChange L n).symm.subsingleton
  have : Subsingleton (R ⊗[R] ⋀[R]^n M) := hinj.subsingleton
  exact (TensorProduct.lid R _).symm.subsingleton

/-- The wedge product `⋀ᵖ M ⊗ ⋀^q N → ⋀ⁿ (M × N)`, `p + q = n`, is bijective when the exterior
powers of `M` above degree `p` and those of `N` above degree `q` vanish: it is the inclusion of
the only nonzero summand of the exterior sum comparison `prodEquivTensor`. -/
theorem wedgeTensor_bijective {p q n : ℕ} (h : p + q = n)
    (hM : ∀ i, p < i → Subsingleton (⋀[R]^i M)) (hN : ∀ j, q < j → Subsingleton (⋀[R]^j N)) :
    Function.Bijective (wedgeTensor R M N p q n h) := by
  obtain rfl : q = n - p := by omega
  have hp : p < n + 1 := by omega
  have key : wedgeTensor R M N p (n - p) n h =
      (prodEquivTensor R M N n).symm.toLinearMap ∘ₗ
        DirectSum.lof R (Fin (n + 1)) (fun i ↦ ⋀[R]^(i : ℕ) M ⊗[R] ⋀[R]^(n - i) N) ⟨p, hp⟩ :=
    LinearMap.ext fun t ↦ (prodEquivTensor_symm_lof n ⟨p, hp⟩ t).symm
  rw [key, LinearMap.coe_comp]
  refine (prodEquivTensor R M N n).symm.bijective.comp ⟨DirectSum.of_injective _, fun y ↦ ?_⟩
  refine ⟨y ⟨p, hp⟩, DirectSum.ext fun j ↦ ?_⟩
  by_cases hj : j = ⟨p, hp⟩
  · subst hj
    exact DirectSum.lof_apply R _ _
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
    have hjp : (j : ℕ) ≠ p := fun h' ↦ hj (Fin.ext h')
    rcases lt_or_gt_of_ne hjp with hlt | hgt
    · have := hN (n - j) (by omega)
      exact Subsingleton.elim _ _
    · have := hM j hgt
      exact Subsingleton.elim _ _

variable (R M N) in
/-- The wedge product `⋀ᵖ M ⊗ ⋀^q N ≃ ⋀ⁿ (M × N)`, `a ⊗ b ↦ a ∧ b`, for `p + q = n`, when the
exterior powers of `M` above degree `p` and those of `N` above degree `q` vanish. -/
def wedgeTensorEquiv {p q n : ℕ} (h : p + q = n)
    (hM : ∀ i, p < i → Subsingleton (⋀[R]^i M)) (hN : ∀ j, q < j → Subsingleton (⋀[R]^j N)) :
    ⋀[R]^p M ⊗[R] ⋀[R]^q N ≃ₗ[R] ⋀[R]^n (M × N) :=
  .ofBijective (wedgeTensor R M N p q n h) (wedgeTensor_bijective h hM hN)

@[simp]
theorem wedgeTensorEquiv_apply {p q n : ℕ} (h : p + q = n)
    (hM : ∀ i, p < i → Subsingleton (⋀[R]^i M)) (hN : ∀ j, q < j → Subsingleton (⋀[R]^j N))
    (t : ⋀[R]^p M ⊗[R] ⋀[R]^q N) :
    wedgeTensorEquiv R M N h hM hN t = wedgeTensor R M N p q n h t :=
  (rfl)

variable (R M N) in
/-- For finitely generated projective modules `M` and `N` over a domain, of ranks `p` and `q`,
the wedge product `⋀ᵖ M ⊗ ⋀^q N ≃ ⋀ⁿ (M × N)`, `n = p + q`: the identification
`det M ⊗ det N ≅ det (M × N)` of the top exterior powers. -/
def wedgeTensorEquivOfFinrank [IsDomain R] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] {p q n : ℕ} (hp : Module.finrank R M = p)
    (hq : Module.finrank R N = q) (h : p + q = n) :
    ⋀[R]^p M ⊗[R] ⋀[R]^q N ≃ₗ[R] ⋀[R]^n (M × N) :=
  wedgeTensorEquiv R M N h (fun _ hi ↦ subsingleton_of_finrank_lt (hp ▸ hi))
    (fun _ hj ↦ subsingleton_of_finrank_lt (hq ▸ hj))

@[simp]
theorem wedgeTensorEquivOfFinrank_apply [IsDomain R] [Module.Finite R M]
    [Module.Projective R M] [Module.Finite R N] [Module.Projective R N] {p q n : ℕ}
    (hp : Module.finrank R M = p) (hq : Module.finrank R N = q) (h : p + q = n)
    (t : ⋀[R]^p M ⊗[R] ⋀[R]^q N) :
    wedgeTensorEquivOfFinrank R M N hp hq h t = wedgeTensor R M N p q n h t :=
  (rfl)

end exteriorPower

end TauCeti

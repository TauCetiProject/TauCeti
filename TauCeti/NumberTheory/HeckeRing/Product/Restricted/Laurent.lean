/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.NumberTheory.HeckeRing.Product.Restricted.Prod
public import TauCeti.Topology.Algebra.RestrictedProduct.Finsupp

import TauCeti.NumberTheory.HeckeRing.Map.MulEquiv

/-!
# The Laurent presentation of the Hecke ring of a restricted product

Let `H i ≤ G i`, for `i` in a possibly infinite type `ι`, be subgroups commensurated by the whole
groups, and let `V i ≤ K i` be the kernel of a surjection `v i : K i → ℤ`. Then the Hecke ring of
the restricted product of the `G i × K i` with respect to the `H i × V i` is the ring of Laurent
polynomials, in variables indexed by `ι`, over the Hecke ring of the restricted product of the
`G i`. It is the algebra of the additive group `ι →₀ ℤ` of exponents. The double coset of `(g, x)`
corresponds to that of `g` times the monomial with exponents `v i (x i)`.

If `t i ∈ K i` has `v i (t i) = 1`, then the variable with index `i` is the double coset of the
element with coordinate `(1, t i)` at `i` and `1` elsewhere, which is a unit, and the exponents `n`
are represented by the family of the `t i ^ n i` (`TauCeti.restrictedProductZPow`).

For one factor see `HeckeCosetModule.prodLaurentAlgEquiv`.

## Main definitions

* `HeckeCosetModule.restrictedLaurentAlgEquiv`: the Laurent presentation.

## Main results

* `HeckeCosetModule.restrictedLaurentAlgEquiv_single_mk`: its values on double cosets.
* `HeckeCosetModule.coeff_restrictedLaurentAlgEquiv_apply_mk`: its coefficients are the values of
  functions.
* `HeckeCosetModule.restrictedLaurentAlgEquiv_restrictedInlAlgHom`,
  `HeckeCosetModule.restrictedLaurentAlgEquiv_ofFactorUnit_zpow`: its values on the constants and on
  the units coming from the `K i`.
* `HeckeCosetModule.restrictedLaurentAlgEquiv_symm_single_zero`,
  `HeckeCosetModule.restrictedLaurentAlgEquiv_symm_single_single_mk`: its inverse on constants and
  on monomials.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open Subgroup TauCeti
open scoped HeckeCosetModule RestrictedProduct

namespace HeckeCosetModule

variable {ι : Type*} {G K : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (K i)]
  {H : ∀ i, Subgroup (G i)} {V : ∀ i, Subgroup (K i)} (R : Type*) [CommSemiring R]
  [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (H i) (H i)]
  [∀ i, IsHeckeTriple (⊤ : Submonoid (K i)) (V i) (V i)]

/-- The Hecke ring of the restricted product of the `G i × K i`, in the coordinates
`restrictedProductProd`. -/
private noncomputable def restrictedSplitAlgEquiv :
    𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
        (integralSubgroup fun i ↦ (H i).prod (V i)) R ≃ₐ[R]
      𝕋 (⊤ : Submonoid (RestrictedProductGroup H × RestrictedProductGroup V))
        ((integralSubgroup H).prod (integralSubgroup V)) R :=
  mapMulEquiv R (restrictedProductProd H V) (by simp)
    (restrictedProductProd_mem_prod_integralSubgroup_iff H V)

private theorem restrictedSplitAlgEquiv_apply_mk
    (F : 𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
      (integralSubgroup fun i ↦ (H i).prod (V i)) R)
    (g : (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))) :
    restrictedSplitAlgEquiv R F (HeckeCoset.mk _ _
        ⟨restrictedProductProd H V g.val, Submonoid.mem_top _⟩) =
      F (HeckeCoset.mk _ _ g) := by
  rw [restrictedSplitAlgEquiv, mapMulEquiv_apply_mk]

variable {v : ∀ i, K i →* Multiplicative ℤ} (hv : ∀ i, Function.Surjective (v i))
  (hV : ∀ i, (v i).ker = V i)

/-- **The Laurent presentation of the Hecke ring of a restricted product.** If `V i` is the kernel
of a surjection `v i : K i → ℤ` for every `i`, then the Hecke ring of the restricted product of the
`G i × K i` with respect to the `H i × V i` is the ring of Laurent polynomials, in variables indexed
by `ι`, over that of the restricted product of the `G i`. The double coset of `(g, x)` corresponds
to that of `g` times the monomial with exponents `v i (x i)`
(`restrictedLaurentAlgEquiv_single_mk`). -/
noncomputable def restrictedLaurentAlgEquiv :
    𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
        (integralSubgroup fun i ↦ (H i).prod (V i)) R ≃ₐ[R]
      AddMonoidAlgebra (𝕋 (⊤ : Submonoid (RestrictedProductGroup H)) (integralSubgroup H) R)
        (ι →₀ ℤ) :=
  have (i : ι) : (V i).Normal := hV i ▸ inferInstance
  (restrictedSplitAlgEquiv R).trans <| (prodQuotientAlgEquiv R).trans <|
    (MonoidAlgebra.domCongr R _ (restrictedProductFinsuppQuotientEquiv hv hV)).trans
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv R _ _).symm

/-- **`restrictedLaurentAlgEquiv` on double cosets**: the double coset of `g` goes to that of the
first component of `g` times the monomial whose exponents are the values of the `v i` at the second
coordinates of `g`. -/
@[simp]
theorem restrictedLaurentAlgEquiv_single_mk
    (g : (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))) (a : R) :
    restrictedLaurentAlgEquiv R hv hV (single R
        (HeckeCoset.mk (integralSubgroup fun i ↦ (H i).prod (V i))
          (integralSubgroup fun i ↦ (H i).prod (V i)) g) a) =
      AddMonoidAlgebra.single (restrictedProductFinsupp v (fun i ↦ (hV i).ge)
          (restrictedProductProd H V g.val).2).toAdd
        (single R (HeckeCoset.mk (integralSubgroup H) (integralSubgroup H)
          ⟨(restrictedProductProd H V g.val).1, Submonoid.mem_top _⟩) a) := by
  have (i : ι) : (V i).Normal := hV i ▸ inferInstance
  simp only [restrictedLaurentAlgEquiv, restrictedSplitAlgEquiv, AlgEquiv.trans_apply,
    mapMulEquiv_single_mk, prodQuotientAlgEquiv_single_mk, MonoidAlgebra.domCongr_single,
    AlgEquiv.symm_apply_eq, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
    restrictedProductFinsuppQuotientEquiv_coe, ofAdd_toAdd]

/-- **The coefficients of the Laurent presentation**: the coefficient of the monomial whose
exponents are the values of the `v i` at the second coordinates of `g`, in the image of `F` and
evaluated at the first component of `g`, is the value of `F` at `g`. -/
theorem coeff_restrictedLaurentAlgEquiv_apply_mk
    (F : 𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
      (integralSubgroup fun i ↦ (H i).prod (V i)) R)
    (g : (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))) :
    (restrictedLaurentAlgEquiv R hv hV F).coeff (restrictedProductFinsupp v (fun i ↦ (hV i).ge)
          (restrictedProductProd H V g.val).2).toAdd
        (HeckeCoset.mk (integralSubgroup H) (integralSubgroup H)
          ⟨(restrictedProductProd H V g.val).1, Submonoid.mem_top _⟩) =
      F (HeckeCoset.mk (integralSubgroup fun i ↦ (H i).prod (V i))
        (integralSubgroup fun i ↦ (H i).prod (V i)) g) := by
  have (i : ι) : (V i).Normal := hV i ▸ inferInstance
  have h := coeff_prodQuotientAlgEquiv_apply_mk R (restrictedSplitAlgEquiv R F)
    ⟨(restrictedProductProd H V g.val).1, Submonoid.mem_top _⟩ (restrictedProductProd H V g.val).2
  rw [← restrictedSplitAlgEquiv_apply_mk, ← h,
    ← (MulEquiv.symm_apply_eq _).mpr (restrictedProductFinsuppQuotientEquiv_coe hv hV _).symm]
  simp only [restrictedLaurentAlgEquiv, AlgEquiv.trans_apply,
    AddMonoidAlgebra.coeff_toMultiplicativeAlgEquiv_symm_apply,
    Finsupp.mapDomain_equiv_apply, Multiplicative.toAdd_symm_eq, MonoidAlgebra.coeff_domCongr,
    ofAdd_toAdd]

/-- `restrictedLaurentAlgEquiv` sends the Hecke ring of the restricted product of the `G i` to the
constants. -/
@[simp]
theorem restrictedLaurentAlgEquiv_restrictedInlAlgHom
    (f : 𝕋 (⊤ : Submonoid (RestrictedProductGroup H)) (integralSubgroup H) R) :
    restrictedLaurentAlgEquiv R hv hV (restrictedInlAlgHom V R f) =
      AddMonoidAlgebra.single 0 f := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [map_zero, AddMonoidAlgebra.single_zero]
  | hadd _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, AddMonoidAlgebra.single_add]
  | hsingle D a =>
  induction D using HeckeCoset.induction with | h g =>
  rw [restrictedInlAlgHom_single_mk, restrictedLaurentAlgEquiv_single_mk]
  simp only [MulEquiv.apply_symm_apply, map_one, toAdd_one]

/-- The inverse of `restrictedLaurentAlgEquiv` on constants. -/
@[simp]
theorem restrictedLaurentAlgEquiv_symm_single_zero
    (f : 𝕋 (⊤ : Submonoid (RestrictedProductGroup H)) (integralSubgroup H) R) :
    (restrictedLaurentAlgEquiv R hv hV).symm (AddMonoidAlgebra.single 0 f) =
      restrictedInlAlgHom V R f :=
  (AlgEquiv.symm_apply_eq _).mpr (restrictedLaurentAlgEquiv_restrictedInlAlgHom R hv hV f).symm

/-- **`restrictedLaurentAlgEquiv` sends an element of `restrictedLeftFactor` to the constant given
by its restriction.** -/
@[simp]
theorem restrictedLaurentAlgEquiv_coe_restrictedLeftFactor (F : restrictedLeftFactor H V R) :
    restrictedLaurentAlgEquiv R hv hV F =
      AddMonoidAlgebra.single 0 (restrictedLeftFactorAlgEquiv H V R F) := by
  rw [← restrictedLaurentAlgEquiv_restrictedInlAlgHom R hv hV,
    restrictedInlAlgHom_restrictedLeftFactorAlgEquiv]

/-- **`restrictedLaurentAlgEquiv` on the units coming from the `K i`**: for `x ∈ K i`, it sends the
`n`-th power of the double coset of the element with coordinate `(1, x)` at `i` and `1` elsewhere to
the monomial with exponent `n * v i x` at `i` and `0` elsewhere. -/
@[simp]
theorem restrictedLaurentAlgEquiv_ofFactorUnit_zpow {i : ι} {x : K i}
    (hx : ((1, x) : G i × K i) ∈ normalizer ((H i).prod (V i) : Set (G i × K i))) (n : ℤ) :
    restrictedLaurentAlgEquiv R hv hV
        (↑(ofFactorUnit (fun i ↦ (H i).prod (V i)) R hx ^ n) :
          𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
            (integralSubgroup fun i ↦ (H i).prod (V i)) R) =
      AddMonoidAlgebra.single (Finsupp.single i (n * (v i x).toAdd)) 1 := by
  classical
  rw [val_ofFactorUnit_zpow, restrictedLaurentAlgEquiv_single_mk, one_def, HeckeCoset.one_def]
  simp only [restrictedProductProd_mulSingle, Prod.pow_mk, _root_.one_zpow,
    RestrictedProduct.mulSingle_one, restrictedProductFinsupp_mulSingle, toAdd_ofAdd, map_zpow,
    toAdd_zpow, smul_eq_mul]

/-- `restrictedLaurentAlgEquiv` on the unit coming from `x ∈ K i`: the monomial with exponent
`v i x` at `i` and `0` elsewhere. -/
@[simp]
theorem restrictedLaurentAlgEquiv_ofFactorUnit {i : ι} {x : K i}
    (hx : ((1, x) : G i × K i) ∈ normalizer ((H i).prod (V i) : Set (G i × K i))) :
    restrictedLaurentAlgEquiv R hv hV
        (ofFactorUnit (fun i ↦ (H i).prod (V i)) R hx :
          𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
            (integralSubgroup fun i ↦ (H i).prod (V i)) R) =
      AddMonoidAlgebra.single (Finsupp.single i (v i x).toAdd) 1 := by
  simpa only [zpow_one, _root_.one_mul] using
    restrictedLaurentAlgEquiv_ofFactorUnit_zpow R hv hV hx 1

/-- `restrictedLaurentAlgEquiv` on the inverse of the unit coming from `x ∈ K i`: the monomial with
exponent `-v i x` at `i` and `0` elsewhere. -/
@[simp]
theorem restrictedLaurentAlgEquiv_ofFactorUnit_inv {i : ι} {x : K i}
    (hx : ((1, x) : G i × K i) ∈ normalizer ((H i).prod (V i) : Set (G i × K i))) :
    restrictedLaurentAlgEquiv R hv hV
        (↑(ofFactorUnit (fun i ↦ (H i).prod (V i)) R hx)⁻¹ :
          𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
            (integralSubgroup fun i ↦ (H i).prod (V i)) R) =
      AddMonoidAlgebra.single (Finsupp.single i (-(v i x).toAdd)) 1 := by
  simpa only [_root_.zpow_neg_one, _root_.neg_one_mul] using
    restrictedLaurentAlgEquiv_ofFactorUnit_zpow R hv hV hx (-1)

section Uniformizer

variable {t : ∀ i, K i} (ht : ∀ i, v i (t i) = .ofAdd 1)

include ht

/-- **The coefficients of the Laurent presentation**, when `v i (t i) = 1`: the coefficient of the
monomial with exponents `n` in the image of `F`, evaluated at `g`, is the value of `F` at the
element with first component `g` and second coordinates `t i ^ n i`. -/
theorem coeff_restrictedLaurentAlgEquiv_apply_mk_zpow
    (F : 𝕋 (⊤ : Submonoid (RestrictedProductGroup fun i ↦ (H i).prod (V i)))
      (integralSubgroup fun i ↦ (H i).prod (V i)) R) (n : ι →₀ ℤ)
    (g : (⊤ : Submonoid (RestrictedProductGroup H))) :
    (restrictedLaurentAlgEquiv R hv hV F).coeff n
        (HeckeCoset.mk (integralSubgroup H) (integralSubgroup H) g) =
      F (HeckeCoset.mk (integralSubgroup fun i ↦ (H i).prod (V i))
        (integralSubgroup fun i ↦ (H i).prod (V i))
          ⟨(restrictedProductProd H V).symm (g, restrictedProductZPow V t n),
            Submonoid.mem_top _⟩) := by
  rw [← coeff_restrictedLaurentAlgEquiv_apply_mk R hv hV]
  simp only [MulEquiv.apply_symm_apply, restrictedProductFinsupp_restrictedProductZPow v _ ht,
    toAdd_ofAdd]

/-- **The inverse of `restrictedLaurentAlgEquiv` on monomials**, when `v i (t i) = 1`: the double
coset of `g` times the monomial with exponents `n` goes to the double coset of the element with
first component `g` and second coordinates `t i ^ n i`. -/
theorem restrictedLaurentAlgEquiv_symm_single_single_mk (n : ι →₀ ℤ)
    (g : (⊤ : Submonoid (RestrictedProductGroup H))) (a : R) :
    (restrictedLaurentAlgEquiv R hv hV).symm (AddMonoidAlgebra.single n
        (single R (HeckeCoset.mk (integralSubgroup H) (integralSubgroup H) g) a)) =
      single R (HeckeCoset.mk (integralSubgroup fun i ↦ (H i).prod (V i))
        (integralSubgroup fun i ↦ (H i).prod (V i))
          ⟨(restrictedProductProd H V).symm (g, restrictedProductZPow V t n),
            Submonoid.mem_top _⟩) a := by
  rw [AlgEquiv.symm_apply_eq, restrictedLaurentAlgEquiv_single_mk]
  simp only [MulEquiv.apply_symm_apply, restrictedProductFinsupp_restrictedProductZPow v _ ht,
    toAdd_ofAdd]

end Uniformizer

end HeckeCosetModule

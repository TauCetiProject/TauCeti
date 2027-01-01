/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.FieldTheory.Galois.Complex

/-!
# The complex points of a real torus and the coinvariants of its cocharacters

Let `T` be a torus over `ℝ` with coordinate Hopf algebra `H`, let `σ` be complex conjugation and let
`X_* = Hom(X, ℤ)` be the group of cocharacters of `T` over `ℂ`. A cocharacter `μ` gives the pair
`(μ + σ μ, μ(-1))` of a `σ`-invariant cocharacter and a point of `T(ℂ)`. This file shows that every
pair `(ν, b)` with `σ ν = ν` and `b · σ(b) = ν(-1)` has this form, up to replacing `b` by
`g · b · σ(g)⁻¹`, and that two cocharacters give the same pair up to this change exactly when they
have the same class in the coinvariants of `σ` on `X_*`.

The pairs `(ν, b)` are the algebraic 1-cocycles `(ν, x)` of the Weil group of `ℝ` in `T(ℂ)`, with
`b = x(j)`. So this is the calculation behind Kottwitz's bijection `B(ℝ, T) ≅ X_*(T)_Γ`. The pairs
with `ν = 0` are the 1-cocycles of `Gal(ℂ/ℝ)` in `T(ℂ)`.

Assume that `H` splits over `ℂ` and that the character group is free over `ℤ`. Both results use
these hypotheses.

## Main results

* `TauCeti.MultiplicativeType.exists_eq_mul_pointOfCocharacter_neg_one_mul_inv`:
  every pair comes from a
  cocharacter.
* `TauCeti.MultiplicativeType.exists_eq_sub_cocharacterAut_iff`: two cocharacters give equivalent
  pairs exactly when their difference is `l - σ l` for a cocharacter `l`.

The resulting isomorphism of `B(ℝ, T)` with the coinvariants is
`TauCeti.ClassFieldTheory.WeilGroupReal.torusKottwitzMulEquiv`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, (1.3) and §1.3.3.
-/

public section

open Complex WithConv
open scoped ComplexConjugate TensorProduct

namespace TauCeti.MultiplicativeType

variable {H : Type*} [CommRing H] [HopfAlgebra ℝ H] (hsplit : SplitsOver ℝ ℂ H)

/-- Complex conjugation acts on the characters as an involution. -/
private theorem conjAe_smul_smul (χ : CharacterGroup ℝ ℂ H) : conjAe • conjAe • χ = χ := by
  rw [smul_smul, Algebra.IsQuadraticExtension.algEquiv_mul_self, one_smul]

private theorem cocharacterAut_conjAe_apply (l : CocharacterGroup ℝ ℂ H)
    (χ : CharacterGroup ℝ ℂ H) :
    cocharacterAut H conjAe l (.ofMul χ) = l (.ofMul (conjAe • χ)) := by
  rw [cocharacterAut_apply_ofMul, conjAe_inv]

/-- Complex conjugation acts on the cocharacters as an involution. -/
@[simp]
theorem cocharacterAut_conjAe_conjAe (l : CocharacterGroup ℝ ℂ H) :
    cocharacterAut H conjAe (cocharacterAut H conjAe l) = l := by
  simpa [Function.IsPeriodicPt, Function.IsFixedPt] using
    isPeriodicPt_cocharacterAut (σ := conjAe) (n := 2)
      (by simp [Function.IsPeriodicPt, Function.IsFixedPt, conjAe_smul_smul]) l

private theorem splitPoints_mapValue_conjAe (b : WithConv (H →ₐ[ℝ] ℂ))
    (χ : CharacterGroup ℝ ℂ H) :
    splitPointsMulEquiv ℂ hsplit (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) b) χ =
      Units.map (conjAe : ℂ →* ℂ) (splitPointsMulEquiv ℂ hsplit b (conjAe • χ)) := by
  rw [splitPointsMulEquiv_mapValue_algEquiv, MonoidHom.conjComp_apply_apply,
    MulDistribMulAction.toMulEquiv_symm_apply, conjAe_inv]

/-- The homomorphism `χ ↦ conj (v (σ χ))` for a homomorphism `v` from the characters to `ℂ`. -/
private noncomputable def conjComp (v : Additive (CharacterGroup ℝ ℂ H) →+ ℂ) :
    Additive (CharacterGroup ℝ ℂ H) →+ ℂ :=
  (starRingEnd ℂ).toAddMonoidHom.comp
    (v.comp (MulDistribMulAction.toMonoidHom _ conjAe).toAdditive)

private theorem conjComp_ofMul (v : Additive (CharacterGroup ℝ ℂ H) →+ ℂ)
    (χ : CharacterGroup ℝ ℂ H) :
    conjComp v (.ofMul χ) = conj (v (.ofMul (conjAe • χ))) :=
  rfl

/-- If `v` is a logarithm of the point `g`, then `-conj ∘ v ∘ σ` is a logarithm of `σ(g)`. -/
private theorem ofMul_splitPoints_mapValue_conjAe {g : WithConv (H →ₐ[ℝ] ℂ)}
    {v : Additive (CharacterGroup ℝ ℂ H) →+ ℂ}
    (hv : ∀ χ, expPiIMulHom (v (.ofMul χ)) = .ofMul (splitPointsMulEquiv ℂ hsplit g χ))
    (χ : CharacterGroup ℝ ℂ H) :
    Additive.ofMul (splitPointsMulEquiv ℂ hsplit
      (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) g) χ) = expPiIMulHom (-conjComp v (.ofMul χ)) := by
  have h := map_conj_expPiIMulHom (v (.ofMul (conjAe • χ)))
  rw [hv, toMul_ofMul] at h
  rw [splitPoints_mapValue_conjAe, h, ofMul_toMul, conjComp_ofMul]

/-- The cocharacter `l` is a logarithm of the point `l(-1)`. -/
private theorem ofMul_splitPoints_pointOfCocharacter (l : CocharacterGroup ℝ ℂ H)
    (χ : CharacterGroup ℝ ℂ H) :
    Additive.ofMul (splitPointsMulEquiv ℂ hsplit
      (pointOfCocharacter hsplit (-1) (.ofAdd l)) χ) = expPiIMulHom (l (.ofMul χ)) := by
  rw [splitPointsMulEquiv_pointOfCocharacter, MonoidHom.ofIntDual_apply_apply, toAdd_ofAdd,
    expPiIMulHom_intCast]

/-- The logarithm of the twisted product at a character, given a logarithm of `g`. -/
private theorem ofMul_splitPoints_twisted_product {g : WithConv (H →ₐ[ℝ] ℂ)}
    {v : Additive (CharacterGroup ℝ ℂ H) →+ ℂ}
    (hv : ∀ χ, expPiIMulHom (v (.ofMul χ)) = .ofMul (splitPointsMulEquiv ℂ hsplit g χ))
    (μ : CocharacterGroup ℝ ℂ H) (χ : CharacterGroup ℝ ℂ H) :
    Additive.ofMul (splitPointsMulEquiv ℂ hsplit
      (g * pointOfCocharacter hsplit (-1) (.ofAdd μ) *
        (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) g)⁻¹) χ) =
      expPiIMulHom (v (.ofMul χ) + μ (.ofMul χ) + conjComp v (.ofMul χ)) := by
  simp only [map_mul, map_inv, _root_.mul_apply, _root_.inv_apply, ofMul_mul, ofMul_inv,
    ← hv, ofMul_splitPoints_mapValue_conjAe hsplit hv, ofMul_splitPoints_pointOfCocharacter,
    map_add, map_neg, neg_neg]

/-- If `v - conj ∘ v ∘ σ - ν = 2 l` and `σ ν = ν`, then `ν = -(l + σ l)`. -/
private theorem eq_neg_add_neg_of_sub_eq_two_mul {ν l : CocharacterGroup ℝ ℂ H}
    (hν : cocharacterAut H conjAe ν = ν) {v : Additive (CharacterGroup ℝ ℂ H) →+ ℂ}
    (hl : ∀ x, v x - conjComp v x - ν x = 2 * (l x : ℂ)) :
    ν = -l + cocharacterAut H conjAe (-l) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  have hν1 : ν (.ofMul (conjAe • χ)) = ν (.ofMul χ) := by
    rw [← cocharacterAut_conjAe_apply, hν]
  have h1 := hl (.ofMul χ)
  have h2 := congrArg conj (hl (.ofMul (conjAe • χ)))
  rw [conjComp_ofMul] at h1 h2
  rw [conjAe_smul_smul, hν1] at h2
  simp only [map_sub, map_mul, map_intCast, conj_conj, Complex.conj_ofNat] at h2
  have h : (ν (.ofMul χ) : ℂ) = -l (.ofMul χ) + -l (.ofMul (conjAe • χ)) := by
    linear_combination (-1 / 2 : ℂ) * h1 + (-1 / 2 : ℂ) * h2
  rw [LinearMap.add_apply, cocharacterAut_conjAe_apply, LinearMap.neg_apply, LinearMap.neg_apply]
  exact_mod_cast h

variable [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))]

/-- **Every pair comes from a cocharacter.** Let `T` be a torus over `ℝ`, `ν` a cocharacter over `ℂ`
that is invariant under complex conjugation `σ`, and `b ∈ T(ℂ)` with `b · σ(b) = ν(-1)`. Then there
are a cocharacter `μ` with `ν = μ + σ μ` and a point `g ∈ T(ℂ)` with `b = g · μ(-1) · σ(g)⁻¹`. -/
theorem exists_eq_mul_pointOfCocharacter_neg_one_mul_inv {ν : CocharacterGroup ℝ ℂ H}
    (hν : cocharacterAut H conjAe ν = ν) {b : WithConv (H →ₐ[ℝ] ℂ)}
    (hb : b * AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) b =
      pointOfCocharacter hsplit (-1) (.ofAdd ν)) :
    ∃ (μ : CocharacterGroup ℝ ℂ H) (g : WithConv (H →ₐ[ℝ] ℂ)),
      ν = μ + cocharacterAut H conjAe μ ∧
        b = g * pointOfCocharacter hsplit (-1) (.ofAdd μ) *
          (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) g)⁻¹ := by
  obtain ⟨v, hv'⟩ := exists_expPiIMulHom_eq (splitPointsMulEquiv ℂ hsplit b).toAdditive
  have hv (χ : CharacterGroup ℝ ℂ H) :
    expPiIMulHom (v (.ofMul χ)) = .ofMul (splitPointsMulEquiv ℂ hsplit b χ) :=
    hv' (.ofMul χ)
  -- `v - conj ∘ v ∘ σ - ν` has values in the kernel `2 ℤ` of the exponential map
  obtain ⟨l, hl⟩ := exists_eq_two_mul_dual
    (v := v - conjComp v - (Int.castAddHom ℂ).comp ν.toAddMonoidHom) fun x ↦ by
      obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
      have h := congrArg (fun p ↦ Additive.ofMul (splitPointsMulEquiv ℂ hsplit p χ)) hb
      simp only [map_mul, _root_.mul_apply, ofMul_mul, ← hv,
        ofMul_splitPoints_mapValue_conjAe hsplit hv, ofMul_splitPoints_pointOfCocharacter] at h
      rw [← map_add, ← sub_eq_zero, ← map_sub, ← sub_eq_add_neg] at h
      exact h
  have hl' (x : Additive (CharacterGroup ℝ ℂ H)) : v x - conjComp v x - ν x = 2 * (l x : ℂ) :=
    hl x
  have hνl := eq_neg_add_neg_of_sub_eq_two_mul hν hl'
  let u : Additive (CharacterGroup ℝ ℂ H) →+ ℂ :=
    (AddMonoidHom.mulLeft (1 / 2 : ℂ)).comp (v - (Int.castAddHom ℂ).comp l.toAddMonoidHom)
  have hu (x : Additive (CharacterGroup ℝ ℂ H)) : u x = 1 / 2 * (v x - l x) := by
    simp only [u, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, sub_apply,
      Int.coe_castAddHom, LinearMap.toAddMonoidHom_coe]
  let g := (splitPointsMulEquiv ℂ hsplit).symm (MonoidHom.toAdditive.symm (expPiIMulHom.comp u))
  have hg (χ : CharacterGroup ℝ ℂ H) :
      expPiIMulHom (u (.ofMul χ)) = .ofMul (splitPointsMulEquiv ℂ hsplit g χ) := by
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨-l, g, hνl, (splitPointsMulEquiv ℂ hsplit).injective <|
    MonoidHom.ext fun χ ↦ Additive.ofMul.injective ?_⟩
  rw [ofMul_splitPoints_twisted_product hsplit hg, ← hv, ← sub_eq_zero, ← map_sub]
  have h1 := hl' (.ofMul χ)
  have h2 := congrArg (Int.cast : ℤ → ℂ) (LinearMap.congr_fun hνl (.ofMul χ))
  rw [LinearMap.add_apply, cocharacterAut_conjAe_apply, LinearMap.neg_apply,
    LinearMap.neg_apply] at h2
  have h : v (.ofMul χ) - (u (.ofMul χ) + ((-l) (.ofMul χ) : ℤ) +
      conjComp u (.ofMul χ)) = ((2 * l (.ofMul χ) : ℤ) : ℂ) := by
    rw [conjComp_ofMul] at h1 ⊢
    rw [hu, hu, LinearMap.neg_apply]
    push_cast at h2 ⊢
    simp only [map_mul, map_sub, map_div₀, map_one, Complex.conj_ofNat, map_intCast]
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  rw [h, expPiIMulHom_intCast, zpow_mul]
  simp

/-- **Two cocharacters give equivalent pairs exactly when they agree in the coinvariants.** For
cocharacters `μ` and `μ'` of a torus over `ℝ`, the pairs `(μ + σ μ, μ(-1))` and
`(μ' + σ μ', μ'(-1))` agree up to a point `g`, that is
`μ + σ μ = μ' + σ μ'` and `μ(-1) = g · μ'(-1) · σ(g)⁻¹`, exactly when
`μ - μ' = l - σ l` for a cocharacter `l`. -/
theorem exists_eq_sub_cocharacterAut_iff {μ μ' : CocharacterGroup ℝ ℂ H} :
    (∃ l : CocharacterGroup ℝ ℂ H, μ - μ' = l - cocharacterAut H conjAe l) ↔
      μ + cocharacterAut H conjAe μ = μ' + cocharacterAut H conjAe μ' ∧
        ∃ g : WithConv (H →ₐ[ℝ] ℂ), pointOfCocharacter hsplit (-1) (.ofAdd μ) =
          g * pointOfCocharacter hsplit (-1) (.ofAdd μ') *
            (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) g)⁻¹ := by
  constructor
  · rintro ⟨l, hl⟩
    obtain rfl : μ = l - cocharacterAut H conjAe l + μ' := eq_add_of_sub_eq hl
    refine ⟨by rw [map_add, map_sub, cocharacterAut_conjAe_conjAe]; abel,
      pointOfCocharacter hsplit (-1) (.ofAdd l), ?_⟩
    rw [mapValue_pointOfCocharacter, Units.map_neg_one conjAe,
       ← map_inv, ← map_mul, ← map_mul, ← ofAdd_neg,
      ← ofAdd_add, ← ofAdd_add]
    congr 2
    abel
  · rintro ⟨h, g, hg⟩
    obtain ⟨v, hv'⟩ := exists_expPiIMulHom_eq (splitPointsMulEquiv ℂ hsplit g).toAdditive
    have hv (χ : CharacterGroup ℝ ℂ H) :
      expPiIMulHom (v (.ofMul χ)) = .ofMul (splitPointsMulEquiv ℂ hsplit g χ) :=
      hv' (.ofMul χ)
    obtain ⟨l, hl⟩ := exists_eq_two_mul_dual (v := (Int.castAddHom ℂ).comp μ.toAddMonoidHom -
      (v + (Int.castAddHom ℂ).comp μ'.toAddMonoidHom + conjComp v)) fun x ↦ by
        obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
        have h1 := congrArg (fun p ↦ Additive.ofMul (splitPointsMulEquiv ℂ hsplit p χ)) hg
        rw [ofMul_splitPoints_pointOfCocharacter, ofMul_splitPoints_twisted_product hsplit hv,
          ← sub_eq_zero, ← map_sub] at h1
        exact h1
    have hl' (x : Additive (CharacterGroup ℝ ℂ H)) :
        (μ x : ℂ) - (v x + μ' x + conjComp v x) = 2 * l x := hl x
    refine ⟨l, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
    have h1 := hl' (.ofMul χ)
    have h2 := congrArg conj (hl' (.ofMul (conjAe • χ)))
    have h3 := congrArg (Int.cast : ℤ → ℂ) (LinearMap.congr_fun h (.ofMul χ))
    rw [conjComp_ofMul] at h1 h2
    rw [conjAe_smul_smul] at h2
    simp only [map_sub, map_add, map_mul, map_intCast, conj_conj, Complex.conj_ofNat] at h2
    rw [LinearMap.add_apply, LinearMap.add_apply, cocharacterAut_conjAe_apply,
      cocharacterAut_conjAe_apply] at h3
    push_cast at h3
    rw [LinearMap.sub_apply, LinearMap.sub_apply, cocharacterAut_conjAe_apply]
    have h5 : (μ (.ofMul χ) - μ' (.ofMul χ) : ℂ) = l (.ofMul χ) - l (.ofMul (conjAe • χ)) := by
      linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * h3
    exact_mod_cast h5

end TauCeti.MultiplicativeType

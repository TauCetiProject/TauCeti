/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.SpecialFunctions.Complex.Log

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

## Main results

* `TauCeti.MultiplicativeType.exists_eq_pointOfCocharacter_neg_one_mul`: every pair comes from a
  cocharacter.
* `TauCeti.MultiplicativeType.exists_eq_sub_cocharacterAut_iff`: two cocharacters give equivalent
  pairs exactly when their difference is `l - σ l` for a cocharacter `l`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, (1.3) and §1.3.3.
-/

public section

open Complex WithConv
open scoped ComplexConjugate TensorProduct

namespace TauCeti.MultiplicativeType

/-- The homomorphism `z ↦ exp(π i z)` from `ℂ` to `ℂˣ`. -/
private noncomputable def expPiI : ℂ →+ Additive ℂˣ where
  toFun z := .ofMul (Units.mk0 (exp (Real.pi * I * z)) (exp_ne_zero _))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp
  map_add' z w := by
    apply Additive.toMul.injective
    ext
    simp [mul_add, exp_add]

private theorem val_expPiI (z : ℂ) :
    ((expPiI z).toMul : ℂ) = exp (Real.pi * I * z) :=
  rfl

private theorem expPiI_surjective : Function.Surjective expPiI := fun u ↦ by
  have hpi : (Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨log (u.toMul : ℂ) / (Real.pi * I), Additive.toMul.injective (Units.ext ?_)⟩
  rw [val_expPiI, mul_div_cancel₀ _ hpi, exp_log u.toMul.ne_zero]

private theorem exists_eq_two_mul {z : ℂ} (h : expPiI z = 0) : ∃ n : ℤ, z = 2 * n := by
  have h' : exp (Real.pi * I * z) = 1 := by rw [← val_expPiI, h]; rfl
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h'
  have hpi : (Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact ⟨n, mul_left_cancel₀ hpi (by rw [hn]; ring)⟩

private theorem expPiI_intCast (n : ℤ) : expPiI n = .ofMul ((-1) ^ n) := by
  apply Additive.toMul.injective
  ext
  rw [val_expPiI, toMul_ofMul, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one,
    ← exp_pi_mul_I, ← exp_intCast_mul]
  ring_nf

private theorem map_conj_expPiI (z : ℂ) :
    Units.map (conjAe : ℂ →* ℂ) (expPiI z).toMul = (expPiI (-conj z)).toMul := by
  ext
  have h : conj (exp (Real.pi * I * z)) = exp (Real.pi * I * -conj z) := by
    rw [← exp_conj]
    simp
  exact h

variable {X : Type*} [CommGroup X] [Module.Free ℤ (Additive X)]

/-- Every homomorphism from a free abelian group to `ℂˣ` has a logarithm. -/
private theorem exists_expPiI_eq (f : X →* ℂˣ) :
    ∃ v : Additive X →+ ℂ, ∀ x, expPiI (v (.ofMul x)) = .ofMul (f x) := by
  obtain ⟨v, hv⟩ := Module.projective_lifting_property expPiI.toIntLinearMap
    f.toAdditive.toIntLinearMap expPiI_surjective
  exact ⟨v.toAddMonoidHom, fun x ↦ LinearMap.congr_fun hv (.ofMul x)⟩

omit [Module.Free ℤ (Additive X)] in
/-- A homomorphism to `ℂ` that `expPiI` kills is twice an integral one. -/
private theorem exists_eq_two_mul_dual {v : Additive X →+ ℂ} (h : ∀ x, expPiI (v x) = 0) :
    ∃ l : Module.Dual ℤ (Additive X), ∀ x, v x = 2 * (l x : ℂ) := by
  choose l hl using fun x ↦ exists_eq_two_mul (h x)
  refine ⟨(AddMonoidHom.mk' l fun x y ↦ ?_).toIntLinearMap, hl⟩
  have h2 := map_add v x y
  rw [hl, hl, hl, ← mul_add] at h2
  exact_mod_cast mul_left_cancel₀ two_ne_zero h2

variable {H : Type*} [CommRing H] [HopfAlgebra ℝ H] (hsplit : SplitsOver ℝ ℂ H)

/-- Complex conjugation acts on the characters as an involution. -/
private theorem conjAe_smul_smul (χ : CharacterGroup ℝ ℂ H) : conjAe • conjAe • χ = χ := by
  have h : conjAe * conjAe = 1 := AlgEquiv.ext fun z ↦ conj_conj z
  rw [smul_smul, h, one_smul]

private theorem conjAe_inv : (conjAe)⁻¹ = conjAe :=
  inv_eq_of_mul_eq_one_left (AlgEquiv.ext fun z ↦ conj_conj z)

private theorem cocharacterAut_conjAe_apply (l : CocharacterGroup ℝ ℂ H)
    (χ : CharacterGroup ℝ ℂ H) :
    cocharacterAut H conjAe l (.ofMul χ) = l (.ofMul (conjAe • χ)) := by
  rw [cocharacterAut_apply_ofMul, conjAe_inv]

private theorem splitPoints_mapValue_conjAe (b : WithConv (H →ₐ[ℝ] ℂ))
    (χ : CharacterGroup ℝ ℂ H) :
    splitPointsMulEquiv ℂ hsplit (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) b) χ =
      Units.map (conjAe : ℂ →* ℂ) (splitPointsMulEquiv ℂ hsplit b (conjAe • χ)) := by
  rw [splitPointsMulEquiv_mapValue_algEquiv, MonoidHom.conjComp_apply_apply,
    MulDistribMulAction.toMulEquiv_symm_apply, conjAe_inv]

private theorem conj_two : conj (2 : ℂ) = 2 :=
  map_ofNat (starRingEnd ℂ) 2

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
    (hv : ∀ χ, expPiI (v (.ofMul χ)) = .ofMul (splitPointsMulEquiv ℂ hsplit g χ))
    (χ : CharacterGroup ℝ ℂ H) :
    Additive.ofMul (splitPointsMulEquiv ℂ hsplit
      (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) g) χ) = expPiI (-conjComp v (.ofMul χ)) := by
  have h := map_conj_expPiI (v (.ofMul (conjAe • χ)))
  rw [hv, toMul_ofMul] at h
  rw [splitPoints_mapValue_conjAe, h, ofMul_toMul, conjComp_ofMul]

/-- The cocharacter `l` is a logarithm of the point `l(-1)`. -/
private theorem ofMul_splitPoints_pointOfCocharacter (l : CocharacterGroup ℝ ℂ H)
    (χ : CharacterGroup ℝ ℂ H) :
    Additive.ofMul (splitPointsMulEquiv ℂ hsplit
      (pointOfCocharacter hsplit (-1) (.ofAdd l)) χ) = expPiI (l (.ofMul χ)) := by
  rw [splitPointsMulEquiv_pointOfCocharacter, MonoidHom.ofIntDual_apply_apply, toAdd_ofAdd,
    expPiI_intCast]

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
  simp only [map_sub, map_mul, map_intCast, conj_conj, conj_two] at h2
  have h : (ν (.ofMul χ) : ℂ) = -l (.ofMul χ) + -l (.ofMul (conjAe • χ)) := by
    linear_combination (-1 / 2 : ℂ) * h1 + (-1 / 2 : ℂ) * h2
  rw [LinearMap.add_apply, cocharacterAut_conjAe_apply, LinearMap.neg_apply, LinearMap.neg_apply]
  exact_mod_cast h

variable [Module.Free ℤ (Additive (CharacterGroup ℝ ℂ H))]

/-- **Every pair comes from a cocharacter.** Let `T` be a torus over `ℝ`, `ν` a cocharacter over `ℂ`
that is invariant under complex conjugation `σ`, and `b ∈ T(ℂ)` with `b · σ(b) = ν(-1)`. Then there
are a cocharacter `μ` with `ν = μ + σ μ` and a point `g ∈ T(ℂ)` with `b = g · μ(-1) · σ(g)⁻¹`. -/
theorem exists_eq_pointOfCocharacter_neg_one_mul {ν : CocharacterGroup ℝ ℂ H}
    (hν : cocharacterAut H conjAe ν = ν) {b : WithConv (H →ₐ[ℝ] ℂ)}
    (hb : b * AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) b =
      pointOfCocharacter hsplit (-1) (.ofAdd ν)) :
    ∃ (μ : CocharacterGroup ℝ ℂ H) (g : WithConv (H →ₐ[ℝ] ℂ)),
      ν = μ + cocharacterAut H conjAe μ ∧
        b = g * pointOfCocharacter hsplit (-1) (.ofAdd μ) *
          (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) g)⁻¹ := by
  obtain ⟨v, hv⟩ := exists_expPiI_eq (splitPointsMulEquiv ℂ hsplit b)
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
  have hu (x : Additive (CharacterGroup ℝ ℂ H)) : u x = 1 / 2 * (v x - l x) := rfl
  let g := (splitPointsMulEquiv ℂ hsplit).symm (MonoidHom.toAdditive.symm (expPiI.comp u))
  have hg (χ : CharacterGroup ℝ ℂ H) :
      expPiI (u (.ofMul χ)) = .ofMul (splitPointsMulEquiv ℂ hsplit g χ) := by
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨-l, g, hνl, (splitPointsMulEquiv ℂ hsplit).injective <|
    MonoidHom.ext fun χ ↦ Additive.ofMul.injective ?_⟩
  rw [map_mul, map_mul, map_inv, _root_.mul_apply, _root_.mul_apply, _root_.inv_apply,
    ofMul_mul, ofMul_mul, ofMul_inv, ofMul_splitPoints_mapValue_conjAe hsplit hg,
    ofMul_splitPoints_pointOfCocharacter, ← hv, ← hg, ← map_neg, ← map_add, ← map_add,
    ← sub_eq_zero, ← map_sub]
  have h1 := hl' (.ofMul χ)
  have h2 := congrArg (Int.cast : ℤ → ℂ) (LinearMap.congr_fun hνl (.ofMul χ))
  rw [LinearMap.add_apply, cocharacterAut_conjAe_apply, LinearMap.neg_apply,
    LinearMap.neg_apply] at h2
  have h : v (.ofMul χ) - (u (.ofMul χ) + ((-l) (.ofMul χ) : ℤ) +
      -(-conjComp u (.ofMul χ))) = ((2 * l (.ofMul χ) : ℤ) : ℂ) := by
    rw [conjComp_ofMul] at h1 ⊢
    rw [hu, hu, LinearMap.neg_apply]
    push_cast at h2 ⊢
    simp only [map_mul, map_sub, map_div₀, map_one, conj_two, map_intCast]
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  rw [h, expPiI_intCast, zpow_mul]
  simp

/-- **Two cocharacters give equivalent pairs exactly when they agree in the coinvariants.** For
cocharacters `μ` and `μ'` of a torus over `ℝ`, the pairs `(μ + σ μ, μ(-1))` and
`(μ' + σ μ', μ'(-1))` agree up to a point `g`, that is `μ(-1) = g · μ'(-1) · σ(g)⁻¹`, exactly when
`μ - μ' = l - σ l` for a cocharacter `l`. -/
theorem exists_eq_sub_cocharacterAut_iff {μ μ' : CocharacterGroup ℝ ℂ H} :
    (∃ l : CocharacterGroup ℝ ℂ H, μ - μ' = l - cocharacterAut H conjAe l) ↔
      μ + cocharacterAut H conjAe μ = μ' + cocharacterAut H conjAe μ' ∧
        ∃ g : WithConv (H →ₐ[ℝ] ℂ), pointOfCocharacter hsplit (-1) (.ofAdd μ) =
          g * pointOfCocharacter hsplit (-1) (.ofAdd μ') *
            (AlgHom.mapValue (conjAe : ℂ →ₐ[ℝ] ℂ) g)⁻¹ := by
  have hneg : Units.map (conjAe : ℂ →* ℂ) (-1) = -1 := by ext; simp
  constructor
  · rintro ⟨l, hl⟩
    have hinv : cocharacterAut H conjAe (cocharacterAut H conjAe l) = l := by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
      rw [cocharacterAut_conjAe_apply, cocharacterAut_conjAe_apply, conjAe_smul_smul]
    obtain rfl : μ = l - cocharacterAut H conjAe l + μ' := eq_add_of_sub_eq hl
    refine ⟨by rw [map_add, map_sub, hinv]; abel, pointOfCocharacter hsplit (-1) (.ofAdd l), ?_⟩
    rw [mapValue_pointOfCocharacter, hneg, ← map_inv, ← map_mul, ← map_mul, ← ofAdd_neg,
      ← ofAdd_add, ← ofAdd_add]
    congr 2
    abel
  · rintro ⟨h, g, hg⟩
    obtain ⟨v, hv⟩ := exists_expPiI_eq (splitPointsMulEquiv ℂ hsplit g)
    obtain ⟨l, hl⟩ := exists_eq_two_mul_dual (v := (Int.castAddHom ℂ).comp μ.toAddMonoidHom -
      (v + (Int.castAddHom ℂ).comp μ'.toAddMonoidHom + -(-conjComp v))) fun x ↦ by
        obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
        have h1 := congrArg (fun p ↦ Additive.ofMul (splitPointsMulEquiv ℂ hsplit p χ)) hg
        simp only [map_mul, map_inv, _root_.mul_apply, _root_.inv_apply, ofMul_mul,
          ofMul_inv, ← hv, ofMul_splitPoints_mapValue_conjAe hsplit hv,
          ofMul_splitPoints_pointOfCocharacter] at h1
        rw [← map_neg, ← map_add, ← map_add, ← sub_eq_zero, ← map_sub] at h1
        exact h1
    have hl' (x : Additive (CharacterGroup ℝ ℂ H)) :
        (μ x : ℂ) - (v x + μ' x + -(-conjComp v x)) = 2 * l x := hl x
    refine ⟨l, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
    have h1 := hl' (.ofMul χ)
    have h2 := congrArg conj (hl' (.ofMul (conjAe • χ)))
    have h3 := congrArg (Int.cast : ℤ → ℂ) (LinearMap.congr_fun h (.ofMul χ))
    rw [conjComp_ofMul] at h1 h2
    rw [conjAe_smul_smul] at h2
    simp only [map_sub, map_add, map_neg, map_mul, map_intCast, conj_conj, conj_two] at h2
    rw [LinearMap.add_apply, LinearMap.add_apply, cocharacterAut_conjAe_apply,
      cocharacterAut_conjAe_apply] at h3
    push_cast at h3
    rw [LinearMap.sub_apply, LinearMap.sub_apply, cocharacterAut_conjAe_apply]
    have h5 : (μ (.ofMul χ) - μ' (.ofMul χ) : ℂ) = l (.ofMul χ) - l (.ofMul (conjAe • χ)) := by
      linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * h3
    exact_mod_cast h5

end TauCeti.MultiplicativeType

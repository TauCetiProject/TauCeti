/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Bessel.Conjugacy
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Intertwining.Conj

/-!
# Conjugacy of algebraic Bessel models

Let `ρ` be a representation of `U(V) × U(W)`, for example the external tensor product
of representations of the two groups. Its algebraic Bessel model for a frame `f` and
additive character `ψ` is the space of intertwining maps from the restriction along
`f.besselEmbedding` to the line of `f.besselCharacter ψ`.

Conjugating the embedded Bessel data by `(g, 1)` pulls functionals back by `ρ (g, 1)`.
We use `Representation.compConjEquiv` and restriction of intertwining maps along a
surjection to implement this pullback. The conjugacy theorem for frames then gives
a linear equivalence for arbitrary changes of frame and unit shifts of `ψ`.
The statements concern algebraic functionals, with no continuity condition.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*, §§12, 14.
-/

public section

open Representation

namespace TauCeti.SignedHermitianSpace.RelevantFrame

variable {K W V : Type*} [CommRing K] {σ : K →+* K} [RingHomInvPair σ σ]
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {i : W →ₗ[K] V} {r : ℕ} (f f' : RelevantFrame HW HV i r)
  {k X : Type*} [CommSemiring k] [AddCommMonoid X] [Module k X]
  (ρ : Representation k (HV.form.isometryGroup × HW.form.isometryGroup) X)
  {ψ ψ' : AddChar K kˣ}

section Pullback

variable (g : HV.form.isometryGroup)
  (e : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup ≃*
    f'.besselUnipotent ⋊[f'.besselAction] HW.form.isometryGroup)
  (he : ∀ p, f'.besselEmbedding (e p) = MulAut.conj (g, 1) (f.besselEmbedding p))
  (hψ : (f'.besselCharacter ψ').comp e.toMonoidHom = f.besselCharacter ψ)

/-- Pull back Bessel functionals along a conjugacy of the embedded subgroups and characters. -/
noncomputable def besselModelCongr :
    IntertwiningMap (ρ.comp f'.besselEmbedding) (ofLinearCharacter (f'.besselCharacter ψ')) ≃ₗ[k]
      IntertwiningMap (ρ.comp f.besselEmbedding) (ofLinearCharacter (f.besselCharacter ψ)) := by
  let u := ρ.compConjEquiv f.besselEmbedding (g, 1)
  let v : Representation.Equiv (ρ.comp f.besselEmbedding)
      ((ρ.comp f'.besselEmbedding).comp e.toMonoidHom) :=
    .mk u.toLinearEquiv fun p ↦ by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he,
        Representation.Equiv.toLinearEquiv_toLinearMap] using u.isIntertwining' p
  let w : Representation.Equiv (ofLinearCharacter (f.besselCharacter ψ))
      ((ofLinearCharacter (f'.besselCharacter ψ')).comp e.toMonoidHom) :=
    .mk (LinearEquiv.refl k k) fun p ↦ by rw [ofLinearCharacter_comp, hψ]; simp
  exact (IntertwiningMap.resLinearEquivOfSurjective e.toMonoidHom
    (by rw [MulEquiv.coe_toMonoidHom]; exact e.surjective)).trans
    (v.intertwiningMapCongr w).symm

/-- Pullback evaluates on the translate by the conjugating element. -/
@[simp]
theorem besselModelCongr_apply
    (ℓ : IntertwiningMap (ρ.comp f'.besselEmbedding) (ofLinearCharacter (f'.besselCharacter ψ')))
    (x : X) : f.besselModelCongr f' ρ g e he hψ ℓ x = ℓ (ρ (g, 1) x) := by
  simp only [besselModelCongr, LinearEquiv.trans_apply,
    IntertwiningMap.resLinearEquivOfSurjective_apply,
    Representation.Equiv.intertwiningMapCongr_symm_apply]
  simp only [← Representation.Equiv.coe_symm, Representation.Equiv.toLinearEquiv_mk',
    Representation.Equiv.mk_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
    IntertwiningMap.coe_res, Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap, compConjEquiv_apply]

/-- The inverse pullback evaluates on the translate by the inverse element. -/
@[simp]
theorem besselModelCongr_symm_apply
    (ℓ : IntertwiningMap (ρ.comp f.besselEmbedding) (ofLinearCharacter (f.besselCharacter ψ)))
    (x : X) : (f.besselModelCongr f' ρ g e he hψ).symm ℓ x = ℓ (ρ (g, 1)⁻¹ x) := by
  have h := (f.besselModelCongr f' ρ g e he hψ).apply_symm_apply ℓ
  simpa only [besselModelCongr_apply, Representation.self_inv_apply] using
    DFunLike.congr_fun h (ρ (g, 1)⁻¹ x)

/-- Pullback by the identity conjugacy is the identity on functionals. -/
@[simp]
theorem besselModelCongr_refl (ψ : AddChar K kˣ) :
    f.besselModelCongr f ρ (ψ := ψ) (ψ' := ψ) 1 (MulEquiv.refl _)
      (fun _ ↦ by simp [MulAut.conj_apply]) (by ext; simp) = LinearEquiv.refl k _ := by
  refine LinearEquiv.ext fun ℓ ↦ IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  simp [Prod.mk_one_one]

/-- Pullback along a composite conjugacy is the composite of the pullbacks in reverse order. -/
theorem besselModelCongr_trans (f'' : RelevantFrame HW HV i r) {ψ'' : AddChar K kˣ}
    (g' : HV.form.isometryGroup)
    (e' : f'.besselUnipotent ⋊[f'.besselAction] HW.form.isometryGroup ≃*
      f''.besselUnipotent ⋊[f''.besselAction] HW.form.isometryGroup)
    (he' : ∀ p, f''.besselEmbedding (e' p) = MulAut.conj (g', 1) (f'.besselEmbedding p))
    (hψ' : (f''.besselCharacter ψ'').comp e'.toMonoidHom = f'.besselCharacter ψ') :
    (f'.besselModelCongr f'' ρ g' e' he' hψ').trans (f.besselModelCongr f' ρ g e he hψ) =
      f.besselModelCongr f'' ρ (g' * g) (e.trans e') (fun p ↦ by
        rw [MulEquiv.trans_apply, he', he, ← Prod.mk_one_mul_mk_one, map_mul,
          MulAut.mul_apply]) (by rw [← hψ, ← hψ']; ext p; simp) := by
  refine LinearEquiv.ext fun ℓ ↦ IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
  simp only [IntertwiningMap.coe_toLinearMap, LinearEquiv.trans_apply,
    besselModelCongr_apply, ← Prod.mk_one_mul_mk_one, map_mul, mul_apply_eq_comp]

end Pullback

/-- Arbitrary changes of frame and unit shifts of the additive character give linearly
equivalent algebraic Bessel models. The equivalence is translation by an element fixing
the smaller space pointwise. -/
theorem exists_besselModelEquiv (ψ : AddChar K kˣ) (t : Kˣ) :
    ∃ (g : HV.form.isometryGroup)
      (E : IntertwiningMap (ρ.comp f'.besselEmbedding)
          (ofLinearCharacter (f'.besselCharacter ψ)) ≃ₗ[k]
        IntertwiningMap (ρ.comp f.besselEmbedding)
          (ofLinearCharacter (f.besselCharacter (ψ.mulShift t)))),
      (∀ w, (g : V ≃ₗ[K] V) (i w) = i w) ∧ ∀ ℓ x, E ℓ x = ℓ (ρ (g, 1) x) := by
  obtain ⟨g, e, hi, he, hψ⟩ := f.exists_besselCharacter_conj f' ψ t
  exact ⟨g, f.besselModelCongr f' ρ g e he hψ, hi, f.besselModelCongr_apply f' ρ g e he hψ⟩

end TauCeti.SignedHermitianSpace.RelevantFrame

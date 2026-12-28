/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.AwayNatCast
public import TauCeti.RingTheory.WittVector.MapEquiv
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Module.TransferInstance
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# The reduction of a lattice over the Witt vectors

Let `p` be a prime and `Λ` a finite projective lattice over the Witt vectors `W(A)` in
`W(A)[1/p]^ι`. Its *reduction* is the `A`-module `A ⊗[W(A)] Λ`, where `W(A)` acts on `A` through the
zeroth Witt coordinate; for `A` perfect of characteristic `p` this is `Λ ⧸ pΛ`. It is finite
projective. Its formation commutes with base change along a map `φ : A →+* A'` for which
`W(A') → W(A')[1/p]` is injective, for example if `A'` is perfect of characteristic `p`: there is a
`φ`-semilinear map `A ⊗ Λ → A' ⊗ Λ'` to the reduction of the base change `Λ'` of `Λ`, which exhibits
its target as the base change of its source. These maps compose. In particular, a morphism from a
perfect scheme `X` over a commutative ring to the Witt vector affine Grassmannian of `GL_n` gives a
lattice over `W(Γ(X, U))` for every affine open `U` of `X`, compatibly with restriction, and the
reductions of these lattices are the sections of a vector bundle on `X`
(`TauCeti.AffineGrassmannian.reducedLatticeBundle`).

The points of the Witt vector affine Grassmannian and of its Demazure resolutions are lattices and
chains of lattices. The steps of a chain below a lattice `Λ` are described by quotients of the
reduction of `Λ`.

## Main definitions

* `TauCeti.AffineGrassmannian.ReducedLattice Λ`: the reduction `A ⊗[W(A)] Λ`.
* `TauCeti.AffineGrassmannian.reducedLatticeMap φ h`: the semilinear map from the reduction of a
  lattice to the reduction of its base change along `φ`.

## Main results

* `TauCeti.AffineGrassmannian.reducedLatticeMap_id`,
  `TauCeti.AffineGrassmannian.reducedLatticeMap_reducedLatticeMap`: functoriality.
* `TauCeti.AffineGrassmannian.isBaseChange_of_eq_reducedLatticeMap`,
  `TauCeti.AffineGrassmannian.isLocalizedModule_of_eq_reducedLatticeMap`: the reduction commutes
  with base change, and in particular with localization.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

variable {A A' A'' : Type*} [CommRing A] [CommRing A'] [CommRing A'']
  [FaithfulSMul (WittVector p A') (Localization.Away (p : WittVector p A'))]
  [FaithfulSMul (WittVector p A'') (Localization.Away (p : WittVector p A''))]

attribute [local instance] WittVector.constantCoeffAlgebra

/-- The reduction `A ⊗[W(A)] Λ` of a lattice `Λ` over the Witt vectors `W(A)`, where `W(A)` acts on
`A` through the zeroth Witt coordinate. -/
abbrev ReducedLattice
    (Λ : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
      (ι → Localization.Away (p : WittVector p A))) :=
  A ⊗[WittVector p A] Λ.toSubmodule

variable {Λ : ProjectiveLattice (WittVector p A) (Localization.Away (p : WittVector p A))
    (ι → Localization.Away (p : WittVector p A))}
  {Λ' : ProjectiveLattice (WittVector p A') (Localization.Away (p : WittVector p A'))
    (ι → Localization.Away (p : WittVector p A'))}
  {Λ'' : ProjectiveLattice (WittVector p A'') (Localization.Away (p : WittVector p A''))
    (ι → Localization.Away (p : WittVector p A''))}

/-- The map `A ⊗ Λ → A' ⊗ Λ'` from the reduction of a lattice `Λ` to the reduction of its base
change `Λ'` along `φ : A →+* A'`, sending `a ⊗ v` to `φ a ⊗ v'` with `v'` the image of `v`. It is
semilinear over `φ`. -/
noncomputable def reducedLatticeMap (φ : A →+* A')
    (h : Λ.awayNatCastBaseChange (WittVector.map φ) = Λ') :
    ReducedLattice Λ →ₛₗ[φ] ReducedLattice Λ' :=
  (awayNatCastBaseChangeMap _ h).baseChangeₛₗ fun w ↦ by
    simp only [WittVector.algebraMap_constantCoeffAlgebra, WittVector.constantCoeff_apply,
      WittVector.map_coeff]

/-- The map of reductions sends `a ⊗ v` to `φ a ⊗ v'`, where `v'` is the image of `v`. -/
@[simp]
theorem reducedLatticeMap_tmul (φ : A →+* A')
    (h : Λ.awayNatCastBaseChange (WittVector.map φ) = Λ') (a : A) (v : Λ.toSubmodule) :
    reducedLatticeMap φ h (a ⊗ₜ v) = φ a ⊗ₜ awayNatCastBaseChangeMap _ h v :=
  LinearMap.baseChangeₛₗ_tmul ..

/-- The map of reductions attached to the identity of `A` is the identity. -/
@[simp]
theorem reducedLatticeMap_id
    [FaithfulSMul (WittVector p A) (Localization.Away (p : WittVector p A))]
    (h : Λ.awayNatCastBaseChange (WittVector.map (.id A)) = Λ) (z : ReducedLattice Λ) :
    reducedLatticeMap (.id A) h z = z := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul b v =>
    rw [reducedLatticeMap_tmul]
    refine congrArg (b ⊗ₜ ·) ?_
    generalize hf : WittVector.map (p := p) (RingHom.id A) = f at h ⊢
    obtain rfl : f = .id _ := hf.symm.trans (WittVector.map_id A)
    exact awayNatCastBaseChangeMap_id h v

/-- The maps of reductions compose. -/
theorem reducedLatticeMap_reducedLatticeMap {φ : A →+* A'} {ψ : A' →+* A''} {χ : A →+* A''}
    (hχ : χ = ψ.comp φ)
    (h : Λ.awayNatCastBaseChange (WittVector.map φ) = Λ')
    (h' : Λ'.awayNatCastBaseChange (WittVector.map ψ) = Λ'') (z : ReducedLattice Λ) :
    reducedLatticeMap ψ h' (reducedLatticeMap φ h z) =
      reducedLatticeMap χ
        (by rw [hχ, WittVector.map_comp, awayNatCastBaseChange_comp, h, h']) z := by
  have : RingHomCompTriple φ ψ χ := ⟨hχ.symm⟩
  have : RingHomCompTriple (WittVector.map φ) (WittVector.map ψ) (WittVector.map (p := p) χ) :=
    ⟨by rw [hχ, WittVector.map_comp]⟩
  refine (LinearMap.congr_fun (LinearMap.baseChangeₛₗ_comp_baseChangeₛₗ _ _ _ _) z).trans ?_
  simp only [awayNatCastBaseChangeMap_comp_awayNatCastBaseChangeMap _ h h', reducedLatticeMap]

/-- **Reduction commutes with base change.** Let `Λ'` be the base change of a lattice `Λ` along
`A → A'`. Then `A ⊗ Λ → A' ⊗ Λ'` is a base change along `A → A'`. The target may be replaced by any
`A'`-module `M` isomorphic to `A' ⊗ Λ'`, with a compatible `A`-module structure. -/
theorem isBaseChange_of_eq_reducedLatticeMap [Algebra A A'] {M : Type*} [AddCommMonoid M]
    [Module A M] [Module A' M] [IsScalarTower A A' M] (e : ReducedLattice Λ' ≃ₗ[A'] M)
    (h : Λ.awayNatCastBaseChange (WittVector.map (algebraMap A A')) = Λ')
    (l : ReducedLattice Λ →ₗ[A] M) (hl : ∀ z, l z = e (reducedLatticeMap (algebraMap A A') h z)) :
    IsBaseChange A' l := by
  -- `W(A) → A → A'` is `W(A) → W(A') → A'`, and `Λ → A ⊗ Λ → M` is `Λ → Λ' → M`.
  let := WittVector.mapAlgebra p A A'
  let : Algebra (WittVector p A) A' := ((algebraMap A A').comp WittVector.constantCoeff).toAlgebra
  have : IsScalarTower (WittVector p A) A A' := .of_algebraMap_eq' rfl
  have : IsScalarTower (WittVector p A) (WittVector p A') A' :=
    .of_algebraMap_eq fun w ↦ by
      simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, WittVector.constantCoeff_apply,
        WittVector.map_coeff]
  let : Module (WittVector p A') M := .compHom _ (algebraMap (WittVector p A') A')
  let : Module (WittVector p A) M := .compHom _ (algebraMap (WittVector p A) A')
  have : IsScalarTower (WittVector p A') A' M := .of_compHom _ _ _
  have : IsScalarTower (WittVector p A) A' M := .of_compHom _ _ _
  have : IsScalarTower (WittVector p A) A M := .to₁₂₄ _ _ A' _
  have : IsScalarTower (WittVector p A) (WittVector p A') M := .to₁₂₄ _ _ A' _
  let lΛ : Λ.toSubmodule →ₗ[WittVector p A] Λ'.toSubmodule :=
    (awayNatCastBaseChangeMap _ h).toLinearMapOfCompHom fun w v ↦
      (algebraMap_smul (WittVector p A') w v).symm
  have hlΛ (v) : lΛ v = awayNatCastBaseChangeMap _ h v :=
    congrFun (LinearMap.coe_toLinearMapOfCompHom _ _) v
  let l' : Λ'.toSubmodule →ₗ[WittVector p A'] M :=
    (e.toLinearMap.restrictScalars (WittVector p A')) ∘ₗ TensorProduct.mk _ A' _ 1
  have hl' : IsBaseChange A' l' := .of_equiv e fun _ ↦ rfl
  refine .of_comp (TensorProduct.isBaseChange (WittVector p A) Λ.toSubmodule A) ?_
  convert (isBaseChange_of_eq_awayNatCastBaseChangeMap h lΛ hlΛ).comp hl' using 1
  ext v
  exact (hl _).trans <| congrArg e <|
    (reducedLatticeMap_tmul ..).trans (congrArg₂ (· ⊗ₜ ·) (algebraMap A A').map_one (hlΛ v).symm)

/-- If `φ : A →+* A'` is the localization at a submonoid `S`, then `A ⊗ Λ → A' ⊗ Λ'` is the
localization of the reduction of `Λ` at `S`. The target may be replaced by any `A`-module `M` with
an isomorphism from `A' ⊗ Λ'` which is linear over `A`. -/
theorem isLocalizedModule_of_eq_reducedLatticeMap {φ : A →+* A'} (S : Submonoid A)
    (hφ : letI := φ.toAlgebra; IsLocalization S A')
    (h : Λ.awayNatCastBaseChange (WittVector.map φ) = Λ') {M : Type*} [AddCommMonoid M]
    [Module A M] (e : ReducedLattice Λ' ≃+ M) (he : ∀ a z, e (φ a • z) = a • e z)
    (l : ReducedLattice Λ →ₗ[A] M) (hl : ∀ z, l z = e (reducedLatticeMap φ h z)) :
    IsLocalizedModule S l := by
  let := φ.toAlgebra
  let : Module A' M := e.symm.module A'
  let e' : ReducedLattice Λ' ≃ₗ[A'] M := (e.symm.linearEquiv A').symm
  have he' (z) : e' z = e z := rfl
  have : IsScalarTower A A' M := .of_algebraMap_smul fun a m ↦ by
    obtain ⟨z, rfl⟩ := e'.surjective m
    rw [← e'.map_smul, RingHom.algebraMap_toAlgebra, he', he', he]
  -- `h` and `hl` are stated for `φ`, which is `algebraMap A A'` by definition of `φ.toAlgebra`, and
  -- `hl` for `e`, which has the same values as `e'`.
  exact (isLocalizedModule_iff_isBaseChange _ A' l).2
    (isBaseChange_of_eq_reducedLatticeMap e' h l hl)

end TauCeti.AffineGrassmannian

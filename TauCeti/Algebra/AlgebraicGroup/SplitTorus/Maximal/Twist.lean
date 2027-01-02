/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Quotient
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.AbsoluteRoot

/-!
# The characters of the twist of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a field `k`. Let the
absolute Galois group of `k` act on `G` by automorphisms `ρ σ` over `k` which preserve `T`, and let
`φ σ` be the action of `σ` on the characters of `T`. Let `G₁` be a form of `G` with cocycle `ρ`, for
an isomorphism over the algebraic closure, and let `T₁` be a closed subgroup of `G₁` over `k` which
corresponds to `T`. If `k` is perfect, then it exists: it is the twist `TauCeti.HopfIdeal.twist`.
The torus `T₁` is not split in general: this file shows that the Galois group acts on its characters
through `φ`.

## Main results

* `TauCeti.SplitMaximalTorus.formCocycle_hom_mem_baseChangeHopfIdeal`: the cocycle preserves `T`,
  which is the condition for the twist of `T`.
* `TauCeti.SplitMaximalTorus.isMaximalTorus_baseChangeHopfIdeal_of_eq_comapOfSurjective`: the
  subgroup `T₁` is a maximal torus over the algebraic closure.
* `TauCeti.SplitMaximalTorus.smul_characterEquivOfComapEq`: the Galois group acts on the characters
  of `T₁` through `φ`.

## References

* T. A. Springer, *Reductive groups*, §3.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H H₁ : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r)
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
  (ρ : Field.absoluteGaloisGroup k →* Aut H.obj)
  (φ : Field.absoluteGaloisGroup k → (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ))
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
    CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)
  (hρ : ∀ σ, T.coordinateMap.hom.comp (ρ σ).asIso.hom.hom =
    (MonoidAlgebra.mapDomainBialgHom k (φ σ).toMultiplicative).comp T.coordinateMap.hom)

include he hρ in
/-- If the automorphisms `ρ σ` restrict to endomorphisms of the torus, then the values of the
cocycle map the torus over the algebraic closure into itself. So its twist is defined if `k` is
perfect. -/
theorem formCocycle_hom_mem_baseChangeHopfIdeal (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    ∀ x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T.definingIdeal,
      (e.formCocycle σ).asIso.hom.hom x ∈
        CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T.definingIdeal := by
  obtain ⟨σ, rfl⟩ := (Field.absoluteGaloisGroup.toAlgEquiv (k := k)).surjective σ
  exact fun _ ↦ CommHopfAlgCat.formCocycle_hom_mem_baseChangeHopfIdeal (he σ)
    fun _ ↦ T.map_mem_definingIdeal (hρ σ)

/-- A closed subgroup of a form which corresponds to a split maximal torus is a maximal torus over
the algebraic closure. By `TauCeti.HopfIdeal.IsMaximalTorus.of_baseChange_of_isAlgebraic` it is a
torus over `k`, so it splits over a finite Galois extension
(`TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_split`). -/
theorem isMaximalTorus_baseChangeHopfIdeal_of_eq_comapOfSurjective {T₁ : HopfIdeal k H₁.obj}
    (hT₁ : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁ =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        T.definingIdeal).comapOfSurjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).2) :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁) := by
  let ε : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁ ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H := ObjectProperty.isoMk _ e
  -- The homomorphism underlying `ε` is `e.hom` by definition.
  exact hT₁ ▸ (T.isMaximalTorus_geometricFiber (AlgebraicClosure k)).comapOfIso ε

include he hρ in
/-- **The Galois group acts on the characters of the twist of a split maximal torus through `φ`**,
the action on the characters of `T` of the automorphisms by which `G` is twisted. -/
theorem smul_characterEquivOfComapEq {T₁ : HopfIdeal k H₁.obj}
    (hT₁ : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁ =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        T.definingIdeal).comapOfSurjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).2)
    (σ : Field.absoluteGaloisGroup k) (x : ULift.{u} (Fin r) →₀ ℤ) :
    σ • HopfIdeal.characterEquivOfComapEq e hT₁ (T.characterEquiv x).toMul =
      HopfIdeal.characterEquivOfComapEq e hT₁ (T.characterEquiv (φ σ x)).toMul := by
  refine GroupLike.val_injective ?_
  -- The character of `x` extends to a function `h` on the split group over `k`.
  obtain ⟨h, hh⟩ := T.surjective (MonoidAlgebra.single (.ofAdd x) 1)
  have hσh := T.coordinateMap_apply_eq_single_of_comp_eq (hρ σ) hh
  have hval (x h) (hh : T.coordinateMap.hom h = MonoidAlgebra.single (.ofAdd x) 1) :=
    HopfIdeal.baseChangeMap_mkQuotient_eq_val_characterEquivOfComapEq e hT₁
      (χ := (T.characterEquiv x).toMul) (f := e.inv.hom (1 ⊗ₜ h)) <|
      (congrArg _ (e.inv_hom_id_apply _)).trans
        (T.baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv hh)
  -- On such functions the Galois group acts on the form through `ρ`.
  refine Eq.trans ?_ (hval _ _ hσh)
  rw [CommHopfAlgCat.val_smul, CommHopfAlgCat.inv_hom_one_tmul_eq_smul (he σ), ← hval x h hh]
  -- By definition `toAlgEquiv σ` is `σ`, and the base change of a homomorphism of Hopf algebras
  -- acts as that of the homomorphism of algebras, for which `baseChangeMap_smul` is stated.
  exact (ScalarAut.baseChangeMap_smul
    (CommHopfAlgCat.mkQuotient H₁.obj T₁).hom.toAlgHom σ _).symm

end TauCeti.SplitMaximalTorus

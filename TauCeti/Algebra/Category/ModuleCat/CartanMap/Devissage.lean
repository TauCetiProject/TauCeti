/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.PowTorsion
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.RestrictScalars
public import TauCeti.CategoryTheory.GrothendieckGroup.Devissage
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Small

/-!
# Dévissage for finitely generated modules

Let `f : R →+* S` be a surjective ring homomorphism with kernel `I`, and let `R` be noetherian. The
finitely generated `R`-modules killed by a power of `I` are those with a finite filtration whose
factors come from finitely generated `S`-modules
(`RingHom.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff`). The dévissage theorem of
`TauCeti.CategoryTheory.GrothendieckGroup.Devissage` therefore gives two isomorphisms.

* If `I` is nilpotent, then `G₀(mod S) ≃+ G₀(mod R)`. For example, `G₀` of a noetherian ring does
  not change on passing to the quotient by a nilpotent two-sided ideal.
* In general `G₀(mod S)` is the `K₀` of the category of finitely generated `R`-modules killed by
  some power of `I`. For commutative `R` these are the finitely generated modules supported on the
  closed subset `V(I)`.

No commutativity is assumed, and the modules annihilated by `I` need not be closed under extensions.

## Main definitions

* `RingHom.finiteModulesK0DevissageEquiv`: the isomorphism `G₀(mod S) ≃+ G₀(mod R)` for a nilpotent
  kernel.
* `RingHom.finiteModulesK0PowTorsionEquiv`: the isomorphism from `G₀(mod S)` to the `K₀` of the
  finitely generated modules killed by a power of the kernel.

## Main results

* `RingHom.finiteModulesK0Restrict_bijective`: restriction of scalars on `G₀` is bijective when the
  kernel is nilpotent.
* `RingHom.finiteModulesK0DevissageEquiv_symm_of_eq_sum` and
  `RingHom.finiteModulesK0PowTorsionEquiv_symm_of_eq_sum`: the inverses as sums over a filtration.

## References

* D. Quillen, *Higher algebraic K-theory: I*, §5, Theorem 4 and its corollaries.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §6.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure

universe u

namespace RingHom

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

/-- **Dévissage for `G₀`.** Let `f : R →+* S` be a surjective ring homomorphism with nilpotent
kernel, and `R` noetherian. Then restriction of scalars `G₀(mod S) → G₀(mod R)` is bijective. In
particular `G₀(mod R/I) ≃ G₀(mod R)` for a nilpotent two-sided ideal `I`. -/
theorem finiteModulesK0Restrict_bijective [IsNoetherianRing R] (hs : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) :
    Function.Bijective (f.finiteModulesK0Restrict (f.finite_toModule_of_surjective hs)) := by
  have hf := f.finite_toModule_of_surjective hs
  have := isNoetherianRing_of_surjective R S f hs
  have := f.full_finiteModulesRestrictScalars.{u} hs
  have h := AbelianK0.map_bijective_of_hasFiniteFlag.{u, u} (f.finiteModulesRestrictScalars.{u} hf)
    fun M ↦ (f.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff hs M).mpr
      (FGModuleCat.isPowTorsion_of_isNilpotent hker M)
  let eR := finiteModulesK0EquivAbelianK0 R
  let eS := finiteModulesK0EquivAbelianK0 S
  have hc : eR.toAddMonoidHom.comp (f.finiteModulesK0Restrict hf) =
      (AbelianK0.map (f.finiteModulesRestrictScalars hf)).comp eS.toAddMonoidHom :=
    ExactK0.hom_ext fun M ↦ by simp [eR, eS]
  refine (Function.Bijective.of_comp_iff' eR.bijective _).mp ?_
  have hc' := congrArg DFunLike.coe hc
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom] at hc'
  rw [hc']
  exact h.comp eS.bijective

/-- **The dévissage isomorphism** `G₀(mod S) ≃+ G₀(mod R)` of a surjective ring homomorphism
`f : R →+* S` with nilpotent kernel, for `R` noetherian. -/
noncomputable def finiteModulesK0DevissageEquiv [IsNoetherianRing R] (hs : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) :
    ExactK0.{u} (finiteModulesExactStructure S) ≃+ ExactK0.{u} (finiteModulesExactStructure R) :=
  .ofBijective _ (f.finiteModulesK0Restrict_bijective hs hker)

@[simp]
theorem finiteModulesK0DevissageEquiv_apply [IsNoetherianRing R] (hs : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) (x : ExactK0.{u} (finiteModulesExactStructure S)) :
    f.finiteModulesK0DevissageEquiv hs hker x =
      f.finiteModulesK0Restrict (f.finite_toModule_of_surjective hs) x :=
  (rfl)

@[simp]
theorem finiteModulesK0DevissageEquiv_symm_of_restrictScalars [IsNoetherianRing R]
    (hs : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f)) (M : FGModuleCat.{u} S) :
    (f.finiteModulesK0DevissageEquiv hs hker).symm
      (ExactK0.of ((f.finiteModulesRestrictScalars (f.finite_toModule_of_surjective hs)).obj M)) =
        ExactK0.of M := by
  rw [AddEquiv.symm_apply_eq, finiteModulesK0DevissageEquiv_apply, finiteModulesK0Restrict_of]

/-- The inverse of the dévissage isomorphism sends the class of `M` to the sum of the classes of the
factors of any finite flag on `M` whose factors come from finitely generated `S`-modules. -/
theorem finiteModulesK0DevissageEquiv_symm_of_eq_sum [IsNoetherianRing R]
    (hs : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f)) {M : FGModuleCat.{u} R}
    {P : ObjectProperty (FGModuleCat.{u} R)} {n : ℕ}
    (F : FiniteFlag (abelian (FGModuleCat.{u} R)) P M n) (N : Fin n → FGModuleCat.{u} S)
    (e : ∀ i, (f.finiteModulesRestrictScalars (f.finite_toModule_of_surjective hs)).obj (N i) ≅
      F.piece i) :
    (f.finiteModulesK0DevissageEquiv hs hker).symm (ExactK0.of M) = ∑ i, ExactK0.of (N i) := by
  rw [AddEquiv.symm_apply_eq, map_sum]
  simp_rw [finiteModulesK0DevissageEquiv_apply, finiteModulesK0Restrict_of, ExactK0.of_congr (e _)]
  exact F.obj_eq_sum_piece (G := ExactK0.{u} (finiteModulesExactStructure R))
    ⟨ExactK0.of, fun _ hS ↦ ExactK0.of_conflation (by rwa [finiteModulesExactStructure_eq_abelian])⟩

section PowTorsion

variable [IsNoetherianRing R] (hs : Function.Surjective f)

/-- **Dévissage with supports.** Let `f : R →+* S` be a surjective ring homomorphism, and `R`
noetherian. Restriction of scalars induces an isomorphism from `G₀(mod S)` to the `K₀` of the
abelian category of finitely generated `R`-modules killed by some power of the kernel of `f`. -/
noncomputable def finiteModulesK0PowTorsionEquiv :
    ExactK0.{u} (finiteModulesExactStructure S) ≃+
      AbelianK0.{u} (FGModuleCat.isPowTorsion.{u, u} (RingHom.ker f)).FullSubcategory :=
  have := isNoetherianRing_of_surjective R S f hs
  have hf := f.finite_toModule_of_surjective hs
  have := f.full_finiteModulesRestrictScalars.{u} hs
  (finiteModulesK0EquivAbelianK0 S).trans <|
    AbelianK0.devissageEquivFullSubcategory (f.finiteModulesRestrictScalars.{u} hf) _
      (f.isPowTorsion_finiteModulesRestrictScalars_obj hf)
      fun M ↦ (f.hasFiniteFlag_essImage_finiteModulesRestrictScalars_iff hs M).mpr

@[simp]
theorem finiteModulesK0PowTorsionEquiv_of (M : FGModuleCat.{u} S) :
    f.finiteModulesK0PowTorsionEquiv hs (ExactK0.of M) =
      AbelianK0.of ⟨(f.finiteModulesRestrictScalars (f.finite_toModule_of_surjective hs)).obj M,
        f.isPowTorsion_finiteModulesRestrictScalars_obj _ M⟩ := by
  have := isNoetherianRing_of_surjective R S f hs
  rw [finiteModulesK0PowTorsionEquiv, AddEquiv.trans_apply, finiteModulesK0EquivAbelianK0_of,
    AbelianK0.devissageEquivFullSubcategory_apply, AbelianK0.map_of]
  -- The lift of a functor to a full subcategory has these objects by definition.
  rfl

@[simp]
theorem finiteModulesK0PowTorsionEquiv_symm_of_restrictScalars (M : FGModuleCat.{u} S) :
    (f.finiteModulesK0PowTorsionEquiv hs).symm
      (AbelianK0.of ⟨(f.finiteModulesRestrictScalars (f.finite_toModule_of_surjective hs)).obj M,
        f.isPowTorsion_finiteModulesRestrictScalars_obj _ M⟩) = ExactK0.of M := by
  rw [AddEquiv.symm_apply_eq, finiteModulesK0PowTorsionEquiv_of]

/-- The inverse of dévissage with supports sends the class of `M` to the sum of the classes of the
factors of any finite flag on `M` whose factors come from finitely generated `S`-modules. -/
theorem finiteModulesK0PowTorsionEquiv_symm_of_eq_sum
    {M : (FGModuleCat.isPowTorsion.{u, u} (RingHom.ker f)).FullSubcategory}
    {P : ObjectProperty (FGModuleCat.{u} R)} {n : ℕ}
    (F : FiniteFlag (abelian (FGModuleCat.{u} R)) P M.obj n) (N : Fin n → FGModuleCat.{u} S)
    (e : ∀ i, (f.finiteModulesRestrictScalars (f.finite_toModule_of_surjective hs)).obj (N i) ≅
      F.piece i) :
    (f.finiteModulesK0PowTorsionEquiv hs).symm (AbelianK0.of M) = ∑ i, ExactK0.of (N i) := by
  have := isNoetherianRing_of_surjective R S f hs
  have := f.full_finiteModulesRestrictScalars.{u} hs
  rw [finiteModulesK0PowTorsionEquiv, AddEquiv.symm_trans_apply,
    AbelianK0.devissageEquivFullSubcategory_symm_of_eq_sum.{u, u} _ _ _ _ F N e, map_sum]
  simp_rw [finiteModulesK0EquivAbelianK0_symm_of]

end PowTorsion

end RingHom

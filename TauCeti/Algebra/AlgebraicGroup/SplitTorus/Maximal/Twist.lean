/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.AbsoluteRoot
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Twist

/-!
# The characters of the twist of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a perfect field `k`. Let
the absolute Galois group of `k` act on `G` by automorphisms `ρ σ` over `k` which preserve `T`, and
let `φ σ` be the action of `σ` on the characters of `T`. Let `G₁` be a form of `G` with cocycle `ρ`.
The torus `T₁` of `G₁` over `k` which corresponds to `T` is `TauCeti.HopfIdeal.twist`. It is not
split in general: this file shows that the Galois group acts on its characters through `φ`.

## Main results

* `TauCeti.SplitMaximalTorus.smul_twistCharacterEquiv`: the Galois group acts on the characters of
  `T₁` through `φ`.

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

variable {k : Type u} [Field k] [PerfectField k] {H H₁ : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r)
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
  (ρ : Field.absoluteGaloisGroup k →* Aut H.obj)
  (φ : Field.absoluteGaloisGroup k → (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ))
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
    CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)
  (hρ : ∀ σ, T.coordinateMap.hom.comp (ρ σ).asIso.hom.hom =
    (MonoidAlgebra.mapDomainBialgHom k (φ σ).toMultiplicative).comp T.coordinateMap.hom)

/-- **The Galois group acts on the characters of the twist of a split maximal torus through `φ`**,
the action on the characters of `T` of the automorphisms by which `G` is twisted. -/
theorem smul_twistCharacterEquiv (σ : Field.absoluteGaloisGroup k) (x : ULift.{u} (Fin r) →₀ ℤ) :
    let u := HopfIdeal.twistCharacterEquiv e ρ he (fun σ _ ↦ T.map_mem_definingIdeal (hρ σ))
      (T.isMaximalTorus_geometricFiber (AlgebraicClosure k))
    σ • u (T.characterEquiv x).toMul = u (T.characterEquiv (φ σ x)).toMul := by
  intro u
  refine GroupLike.val_injective ?_
  -- The character of `x` extends to a function `h` on the split group over `k`.
  obtain ⟨h, hh⟩ := T.surjective (MonoidAlgebra.single (.ofAdd x) 1)
  have hσh : T.coordinateMap.hom ((ρ σ).asIso.hom.hom h) =
      MonoidAlgebra.single (.ofAdd (φ σ x)) 1 := by
    rw [← BialgHom.comp_apply, hρ, BialgHom.comp_apply, hh]
    exact MonoidAlgebra.mapDomainBialgHom_single ..
  have hval (x h) (hh : T.coordinateMap.hom h = MonoidAlgebra.single (.ofAdd x) 1) :=
    HopfIdeal.baseChangeMap_mkQuotient_eq_val_twistCharacterEquiv e ρ he
      (fun σ _ ↦ T.map_mem_definingIdeal (hρ σ)) (T.isMaximalTorus_geometricFiber _) (χ := (T.characterEquiv x).toMul) (f := e.inv.hom (1 ⊗ₜ h)) <|
      (congrArg _ (e.inv_hom_id_apply _)).trans
        (T.baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv hh)
  -- On such functions the Galois group acts on the form through `ρ`.
  refine Eq.trans ?_ (hval _ _ hσh)
  rw [CommHopfAlgCat.val_smul, CommHopfAlgCat.inv_hom_one_tmul_eq_smul (he σ),
    CommHopfAlgCat.baseChangeMap_hom_smul]
  exact congrArg _ (hval x h hh).symm

end TauCeti.SplitMaximalTorus

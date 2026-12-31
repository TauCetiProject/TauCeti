/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule

/-!
# Coinvariants of relative Hopf modules on a torsor are exact

Let `H` be a commutative Hopf algebra over a commutative semiring `R`, and let `A` be a commutative
`H`-comodule algebra that is faithfully flat over an algebra `B` acting by coinvariants, with a
bijective Galois map. If `R` is a commutative ring, this has a geometric meaning: `X = Spec A` is a
torsor over `Spec B` for the affine group scheme `G = Spec H`.

By `TauCeti.IsRelativeHopfModule.baseChangeCoinvariantsEquiv` a relative Hopf module `N` is the
base change of its coinvariants to `A`. Since `A` is faithfully flat over `B`, a surjective
morphism `N → P` of relative Hopf modules is therefore surjective on coinvariants.

## Main results

* `TauCeti.IsRelativeHopfModule.map_coinvariants_of_surjective`: a surjective morphism of relative
  Hopf modules over a faithfully flat Galois extension maps the coinvariants onto the coinvariants.

## References

* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math.
  **72** (1990), 167–195.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace IsRelativeHopfModule

variable {R H A B N P : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N] [Module B N] [IsScalarTower B A N] [IsScalarTower R B N]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P] [Comodule R H P]
  [IsRelativeHopfModule R H A P] [Module B P] [IsScalarTower B A P] [IsScalarTower R B P]
  {hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A}

/-- **Coinvariants are exact on a torsor.** Let `A` be faithfully flat over `B`, with a bijective
Galois map. A surjective `A`-linear map `f : N → P` of relative Hopf modules that respects the
coactions maps the coinvariants of `N` onto the coinvariants of `P`. -/
theorem map_coinvariants_of_surjective
    (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB)) (f : N →ₗ[A] P)
    (hf : ∀ n, Comodule.coact (R := R) (C := H) (f n) =
      (f.restrictScalars R).rTensor H (Comodule.coact n))
    (hsurj : Function.Surjective f) :
    (coinvariants B N hB).map (f.restrictScalars B) = coinvariants B P hB := by
  have hle : ∀ n ∈ coinvariants B N hB, f.restrictScalars B n ∈ coinvariants B P hB := by
    intro n hn
    rw [mem_coinvariants] at hn ⊢
    rw [LinearMap.restrictScalars_apply, hf, hn, LinearMap.rTensor_tmul,
      LinearMap.restrictScalars_apply]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 hle) fun p hp ↦ ?_
  let g : coinvariants B N hB →ₗ[B] coinvariants B P hB := (f.restrictScalars B).restrict hle
  have hg (n : coinvariants B N hB) : (g n : P) = f n := by
    simp only [g, LinearMap.restrict_apply, LinearMap.restrictScalars_apply]
  -- After the base change to `A`, the map on coinvariants becomes `f`.
  have hcomm (t : A ⊗[B] coinvariants B N hB) :
      baseChangeCoinvariantsEquiv hβ (g.lTensor A t) = f (baseChangeCoinvariantsEquiv hβ t) := by
    induction t with
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul a n =>
      rw [LinearMap.lTensor_tmul, baseChangeCoinvariantsEquiv_tmul,
        baseChangeCoinvariantsEquiv_tmul, hg, map_smul]
  have hgsurj : Function.Surjective g := by
    rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective B A g]
    intro t
    obtain ⟨n, hn⟩ := hsurj (baseChangeCoinvariantsEquiv hβ t)
    refine ⟨(baseChangeCoinvariantsEquiv hβ).symm n, (baseChangeCoinvariantsEquiv hβ).injective ?_⟩
    rw [hcomm, LinearEquiv.apply_symm_apply, hn]
  obtain ⟨n, hn⟩ := hgsurj ⟨p, hp⟩
  exact Submodule.mem_map.2 ⟨n, n.property, by rw [LinearMap.restrictScalars_apply, ← hg, hn]⟩

end IsRelativeHopfModule

end TauCeti

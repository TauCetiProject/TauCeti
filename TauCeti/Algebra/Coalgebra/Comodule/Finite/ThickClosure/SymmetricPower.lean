/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Koszul
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.HomogeneousPower
import TauCeti.LinearAlgebra.SymmetricAlgebra.Projective

/-!
# Symmetric powers in the thick tensor hull of the exterior powers

Let `H` be a commutative bialgebra over a commutative ring `R`, for example the coordinate ring
of an affine group scheme, and let `V` be an `H`-comodule which is finite projective over `R`. A
linearly split thick class of comodules which is closed under tensor products and contains the
exterior powers `⋀ᵏ V` also contains the symmetric powers `Symᵐ V`. So the single comodule
`U = ⨁ₖ ⋀ᵏ V`, a finite sum, generates all the symmetric powers of `V` by tensor powers, finite
sums, retracts, extensions, kernels and cokernels. The same `U` works after every change of the
coefficient ring `R`.

Integers need not be invertible in `R`, and direct summands of tensor powers are not enough. In
characteristic `2`, the representation `Sym² V` of `SL₂`, for the standard representation `V`, is
not a direct summand of a sum of tensor powers of `V`. But it is the cokernel of the map
`⋀² V → V ⊗ V`, `v ∧ w ↦ v ⊗ w - w ⊗ v`, which splits over `R`.

The proof is by induction on `m`. For `m > 0` it uses the exact sequence of comodules
`0 → ⋀ᵐ V → ⋯ → Symᵐ⁻² V ⊗ ⋀² V → Symᵐ⁻¹ V ⊗ V → Symᵐ V → 0`, which is the part of degree `m` of
the Koszul complex of `Sym V`.

## Main results

* `CategoryTheory.ObjectProperty.IsLinearlySplitThick.prop_symmetricPower`: a thick class which is
  closed under tensor products and contains the exterior powers of a finite projective comodule `V`
  contains its symmetric powers.
* `TauCeti.FGComoduleCat.tensorThickHull_biproduct_exteriorPower_symmetricPower`: the symmetric
  powers of a finite projective comodule lie in the thick tensor hull of the sum of its exterior
  powers.
* `TauCeti.FGComoduleCat.exists_forall_tensorThickHull_symmetricPower`: one finite projective
  comodule generates all the symmetric powers of `V`.
* `TauCeti.FGComoduleCat.exists_forall_tensorThickHull_baseChange_symmetricPower`: one finite
  projective comodule generates the symmetric powers of `V` over every coefficient ring.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), proof of Proposition IX.5.1, for the
  reduction to tensor powers of one representation.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §4.5,
  for the Koszul complex.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

variable {R : Type u} [CommRing R] {H : Type v} [CommSemiring H] [Bialgebra R H]
  {V : Type u} [AddCommGroup V] [Module R V] [Comodule R H V] [Module.Finite R V]
  [Module.Projective R V]

attribute [local instance] Comodule.exteriorPower Comodule.symmetricPower
  Comodule.tensor

/-- **Symmetric powers from exterior powers.** Let `V` be a finite projective comodule over a
commutative bialgebra. A linearly split thick class of comodules which is closed under tensor
products and contains the exterior powers of `V` contains the symmetric powers of `V`. -/
theorem _root_.CategoryTheory.ObjectProperty.IsLinearlySplitThick.prop_symmetricPower
    {P : ObjectProperty (FGComoduleCat.{u, v, u} R H)} [P.IsLinearlySplitThick]
    [P.TensorLE P P] (h : ∀ k, P (of (⋀[R]^k V))) (m : ℕ) :
    P (of (SymmetricAlgebra.homogeneousSubmodule R V m)) := by
  let S (m : ℕ) : FGComoduleCat.{u, v, u} R H := of (SymmetricAlgebra.homogeneousSubmodule R V m)
  let E (k : ℕ) : FGComoduleCat.{u, v, u} R H := of (⋀[R]^k V)
  -- `Symᵐ V ⊗ ⋀⁰ V` is `Symᵐ V`.
  let e (m : ℕ) : S m ⊗ E 0 ≅ S m := whiskerLeftIso _ (exteriorPowerZeroIso R H V) ≪≫ ρ_ _
  -- By definition, `S m ⊗ E k` is the comodule `of (Symᵐ V ⊗[R] ⋀ᵏ V)` with the diagonal coaction
  -- of `Comodule.tensor`. So `ofHom` applies here, and `d m k` acts as the linear map in `hd`.
  let d (m k : ℕ) : S m ⊗ E (k + 1) ⟶ S (m + 1) ⊗ E k :=
    ofHom (Comodule.Hom.symmetricPowerKoszulDifferential R H V m k)
  have hd (m k : ℕ) : ⇑(d m k) = SymmetricAlgebra.symmetricPowerKoszulDifferential R V m k :=
    funext (Comodule.Hom.symmetricPowerKoszulDifferential_apply m k)
  refine P.prop_of_iso (e m) <| ObjectProperty.IsLinearlySplitThick.prop_of_exact_diagonals
    (K := fun m k ↦ S m ⊗ E k) (fun m k ↦ ?_) d
    (fun k ↦ hd 0 k ▸ SymmetricAlgebra.symmetricPowerKoszulDifferential_zero_left_injective k)
    (fun m ↦ hd m 0 ▸ SymmetricAlgebra.symmetricPowerKoszulDifferential_zero_right_surjective m)
    (fun m k ↦ hd m (k + 1) ▸ hd (m + 1) k ▸
      SymmetricAlgebra.exact_symmetricPowerKoszulDifferential m k) ?_
    (fun m hm k ↦ ?_) m
  · have : Module.Projective R (S m) :=
      inferInstanceAs (Module.Projective R (SymmetricAlgebra.homogeneousSubmodule R V m))
    have : Module.Projective R (E k) := inferInstanceAs (Module.Projective R (⋀[R]^k V))
    exact (isProjective R H).prop_tensor ((isProjective_iff _).mpr ‹_›)
      ((isProjective_iff _).mpr ‹_›)
  · -- `Sym⁰ V` and `⋀⁰ V` are both the unit comodule.
    exact P.prop_tensor
      (P.prop_of_iso (exteriorPowerZeroIso R H V ≪≫ (symmetricPowerZeroIso R H V).symm) (h 0)) (h 0)
  · exact P.prop_tensor (P.prop_of_iso (e m) hm) (h k)

/-- If the exterior powers of a finite projective comodule `V` vanish in degrees greater than `n`,
then all the symmetric powers of `V` lie in the thick tensor hull of `⨁_{k ≤ n} ⋀ᵏ V`. -/
theorem tensorThickHull_biproduct_exteriorPower_symmetricPower {n : ℕ}
    (hn : ∀ k, n < k → Subsingleton (⋀[R]^k V)) (m : ℕ) :
    tensorThickHull (⨁ fun k : Fin (n + 1) ↦ of (R := R) (C := H) (⋀[R]^(k : ℕ) V))
      (of (SymmetricAlgebra.homogeneousSubmodule R V m)) := by
  let E (k : Fin (n + 1)) : FGComoduleCat.{u, v, u} R H := of (⋀[R]^(k : ℕ) V)
  refine ObjectProperty.IsLinearlySplitThick.prop_symmetricPower (fun k ↦ ?_) m
  rcases lt_or_ge n k with hk | hk
  · have : Subsingleton (of (R := R) (C := H) (⋀[R]^k V)) := hn k hk
    exact (tensorThickHull _).prop_of_retract ((isZero_of_subsingleton _).retract _)
      (tensorThickHull_self _)
  · exact (tensorThickHull (⨁ E)).prop_of_retract ((biproduct.bicone E).retract ⟨k, by lia⟩)
      (tensorThickHull_self (⨁ E))

variable (R H V) in
/-- All the symmetric powers of a finite projective comodule `V` over a commutative bialgebra lie in
the thick tensor hull of one finite projective comodule. -/
theorem exists_forall_tensorThickHull_symmetricPower :
    ∃ U : FGComoduleCat.{u, v, u} R H, isProjective R H U ∧
      ∀ m : ℕ, tensorThickHull U (of (SymmetricAlgebra.homogeneousSubmodule R V m)) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := V)
  have hE (k : ℕ) : isProjective R H (of (⋀[R]^k V)) :=
    (isProjective_iff _).mpr (inferInstanceAs (Module.Projective R (⋀[R]^k V)))
  exact ⟨_, (isProjective R H).prop_of_isLimit_fan (biproduct.isLimit _)
      fun k : Fin (n + 1) ↦ hE k,
    tensorThickHull_biproduct_exteriorPower_symmetricPower fun k hk ↦
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg k (by simpa)⟩

variable (R H V) in
/-- **One representation generates all symmetric powers, after every coefficient change.** Let `V`
be a finite projective comodule over a commutative bialgebra `H` over `R`. There is a finite
projective comodule `U` over `R`, such that for every `R`-algebra `A` in the universe of `R` and
every `m`, the comodule `A ⊗ Symᵐ V` lies in the thick tensor hull of `A ⊗ U`. -/
theorem exists_forall_tensorThickHull_baseChange_symmetricPower :
    ∃ U : FGComoduleCat.{u, v, u} R H, isProjective R H U ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (m : ℕ),
        tensorThickHull ((FGComoduleCat.baseChange R H A).obj U)
          ((FGComoduleCat.baseChange R H A).obj
            (of (SymmetricAlgebra.homogeneousSubmodule R V m))) :=
  have ⟨U, hU, h⟩ := exists_forall_tensorThickHull_symmetricPower R H V
  ⟨U, hU, fun A _ _ m ↦ tensorThickHull_baseChange A (h m)⟩

end TauCeti.FGComoduleCat

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Koszul
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.Projective

/-!
# Symmetric powers in the thick tensor hull of the exterior powers

Let `H` be a commutative bialgebra over a commutative ring `R`, for example the coordinate ring
of an affine group scheme, and let `V` be an `H`-comodule which is finite projective over `R`. A
thick class of comodules which is closed under tensor products and contains the exterior powers
`⋀ᵏ V` also contains the symmetric powers `Symᵐ V`. So the single comodule `U = ⨁ₖ ⋀ᵏ V`, a finite
sum, generates all the symmetric powers of `V` by tensor powers, finite sums, retracts, extensions,
kernels and cokernels. The same `U` works after every change of the coefficient ring `R`.

Integers need not be invertible in `R`, and direct summands of tensor powers are not enough. In
characteristic `2`, the representation `Sym² V` of `SL₂`, for the standard representation `V`, is
not a direct summand of a sum of tensor powers of `V`. But it is the cokernel of the map
`⋀² V → V ⊗ V`, `v ∧ w ↦ v ⊗ w - w ⊗ v`, which splits over `R`.

The proof is by induction on `m`, along the exact sequence of comodules
`0 → ⋀ᵐ V → ⋯ → Symᵐ⁻² V ⊗ ⋀² V → Symᵐ⁻¹ V ⊗ V → Symᵐ V → 0`, which is the part of degree `m` of
the Koszul complex of `Sym V`.

## Main definitions

* `TauCeti.FGComoduleCat.exteriorPowerZeroIso`, `TauCeti.FGComoduleCat.symmetricPowerZeroIso`: the
  zeroth exterior and symmetric powers are the unit comodule.

## Main results

* `TauCeti.FGComoduleCat.IsThick.symmetricPower`: a thick monoidal class which contains the
  exterior powers of `V` contains its symmetric powers.
* `TauCeti.FGComoduleCat.tensorThickHull_biproduct_exteriorPower`: the symmetric powers lie in the
  thick tensor hull of the sum of the exterior powers.
* `TauCeti.FGComoduleCat.exists_forall_tensorThickHull_baseChange_symmetricPower`: one finite
  projective comodule generates the symmetric powers over every coefficient ring.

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

attribute [local instance] Comodule.exteriorPower Comodule.symmetricPower
  Comodule.tensor

variable (R H V) in
/-- The zeroth exterior power of a comodule is the unit comodule. -/
noncomputable def exteriorPowerZeroIso :
    of (R := R) (C := H) (⋀[R]^0 V) ≅ 𝟙_ (FGComoduleCat.{u, v, u} R H) :=
  isoOfLinearEquiv (exteriorPower.zeroEquiv R V) <| LinearMap.ext fun x ↦ by
    have hx : Comodule.coact (R := R) (C := H) (M := ⋀[R]^0 V) x = x ⊗ₜ 1 := by
      rw [Comodule.exteriorPower_coact, Comodule.exteriorPowerCoact_zero]
    exact (congrArg (TensorProduct.map (exteriorPower.zeroEquiv R V).toLinearMap .id) hx).trans
      (tensorUnit_coact_apply _).symm

variable (R H V) in
/-- The zeroth symmetric power of a comodule is the unit comodule. -/
noncomputable def symmetricPowerZeroIso :
    of (R := R) (C := H) (SymmetricAlgebra.homogeneousSubmodule R V 0) ≅
      𝟙_ (FGComoduleCat.{u, v, u} R H) :=
  isoOfLinearEquiv (SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V) <| LinearMap.ext fun x ↦ by
    have hx : Comodule.coact (R := R) (C := H)
        (M := SymmetricAlgebra.homogeneousSubmodule R V 0) x = x ⊗ₜ 1 := by
      rw [Comodule.symmetricPower_coact, Comodule.symmetricPowerCoact_zero]
    exact (congrArg (TensorProduct.map
      (SymmetricAlgebra.homogeneousSubmoduleZeroEquiv R V).toLinearMap .id) hx).trans
        (tensorUnit_coact_apply _).symm

variable [Module.Projective R V]

/-- **Symmetric powers from exterior powers.** Let `V` be a finite projective comodule over a
commutative bialgebra. A thick class of comodules which is closed under tensor products and contains
the exterior powers of `V` contains the symmetric powers of `V`. -/
theorem IsThick.symmetricPower {P : ObjectProperty (FGComoduleCat.{u, v, u} R H)} (hP : IsThick P)
    [P.IsMonoidal] (h : ∀ k, P (of (⋀[R]^k V))) (m : ℕ) :
    P (of (SymmetricAlgebra.homogeneousSubmodule R V m)) := by
  let S (m : ℕ) : FGComoduleCat.{u, v, u} R H := of (SymmetricAlgebra.homogeneousSubmodule R V m)
  let E (k : ℕ) : FGComoduleCat.{u, v, u} R H := of (⋀[R]^k V)
  -- `Symᵐ V` is `Symᵐ V ⊗ ⋀⁰ V`.
  let e (m : ℕ) : S m ≅ S m ⊗ E 0 :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (exteriorPowerZeroIso R H V).symm
  let d (m k : ℕ) : S m ⊗ E (k + 1) ⟶ S (m + 1) ⊗ E k :=
    ofHom (Comodule.Hom.koszulDiagonal R H V m k)
  have hd (m k : ℕ) : ⇑(d m k) = SymmetricAlgebra.koszulDiagonal R V m k :=
    funext (Comodule.Hom.koszulDiagonal_apply m k)
  refine hP.of_iso (e m) <| hP.of_exact_diagonals (K := fun m k ↦ S m ⊗ E k) (fun m k ↦ ?_)
    d (fun k ↦ hd 0 k ▸ SymmetricAlgebra.koszulDiagonal_zero_injective k)
    (fun m ↦ hd m 0 ▸ SymmetricAlgebra.koszulDiagonal_surjective m)
    (fun m k ↦ hd m (k + 1) ▸ hd (m + 1) k ▸ SymmetricAlgebra.exact_koszulDiagonal m k) ?_
    (fun m hm k ↦ ?_) m
  · have : Module.Projective R (S m) :=
      inferInstanceAs (Module.Projective R (SymmetricAlgebra.homogeneousSubmodule R V m))
    have : Module.Projective R (E k) := inferInstanceAs (Module.Projective R (⋀[R]^k V))
    exact (isProjective R H).prop_tensor ((isProjective_iff _).mpr ‹_›)
      ((isProjective_iff _).mpr ‹_›)
  · exact P.prop_tensor (hP.of_iso (symmetricPowerZeroIso R H V) P.prop_unit) (h 0)
  · exact P.prop_tensor (hP.of_iso (e m) hm) (h k)

/-- If the exterior powers of a finite projective comodule `V` vanish in degrees greater than `n`,
then all the symmetric powers of `V` lie in the thick tensor hull of `⨁_{k ≤ n} ⋀ᵏ V`. -/
theorem tensorThickHull_biproduct_exteriorPower {n : ℕ}
    (hn : ∀ k, n < k → Subsingleton (⋀[R]^k V)) (m : ℕ) :
    tensorThickHull (⨁ fun k : Fin (n + 1) ↦ of (R := R) (C := H) (⋀[R]^(k : ℕ) V))
      (of (SymmetricAlgebra.homogeneousSubmodule R V m)) := by
  let E (k : Fin (n + 1)) : FGComoduleCat.{u, v, u} R H := of (⋀[R]^(k : ℕ) V)
  have hP := isThick_thickClosure (.ofObj (tensorPow (⨁ E)))
  refine hP.symmetricPower (fun k ↦ ?_) m
  rcases lt_or_ge n k with hk | hk
  · have : Subsingleton (of (R := R) (C := H) (⋀[R]^k V)) := hn k hk
    exact hP.of_subsingleton (tensorThickHull_self _)
  · exact hP.of_retract ⟨biproduct.ι E ⟨k, by lia⟩, biproduct.π E ⟨k, by lia⟩,
      biproduct.ι_π_self E ⟨k, by lia⟩⟩
      (tensorThickHull_self (⨁ E))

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
            (of (SymmetricAlgebra.homogeneousSubmodule R V m))) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := V)
  have hE (k : ℕ) : isProjective R H (of (⋀[R]^k V)) :=
    (isProjective_iff _).mpr (inferInstanceAs (Module.Projective R (⋀[R]^k V)))
  exact ⟨_, (isThick_isProjective R H).biproduct (hE 0) fun k : Fin (n + 1) ↦ hE k,
    fun A _ _ m ↦ tensorThickHull_baseChange A <| tensorThickHull_biproduct_exteriorPower
      (fun k hk ↦ exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg k (by simpa)) m⟩

end TauCeti.FGComoduleCat

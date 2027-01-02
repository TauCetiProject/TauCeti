/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KGroup.Basic
public import TauCeti.RingTheory.Flasque.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BimoduleTensor
import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.EilenbergSwindle
import TauCeti.LinearAlgebra.Dual.Opposite.Basic

/-!
# K-theory of flasque rings

Let `N` be an `(R, R)`-bimodule, finitely generated and projective as a left module, with an
isomorphism of bimodules `R × N ≃ N`. Then `T = N ⊗_R -` is an exact endofunctor of the category of
finitely generated projective `R`-modules with `𝟭 ⊞ T ≅ T`, and by the Eilenberg swindle the
K-groups of `R` vanish and its K-theory space is contractible. For a flasque ring `R` with bimodule
`M`, this applies to the right dual `N = Hom_{-R}(M, R)`.

## Main results

* `TauCeti.AlgebraicKGroup.subsingleton_of_bimodule`: the K-groups of `R` vanish when a bimodule `N`
  as above exists.
* `TauCeti.AlgebraicKGroup.subsingleton_of_isFlasqueRing`: the K-groups of a flasque ring vanish.
* `TauCeti.contractibleSpace_algebraicKTheorySpace_of_isFlasqueRing`: the K-theory space of a
  flasque ring is contractible.
* `TauCeti.ExactK0.subsingleton_of_isFlasqueRing`: over a flasque ring every finitely generated
  projective module has class zero in `K₀`.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, Example 2.1.3, p. 69.
-/

public section

open CategoryTheory Limits MulOpposite

universe u

namespace TauCeti

section Bimodule

variable {R N : Type u} [Ring R] [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N]
  [SMulCommClass R Rᵐᵒᵖ N] [Module.Finite R N] [Module.Projective R N]

/-- An isomorphism of bimodules `R × N ≃ N` makes `N ⊗_R -` absorb the identity functor. -/
private noncomputable def idBiprodTensorIso (e : (R × N) ≃ₗ[R] N)
    (he : ∀ (r : R) x, e (op r • x) = op r • e x) :
    𝟭 (finiteProjectiveModules R).FullSubcategory ⊞ finiteProjectiveModulesTensor R R N ≅
      finiteProjectiveModulesTensor R R N :=
  biprod.mapIso (finiteProjectiveModulesTensorSelfIso R).symm (Iso.refl _) ≪≫
    finiteProjectiveModulesTensorBiprodIso e he

/-- If a bimodule `N`, finitely generated and projective as a left module, satisfies `R × N ≃ N`,
then the K-groups of `R` vanish. -/
theorem AlgebraicKGroup.subsingleton_of_bimodule (e : (R × N) ≃ₗ[R] N)
    (he : ∀ (r : R) x, e (op r • x) = op r • e x) (n : ℕ) : Subsingleton (AlgebraicKGroup R n) :=
  ExactStructure.subsingleton_smallKGroup_of_id_biprod_iso.{u}
    (isConflationExact_finiteProjectiveModulesTensor R R N) (idBiprodTensorIso e he) n

end Bimodule

variable (R : Type u) [Ring R] [IsFlasqueRing R]

/-- **The K-groups of a flasque ring vanish**, by the Eilenberg swindle. -/
instance AlgebraicKGroup.subsingleton_of_isFlasqueRing (n : ℕ) :
    Subsingleton (AlgebraicKGroup R n) := by
  obtain ⟨D⟩ := IsFlasqueRing.nonempty_flasqueData R
  let := OppositeDual.rightDualModule R R D.carrier
  have := OppositeDual.rightDualModule_smulCommClass R R D.carrier (R := R)
  exact AlgebraicKGroup.subsingleton_of_bimodule D.dualEquiv D.dualEquiv_op_smul n

/-- **The K-theory space of a flasque ring is contractible.** -/
instance contractibleSpace_algebraicKTheorySpace_of_isFlasqueRing :
    ContractibleSpace (AlgebraicKTheorySpace R) :=
  ExactStructure.contractibleSpace_kTheorySpace _ (AlgebraicKGroup.subsingleton_of_isFlasqueRing R)

/-- **`K₀` of a flasque ring vanishes**: every finitely generated projective module `P` has class
zero, since `P ⊕ T(P) ≃ T(P)` for an additive endofunctor `T`. -/
instance ExactK0.subsingleton_of_isFlasqueRing :
    Subsingleton (ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :=
  (Multiplicative.ofAdd.trans
    (ExactStructure.SmallKGroup.exactK0MulEquiv.{u} _).toEquiv).subsingleton

end TauCeti

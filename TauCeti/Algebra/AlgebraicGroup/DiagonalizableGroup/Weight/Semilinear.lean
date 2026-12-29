/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange

/-!
# Weight spaces and the semilinear action of a point

Let `G = Spec H` be an affine group over `E`, let `σ` be an endomorphism of an `E`-algebra `L`, and
let `b ∈ G(L)`. For a representation `V` of `G`, the point `b` defines the `σ`-semilinear map `b σ`
of `L ⊗[E] V` (`TauCeti.Comodule.semilinearEndOfPoint`). If a morphism `ν : D(X) → G` over `L`
satisfies `ν b = b σ(ν)`, then `b σ` preserves the weight spaces of `D(X)` in `L ⊗[E] V`
(`TauCeti.DiagonalizableGroup.semilinearEndOfPoint_mem_weightSpace`).

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open WithConv
open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.baseChange

namespace TauCeti.DiagonalizableGroup

/-- Let `ν : D(X) → G` be a morphism over `L`, given by a point `g` of `G` over `L[X]`, and let
`b ∈ G(L)` with `g b = b σ(g)`. Then the weight spaces of `D(X)` in `L ⊗[E] V` are stable under the
`σ`-semilinear map `b σ`. -/
theorem semilinearEndOfPoint_mem_weightSpace {E L H X V : Type*} [CommSemiring E] [CommSemiring L]
    [Algebra E L] [Semiring H] [Bialgebra E H] [CommMonoid X] [AddCommMonoid V] [Module E V]
    [Comodule E H V] {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)}
    {ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X} {g : WithConv (H →ₐ[E] MonoidAlgebra L X)}
    (hg : AlgHom.liftEquiv E L H _ g.ofConv = ν.toAlgHom)
    (hgb : g * AlgHom.mapValue (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)) b =
      AlgHom.mapValue (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)) b *
        AlgHom.mapValue (MonoidAlgebra.mapAlgHom X σ) g) {x : X} {v : L ⊗[E] V}
    (hv : v ∈ weightSpace (L ⊗[E] V) ν.toCoalgHom x) :
    Comodule.semilinearEndOfPoint V σ b v ∈ weightSpace (L ⊗[E] V) ν.toCoalgHom x := by
  have hσ : (MonoidAlgebra.mapAlgHom X σ).comp (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)) =
      (IsScalarTower.toAlgHom E L (MonoidAlgebra L X)).comp σ := by
    ext a
    simp
  rw [mem_weightSpace_iff_endOfPoint, ← hg,
    Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff] at hv ⊢
  rw [Comodule.rTensor_semilinearEndOfPoint _ hσ, ← Comodule.semilinearEndOfPoint_convMul, hgb,
    Comodule.semilinearEndOfPoint_convMul_mapValue, hv, map_smulₛₗ]
  simp

end TauCeti.DiagonalizableGroup

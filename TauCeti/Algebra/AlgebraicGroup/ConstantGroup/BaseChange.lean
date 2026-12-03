/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange

/-!
# Base change of the coordinate ring of a finite constant group

For a finite commutative group `G`, the coordinate ring of the constant group over `k` is the
algebra of functions `G → k`, realised as the finite dual of the group algebra `k[G]`
(`TauCeti.ConstantGroup.coordinateRing`). Its formation commutes with extension of scalars along
any map of commutative rings `k → K`:

```text
K ⊗[k] (G → k) ≅ (G → K),   a ⊗ f ↦ (g ↦ a * f g),
```

as Hopf algebras over `K`. The isomorphism is the composite of the base change of finite duals,
`TauCeti.ConvolutionDual.baseChangeBialgEquiv`, with the dual of the base change of group
bialgebras, `TauCeti.MonoidAlgebra.scalarTensorBialgEquiv`. It is the coordinate form of the
statement that the constant group scheme over `Spec K` is the base change of the constant group
scheme over `Spec k`.

## Main declarations

* `TauCeti.ConstantGroup.baseChangeCoordinateBialgEquiv`: the bialgebra equivalence
  `K ⊗[k] (G → k) ≃ (G → K)`.
* `TauCeti.ConstantGroup.functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul`: it sends `a ⊗ f`
  to the function `g ↦ a * f g`.
* `TauCeti.ConstantGroup.baseChangeCoordinateHopfAlgebraIso`: the same equivalence as an
  isomorphism of commutative Hopf algebras over `K`.
* `TauCeti.ConstantGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality`: it is natural in
  the group.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.ConstantGroup

universe u v w

section BialgEquiv

variable (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
  (G : Type w) [CommGroup G] [Finite G]

/-- **The coordinate ring of a finite commutative constant group commutes with base change**:
`K ⊗[k] (G → k) ≃ (G → K)` as bialgebras over `K`. -/
noncomputable def baseChangeCoordinateBialgEquiv :
    K ⊗[k] coordinateRing k G ≃ₐc[K] coordinateRing K G :=
  (ConvolutionDual.baseChangeBialgEquiv k K (MonoidAlgebra k G)).trans
    (ConvolutionDual.mapEquiv K (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G))).symm

/-- `baseChangeCoordinateBialgEquiv` sends `a ⊗ f` to the function `g ↦ a * f g`. -/
-- Not `@[simp]`: the left-hand side is not in simp normal form, since `functionAlgEquiv_apply`
-- rewrites it to an evaluation at `MonoidAlgebra.single g 1`; use it by name.
theorem functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul (a : K) (f : coordinateRing k G)
    (g : G) :
    functionAlgEquiv K G (baseChangeCoordinateBialgEquiv k K G (a ⊗ₜ[k] f)) g =
      a * algebraMap k K (functionAlgEquiv k G f g) := by
  simp [baseChangeCoordinateBialgEquiv, ConvolutionDual.mapEquiv_symm]

end BialgEquiv

section HopfAlgebra

variable (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
  (G H : Type u) [CommGroup G] [Finite G] [CommGroup H] [Finite H]

/-- The base-change equivalence `K ⊗[k] (G → k) ≅ (G → K)` as an isomorphism of commutative Hopf
algebras over `K`. It is an abbreviation so that the lemmas about
`baseChangeCoordinateBialgEquiv` apply to its forward map. -/
noncomputable abbrev baseChangeCoordinateHopfAlgebraIso :
    CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k (coordinateRing k G)) ≅
      _root_.CommHopfAlgCat.of K (coordinateRing K G) :=
  _root_.CommHopfAlgCat.isoMk (baseChangeCoordinateBialgEquiv k K G)

/-- The forward map of `baseChangeCoordinateHopfAlgebraIso` is `baseChangeCoordinateBialgEquiv`. -/
theorem baseChangeCoordinateHopfAlgebraIso_hom_apply (x : K ⊗[k] coordinateRing k G) :
    (baseChangeCoordinateHopfAlgebraIso k K G).hom.hom x = baseChangeCoordinateBialgEquiv k K G x :=
  (rfl)

variable {G H} in
/-- The isomorphism `K ⊗[k] (G → k) ≅ (G → K)` is natural in `G`: it intertwines the scalar
extension of the pullback of functions along `f : G →* H` with the pullback of functions over
`K`. -/
@[reassoc]
theorem baseChangeCoordinateHopfAlgebraIso_hom_naturality (f : G →* H) :
    CommHopfAlgCat.baseChangeMap (K := K)
        (_root_.CommHopfAlgCat.ofHom (coordinateBialgHom k G H f)) ≫
        (baseChangeCoordinateHopfAlgebraIso k K G).hom =
      (baseChangeCoordinateHopfAlgebraIso k K H).hom ≫
        _root_.CommHopfAlgCat.ofHom (coordinateBialgHom K G H f) := by
  ext x : 2
  apply (functionAlgEquiv K G).injective
  funext g
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp_all
  | tmul a φ =>
    -- The coordinate map is precomposition with `f`, over `k` and over `K`.
    have hk : coordinateBialgHom k G H f φ = coordinateMap k G H f φ := by
      rw [← coordinateBialgHom_toAlgHom]; rfl
    have hK : coordinateBialgHom K G H f (baseChangeCoordinateBialgEquiv k K H (a ⊗ₜ[k] φ)) =
        coordinateMap K G H f (baseChangeCoordinateBialgEquiv k K H (a ⊗ₜ[k] φ)) := by
      rw [← coordinateBialgHom_toAlgHom]; rfl
    simp only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
      BialgHom.comp_apply, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply]
    rw [baseChangeCoordinateHopfAlgebraIso_hom_apply, baseChangeCoordinateHopfAlgebraIso_hom_apply,
      hk, hK, functionAlgEquiv_coordinateMap_apply,
      functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul,
      functionAlgEquiv_baseChangeCoordinateBialgEquiv_tmul, functionAlgEquiv_coordinateMap_apply]

end HopfAlgebra

end TauCeti.ConstantGroup

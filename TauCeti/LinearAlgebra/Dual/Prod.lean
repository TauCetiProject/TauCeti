/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.LinearMap.Range
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# Dual maps of direct sums

The dual map of a direct sum `f ⊕ g : M × M' → N × N'` is the direct sum `f^* ⊕ g^*` of the dual
maps, read through the identifications `N^* × N'^* ≃ (N × N')^*` and `M^* × M'^* ≃ (M × M')^*` of
`Module.dualProdDualEquivDual` (`LinearMap.dualMap_prodMap_comp_dualProdDualEquivDual`). Hence the
kernel and cokernel of `(f ⊕ g)^*` split componentwise: `ker f^* × ker g^* ≃ ker (f ⊕ g)^*` by
`(φ, ψ) ↦ φ.coprod ψ` (`LinearMap.kerDualMapProdMapEquiv`), and
`coker f^* × coker g^* ≃ coker (f ⊕ g)^*` by `([θ], [θ']) ↦ [θ.coprod θ']`
(`LinearMap.cokerDualMapProdMapEquiv`).
-/

public section

noncomputable section

namespace LinearMap

section CommSemiring

variable {R : Type*} [CommSemiring R] {M N M' N' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N'] (f : M →ₗ[R] N) (g : M' →ₗ[R] N')

/-- The dual map of a direct sum is the direct sum of the dual maps, read through the
identifications `N^* × N'^* ≃ (N × N')^*` and `M^* × M'^* ≃ (M × M')^*` of
`Module.dualProdDualEquivDual`. -/
theorem dualMap_prodMap_comp_dualProdDualEquivDual :
    (f.prodMap g).dualMap ∘ₗ (Module.dualProdDualEquivDual R N N').toLinearMap =
      (Module.dualProdDualEquivDual R M M').toLinearMap ∘ₗ f.dualMap.prodMap g.dualMap :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- The kernel of `f^* ⊕ g^*`, split componentwise, is identified with the kernel of `(f ⊕ g)^*`
through `N^* × N'^* ≃ (N × N')^*`: the pair `(φ, ψ)` goes to `φ.coprod ψ`
(`LinearMap.coe_kerDualMapProdMapEquiv`). -/
def kerDualMapProdMapEquiv :
    (ker f.dualMap × ker g.dualMap) ≃ₗ[R] ker (f.prodMap g).dualMap :=
  (kerProdMapEquiv f.dualMap g.dualMap).symm.trans
    ((Module.dualProdDualEquivDual R N N').ofSubmodules _ _
      ((f.dualMap.prodMap g.dualMap).map_ker_eq_ker_of_comp_eq
        (Module.dualProdDualEquivDual R N N').surjective
        (Module.dualProdDualEquivDual R M M').injective
        (dualMap_prodMap_comp_dualProdDualEquivDual f g)))

/-- `LinearMap.kerDualMapProdMapEquiv` is the componentwise splitting of the kernel of
`f^* ⊕ g^*` followed by the restriction of `N^* × N'^* ≃ (N × N')^*` to kernels. -/
theorem kerDualMapProdMapEquiv_eq :
    kerDualMapProdMapEquiv f g = (kerProdMapEquiv f.dualMap g.dualMap).symm.trans
      ((Module.dualProdDualEquivDual R N N').ofSubmodules _ _
        ((f.dualMap.prodMap g.dualMap).map_ker_eq_ker_of_comp_eq
          (Module.dualProdDualEquivDual R N N').surjective
          (Module.dualProdDualEquivDual R M M').injective
          (dualMap_prodMap_comp_dualProdDualEquivDual f g))) :=
  (rfl)

/-- `LinearMap.kerDualMapProdMapEquiv` sends `(φ, ψ)` to `φ.coprod ψ`. -/
@[simp]
theorem coe_kerDualMapProdMapEquiv (x : ker f.dualMap × ker g.dualMap) :
    (kerDualMapProdMapEquiv f g x : Module.Dual R (N × N')) =
      (x.1 : Module.Dual R N).coprod x.2 := by
  simp [kerDualMapProdMapEquiv]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {M N M' N' : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N']
  [Module R N'] (f : M →ₗ[R] N) (g : M' →ₗ[R] N')

/-- The cokernel of `f^* ⊕ g^*`, split componentwise, is identified with the cokernel of
`(f ⊕ g)^*` through `M^* × M'^* ≃ (M × M')^*`: the pair `([θ], [θ'])` goes to `[θ.coprod θ']`
(`LinearMap.cokerDualMapProdMapEquiv_mk`). -/
def cokerDualMapProdMapEquiv :
    ((Module.Dual R M ⧸ range f.dualMap) × (Module.Dual R M' ⧸ range g.dualMap)) ≃ₗ[R]
      Module.Dual R (M × M') ⧸ range (f.prodMap g).dualMap :=
  (cokerProdMapEquiv f.dualMap g.dualMap).symm.trans
    (Submodule.Quotient.equiv _ _ (Module.dualProdDualEquivDual R M M')
      ((f.dualMap.prodMap g.dualMap).map_range_eq_range_of_comp_eq
        (Module.dualProdDualEquivDual R N N').surjective
        (dualMap_prodMap_comp_dualProdDualEquivDual f g)))

/-- `LinearMap.cokerDualMapProdMapEquiv` is the componentwise splitting of the cokernel of
`f^* ⊕ g^*` followed by the map of cokernels induced by `M^* × M'^* ≃ (M × M')^*`. -/
theorem cokerDualMapProdMapEquiv_eq :
    cokerDualMapProdMapEquiv f g = (cokerProdMapEquiv f.dualMap g.dualMap).symm.trans
      (Submodule.Quotient.equiv _ _ (Module.dualProdDualEquivDual R M M')
        ((f.dualMap.prodMap g.dualMap).map_range_eq_range_of_comp_eq
          (Module.dualProdDualEquivDual R N N').surjective
          (dualMap_prodMap_comp_dualProdDualEquivDual f g))) :=
  (rfl)

/-- `LinearMap.cokerDualMapProdMapEquiv` sends `([θ], [θ'])` to `[θ.coprod θ']`. -/
@[simp]
theorem cokerDualMapProdMapEquiv_mk (θ : Module.Dual R M) (θ' : Module.Dual R M') :
    cokerDualMapProdMapEquiv f g
        ((Submodule.Quotient.mk θ : Module.Dual R M ⧸ range f.dualMap),
          (Submodule.Quotient.mk θ' : Module.Dual R M' ⧸ range g.dualMap)) =
      Submodule.Quotient.mk (θ.coprod θ') := by
  simp only [cokerDualMapProdMapEquiv, LinearEquiv.trans_apply, cokerProdMapEquiv_symm_mk,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  simp

end CommRing

end LinearMap

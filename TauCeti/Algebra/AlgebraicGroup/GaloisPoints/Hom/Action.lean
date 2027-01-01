/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Conjugation of homomorphisms by Galois points

Let `G = Spec H` be an affine group over `k`, let `L` be a commutative `k`-algebra and let `B` be a
bialgebra over `L`. If `B` is commutative, a morphism `f : L ⊗[k] H →ₐc[L] B` is the coordinate map
of a homomorphism `Spec B → G_L`. The group `G(L)` of `TauCeti.GaloisPoints k H L` acts on these
homomorphisms by conjugation, `(g • f)(x) = g f(x) g⁻¹`. For `B = L[T;T⁻¹]` they are the
cocharacters of `G_L`, and for a monoid algebra `B = L[X]` they are the homomorphisms to `G_L` from
the diagonalizable group with character group `X`.

## Main definitions

* The action of `TauCeti.GaloisPoints k H L` on the morphisms `L ⊗[k] H →ₐc[L] B` by conjugation.
* `TauCeti.GaloisPoints.mapBialgHomQuotient`: the map on conjugacy classes induced by a homomorphism
  of groups over `k`.

## Main results

* `TauCeti.GaloisPoints.smul_bialgHom_comp`, `TauCeti.GaloisPoints.comp_smul_bialgHom`: conjugation
  is natural in `G` and in `B`.
* `TauCeti.GaloisPoints.quotientMk_eq_quotientMk_iff_of_isCentralPoint`: over a commutative ring, a
  central homomorphism is the only representative of its conjugacy class.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GaloisPoints

section Action

variable {k L H H' B B' : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [CommSemiring H'] [HopfAlgebra k H']
  [Semiring B] [Bialgebra L B] [Semiring B'] [Bialgebra L B']

/-- The group `G(L)` acts on the homomorphisms `Spec B → G_L` by conjugation. -/
noncomputable instance : SMul (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] B) where
  smul g f := f.comp (HopfAlgebra.pointConjugationBialgEquiv (baseChangeEquiv k L H g)).toBialgHom

/-- The action of `G(L)` on the homomorphisms `Spec B → G_L` is conjugation. -/
theorem smul_bialgHom_def (g : GaloisPoints k H L) (f : L ⊗[k] H →ₐc[L] B) :
    g • f = f.comp
      (HopfAlgebra.pointConjugationBialgEquiv (baseChangeEquiv k L H g)).toBialgHom :=
  (rfl)

noncomputable instance : MulAction (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] B) where
  one_smul f := BialgHom.coe_toAlgHom_injective <| by
    simp [smul_bialgHom_def]
  mul_smul g g' f := BialgHom.coe_toAlgHom_injective <| by
    simp [smul_bialgHom_def, HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_assoc]

/-- Conjugation commutes with composition with a homomorphism `Spec B' → Spec B`, given by its
coordinate map `ψ`. -/
theorem comp_smul_bialgHom (ψ : B →ₐc[L] B') (g : GaloisPoints k H L) (f : L ⊗[k] H →ₐc[L] B) :
    ψ.comp (g • f) = g • ψ.comp f := by
  rw [smul_bialgHom_def, smul_bialgHom_def, BialgHom.comp_assoc]

/-- The composite of a conjugate `g • f` with a homomorphism `G → G'` over `k` is the conjugate of
the composite of `f` by the image of `g`. -/
theorem smul_bialgHom_comp (φ : H' →ₐc[k] H) (g : GaloisPoints k H L) (f : L ⊗[k] H →ₐc[L] B) :
    (g • f).comp (Bialgebra.TensorProduct.map (.id L L) φ) =
      map L φ g • f.comp (Bialgebra.TensorProduct.map (.id L L) φ) := by
  rw [smul_bialgHom_def, smul_bialgHom_def, baseChangeEquiv_map]
  refine BialgHom.coe_toAlgHom_injective ?_
  simpa [AlgHom.comp_assoc] using congrArg (f.toAlgHom.comp ·)
    (BialgHom.comp_pointConjugationAlgHom_mapDomain
      (Bialgebra.TensorProduct.map (.id L L) φ) (baseChangeEquiv k L H g)).symm

/-- The map on conjugacy classes `[f] ↦ [φ ∘ f]` of a homomorphism `G → G'` over `k`, given by its
coordinate map `φ`. -/
noncomputable def mapBialgHomQuotient (φ : H' →ₐc[k] H) :
    MulAction.orbitRel.Quotient (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] B) →
      MulAction.orbitRel.Quotient (GaloisPoints k H' L) (L ⊗[k] H' →ₐc[L] B) :=
  MulActionHom.orbitRelQuotientMap (σ := map L φ)
    ⟨fun f ↦ f.comp (Bialgebra.TensorProduct.map (.id L L) φ), smul_bialgHom_comp φ⟩

/-- The image of the class of `f` is the class of the composite of `f` with `G → G'`. -/
@[simp]
theorem mapBialgHomQuotient_mk (φ : H' →ₐc[k] H) (f : L ⊗[k] H →ₐc[L] B) :
    mapBialgHomQuotient φ (Quotient.mk _ f) =
      Quotient.mk _ (f.comp (Bialgebra.TensorProduct.map (.id L L) φ)) :=
  MulActionHom.orbitRelQuotientMap_mk _ f

variable (k L H B) in
/-- The identity of `G` induces the identity on conjugacy classes. -/
@[simp]
theorem mapBialgHomQuotient_id : mapBialgHomQuotient (L := L) (B := B) (.id k H) = id := by
  refine funext <| Quotient.ind fun f ↦ ?_
  rw [mapBialgHomQuotient_mk, TauCeti.Bialgebra.TensorProduct.map_id, BialgHom.comp_id, id_eq]

/-- The map on conjugacy classes respects composition of homomorphisms. -/
@[simp]
theorem mapBialgHomQuotient_comp {H'' : Type*} [CommSemiring H''] [HopfAlgebra k H'']
    (φ : H' →ₐc[k] H) (ψ : H'' →ₐc[k] H')
    (q : MulAction.orbitRel.Quotient (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] B)) :
    mapBialgHomQuotient (φ.comp ψ) q = mapBialgHomQuotient ψ (mapBialgHomQuotient φ q) := by
  induction q using Quotient.inductionOn with
  | h f =>
    simp only [mapBialgHomQuotient_mk, TauCeti.Bialgebra.TensorProduct.map_id_comp,
      BialgHom.comp_assoc]

end Action

section Central

variable {k L H B : Type*} [CommSemiring k] [CommRing L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H] [CommRing B] [Bialgebra L B] (g : GaloisPoints k H L) {f : L ⊗[k] H →ₐc[L] B}

/-- Conjugation fixes the central homomorphisms. -/
theorem smul_bialgHom_eq_self_of_isCentralPoint
    (hf : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv f.toAlgHom)) : g • f = f := by
  refine BialgHom.coe_toAlgHom_injective ?_
  rw [smul_bialgHom_def, BialgHom.comp_toAlgHom, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  exact hf.comp_pointConjugationAlgHom_eq_self _

-- Keep this rewrite explicit because it requires a proof of centrality for the second argument.
/-- A homomorphism is conjugate to a central homomorphism precisely when they are equal. -/
theorem quotientMk_eq_quotientMk_iff_of_isCentralPoint {f' : L ⊗[k] H →ₐc[L] B}
    (hf : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv f.toAlgHom)) :
    (Quotient.mk _ f' : MulAction.orbitRel.Quotient (GaloisPoints k H L) _) =
        Quotient.mk _ f ↔ f' = f := by
  rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  simp [smul_eq_iff_eq_inv_smul, smul_bialgHom_eq_self_of_isCentralPoint _ hf]

/-- A conjugate of a homomorphism is central exactly when the homomorphism is. -/
@[simp]
theorem isCentralPoint_smul_bialgHom_iff :
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv (g • f).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv f.toAlgHom) := by
  rw [← HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff
    (HopfAlgebra.pointConjugationBialgEquiv (baseChangeEquiv k L H g)) (toConv f.toAlgHom),
    BialgHom.mapDomain_apply, smul_bialgHom_def, BialgHom.comp_toAlgHom, ofConv_toConv]

end Central

end TauCeti.GaloisPoints

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Characters over an extension of a splitting ring

For a tower `k → L → K`, the scalar-tower homomorphism extends characters without any
splitting assumption, and if `L ⊗[k] A` is spanned by its group-like elements then so is
`K ⊗[k] A` (`TauCeti.span_groupLike_eq_top_of_scalarTower`). A commutative `k`-bialgebra split
over `L` has the same characters over `L` and `K`, provided `L` is a domain, `L ⊗[k] A` is
torsion-free over `L`, and `Spec K` is connected.
The comparison extends the coefficients of a character, intertwines compatible
scalar automorphisms of `L` and `K`, and commutes with bialgebra morphisms. This identifies
splitting-field characters with geometric characters while retaining the Galois action.

The construction uses `groupLikeBaseChangeEquiv` and `baseChangeTowerBialgEquiv`.
-/

public section

open scoped TensorProduct

namespace TauCeti

section Map

variable {k L K A : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [CommSemiring K] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
  [Semiring A] [Bialgebra k A]

/-- Extension of the coefficients of a character through a tower of scalar rings. -/
noncomputable def groupLikeScalarTowerHom :
    _root_.GroupLike L (L ⊗[k] A) →* _root_.GroupLike K (K ⊗[k] A) :=
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).mapGroupLike.toMonoidHom.comp
    groupLikeBaseChange

/-- The scalar-tower map extends the scalar coefficients of a character. -/
@[simp]
theorem val_groupLikeScalarTowerHom (x : _root_.GroupLike L (L ⊗[k] A)) :
    (groupLikeScalarTowerHom (K := K) x).val =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K) (AlgHom.id k A) x.val := by
  simp only [groupLikeScalarTowerHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    BialgEquiv.val_mapGroupLike, val_groupLikeBaseChange]
  exact TensorProduct.baseChangeTowerBialgEquiv_one_tmul k L A K x.val

/-- Extending the coefficients of a character through a tower commutes with a bialgebra
morphism. -/
@[simp]
theorem _root_.BialgHom.groupLikeScalarTowerHom_mapGroupLike {B : Type*} [Semiring B]
    [Bialgebra k B] (f : A →ₐc[k] B) (x : _root_.GroupLike L (L ⊗[k] A)) :
    groupLikeScalarTowerHom (K := K)
        ((Bialgebra.TensorProduct.map (BialgHom.id L L) f).mapGroupLike x) =
      (Bialgebra.TensorProduct.map (BialgHom.id K K) f).mapGroupLike
        (groupLikeScalarTowerHom x) := by
  apply _root_.GroupLike.val_injective
  simp only [val_groupLikeScalarTowerHom, BialgHom.val_mapGroupLike]
  induction x.val using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.map_tmul,
      IsScalarTower.toAlgHom_apply, AlgHom.id_apply, BialgHom.id_apply]

/-- **Splitting persists up a tower.** If `L ⊗[k] A` is spanned by its group-like elements,
then so is `K ⊗[k] A` for every `L`-algebra `K`: the extended characters span it. -/
theorem span_groupLike_eq_top_of_scalarTower
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    Submodule.span K (Set.range (_root_.GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤ := by
  set p := Submodule.span K (Set.range (_root_.GroupLike.val (R := K) (A := K ⊗[k] A)))
  set φ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K) (AlgHom.id k A)
  have hsmul (c : L) (y : L ⊗[k] A) : φ (c • y) = algebraMap L K c • φ y := by
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp [φ, Algebra.smul_def]
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  -- `φ` maps the `L`-span of the characters of `L ⊗[k] A` into the `K`-span of their extensions.
  have hφ (y : L ⊗[k] A) : φ y ∈ p := by
    have hy : y ∈ Submodule.span L
        (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨ψ, rfl⟩ := h
      rw [← val_groupLikeScalarTowerHom (K := K)]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add _ _ _ _ hy hz => rw [map_add]; exact p.add_mem hy hz
    | smul c y _ hy => rw [hsmul]; exact p.smul_mem _ hy
  refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    rw [show a ⊗ₜ[k] b = a • φ (1 ⊗ₜ b) by simp [φ, TensorProduct.smul_tmul']]
    exact p.smul_mem a (hφ _)
  | add y z hy hz => exact p.add_mem hy hz

end Map

variable {k L K A : Type*} [CommRing k] [CommRing L] [Algebra k L]
  [CommRing K] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
  [CommRing A] [Bialgebra k A]
  [IsDomain L] [ConnectedSpace (PrimeSpectrum K)]
  [Module.IsTorsionFree L (L ⊗[k] A)]

/-- Extension of the coefficients of a character through a tower, when the intermediate
scalar extension is spanned by its group-like elements. -/
noncomputable def groupLikeScalarTowerEquiv
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    _root_.GroupLike L (L ⊗[k] A) ≃* _root_.GroupLike K (K ⊗[k] A) :=
  (groupLikeBaseChangeEquiv (K := K) hspan).trans
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).mapGroupLike

/-- The character comparison extends coefficients and leaves the original bialgebra fixed. -/
@[simp]
theorem val_groupLikeScalarTowerEquiv
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (x : _root_.GroupLike L (L ⊗[k] A)) :
    (groupLikeScalarTowerEquiv (K := K) hspan x).val =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K) (AlgHom.id k A) x.val := by
  simpa only [groupLikeScalarTowerEquiv, groupLikeScalarTowerHom, MulEquiv.trans_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, groupLikeBaseChangeEquiv_apply] using
      val_groupLikeScalarTowerHom (K := K) x

/-- Compatible scalar automorphisms commute with extending a character through a tower.

This is an explicit rewrite rule: `simp` cannot infer `σ` from the left-hand side.
Use it with the chosen compatible automorphisms and their compatibility proof. -/
theorem groupLikeScalarTowerEquiv_smul
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (σ : K ≃ₐ[k] K) (τ : L ≃ₐ[k] L)
    (hστ : ∀ a, σ (algebraMap L K a) = algebraMap L K (τ a))
    (x : _root_.GroupLike L (L ⊗[k] A)) :
    groupLikeScalarTowerEquiv (K := K) hspan (τ • x) =
      σ • groupLikeScalarTowerEquiv (K := K) hspan x := by
  apply _root_.GroupLike.val_injective
  simp only [ScalarAut.val_smul, val_groupLikeScalarTowerEquiv]
  induction x.val using TensorProduct.inductionOn with
  | add x y hx hy => simp only [ScalarAut.smul_add_tensor, map_add, hx, hy]
  | tmul a b => simp only [ScalarAut.smul_tmul, Algebra.TensorProduct.map_tmul,
      IsScalarTower.toAlgHom_apply, AlgHom.id_apply, hστ]

/-- The character comparison through a tower commutes with a bialgebra morphism between
split bialgebras.

This is an explicit rewrite rule: `simp` cannot infer the spanning proof of the source
from the left-hand side. -/
theorem groupLikeScalarTowerEquiv_mapGroupLike {B : Type*} [CommRing B] [Bialgebra k B]
    [Module.IsTorsionFree L (L ⊗[k] B)]
    (hA : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (hB : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] B))) = ⊤)
    (f : A →ₐc[k] B) (x : _root_.GroupLike L (L ⊗[k] A)) :
    groupLikeScalarTowerEquiv (K := K) hB
        ((Bialgebra.TensorProduct.map (BialgHom.id L L) f).mapGroupLike x) =
      (Bialgebra.TensorProduct.map (BialgHom.id K K) f).mapGroupLike
        (groupLikeScalarTowerEquiv (K := K) hA x) := by
  apply _root_.GroupLike.val_injective
  rw [val_groupLikeScalarTowerEquiv, ← val_groupLikeScalarTowerHom,
    BialgHom.groupLikeScalarTowerHom_mapGroupLike, BialgHom.val_mapGroupLike,
    BialgHom.val_mapGroupLike, val_groupLikeScalarTowerHom, val_groupLikeScalarTowerEquiv]

end TauCeti

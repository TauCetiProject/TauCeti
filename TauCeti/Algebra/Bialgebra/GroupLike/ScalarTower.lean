/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Characters over an extension of a splitting ring

For a tower `k → L → K`, the scalar-tower homomorphism extends characters without any
splitting assumption, and if `L ⊗[k] A` is spanned by its group-like elements then so is
`K ⊗[k] A` (`TauCeti.span_groupLike_eq_top_of_scalarTower`). A commutative `k`-bialgebra split
over `L` has the same characters over `L` and `K`, provided `L` is a domain, `L ⊗[k] A` is
torsion-free over `L`, and `Spec K` is connected.
The comparison extends the coefficients of a character, intertwines compatible
scalar automorphisms of `L` and `K`, and commutes with bialgebra morphisms. This identifies
splitting-field characters with geometric characters while retaining the Galois action. In
particular an automorphism of `K` fixing `L` fixes all characters over `K`
(`GroupLike.smul_eq_self_of_span_eq_top`).

An isomorphism of scalar rings over `k` identifies the characters without any splitting assumption
(`AlgEquiv.groupLikeScalarCongr`).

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

/-- Extending the coefficients of a character from a scalar ring to itself does nothing. -/
@[simp]
theorem _root_.GroupLike.groupLikeScalarTowerHom_self (x : _root_.GroupLike L (L ⊗[k] A)) :
    groupLikeScalarTowerHom (K := L) x = x := by
  apply _root_.GroupLike.val_injective
  rw [val_groupLikeScalarTowerHom, TauCeti.IsScalarTower.toAlgHom_self,
    Algebra.TensorProduct.map_id, AlgHom.id_apply]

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

/-- Compatible scalar automorphisms commute with extending the coefficients of a character through a
tower.

This is an explicit rewrite rule: `simp` cannot infer `σ` from the left-hand side. -/
theorem groupLikeScalarTowerHom_smul (σ : K ≃ₐ[k] K) (τ : L ≃ₐ[k] L)
    (hστ : ∀ a, σ (algebraMap L K a) = algebraMap L K (τ a)) (x : _root_.GroupLike L (L ⊗[k] A)) :
    groupLikeScalarTowerHom (τ • x) = σ • groupLikeScalarTowerHom (K := K) x := by
  apply _root_.GroupLike.val_injective
  simp only [ScalarAut.val_smul, val_groupLikeScalarTowerHom]
  induction x.val using TensorProduct.inductionOn with
  | add x y hx hy => simp only [ScalarAut.smul_add_tensor, map_add, hx, hy]
  | tmul a b => simp only [ScalarAut.smul_tmul, Algebra.TensorProduct.map_tmul,
      IsScalarTower.toAlgHom_apply, AlgHom.id_apply, hστ]

/-- **Splitting persists up a tower.** If `L ⊗[k] A` is spanned by its group-like elements,
then so is `K ⊗[k] A` for every `L`-algebra `K`: the extended characters span it. -/
theorem span_groupLike_eq_top_of_scalarTower
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    Submodule.span K (Set.range (_root_.GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤ := by
  -- Extend scalars to `K` in two stages, then identify `K ⊗[L] (L ⊗[k] A)` with `K ⊗[k] A`.
  have h := congrArg (Submodule.map
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).toLinearEquiv.toLinearMap)
    (span_one_tmul_eq_top (A := K) hspan)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h
  refine eq_top_iff.mpr (h ▸ Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨groupLikeScalarTowerHom x, by simp⟩

/-- Extending the coefficients of a character from `L` to `K` and back to `L` does not change it, if
the composite of the structure maps `L → K → L` is the identity. -/
theorem groupLikeScalarTowerHom_comp_eq_id [Algebra K L] [IsScalarTower k K L]
    (h : ∀ a : L, algebraMap K L (algebraMap L K a) = a) :
    (groupLikeScalarTowerHom (k := k) (L := K) (K := L) (A := A)).comp
      (groupLikeScalarTowerHom (L := L)) = MonoidHom.id _ :=
  MonoidHom.ext fun x ↦ _root_.GroupLike.val_injective <| by
    rw [MonoidHom.comp_apply, val_groupLikeScalarTowerHom, val_groupLikeScalarTowerHom]
    induction x.val using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [h]

end Map

section Congr

variable {k L K A : Type*} [CommSemiring k] [CommSemiring L]
  [Algebra k L] [CommSemiring K] [Algebra k K] [Semiring A] [Bialgebra k A] (e : L ≃ₐ[k] K)

/-- **Characters over isomorphic scalar rings.** An isomorphism `e : L ≃ₐ[k] K` identifies the
characters over `L` with the characters over `K`, without a splitting assumption. -/
noncomputable def _root_.AlgEquiv.groupLikeScalarCongr :
    _root_.GroupLike L (L ⊗[k] A) ≃* _root_.GroupLike K (K ⊗[k] A) :=
  letI : Algebra L K := e.toRingEquiv.toRingHom.toAlgebra
  letI : Algebra K L := e.symm.toRingEquiv.toRingHom.toAlgebra
  haveI : IsScalarTower k L K := .of_algebraMap_eq fun x ↦ (e.commutes x).symm
  haveI : IsScalarTower k K L := .of_algebraMap_eq fun x ↦ (e.symm.commutes x).symm
  MonoidHom.toMulEquiv (groupLikeScalarTowerHom (k := k)) (groupLikeScalarTowerHom (k := k))
    (groupLikeScalarTowerHom_comp_eq_id e.symm_apply_apply)
    (groupLikeScalarTowerHom_comp_eq_id e.apply_symm_apply)

/-- The inverse comparison of characters over isomorphic scalar rings is the comparison for
`e.symm`. -/
@[simp]
theorem _root_.AlgEquiv.groupLikeScalarCongr_symm :
    (e.groupLikeScalarCongr (A := A)).symm = e.symm.groupLikeScalarCongr := (rfl)

/-- The comparison of characters over isomorphic scalar rings applies `e` to the scalars. -/
@[simp]
theorem _root_.AlgEquiv.val_groupLikeScalarCongr
    (x : _root_.GroupLike L (L ⊗[k] A)) :
    (e.groupLikeScalarCongr x).val =
      Algebra.TensorProduct.map e.toAlgHom (AlgHom.id k A) x.val := by
  let _ : Algebra L K := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower k L K := .of_algebraMap_eq fun x ↦ (e.commutes x).symm
  -- `e.groupLikeScalarCongr` is by definition the extension of coefficients along `e`
  exact val_groupLikeScalarTowerHom x

/-- The comparison of characters over isomorphic scalar rings intertwines an automorphism of `L`
with its conjugate by `e`. -/
theorem _root_.AlgEquiv.groupLikeScalarCongr_smul
    (σ : L ≃ₐ[k] L) (x : _root_.GroupLike L (L ⊗[k] A)) :
    e.groupLikeScalarCongr (σ • x) = e.autCongr σ • e.groupLikeScalarCongr x := by
  let _ : Algebra L K := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower k L K := .of_algebraMap_eq fun x ↦ (e.commutes x).symm
  -- `e.groupLikeScalarCongr` is by definition the extension of coefficients along `e`
  exact groupLikeScalarTowerHom_smul (e.autCongr σ) σ
    (fun a ↦ by simp [RingHom.algebraMap_toAlgebra]) x

end Congr

/-- Extension through a faithfully flat last step in a tower is injective on characters.
The coordinate algebra need not be spanned by its characters. -/
theorem groupLikeScalarTowerHom_injective {k L K A : Type*}
    [CommSemiring k] [CommRing L] [Algebra k L] [CommRing K] [Algebra k K]
    [Algebra L K] [IsScalarTower k L K] [Module.FaithfullyFlat L K]
    [Semiring A] [Bialgebra k A] :
    Function.Injective (groupLikeScalarTowerHom (k := k) (L := L) (K := K) (A := A)) :=
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).mapGroupLike.injective.comp
    groupLikeBaseChange_injective

/-- If the characters over the intermediate ring span, every character at the top
of the tower descends to the intermediate ring. -/
theorem groupLikeScalarTowerHom_surjective {k L K A : Type*}
    [CommSemiring k] [CommRing L] [Algebra k L] [CommRing K] [Algebra k K]
    [Algebra L K] [IsScalarTower k L K] [CommSemiring A] [Bialgebra k A]
    [IsDomain L] [PreconnectedSpace (PrimeSpectrum K)] [Module.IsTorsionFree L (L ⊗[k] A)]
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤) :
    Function.Surjective (groupLikeScalarTowerHom (k := k) (K := K) (L := L) (A := A)) := by
  rcases subsingleton_or_nontrivial K with h | h
  · intro χ
    have := Module.subsingleton K (K ⊗[k] A)
    exact ⟨1, _root_.GroupLike.val_injective (Subsingleton.elim _ _)⟩
  · have : ConnectedSpace (PrimeSpectrum K) := ⟨inferInstance⟩
    exact (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L A K).mapGroupLike.surjective.comp
      (groupLikeBaseChange_bijective (K := K) hspan).surjective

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

/-- The forward map of the character comparison is extension of coefficients.
Use this explicitly when rewriting under an inverse. Keeping the equivalence visible to
`simp` lets it cancel with its inverse before evaluating a character. -/
theorem groupLikeScalarTowerEquiv_apply
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (x : _root_.GroupLike L (L ⊗[k] A)) :
    groupLikeScalarTowerEquiv (K := K) hspan x = groupLikeScalarTowerHom x := by
  simp only [groupLikeScalarTowerEquiv, groupLikeScalarTowerHom, MulEquiv.trans_apply,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, groupLikeBaseChangeEquiv_apply]

/-- The character comparison extends coefficients and leaves the original bialgebra fixed. -/
@[simp]
theorem val_groupLikeScalarTowerEquiv
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    (x : _root_.GroupLike L (L ⊗[k] A)) :
    (groupLikeScalarTowerEquiv (K := K) hspan x).val =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L K) (AlgHom.id k A) x.val := by
  rw [groupLikeScalarTowerEquiv_apply, val_groupLikeScalarTowerHom]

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
  rw [groupLikeScalarTowerEquiv_apply, groupLikeScalarTowerEquiv_apply,
    groupLikeScalarTowerHom_smul σ τ hστ]

/-- **Characters defined over `L` are fixed by the automorphisms fixing `L`.** If the group-like
elements of `L ⊗[k] A` span it, then a `k`-automorphism of `K` fixing `L` fixes every group-like
element of `K ⊗[k] A`. -/
theorem _root_.GroupLike.smul_eq_self_of_span_eq_top
    (hspan : Submodule.span L
      (Set.range (_root_.GroupLike.val (R := L) (A := L ⊗[k] A))) = ⊤)
    {σ : K ≃ₐ[k] K} (hσ : ∀ a, σ (algebraMap L K a) = algebraMap L K a)
    (χ : _root_.GroupLike K (K ⊗[k] A)) : σ • χ = χ := by
  obtain ⟨χ, rfl⟩ := (groupLikeScalarTowerEquiv (K := K) hspan).surjective χ
  rw [← groupLikeScalarTowerEquiv_smul hspan σ 1 (by simpa using hσ), one_smul]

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

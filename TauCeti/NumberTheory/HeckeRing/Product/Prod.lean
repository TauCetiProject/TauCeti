/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid.Congr

import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.DoubleCoset.Prod
import TauCeti.GroupTheory.Index.Pi
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Product

/-!
# The Hecke ring of a product of two Hecke pairs

Let `(Δ, H)` and `(Δ', H')` be Hecke pairs in groups `G` and `G'`. Then `(Δ × Δ', H × H')` is a
Hecke pair in `G × G'`, its double cosets are the pairs of double cosets of the factors, and its
Hecke ring is the tensor product of the Hecke rings of the factors, `[H g H] ⊗ [H' g' H']`
corresponding to the double coset of `(g, g')`. In particular it is commutative when the Hecke
rings of the factors are.

For a finite family of Hecke pairs see `TauCeti/NumberTheory/HeckeRing/Product/Pi.lean`.

## Main definitions

* `HeckeCoset.prodEquiv`: the double cosets of a product are the pairs of double cosets.
* `HeckeCosetModule.tensorLinearEquiv`: the Hecke coset module of a product is the tensor product
  of those of the factors.
* `HeckeCosetModule.tensorAlgEquiv`: the Hecke ring of a product is the tensor product of the Hecke
  rings of the factors, as an algebra.
* `HeckeCosetModule.tensorTopAlgEquiv`: the same when `Δ` and `Δ'` are the whole groups.

## Main results

* `IsHeckeTriple.prod`, `IsHeckeTriple.top_prod`: a product of Hecke triples is a Hecke triple.
* `HeckeCoset.snd_mem_iff_of_mk_eq_mk`: whether the second coordinate lies in `H'` depends only on
  the double coset for `H₁ × H'` and `H₂ × H'`.
* `HeckeCoset.degree_prodEquiv`: degrees multiply.
* `HeckeCosetModule.mul_comm_prod`, `HeckeCosetModule.mul_comm_top_prod`: the Hecke ring of a
  product is commutative when those of the factors are.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open DoubleCoset Subgroup
open scoped HeckeCosetModule Pointwise TensorProduct

variable {G G' : Type*} [Group G] [Group G'] {Δ : Submonoid G} {Δ' : Submonoid G'}
  {H₁ H₂ H : Subgroup G} {H₁' H₂' H' : Subgroup G'}

namespace IsHeckeTriple

/-- **A product of Hecke triples is a Hecke triple.** -/
instance prod [IsHeckeTriple Δ H₁ H₂] [IsHeckeTriple Δ' H₁' H₂'] :
    IsHeckeTriple (Δ.prod Δ') (H₁.prod H₁') (H₂.prod H₂') where
  left_le _ hx := ⟨mem_of_mem_left H₂ hx.1, mem_of_mem_left H₂' hx.2⟩
  right_le _ hx := ⟨mem_of_mem_right H₁ hx.1, mem_of_mem_right H₁' hx.2⟩
  commensurable := Commensurable.prod_iff.mpr
    ⟨commensurable (Δ := Δ), commensurable (Δ := Δ')⟩
  le_commensurator_right x hx := by
    rw [mem_toSubmonoid, Commensurable.commensurator_prod]
    exact ⟨le_commensurator_right H₁ hx.1, le_commensurator_right H₁' hx.2⟩

/-- **A product of Hecke triples of whole groups** is a Hecke triple of the whole product group:
if `G` commensurates `H₁, H₂` and `G'` commensurates `H₁', H₂'`, then `G × G'` commensurates
`H₁ × H₁'` and `H₂ × H₂'`. -/
instance top_prod [IsHeckeTriple (⊤ : Submonoid G) H₁ H₂]
    [IsHeckeTriple (⊤ : Submonoid G') H₁' H₂'] :
    IsHeckeTriple (⊤ : Submonoid (G × G')) (H₁.prod H₁') (H₂.prod H₂') :=
  Submonoid.top_prod_top (M := G) (N := G') ▸ prod

end IsHeckeTriple

namespace HeckeCoset

/-- **The double cosets of a product are the pairs of double cosets**: `(H₁ g H₂, H₁' g' H₂')`
corresponds to the double coset of `(g, g')`. -/
def prodEquiv :
    HeckeCoset Δ H₁ H₂ × HeckeCoset Δ' H₁' H₂' ≃
      HeckeCoset (Δ.prod Δ') (H₁.prod H₁') (H₂.prod H₂') where
  toFun D := Quotient.map₂
    (fun (g : Δ) (g' : Δ') ↦ (⟨(g, g'), g.property, g'.property⟩ : Δ.prod Δ'))
    (fun a b hab a' b' hab' ↦ by
      obtain ⟨x, hx, y, hy, h⟩ := DoubleCoset.rel_iff.mp hab
      obtain ⟨x', hx', y', hy', h'⟩ := DoubleCoset.rel_iff.mp hab'
      exact DoubleCoset.rel_iff.mpr ⟨(x, x'), ⟨hx, hx'⟩, (y, y'), ⟨hy, hy'⟩, Prod.ext h h'⟩)
    D.1 D.2
  invFun D := (Quotient.map (fun g : Δ.prod Δ' ↦ (⟨g.val.1, g.property.1⟩ : Δ)) (fun a b hab ↦ by
      obtain ⟨x, hx, y, hy, h⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr ⟨x.1, hx.1, y.1, hy.1, congrArg Prod.fst h⟩) D,
    Quotient.map (fun g : Δ.prod Δ' ↦ (⟨g.val.2, g.property.2⟩ : Δ')) (fun a b hab ↦ by
      obtain ⟨x, hx, y, hy, h⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr ⟨x.2, hx.2, y.2, hy.2, congrArg Prod.snd h⟩) D)
  left_inv := fun ⟨D, D'⟩ ↦ Quotient.inductionOn₂ D D' fun _ _ ↦ rfl
  right_inv D := Quotient.inductionOn D fun _ ↦ rfl

/-- `prodEquiv` sends the double cosets of `g` and `g'` to the double coset of `(g, g')`. -/
@[simp]
theorem prodEquiv_mk_mk (g : Δ) (g' : Δ') :
    prodEquiv (mk H₁ H₂ g, mk H₁' H₂' g') =
      mk (Δ := Δ.prod Δ') (H₁.prod H₁') (H₂.prod H₂')
        ⟨(g, g'), g.property, g'.property⟩ :=
  (rfl)

/-- The inverse of `prodEquiv` sends the double coset of `(g, g')` to the double cosets of `g` and
of `g'`. -/
@[simp]
theorem prodEquiv_symm_mk (g : Δ.prod Δ') :
    prodEquiv.symm (mk (H₁.prod H₁') (H₂.prod H₂') g) =
      (mk H₁ H₂ ⟨g.val.1, g.property.1⟩, mk H₁' H₂' ⟨g.val.2, g.property.2⟩) :=
  (rfl)

/-- `prodEquiv` sends the pair of identity double cosets to the identity double coset. -/
@[simp]
theorem prodEquiv_one : prodEquiv (1 : HeckeCoset Δ H H × HeckeCoset Δ' H' H') = 1 :=
  prodEquiv_mk_mk 1 1

/-- **The underlying set of `prodEquiv (D, D')`** is the product of those of `D` and `D'`. -/
@[simp]
theorem toSet_prodEquiv (D : HeckeCoset Δ H₁ H₂ × HeckeCoset Δ' H₁' H₂') :
    (prodEquiv D).toSet = D.1.toSet ×ˢ D.2.toSet := by
  obtain ⟨D, D'⟩ := D
  induction D using HeckeCoset.induction with | h g =>
  induction D' using HeckeCoset.induction with | h g' =>
  rw [prodEquiv_mk_mk, toSet_mk, toSet_mk, toSet_mk, Subgroup.coe_prod, Subgroup.coe_prod,
    doubleCoset_prod]

/-- If `(g, g')` and `(k, k')` have the same double coset for `H₁ × H'` and `H₂ × H'`, then `g'`
lies in `H'` exactly when `k'` does. -/
theorem snd_mem_iff_of_mk_eq_mk {Δ : Submonoid (G × G')} {x y : Δ}
    (h : mk (H₁.prod H') (H₂.prod H') x = mk (H₁.prod H') (H₂.prod H') y) :
    x.val.2 ∈ H' ↔ y.val.2 ∈ H' := by
  have hmem := mem_toSet_iff.mpr h
  rw [toSet_mk] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := mem_doubleCoset.mp hmem
  rw [hab, Prod.snd_mul, Prod.snd_mul, H'.mul_mem_cancel_right (mem_prod.mp hb).2,
    H'.mul_mem_cancel_left (mem_prod.mp ha).2]

/-- The chosen representative of `prodEquiv (D, D')` lies in the double coset of the pair of
chosen representatives of `D` and `D'`. -/
theorem rep_prodEquiv_mem_doubleCoset (D : HeckeCoset Δ H₁ H₂ × HeckeCoset Δ' H₁' H₂') :
    ((prodEquiv D).rep : G × G') ∈
      doubleCoset ((D.1.rep : G), (D.2.rep : G')) (H₁.prod H₁' : Set (G × G')) (H₂.prod H₂') := by
  rw [Subgroup.coe_prod, Subgroup.coe_prod, doubleCoset_prod, ← toSet_eq_doubleCoset_rep,
    ← toSet_eq_doubleCoset_rep, ← toSet_prodEquiv]
  exact rep_mem (prodEquiv D)

/-- **Degrees multiply**: `H₁ g H₂ × H₁' g' H₂'` contains `deg(H₁ g H₂) deg(H₁' g' H₂')` left
cosets of `H₂ × H₂'`. -/
@[simp]
theorem degree_prodEquiv (D : HeckeCoset Δ H₁ H₂ × HeckeCoset Δ' H₁' H₂') :
    (prodEquiv D).degree = D.1.degree * D.2.degree := by
  obtain ⟨D, D'⟩ := D
  induction D using HeckeCoset.induction with | h g =>
  induction D' using HeckeCoset.induction with | h g' =>
  have hconj : ConjAct.toConjAct ((g : G), (g' : G')) • H₂.prod H₂' =
      (ConjAct.toConjAct (g : G) • H₂).prod (ConjAct.toConjAct (g' : G') • H₂') := by
    ext x
    simp [mem_pointwise_smul_iff_inv_smul_mem, mem_prod, ConjAct.smul_def]
  rw [prodEquiv_mk_mk, degree_mk, degree_mk, degree_mk, hconj, relIndex_prod]

end HeckeCoset

namespace HeckeCosetModule

section Tensor

variable (R : Type*) [CommSemiring R]

/-- **The Hecke coset module of a product is the tensor product of those of the factors**, the
tensor `[D] ⊗ [D']` corresponding to the double coset `HeckeCoset.prodEquiv (D, D')`. -/
noncomputable def tensorLinearEquiv :
    HeckeCosetModule Δ H₁ H₂ R ⊗[R] HeckeCosetModule Δ' H₁' H₂' R ≃ₗ[R]
      HeckeCosetModule (Δ.prod Δ') (H₁.prod H₁') (H₂.prod H₂') R :=
  (finsuppTensorFinsupp' R (HeckeCoset Δ H₁ H₂) (HeckeCoset Δ' H₁' H₂')).trans
    (Finsupp.domLCongr HeckeCoset.prodEquiv)

/-- The coefficients of the image of a pure tensor `f ⊗ f'` are the products of the coefficients of
`f` and `f'`. -/
@[simp]
theorem tensorLinearEquiv_tmul_apply (f : HeckeCosetModule Δ H₁ H₂ R)
    (f' : HeckeCosetModule Δ' H₁' H₂' R) (D : HeckeCoset Δ H₁ H₂ × HeckeCoset Δ' H₁' H₂') :
    tensorLinearEquiv R (f ⊗ₜ f') (HeckeCoset.prodEquiv D) = f D.1 * f' D.2 :=
  -- `HeckeCosetModule` is a type synonym of `Finsupp`, whose evaluation lemmas apply here
  (congrArg (finsuppTensorFinsupp' R (HeckeCoset Δ H₁ H₂) (HeckeCoset Δ' H₁' H₂') (f ⊗ₜ f'))
    (HeckeCoset.prodEquiv.symm_apply_apply D)).trans
      (finsuppTensorFinsupp'_apply_apply R _ _ f f' D.1 D.2)

/-- The image of a tensor of basis elements is a basis element. -/
@[simp]
theorem tensorLinearEquiv_single_tmul_single (D : HeckeCoset Δ H₁ H₂) (D' : HeckeCoset Δ' H₁' H₂')
    (a b : R) :
    tensorLinearEquiv R (single R D a ⊗ₜ single R D' b) =
      single R (HeckeCoset.prodEquiv (D, D')) (a * b) := by
  classical
  ext E
  obtain ⟨E, rfl⟩ := HeckeCoset.prodEquiv.surjective E
  rw [tensorLinearEquiv_tmul_apply]
  simp only [single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]
  split_ifs <;> simp_all

variable [IsHeckeTriple Δ H H] [IsHeckeTriple Δ' H' H']

/-- The structure constants of a product are the tensors of the structure constants of the
factors. -/
theorem tensorLinearEquiv_structureConstants (D₁ D₂ : HeckeCoset Δ H H)
    (D₁' D₂' : HeckeCoset Δ' H' H') :
    tensorLinearEquiv R (structureConstants R H H H D₁.rep D₂.rep ⊗ₜ
        structureConstants R H' H' H' D₁'.rep D₂'.rep) =
      structureConstants R (H.prod H') (H.prod H') (H.prod H')
        (HeckeCoset.prodEquiv (D₁, D₁')).rep (HeckeCoset.prodEquiv (D₂, D₂')).rep := by
  ext E
  obtain ⟨E, rfl⟩ := HeckeCoset.prodEquiv.surjective E
  rw [tensorLinearEquiv_tmul_apply, structureConstants_apply, structureConstants_apply,
    structureConstants_apply,
    multiplicity_doubleCoset_congr_first _ _ _ _ _ (HeckeCoset.rep_prodEquiv_mem_doubleCoset _),
    multiplicity_doubleCoset_congr_second _ _ _ _ _ (HeckeCoset.rep_prodEquiv_mem_doubleCoset _),
    multiplicity_doubleCoset_congr _ _ (HeckeCoset.rep_prodEquiv_mem_doubleCoset _),
    multiplicity_prod, Nat.cast_mul]

/-- **The Hecke product of pure tensors is computed in the factors.** -/
theorem tensorLinearEquiv_mul_tmul_mul (f g : 𝕋 Δ H R) (f' g' : 𝕋 Δ' H' R) :
    tensorLinearEquiv R ((f * g) ⊗ₜ (f' * g')) =
      tensorLinearEquiv R (f ⊗ₜ f') * tensorLinearEquiv R (g ⊗ₜ g') := by
  -- both sides are additive in each of the four variables, so basis elements suffice
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [MulZeroClass.zero_mul, TensorProduct.zero_tmul, map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [_root_.add_mul, TensorProduct.add_tmul, map_add, ih₁, ih₂]
  | hsingle D₁ a =>
  induction g using HeckeCosetModule.induction_linear with
  | h0 => simp only [MulZeroClass.mul_zero, TensorProduct.zero_tmul, map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [_root_.mul_add, TensorProduct.add_tmul, map_add, ih₁, ih₂]
  | hsingle D₂ b =>
  induction f' using HeckeCosetModule.induction_linear with
  | h0 => simp only [MulZeroClass.zero_mul, TensorProduct.tmul_zero, map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [_root_.add_mul, TensorProduct.tmul_add, map_add, ih₁, ih₂]
  | hsingle D₁' a' =>
  induction g' using HeckeCosetModule.induction_linear with
  | h0 => simp only [MulZeroClass.mul_zero, TensorProduct.tmul_zero, map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [_root_.mul_add, TensorProduct.tmul_add, map_add, ih₁, ih₂]
  | hsingle D₂' b' =>
  simp only [single_mul_single, tensorLinearEquiv_single_tmul_single,
    ← tensorLinearEquiv_structureConstants, smul_smul, TensorProduct.smul_tmul_smul, map_smul]
  rw [mul_mul_mul_comm]

/-- **The Hecke ring of a product is the tensor product of the Hecke rings of the factors**, as an
algebra over the commutative semiring `R` of coefficients. The tensor `[H g H] ⊗ [H' g' H']`
corresponds to the double coset of `(g, g')` (`tensorAlgEquiv_single_tmul_single`). -/
noncomputable def tensorAlgEquiv :
    𝕋 Δ H R ⊗[R] 𝕋 Δ' H' R ≃ₐ[R] 𝕋 (Δ.prod Δ') (H.prod H') R :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (tensorLinearEquiv R)
    (tensorLinearEquiv_mul_tmul_mul R) (by
      rw [one_def, one_def, tensorLinearEquiv_single_tmul_single, _root_.mul_one, one_def]
      exact congrArg (single R · 1) HeckeCoset.prodEquiv_one)

/-- `tensorAlgEquiv` acts as `tensorLinearEquiv`. -/
-- Not `@[simp]`: the ring-homomorphism lemmas apply to `tensorAlgEquiv` only.
theorem tensorAlgEquiv_apply (x : 𝕋 Δ H R ⊗[R] 𝕋 Δ' H' R) :
    tensorAlgEquiv R x = tensorLinearEquiv R x :=
  (rfl)

/-- The coefficients of the image of a pure tensor `f ⊗ f'` are the products of the coefficients of
`f` and `f'`. -/
@[simp]
theorem tensorAlgEquiv_tmul_apply (f : 𝕋 Δ H R) (f' : 𝕋 Δ' H' R)
    (D : HeckeCoset Δ H H × HeckeCoset Δ' H' H') :
    tensorAlgEquiv R (f ⊗ₜ f') (HeckeCoset.prodEquiv D) = f D.1 * f' D.2 :=
  tensorLinearEquiv_tmul_apply R f f' D

/-- `tensorAlgEquiv` sends `[D] ⊗ [D']` to the basis element of the product double coset. -/
@[simp]
theorem tensorAlgEquiv_single_tmul_single (D : HeckeCoset Δ H H) (D' : HeckeCoset Δ' H' H')
    (a b : R) :
    tensorAlgEquiv R (single R D a ⊗ₜ single R D' b) =
      single R (HeckeCoset.prodEquiv (D, D')) (a * b) :=
  tensorLinearEquiv_single_tmul_single R D D' a b

/-- **The Hecke ring of a product is commutative when those of the factors are.** -/
theorem mul_comm_prod (h : ∀ f g : 𝕋 Δ H R, f * g = g * f)
    (h' : ∀ f g : 𝕋 Δ' H' R, f * g = g * f) (f g : 𝕋 (Δ.prod Δ') (H.prod H') R) :
    f * g = g * f := by
  let : CommSemiring (𝕋 Δ H R) := { instSemiringHeckeRing R with mul_comm := h }
  let : CommSemiring (𝕋 Δ' H' R) := { instSemiringHeckeRing R with mul_comm := h' }
  obtain ⟨x, rfl⟩ := (tensorAlgEquiv R).surjective f
  obtain ⟨y, rfl⟩ := (tensorAlgEquiv R).surjective g
  rw [← map_mul, ← map_mul]
  exact congrArg _ (_root_.mul_comm x y)

end Tensor

section Top

variable (R : Type*) [CommSemiring R] [IsHeckeTriple (⊤ : Submonoid G) H H]
  [IsHeckeTriple (⊤ : Submonoid G') H' H']

/-- **The Hecke ring of `H × H'` in the whole group `G × G'`** is the tensor product of the Hecke
rings of `H` in `G` and of `H'` in `G'`: the case `Δ = G`, `Δ' = G'` of `tensorAlgEquiv`. -/
noncomputable def tensorTopAlgEquiv :
    𝕋 (⊤ : Submonoid G) H R ⊗[R] 𝕋 (⊤ : Submonoid G') H' R ≃ₐ[R]
      𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R :=
  (tensorAlgEquiv R).trans (submonoidCongr R Submonoid.top_prod_top)

/-- `tensorTopAlgEquiv` sends `[H g H] ⊗ [H' g' H']` to the double coset of `(g, g')`. -/
@[simp]
theorem tensorTopAlgEquiv_single_mk_tmul_single_mk (g : (⊤ : Submonoid G))
    (g' : (⊤ : Submonoid G')) (a b : R) :
    tensorTopAlgEquiv R (single R (HeckeCoset.mk H H g) a ⊗ₜ single R (HeckeCoset.mk H' H' g') b) =
      single R (HeckeCoset.mk (H.prod H') (H.prod H') ⟨(g, g'), Submonoid.mem_top _⟩) (a * b) := by
  rw [tensorTopAlgEquiv, AlgEquiv.trans_apply, tensorAlgEquiv_single_tmul_single,
    submonoidCongr_single, HeckeCoset.prodEquiv_mk_mk, HeckeCoset.map_mk]
  exact congrArg (single R · _) (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- The coefficient of the double coset of `(g, g')` in the image of `f ⊗ f'` is the product of the
coefficients of `H g H` in `f` and of `H' g' H'` in `f'`. -/
@[simp]
theorem tensorTopAlgEquiv_tmul_apply_mk (f : 𝕋 (⊤ : Submonoid G) H R)
    (f' : 𝕋 (⊤ : Submonoid G') H' R) (g : (⊤ : Submonoid (G × G'))) :
    tensorTopAlgEquiv R (f ⊗ₜ f') (HeckeCoset.mk (H.prod H') (H.prod H') g) =
      f (HeckeCoset.mk H H ⟨g.val.1, Submonoid.mem_top _⟩) *
        f' (HeckeCoset.mk H' H' ⟨g.val.2, Submonoid.mem_top _⟩) := by
  have hg : HeckeCoset.mk (H.prod H') (H.prod H') g =
      (HeckeCoset.prodEquiv (HeckeCoset.mk H H ⟨g.val.1, Submonoid.mem_top _⟩,
        HeckeCoset.mk H' H' ⟨g.val.2, Submonoid.mem_top _⟩)).map
          (Submonoid.top_prod_top (M := G) (N := G')).le le_rfl le_rfl := by
    rw [HeckeCoset.prodEquiv_mk_mk, HeckeCoset.map_mk]
    exact HeckeCoset.mk_congr_val rfl
  rw [hg, tensorTopAlgEquiv, AlgEquiv.trans_apply, submonoidCongr_apply_map,
    tensorAlgEquiv_tmul_apply]

/-- **The Hecke ring of `H × H'` in the whole group `G × G'` is commutative** when those of `H` in
`G` and of `H'` in `G'` are. -/
theorem mul_comm_top_prod (h : ∀ f g : 𝕋 (⊤ : Submonoid G) H R, f * g = g * f)
    (h' : ∀ f g : 𝕋 (⊤ : Submonoid G') H' R, f * g = g * f)
    (f g : 𝕋 (⊤ : Submonoid (G × G')) (H.prod H') R) : f * g = g * f :=
  (submonoidCongr R (Submonoid.top_prod_top (M := G) (N := G'))).symm.injective (by
    rw [map_mul, map_mul, mul_comm_prod R h h'])

end Top

end HeckeCosetModule

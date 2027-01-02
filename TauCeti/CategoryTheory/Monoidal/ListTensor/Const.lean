/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.ListTensor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Lift

/-!
# Ordered tensor products of a constant family

The ordered tensor product `TauCeti.listTensor` of a constant family with value `A` does not depend
on the labels of the factors, but only on their number: it is the tensor power `TauCeti.tensorPow`.
The labels are useful for describing permutations of the factors, and the tensor powers for
describing the result; `TauCeti.listTensorConstIso` passes from one to the other.

For a monoid object `M`, the factors over a concatenation `L j₁ ++ ⋯ ++ L jₘ` of lists can be
multiplied block by block, which gives a map `M^{⊗ n} ⟶ M^{⊗ m}`. It is compatible with iterated
concatenation, and as a map of tensor powers it depends only on the lengths of the blocks.

## Main definitions

* `TauCeti.listTensorConstIso A l h`: the isomorphism `listTensor (fun _ ↦ A) l ≅ tensorPow A n` for
  a list `l` of length `n`.
* `TauCeti.listTensorMulBlocks M L N`: the multiplication of blocks.
* `TauCeti.tensorPowMulBlocks M L N hn hm`: the multiplication of blocks, on tensor powers.

## Main results

* `TauCeti.listTensorConstIso_hom_tensorPowLift_id`: multiplying all factors ignores the labels.
* `TauCeti.listTensorMulBlocks_listTensorMulBlocks`: multiplication in two stages.
* `TauCeti.tensorPowMulBlocks_cons`: splitting off the first block, and its special cases for blocks
  of length at most two.
* `TauCeti.tensorPowMulBlocks_congr`: independence of the labels.
-/

public section

open CategoryTheory MonoidalCategory MonObj

universe v u w w' w₁ w₁'

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w} {κ : Type w'}
  {ι' : Type w₁} {κ' : Type w₁'}

/-! ### Forgetting the labels -/

section Const

variable (A : C)

/-- The ordered tensor product of copies of `A` labelled by a list of length `n` is the tensor power
`tensorPow A n`: the labels are forgotten. -/
def listTensorConstIso :
    (l : List ι) → {n : ℕ} → l.length = n → (listTensor (fun _ ↦ A) l ≅ tensorPow A n)
  | [], 0, _ => Iso.refl _
  | _ :: l, _ + 1, h => whiskerLeftIso A (listTensorConstIso l (Nat.succ.inj h))

/-- On the empty list, forgetting the labels is the identity of the unit. -/
@[simp]
lemma listTensorConstIso_nil (h : ([] : List ι).length = 0) :
    listTensorConstIso A ([] : List ι) h = Iso.refl (𝟙_ C) :=
  (rfl)

/-- Forgetting the labels of a nonempty list acts on the tail by whiskering. -/
@[simp]
lemma listTensorConstIso_cons (a : ι) (l : List ι) {n : ℕ} (h : (a :: l).length = n + 1) :
    listTensorConstIso A (a :: l) h =
      whiskerLeftIso A (listTensorConstIso A l (Nat.succ.inj h)) :=
  (rfl)

/-- Forgetting the labels is compatible with transport along an equality of lists. -/
@[reassoc]
lemma eqToHom_comp_listTensorConstIso_hom {l l' : List ι} (e : l = l') {n : ℕ}
    (h : l'.length = n) :
    eqToHom (congrArg (listTensor fun _ ↦ A) e) ≫ (listTensorConstIso A l' h).hom =
      (listTensorConstIso A l (by rw [e, h])).hom := by
  subst e
  simp

/-- Forgetting the labels is natural in the object. -/
@[reassoc]
lemma listTensorConstIso_hom_naturality {A B : C} (f : A ⟶ B) (l : List ι) {n : ℕ}
    (h : l.length = n) :
    listTensorMap (fun _ ↦ f) l ≫ (listTensorConstIso B l h).hom =
      (listTensorConstIso A l h).hom ≫ tensorPowMap f n := by
  induction l generalizing n with
  | nil =>
    obtain rfl : 0 = n := h
    simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨l.length, h.symm⟩
    simp only [listTensorMap_cons, listTensorConstIso_cons, whiskerLeftIso_hom,
      tensorPowMap_succ, tensorHom_def, Category.assoc, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ih]

/-- Forgetting the labels turns the splitting of a concatenation into the splitting
`tensorPowAddIso` of a tensor power. -/
@[reassoc]
lemma listTensorAppendIso_hom_listTensorConstIso_hom (l₁ l₂ : List ι) {m n : ℕ}
    (h₁ : l₁.length = m) (h₂ : l₂.length = n) :
    (listTensorAppendIso (fun _ ↦ A) l₁ l₂).hom ≫
        ((listTensorConstIso A l₁ h₁).hom ⊗ₘ (listTensorConstIso A l₂ h₂).hom) ≫
        (tensorPowAddIso A m n).hom =
      (listTensorConstIso A (l₁ ++ l₂) (by simp [h₁, h₂, Nat.add_comm])).hom := by
  induction l₁ generalizing m with
  | nil =>
    obtain rfl : 0 = m := h₁
    dsimp only [List.nil_append]
    simp
  | cons a l₁ ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨l₁.length, h₁.symm⟩
    dsimp only [List.cons_append]
    -- `n + (m + 1)` is `n + m + 1` by definition.
    refine Eq.trans ?_ (congrArg (A ◁ ·) (ih (Nat.succ.inj h₁)))
    simp only [listTensorAppendIso_cons, listTensorConstIso_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, tensorPowAddIso_succ_hom, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp]
    monoidal

/-- Forgetting the labels turns splitting off the last factor of an ordered tensor product into
`tensorPowSuccIso`. -/
@[reassoc]
lemma listTensorAppendIso_hom_listTensorConstIso_hom_tensorPowSuccIso_hom (l : List ι) (a : ι)
    {n : ℕ} (h : l.length = n) :
    (listTensorAppendIso (fun _ ↦ A) l [a]).hom ≫
        ((listTensorConstIso A l h).hom ⊗ₘ (ρ_ A).hom) ≫ (tensorPowSuccIso A n).hom =
      (listTensorConstIso A (l ++ [a]) (by simp [h])).hom := by
  have e {m m' : ℕ} (hm : (l ++ [a]).length = m) (hmm' : m = m') :
      (listTensorConstIso A (l ++ [a]) hm).hom ≫ eqToHom (congrArg (tensorPow A) hmm') =
        (listTensorConstIso A (l ++ [a]) (hm.trans hmm')).hom := by
    subst hmm'
    simp
  rw [← e (by simp [h, Nat.add_comm]) (Nat.add_comm 1 n),
    ← listTensorAppendIso_hom_listTensorConstIso_hom A l [a] h rfl,
    tensorPowSuccIso_hom]
  simp [tensorHom_def]

end Const

/-! ### Multiplying blocks of factors -/

section MulBlocks

variable (M : C) [MonObj M]

/-- Multiplying the factors of an ordered tensor product does not use the labels: it is the
multiplication `tensorPowLift (𝟙 M) n` of the factors of the tensor power. -/
@[reassoc (attr := simp)]
lemma listTensorConstIso_hom_tensorPowLift_id (l : List ι) {n : ℕ} (h : l.length = n) :
    (listTensorConstIso M l h).hom ≫ tensorPowLift (𝟙 M) n = listTensorMul M l := by
  induction l generalizing n with
  | nil =>
    obtain rfl : 0 = n := h
    simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨l.length, h.symm⟩
    simp [tensorPowLift_succ, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]

/-- Multiply the factors over a concatenation `N.flatMap L` block by block: the product of the
factors over the block `L j` is the factor labelled by `j`. -/
def listTensorMulBlocks (L : κ → List ι) (N : List κ) :
    listTensor (fun _ ↦ M) (N.flatMap L) ⟶ listTensor (fun _ ↦ M) N :=
  (listTensorFlatMapIso (fun _ ↦ M) L N).hom ≫ listTensorMap (fun j ↦ listTensorMul M (L j)) N

/-- The defining formula of `listTensorMulBlocks`. -/
lemma listTensorMulBlocks_def (L : κ → List ι) (N : List κ) :
    listTensorMulBlocks M L N = (listTensorFlatMapIso (fun _ ↦ M) L N).hom ≫
      listTensorMap (fun j ↦ listTensorMul M (L j)) N :=
  (rfl)

/-- Multiplying block by block, and then the results, is multiplying all factors at once. -/
@[reassoc (attr := simp)]
lemma listTensorMulBlocks_listTensorMul (L : κ → List ι) (N : List κ) :
    listTensorMulBlocks M L N ≫ listTensorMul M N = listTensorMul M (N.flatMap L) := by
  rw [listTensorMulBlocks_def, Category.assoc, listTensorFlatMapIso_hom_listTensorMul]

/-- Multiplying block by block in two stages is multiplying along the composite blocks. -/
@[reassoc]
lemma listTensorMulBlocks_listTensorMulBlocks {ν : Type*} (L : κ → List ι) (K : ν → List κ)
    (N : List ν) :
    listTensorMulBlocks M L (N.flatMap K) ≫ listTensorMulBlocks M K N =
      eqToHom (by rw [List.flatMap_assoc]) ≫ listTensorMulBlocks M (fun k ↦ (K k).flatMap L) N := by
  rw [listTensorMulBlocks_def, listTensorMulBlocks_def, listTensorMulBlocks_def, Category.assoc,
    listTensorFlatMapIso_hom_naturality_assoc, reassoc_of% listTensorFlatMapIso_hom_flatMap]
  simp only [listTensorMap_comp, listTensorFlatMapIso_hom_listTensorMul]

/-- The multiplication of the factors of a tensor power block by block, for the blocks `L j` of a
concatenation `N.flatMap L` of length `n`. By `tensorPowMulBlocks_congr` it only depends on the
lengths of the blocks. -/
def tensorPowMulBlocks (L : κ → List ι) (N : List κ) {n m : ℕ} (hn : (N.flatMap L).length = n)
    (hm : N.length = m) : tensorPow M n ⟶ tensorPow M m :=
  (listTensorConstIso M _ hn).inv ≫ listTensorMulBlocks M L N ≫ (listTensorConstIso M N hm).hom

/-- The defining formula of `tensorPowMulBlocks`. -/
lemma tensorPowMulBlocks_def (L : κ → List ι) (N : List κ) {n m : ℕ}
    (hn : (N.flatMap L).length = n) (hm : N.length = m) :
    tensorPowMulBlocks M L N hn hm = (listTensorConstIso M _ hn).inv ≫ listTensorMulBlocks M L N ≫
      (listTensorConstIso M N hm).hom :=
  (rfl)

/-- Multiplying no blocks is the identity of the unit. -/
@[simp]
lemma tensorPowMulBlocks_nil (L : κ → List ι) :
    tensorPowMulBlocks M L [] (n := 0) (m := 0) rfl rfl = 𝟙 (𝟙_ C) := by
  rw [tensorPowMulBlocks_def, listTensorMulBlocks_def, listTensorFlatMapIso_nil,
    listTensorMap_nil]
  -- `List.flatMap L []` is `[]` by definition.
  exact (Category.id_comp _).trans ((Category.comp_id _).trans (Category.id_comp _))

/-- Splitting off the first block: multiply its factors, and the remaining ones block by block. -/
lemma tensorPowMulBlocks_cons (L : κ → List ι) (j : κ) (N : List κ) {k n m : ℕ}
    (hk : (L j).length = k) (hn : (N.flatMap L).length = n) (hm : N.length = m) :
    tensorPowMulBlocks M L (j :: N) (n := n + k) (m := m + 1)
        (by simp [hk, ← hn, Nat.add_comm]) (by simp [hm]) =
      (tensorPowAddIso M k n).inv ≫ (tensorPowLift (𝟙 M) k ⊗ₘ tensorPowMulBlocks M L N hn hm) := by
  have h := listTensorAppendIso_hom_listTensorConstIso_hom M (L j) (N.flatMap L) hk hn
  rw [Iso.eq_inv_comp, ← cancel_epi
    ((listTensorConstIso M (L j) hk).hom ⊗ₘ (listTensorConstIso M (N.flatMap L) hn).hom),
    ← cancel_epi (listTensorAppendIso (fun _ ↦ M) (L j) (N.flatMap L)).hom, reassoc_of% h,
    tensorHom_comp_tensorHom, listTensorConstIso_hom_tensorPowLift_id, tensorPowMulBlocks_def,
    tensorPowMulBlocks_def, Iso.hom_inv_id_assoc, listTensorMulBlocks_def, listTensorMulBlocks_def]
  -- `List.flatMap_cons` is not a definitional lemma, so `dsimp` cannot use it to rewrite the
  -- lists in the types of the morphisms; unfolding `List.flatMap` and folding it back can.
  dsimp only [List.flatMap_def, List.map, List.flatten_cons]
  dsimp only [← List.flatMap_def]
  rw [Iso.hom_inv_id_assoc, listTensorFlatMapIso_cons, listTensorConstIso_cons]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, listTensorMap_cons, Category.assoc, tensorHom_def',
    MonoidalCategory.whiskerLeft_comp, whisker_exchange, whisker_exchange_assoc]

/-- An empty first block inserts the unit of `M`. -/
lemma tensorPowMulBlocks_cons_of_length_eq_zero (L : κ → List ι) {j : κ} (N : List κ) {n m : ℕ}
    (hj : (L j).length = 0) (hn : (N.flatMap L).length = n) (hm : N.length = m) :
    tensorPowMulBlocks M L (j :: N) (n := n) (m := m + 1) (by simp [hj, ← hn]) (by simp [hm]) =
      tensorPowMulBlocks M L N hn hm ≫ (λ_ _).inv ≫ η ▷ tensorPow M m := by
  refine (tensorPowMulBlocks_cons M L j N hj hn hm).trans ?_
  rw [tensorPowAddIso_zero, tensorPowLift_zero, tensorHom_def', leftUnitor_inv_naturality_assoc]

/-- A first block with one element is left unchanged. -/
lemma tensorPowMulBlocks_cons_of_length_eq_one (L : κ → List ι) {j : κ} (N : List κ) {n m : ℕ}
    (hj : (L j).length = 1) (hn : (N.flatMap L).length = n) (hm : N.length = m) :
    tensorPowMulBlocks M L (j :: N) (n := n + 1) (m := m + 1)
        (by simp [hj, ← hn, Nat.add_comm]) (by simp [hm]) =
      M ◁ tensorPowMulBlocks M L N hn hm := by
  rw [tensorPowMulBlocks_cons M L j N hj hn hm, tensorPowAddIso_one_inv, tensorPowLift_one,
    Category.comp_id, tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- A first block with two elements is multiplied by the multiplication of `M`. -/
lemma tensorPowMulBlocks_cons_of_length_eq_two (L : κ → List ι) {j : κ} (N : List κ) {n m : ℕ}
    (hj : (L j).length = 2) (hn : (N.flatMap L).length = n) (hm : N.length = m) :
    tensorPowMulBlocks M L (j :: N) (n := n + 2) (m := m + 1)
        (by simp [hj, ← hn, Nat.add_comm]) (by simp [hm]) =
      (α_ M M (tensorPow M n)).inv ≫ (μ ⊗ₘ tensorPowMulBlocks M L N hn hm) := by
  rw [tensorPowMulBlocks_cons M L j N hj hn hm, tensorPowAddIso_succ_inv, tensorPowAddIso_one_inv,
    tensorPowLift_succ, tensorPowLift_one, Category.comp_id, id_tensorHom, tensorHom_def,
    tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc, associator_inv_naturality_middle_assoc]
  rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- If all blocks have one element, multiplying block by block is the identity. -/
lemma tensorPowMulBlocks_eq_id (L : κ → List ι) (N : List κ) (h : ∀ j ∈ N, (L j).length = 1)
    {n : ℕ} (hn : (N.flatMap L).length = n) (hm : N.length = n) :
    tensorPowMulBlocks M L N hn hm = 𝟙 _ := by
  induction N generalizing n with
  | nil =>
    obtain rfl : 0 = n := hm
    exact tensorPowMulBlocks_nil M L
  | cons j N ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨N.length, hm.symm⟩
    have hj := h j List.mem_cons_self
    rw [tensorPowMulBlocks_cons_of_length_eq_one M L N hj
        (by simpa [hj, Nat.add_comm 1] using hn) (Nat.succ.inj hm),
      ih fun k hk ↦ h k (List.mem_cons_of_mem j hk), MonoidalCategory.whiskerLeft_id]

/-- The multiplication of blocks only depends on the lengths of the blocks. -/
lemma tensorPowMulBlocks_congr {L : κ → List ι} {L' : κ' → List ι'} {N : List κ} {N' : List κ'}
    (h : List.Forall₂ (fun j j' ↦ (L j).length = (L' j').length) N N') {n m : ℕ}
    (hn : (N.flatMap L).length = n) (hm : N.length = m) (hn' : (N'.flatMap L').length = n)
    (hm' : N'.length = m) :
    tensorPowMulBlocks M L N hn hm = tensorPowMulBlocks M L' N' hn' hm' := by
  induction h generalizing n m with
  | nil =>
    obtain rfl : 0 = n := hn
    obtain rfl : 0 = m := hm
    exact (tensorPowMulBlocks_nil M L).trans (tensorPowMulBlocks_nil M L').symm
  | @cons j j' N N' hj _ ih =>
    obtain rfl : (N.flatMap L).length + (L j).length = n := by simpa [Nat.add_comm] using hn
    obtain rfl : N.length + 1 = m := hm
    have hN : (N'.flatMap L').length = (N.flatMap L).length := by
      simpa [hj, Nat.add_comm] using hn'
    rw [tensorPowMulBlocks_cons M L j N rfl rfl rfl,
      tensorPowMulBlocks_cons M L' j' N' hj.symm hN (Nat.succ.inj hm'), ih]

variable {M} {M' : C} [MonObj M'] (f : M ⟶ M') [IsMonHom f]

/-- Homomorphisms of monoid objects commute with the multiplication of the factors of an ordered
tensor product. -/
@[reassoc]
lemma listTensorMul_naturality (l : List ι) :
    listTensorMap (fun _ ↦ f) l ≫ listTensorMul M' l = listTensorMul M l ≫ f := by
  rw [← listTensorConstIso_hom_tensorPowLift_id M' l rfl, listTensorConstIso_hom_naturality_assoc,
    tensorPowMap_tensorPowLift, Category.comp_id, ← listTensorConstIso_hom_tensorPowLift_id M l rfl,
    Category.assoc, tensorPowLift_comp, Category.id_comp]

/-- Homomorphisms of monoid objects commute with the multiplication of blocks. -/
@[reassoc]
lemma listTensorMulBlocks_naturality (L : κ → List ι) (N : List κ) :
    listTensorMap (fun _ ↦ f) (N.flatMap L) ≫ listTensorMulBlocks M' L N =
      listTensorMulBlocks M L N ≫ listTensorMap (fun _ ↦ f) N := by
  rw [listTensorMulBlocks_def, listTensorMulBlocks_def, listTensorFlatMapIso_hom_naturality_assoc,
    Category.assoc, listTensorMap_comp, listTensorMap_comp]
  simp only [listTensorMul_naturality]

end MulBlocks

end TauCeti

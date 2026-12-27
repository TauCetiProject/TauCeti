/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Dimension.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.ModelTheory.OMinimal.Cell.Fiber

/-!
# Dimension of fibres and products

Let `S` be an o-minimal structure on a nonempty dense linear order `R` without endpoints, and let
`A ⊆ Rᵐ⁺ⁿ` be definable, with fibres `A_x = {y | Fin.append x y ∈ A}` over the points `x` of `Rᵐ`.
For each `d`, the set `A(d)` of points `x` with `dim A_x = d` is definable, and the part of `A`
lying over `A(d)` has dimension `dim A(d) + d`. So dimension is additive along projections, in
particular for products.

To prove this, take a cell decomposition of `Rᵐ⁺ⁿ`, with the coordinates of the fibre first,
that partitions `A`. The projections of its cells form a cell decomposition of `Rᵐ`. The fibres of a
cell over its projection are cells of one dimension, which is the difference of the dimensions of
the cell and of its projection.

## Main results

* `TauCeti.OMinimalStructure.definable_setOf_dim_fiber_eq`: the set of points whose fibre has a
  given dimension is definable.
* `TauCeti.OMinimalStructure.dim_sep_dim_fiber_eq`: the dimension of the part of `A` lying
  over this set.
* `TauCeti.OMinimalStructure.dim_eq_iSup_dim_setOf_dim_fiber_eq_add`: the dimension of `A` is the
  largest of the numbers `dim A(d) + d`.
* `TauCeti.OMinimalStructure.dim_image_appendEquiv_prod`: the dimension of a product is the sum of
  the dimensions of the factors.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 4, §1.
-/

public section

open Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] [Nonempty R] {S : OMinimalStructure R} {m n : ℕ}
  {A : Set (Fin (m + n) → R)}

/-- A definable subset `A` of `Rᵐ⁺ⁿ` is a finite union of definable sets `C` whose projections to
`Rᵐ` belong to one cell decomposition of `Rᵐ`, whose fibres over their projections have constant
dimension, and for which the dimension formula holds. -/
private theorem Definable.exists_fiber_decomposition (hA : S.Definable (m + n) A) :
    ∃ (𝒟 : Set (Set (Fin m → R))) (𝒞 : Set (Set (Fin (m + n) → R))),
      S.IsCellDecomposition m 𝒟 ∧ 𝒞.Finite ∧ ⋃₀ 𝒞 = A ∧ ∀ C ∈ 𝒞, S.Definable (m + n) C ∧
        (fun z => z ∘ Fin.castAdd n) '' C ∈ 𝒟 ∧
        ∃ c, S.dim C = S.dim ((fun z => z ∘ Fin.castAdd n) '' C) + c ∧
          ∀ x ∈ (fun z => z ∘ Fin.castAdd n) '' C,
            S.dim {y : Fin n → R | Fin.append x y ∈ C} = c := by
  -- `σ` moves the last `n` coordinates to the front.
  let σ : Fin (m + n) ≃ Fin (m + n) := (finCongr (m.add_comm n)).trans finAddFlip
  have hσ (x : Fin m → R) (y : Fin n → R) :
      Fin.append x y ∘ σ = Fin.append y x ∘ Fin.cast (m.add_comm n) := by
    rw [Equiv.coe_trans, ← Function.comp_assoc, Fin.append_comp_finAddFlip]
    ext i
    simp
  have hσa (z : Fin (m + n) → R) : (z ∘ σ) ∘ (Fin.addNat · n) = z ∘ Fin.castAdd n := by
    ext i
    simp [σ]
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA.preimage_comp σ.symm
  refine ⟨_, preimage (· ∘ σ) '' {C ∈ 𝒟 | C ⊆ (· ∘ σ.symm) ⁻¹' A}, h𝒟.image_comp_addNat,
    (h𝒟.finite.subset (sep_subset _ _)).image _, ?_, ?_⟩
  · rw [sUnion_image, ← preimage_sUnion, h𝒟.sUnion_sep_subset fun C hC => hsub C hC ()]
    ext z
    simp [Function.comp_assoc]
  · rintro _ ⟨C, ⟨hC, -⟩, rfl⟩
    have hCσ : (fun z : Fin (m + n) → R => z ∘ σ) '' ((· ∘ σ) ⁻¹' C) = C :=
      image_preimage_eq _ σ.injective.surjective_comp_right
    have hproj : (fun z => z ∘ Fin.castAdd n) '' ((· ∘ σ) ⁻¹' C) =
        (fun z => z ∘ (Fin.addNat · n)) '' C := by
      conv_rhs => rw [← hCσ, image_image]
      simp only [hσa]
    obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC
    obtain ⟨e, c, rfl, he, hc⟩ := hd.exists_isCell_fiber
    refine ⟨(h𝒟.definable hC).preimage_comp σ, hproj ▸ mem_image_of_mem _ hC, c, ?_, ?_⟩
    · rw [hproj, ← dim_image_comp_of_surjective σ.surjective, hCσ, hd.dim_eq, he.dim_eq]
      norm_cast
    · intro x hx
      rw [hproj] at hx
      simpa only [← hσ, mem_preimage] using (hc x hx).dim_eq

/-- The pieces `C` of `Definable.exists_fiber_decomposition`, with the dimension of their fibres
compared to the dimension of the fibres of `A`. The latter is constant on the cells `D` of the
decomposition of `Rᵐ`. The dimension of `C` is at most the sum of the dimensions of its projection
and of a fibre of `A`, and over each `D` with nonempty fibres equality holds for some `C`. -/
private theorem Definable.exists_forall_dim_fiber_eq (hA : S.Definable (m + n) A) :
    ∃ (𝒟 : Set (Set (Fin m → R))) (𝒞 : Set (Set (Fin (m + n) → R))),
      S.IsCellDecomposition m 𝒟 ∧ 𝒞.Finite ∧ ⋃₀ 𝒞 = A ∧
      (∀ D ∈ 𝒟, ∀ x ∈ D, ∀ x' ∈ D, S.dim {y : Fin n → R | Fin.append x y ∈ A} =
        S.dim {y : Fin n → R | Fin.append x' y ∈ A}) ∧
      (∀ C ∈ 𝒞, S.Definable (m + n) C ∧ (fun z => z ∘ Fin.castAdd n) '' C ∈ 𝒟 ∧
        ∀ x ∈ (fun z => z ∘ Fin.castAdd n) '' C,
          S.dim C ≤ S.dim ((fun z => z ∘ Fin.castAdd n) '' C) +
            S.dim {y : Fin n → R | Fin.append x y ∈ A}) ∧
      ∀ D ∈ 𝒟, ∀ x ∈ D, {y : Fin n → R | Fin.append x y ∈ A}.Nonempty →
        ∃ C ∈ 𝒞, (fun z => z ∘ Fin.castAdd n) '' C = D ∧
          S.dim C = S.dim D + S.dim {y : Fin n → R | Fin.append x y ∈ A} := by
  obtain ⟨𝒟, 𝒞, h𝒟, h𝒞, rfl, h⟩ := hA.exists_fiber_decomposition
  have hunion (x : Fin m → R) : {y : Fin n → R | Fin.append x y ∈ ⋃₀ 𝒞} =
      ⋃ C ∈ 𝒞, {y : Fin n → R | Fin.append x y ∈ C} := by
    ext y
    simp
  have hdef (x : Fin m → R) : ∀ C ∈ 𝒞, S.Definable n {y : Fin n → R | Fin.append x y ∈ C} :=
    fun C hC => (h C hC).1.preimage_append x
  have hproj {D : Set (Fin m → R)} (hD : D ∈ 𝒟) {x : Fin m → R} (hx : x ∈ D)
      {C : Set (Fin (m + n) → R)} (hC : C ∈ 𝒞)
      (hxC : x ∈ (fun z => z ∘ Fin.castAdd n) '' C) : (fun z => z ∘ Fin.castAdd n) '' C = D :=
    (h𝒟.isPartition.2 x).unique ⟨(h C hC).2.1, hxC⟩ ⟨hD, hx⟩
  have hmem {C : Set (Fin (m + n) → R)} {x : Fin m → R} :
      {y : Fin n → R | Fin.append x y ∈ C}.Nonempty → x ∈ (fun z => z ∘ Fin.castAdd n) '' C :=
    fun ⟨_, hy⟩ => ⟨_, hy, by simp [Function.comp_def]⟩
  refine ⟨𝒟, 𝒞, h𝒟, h𝒞, rfl, fun D hD x hx x' hx' => ?_, fun C hC => ?_, fun D hD x hx hne => ?_⟩
  · rw [hunion, hunion, dim_biUnion h𝒞 (hdef x), dim_biUnion h𝒞 (hdef x')]
    refine iSup_congr fun C => iSup_congr fun hC => ?_
    obtain ⟨-, -, c, -, hc⟩ := h C hC
    by_cases hCD : (fun z => z ∘ Fin.castAdd n) '' C = D
    · rw [hc x (hCD ▸ hx), hc x' (hCD ▸ hx')]
    · -- Neither point lies in the projection of `C`.
      have hempty {x : Fin m → R} (hx : x ∈ D) : {y : Fin n → R | Fin.append x y ∈ C} = ∅ :=
        not_nonempty_iff_eq_empty.1 fun h => hCD (hproj hD hx hC (hmem h))
      rw [hempty hx, hempty hx']
  · obtain ⟨hCdef, hCD, c, hdim, hc⟩ := h C hC
    refine ⟨hCdef, hCD, fun x hx => ?_⟩
    rw [hdim, ← hc x hx]
    gcongr
    exact fun y hy => ⟨C, hC, hy⟩
  · have h𝒞ne : 𝒞.Nonempty := hne.elim fun y ⟨C, hC, _⟩ => ⟨C, hC⟩
    obtain ⟨C, hC, hdim⟩ := exists_dim_biUnion_eq h𝒞 (hdef x) h𝒞ne
    rw [hunion] at hne ⊢
    have hCne : {y : Fin n → R | Fin.append x y ∈ C}.Nonempty := by
      rwa [← dim_ne_bot_iff (S := S), ← hdim, dim_ne_bot_iff]
    have hxC := hmem hCne
    obtain ⟨-, -, c, hCdim, hc⟩ := h C hC
    refine ⟨C, hC, hproj hD hx hC hxC, ?_⟩
    rw [hdim, hCdim, hc x hxC, hproj hD hx hC hxC]

/-- **Definability of fibre dimension**: for a definable `A ⊆ Rᵐ⁺ⁿ`, the set of points of `Rᵐ` over
which the fibre of `A` has dimension `d` is definable (van den Dries, Chapter 4, (1.5)). -/
theorem definable_setOf_dim_fiber_eq (hA : S.Definable (m + n) A) (d : WithBot ℕ∞) :
    S.Definable m {x | S.dim {y : Fin n → R | Fin.append x y ∈ A} = d} := by
  obtain ⟨𝒟, -, h𝒟, -, -, hconst, -⟩ := hA.exists_forall_dim_fiber_eq
  refine h𝒟.definable_of_subset_or_disjoint fun D hD => ?_
  refine or_iff_not_imp_right.2 fun h x hx => ?_
  obtain ⟨x', hx', hd⟩ := not_disjoint_iff.1 h
  exact (hconst D hD x hx x' hx').trans hd

omit [OrderTopology R] [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] [Nonempty R] in
/-- The part of `A ⊆ Rᵐ⁺ⁿ` lying over the points whose fibre has dimension `d` is the intersection
of `A` with the preimage of the set of these points under the projection to `Rᵐ`. -/
private theorem sep_dim_fiber_eq_inter_preimage (d : WithBot ℕ∞) :
    {z ∈ A | S.dim {y : Fin n → R | Fin.append ((Fin.appendEquiv m n).symm z).1 y ∈ A} = d} =
      A ∩ (fun z => z ∘ Fin.castAdd n) ⁻¹'
        {x | S.dim {y : Fin n → R | Fin.append x y ∈ A} = d} := by
  ext z
  simp [Function.comp_def]

/-- **The fibre dimension formula**: the part of a definable set `A ⊆ Rᵐ⁺ⁿ` lying over the points
whose fibre has dimension `d` has the dimension of the set of these points plus `d` (van den Dries,
Chapter 4, (1.5)). For `d = ⊥`, both sides are `⊥`. -/
theorem dim_sep_dim_fiber_eq (hA : S.Definable (m + n) A) (d : WithBot ℕ∞) :
    S.dim {z ∈ A | S.dim {y : Fin n → R |
        Fin.append ((Fin.appendEquiv m n).symm z).1 y ∈ A} = d} =
      S.dim {x | S.dim {y : Fin n → R | Fin.append x y ∈ A} = d} + d := by
  rw [sep_dim_fiber_eq_inter_preimage]
  set L : Set (Fin m → R) := {x | S.dim {y : Fin n → R | Fin.append x y ∈ A} = d}
  obtain ⟨𝒟, 𝒞, h𝒟, h𝒞, h𝒞A, hconst, hle, hge⟩ := hA.exists_forall_dim_fiber_eq
  have hsub : ∀ D ∈ 𝒟, ∀ x ∈ D, x ∈ L → D ⊆ L := fun D hD x hx hxL x' hx' =>
    (hconst D hD x' hx' x hx).trans hxL
  have hLdef : S.Definable m L := definable_setOf_dim_fiber_eq hA d
  refine le_antisymm ?_ ?_
  · have hcover : A ∩ (fun z => z ∘ Fin.castAdd n) ⁻¹' L =
        ⋃ C ∈ 𝒞, C ∩ (fun z => z ∘ Fin.castAdd n) ⁻¹' L := by
      rw [← iUnion₂_inter, ← sUnion_eq_biUnion, h𝒞A]
    rw [hcover, dim_biUnion h𝒞 fun C hC => (hle C hC).1.inter (hLdef.preimage_comp _)]
    refine iSup₂_le fun C hC => ?_
    obtain hemp | ⟨z, hz, hzL⟩ := (C ∩ (fun z => z ∘ Fin.castAdd n) ⁻¹' L).eq_empty_or_nonempty
    · simp [hemp]
    · have hzC := mem_image_of_mem (fun z => z ∘ Fin.castAdd n) hz
      obtain ⟨-, hCD, hdim⟩ := hle C hC
      calc S.dim (C ∩ (fun z => z ∘ Fin.castAdd n) ⁻¹' L) ≤ S.dim C := dim_mono inter_subset_left
        _ ≤ _ := hdim _ hzC
        _ ≤ S.dim L + d := add_le_add (dim_mono (hsub _ hCD _ hzC hzL)) (le_of_eq hzL)
  · obtain hLe | hLne := L.eq_empty_or_nonempty
    · simp [hLe]
    · obtain rfl | hd := eq_or_ne d ⊥
      · simp
      -- A cell `D ⊆ L` of largest dimension, and a piece `C` of `A` over it of largest dimension.
      have hDL := h𝒟.sUnion_sep_subset fun D hD => or_iff_not_imp_right.2 fun h =>
        let ⟨x, hx, hxL⟩ := not_disjoint_iff.1 h; hsub D hD x hx hxL
      rw [sUnion_eq_biUnion] at hDL
      obtain ⟨D, ⟨hD, hDsub⟩, hDdim⟩ := exists_dim_biUnion_eq (S := S)
        (h𝒟.finite.subset (sep_subset 𝒟 (· ⊆ L))) (s := id) (fun D hD => h𝒟.definable hD.1) (by
          obtain ⟨x, hx⟩ := hLne
          obtain ⟨D, hD, hxD⟩ := h𝒟.exists_mem x
          exact ⟨D, hD, hsub D hD x hxD hx⟩)
      simp only [id_eq] at hDdim
      obtain ⟨x, hx⟩ := h𝒟.nonempty hD
      have hxd : S.dim {y : Fin n → R | Fin.append x y ∈ A} = d := hDsub hx
      obtain ⟨C, hC, rfl, hCdim⟩ := hge D hD x hx (dim_ne_bot_iff.1 (hxd ▸ hd))
      have hLD : S.dim L = S.dim ((fun z => z ∘ Fin.castAdd n) '' C) := by rw [← hDdim, hDL]
      rw [hLD, ← hxd, ← hCdim]
      exact dim_mono fun z hz => ⟨h𝒞A ▸ ⟨C, hC, hz⟩, hDsub (mem_image_of_mem _ hz)⟩

/-- The dimension of a definable set `A ⊆ Rᵐ⁺ⁿ` is the largest of the numbers `dim A(d) + d`, where
`A(d) ⊆ Rᵐ` is the set of points whose fibre has dimension `d`. -/
theorem dim_eq_iSup_dim_setOf_dim_fiber_eq_add (hA : S.Definable (m + n) A) :
    S.dim A = ⨆ d : WithBot ℕ∞,
      (S.dim {x | S.dim {y : Fin n → R | Fin.append x y ∈ A} = d} + d) := by
  simp only [← dim_sep_dim_fiber_eq hA]
  refine le_antisymm ?_ (iSup_le fun d => dim_mono (sep_subset _ _))
  have hcover : A = ⋃ k ∈ Iic n, {z ∈ A | S.dim {y : Fin n → R |
      Fin.append ((Fin.appendEquiv m n).symm z).1 y ∈ A} = (k : WithBot ℕ∞)} := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion₂_subset fun k _ => sep_subset _ _)
    obtain ⟨k, hk, -⟩ := exists_dim_eq_natCast (S := S) (A := {y : Fin n → R |
      Fin.append ((Fin.appendEquiv m n).symm z).1 y ∈ A})
        ⟨((Fin.appendEquiv m n).symm z).2, by simpa [Fin.append_castAdd_natAdd] using hz⟩
    exact mem_biUnion (x := k) (by exact_mod_cast hk ▸ S.dim_le _) ⟨hz, hk⟩
  conv_lhs => rw [hcover]
  refine (dim_biUnion (finite_Iic n) fun k _ => ?_).trans_le
    (iSup₂_le fun k _ => le_iSup_of_le (k : WithBot ℕ∞) le_rfl)
  rw [sep_dim_fiber_eq_inter_preimage]
  exact hA.inter ((definable_setOf_dim_fiber_eq hA k).preimage_comp (Fin.castAdd n))

/-- The dimension of a product, for definable factors. -/
private theorem Definable.dim_image_appendEquiv_prod {A : Set (Fin m → R)} {B : Set (Fin n → R)}
    (hA : S.Definable m A) (hB : S.Definable n B) :
    S.dim (Fin.appendEquiv m n '' A ×ˢ B) = S.dim A + S.dim B := by
  obtain rfl | hBne := B.eq_empty_or_nonempty
  · simp
  have hfib (x : Fin m → R) : {y : Fin n → R | Fin.append x y ∈ Fin.appendEquiv m n '' A ×ˢ B} =
      {y ∈ B | x ∈ A} := by
    ext y
    simp [Equiv.image_eq_preimage_symm, and_comm]
  have hbase : {x | S.dim {y : Fin n → R | Fin.append x y ∈ Fin.appendEquiv m n '' A ×ˢ B} =
      S.dim B} = A := by
    ext x
    rw [mem_ofPred_eq, hfib]
    by_cases hx : x ∈ A
    · simp [hx]
    · simpa [hx, eq_comm (a := (⊥ : WithBot ℕ∞))] using hBne.ne_empty
  have h := dim_sep_dim_fiber_eq (hA.image_appendEquiv_prod hB) (S.dim B)
  rw [hbase] at h
  rw [← h]
  congr 1
  refine (sep_eq_self_iff_mem_true.2 ?_).symm
  rintro _ ⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩
  simpa using hbase.ge hx

/-- **Dimension of products**: `dim (A × B) = dim A + dim B`, where the product is taken in
`Fin.append` coordinates (van den Dries, Chapter 4, §1). The sets need not be definable. -/
@[simp]
theorem dim_image_appendEquiv_prod (A : Set (Fin m → R)) (B : Set (Fin n → R)) :
    S.dim (Fin.appendEquiv m n '' A ×ˢ B) = S.dim A + S.dim B := by
  refine le_antisymm (dim_le_iff.2 fun d C hC hd => ?_) ?_
  · -- A cell in the product lies in the product of its two projections.
    have hdef₁ := hd.definable.image_comp (Fin.castAdd n)
    have hdef₂ := hd.definable.image_comp (Fin.natAdd m)
    refine (hd.le_dim ?_).trans ((hdef₁.dim_image_appendEquiv_prod hdef₂).le.trans
      (add_le_add (dim_mono ?_) (dim_mono ?_)))
    · intro z hz
      exact ⟨(z ∘ Fin.castAdd n, z ∘ Fin.natAdd m), ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩,
        funext fun i => by simp [Function.comp_def, Fin.append_castAdd_natAdd]⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hC hz
      simpa [Function.comp_def] using hp.1
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hC hz
      simpa [Function.comp_def] using hp.2
  · obtain rfl | hA := A.eq_empty_or_nonempty
    · simp
    obtain rfl | hB := B.eq_empty_or_nonempty
    · simp
    obtain ⟨a, ha, C, hCA, hC⟩ := exists_dim_eq_natCast (S := S) hA
    obtain ⟨b, hb, D, hDB, hD⟩ := exists_dim_eq_natCast (S := S) hB
    rw [ha, hb, ← hC.dim_eq, ← hD.dim_eq, ← hC.definable.dim_image_appendEquiv_prod hD.definable]
    exact dim_mono (image_mono (prod_mono hCA hDB))

end TauCeti.OMinimalStructure

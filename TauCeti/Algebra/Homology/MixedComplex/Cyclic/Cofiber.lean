/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.MixedComplex.Cofiber
public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.Basic

/-!
# The cyclic complex of a mixed cone with contractible rows

Let `φ : F ⟶ G` and `ν : G ⟶ F` be maps of chain complexes with `φ ≫ ν = 0` and `ν ≫ φ = 0`, and let
`cofiber φ ν` be the mapping cone of `φ` with the operator `B` given by `ν`. Its cyclic complex is
the total complex of the double complex with columns

```text
G ⟵φ— F ⟵ν— G ⟵φ— F ⟵ν— ⋯.
```

A map `π : G ⟶ P` with `φ ≫ π = 0` augments the rows, hence induces a chain map
`CC(cofiber φ ν) ⟶ P`. Suppose that the augmented rows are contractible in each degree, through maps
`α : G ⟶ F`, `β : F ⟶ G` and `σ : P ⟶ G` which need not commute with the differentials. If `G`
vanishes in negative degrees, hence also `F`, the induced map is a homotopy equivalence.

The proof does not use homology, so it applies in any preadditive category with the coproducts
needed to form `CC`. The contraction of the rows is a homotopy on `CC(cofiber φ ν)` from the
identity to an endomorphism `s` over `P`. Off the augmentation, `s` is given by the commutators of
the contraction with the differentials of `F` and `G`; these lower the degree in `F` or `G`, so `s`
is locally nilpotent there, and `HomotopyEquiv.ofHomotopyId` applies.

## Main definitions

* `TauCeti.MixedComplex.cyclicCofiberDesc`: the map `CC(cofiber φ ν) ⟶ P` induced by `π`.
* `TauCeti.MixedComplex.cyclicCofiberHomotopyEquiv`: it is a homotopy equivalence when the augmented
  rows are contractible in each degree.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565-591, §1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.1.
-/

public section

open CategoryTheory Limits HomologicalComplex homotopyCofiber

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproductsOfShape ℕ C]

variable {F G P : ChainComplex C ℤ} {φ : F ⟶ G} {ν : G ⟶ F} (hφν : φ ≫ ν = 0) (hνφ : ν ≫ φ = 0)
  [HasHomotopyCofiber φ] {α : ∀ i, G.X i ⟶ F.X i} {β : ∀ i, F.X i ⟶ G.X i}
  (hF : ∀ i, φ.f i ≫ α i + β i ≫ ν.f i = 𝟙 _)
  {π : G ⟶ P} (hπ : φ ≫ π = 0) {σ : ∀ i, P.X i ⟶ G.X i}
  (hG : ∀ i, α i ≫ φ.f i + π.f i ≫ σ i = 𝟙 _)
  (hν : ∀ i, π.f i ≫ σ i = ν.f i ≫ β i)

/-- The chain map `CC(cofiber φ ν) ⟶ P` induced by a chain map `π : G ⟶ P` with `φ ≫ π = 0`: it is
`π` on the summand `G` of the `u ^ 0`-column, and zero on the summand `F` and on the other
columns. -/
noncomputable def cyclicCofiberDesc : (cofiber φ ν hφν hνφ).cyclic ⟶ P :=
  cyclicDescOfB _ (homotopyCofiber.desc φ π (.ofEq hπ)) fun i j ↦ by
    by_cases hij : i + 1 = j
    · rw [cofiber_B _ _ _ _ hij]; simp
    · rw [shape_B _ _ _ hij, zero_comp]

/-- On the `u ^ 0`-column, `cyclicCofiberDesc` is the map out of the mapping cone induced by `π`. -/
@[reassoc (attr := simp)]
lemma toCyclic_cyclicCofiberDesc :
    toCyclic _ ≫ cyclicCofiberDesc hφν hνφ hπ = homotopyCofiber.desc φ π (.ofEq hπ) :=
  toCyclic_cyclicDescOfB ..

/-- `cyclicCofiberDesc` followed by a chain map `g` is induced by `π ≫ g`. -/
@[reassoc]
lemma cyclicCofiberDesc_comp {P' : ChainComplex C ℤ} (g : P ⟶ P') :
    cyclicCofiberDesc hφν hνφ hπ ≫ g =
      cyclicCofiberDesc hφν hνφ (π := π ≫ g) (by rw [reassoc_of% hπ, zero_comp]) := by
  rw [cyclicCofiberDesc, cyclicDescOfB_comp, cyclicCofiberDesc]
  congr 1
  ext n : 1
  exact ext_from_X φ (n - 1) n (sub_add_cancel n 1) (by simp) (by simp)

/-- `cyclicCofiberDesc` is natural in `φ` and `ν`. -/
@[reassoc]
lemma cyclicMap_cofiberMap_cyclicCofiberDesc {F' G' : ChainComplex C ℤ} {φ' : F' ⟶ G'}
    {ν' : G' ⟶ F'} {hφν' : φ' ≫ ν' = 0} {hνφ' : ν' ≫ φ' = 0} [HasHomotopyCofiber φ']
    {π' : G' ⟶ P} (hπ' : φ' ≫ π' = 0) (a : F ⟶ F') (b : G ⟶ G') (hφ : a ≫ φ' = φ ≫ b)
    (hν : b ≫ ν' = ν ≫ a) :
    cyclicMap (cofiberMap hφν hνφ hφν' hνφ' a b hφ hν) ≫ cyclicCofiberDesc hφν' hνφ' hπ' =
      cyclicCofiberDesc hφν hνφ (π := b ≫ π') (by rw [← reassoc_of% hφ, hπ', comp_zero]) := by
  rw [cyclicCofiberDesc, cyclicMap_cyclicDescOfB, cyclicCofiberDesc]
  congr 1
  ext n : 1
  exact ext_from_X φ (n - 1) n (sub_add_cancel n 1) (by simp) (by simp)

/-- Let `F` be contractible through `s`. On the mixed complex with underlying complex `G` and
`B = φ ∘ s ∘ ν`, a chain map `π : G ⟶ P` with `φ ≫ π = 0` vanishes on `B`, and the comparison from
the mixed cone identifies the two induced maps on cyclic complexes. -/
@[reassoc]
lemma cyclicMap_cofiberToOfContraction_cyclicDescOfB (s : Homotopy (𝟙 F) 0) :
    cyclicMap (cofiberToOfContraction φ ν hφν hνφ s) ≫
        (ofContraction φ ν hφν hνφ s).cyclicDescOfB π
          (fun i j ↦ by simp [← comp_f, hπ]) =
      cyclicCofiberDesc hφν hνφ hπ := by
  have h (i : ℤ) : φ.f i ≫ π.f i = 0 := by rw [← comp_f, hπ, zero_f]
  rw [cyclicMap_cyclicDescOfB, cyclicCofiberDesc]
  congr 1
  ext n : 1
  exact ext_from_X φ (n - 1) n (sub_add_cancel n 1) (by simp [h]) (by simp)

/-! ### The columns of the double complex

The columns of the double complex are indexed by `i : ℕ` and by the two summands of the cone. A term
of total degree `n` is `G_j` with `j = n - 2 i`, or `F_j` with `j + 1 = n - 2 i`. -/

/-- The inclusion of `G_j` in total degree `n`, as a summand of the column of `u ^ (-i)`. -/
private noncomputable def inG (n : ℤ) (i : ℕ) (j : ℤ) (h : n - 2 * i = j) :
    G.X j ⟶ (cofiber φ ν hφν hνφ).cyclic.X n :=
  (G.XIsoOfEq h.symm).hom ≫ inrX φ (n - 2 * i) ≫ (cofiber φ ν hφν hνφ).cyclicι n i

/-- The inclusion of `F_j` in total degree `n`, as a summand of the column of `u ^ (-i)`. -/
private noncomputable def inF (n : ℤ) (i : ℕ) (j : ℤ) (h : j + 1 = n - 2 * i) :
    F.X j ⟶ (cofiber φ ν hφν hνφ).cyclic.X n :=
  inlX φ j (n - 2 * i) h ≫ (cofiber φ ν hφν hνφ).cyclicι n i

private lemma hom_ext_in {n : ℤ} {Z : C} {f g : (cofiber φ ν hφν hνφ).cyclic.X n ⟶ Z}
    (h₁ : ∀ i j h, inG hφν hνφ n i j h ≫ f = inG hφν hνφ n i j h ≫ g)
    (h₂ : ∀ i j h, inF hφν hνφ n i j h ≫ f = inF hφν hνφ n i j h ≫ g) : f = g := by
  refine cyclic_hom_ext _ fun i ↦
    ext_from_X φ (n - 2 * i - 1) (n - 2 * i) (sub_add_cancel _ 1) ?_ ?_
  · simpa [inF] using h₂ i _ (sub_add_cancel _ 1)
  · simpa [inG] using h₁ i _ rfl

@[reassoc]
private lemma inG_zero_d (n m j j' : ℤ) (h : n - 2 * (0 : ℕ) = j) (h' : m - 2 * (0 : ℕ) = j') :
    inG hφν hνφ n 0 j h ≫ (cofiber φ ν hφν hνφ).cyclic.d n m =
      G.d j j' ≫ inG hφν hνφ m 0 j' h' := by
  subst h h'
  simp [inG]

@[reassoc]
private lemma inG_succ_d (n m : ℤ) (i : ℕ) (j j' : ℤ) (h : n - 2 * (i + 1 : ℕ) = j)
    (h' : m - 2 * (i + 1 : ℕ) = j') (h'' : j + 1 = m - 2 * i) :
    inG hφν hνφ n (i + 1) j h ≫ (cofiber φ ν hφν hνφ).cyclic.d n m =
      G.d j j' ≫ inG hφν hνφ m (i + 1) j' h' + ν.f j ≫ inF hφν hνφ m i j h'' := by
  subst h h'
  simp only [inG, inF, Category.assoc, cyclicι_d_succ, Preadditive.comp_add, cofiber_complex,
    inrX_cofiber_B_assoc φ ν hφν hνφ h'', XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp,
    homotopyCofiber_d, inrX_d_assoc]

@[reassoc]
private lemma inF_d (n m : ℤ) (i : ℕ) (j j' : ℤ) (h : j + 1 = n - 2 * i)
    (h' : j' + 1 = m - 2 * i) (h'' : m - 2 * i = j) :
    inF hφν hνφ n i j h ≫ (cofiber φ ν hφν hνφ).cyclic.d n m =
      φ.f j ≫ inG hφν hνφ m i j h'' - F.d j j' ≫ inF hφν hνφ m i j' h' := by
  subst h''
  have hd : inlX φ (m - 2 * i) (n - 2 * i) h ≫ (homotopyCofiber φ).d (n - 2 * i) (m - 2 * i) = _ :=
    inlX_d φ (n - 2 * i) (m - 2 * i) j' h h'
  simp only [homotopyCofiber_d, neg_add_eq_sub] at hd
  rcases i with _ | i
  · simp only [inG, inF, Category.assoc, cyclicι_d_zero, cofiber_complex, XIsoOfEq_rfl,
      Iso.refl_hom, Category.id_comp, homotopyCofiber_d, reassoc_of% hd, Preadditive.sub_comp]
  · simp only [inG, inF, Category.assoc, cyclicι_d_succ, Preadditive.comp_add, cofiber_complex,
      inlX_cofiber_B_assoc φ ν hφν hνφ h, zero_comp, add_zero, XIsoOfEq_rfl, Iso.refl_hom,
      Category.id_comp, homotopyCofiber_d, reassoc_of% hd, Preadditive.sub_comp]

/-! ### The contraction of the rows -/

variable (α β) in
/-- The contraction of the rows on total degree `n`: it is `α` from `G` to the next copy of `F` and
`β` from `F` to the next copy of `G`. -/
private noncomputable def rowHomotopy (n n' : ℤ) (h : (ComplexShape.down ℤ).Rel n' n) :
    (cofiber φ ν hφν hνφ).cyclic.X n ⟶ (cofiber φ ν hφν hνφ).cyclic.X n' :=
  cyclicDesc _ n fun i ↦
    sndX φ (n - 2 * i) ≫ α _ ≫ inF hφν hνφ n' i _ (by rw [ComplexShape.down_Rel] at h; lia) +
      fstX φ (n - 2 * i) (n - 2 * i - 1) (sub_add_cancel _ 1) ≫ β _ ≫
        inG hφν hνφ n' (i + 1) _ (by rw [ComplexShape.down_Rel] at h; lia)

@[reassoc]
private lemma inG_rowHomotopy (n n' : ℤ) (h : (ComplexShape.down ℤ).Rel n' n) (i : ℕ) (j : ℤ)
    (hj : n - 2 * i = j) (hj' : j + 1 = n' - 2 * i) :
    inG hφν hνφ n i j hj ≫ rowHomotopy hφν hνφ α β n n' h = α j ≫ inF hφν hνφ n' i j hj' := by
  subst hj
  simp [inG, rowHomotopy]

@[reassoc]
private lemma inF_rowHomotopy (n n' : ℤ) (h : (ComplexShape.down ℤ).Rel n' n) (i : ℕ) (j : ℤ)
    (hj : j + 1 = n - 2 * i) (hj' : n' - 2 * (i + 1 : ℕ) = j) :
    inF hφν hνφ n i j hj ≫ rowHomotopy hφν hνφ α β n n' h =
      β j ≫ inG hφν hνφ n' (i + 1) j hj' := by
  obtain rfl : j = n - 2 * i - 1 := by lia
  simp [inF, rowHomotopy]

@[reassoc]
private lemma inG_zero_desc (n j : ℤ) (h : n - 2 * (0 : ℕ) = j) (h' : n = j) :
    inG hφν hνφ n 0 j h ≫ (cyclicCofiberDesc hφν hνφ hπ).f n =
      π.f j ≫ (P.XIsoOfEq h'.symm).hom := by
  subst h
  rw [inG, cyclicCofiberDesc, Category.assoc, Category.assoc, cyclicDescOfB_f,
    cyclicι_cyclicπZero_zero_assoc, ← XIsoOfEq_hom_naturality]
  simp [-Nat.cast_zero]

@[reassoc]
private lemma inG_succ_desc (n : ℤ) (i : ℕ) (j : ℤ) (h : n - 2 * (i + 1 : ℕ) = j) :
    inG hφν hνφ n (i + 1) j h ≫ (cyclicCofiberDesc hφν hνφ hπ).f n = 0 := by
  rw [inG, cyclicCofiberDesc, Category.assoc, Category.assoc, cyclicDescOfB_f,
    cyclicι_cyclicπZero_succ_assoc, zero_comp, comp_zero, comp_zero]

@[reassoc]
private lemma inF_desc (n : ℤ) (i : ℕ) (j : ℤ) (h : j + 1 = n - 2 * i) :
    inF hφν hνφ n i j h ≫ (cyclicCofiberDesc hφν hνφ hπ).f n = 0 := by
  rcases i with _ | i
  · rw [inF, cyclicCofiberDesc, Category.assoc, cyclicDescOfB_f, cyclicι_cyclicπZero_zero_assoc,
      ← XIsoOfEq_hom_naturality]
    simp [-Nat.cast_zero]
  · rw [inF, cyclicCofiberDesc, Category.assoc, cyclicDescOfB_f, cyclicι_cyclicπZero_succ_assoc,
      zero_comp, comp_zero]

variable (α β) in
/-- The endomorphism `1 - (d h + h d)` of `CC(cofiber φ ν)`, for `h` the contraction of the
rows. -/
private noncomputable def rowEnd :
    (cofiber φ ν hφν hνφ).cyclic ⟶ (cofiber φ ν hφν hνφ).cyclic :=
  𝟙 _ - Homotopy.nullHomotopicMap' (rowHomotopy hφν hνφ α β)

private lemma rowEnd_f (n : ℤ) :
    (rowEnd hφν hνφ α β).f n = 𝟙 _ -
      ((cofiber φ ν hφν hνφ).cyclic.d n (n - 1) ≫
          rowHomotopy hφν hνφ α β (n - 1) n (sub_add_cancel n 1) +
        rowHomotopy hφν hνφ α β n (n + 1) rfl ≫ (cofiber φ ν hφν hνφ).cyclic.d (n + 1) n) := by
  rw [rowEnd, sub_f_apply, id_f, Homotopy.nullHomotopicMap'_f (k₂ := n + 1) (k₀ := n - 1) rfl
    (sub_add_cancel n 1)]

include hG in
@[reassoc]
private lemma inG_zero_rowEnd (n j j' : ℤ) (h : n - 2 * (0 : ℕ) = j)
    (h' : j' + 1 = n - 2 * (0 : ℕ)) :
    inG hφν hνφ n 0 j h ≫ (rowEnd hφν hνφ α β).f n =
      (π.f j ≫ σ j) ≫ inG hφν hνφ n 0 j h -
        (G.d j j' ≫ α j' - α j ≫ F.d j j') ≫ inF hφν hνφ n 0 j' h' := by
  rw [rowEnd_f, eq_sub_of_add_eq' (hG j), Preadditive.comp_sub, Preadditive.comp_add,
    inG_zero_d_assoc hφν hνφ n (n - 1) j j' h (by lia),
    inG_rowHomotopy hφν hνφ (n - 1) n _ 0 j' (by lia) h',
    inG_rowHomotopy_assoc hφν hνφ n (n + 1) _ 0 j h (by lia),
    inF_d hφν hνφ (n + 1) n 0 j j' (by lia) h' h]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Category.comp_id,
    Category.id_comp]
  abel

include hG hν in
@[reassoc]
private lemma inG_succ_rowEnd (n : ℤ) (i : ℕ) (j j' : ℤ) (h : n - 2 * (i + 1 : ℕ) = j)
    (h' : j' + 1 = n - 2 * (i + 1 : ℕ)) :
    inG hφν hνφ n (i + 1) j h ≫ (rowEnd hφν hνφ α β).f n =
      (α j ≫ F.d j j' - G.d j j' ≫ α j') ≫ inF hφν hνφ n (i + 1) j' h' := by
  have hj := hG j
  rw [hν, ← eq_sub_iff_add_eq] at hj
  rw [rowEnd_f, Preadditive.comp_sub, Preadditive.comp_add,
    inG_succ_d_assoc hφν hνφ n (n - 1) i j j' h (by lia) (by lia), Preadditive.add_comp,
    Category.assoc, Category.assoc,
    inG_rowHomotopy hφν hνφ (n - 1) n _ (i + 1) j' (by lia) h',
    inF_rowHomotopy hφν hνφ (n - 1) n _ i j (by lia) h,
    inG_rowHomotopy_assoc hφν hνφ n (n + 1) _ (i + 1) j h (by lia),
    inF_d hφν hνφ (n + 1) n (i + 1) j j' (by lia) h' h]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
    Category.comp_id, Category.id_comp, reassoc_of% hj]
  abel

include hF in
@[reassoc]
private lemma inF_rowEnd (n : ℤ) (i : ℕ) (j j' : ℤ) (h : j + 1 = n - 2 * i)
    (h' : n - 2 * (i + 1 : ℕ) = j') :
    inF hφν hνφ n i j h ≫ (rowEnd hφν hνφ α β).f n =
      (F.d j j' ≫ β j' - β j ≫ G.d j j') ≫ inG hφν hνφ n (i + 1) j' h' := by
  have hj := eq_sub_iff_add_eq.2 (hF j)
  rw [rowEnd_f, Preadditive.comp_sub, Preadditive.comp_add,
    inF_d_assoc hφν hνφ n (n - 1) i j j' h (by lia) (by lia), Preadditive.sub_comp,
    Category.assoc, Category.assoc,
    inG_rowHomotopy hφν hνφ (n - 1) n _ i j (by lia) h,
    inF_rowHomotopy hφν hνφ (n - 1) n _ i j' (by lia) h',
    inF_rowHomotopy_assoc hφν hνφ n (n + 1) _ i j h (by lia),
    inG_succ_d hφν hνφ (n + 1) n i j j' (by lia) h' h]
  simp only [Preadditive.comp_add, Preadditive.sub_comp, Category.assoc,
    Category.comp_id, Category.id_comp, reassoc_of% hj]
  abel

variable (hG₀ : ∀ i < 0, IsZero (G.X i))

omit [HasCoproductsOfShape ℕ C] [HasHomotopyCofiber φ] in
include hF in
/-- The complex `F` vanishes wherever `G` does, since the rows are contractible. -/
private lemma isZero_X_of_isZero_X {i : ℤ} (hi : IsZero (G.X i)) : IsZero (F.X i) := by
  rw [IsZero.iff_id_eq_zero, ← hF, hi.eq_of_tgt (φ.f i) 0, hi.eq_of_tgt (β i) 0]
  simp

include hF hG hν hG₀ in
/-- Off the first copy of `G`, the endomorphism `rowEnd` lowers the degree `j` in `F` or `G`, so its
`k`-th power vanishes on the terms of degree `j < k`. -/
private lemma in_rowEnd_pow (n : ℤ) (k : ℕ) (j : ℤ) (hj : j < k) :
    (∀ i h, inG hφν hνφ n (i + 1) j h ≫
      (End.of (rowEnd hφν hνφ α β) ^ k).asHom.f n = 0) ∧
    ∀ i h, inF hφν hνφ n i j h ≫ (End.of (rowEnd hφν hνφ α β) ^ k).asHom.f n = 0 := by
  induction k generalizing j with
  | zero =>
    exact ⟨fun i h ↦ (hG₀ j hj).eq_of_src _ _,
      fun i h ↦ (isZero_X_of_isZero_X hF (hG₀ j hj)).eq_of_src _ _⟩
  | succ k ih =>
    obtain ⟨ihG, ihF⟩ := ih (j - 1) (by push_cast at hj; lia)
    refine ⟨fun i h ↦ ?_, fun i h ↦ ?_⟩
    · rw [pow_succ, End.mul_asHom, comp_f,
        inG_succ_rowEnd_assoc hφν hνφ hG hν n i j (j - 1) h (by lia), ihF, comp_zero]
    · rw [pow_succ, End.mul_asHom, comp_f,
        inF_rowEnd_assoc hφν hνφ hF n i j (j - 1) h (by lia), ihG, comp_zero]

include hF hG hν hG₀ in
/-- On the first copy of `G`, the `k`-th power of `rowEnd` vanishes on the kernel of `π` in
degrees `j < k`. -/
private lemma inG_zero_rowEnd_pow (n : ℤ) (k : ℕ) (j : ℤ) (hj : j < k) (h : n - 2 * (0 : ℕ) = j)
    {A : C} (y : A ⟶ G.X j) (hy : y ≫ π.f j = 0) :
    y ≫ inG hφν hνφ n 0 j h ≫ (End.of (rowEnd hφν hνφ α β) ^ k).asHom.f n = 0 := by
  rcases k with _ | k
  · exact (hG₀ j hj).eq_of_tgt y 0 ▸ zero_comp
  · rw [pow_succ, End.mul_asHom, comp_f,
      inG_zero_rowEnd_assoc hφν hνφ hG n j (j - 1) h (by lia), Preadditive.sub_comp,
      Category.assoc, Category.assoc, Category.assoc,
      (in_rowEnd_pow hφν hνφ hF hG hν hG₀ n k (j - 1) (by push_cast at hj; lia)).2, comp_zero,
      sub_zero, reassoc_of% hy, zero_comp]

/-- The endomorphism `rowEnd` is compatible with the augmentation. -/
private lemma rowEnd_comp_desc :
    rowEnd hφν hνφ α β ≫ cyclicCofiberDesc hφν hνφ hπ = cyclicCofiberDesc hφν hνφ hπ := by
  have h (n n' : ℤ) (hn : (ComplexShape.down ℤ).Rel n' n) :
      rowHomotopy hφν hνφ α β n n' hn ≫ (cyclicCofiberDesc hφν hνφ hπ).f n' = 0 := by
    have hn' : n + 1 = n' := hn
    refine hom_ext_in hφν hνφ (fun i j h ↦ ?_) fun i j h ↦ ?_
    · rw [inG_rowHomotopy_assoc hφν hνφ n n' hn i j h (by lia), inF_desc, comp_zero, comp_zero]
    · rw [inF_rowHomotopy_assoc hφν hνφ n n' hn i j h (by lia), inG_succ_desc, comp_zero,
        comp_zero]
  ext n : 1
  rw [comp_f, rowEnd_f, Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
    ← Hom.comm, h, reassoc_of% h]
  simp

/-- **The cyclic complex of a mixed cone with contractible augmented rows.** Let `π : G ⟶ P` satisfy
`φ ≫ π = 0`, and suppose that in each degree the augmented row `P ⟵ G ⟵ F ⟵ G ⟵ ⋯` is contracted by
maps `σ`, `α`, `β`, which need not commute with the differentials. If `G` vanishes in negative
degrees, hence also `F`, the map `CC(cofiber φ ν) ⟶ P` induced by `π` is a homotopy equivalence. -/
noncomputable def cyclicCofiberHomotopyEquiv (hσ : ∀ i, σ i ≫ π.f i = 𝟙 _) :
    HomotopyEquiv (cofiber φ ν hφν hνφ).cyclic P :=
  .ofHomotopyId (cyclicCofiberDesc hφν hνφ hπ)
    (fun n ↦ σ n ≫ inG hφν hνφ n 0 n (by simp)) (fun n ↦ by simp [inG_zero_desc, hσ])
    (s := rowEnd hφν hνφ α β)
    (Homotopy.equivSubZero.symm ((Homotopy.ofEq (by simp [rowEnd])).trans
      (Homotopy.nullHomotopy' (rowHomotopy hφν hνφ α β))))
    (rowEnd_comp_desc hφν hνφ hπ) (fun n ↦ (n + 1).toNat)
    (fun n ↦ by
      refine hom_ext_in hφν hνφ (fun i j h ↦ ?_) fun i j h ↦ ?_
      · rcases i with _ | i
        · obtain rfl : j = n := by simpa using h.symm
          have := inG_zero_rowEnd_pow hφν hνφ hF hG hν hG₀ j (j + 1).toNat j (by lia) h
            (π.f j ≫ σ j - 𝟙 _) (by simp [hσ])
          rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at this
          rw [inG_zero_desc_assoc hφν hνφ hπ j j h rfl]
          simpa using this
        · rw [inG_succ_desc_assoc, zero_comp,
            (in_rowEnd_pow hφν hνφ hF hG hν hG₀ n _ j (by lia)).1]
      · rw [inF_desc_assoc, zero_comp,
          (in_rowEnd_pow hφν hνφ hF hG hν hG₀ n _ j (by lia)).2])

@[simp]
lemma cyclicCofiberHomotopyEquiv_hom (hσ : ∀ i, σ i ≫ π.f i = 𝟙 _) :
    (cyclicCofiberHomotopyEquiv hφν hνφ hF hπ hG hν hG₀ hσ).hom =
      cyclicCofiberDesc hφν hνφ hπ :=
  HomotopyEquiv.ofHomotopyId_hom ..

end MixedComplex

end TauCeti

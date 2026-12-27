/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.MixedComplex.Extend

/-!
# Cochain complexes as mixed complexes with `b = 0`

A cochain complex `(K, d)` indexed by `ℤ` is a mixed complex `(K, 0, d)`: the operator `b` is zero
and `B` is the differential, which raises the degree. This is dual to
`TauCeti.MixedComplex.ofComplex`, which regards a chain complex as a mixed complex with `B = 0`.
The example to have in mind is the mixed complex `(Ω^•, 0, d)` of differential forms, with which the
Hochschild mixed complex of a commutative algebra is compared.

Since `b = 0`, the `b`-homology of `(K, 0, d)` in degree `n` is `K_n`. So a morphism from a mixed
complex `(M, b, B)` graded by `ℕ` to `(L, 0, d)`, for a cochain complex `L` indexed by `ℕ`, is a
family of maps `φ_n : M_n ⟶ L_n` with `φ ∘ b = 0` and `φ ∘ B = d ∘ φ`, and it is a
quasi-isomorphism exactly when each `φ_n` induces an isomorphism `H_n(M, b) ⟶ L_n`.

## Main definitions

* `TauCeti.MixedComplex.ofCochainComplex`: the mixed complex `(K, 0, d)`, as a functor.
* `TauCeti.MixedComplex.ofCochainComplexHomologyIso`: its `b`-homology in degree `n` is `K_n`.
* `TauCeti.MixedComplex.extendNatToOfCochainComplex`: the morphism from the extension by zero of an
  `ℕ`-graded mixed complex given by a family `φ_n` as above.

## Main results

* `TauCeti.MixedComplex.quasiIso_extendNatToOfCochainComplex_iff`: when this morphism is a
  quasi-isomorphism.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565–591, §2.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti

namespace MixedComplex

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A cochain complex `(K, d)` indexed by `ℤ`, as the mixed complex `(K, 0, d)`. -/
-- The body is exposed and reducible for unification so that the term of the complex in degree `n`
-- is `K.X n`.
@[expose, implicit_reducible, simps obj_B]
def ofCochainComplex : CochainComplex C ℤ ⥤ MixedComplex C where
  obj K :=
    { complex := graded _ K.X
      B := K.d
      shape_B := K.shape
      B_B := K.d_comp_d }
  map f :=
    { hom := gradedMap _ f.f
      comm_B i j := by simp }

variable {C} in
/-- The operator `b` of `(K, 0, d)` is zero. -/
@[simp]
lemma ofCochainComplex_obj_complex_d (K : CochainComplex C ℤ) (i j : ℤ) :
    ((ofCochainComplex C).obj K).complex.d i j = 0 :=
  rfl

variable {C} in
/-- The isomorphisms between the terms of `(K, 0, d)` in equal degrees are those of `K`. -/
@[simp]
lemma ofCochainComplex_obj_complex_XIsoOfEq (K : CochainComplex C ℤ) {m n : ℤ} (h : m = n) :
    ((ofCochainComplex C).obj K).complex.XIsoOfEq h = K.XIsoOfEq h := by
  subst h
  rfl

variable {C} in
/-- The components of the morphism `(K, 0, d) ⟶ (L, 0, d)` induced by `f` are those of `f`. -/
@[simp]
lemma ofCochainComplex_map_hom_f {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    ((ofCochainComplex C).map f).hom.f n = f.f n :=
  gradedMap_f _ _ n

instance : (ofCochainComplex C).Additive where
  map_add {K L f g} := by
    ext n
    exact (ofCochainComplex_map_hom_f (f + g) n).trans <| congrArg₂ _
      (ofCochainComplex_map_hom_f f n).symm (ofCochainComplex_map_hom_f g n).symm

instance : (ofCochainComplex C).Faithful where
  map_injective {K L f g} h := by
    ext n
    rw [← ofCochainComplex_map_hom_f f, h, ofCochainComplex_map_hom_f]

instance : (ofCochainComplex C).Full where
  map_surjective {K L} f :=
    ⟨{ f := f.hom.f, comm' i j _ := f.comm_B i j }, by ext; exact ofCochainComplex_map_hom_f _ _⟩

variable {C}

section Homology

variable (K : CochainComplex C ℤ)

instance (n : ℤ) : ((ofCochainComplex C).obj K).complex.HasHomology n :=
  hasHomology_graded _ _ n

/-- The `b`-homology of `(K, 0, d)` in degree `n` is `K_n`. -/
noncomputable def ofCochainComplexHomologyIso (n : ℤ) :
    ((ofCochainComplex C).obj K).complex.homology n ≅ K.X n :=
  (XIsoHomologyOfDEqZero (graded _ K.X) n rfl rfl).symm

/-- The isomorphism `H_n(K, 0, d) ≅ K_n` sends the class of a cycle to the cycle itself. -/
@[reassoc (attr := simp)]
lemma homologyπ_ofCochainComplexHomologyIso_hom (n : ℤ) :
    ((ofCochainComplex C).obj K).complex.homologyπ n ≫ (ofCochainComplexHomologyIso K n).hom =
      ((ofCochainComplex C).obj K).complex.iCycles n := by
  rw [← Iso.eq_comp_inv]
  exact (iCycles_XIsoHomologyOfDEqZero_hom (graded _ K.X) n rfl rfl).symm

variable {K}

/-- The isomorphism `H_n(K, 0, d) ≅ K_n` is natural. -/
@[reassoc (attr := simp)]
lemma ofCochainComplexHomologyIso_hom_naturality {L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    homologyMap ((ofCochainComplex C).map f).hom n ≫ (ofCochainComplexHomologyIso L n).hom =
      (ofCochainComplexHomologyIso K n).hom ≫ f.f n := by
  rw [← cancel_epi (((ofCochainComplex C).obj K).complex.homologyπ n)]
  simp only [homologyπ_naturality_assoc, homologyπ_ofCochainComplexHomologyIso_hom, cyclesMap_i,
    homologyπ_ofCochainComplexHomologyIso_hom_assoc]
  exact _ ≫= ofCochainComplex_map_hom_f f n

end Homology

section ExtendNat

open ComplexShape (embeddingDownNatDownInt embeddingDownNatDownInt_f embeddingUpNat)

variable [HasZeroObject C] {K : ChainComplex C ℕ} {BK : ∀ a b : ℕ, K.X a ⟶ K.X b}
  (shape_BK : ∀ a b, a + 1 ≠ b → BK a b = 0) (BK_BK : ∀ a b c, BK a b ≫ BK b c = 0)
  (d_BK_add_BK_d :
    ∀ a, K.d (a + 1) a ≫ BK a (a + 1) + BK (a + 1) (a + 1 + 1) ≫ K.d (a + 1 + 1) (a + 1) = 0)
  (BK_d_zero : BK 0 1 ≫ K.d 1 0 = 0)
  {L : CochainComplex C ℕ} (φ : ∀ n, K.X n ⟶ L.X n)

/-- The components of `extendNatToOfCochainComplex`: `φ n` in degree `n ≥ 0`, and zero in negative
degrees. -/
private noncomputable def extendNatToOfCochainComplexF (i : ℤ) :
    (K.extend embeddingDownNatDownInt).X i ⟶ (L.extend embeddingUpNat).X i :=
  if h : 0 ≤ i then
    (K.extendXIso embeddingDownNatDownInt (Int.toNat_of_nonneg h)).hom ≫ φ i.toNat ≫
      (L.extendXIso embeddingUpNat (Int.toNat_of_nonneg h)).inv
  else 0

private lemma extendNatToOfCochainComplexF_eq {n : ℕ} {i : ℤ}
    (h : embeddingDownNatDownInt.f n = i) (h' : embeddingUpNat.f n = i) :
    extendNatToOfCochainComplexF φ i =
      (K.extendXIso embeddingDownNatDownInt h).hom ≫ φ n ≫
        (L.extendXIso embeddingUpNat h').inv := by
  subst h
  exact dite_eq_left (Int.natCast_nonneg n)

private lemma d_extendNatToOfCochainComplexF (hd : ∀ n, K.d (n + 1) n ≫ φ n = 0) (i : ℤ) :
    (K.extend embeddingDownNatDownInt).d (i + 1) i ≫ extendNatToOfCochainComplexF φ i = 0 := by
  obtain hi | hi := lt_or_ge i 0
  · rw [(K.isZero_extend_embeddingDownNatDownInt_X hi).eq_zero_of_src
      (extendNatToOfCochainComplexF φ i), comp_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have h : embeddingUpNat.f n = n := rfl
    rw [extendNatToOfCochainComplexF_eq φ (embeddingDownNatDownInt_f n) h,
      K.extend_d_eq _ (i := n + 1) (by simp) (embeddingDownNatDownInt_f n)]
    simp [reassoc_of% hd n]

private lemma extendNatToOfCochainComplexF_d
    (hB : ∀ n, φ n ≫ L.d n (n + 1) = BK n (n + 1) ≫ φ (n + 1)) (n : ℕ) :
    extendNatToOfCochainComplexF φ n ≫ (L.extend embeddingUpNat).d n (n + 1 : ℕ) =
      ((K.extendXIso embeddingDownNatDownInt (embeddingDownNatDownInt_f n)).hom ≫ BK n (n + 1) ≫
        (K.extendXIso embeddingDownNatDownInt (embeddingDownNatDownInt_f (n + 1))).inv) ≫
          extendNatToOfCochainComplexF φ (n + 1 : ℕ) := by
  have h (n : ℕ) : embeddingUpNat.f n = n := rfl
  rw [extendNatToOfCochainComplexF_eq φ (embeddingDownNatDownInt_f n) (h n),
    extendNatToOfCochainComplexF_eq φ (embeddingDownNatDownInt_f (n + 1)) (h (n + 1)),
    L.extend_d_eq _ (h n) (h (n + 1))]
  simp [reassoc_of% hB n]

/-- The morphism of mixed complexes `(K, b, B) ⟶ (L, 0, d)`, for a mixed complex `K` graded by `ℕ`
and extended by zero, and a cochain complex `L` indexed by `ℕ`, given by maps `φ n : K_n ⟶ L_n`
which vanish on the image of `b` and intertwine `B` with `d`. -/
noncomputable def extendNatToOfCochainComplex (hd : ∀ n, K.d (n + 1) n ≫ φ n = 0)
    (hB : ∀ n, φ n ≫ L.d n (n + 1) = BK n (n + 1) ≫ φ (n + 1)) :
    extendNat K BK shape_BK BK_BK d_BK_add_BK_d BK_d_zero ⟶
      (ofCochainComplex C).obj (L.extend embeddingUpNat) where
  hom :=
    { f := extendNatToOfCochainComplexF φ
      comm' i j hij := by
        obtain rfl : j + 1 = i := hij
        exact comp_zero.trans (d_extendNatToOfCochainComplexF φ hd j).symm }
  comm_B i j := by
    obtain hi | hi := lt_or_ge i 0
    · exact (K.isZero_extend_embeddingDownNatDownInt_X hi).eq_of_src _ _
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    by_cases hij : (n : ℤ) + 1 = j
    · obtain rfl : ((n + 1 : ℕ) : ℤ) = j := by simpa using hij
      rw [extendNat_B_natCast]
      exact extendNatToOfCochainComplexF_d φ hB n
    · rw [MixedComplex.shape_B _ _ _ hij, MixedComplex.shape_B _ _ _ hij, comp_zero, zero_comp]

variable (hd : ∀ n, K.d (n + 1) n ≫ φ n = 0)
  (hB : ∀ n, φ n ≫ L.d n (n + 1) = BK n (n + 1) ≫ φ (n + 1))

/-- In degree `n ≥ 0`, the morphism `extendNatToOfCochainComplex` is `φ n`. -/
lemma extendNatToOfCochainComplex_hom_f {n : ℕ} {i : ℤ}
    (h : embeddingDownNatDownInt.f n = i) (h' : embeddingUpNat.f n = i) :
    (extendNatToOfCochainComplex shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ hd hB).hom.f i =
      (K.extendXIso embeddingDownNatDownInt h).hom ≫ φ n ≫
        (L.extendXIso embeddingUpNat h').inv :=
  extendNatToOfCochainComplexF_eq φ h h'

/-- On `b`-homology in degree `n ≥ 0`, the morphism `extendNatToOfCochainComplex` is the map
`H_n(K, b) ⟶ L_n` induced by `φ n`. -/
@[reassoc]
lemma homologyMap_extendNatToOfCochainComplex_hom [CategoryWithHomology C] {n : ℕ} {i : ℤ}
    (h : embeddingDownNatDownInt.f n = i) (h' : embeddingUpNat.f n = i) :
    homologyMap (extendNatToOfCochainComplex shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ hd hB).hom i ≫
        (ofCochainComplexHomologyIso (L.extend embeddingUpNat) i).hom ≫
          (L.extendXIso embeddingUpNat h').hom =
      (K.extendHomologyIso embeddingDownNatDownInt h).hom ≫
        K.descHomology (φ n) (n + 1) (ChainComplex.prev ℕ n) (hd n) := by
  have h₁ := extendNatToOfCochainComplex_hom_f shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ hd hB h h'
  let f := extendNatToOfCochainComplex shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ hd hB
  refine (cancel_epi ((K.extend embeddingDownNatDownInt).homologyπ i)).1 ?_
  rw [homologyπ_extendHomologyIso_hom_assoc, homologyπ_descHomology,
    extendCyclesIso_hom_iCycles_assoc]
  refine (homologyπ_naturality_assoc f.hom i _).trans ?_
  rw [homologyπ_ofCochainComplexHomologyIso_hom_assoc]
  refine (cyclesMap_i_assoc f.hom i _).trans ?_
  rw [h₁]
  simp

/-- The morphism `(K, b, B) ⟶ (L, 0, d)` given by `φ` is a quasi-isomorphism exactly when `φ n`
induces an isomorphism `H_n(K, b) ⟶ L_n` for every `n`. -/
theorem quasiIso_extendNatToOfCochainComplex_iff [CategoryWithHomology C] :
    quasiIso C (extendNatToOfCochainComplex shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ hd hB) ↔
      ∀ n, IsIso (K.descHomology (φ n) (n + 1) (ChainComplex.prev ℕ n) (hd n)) := by
  let f := extendNatToOfCochainComplex shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ hd hB
  rw [mem_quasiIso_iff_isIso_homologyMap]
  have key (n : ℕ) : IsIso (homologyMap f.hom n) ↔
      IsIso (K.descHomology (φ n) (n + 1) (ChainComplex.prev ℕ n) (hd n)) := by
    have h := homologyMap_extendNatToOfCochainComplex_hom shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ
      hd hB (embeddingDownNatDownInt_f n) rfl
    rw [← isIso_comp_left_iff (K.extendHomologyIso embeddingDownNatDownInt
      (embeddingDownNatDownInt_f n)).hom, ← h]
    exact (isIso_comp_right_iff _ _).symm
  refine ⟨fun h n ↦ (key n).1 (h n), fun h i ↦ ?_⟩
  obtain hi | hi := lt_or_ge i 0
  · have h₁ : IsZero ((K.extend embeddingDownNatDownInt).X i) :=
      K.isZero_extend_embeddingDownNatDownInt_X hi
    have h₂ : IsZero ((L.extend embeddingUpNat).X i) :=
      L.isZero_extend_X _ i fun n hn ↦ by simp at hn; omega
    exact ⟨0, (ShortComplex.isZero_homology_of_isZero_X₂ _ h₁).eq_of_src _ _,
      (ShortComplex.isZero_homology_of_isZero_X₂ _ h₂).eq_of_src _ _⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact (key n).2 (h n)

/-- The morphisms `(K, b, B) ⟶ (L, 0, d)` given by families of maps are natural in `K` and `L`. -/
@[reassoc]
lemma extendNatMap_extendNatToOfCochainComplex {K' : ChainComplex C ℕ}
    {BK' : ∀ a b : ℕ, K'.X a ⟶ K'.X b} (shape_BK' : ∀ a b, a + 1 ≠ b → BK' a b = 0)
    (BK'_BK' : ∀ a b c, BK' a b ≫ BK' b c = 0)
    (d_BK'_add_BK'_d :
      ∀ a, K'.d (a + 1) a ≫ BK' a (a + 1) + BK' (a + 1) (a + 1 + 1) ≫ K'.d (a + 1 + 1) (a + 1) = 0)
    (BK'_d_zero : BK' 0 1 ≫ K'.d 1 0 = 0) {L' : CochainComplex C ℕ} (φ' : ∀ n, K'.X n ⟶ L'.X n)
    (hd' : ∀ n, K'.d (n + 1) n ≫ φ' n = 0)
    (hB' : ∀ n, φ' n ≫ L'.d n (n + 1) = BK' n (n + 1) ≫ φ' (n + 1)) (f : K ⟶ K')
    (comm : ∀ a b, f.f a ≫ BK' a b = BK a b ≫ f.f b) (g : L ⟶ L')
    (h : ∀ n, f.f n ≫ φ' n = φ n ≫ g.f n) :
    extendNatMap shape_BK BK_BK d_BK_add_BK_d BK_d_zero shape_BK' BK'_BK' d_BK'_add_BK'_d
          BK'_d_zero f comm ≫
        extendNatToOfCochainComplex shape_BK' BK'_BK' d_BK'_add_BK'_d BK'_d_zero φ' hd' hB' =
      extendNatToOfCochainComplex shape_BK BK_BK d_BK_add_BK_d BK_d_zero φ hd hB ≫
        (ofCochainComplex C).map (extendMap g embeddingUpNat) := by
  ext i : 2
  obtain hi | hi := lt_or_ge i 0
  · exact (K.isZero_extend_embeddingDownNatDownInt_X hi).eq_of_src _ _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  have hn : embeddingUpNat.f n = n := rfl
  -- the components of the two composites are the composites of the components by definition
  refine (congrArg₂ (· ≫ ·)
    ((congr_hom (extendNatMap_hom ..) _).trans (extendMap_f f _ (embeddingDownNatDownInt_f n)))
    (extendNatToOfCochainComplex_hom_f _ _ _ _ _ _ _ (embeddingDownNatDownInt_f n) hn)).trans <|
    Eq.trans ?_ (congrArg₂ (· ≫ ·)
      (extendNatToOfCochainComplex_hom_f _ _ _ _ _ _ _ (embeddingDownNatDownInt_f n) hn)
      ((ofCochainComplex_map_hom_f _ _).trans (extendMap_f g _ hn))).symm
  simp [reassoc_of% h n]

end ExtendNat

end MixedComplex

end TauCeti

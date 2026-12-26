/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.Algebra.Homology.MixedComplex.Basic

/-!
# Mixed complexes from mapping cones

Let `φ : F ⟶ G` and `ν : G ⟶ F` be maps of chain complexes indexed by `ℤ` with `φ ≫ ν = 0` and
`ν ≫ φ = 0`. The mapping cone of `φ`, with term `F_{n-1} ⊕ G_n` in degree `n`, is a mixed complex:
its operator `B` sends `(x, y)` to `(ν y, 0)`. In block form, on `G_n ⊕ F_{n-1}`,

```text
b = [[d_G, φ], [0, -d_F]],    B = [[0, 0], [ν, 0]].
```

The construction is natural in `(F, G, φ, ν)`. If `F` has a contraction `s`, then `G` itself is a
mixed complex, with `B = φ ∘ s ∘ ν`, and the retraction `(x, y) ↦ y + φ (s x)` of the cone onto `G`
is a map of mixed complexes and a homotopy equivalence of the underlying complexes.

For the signed cyclic operator `T = (-1)ⁿ t`, the norm `N` and the two boundaries `b`, `b'` of a
cyclic module, the maps `φ = 1 - T : (C, b') ⟶ (C, b)` and `ν = N` give Connes' operator
`B = (1 - T) s N`.

## Main definitions

* `TauCeti.MixedComplex.cofiber`: the mapping cone of `φ` as a mixed complex.
* `TauCeti.MixedComplex.cofiberMap`: its functoriality.
* `TauCeti.MixedComplex.ofContraction`: the mixed complex on `G` given by a contraction of `F`.
* `TauCeti.MixedComplex.cofiberToOfContraction`: the comparison between the two.

## Main results

* `TauCeti.MixedComplex.quasiIso_cofiberMap`: quasi-isomorphisms of complexes induce a
  quasi-isomorphism of cones.
* `TauCeti.MixedComplex.quasiIso_cofiberToOfContraction`: the comparison is a quasi-isomorphism.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), 223-273, §2.1, where the mixed complex of a precyclic module is such a cone.
-/

public section

open CategoryTheory Limits HomologicalComplex homotopyCofiber

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Cofiber

variable {F G : ChainComplex C ℤ} (φ : F ⟶ G) (ν : G ⟶ F) (hφν : φ ≫ ν = 0) (hνφ : ν ≫ φ = 0)
  [HasHomotopyCofiber φ]

/-- The mapping cone of `φ : F ⟶ G` as a mixed complex, for `ν : G ⟶ F` with `φ ≫ ν = 0` and
`ν ≫ φ = 0`: the operator `B` is `ν` from the summand `G` in degree `i` to the summand `F` in
degree `i + 1`. -/
-- The body is exposed so that the terms of the complex are those of the mapping cone.
@[expose, implicit_reducible, simps complex]
noncomputable def cofiber : MixedComplex C where
  complex := homotopyCofiber φ
  B i j := if hij : i + 1 = j then sndX φ i ≫ ν.f i ≫ inlX φ i j hij else 0
  shape_B i j h := dite_eq_right h
  B_B i j l := by split_ifs <;> simp
  d_B_add_B_d i := by
    have hi : (ComplexShape.down ℤ).Rel i (i - 1) := sub_add_cancel i 1
    have hi' : (ComplexShape.down ℤ).Rel (i + 1) i := rfl
    have h (i : ℤ) : φ.f i ≫ ν.f i = 0 := by simpa using congr($(hφν).f i)
    have h' (i : ℤ) : ν.f i ≫ φ.f i = 0 := by simpa using congr($(hνφ).f i)
    rw [dite_eq_left (sub_add_cancel i 1), dite_eq_left rfl]
    apply ext_from_X φ _ i hi
    · simp [d_sndX_assoc φ _ _ hi, reassoc_of% h]
    · simp [d_sndX_assoc φ _ _ hi, inlX_d φ _ _ _ hi' hi, reassoc_of% h']

/-- The operator `B` of `cofiber` projects to `G`, applies `ν` and includes `F`. -/
lemma cofiber_B {i j : ℤ} (hij : i + 1 = j) :
    (cofiber φ ν hφν hνφ).B i j = sndX φ i ≫ ν.f i ≫ inlX φ i j hij :=
  dite_eq_left hij

/-- On the summand `G` of the cone, `B` is `ν`. -/
@[reassoc (attr := simp)]
lemma inrX_cofiber_B {i j : ℤ} (hij : i + 1 = j) :
    inrX φ i ≫ (cofiber φ ν hφν hνφ).B i j = ν.f i ≫ inlX φ i j hij := by
  simp [cofiber_B φ ν hφν hνφ hij]

/-- On the summand `F` of the cone, `B` vanishes. -/
@[reassoc (attr := simp)]
lemma inlX_cofiber_B {i j : ℤ} (hij : i + 1 = j) (k : ℤ) :
    inlX φ i j hij ≫ (cofiber φ ν hφν hνφ).B j k = 0 := by
  by_cases hjk : j + 1 = k
  · simp [cofiber_B φ ν hφν hνφ hjk]
  · rw [(cofiber φ ν hφν hνφ).shape_B _ _ hjk, comp_zero]

end Cofiber

section CofiberMap

variable {F G F' G' F'' G'' : ChainComplex C ℤ} {φ : F ⟶ G} {ν : G ⟶ F} {φ' : F' ⟶ G'}
  {ν' : G' ⟶ F'} {φ'' : F'' ⟶ G''} {ν'' : G'' ⟶ F''} (hφν : φ ≫ ν = 0) (hνφ : ν ≫ φ = 0)
  (hφν' : φ' ≫ ν' = 0) (hνφ' : ν' ≫ φ' = 0) (hφν'' : φ'' ≫ ν'' = 0) (hνφ'' : ν'' ≫ φ'' = 0)
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ'] [HasHomotopyCofiber φ'']

/-- Maps `α : F ⟶ F'` and `β : G ⟶ G'` commuting with `φ` and with `ν` induce a map of the mixed
complexes `cofiber`. -/
noncomputable def cofiberMap (α : F ⟶ F') (β : G ⟶ G') (hφ : α ≫ φ' = φ ≫ β)
    (hν : β ≫ ν' = ν ≫ α) : cofiber φ ν hφν hνφ ⟶ cofiber φ' ν' hφν' hνφ' where
  hom := mapArrowHom φ φ' (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk α β hφ)
  comm_B i j := by
    by_cases hij : i + 1 = j
    · have h : β.f i ≫ ν'.f i = ν.f i ≫ α.f i := by simpa using congr($(hν).f i)
      simp [cofiber_B _ _ _ _ hij, reassoc_of% h]
    · rw [shape_B _ _ _ hij, shape_B _ _ _ hij, zero_comp, comp_zero]

/-- On the summand `G` of the cone, `cofiberMap` is `β`. -/
@[reassoc (attr := simp)]
lemma inrX_cofiberMap_hom_f (α : F ⟶ F') (β : G ⟶ G') (hφ : α ≫ φ' = φ ≫ β)
    (hν : β ≫ ν' = ν ≫ α) (i : ℤ) :
    inrX φ i ≫ (cofiberMap hφν hνφ hφν' hνφ' α β hφ hν).hom.f i = β.f i ≫ inrX φ' i :=
  inrX_mapArrowHom_f ..

/-- On the summand `F` of the cone, `cofiberMap` is `α`. -/
@[reassoc (attr := simp)]
lemma inlX_cofiberMap_hom_f (α : F ⟶ F') (β : G ⟶ G') (hφ : α ≫ φ' = φ ≫ β)
    (hν : β ≫ ν' = ν ≫ α) (i j : ℤ) (hij : i + 1 = j) :
    inlX φ i j hij ≫ (cofiberMap hφν hνφ hφν' hνφ' α β hφ hν).hom.f j =
      α.f i ≫ inlX φ' i j hij :=
  inlX_mapArrowHom_f ..

/-- Two maps out of the mixed complex `cofiber` agree if they agree on the two summands of the
cone. -/
lemma cofiber_hom_ext {M : MixedComplex C} {f g : cofiber φ ν hφν hνφ ⟶ M}
    (h₁ : ∀ i j (hij : i + 1 = j), inlX φ i j hij ≫ f.hom.f j = inlX φ i j hij ≫ g.hom.f j)
    (h₂ : ∀ i, inrX φ i ≫ f.hom.f i = inrX φ i ≫ g.hom.f i) : f = g := by
  ext i : 2
  exact ext_from_X φ (i - 1) i (sub_add_cancel i 1) (h₁ _ _ _) (h₂ i)

/-- `cofiberMap` of identities is the identity. -/
@[simp]
lemma cofiberMap_id :
    cofiberMap hφν hνφ hφν hνφ (𝟙 F) (𝟙 G) (by simp) (by simp) = 𝟙 _ :=
  cofiber_hom_ext _ _ (by simp) (by simp)

/-- `cofiberMap` is compatible with composition. -/
@[reassoc]
lemma cofiberMap_comp (α : F ⟶ F') (β : G ⟶ G') (hφ : α ≫ φ' = φ ≫ β) (hν : β ≫ ν' = ν ≫ α)
    (α' : F' ⟶ F'') (β' : G' ⟶ G'') (hφ' : α' ≫ φ'' = φ' ≫ β') (hν' : β' ≫ ν'' = ν' ≫ α') :
    cofiberMap hφν hνφ hφν'' hνφ'' (α ≫ α') (β ≫ β')
        (by rw [Category.assoc, hφ', reassoc_of% hφ])
        (by rw [Category.assoc, hν', reassoc_of% hν]) =
      cofiberMap hφν hνφ hφν' hνφ' α β hφ hν ≫ cofiberMap hφν' hνφ' hφν'' hνφ'' α' β' hφ' hν' :=
  cofiber_hom_ext _ _ (by simp) (by simp)

end CofiberMap

section QuasiIso

variable {C : Type u} [Category.{v} C] [Abelian C] {F G F' G' : ChainComplex C ℤ} {φ : F ⟶ G}
  {ν : G ⟶ F} {φ' : F' ⟶ G'} {ν' : G' ⟶ F'} (hφν : φ ≫ ν = 0) (hνφ : ν ≫ φ = 0)
  (hφν' : φ' ≫ ν' = 0) (hνφ' : ν' ≫ φ' = 0)

/-- The map of mixed complexes `cofiber` induced by quasi-isomorphisms `α` and `β` is a
quasi-isomorphism. -/
lemma quasiIso_cofiberMap (α : F ⟶ F') (β : G ⟶ G') (hφ : α ≫ φ' = φ ≫ β)
    (hν : β ≫ ν' = ν ≫ α) [QuasiIso α] [QuasiIso β] :
    quasiIso C (cofiberMap hφν hνφ hφν' hνφ' α β hφ hν) := by
  have : QuasiIso (Arrow.homMk (f := Arrow.mk φ) (g := Arrow.mk φ') α β hφ).left := by
    simpa only [Arrow.homMk_left]
  have : QuasiIso (Arrow.homMk (f := Arrow.mk φ) (g := Arrow.mk φ') α β hφ).right := by
    simpa only [Arrow.homMk_right]
  rw [mem_quasiIso_iff, cofiberMap]
  exact quasiIso_mapArrowHom φ φ' _ _

end QuasiIso

section Contraction

variable {F G : ChainComplex C ℤ} (φ : F ⟶ G) (ν : G ⟶ F) (hφν : φ ≫ ν = 0) (hνφ : ν ≫ φ = 0)
  (s : Homotopy (𝟙 F) 0)

/-- For `φ : F ⟶ G` and `ν : G ⟶ F` with `φ ≫ ν = 0` and `ν ≫ φ = 0`, a contraction `s` of `F`
makes `G` a mixed complex with `B = φ ∘ s ∘ ν`. -/
-- The body is exposed so that the underlying complex is `G`.
@[expose, implicit_reducible, simps]
def ofContraction : MixedComplex C where
  complex := G
  B i j := ν.f i ≫ s.hom i j ≫ φ.f j
  shape_B i j h := by rw [s.zero i j h, zero_comp, comp_zero]
  B_B i j l := by
    have h : φ.f j ≫ ν.f j = 0 := by simpa using congr($(hφν).f j)
    simp [reassoc_of% h]
  d_B_add_B_d i := by
    have hi : (ComplexShape.down ℤ).Rel i (i - 1) := sub_add_cancel i 1
    have hi' : (ComplexShape.down ℤ).Rel (i + 1) i := rfl
    have h : ν.f i ≫ φ.f i = 0 := by simpa using congr($(hνφ).f i)
    have hs := s.comm i
    rw [dNext_eq _ hi, prevD_eq _ hi', zero_f, add_zero] at hs
    calc
      _ = ν.f i ≫ (F.d i (i - 1) ≫ s.hom (i - 1) i + s.hom i (i + 1) ≫ F.d (i + 1) i) ≫ φ.f i := by
        simp
      _ = 0 := by rw [← hs, id_f, Category.id_comp, h]

/-- Maps `α : F ⟶ F'` and `β : G ⟶ G'` commuting with `φ`, with `ν` and with the contractions
induce the map `β` of the mixed complexes `ofContraction`. -/
def ofContractionMap {F' G' : ChainComplex C ℤ} {φ' : F' ⟶ G'} {ν' : G' ⟶ F'}
    (hφν' : φ' ≫ ν' = 0) (hνφ' : ν' ≫ φ' = 0) {s' : Homotopy (𝟙 F') 0} (α : F ⟶ F') (β : G ⟶ G')
    (hφ : α ≫ φ' = φ ≫ β) (hν : β ≫ ν' = ν ≫ α)
    (hs : ∀ i j, α.f i ≫ s'.hom i j = s.hom i j ≫ α.f j) :
    ofContraction φ ν hφν hνφ s ⟶ ofContraction φ' ν' hφν' hνφ' s' where
  hom := β
  comm_B i j := by
    have h : α.f j ≫ φ'.f j = φ.f j ≫ β.f j := by simpa using congr($(hφ).f j)
    have h' : β.f i ≫ ν'.f i = ν.f i ≫ α.f i := by simpa using congr($(hν).f i)
    simp [reassoc_of% h', reassoc_of% (hs i j), h]

/-- The chain map underlying `ofContractionMap` is `β`. -/
@[simp]
lemma ofContractionMap_hom {F' G' : ChainComplex C ℤ} {φ' : F' ⟶ G'} {ν' : G' ⟶ F'}
    (hφν' : φ' ≫ ν' = 0) (hνφ' : ν' ≫ φ' = 0) {s' : Homotopy (𝟙 F') 0} (α : F ⟶ F') (β : G ⟶ G')
    (hφ : α ≫ φ' = φ ≫ β) (hν : β ≫ ν' = ν ≫ α)
    (hs : ∀ i j, α.f i ≫ s'.hom i j = s.hom i j ≫ α.f j) :
    (ofContractionMap φ ν hφν hνφ s hφν' hνφ' α β hφ hν hs).hom = β :=
  (rfl)

@[simp]
lemma ofContractionMap_id :
    ofContractionMap φ ν hφν hνφ s hφν hνφ (𝟙 F) (𝟙 G) (by simp) (by simp) (by simp) = 𝟙 _ :=
  hom_ext (ofContractionMap_hom ..)

@[reassoc]
lemma ofContractionMap_comp {F' G' F'' G'' : ChainComplex C ℤ} {φ' : F' ⟶ G'} {ν' : G' ⟶ F'}
    {φ'' : F'' ⟶ G''} {ν'' : G'' ⟶ F''} (hφν' : φ' ≫ ν' = 0) (hνφ' : ν' ≫ φ' = 0)
    (hφν'' : φ'' ≫ ν'' = 0) (hνφ'' : ν'' ≫ φ'' = 0) {s' : Homotopy (𝟙 F') 0}
    {s'' : Homotopy (𝟙 F'') 0} (α : F ⟶ F') (β : G ⟶ G') (hφ : α ≫ φ' = φ ≫ β)
    (hν : β ≫ ν' = ν ≫ α) (hs : ∀ i j, α.f i ≫ s'.hom i j = s.hom i j ≫ α.f j)
    (α' : F' ⟶ F'') (β' : G' ⟶ G'') (hφ' : α' ≫ φ'' = φ' ≫ β') (hν' : β' ≫ ν'' = ν' ≫ α')
    (hs' : ∀ i j, α'.f i ≫ s''.hom i j = s'.hom i j ≫ α'.f j) :
    ofContractionMap φ ν hφν hνφ s hφν'' hνφ'' (α ≫ α') (β ≫ β')
        (by rw [Category.assoc, hφ', reassoc_of% hφ])
        (by rw [Category.assoc, hν', reassoc_of% hν])
        (fun i j ↦ by simp [hs', reassoc_of% hs i j]) =
      ofContractionMap φ ν hφν hνφ s hφν' hνφ' α β hφ hν hs ≫
        ofContractionMap φ' ν' hφν' hνφ' s' hφν'' hνφ'' α' β' hφ' hν' hs' :=
  hom_ext (by simp only [comp_hom, ofContractionMap_hom])

variable [HasHomotopyCofiber φ]

/-- The comparison from the cone of `φ` to `G`, `(x, y) ↦ y + φ (s x)`, as a map of mixed
complexes. -/
noncomputable def cofiberToOfContraction :
    cofiber φ ν hφν hνφ ⟶ ofContraction φ ν hφν hνφ s where
  hom := descOfContraction φ s
  comm_B i j := by
    by_cases hij : i + 1 = j
    · have hi : (ComplexShape.down ℤ).Rel i (i - 1) := sub_add_cancel i 1
      have h : φ.f i ≫ ν.f i = 0 := by simpa using congr($(hφν).f i)
      apply ext_from_X φ _ i hi
      · simp [cofiber_B _ _ _ _ hij, reassoc_of% h]
      · simp [cofiber_B _ _ _ _ hij]
    · rw [shape_B _ _ _ hij, shape_B _ _ _ hij, zero_comp, comp_zero]

/-- The chain map underlying `cofiberToOfContraction` is the retraction `descOfContraction`. -/
lemma cofiberToOfContraction_hom :
    (cofiberToOfContraction φ ν hφν hνφ s).hom = descOfContraction φ s :=
  (rfl)

/-- On the summand `G` of the cone, the comparison to `G` is the identity. -/
@[reassoc (attr := simp)]
lemma inrX_cofiberToOfContraction_hom_f (i : ℤ) :
    inrX φ i ≫ (cofiberToOfContraction φ ν hφν hνφ s).hom.f i = 𝟙 _ :=
  inrX_descOfContraction_f ..

/-- On the summand `F` of the cone, the comparison to `G` is the contraction followed by `φ`. -/
@[reassoc (attr := simp)]
lemma inlX_cofiberToOfContraction_hom_f (i j : ℤ) (hij : i + 1 = j) :
    inlX φ i j hij ≫ (cofiberToOfContraction φ ν hφν hνφ s).hom.f j = s.hom i j ≫ φ.f j :=
  inlX_descOfContraction_f ..

/-- The comparison from the cone of `φ` to `G` is a quasi-isomorphism of mixed complexes. -/
lemma quasiIso_cofiberToOfContraction [CategoryWithHomology C] :
    quasiIso C (cofiberToOfContraction φ ν hφν hνφ s) := by
  rw [mem_quasiIso_iff, cofiberToOfContraction_hom,
    ← homotopyEquivOfContraction_hom φ s fun j ↦ ⟨j + 1, rfl⟩]
  exact HomotopyEquiv.quasiIso_hom _

/-- The comparison from the cone to `G` is natural. -/
@[reassoc]
lemma cofiberMap_comp_cofiberToOfContraction {F' G' : ChainComplex C ℤ} {φ' : F' ⟶ G'}
    {ν' : G' ⟶ F'} (hφν' : φ' ≫ ν' = 0) (hνφ' : ν' ≫ φ' = 0) {s' : Homotopy (𝟙 F') 0}
    [HasHomotopyCofiber φ'] (α : F ⟶ F') (β : G ⟶ G') (hφ : α ≫ φ' = φ ≫ β)
    (hν : β ≫ ν' = ν ≫ α) (hs : ∀ i j, α.f i ≫ s'.hom i j = s.hom i j ≫ α.f j) :
    cofiberMap hφν hνφ hφν' hνφ' α β hφ hν ≫ cofiberToOfContraction φ' ν' hφν' hνφ' s' =
      cofiberToOfContraction φ ν hφν hνφ s ≫
        ofContractionMap φ ν hφν hνφ s hφν' hνφ' α β hφ hν hs := by
  refine cofiber_hom_ext _ _ (fun i j hij ↦ ?_) (fun i ↦ by simp)
  have h : α.f j ≫ φ'.f j = φ.f j ≫ β.f j := by simpa using congr($(hφ).f j)
  simp [reassoc_of% (hs i j), h]

end Contraction

end MixedComplex

end TauCeti

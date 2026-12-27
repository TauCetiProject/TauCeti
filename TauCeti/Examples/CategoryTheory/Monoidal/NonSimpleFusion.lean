/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Biproducts
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Braided
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction

/-!
# Fusion data on an object that is not simple

The extraction of F- and R-symbols assumes a split simple family. This file shows that the
conclusion fails without this hypothesis, also when each fusion space has a basis and the bases
satisfy the F-symbol equation.

In the category of finite `ℤ`-graded `ℚ`-vector spaces with the Koszul braiding, let
`S = ℚ[1] ⊕ ℚ[2]`, with basis vectors `e₁` and `e₂` in degrees `1` and `2`. The space
`S ⊗ S ⟶ S` has the single basis vector `φ` with `φ(e₁ ⊗ e₁) = e₂`, so on one label the fusion
multiplicity is `N = 1`.

* The composites of `φ` on `S ⊗ S ⊗ S` vanish, so the F-symbol equation holds with `F = 1`
  (`whiskerRight_basis_comp_basis`).
* As `e₁` is odd, `φ` is the negative of its composite with the braiding. So the R-matrix
  expressing `φ` in the braided basis is `-1` (`R_eq_neg_one_iff`), while the hexagon equations
  on one label require `1`: there are no R-symbols for `φ` (`not_exists_rSymbols`).
* `End S ≃ ℚ × ℚ` (`endAlgEquiv`), so `S` is not a split simple family
  (`not_isSplitSimpleFamily`). It has no normalized fusion basis either (`isEmpty_fusionBasis`):
  the F-symbol equation alone does not give the unit normalization.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.GradedObject.Monoidal (ιTensorObj)

namespace TauCeti.Examples.NonSimpleFusion

/-! ### The category and the object -/

/-- The sign `(-1) ^ (a * b)`, as a bicharacter on `ℤ` with values in the units of `ℚ`. -/
def koszulSign : AddChar (Additive (Multiplicative ℤ))
    (AddChar (Additive (Multiplicative ℤ)) ℚˣ) where
  toFun a :=
    { toFun b := (-1) ^ (a.toMul.toAdd * b.toMul.toAdd)
      map_zero_eq_one' := by simp
      map_add_eq_mul' b c := by simp [mul_add, zpow_add] }
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' a b := by ext; simp [add_mul, zpow_add]

@[simp]
theorem koszulSign_apply (a b : Additive (Multiplicative ℤ)) :
    koszulSign a b = (-1) ^ (a.toMul.toAdd * b.toMul.toAdd) := (rfl)

/-- The abelian `3`-cocycle on `ℤ` with trivial associator and the Koszul sign. -/
abbrev koszul : GradedObject.AbelianCocycle (Additive (Multiplicative ℤ)) ℚ :=
  .ofBicharacter koszulSign

/-- The category of finite `ℤ`-graded `ℚ`-vector spaces. -/
abbrev V := VecTwisted ℚ (Multiplicative ℤ) koszul.toTwistingCocycle

/-- The Koszul braiding of graded vector spaces. -/
@[instance_reducible]
local instance braidedV : BraidedCategory V := VecTwisted.braidedCategory koszul

local instance : HasBinaryBiproducts V := hasBinaryBiproducts_of_finite_biproducts V

/-- The degree `1`. -/
abbrev g : Multiplicative ℤ := .ofAdd 1

/-- The line in degree `n`. -/
abbrev line (n : Multiplicative ℤ) : V := VecTwisted.delta n

/-- The object `S = ℚ[1] ⊕ ℚ[2]`. -/
abbrev S : V := line g ⊞ line (g * g)

/-- The morphism `φ : S ⊗ S ⟶ S` with `φ(e₁ ⊗ e₁) = e₂`, vanishing on the other products of basis
vectors: the projection to `ℚ[1] ⊗ ℚ[1]`, followed by multiplication to `ℚ[2]`. -/
def φ : S ⊗ S ⟶ S :=
  ((biprod.fst : S ⟶ line g) ⊗ₘ (biprod.fst : S ⟶ line g)) ≫
    (VecTwisted.deltaTensorIso g g).hom ≫ biprod.inr

/-! ### The endomorphisms of `S` -/

private theorem eq_zero_of_smul_id {n : Multiplicative ℤ} {r : ℚ} (h : r • 𝟙 (line n) = 0) :
    r = 0 :=
  (VecTwisted.bijective_algebraMap_delta n).1 <| End.ext <| by
    rw [End.algebraMap_asHom, End.algebraMap_asHom, zero_smul]
    exact h

private theorem exists_smul_id_eq {n : Multiplicative ℤ} (f : line n ⟶ line n) :
    ∃ r : ℚ, r • 𝟙 (line n) = f :=
  End.exists_smul_id_eq_of_surjective (VecTwisted.bijective_algebraMap_delta n).2 f

/-- Two endomorphisms of `S` agree if their four components agree. -/
private theorem end_ext {f f' : S ⟶ S}
    (h₁₁ : biprod.inl ≫ f ≫ biprod.fst = biprod.inl ≫ f' ≫ biprod.fst)
    (h₁₂ : biprod.inl ≫ f ≫ biprod.snd = biprod.inl ≫ f' ≫ biprod.snd)
    (h₂₁ : biprod.inr ≫ f ≫ biprod.fst = biprod.inr ≫ f' ≫ biprod.fst)
    (h₂₂ : biprod.inr ≫ f ≫ biprod.snd = biprod.inr ≫ f' ≫ biprod.snd) : f = f' :=
  biprod.hom_ext' _ _
    (biprod.hom_ext _ _ (by simpa only [Category.assoc] using h₁₁)
      (by simpa only [Category.assoc] using h₁₂))
    (biprod.hom_ext _ _ (by simpa only [Category.assoc] using h₂₁)
      (by simpa only [Category.assoc] using h₂₂))

/-- The endomorphism of `S` acting by `x.1` on `ℚ[1]` and by `x.2` on `ℚ[2]`. -/
private def diag (x : ℚ × ℚ) : S ⟶ S := biprod.map (x.1 • 𝟙 (line g)) (x.2 • 𝟙 (line (g * g)))

private theorem diag_injective {x : ℚ × ℚ} (h : diag x = 0) : x = 0 := by
  refine Prod.ext (eq_zero_of_smul_id (n := g) ?_) (eq_zero_of_smul_id (n := g * g) ?_)
  · simpa [diag] using congrArg (fun f ↦ biprod.inl ≫ f ≫ biprod.fst) h
  · simpa [diag] using congrArg (fun f ↦ biprod.inr ≫ f ≫ biprod.snd) h

private theorem diag_surjective (f : S ⟶ S) : ∃ x, diag x = f := by
  obtain ⟨a, ha⟩ := exists_smul_id_eq (biprod.inl ≫ f ≫ biprod.fst)
  obtain ⟨b, hb⟩ := exists_smul_id_eq (biprod.inr ≫ f ≫ biprod.snd)
  have h₁ : biprod.inl ≫ f ≫ biprod.snd = 0 := VecTwisted.delta_hom_eq_zero (by decide) _
  have h₂ : biprod.inr ≫ f ≫ biprod.fst = 0 := VecTwisted.delta_hom_eq_zero (by decide) _
  refine ⟨(a, b), ?_⟩
  refine end_ext ?_ ?_ ?_ ?_
  · simp [diag, ha]
  · simp [diag, h₁]
  · simp [diag, h₂]
  · simp [diag, hb]

/-- The endomorphism algebra of `S = ℚ[1] ⊕ ℚ[2]` is `ℚ × ℚ`, acting diagonally. -/
def endAlgEquiv : (ℚ × ℚ) ≃ₐ[ℚ] End S :=
  .ofBijective
    (.ofLinearMap
      { toFun x := End.of (diag x)
        map_add' x y := End.ext <| by
          change diag (x + y) = diag x + diag y
          refine end_ext ?_ ?_ ?_ ?_ <;> simp [diag, add_smul]
        map_smul' r x := End.ext <| by
          change diag (r • x) = r • diag x
          refine end_ext ?_ ?_ ?_ ?_ <;> simp [diag, mul_smul] }
      (End.ext <| by
        change diag 1 = 𝟙 S
        refine end_ext ?_ ?_ ?_ ?_ <;> simp [diag])
      fun x y ↦ End.ext <| by
        change diag (x * y) = diag y ≫ diag x
        refine end_ext ?_ ?_ ?_ ?_ <;> simp [diag, smul_smul])
    ⟨(injective_iff_map_eq_zero _).mpr fun _ h ↦ diag_injective (congrArg End.asHom h),
      fun f ↦ (diag_surjective f.asHom).imp fun _ h ↦ End.ext h⟩

/-- `End S` is larger than `ℚ`. -/
theorem not_surjective_algebraMap : ¬ Function.Surjective (algebraMap ℚ (End S)) := by
  intro h
  obtain ⟨r, hr⟩ := h (endAlgEquiv (1, 0))
  rw [← endAlgEquiv.commutes r] at hr
  have h' := endAlgEquiv.injective hr
  have h₁ : r = 1 := congrArg Prod.fst h'
  have h₂ : r = 0 := congrArg Prod.snd h'
  exact one_ne_zero (h₁.symm.trans h₂)

/-- The object `S = ℚ[1] ⊕ ℚ[2]` is not a split simple family with one member. -/
theorem not_isSplitSimpleFamily : ¬ IsSplitSimpleFamily ℚ fun _ : Unit ↦ S := fun h ↦
  not_surjective_algebraMap (h.bijective_algebraMap ()).2

/-- The object `S = ℚ[1] ⊕ ℚ[2]` has no normalized fusion basis, for any fusion rules. -/
theorem isEmpty_fusionBasis (N : FusionRules Unit) : IsEmpty (FusionBasis ℚ (fun _ : Unit ↦ S) N) :=
  ⟨fun ψ ↦ not_surjective_algebraMap (ψ.bijective_algebraMap ()).2⟩

/-! ### The fusion space and the F-symbol equation -/

private theorem hom_tensor_line_eq {a b n : Multiplicative ℤ} (h : a * b ≠ n)
    (f f' : line a ⊗ line b ⟶ line n) : f = f' :=
  (cancel_epi (VecTwisted.deltaTensorIso a b).inv).mp <|
    (VecTwisted.delta_hom_eq_zero h _).trans (VecTwisted.delta_hom_eq_zero h _).symm

private theorem tensor_hom_ext {Y : V} {f f' : S ⊗ S ⟶ Y}
    (h₁₁ : ((biprod.inl : line g ⟶ S) ⊗ₘ (biprod.inl : line g ⟶ S)) ≫ f =
      (biprod.inl ⊗ₘ biprod.inl) ≫ f')
    (h₁₂ : ((biprod.inl : line g ⟶ S) ⊗ₘ (biprod.inr : line (g * g) ⟶ S)) ≫ f =
      (biprod.inl ⊗ₘ biprod.inr) ≫ f')
    (h₂₁ : ((biprod.inr : line (g * g) ⟶ S) ⊗ₘ (biprod.inl : line g ⟶ S)) ≫ f =
      (biprod.inr ⊗ₘ biprod.inl) ≫ f')
    (h₂₂ : ((biprod.inr : line (g * g) ⟶ S) ⊗ₘ (biprod.inr : line (g * g) ⟶ S)) ≫ f =
      (biprod.inr ⊗ₘ biprod.inr) ≫ f') : f = f' := by
  have hid : 𝟙 (S ⊗ S) =
      ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : S ⟶ S) ⊗ₘ
        (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : S ⟶ S)) := by
    rw [biprod.total, id_tensorHom_id]
  rw [← Category.id_comp f, ← Category.id_comp f', hid]
  simp only [MonoidalPreadditive.tensor_add, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
    ← tensorHom_comp_tensorHom, Category.assoc, h₁₁, h₁₂, h₂₁, h₂₂]

private theorem inl_tensor_inl_comp_φ_comp_snd :
    ((biprod.inl : line g ⟶ S) ⊗ₘ (biprod.inl : line g ⟶ S)) ≫ φ ≫ biprod.snd =
      (VecTwisted.deltaTensorIso g g).hom := by
  rw [φ, Category.assoc, Category.assoc, biprod.inr_snd, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, biprod.inl_fst, id_tensorHom_id, Category.id_comp]

private theorem eq_zero_of_smul_φ {r : ℚ} (h : r • φ = 0) : r = 0 := by
  refine eq_zero_of_smul_id (n := g * g) ?_
  have h' : r • (VecTwisted.deltaTensorIso (c := koszul.toTwistingCocycle) g g).hom = 0 := by
    rw [← inl_tensor_inl_comp_φ_comp_snd, ← Linear.comp_smul, ← Linear.smul_comp, h, zero_comp,
      comp_zero]
  rw [← (VecTwisted.deltaTensorIso (c := koszul.toTwistingCocycle) g g).inv_hom_id,
    ← Linear.comp_smul, h', comp_zero]

private theorem exists_smul_φ_eq (f : S ⊗ S ⟶ S) : ∃ r : ℚ, r • φ = f := by
  obtain ⟨r, hr⟩ := exists_smul_id_eq ((VecTwisted.deltaTensorIso g g).inv ≫
    ((biprod.inl : line g ⟶ S) ⊗ₘ (biprod.inl : line g ⟶ S)) ≫ f ≫ biprod.snd)
  have h : ((biprod.inl : line g ⟶ S) ⊗ₘ (biprod.inl : line g ⟶ S)) ≫ f ≫ biprod.snd =
      r • (VecTwisted.deltaTensorIso g g).hom := by
    rw [← cancel_epi (VecTwisted.deltaTensorIso g g).inv, ← hr, Linear.comp_smul, Iso.inv_hom_id]
  -- All other components are morphisms between lines of different degrees.
  refine ⟨r, tensor_hom_ext ?_ ?_ ?_ ?_⟩ <;> refine biprod.hom_ext _ _ ?_ ?_
  · exact hom_tensor_line_eq (by decide) _ _
  · rw [Category.assoc, Category.assoc, h, Linear.smul_comp, Linear.comp_smul,
      inl_tensor_inl_comp_φ_comp_snd]
  all_goals exact hom_tensor_line_eq (by decide) _ _

/-- The fusion rules with one label and multiplicity `1`. -/
abbrev N : FusionRules Unit := .ofMul Unit

/-- The basis of the fusion space `S ⊗ S ⟶ S` with the single vector `φ`. -/
def basis (a b c : Unit) : Module.Basis (Fin (N.N a b c)) ℚ (S ⊗ S ⟶ S) :=
  .mk (v := fun _ ↦ φ)
    (Fintype.linearIndependent_iff.mpr fun r hr i ↦ by
      rw [Fintype.sum_subsingleton _ i] at hr
      exact eq_zero_of_smul_φ hr)
    fun f _ ↦ by
      obtain ⟨r, rfl⟩ := exists_smul_φ_eq f
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)

@[simp]
theorem basis_apply (a b c : Unit) (i : Fin (N.N a b c)) : basis a b c i = φ :=
  Module.Basis.mk_apply _ _ i

private theorem φ_comp_fst : φ ≫ biprod.fst = 0 := by
  simp [φ]

/-- The composite `(φ ⊗ S) ≫ φ` vanishes: `φ` takes values in degree `2`, where it vanishes. -/
theorem φ_whiskerRight_comp_φ : φ ▷ S ≫ φ = 0 := by
  conv_lhs => rw [← tensorHom_id]; rhs; rw [φ]
  rw [tensorHom_comp_tensorHom_assoc, φ_comp_fst, MonoidalPreadditive.zero_tensor, zero_comp]

/-- The composite `(S ⊗ φ) ≫ φ` vanishes: `φ` takes values in degree `2`, where it vanishes. -/
theorem whiskerLeft_φ_comp_φ : S ◁ φ ≫ φ = 0 := by
  conv_lhs => rw [← id_tensorHom]; rhs; rw [φ]
  rw [tensorHom_comp_tensorHom_assoc, φ_comp_fst, MonoidalPreadditive.tensor_zero, zero_comp]

/-- **The F-symbol equation holds for `φ` with `F = 1`**: both sides vanish. -/
theorem whiskerRight_basis_comp_basis (a b c d e : Unit) (i : Fin (N.N a b e))
    (j : Fin (N.N e c d)) :
    basis a b e i ▷ S ≫ basis e c d j =
      ∑ y : N.Right a b c d, (FSymbols.ofMul ℚ Unit).F a b c d ⟨e, i, j⟩ y •
        ((α_ S S S).hom ≫ S ◁ basis b c y.1 y.2.1 ≫ basis a y.1 d y.2.2) := by
  simp only [basis_apply, φ_whiskerRight_comp_φ, whiskerLeft_φ_comp_φ, comp_zero, smul_zero,
    Finset.sum_const_zero]

/-! ### The R-matrix -/

private theorem koszul_c : (koszul.c (.ofMul g) (.ofMul g) : ℚ) = -1 := by
  simp

/-- The braiding of two odd lines is `-1`. -/
private theorem braiding_comp_deltaTensorIso :
    (β_ (line g) (line g)).hom ≫ (VecTwisted.deltaTensorIso g g).hom =
      (-1 : ℚ) • (VecTwisted.deltaTensorIso g g).hom := by
  have hβ : (β_ (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)).hom ≫ (λ_ (ModuleCat.of ℚ ℚ)).hom =
      (λ_ (ModuleCat.of ℚ ℚ)).hom :=
    -- The module `ℚ` is by definition the tensor unit.
    (braiding_leftUnitor (𝟙_ (ModuleCat ℚ))).trans unitors_equal.symm
  refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun n ↦ ?_)
  by_cases hn : n = Additive.ofMul g + Additive.ofMul g
  · subst hn
    have : IsIso (ιTensorObj (line g).obj (line g).obj (.ofMul g) (.ofMul g)
        (Additive.ofMul g + Additive.ofMul g) rfl) := VecTwisted.isIso_ιTensorObj_delta g g
    rw [← cancel_epi (ιTensorObj (line g).obj (line g).obj (.ofMul g) (.ofMul g)
      (Additive.ofMul g + Additive.ofMul g) rfl)]
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.smul_hom,
      TwistedGradedObject.comp_apply, TwistedGradedObject.smul_apply, Linear.comp_smul,
      VecTwisted.ι_deltaTensorIso_hom_hom, ← Category.assoc, VecTwisted.ι_braiding_hom_hom,
      Linear.smul_comp, Category.assoc, VecTwisted.ι_deltaTensorIso_hom_hom, koszul_c,
      ← BraidedCategory.braiding_naturality_assoc, reassoc_of% hβ]
  · exact (VecTwisted.isZero_delta_obj_of_ne _ hn).eq_of_tgt _ _

/-- As `e₁` is odd, the braiding acts on `φ` by `-1`. -/
theorem braiding_comp_φ : (β_ S S).hom ≫ φ = -φ := by
  rw [φ, ← BraidedCategory.braiding_naturality_assoc, reassoc_of% braiding_comp_deltaTensorIso,
    Linear.smul_comp, Linear.comp_smul, neg_one_smul]

/-- **Extraction forces `R = -1`**: a matrix `M` expresses the fusion basis in the braided one
exactly when its entries are `-1`. -/
theorem R_eq_neg_one_iff (a b c : Unit) (M : Matrix (Fin (N.N a b c)) (Fin (N.N b a c)) ℚ) :
    (∀ i, basis a b c i = ∑ j, M i j • ((β_ S S).hom ≫ basis b a c j)) ↔ ∀ i j, M i j = -1 := by
  have h (i : Fin (N.N a b c)) (j : Fin (N.N b a c)) :
      ∑ j, M i j • ((β_ S S).hom ≫ basis b a c j) = (-M i j) • φ := by
    rw [Fintype.sum_subsingleton _ j, basis_apply, braiding_comp_φ, smul_neg, neg_smul]
  refine ⟨fun hM i j ↦ ?_, fun hM i ↦ ?_⟩
  · have hi := hM i
    rw [h i j, basis_apply] at hi
    have h₀ : (1 + M i j) • φ = 0 := by
      rw [add_smul, one_smul]
      nth_rw 1 [hi]
      rw [neg_smul, neg_add_cancel]
    linarith [eq_zero_of_smul_φ h₀]
  · rw [h i ⟨0, by simp⟩, hM, neg_neg, one_smul, basis_apply]

/-- **The hexagon equations fail**: no R-symbols, for any F-symbols, express the fusion basis `φ`
in the braided one. The hexagon equations on one label force `R = 1`, and `φ` forces `R = -1`. -/
theorem not_exists_rSymbols (P : FSymbols ℚ N) :
    ¬ ∃ Q : RSymbols P, ∀ a b c i,
      basis a b c i = ∑ j, Q.R a b c i j • ((β_ S S).hom ≫ basis b a c j) := by
  rintro ⟨Q, hQ⟩
  have h := (R_eq_neg_one_iff () () () _).mp (hQ () () ()) ⟨0, by simp⟩ ⟨0, by simp⟩
  rw [Q.R_apply_of_subsingleton] at h
  norm_num at h

end TauCeti.Examples.NonSimpleFusion

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.BalancedHom.Basic
public import TauCeti.CategoryTheory.Preadditive.BiproductEnd
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Tensoring a finite projective module with an object

Let `R` act on an object `X` of a preadditive category through `ρ : R →+* End X`, and let `M` be a
finite projective right `R`-module. Choose vectors `v i` and linear forms `f i` with
`x = ∑ i, v i · f i x` for all `x`; equivalently, `x ↦ (f i x)` embeds `M` in `Rⁿ` with the
retraction `(r i) ↦ ∑ i, v i · r i`. The corresponding projector on `Rⁿ` is the matrix
`(f i (v j))`. If the endomorphism of `Xⁿ` with this matrix splits through an object `P`, then `P`
is the tensor product `M ⊗_R X`.

Whether a balanced map out of `M` is universal is then an equational condition
(`CategoryTheory.Preadditive.BalancedHom.isUniversal_iff_exists_sum_eq_id`), so it is preserved by
every additive functor.

## Main definitions

* `TauCeti.BimoduleRightDual.projector`: the matrix `(f i (v j))` of a splitting.
* `CategoryTheory.Preadditive.BalancedHom.ofSplitting`: the balanced map from `M` to `X ⟶ P`, for a
  splitting `P` of the projector on `Xⁿ`.

## Main results

* `CategoryTheory.Preadditive.BalancedHom.isUniversal_ofSplitting`: this balanced map is universal.
* `CategoryTheory.Preadditive.BalancedHom.IsUniversal.functorMap`: additive functors preserve
  universal balanced maps out of finite projective modules.
* `CategoryTheory.Preadditive.BalancedHom.isUniversal_ofLinearForm_id` and
  `CategoryTheory.Preadditive.BalancedHom.isUniversal_pi`: the cases `M = R`, with tensor product
  `X`, and `M = Rⁿ`, with tensor product `Xⁿ`.
* `CategoryTheory.Preadditive.BalancedHom.isUniversal_ofLinearForm_postcomp`: the case of the
  right ideal `e R` of an idempotent `e`, with tensor product the splitting of `ρ e`.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2 and its proof.
* C.-L. Chai, B. Conrad and F. Oort, *Complex multiplication and lifting problems*, §1.7.4.
-/

public section

open CategoryTheory Limits MulOpposite TauCeti

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {ι : Type*} [Fintype ι]

namespace TauCeti.BimoduleRightDual

/-- The matrix `(f i (v j))` of a family of vectors `v` and linear forms `f` of a right module. If
`x = ∑ i, v i · f i x` for all `x`, it is the projector of `Rⁿ` onto the image of the module. -/
def projector (v : ι → M) (f : ι → BimoduleRightDual R M) : Matrix ι ι R :=
  .of fun i j ↦ f i (v j)

omit [Fintype ι] in
@[simp]
theorem projector_apply (v : ι → M) (f : ι → BimoduleRightDual R M) (i j : ι) :
    projector v f i j = f i (v j) :=
  (rfl)

/-- The projector fixes the coordinates of the vectors of the module. -/
theorem sum_projector_mul {v : ι → M} {f : ι → BimoduleRightDual R M}
    (h : ∀ x, ∑ i, op (f i x) • v i = x) (i : ι) (x : M) :
    ∑ j, projector v f i j * f j x = f i x := by
  simpa using congrArg (f i) (h x)

/-- The matrix of a splitting of a finite projective module is idempotent. -/
theorem isIdempotentElem_projector {v : ι → M} {f : ι → BimoduleRightDual R M}
    (h : ∀ x, ∑ i, op (f i x) • v i = x) : IsIdempotentElem (projector v f) :=
  Matrix.ext fun i k ↦ sum_projector_mul h i (v k)

end TauCeti.BimoduleRightDual

namespace CategoryTheory.Preadditive.BalancedHom

open BimoduleRightDual

variable {D : Type*} [Category* D] [Preadditive D] {X B : D} {ρ : R →+* End X}
  {v : ι → M} {f : ι → BimoduleRightDual R M}

/-- A balanced map `β` out of a finite projective module is universal if there are morphisms `σ i`
from its target to `X` with `β m ≫ σ i = ρ (f i m)` and `∑ i, σ i ≫ β (v i) = 𝟙`. -/
theorem isUniversal_of_sum_eq_id (h : ∀ x, ∑ i, op (f i x) • v i = x) {β : BalancedHom ρ M B}
    (σ : ι → (B ⟶ X)) (hσ : ∀ i m, β.val m ≫ σ i = (ρ (f i m)).asHom)
    (hid : ∑ i, σ i ≫ β.val (v i) = 𝟙 B) : β.IsUniversal where
  bijective_postcomp Y := by
    refine ⟨fun g g' hg ↦ ?_, fun γ ↦ ⟨∑ i, σ i ≫ γ.val (v i), ?_⟩⟩
    · rw [← Category.id_comp g, ← Category.id_comp g', ← hid]
      simp [Preadditive.sum_comp, comp_eq_comp_of_postcomp_eq hg]
    · ext m
      simp only [postcomp_apply_val_apply, Preadditive.comp_sum, reassoc_of% hσ, ← apply_op_smul,
        ← map_sum, h]

/-- For a universal balanced map, the morphisms induced by the linear forms of a splitting
reconstruct the identity. -/
theorem IsUniversal.sum_desc_ofLinearForm_comp {β : BalancedHom ρ M B} (hβ : β.IsUniversal)
    (h : ∀ x, ∑ i, op (f i x) • v i = x) :
    ∑ i, hβ.desc (ofLinearForm ρ (f i)) ≫ β.val (v i) = 𝟙 B :=
  hβ.hom_ext fun m ↦ by
    simp only [Preadditive.comp_sum, hβ.fac_assoc, ofLinearForm_val_apply, ← apply_op_smul,
      ← map_sum, h, Category.comp_id]

/-- **Universality is an equational condition for finite projective modules.** -/
theorem isUniversal_iff_exists_sum_eq_id (h : ∀ x, ∑ i, op (f i x) • v i = x)
    {β : BalancedHom ρ M B} :
    β.IsUniversal ↔ ∃ σ : ι → (B ⟶ X), (∀ i m, β.val m ≫ σ i = (ρ (f i m)).asHom) ∧
      ∑ i, σ i ≫ β.val (v i) = 𝟙 B :=
  ⟨fun hβ ↦ ⟨fun i ↦ hβ.desc (ofLinearForm ρ (f i)), fun i m ↦ by simp,
    hβ.sum_desc_ofLinearForm_comp h⟩, fun ⟨σ, hσ, hid⟩ ↦ isUniversal_of_sum_eq_id h σ hσ hid⟩

/-- **Tensoring with a finite projective module commutes with additive functors**: the image of a
universal balanced map under an additive functor is universal for the induced action. -/
theorem IsUniversal.functorMap [Module.Finite Rᵐᵒᵖ M] [Module.Projective Rᵐᵒᵖ M]
    {β : BalancedHom ρ M B} (hβ : β.IsUniversal) {E : Type*} [Category* E] [Preadditive E]
    (F : D ⥤ E) [F.Additive] {τ : R →+* End (F.obj X)}
    (hτ : ∀ r, (τ r).asHom = F.map (ρ r).asHom) : (functorMap F hτ β).IsUniversal := by
  obtain ⟨n, v, f, h⟩ := exists_sum_op_dual_smul_eq (S := R) (V := M)
  refine isUniversal_of_sum_eq_id h (fun i ↦ F.map (hβ.desc (ofLinearForm ρ (f i))))
    (fun i m ↦ by simp [← F.map_comp, hτ]) ?_
  simp only [functorMap_apply_val_apply, ← F.map_comp, ← F.map_sum,
    hβ.sum_desc_ofLinearForm_comp h, F.map_id]

/-! ### Construction from a splitting -/

section Splitting

variable {b : Bicone fun _ : ι ↦ X} {P : D}

variable (ρ) in
/-- For linear forms `f i` on `M`, a power `Xⁿ` with inclusions `b.ι i` and a morphism
`r : Xⁿ ⟶ P`, the balanced map `m ↦ (∑ i, ρ (f i m) ≫ b.ι i) ≫ r` from `M` to `X ⟶ P`: a vector
`m` sends a generalised element `x` of `X` to the image in `P` of the tuple `(f i m) x`. -/
def ofSplitting (f : ι → BimoduleRightDual R M) (b : Bicone fun _ : ι ↦ X) (r : b.pt ⟶ P) :
    BalancedHom ρ M P :=
  ∑ i, (ofLinearForm ρ (f i)).postcomp P (b.ι i ≫ r)

theorem ofSplitting_val_apply (f : ι → BimoduleRightDual R M) (r : b.pt ⟶ P) (m : M) :
    (ofSplitting ρ f b r).val m = (∑ i, (ρ (f i m)).asHom ≫ b.ι i) ≫ r := by
  simp [ofSplitting, Preadditive.sum_comp]

/-- The components of the balanced map to `Xⁿ` given by linear forms `f i` are the maps
`m ↦ ρ (f i m)`. -/
theorem ofSplitting_id_val_apply_comp_π (f : ι → BimoduleRightDual R M) (m : M) (i : ι) :
    (ofSplitting ρ f b (𝟙 b.pt)).val m ≫ b.π i = (ρ (f i m)).asHom := by
  classical
  rw [ofSplitting_val_apply]
  simp [Preadditive.sum_comp, b.ι_π, comp_ite]

/-- **The splitting of the projector on `Xⁿ` is the tensor product `M ⊗_R X`.** Let
`x = ∑ i, v i · f i x` on `M`, and let the endomorphism of `Xⁿ` with matrix `ρ (f i (v j))` be split
by `s : P ⟶ Xⁿ` and `r : Xⁿ ⟶ P`. Then the balanced map `ofSplitting ρ f b r` is universal. -/
theorem isUniversal_ofSplitting (h : ∀ x, ∑ i, op (f i x) • v i = x) (hb : b.IsBilimit)
    {s : P ⟶ b.pt} {r : b.pt ⟶ P} (hsr : s ≫ r = 𝟙 P)
    (hrs : r ≫ s = (hb.endRingEquivMatrix.symm ((projector v f).map ρ)).asHom) :
    (ofSplitting ρ f b r).IsUniversal := by
  refine isUniversal_of_sum_eq_id h (fun i ↦ s ≫ b.π i) (fun i m ↦ ?_) ?_
  · classical
    rw [ofSplitting_val_apply, Category.assoc, reassoc_of% hrs,
      hb.endRingEquivMatrix_symm_apply_asHom_π, ← sum_projector_mul h i m, map_sum, End.sum_asHom]
    simp [Preadditive.sum_comp, Preadditive.comp_sum, b.ι_π_assoc, ite_comp, comp_ite]
  · have hs : ∑ i, b.π i ≫ ∑ j, (ρ (f j (v i))).asHom ≫ b.ι j =
        (hb.endRingEquivMatrix.symm ((projector v f).map ρ)).asHom := by
      rw [Bicone.IsBilimit.endRingEquivMatrix_symm_apply_asHom, Finset.sum_comm]
      simp [Preadditive.comp_sum]
    simp only [ofSplitting_val_apply, Category.assoc, ← Preadditive.comp_sum]
    rw [← hsr]
    simp only [← Category.assoc, ← Preadditive.sum_comp, hs, ← hrs]
    rw [Category.assoc, hsr, Category.comp_id]

end Splitting

/-! ### Regular, free and principal modules -/

/-- **`R ⊗_R X = X`**: the balanced map `r ↦ ρ r` is universal. -/
theorem isUniversal_ofLinearForm_id : (ofLinearForm ρ (.id : R →ₗ[Rᵐᵒᵖ] R)).IsUniversal :=
  isUniversal_of_sum_eq_id (ι := Unit) (v := fun _ ↦ 1) (f := fun _ ↦ .id) (by simp)
    (fun _ ↦ 𝟙 X) (by simp) (by simp)

/-- **`Rⁿ ⊗_R X = Xⁿ`**: the balanced map `m ↦ ∑ i, ρ (m i) ≫ b.ι i` is universal. -/
theorem isUniversal_pi {b : Bicone fun _ : ι ↦ X} (hb : b.IsBilimit) :
    (ofSplitting ρ (fun i ↦ (.proj i : (ι → R) →ₗ[Rᵐᵒᵖ] R)) b (𝟙 b.pt)).IsUniversal := by
  classical
  have h (x : ι → R) : ∑ i, op (x i) • (Pi.single i 1 : ι → R) = x := by
    simp_rw [← Pi.single_smul, op_smul_eq_mul, one_mul]
    exact Finset.univ_sum_single x
  refine isUniversal_ofSplitting (v := fun i ↦ Pi.single i 1) h hb (Category.id_comp _) ?_
  have : projector (fun i ↦ (Pi.single i 1 : ι → R)) (fun i ↦ .proj i) = 1 := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply]
  rw [this, Matrix.map_one ρ (map_zero ρ) (map_one ρ), map_one, End.one_asHom, Category.comp_id]

/-- **`e R ⊗_R X` is the splitting of `ρ e`** for an idempotent `e`. Let the module `M` be generated
by `v` with a linear form `f` such that `x = v · f x`, which embeds `M` in `R` as the right ideal of
the idempotent `f v`. If `ρ (f v)` is split by `s : P ⟶ X` and `r : X ⟶ P`, then the balanced map
`m ↦ ρ (f m) ≫ r` is universal. -/
theorem isUniversal_ofLinearForm_postcomp {v : M} {f : BimoduleRightDual R M}
    (h : ∀ x, op (f x) • v = x) {P : D} {s : P ⟶ X} {r : X ⟶ P} (hsr : s ≫ r = 𝟙 P)
    (hrs : r ≫ s = (ρ (f v)).asHom) : ((ofLinearForm ρ f).postcomp P r).IsUniversal := by
  refine isUniversal_of_sum_eq_id (ι := Unit) (v := fun _ ↦ v) (f := fun _ ↦ f) (by simpa using h)
    (fun _ ↦ s) (fun _ m ↦ ?_) ?_
  · have : f v * f m = f m := by simpa using congrArg f (h m)
    simp [hrs, ← End.mul_asHom, ← map_mul, this]
  · simp [← hrs, hsr]

end CategoryTheory.Preadditive.BalancedHom

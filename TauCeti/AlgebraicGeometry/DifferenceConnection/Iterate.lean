/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Composition and iteration of relative difference connections

Let `X` be a scheme with endomorphisms `σ₁, σ₂ : X ⟶ X` and ideal sheaves `I₁, I₂` defining
closed subschemes of poles. Composing a connection `A₁ : E|_{U₁} ≅ (σ₁^* E)|_{U₁}` with the
pullback of `A₂ : E|_{U₂} ≅ (σ₂^* E)|_{U₂}` along `σ₁` yields a connection for the composite
shift `σ₁ ≫ σ₂` on the complement of `V(I₁ * I₂.comap σ₁)`, which corresponds to the divisor
`D₁ + σ₁^* D₂`.

This file defines:
* `iterIdeal σ I n`, the finite product `∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom`
  representing `D + σ^* D + ⋯ + (σ^{n-1})^* D`, with its support, monotonicity, pullback,
  effective-Cartier, and invariant-open properties;
* `idIso` and `ofId`, the canonical identity connection on `(X, 𝟙 X, I)` attached to any finite
  locally free sheaf;
* `compIso` and `compSelf`, composing two shift isomorphisms over `I₁ * I₂.comap σ₁`, and the
  right-unit compatibility `compIso_idIso_right`;
* `iterateIso`, `iterate`, and `iterateOfInvariant`, the `n`-fold iterated shift connection on
  `(X, σⁿ, iterIdeal σ I n)` and its restriction to an invariant pole complement.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf
open Scheme.IdealSheafData (compl_support_mul compl_support_comap)

universe u

noncomputable section

/-! ### Powers of an endomorphism and iterated pullback divisors -/

section EndPowers

variable {X X' : Scheme.{u}}

private lemma pow_zero_asHom (σ : X ⟶ X) : ((End.of σ) ^ 0).asHom = 𝟙 X := by
  simp

private lemma pow_succ_asHom (σ : X ⟶ X) (n : ℕ) :
    ((End.of σ) ^ (n + 1)).asHom = σ ≫ ((End.of σ) ^ n).asHom := by
  rw [pow_succ]
  rfl

private lemma equivariant_pow {σ : X ⟶ X} {σ' : X' ⟶ X'} {h : X' ⟶ X}
    (hcomm : h ≫ σ = σ' ≫ h) (n : ℕ) :
    h ≫ ((End.of σ) ^ n).asHom = ((End.of σ') ^ n).asHom ≫ h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_asHom, pow_succ_asHom, ← Category.assoc, hcomm, Category.assoc, ih,
      ← Category.assoc]

private lemma flat_pow (σ : X ⟶ X) [Flat σ] (n : ℕ) : Flat ((End.of σ) ^ n).asHom := by
  induction n with
  | zero =>
    rw [pow_zero_asHom]
    infer_instance
  | succ n ih =>
    rw [pow_succ_asHom]
    exact Flat.comp σ ((End.of σ) ^ n).asHom

end EndPowers

section IterIdeal

variable {X X' : Scheme.{u}}

/-- The ideal sheaf `∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom` defining the pole
divisor `D + σ^* D + ⋯ + (σ^{n - 1})^* D` for the `n`-fold iterate of a shift `σ`. -/
def iterIdeal (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) : X.IdealSheafData :=
  ∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom

@[simp]
theorem iterIdeal_zero (σ : X ⟶ X) (I : X.IdealSheafData) : iterIdeal σ I 0 = ⊤ := by
  simp [iterIdeal]

@[simp]
theorem iterIdeal_one (σ : X ⟶ X) (I : X.IdealSheafData) : iterIdeal σ I 1 = I := by
  simp [iterIdeal]

theorem iterIdeal_two (σ : X ⟶ X) (I : X.IdealSheafData) : iterIdeal σ I 2 = I * I.comap σ := by
  simp [iterIdeal, Finset.prod_range_succ]

theorem iterIdeal_succ (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    iterIdeal σ I (n + 1) = iterIdeal σ I n * I.comap ((End.of σ) ^ n).asHom := by
  simp [iterIdeal, Finset.prod_range_succ]

theorem iterIdeal_succ' (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    iterIdeal σ I (n + 1) = I * (iterIdeal σ I n).comap σ := by
  rw [iterIdeal, Finset.prod_range_succ', pow_zero_asHom, Scheme.IdealSheafData.comap_id, mul_comm]
  congr 1
  rw [iterIdeal, Scheme.IdealSheafData.comap_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, ← pow_succ_asHom]

theorem iterIdeal_add (σ : X ⟶ X) (I : X.IdealSheafData) (m n : ℕ) :
    iterIdeal σ I (m + n) = iterIdeal σ I m * (iterIdeal σ I n).comap ((End.of σ) ^ m).asHom := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, iterIdeal_succ', iterIdeal_succ', ih, Scheme.IdealSheafData.comap_mul,
      ← Scheme.IdealSheafData.comap_comp, ← pow_succ_asHom, mul_assoc]

/-- The support of `iterIdeal σ I n` is the supremum of the supports of its pullback factors. -/
theorem support_iterIdeal (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterIdeal σ I n).support =
      (Finset.range n).sup fun k ↦ (I.comap ((End.of σ) ^ k).asHom).support := by
  rw [iterIdeal, Scheme.IdealSheafData.support_finset_prod]

theorem compl_support_iterIdeal_succ' (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterIdeal σ I (n + 1)).support.compl =
      I.support.compl ⊓ σ ⁻¹ᵁ (iterIdeal σ I n).support.compl := by
  rw [iterIdeal_succ', compl_support_mul, compl_support_comap]

/-- Enlarging the open complement is preserved by `iterIdeal`. -/
theorem compl_support_iterIdeal_mono (σ : X ⟶ X) {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl) (n : ℕ) :
    (iterIdeal σ I' n).support.compl ≤ (iterIdeal σ I n).support.compl := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [compl_support_iterIdeal_succ', compl_support_iterIdeal_succ']
    exact inf_le_inf h (σ.preimage_mono ih)

/-- Pullback along an equivariant morphism commutes with `iterIdeal`. -/
theorem comap_iterIdeal {σ : X ⟶ X} {σ' : X' ⟶ X'} {h : X' ⟶ X}
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) (n : ℕ) :
    (iterIdeal σ I n).comap h = iterIdeal σ' (I.comap h) n := by
  rw [iterIdeal, iterIdeal, Scheme.IdealSheafData.comap_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, equivariant_pow hcomm k,
    Scheme.IdealSheafData.comap_comp]

/-- If every pullback `I.comap (σ^k)` for `k < n` is effective Cartier, then so is
`iterIdeal σ I n`. -/
theorem isEffectiveCartier_iterIdeal (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (h : ∀ k < n, (I.comap ((End.of σ) ^ k).asHom).IsEffectiveCartier) :
    (iterIdeal σ I n).IsEffectiveCartier := by
  rw [iterIdeal, TauCeti.isEffectiveCartier_prod_iff]
  exact fun k hk ↦ h k (Finset.mem_range.mp hk)

/-- For a flat endomorphism `σ`, `iterIdeal σ I n` is effective Cartier whenever `I` is. -/
theorem isEffectiveCartier_iterIdeal_of_flat (σ : X ⟶ X) [Flat σ] {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (n : ℕ) : (iterIdeal σ I n).IsEffectiveCartier :=
  isEffectiveCartier_iterIdeal σ I n fun k _ ↦ by
    have := flat_pow σ k
    exact hI.comap ((End.of σ) ^ k).asHom

/-- If the complement of `V(I)` is forward-invariant under `σ`, then it is contained in the
complement of `V(iterIdeal σ I n)` for every `n`. -/
theorem compl_support_le_iterIdeal_of_invariant {σ : X ⟶ X} {I : X.IdealSheafData}
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    I.support.compl ≤ (iterIdeal σ I n).support.compl := by
  induction n with
  | zero =>
    rw [iterIdeal_zero, Scheme.IdealSheafData.support_top]
    exact fun x _ ↦ Set.mem_compl_iff _ _ |>.mpr (by simp)
  | succ n ih =>
    rw [compl_support_iterIdeal_succ']
    exact le_inf le_rfl (hinv.trans (σ.preimage_mono ih))

/-- On a forward-invariant pole complement, `iterIdeal σ I n` has the same open complement as `I`
for every `n ≠ 0`. -/
theorem compl_support_iterIdeal_eq_of_invariant {σ : X ⟶ X} {I : X.IdealSheafData}
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) {n : ℕ} (hn : n ≠ 0) :
    (iterIdeal σ I n).support.compl = I.support.compl := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    refine le_antisymm ?_ (compl_support_le_iterIdeal_of_invariant hinv (n + 1))
    rw [compl_support_iterIdeal_succ']
    exact inf_le_left

end IterIdeal

/-! ### Identity connections -/

section Identity

variable {X : Scheme.{u}}

/-- The canonical connection isomorphism `E|_U ≅ ((𝟙 X)^* E)|_U` induced by `pullbackId X`. -/
def idIso (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E) :=
  (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).mapIso
    ((FiniteLocallyFreeSheaf.pullbackId X).symm.app E)

@[simp]
lemma idIso_hom (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    (idIso I E).hom =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E) :=
  (rfl)

-- Exposed so `ofId_obj_iso` and `ofId_map_hom` reduce on the object and morphism projections.
/-- Every finite locally free sheaf carries a canonical relative difference connection for the
identity shift `𝟙 X` over any pole ideal `I`. -/
@[expose]
def ofId (X : Scheme.{u}) (I : X.IdealSheafData) :
    FiniteLocallyFreeSheaf X ⥤ RelativeDifferenceConnection (𝟙 X) I where
  obj E := mk E (idIso I E)
  map {E F} f := homMk f <| by
    rw [mk_iso, mk_iso, idIso_hom, idIso_hom, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
      ((FiniteLocallyFreeSheaf.pullbackId X).inv.naturality f).symm
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp]
lemma ofId_obj_sheaf (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    ((ofId X I).obj E).sheaf = E :=
  (rfl)

@[simp]
lemma ofId_obj_iso (I : X.IdealSheafData) (E : FiniteLocallyFreeSheaf X) :
    ((ofId X I).obj E).iso = idIso I E :=
  mk_iso E (idIso I E)

@[simp]
lemma ofId_map_hom (I : X.IdealSheafData) {E F : FiniteLocallyFreeSheaf X} (f : E ⟶ F) :
    ((ofId X I).map f).hom.hom = f :=
  (rfl)

lemma ofId_comp_forget (X : Scheme.{u}) (I : X.IdealSheafData) :
    ofId X I ⋙ forget (𝟙 X) I = 𝟭 (FiniteLocallyFreeSheaf X) :=
  (rfl)

instance ofId_faithful (X : Scheme.{u}) (I : X.IdealSheafData) : (ofId X I).Faithful where
  map_injective h := congrArg (fun f ↦ f.hom.hom) h

instance ofId_additive (X : Scheme.{u}) (I : X.IdealSheafData) : (ofId X I).Additive where
  map_add := hom_ext rfl

end Identity

/-! ### Composing two shifts -/

section Composition

variable {X : Scheme.{u}}

/-- The complement of `V(I₁ * I₂.comap σ₁)` is contained in the complement of `V(I₁)`. -/
lemma compl_support_mul_comap_le_left {σ₁ : X ⟶ X} (I₁ I₂ : X.IdealSheafData) :
    (I₁ * I₂.comap σ₁).support.compl ≤ I₁.support.compl :=
  (compl_support_mul I₁ (I₂.comap σ₁)).le.trans inf_le_left

/-- The complement of `V(I₁ * I₂.comap σ₁)` maps under `σ₁` into the complement of `V(I₂)`. -/
lemma compl_support_mul_comap_le_preimage_right {σ₁ : X ⟶ X} (I₁ I₂ : X.IdealSheafData) :
    (I₁ * I₂.comap σ₁).support.compl ≤ σ₁ ⁻¹ᵁ I₂.support.compl :=
  (compl_support_mul I₁ (I₂.comap σ₁)).le.trans (inf_le_right.trans (compl_support_comap I₂ σ₁).le)

/-- The composite connection isomorphism `E|_U ≅ ((σ₁ ≫ σ₂)^* E)|_U` on the complement `U` of
`V(I₁ * I₂.comap σ₁)` obtained by composing `e₁` with `σ₁^* e₂`. -/
def compIso {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E : FiniteLocallyFreeSheaf X}
    (e₁ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E))
    (e₂ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) :
    (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).obj E) :=
  let h₁ := compl_support_mul_comap_le_left (σ₁ := σ₁) I₁ I₂
  let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ₁) I₁ I₂
  let r₂ := σ₁.resLE I₂.support.compl (I₁ * I₂.comap σ₁).support.compl h₂
  let sq₂ : CommSq r₂ (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)
      (Scheme.Opens.ι I₂.support.compl) σ₁ :=
    ⟨Scheme.Hom.resLE_comp_ι σ₁ h₂⟩
  enlargeIso σ₁ h₁ (mk E e₁) ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).symm.app E ≪≫
    (FiniteLocallyFreeSheaf.pullback r₂).mapIso e₂ ≪≫
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).app
      ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) ≪≫
    (FiniteLocallyFreeSheaf.pullback
        (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂).app E)

/-- Explicit formula for the forward arrow of `compIso`. -/
lemma compIso_hom {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E : FiniteLocallyFreeSheaf X}
    (e₁ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E))
    (e₂ : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) :
    let h₁ := compl_support_mul_comap_le_left (σ₁ := σ₁) I₁ I₂
    let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ₁) I₁ I₂
    let r₂ := σ₁.resLE I₂.support.compl (I₁ * I₂.comap σ₁).support.compl h₂
    let sq₂ : CommSq r₂ (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)
        (Scheme.Opens.ι I₂.support.compl) σ₁ :=
      ⟨Scheme.Hom.resLE_comp_ι σ₁ h₂⟩
    (compIso e₁ e₂).hom =
      (enlargeIso σ₁ h₁ (mk E e₁)).hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).inv.app E ≫
      (FiniteLocallyFreeSheaf.pullback r₂).map e₂.hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).hom.app
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) ≫
      (FiniteLocallyFreeSheaf.pullback
          (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂).hom.app E) :=
  (rfl)

/-- A morphism intertwining both factor connections intertwines their composite `compIso`. -/
lemma compIso_comm {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData} {E F : FiniteLocallyFreeSheaf X}
    {e₁E : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)}
    {e₁F : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj F)}
    {e₂E : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)}
    {e₂F : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj F)}
    (f : E ⟶ F)
    (h₁f : e₁E.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₁).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map f ≫ e₁F.hom)
    (h₂f : e₂E.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₂).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f ≫ e₂F.hom) :
    (compIso e₁E e₂E).hom ≫
        (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).map f) =
      (FiniteLocallyFreeSheaf.pullback
          (Scheme.Opens.ι (I₁ * I₂.comap σ₁).support.compl)).map f ≫
        (compIso e₁F e₂F).hom := by
  let h₁ := compl_support_mul_comap_le_left (σ₁ := σ₁) I₁ I₂
  let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ₁) I₁ I₂
  let U := (I₁ * I₂.comap σ₁).support.compl
  let r₂ := σ₁.resLE I₂.support.compl U h₂
  let sq₂ : CommSq r₂ (Scheme.Opens.ι U) (Scheme.Opens.ι I₂.support.compl) σ₁ :=
    ⟨Scheme.Hom.resLE_comp_ι σ₁ h₂⟩
  let c := FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂
  let d := FiniteLocallyFreeSheaf.pullbackComp σ₁ σ₂
  have hstep₁ := (enlarge_comm_iff σ₁ h₁ (E := mk E e₁E) (F := mk F e₁F) f).mpr
    (congrArg (FiniteLocallyFreeSheaf.pullback (X.homOfLE h₁)).map
      (by simpa only [mk_iso] using h₁f))
  have hstep₂ :
      (c.inv.app E ≫ (FiniteLocallyFreeSheaf.pullback r₂).map e₂E.hom ≫
          c.hom.app ((FiniteLocallyFreeSheaf.pullback σ₂).obj E)) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map ((FiniteLocallyFreeSheaf.pullback σ₂).map f)) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map f) ≫
        (c.inv.app F ≫ (FiniteLocallyFreeSheaf.pullback r₂).map e₂F.hom ≫
          c.hom.app ((FiniteLocallyFreeSheaf.pullback σ₂).obj F)) := by
    refine (NatIso.naturality_conj_iff c.symm
      (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ₂) c)
      ((FiniteLocallyFreeSheaf.pullback r₂).map e₂E.hom)
      ((FiniteLocallyFreeSheaf.pullback r₂).map e₂F.hom) f).mpr ?_
    simpa only [Functor.comp_map, Functor.map_comp] using
      congrArg (FiniteLocallyFreeSheaf.pullback r₂).map h₂f
  have hstep₃ :
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map (d.hom.app E) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback (σ₁ ≫ σ₂)).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
          ((FiniteLocallyFreeSheaf.pullback σ₁).map ((FiniteLocallyFreeSheaf.pullback σ₂).map f)) ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map (d.hom.app F) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
      (d.hom.naturality f).symm
  simp only [compIso_hom, Category.assoc]
  rw [hstep₃, reassoc_of% hstep₂, reassoc_of% hstep₁]

-- Exposed so `compSelf_obj_iso` and `compSelf_map_hom` reduce on the object and morphism fields.
/-- Composing a relative difference connection with its own pullback along `σ` gives a connection
for `σ ≫ σ` with pole divisor `I * I.comap σ`. -/
@[expose]
def compSelf (σ : X ⟶ X) (I : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection (σ ≫ σ) (I * I.comap σ) where
  obj E := mk E.sheaf (compIso E.iso E.iso)
  map {E F} f := homMk f.hom.hom (by
    rw [mk_iso, mk_iso]
    exact compIso_comm f.hom.hom (comm f) (comm f))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp]
lemma compSelf_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) : ((compSelf σ I).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma compSelf_obj_iso (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((compSelf σ I).obj E).iso = compIso E.iso E.iso :=
  mk_iso E.sheaf (compIso E.iso E.iso)

@[simp]
lemma compSelf_map_hom (σ : X ⟶ X) (I : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((compSelf σ I).map f).hom.hom = f.hom.hom :=
  (rfl)

lemma compSelf_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData) :
    compSelf σ I ⋙ forget (σ ≫ σ) (I * I.comap σ) = forget σ I :=
  (rfl)

instance compSelf_faithful (σ : X ⟶ X) (I : X.IdealSheafData) : (compSelf σ I).Faithful where
  map_injective h := hom_ext (congrArg (fun f ↦ f.hom.hom) h)

instance compSelf_additive (σ : X ⟶ X) (I : X.IdealSheafData) : (compSelf σ I).Additive where
  map_add := hom_ext rfl

/-- The second factor of `compIso E.iso (idIso ⊤ E.sheaf)` cancels with `pullbackComp` and
`pullbackId` on `X.Modules`. -/
private lemma compIso_idIso_right_tail {σ : X ⟶ X} {U V : X.Opens} {r₂ : U.toScheme ⟶ V.toScheme}
    (sq₂ : CommSq r₂ (Scheme.Opens.ι U) (Scheme.Opens.ι V) σ) (M : X.Modules) :
    (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).inv.app M ≫
      (Scheme.Modules.pullback r₂).map
        ((Scheme.Modules.pullback (Scheme.Opens.ι V)).map
          ((Scheme.Modules.pullbackId X).inv.app M)) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.app
        ((Scheme.Modules.pullback (𝟙 X)).obj M) ≫
      (Scheme.Modules.pullback (Scheme.Opens.ι U)).map
        ((Scheme.Modules.pullbackComp σ (𝟙 X)).hom.app M) ≫
      (Scheme.Modules.pullback (Scheme.Opens.ι U)).map
        ((Scheme.Modules.pullbackCongr (Category.comp_id σ)).hom.app M) =
    𝟙 _ := by
  have hnat := (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.naturality
    ((Scheme.Modules.pullbackId X).inv.app M)
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, ← Functor.map_comp]
  have hstep :
      (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackId X).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ (𝟙 X)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id σ)).hom.app M = 𝟙 _ := by
    rw [Scheme.Modules.pullbackComp_id_hom σ M, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
  rw [hstep]
  exact (Scheme.Modules.pullback (Scheme.Opens.ι U)).map_id _

private lemma app_eqToHom_conj {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (α : F ⟶ G) {M₁ M₂ : C} (e : M₁ = M₂) :
    eqToHom (congrArg F.obj e) ≫ α.app M₂ ≫ eqToHom (congrArg G.obj e.symm) = α.app M₁ := by
  subst e; simp

/-- The tail of `compIso E.iso (idIso ⊤ E.sheaf)` composed with the `Category.comp_id σ`
congruence isomorphism is the identity on `(σ^* E)|_U`. -/
private lemma compIso_idIso_right_aux {σ : X ⟶ X} {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I) :
    let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ) I ⊤
    let U := (I * (⊤ : X.IdealSheafData).comap σ).support.compl
    let r₂ := σ.resLE (⊤ : X.IdealSheafData).support.compl U h₂
    let sq₂ : CommSq r₂ (Scheme.Opens.ι U)
        (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) σ :=
      ⟨Scheme.Hom.resLE_comp_ι σ h₂⟩
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).inv.app E.sheaf ≫
      (FiniteLocallyFreeSheaf.pullback r₂).map (idIso ⊤ E.sheaf).hom ≫
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq₂).hom.app
        ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
        ((FiniteLocallyFreeSheaf.pullbackComp σ (𝟙 X)).hom.app E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι U)).map
        ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
            (Category.comp_id σ))).hom.app E.sheaf) = 𝟙 _ := by
  let h₂ := compl_support_mul_comap_le_preimage_right (σ₁ := σ) I ⊤
  let U := (I * (⊤ : X.IdealSheafData).comap σ).support.compl
  let r₂ := σ.resLE (⊤ : X.IdealSheafData).support.compl U h₂
  let sq₂ : CommSq r₂ (Scheme.Opens.ι U)
      (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) σ :=
    ⟨Scheme.Hom.resLE_comp_ι σ h₂⟩
  apply ObjectProperty.hom_ext
  have hcongr :
      ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
          (Category.comp_id σ))).hom.app E.sheaf).hom =
        eqToHom (pullback_obj_obj (σ ≫ 𝟙 X) E.sheaf) ≫
          (Scheme.Modules.pullbackCongr (Category.comp_id σ)).hom.app E.sheaf.obj ≫
          eqToHom (pullback_obj_obj σ E.sheaf).symm := by
    simp [Scheme.Modules.pullbackCongr]
  have htail := compIso_idIso_right_tail sq₂ E.sheaf.obj
  have hmid :
      (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.app
          ((FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.sheaf).obj =
        eqToHom (congrArg
            (Scheme.Modules.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) ⋙
              Scheme.Modules.pullback r₂).obj (pullback_obj_obj (𝟙 X) E.sheaf)) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom.app
            ((Scheme.Modules.pullback (𝟙 X)).obj E.sheaf.obj) ≫
          eqToHom (congrArg
            (Scheme.Modules.pullback σ ⋙ Scheme.Modules.pullback (Scheme.Opens.ι U)).obj
            (pullback_obj_obj (𝟙 X) E.sheaf).symm) := by
    rw [← app_eqToHom_conj (Scheme.Modules.pullbackCompIsoOfCommSq sq₂).hom
      (pullback_obj_obj (𝟙 X) E.sheaf).symm]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    pullbackCompIsoOfCommSq_hom_app_hom, idIso_hom, pullbackId_inv_app_hom,
    pullbackComp_app_hom_hom, hcongr, hmid, Category.assoc, Functor.map_comp, eqToHom_map]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% htail]
  simp only [eqToHom_trans, eqToHom_refl]

/-- Composing a connection `E` with the identity connection `idIso ⊤ E.sheaf` on the right
recovers the enlargement of `E` along `I * ⊤.comap σ = I`, up to `σ ≫ 𝟙 X = σ`. -/
theorem compIso_idIso_right {σ : X ⟶ X} {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I) :
    (compIso E.iso (idIso ⊤ E.sheaf)).hom ≫
        (FiniteLocallyFreeSheaf.pullback
            (Scheme.Opens.ι (I * (⊤ : X.IdealSheafData).comap σ).support.compl)).map
          ((eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
              (Category.comp_id σ))).hom.app E.sheaf) =
      (enlargeIso σ (compl_support_mul_comap_le_left (σ₁ := σ) I ⊤) E).hom := by
  rw [compIso_hom]
  simp only [Category.assoc]
  rw [compIso_idIso_right_aux E, Category.comp_id]
  simp only [enlargeIso_hom, mk_iso]

end Composition

/-! ### Iterated shifts -/

section Iteration

variable {X : Scheme.{u}}

private def transportIso {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)) :
    (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₂).obj E) :=
  hσ ▸ hI ▸ e

private lemma transportIso_comm {σ₁ σ₂ : X ⟶ X} {I₁ I₂ : X.IdealSheafData}
    (hσ : σ₁ = σ₂) (hI : I₁ = I₂) {E F : FiniteLocallyFreeSheaf X}
    {eE : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj E ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj E)}
    {eF : (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj F ≅
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).obj
        ((FiniteLocallyFreeSheaf.pullback σ₁).obj F)}
    (f : E ⟶ F)
    (hf : eE.hom ≫ (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullback σ₁).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₁.support.compl)).map f ≫ eF.hom) :
    (transportIso hσ hI eE).hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback σ₂).map f) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I₂.support.compl)).map f ≫
        (transportIso hσ hI eF).hom := by
  subst hσ hI
  exact hf

/-- The `n`-fold iterated connection isomorphism `E|_U ≅ ((σⁿ)^* E)|_U` on the complement of
`V(iterIdeal σ I n)`. -/
def iterateIso (σ : X ⟶ X) (I : X.IdealSheafData) :
    (n : ℕ) → (E : RelativeDifferenceConnection σ I) →
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal σ I n).support.compl)).obj
          E.sheaf ≅
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal σ I n).support.compl)).obj
          ((FiniteLocallyFreeSheaf.pullback ((End.of σ) ^ n).asHom).obj E.sheaf)
  | 0, E => transportIso (pow_zero_asHom σ).symm (iterIdeal_zero σ I).symm (idIso ⊤ E.sheaf)
  | n + 1, E =>
    transportIso (pow_succ_asHom σ n).symm (iterIdeal_succ' σ I n).symm
      (compIso E.iso (iterateIso σ I n E))

/-- The `0`-th iterate agrees with `idIso ⊤ E.sheaf` after transporting along `σ⁰ = 𝟙 X` and
`iterIdeal σ I 0 = ⊤`. -/
lemma iterateIso_zero (σ : X ⟶ X) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    iterateIso σ I 0 E =
      ((show 𝟙 X = ((End.of σ) ^ 0).asHom by simp) ▸
        (iterIdeal_zero σ I).symm ▸ idIso ⊤ E.sheaf) :=
  (rfl)

/-- The `(n + 1)`-st iterate agrees with `compIso E.iso (iterateIso σ I n E)` after transporting
along `σ^{n + 1} = σ ≫ σⁿ` and `iterIdeal σ I (n + 1) = I * (iterIdeal σ I n).comap σ`. -/
lemma iterateIso_succ (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    iterateIso σ I (n + 1) E =
      ((show σ ≫ ((End.of σ) ^ n).asHom = ((End.of σ) ^ (n + 1)).asHom by rw [pow_succ]; rfl) ▸
        (iterIdeal_succ' σ I n).symm ▸ compIso E.iso (iterateIso σ I n E)) :=
  (rfl)

/-- Every horizontal morphism intertwines the `n`-fold iterated connection isomorphisms. -/
lemma iterateIso_comm (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (iterateIso σ I n E).hom ≫
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal σ I n).support.compl)).map
          ((FiniteLocallyFreeSheaf.pullback ((End.of σ) ^ n).asHom).map f.hom.hom) =
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (iterIdeal σ I n).support.compl)).map
          f.hom.hom ≫
        (iterateIso σ I n F).hom := by
  induction n with
  | zero =>
    refine transportIso_comm (pow_zero_asHom σ).symm (iterIdeal_zero σ I).symm f.hom.hom ?_
    rw [idIso_hom, idIso_hom, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl)).map
      ((FiniteLocallyFreeSheaf.pullbackId X).inv.naturality f.hom.hom).symm
  | succ n ih =>
    exact transportIso_comm (pow_succ_asHom σ n).symm (iterIdeal_succ' σ I n).symm f.hom.hom
      (compIso_comm f.hom.hom (comm f) ih)

-- Exposed so `iterate_obj_iso` and `iterate_map_hom` reduce on the object and morphism fields.
/-- The `n`-fold iteration functor sending a connection for `(σ, I)` to its `n`-th iterate for
`(σⁿ, iterIdeal σ I n)`. -/
@[expose]
def iterate (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    RelativeDifferenceConnection σ I ⥤
      RelativeDifferenceConnection ((End.of σ) ^ n).asHom (iterIdeal σ I n) where
  obj E := mk E.sheaf (iterateIso σ I n E)
  map f := homMk f.hom.hom (by
    rw [mk_iso, mk_iso]
    exact iterateIso_comm σ I n f)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp]
lemma iterate_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) : ((iterate σ I n).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma iterate_obj_iso (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    ((iterate σ I n).obj E).iso = iterateIso σ I n E :=
  mk_iso E.sheaf (iterateIso σ I n E)

@[simp]
lemma iterate_map_hom (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((iterate σ I n).map f).hom.hom = f.hom.hom :=
  (rfl)

lemma iterate_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    iterate σ I n ⋙ forget ((End.of σ) ^ n).asHom (iterIdeal σ I n) = forget σ I :=
  (rfl)

instance iterate_faithful (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterate σ I n).Faithful where
  map_injective h := hom_ext (congrArg (fun f ↦ f.hom.hom) h)

instance iterate_additive (σ : X ⟶ X) (I : X.IdealSheafData) (n : ℕ) :
    (iterate σ I n).Additive where
  map_add := hom_ext rfl

/-- When the complement of `V(I)` is forward-invariant under `σ`, the `n`-fold iterate of a
connection stays defined over the same pole ideal `I`. -/
@[expose]
def iterateOfInvariant (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection ((End.of σ) ^ n).asHom I :=
  iterate σ I n ⋙ enlarge ((End.of σ) ^ n).asHom (compl_support_le_iterIdeal_of_invariant hinv n)

@[simp]
lemma iterateOfInvariant_obj_sheaf (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    (E : RelativeDifferenceConnection σ I) :
    ((iterateOfInvariant σ I hinv n).obj E).sheaf = E.sheaf :=
  (rfl)

@[simp]
lemma iterateOfInvariant_map_hom (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((iterateOfInvariant σ I hinv n).map f).hom.hom = f.hom.hom :=
  (rfl)

lemma iterateOfInvariant_comp_forget (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    iterateOfInvariant σ I hinv n ⋙ forget ((End.of σ) ^ n).asHom I = forget σ I :=
  (rfl)

instance iterateOfInvariant_faithful (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    (iterateOfInvariant σ I hinv n).Faithful where
  map_injective h := hom_ext (congrArg (fun f ↦ f.hom.hom) h)

instance iterateOfInvariant_additive (σ : X ⟶ X) (I : X.IdealSheafData)
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    (iterateOfInvariant σ I hinv n).Additive where
  map_add := hom_ext rfl

end Iteration

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

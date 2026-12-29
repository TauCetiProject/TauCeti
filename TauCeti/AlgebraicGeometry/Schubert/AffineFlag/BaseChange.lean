/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange

import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Base change of affine-base transition and flag schemes

Let `f : M →ₗ[R] N` exhibit `N` as the base change of `M` to an `R`-algebra `S`.
Let `α a` and `β a` be endomorphisms of `M` and `N`, indexed by the same type, with
`β a ∘ f = f ∘ α a`. The transition scheme of `N` classifies families of submodules that
are compatible with the `β a`. The comparison `IsBaseChange.transitionSchemeHom` identifies it
with the pullback of the transition scheme of `M` along `Spec S ⟶ Spec R`
(`IsBaseChange.isPullback_transitionSchemeHom`). On affine points it is the bijection
`IsBaseChange.transitionEquiv`.

The flag scheme is the transition scheme for identity transitions, which any `f` intertwines.
The comparison `IsBaseChange.flagSchemeHom` identifies the flag scheme of `N` with the
pullback of the flag scheme of `M` along `Spec S ⟶ Spec R`
(`IsBaseChange.isPullback_flagSchemeHom`). On each projection it agrees with
`IsBaseChange.grassmannianSchemeHom`.

For sections of a quasi-coherent sheaf on nested affine opens, restriction is such a
map `f`. The comparison maps compose (`IsBaseChange.flagSchemeHom_comp`), and a commutative square
of base changes induces a commutative square of comparison maps
(`IsBaseChange.flagSchemeHom_comp_comm`), so one can compare flags on overlaps without choosing
coordinates on the modules of sections.
The point equivalence `IsBaseChange.flagEquiv` commutes with restriction to a monotone
list of steps in both directions.

For extension of scalars along `R → S`, take `N = S ⊗[R] M` and `f m = 1 ⊗ₜ m`.
The comparison is `(TensorProduct.isBaseChange R M S).flagSchemeHom q`.
On flags of submodules, `GrassmannianFlag.baseChange` extends each kernel to `S` and
commutes with restriction to any monotone list of indices. When `S = R` this gives an
equivalence `GrassmannianFlag.baseChangeSelfEquiv`. Its inverse removes the tensor
factor `R` in the affine point description of a section over `Spec R`.

These operations on flags are adapted from Richard Eager's `Grassmannians.Refinement.TensorSelf`.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct Module.Grassmannian

noncomputable section

namespace TauCeti.AlgebraicGeometry.GrassmannianFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} {q : Fin n → ℕ}

/-- Extend each quotient of a flag to the coefficient algebra `S`. -/
def baseChange (S : Type*) [CommRing S] [Algebra R S] (F : GrassmannianFlag R M q) :
    GrassmannianFlag S (S ⊗[R] M) q :=
  ⟨fun i ↦ (F.val i).baseChange S, by
    intro i j hij
    rw [toSubmodule_baseChange, toSubmodule_baseChange]
    exact Submodule.baseChange_mono S (F.property hij)⟩

@[simp]
theorem baseChange_val (S : Type*) [CommRing S] [Algebra R S] (F : GrassmannianFlag R M q)
    (i : Fin n) : (F.baseChange S).val i = (F.val i).baseChange S :=
  (rfl)

/-- Extending scalars and then retaining steps gives the extension of the restricted flag. -/
@[simp]
theorem restrict_baseChange (S : Type*) [CommRing S] [Algebra R S]
    (F : GrassmannianFlag R M q) {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    (F.baseChange S).restrict he = (F.restrict he).baseChange S :=
  ext fun i ↦ by simp only [restrict_val, baseChange_val]

/-- Extension from `R` to itself identifies flags in `M` with flags in `R ⊗[R] M`.
The inverse transports every quotient along the tensor unit isomorphism. -/
def baseChangeSelfEquiv (q : Fin n → ℕ) :
    GrassmannianFlag R M q ≃ GrassmannianFlag R (R ⊗[R] M) q where
  toFun := baseChange R
  invFun W := ⟨fun i ↦ (TensorProduct.lid R M).grassmannianCongr (W.val i),
    fun _ _ hij ↦ (LinearEquiv.toSubmodule_grassmannianCongr_le_iff _ _ _).2 (W.property hij)⟩
  left_inv F := by
    refine Subtype.ext (funext fun i ↦ ?_)
    simp only [baseChange_val, grassmannianCongr_lid_baseChange]
  right_inv W := by
    refine Subtype.ext (funext fun i ↦ ?_)
    apply (TensorProduct.lid R M).grassmannianCongr.injective
    simp only [baseChange_val, grassmannianCongr_lid_baseChange]

@[simp]
theorem baseChangeSelfEquiv_apply (F : GrassmannianFlag R M q) :
    baseChangeSelfEquiv q F = F.baseChange R :=
  (rfl)

@[simp]
theorem baseChangeSelfEquiv_symm_apply_coe (W : GrassmannianFlag R (R ⊗[R] M) q) (i : Fin n) :
    ((baseChangeSelfEquiv q).symm W).val i =
      (TensorProduct.lid R M).grassmannianCongr (W.val i) :=
  (rfl)

-- The forward map simplifies to `baseChange R`, so the usual `Equiv` cancellation rules
-- do not match a round trip written with scalar extension.
@[simp]
theorem baseChangeSelfEquiv_symm_baseChange (F : GrassmannianFlag R M q) :
    (baseChangeSelfEquiv q).symm (F.baseChange R) = F := by
  rw [← baseChangeSelfEquiv_apply, Equiv.symm_apply_apply]

@[simp]
theorem baseChange_baseChangeSelfEquiv_symm (W : GrassmannianFlag R (R ⊗[R] M) q) :
    ((baseChangeSelfEquiv q).symm W).baseChange R = W := by
  rw [← baseChangeSelfEquiv_apply, Equiv.apply_symm_apply]

/-- Identifying the kernels of a section in `M` commutes with retaining steps. -/
@[simp]
theorem restrict_baseChangeSelfEquiv_symm (W : GrassmannianFlag R (R ⊗[R] M) q)
    {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    ((baseChangeSelfEquiv q).symm W).restrict he =
      (baseChangeSelfEquiv (q ∘ e)).symm (W.restrict he) :=
  ext fun i ↦ by simp only [restrict_val, baseChangeSelfEquiv_symm_apply_coe]

end TauCeti.AlgebraicGeometry.GrassmannianFlag

namespace IsBaseChange

section Points

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M : Type*} {N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) {n : ℕ}
  (q : Fin n → ℕ) (A : Type*) [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

/-- The kernel flags on either side of a module base change describe the same
families over any further algebra. -/
def flagEquiv :
    GrassmannianFlag A (A ⊗[S] N) q ≃ GrassmannianFlag A (A ⊗[R] M) q :=
  (Equiv.piCongrRight fun i ↦ hf.grassmannianEquiv A (k := q i)).subtypeEquiv fun U ↦ by
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, toSubmodule_grassmannianEquiv,
      Submodule.map_le_map_iff_of_injective (hf.cancelBaseChange A A).injective]

/-- Each step of the transported flag is the corresponding Grassmannian point. -/
@[simp]
theorem flagEquiv_apply_coe
    (U : GrassmannianFlag A (A ⊗[S] N) q) (i : Fin n) :
    (hf.flagEquiv q A U).val i = hf.grassmannianEquiv A (U.val i) :=
  (rfl)

/-- The inverse correspondence transports each step by the inverse Grassmannian equivalence. -/
@[simp]
theorem flagEquiv_symm_apply_coe
    (U : GrassmannianFlag A (A ⊗[R] M) q) (i : Fin n) :
    ((hf.flagEquiv q A).symm U).val i = (hf.grassmannianEquiv A).symm (U.val i) :=
  (rfl)

variable {q A} {m : ℕ} {e : Fin m → Fin n}

/-- Transport along a module base change commutes with retaining steps. -/
@[simp]
theorem restrict_flagEquiv (U : GrassmannianFlag A (A ⊗[S] N) q) (he : Monotone e) :
    (hf.flagEquiv q A U).restrict he = hf.flagEquiv (q ∘ e) A (U.restrict he) :=
  GrassmannianFlag.ext fun i ↦ by simp only [GrassmannianFlag.restrict_val, flagEquiv_apply_coe]

/-- The inverse point transport also commutes with retaining steps. -/
@[simp]
theorem restrict_flagEquiv_symm (U : GrassmannianFlag A (A ⊗[R] M) q) (he : Monotone e) :
    ((hf.flagEquiv q A).symm U).restrict he = (hf.flagEquiv (q ∘ e) A).symm (U.restrict he) :=
  GrassmannianFlag.ext fun i ↦ by
    simp only [GrassmannianFlag.restrict_val, flagEquiv_symm_apply_coe]

variable {ι : Type*} {s t : ι → Fin n} {α : ι → Module.End R M} {β : ι → Module.End S N}

variable (q A s t) in
/-- The families of kernels compatible with transitions on either side of a module base change
describe the same families over any further algebra, if the base change intertwines the
transitions. -/
def transitionEquiv (h : ∀ a, (β a).restrictScalars R ∘ₗ f = f ∘ₗ α a) :
    {W : ∀ i, G(q i, A ⊗[S] N; A) //
        ∀ a, (W (s a)).toSubmodule.map ((β a).baseChange A) ≤ (W (t a)).toSubmodule} ≃
      {W : ∀ i, G(q i, A ⊗[R] M; A) //
        ∀ a, (W (s a)).toSubmodule.map ((α a).baseChange A) ≤ (W (t a)).toSubmodule} :=
  (Equiv.piCongrRight fun i ↦ hf.grassmannianEquiv A (k := q i)).subtypeEquiv fun W ↦
    forall_congr' fun a ↦ by
      have hc : (hf.cancelBaseChange A A).toLinearMap ∘ₗ (β a).baseChange A =
          (α a).baseChange A ∘ₗ (hf.cancelBaseChange A A).toLinearMap :=
        LinearMap.ext (hf.cancelBaseChange_lTensor hf A (h a))
      simp only [Equiv.piCongrRight_apply, Pi.map_apply, toSubmodule_grassmannianEquiv]
      rw [← Submodule.map_comp, ← hc, Submodule.map_comp,
        Submodule.map_le_map_iff_of_injective (hf.cancelBaseChange A A).injective]

/-- Each member of the transported family is the corresponding Grassmannian point. -/
@[simp]
theorem transitionEquiv_apply_coe (h : ∀ a, (β a).restrictScalars R ∘ₗ f = f ∘ₗ α a)
    (W : {W : ∀ i, G(q i, A ⊗[S] N; A) //
      ∀ a, (W (s a)).toSubmodule.map ((β a).baseChange A) ≤ (W (t a)).toSubmodule}) (i : Fin n) :
    (hf.transitionEquiv q A s t h W).val i = hf.grassmannianEquiv A (W.val i) :=
  (rfl)

/-- The inverse correspondence transports each member by the inverse Grassmannian equivalence. -/
@[simp]
theorem transitionEquiv_symm_apply_coe (h : ∀ a, (β a).restrictScalars R ∘ₗ f = f ∘ₗ α a)
    (W : {W : ∀ i, G(q i, A ⊗[R] M; A) //
      ∀ a, (W (s a)).toSubmodule.map ((α a).baseChange A) ≤ (W (t a)).toSubmodule}) (i : Fin n) :
    ((hf.transitionEquiv q A s t h).symm W).val i = (hf.grassmannianEquiv A).symm (W.val i) :=
  (rfl)

end Points

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M N : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) {n : ℕ}
  (q : Fin n → ℕ)

/-! ### Transition schemes -/

section Transition

variable {ι : Type*} {s t : ι → Fin n} {α : ι → Module.End R M} {β : ι → Module.End S N}

/-- An affine point of the transition scheme over the new base defines one over the original
base. -/
private theorem exists_transitionPoint (h : ∀ a, (β a).restrictScalars R ∘ₗ f = f ∘ₗ α a)
    {A : CommRingCat.{u}} (a : Spec A ⟶ (transitionScheme S N q s t β).left) :
    ∃ b : Spec A ⟶ (transitionScheme R M q s t α).left,
      b ≫ (transitionScheme R M q s t α).hom =
        a ≫ (transitionScheme S N q s t β).hom ≫ Spec.algebraMap R S ∧
      ∀ i, b ≫ transitionSchemeπ R M q s t α i =
        a ≫ transitionSchemeπ S N q s t β i ≫ hf.grassmannianSchemeHom (q i) := by
  induction a using Scheme.affinePointOver_induction (transitionScheme S N q s t β).hom with
  | over A a ha =>
    let _ : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S A := .of_algebraMap_eq' rfl
    let a' : Over.mk (Spec.algebraMap S A) ⟶ transitionScheme S N q s t β := Over.homMk a ha
    refine ⟨(transitionSchemeHomEquiv.symm
      (hf.transitionEquiv q A s t h (transitionSchemeHomEquiv a'))).left, ?_, fun i ↦ ?_⟩
    · rw [Over.w, ← Category.assoc, ha]
      exact (Spec.algebraMap_comp_algebraMap R S A).symm
    · rw [transitionSchemeHomEquiv_symm_apply_π, transitionEquiv_apply_coe,
        ← toSchemeHom_comp_grassmannianSchemeHom, toSchemeHom_transitionSchemeHomEquiv_apply,
        Category.assoc]
      simp only [a', Over.homMk_left]

/-- The affine points supplied by `exists_transitionPoint` commute with precomposition. -/
private theorem transitionPoint_naturality (h : ∀ a, (β a).restrictScalars R ∘ₗ f = f ∘ₗ α a)
    {A B : CommRingCat.{u}} (g : Spec B ⟶ Spec A)
    (a : Spec A ⟶ (transitionScheme S N q s t β).left) :
    (hf.exists_transitionPoint q h (g ≫ a)).choose =
      g ≫ (hf.exists_transitionPoint q h a).choose := by
  apply transitionScheme_hom_ext
  · rw [(hf.exists_transitionPoint q h _).choose_spec.1, Category.assoc, Category.assoc,
      (hf.exists_transitionPoint q h _).choose_spec.1]
  · intro i
    rw [(hf.exists_transitionPoint q h _).choose_spec.2, Category.assoc, Category.assoc,
      (hf.exists_transitionPoint q h _).choose_spec.2]

variable (s t) in
/-- The comparison of transition schemes along an arbitrary module base change `f`, for transitions
that are intertwined by `f`. -/
def transitionSchemeHom (h : ∀ a, (β a).restrictScalars R ∘ₗ f = f ∘ₗ α a) :
    (transitionScheme S N q s t β).left ⟶ (transitionScheme R M q s t α).left :=
  Scheme.homOfAffinePoints (fun a ↦ (hf.exists_transitionPoint q h a).choose)
    (hf.transitionPoint_naturality q h)

variable (s t) (h : ∀ a, (β a).restrictScalars R ∘ₗ f = f ∘ₗ α a)

/-- The comparison of transition schemes lies over the map of affine base schemes. -/
@[reassoc (attr := simp)]
theorem transitionSchemeHom_toSpec :
    hf.transitionSchemeHom q s t h ≫ (transitionScheme R M q s t α).hom =
      (transitionScheme S N q s t β).hom ≫ Spec.algebraMap R S := by
  apply Scheme.hom_ext_of_forall_spec
  intro A a
  rw [← Category.assoc, transitionSchemeHom,
    Scheme.comp_homOfAffinePoints _ (hf.transitionPoint_naturality q h)]
  exact (hf.exists_transitionPoint q h a).choose_spec.1

/-- The comparison of transition schemes classifies the base change of each member of the family. -/
@[reassoc (attr := simp)]
theorem transitionSchemeHom_π (i : Fin n) :
    hf.transitionSchemeHom q s t h ≫ transitionSchemeπ R M q s t α i =
      transitionSchemeπ S N q s t β i ≫ hf.grassmannianSchemeHom (q i) := by
  apply Scheme.hom_ext_of_forall_spec
  intro A a
  rw [← Category.assoc, transitionSchemeHom,
    Scheme.comp_homOfAffinePoints _ (hf.transitionPoint_naturality q h)]
  exact (hf.exists_transitionPoint q h a).choose_spec.2 i

/-- Composing the morphism classifying a compatible family with the comparison classifies its image
under the equivalence of compatible families. -/
@[reassoc (attr := simp)]
theorem transitionSchemeHomEquiv_symm_comp_transitionSchemeHom {A : Type u}
    [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    (U : {W : ∀ i, G(q i, A ⊗[S] N; A) //
      ∀ a, (W (s a)).toSubmodule.map ((β a).baseChange A) ≤ (W (t a)).toSubmodule}) :
    (transitionSchemeHomEquiv.symm U).left ≫ hf.transitionSchemeHom q s t h =
      (transitionSchemeHomEquiv.symm (hf.transitionEquiv q A s t h U)).left := by
  apply transitionScheme_hom_ext
  · rw [Category.assoc, transitionSchemeHom_toSpec, ← Category.assoc, Over.w, Over.w]
    exact Spec.algebraMap_comp_algebraMap R S A
  · intro i
    simp

/-- **Transition schemes commute with base change.** For a module base change `f` along `R → S` and
transitions intertwined by `f`, the transition scheme of `N` over `Spec S` is the pullback of the
transition scheme of `M` along `Spec S ⟶ Spec R`, with projection
`hf.transitionSchemeHom q s t h`. -/
theorem isPullback_transitionSchemeHom :
    IsPullback (hf.transitionSchemeHom q s t h) (transitionScheme S N q s t β).hom
      (transitionScheme R M q s t α).hom (Spec.algebraMap R S) := by
  refine Scheme.isPullback_of_forall_spec (hf.transitionSchemeHom_toSpec q s t h) fun B a b hab ↦ ?_
  induction b using Scheme.affinePointOver_induction (𝟙 (Spec (.of S))) with
  | over B b hb =>
    rw [Category.comp_id] at hb
    subst b
    let _ : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S B := .of_algebraMap_eq' rfl
    let a' : Over.mk (Spec.algebraMap R B) ⟶ transitionScheme R M q s t α :=
      Over.homMk a (hab.trans (Spec.algebraMap_comp_algebraMap R S B))
    -- Lift the whole compatible family. Check uniqueness on the base and on all projections.
    let U := (hf.transitionEquiv q B s t h).symm (transitionSchemeHomEquiv a')
    let c := (transitionSchemeHomEquiv.symm U).left
    have hc₂ : c ≫ (transitionScheme S N q s t β).hom = Spec.algebraMap S B :=
      Over.w (transitionSchemeHomEquiv.symm U)
    have hc₁ : c ≫ hf.transitionSchemeHom q s t h = a := by
      simp only [c, U, transitionSchemeHomEquiv_symm_comp_transitionSchemeHom,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply, a', Over.homMk_left]
    refine ⟨c, ⟨hc₁, hc₂⟩, ?_⟩
    rintro d ⟨hd₁, hd₂⟩
    apply transitionScheme_hom_ext (hd₂.trans hc₂.symm)
    intro i
    apply (hf.isPullback_grassmannianSchemeHom (q i)).hom_ext
    · simp only [Category.assoc, ← transitionSchemeHom_π hf q s t h]
      simp only [← Category.assoc, hd₁, hc₁]
    · simp only [Category.assoc, transitionSchemeπ_toSpec, hd₂, hc₂]

end Transition

/-! ### Flag schemes -/

/-- The comparison of flag schemes along an arbitrary module base change. -/
def flagSchemeHom : (flagScheme S N q).left ⟶ (flagScheme R M q).left :=
  (flagSchemeIsoTransitionScheme S N q).hom.left ≫
    hf.transitionSchemeHom q _ _ (fun _ ↦ rfl) ≫ (flagSchemeIsoTransitionScheme R M q).inv.left

/-- The comparison lies over the map of affine base schemes. -/
@[reassoc (attr := simp)]
theorem flagSchemeHom_toSpec :
    hf.flagSchemeHom q ≫ (flagScheme R M q).hom =
      (flagScheme S N q).hom ≫ Spec.algebraMap R S := by
  rw [flagSchemeHom, Category.assoc, Category.assoc, Over.w,
    hf.transitionSchemeHom_toSpec q _ _ fun _ ↦ rfl, Over.w_assoc]

/-- The comparison classifies the base change of each step. -/
@[reassoc (attr := simp)]
theorem flagSchemeHom_π (i : Fin n) :
    hf.flagSchemeHom q ≫ flagSchemeπ R M q i =
      flagSchemeπ S N q i ≫ hf.grassmannianSchemeHom (q i) := by
  rw [flagSchemeHom, Category.assoc, Category.assoc, flagSchemeIsoTransitionScheme_inv_left_π,
    hf.transitionSchemeHom_π q _ _ fun _ ↦ rfl, flagSchemeIsoTransitionScheme_hom_left_π_assoc]

/-- Composing the morphism classifying an affine flag with the comparison classifies its
image under the flag equivalence. -/
@[reassoc (attr := simp)]
theorem flagSchemeHomEquiv_symm_comp_flagSchemeHom {A : Type u}
    [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    (U : GrassmannianFlag A (A ⊗[S] N) q) :
    (flagSchemeHomEquiv.symm U).left ≫ hf.flagSchemeHom q =
      (flagSchemeHomEquiv.symm (hf.flagEquiv q A U)).left := by
  apply flagScheme_hom_ext
  · rw [Category.assoc, flagSchemeHom_toSpec, ← Category.assoc, Over.w, Over.w]
    exact Spec.algebraMap_comp_algebraMap R S A
  · intro i
    simp

/-- For a module base change along `R → S`, the flag scheme of `N` over `Spec S` is the
pullback of the flag scheme of `M` along `Spec S ⟶ Spec R`, with projection
`hf.flagSchemeHom q`. -/
theorem isPullback_flagSchemeHom :
    IsPullback (hf.flagSchemeHom q) (flagScheme S N q).hom
      (flagScheme R M q).hom (Spec.algebraMap R S) := by
  refine .of_iso (hf.isPullback_transitionSchemeHom q _ _ fun _ ↦ rfl)
    ((Over.forget _).mapIso (flagSchemeIsoTransitionScheme S N q).symm)
    ((Over.forget _).mapIso (flagSchemeIsoTransitionScheme R M q).symm) (.refl _) (.refl _)
    ?_ ?_ ?_ ?_ <;> simp [flagSchemeHom, ← Over.comp_left_assoc]

/-- A bijective structure map of base rings induces an isomorphism on flag schemes. -/
theorem isIso_flagSchemeHom (h : Function.Bijective (algebraMap R S)) :
    IsIso (hf.flagSchemeHom q) := by
  have : IsIso (CommRingCat.ofHom (algebraMap R S)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  exact (hf.isPullback_flagSchemeHom q).flip.isIso_snd_of_isIso

end IsBaseChange

/-- Composition of two base changes on flags, with a pointwise equation for the composite. -/
theorem IsBaseChange.flagSchemeHom_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    {M N P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup P] [Module T P] [Module S P] [Module R P]
    [IsScalarTower S T P] [IsScalarTower R T P]
    {a : M →ₗ[R] N} {b : N →ₗ[S] P} {c : M →ₗ[R] P}
    (ha : IsBaseChange S a) (hb : IsBaseChange T b) (hc : IsBaseChange T c)
    {n : ℕ} (q : Fin n → ℕ) (h : ∀ x, b (a x) = c x) :
    hb.flagSchemeHom q ≫ ha.flagSchemeHom q = hc.flagSchemeHom q := by
  have : IsScalarTower R S P := IsScalarTower.to₁₂₄ R S T P
  apply flagScheme_hom_ext
  · simp
  · intro i
    rw [Category.assoc, ha.flagSchemeHom_π, hb.flagSchemeHom_π_assoc, hc.flagSchemeHom_π,
      ha.grassmannianSchemeHom_comp hb]
    exact congrArg (_ ≫ ·) ((ha.comp hb).grassmannianSchemeHom_congr _ hc (LinearMap.ext h))

/-- A commutative square of base changes `M → N → P` and `M → N' → P`, over ring maps `R → S → T`
and `R → S' → T` with the same composite, induces a commutative square of flag schemes. -/
@[reassoc]
theorem IsBaseChange.flagSchemeHom_comp_comm {R S S' T : Type u} [CommRing R] [CommRing S]
    [CommRing S'] [CommRing T] [Algebra R S] [Algebra R S'] [Algebra S T] [Algebra S' T]
    [Algebra R T] [IsScalarTower R S T] [IsScalarTower R S' T]
    {M N N' P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup N'] [Module S' N'] [Module R N'] [IsScalarTower R S' N']
    [AddCommGroup P] [Module T P] [Module S P] [Module S' P]
    [IsScalarTower S T P] [IsScalarTower S' T P]
    {a : M →ₗ[R] N} {b : N →ₗ[S] P} {a' : M →ₗ[R] N'} {b' : N' →ₗ[S'] P}
    (ha : IsBaseChange S a) (hb : IsBaseChange T b) (ha' : IsBaseChange S' a')
    (hb' : IsBaseChange T b') {n : ℕ} (q : Fin n → ℕ) (h : ∀ x, b (a x) = b' (a' x)) :
    hb.flagSchemeHom q ≫ ha.flagSchemeHom q = hb'.flagSchemeHom q ≫ ha'.flagSchemeHom q := by
  -- Let `R` act on `P` through `T`, so that the composites `M → P` are `R`-linear.
  let := Module.compHom P (algebraMap R T)
  have : IsScalarTower R T P := .of_compHom R T P
  have : IsScalarTower R S' P := .to₁₂₄ R S' T P
  rw [ha.flagSchemeHom_comp hb (ha'.comp hb') q fun x ↦ by simp [h],
    ha'.flagSchemeHom_comp hb' (ha'.comp hb') q fun x ↦ by simp]

namespace IsBaseChange

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (q : Fin n → ℕ)

-- Simplify before `LinearEquiv.refl_toLinearMap` changes the implicit linear map.
/-- For the identity equivalence, the induced flag map is the identity. -/
@[simp↓]
theorem flagSchemeHom_refl :
    (ofEquiv (LinearEquiv.refl R M)).flagSchemeHom q = 𝟙 _ :=
  flagScheme_hom_ext (by simp [Spec.algebraMap, Algebra.algebraMap_self]) fun i ↦ by
    rw [flagSchemeHom_π]
    simp

/-- A change of coordinates on the ambient module gives an isomorphism of flags. -/
instance isIso_flagSchemeHom_ofEquiv {N : Type u} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsIso ((ofEquiv e).flagSchemeHom q) :=
  (ofEquiv e).isIso_flagSchemeHom q Function.bijective_id

end IsBaseChange

end

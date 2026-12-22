/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Pushing functor cohomology along linear maps on tensor coefficients

For a functor `Φ : C ⥤ ModuleCat S` over a commutative ring `S` and an `S`-module `M`,
`CategoryTheory.Functor.tensorCoeff Φ M : C ⥤ AddCommGrpCat` sends `c` to `M ⊗[S] Φ(c)`. An
`S`-linear map `f : M →ₗ[S] M'` induces `CategoryTheory.Functor.tensorCoeffMap Φ f` objectwise
by `f ⊗ id`, and hence a push-forward homomorphism
`CategoryTheory.Functor.tensorPush K Φ n f : Extⁿ(K, M ⊗ Φ) →+ Extⁿ(K, M' ⊗ Φ)`.

## Main definitions and results

* `CategoryTheory.Functor.tensorCoeff`, `CategoryTheory.Functor.tensorCoeff_map_tmul`: the
  coefficient functor `c ↦ M ⊗[S] Φ(c)` and its action on pure tensors.
* `CategoryTheory.Functor.tensorCoeffMap`, `CategoryTheory.Functor.coe_tensorCoeffMap_app`,
  `CategoryTheory.Functor.tensorCoeffMap_app_tmul`, `CategoryTheory.Functor.tensorCoeffMap_id`,
  `CategoryTheory.Functor.tensorCoeffMap_comp`, `CategoryTheory.Functor.tensorCoeffMap_zero`,
  `CategoryTheory.Functor.tensorCoeffMap_add`: the induced natural transformation
  `M ⊗ Φ ⟶ M' ⊗ Φ`, its components, functoriality, and additivity.
* `CategoryTheory.Functor.moduleCoeffIsoTensorCoeffSelf`: the underlying additive groups of `Φ`
  are the coefficients `S ⊗[S] Φ`, by `x ↦ 1 ⊗ x`.
* `CategoryTheory.Functor.isIso_tensorCoeffMap_of_bijective`,
  `CategoryTheory.Functor.shortExact_tensorCoeffMap`: objectwise bijectivity yields an
  isomorphism; exactness of `M → M' → M'' → 0` with objectwise injectivity of `f ⊗ Φ(c)` yields
  a short exact sequence of coefficient functors.
* `CategoryTheory.Functor.epi_kernel_lift_tensorCoeffMap`: for `M → M' → M'' → 0` exact,
  `M ⊗ Φ` maps onto the kernel of `M' ⊗ Φ → M'' ⊗ Φ`.
* `CategoryTheory.Functor.tensorPush`, `CategoryTheory.Functor.tensorPush_apply`,
  `CategoryTheory.Functor.tensorPush_id`, `CategoryTheory.Functor.tensorPush_comp`,
  `CategoryTheory.Functor.tensorPush_bijective_of_bijective`,
  `CategoryTheory.Functor.tensorPush_injective_of_exact`: the biadditive push-forward on `Ext`,
  bijectivity from objectwise bijectivity of `f ⊗ Φ(c)`, and injectivity from exactness of
  `M → M' → M'' → 0`, objectwise injectivity of `f ⊗ Φ(c)`, and vanishing of
  `Extᵐ(K, M'' ⊗ Φ)` for `m + 1 = n`.
* `CategoryTheory.Functor.tensorPush_injective_of_exact_of_forall`: the same injectivity when
  `f ⊗ Φ(c)` is injective only on the objects `c` that the source `N` sees.

* `CategoryTheory.Functor.coe_tensorCoeff_map`, `CategoryTheory.Functor.isIso_tensorCoeff_map_iff`:
  the coefficient functor sends `u` to `M ⊗ Φ(u)`, so a map of tensor coefficients is an
  isomorphism exactly when `M ⊗ Φ(u)` is bijective.
* `CategoryTheory.Functor.subsingleton_ext_tensorCoeff_pi`: vanishing of `Extⁿ(K, M ⊗ Φ)` passes to
  finite products of modules `M`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit `cf8d57980d5`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (declarations `New.Variety.tensorCoeffMap`, `New.Variety.tensorPush`,
  `New.Variety.tensorPush_apply`, `New.Variety.tensorPush_comp`,
  `New.Variety.eq_of_tensorPush_eq`, `New.Variety.tensorPush_quotient_ne_zero`).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Sections 2.6 and 3.4.
-/

public section

open CategoryTheory Abelian TensorProduct

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {S : Type w} [CommRing S]

/-- For a functor `Φ : C ⥤ ModuleCat S` and an `S`-module `M`, the coefficient functor
`c ↦ M ⊗[S] Φ(c)` into abelian groups. -/
@[expose] noncomputable def tensorCoeff (Φ : C ⥤ ModuleCat.{w} S) (M : Type w) [AddCommGroup M]
    [Module S M] : C ⥤ AddCommGrpCat.{w} :=
  Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M) ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}

@[simp]
lemma tensorCoeff_map_tmul (Φ : C ⥤ ModuleCat.{w} S) {M : Type w} [AddCommGroup M] [Module S M]
    {c d : C} (u : c ⟶ d) (m : M) (x : Φ.obj c) :
    (tensorCoeff Φ M).map u (m ⊗ₜ[S] x) = m ⊗ₜ[S] (Φ.map u) x := by
  exact LinearMap.lTensor_tmul M (Φ.map u).hom m x

/-- `(tensorCoeff Φ M).map u` acts as `(Φ.map u).hom.lTensor M`. -/
lemma coe_tensorCoeff_map (Φ : C ⥤ ModuleCat.{w} S) (M : Type w) [AddCommGroup M] [Module S M]
    {c d : C} (u : c ⟶ d) : ⇑((tensorCoeff Φ M).map u) = ⇑((Φ.map u).hom.lTensor M) := by
  -- `tensorCoeff Φ M` is `Φ ⋙ tensorLeft M ⋙ forget₂`, which sends `u` to `M ◁ Φ.map u`, whose
  -- underlying map is `lTensor`.
  rfl

/-- `(tensorCoeff Φ M).map u` is an isomorphism exactly when `M ⊗ Φ(u)` is bijective. -/
lemma isIso_tensorCoeff_map_iff (Φ : C ⥤ ModuleCat.{w} S) (M : Type w) [AddCommGroup M]
    [Module S M] {c d : C} (u : c ⟶ d) :
    IsIso ((tensorCoeff Φ M).map u) ↔ Function.Bijective ((Φ.map u).hom.lTensor M) := by
  rw [ConcreteCategory.isIso_iff_bijective, coe_tensorCoeff_map]
  -- The two sides differ only in the instance paths of the module structures on `M ⊗ Φ(c)` and
  -- `M ⊗ Φ(d)`, which agree after unfolding `ModuleCat`.
  exact Iff.rfl

/-- The underlying additive groups of `Φ` are the coefficients `S ⊗[S] Φ`. -/
noncomputable def moduleCoeffIsoTensorCoeffSelf (Φ : C ⥤ ModuleCat.{w} S) :
    moduleCoeff Φ ≅ tensorCoeff Φ S :=
  isoWhiskerRight (Φ.rightUnitor.symm ≪≫
    isoWhiskerLeft Φ (MonoidalCategory.leftUnitorNatIso (ModuleCat.{w} S)).symm)
    (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w})

/-- The component of `moduleCoeffIsoTensorCoeffSelf Φ` at `c` sends `x` to `1 ⊗ x`. -/
@[simp]
lemma moduleCoeffIsoTensorCoeffSelf_hom_app_apply (Φ : C ⥤ ModuleCat.{w} S) (c : C)
    (x : Φ.obj c) :
    dsimp% only [Functor.comp_obj, ModuleCat.forget₂_obj]
    (moduleCoeffIsoTensorCoeffSelf Φ).hom.app c x = (1 : S) ⊗ₜ[S] x :=
  (rfl)

/-- The component of the inverse of `moduleCoeffIsoTensorCoeffSelf Φ` at `c` sends `a ⊗ x` to
`a • x`. -/
@[simp]
lemma moduleCoeffIsoTensorCoeffSelf_inv_app_tmul (Φ : C ⥤ ModuleCat.{w} S) (c : C) (a : S)
    (x : Φ.obj c) :
    dsimp% only [Functor.comp_obj, ModuleCat.forget₂_obj]
    (moduleCoeffIsoTensorCoeffSelf Φ).inv.app c (a ⊗ₜ[S] x) = a • x :=
  (rfl)

variable {M M' M'' : Type w} [AddCommGroup M] [Module S M]
  [AddCommGroup M'] [Module S M'] [AddCommGroup M''] [Module S M'']

/-- The natural transformation `M ⊗ Φ ⟶ M' ⊗ Φ` induced by an `S`-linear map `f : M →ₗ[S] M'`. -/
noncomputable def tensorCoeffMap (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') :
    tensorCoeff Φ M ⟶ tensorCoeff Φ M' :=
  Functor.whiskerLeft Φ
    (Functor.whiskerRight ((MonoidalCategory.tensoringLeft (ModuleCat.{w} S)).map
      (ModuleCat.ofHom f)) (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))

/-- The component of `tensorCoeffMap Φ f` at `c` acts as `f.rTensor (Φ.obj c)`. -/
lemma coe_tensorCoeffMap_app (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') (c : C) :
    ⇑((tensorCoeffMap Φ f).app c) = ⇑(f.rTensor (Φ.obj c)) := by
  rfl

@[simp]
lemma tensorCoeffMap_app_tmul (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') (c : C)
    (m : M) (x : Φ.obj c) :
    (tensorCoeffMap Φ f).app c (m ⊗ₜ[S] x) = f m ⊗ₜ[S] x := by
  rw [coe_tensorCoeffMap_app]
  exact LinearMap.rTensor_tmul (Φ.obj c) f x m

@[simp]
lemma tensorCoeffMap_id (Φ : C ⥤ ModuleCat.{w} S) :
    tensorCoeffMap Φ (LinearMap.id : M →ₗ[S] M) = 𝟙 (tensorCoeff Φ M) := by
  simp [tensorCoeffMap, tensorCoeff]

@[simp]
lemma tensorCoeffMap_comp (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M') (g : M' →ₗ[S] M'') :
    tensorCoeffMap Φ (g ∘ₗ f) = tensorCoeffMap Φ f ≫ tensorCoeffMap Φ g := by
  simp [tensorCoeffMap, tensorCoeff]

@[simp]
lemma tensorCoeffMap_zero (Φ : C ⥤ ModuleCat.{w} S) :
    tensorCoeffMap Φ (0 : M →ₗ[S] M') = 0 := by
  ext c; simp [tensorCoeffMap]; rfl

@[simp]
lemma tensorCoeffMap_add (Φ : C ⥤ ModuleCat.{w} S) (f g : M →ₗ[S] M') :
    tensorCoeffMap Φ (f + g) = tensorCoeffMap Φ f + tensorCoeffMap Φ g := by
  ext c; simp [tensorCoeffMap]; rfl

/-- If `f ⊗ id` is bijective on `M ⊗[S] Φ(c)` for every object `c`, then `tensorCoeffMap Φ f` is
an isomorphism of functors. -/
lemma isIso_tensorCoeffMap_of_bijective (Φ : C ⥤ ModuleCat.{w} S) (f : M →ₗ[S] M')
    (hf : ∀ c : C, Function.Bijective (f.rTensor (Φ.obj c))) :
    IsIso (tensorCoeffMap Φ f) := by
  have (c : C) : IsIso ((tensorCoeffMap Φ f).app c) := by
    rw [ConcreteCategory.isIso_iff_bijective, coe_tensorCoeffMap_app]
    exact hf c
  exact NatIso.isIso_of_isIso_app (tensorCoeffMap Φ f)

/-- If `M → M' → M'' → 0` is exact via `f` and `g`, and `f ⊗ id` is injective on `M ⊗[S] Φ(c)` for
every object `c`, then `0 → M ⊗ Φ → M' ⊗ Φ → M'' ⊗ Φ → 0` is short exact. -/
lemma shortExact_tensorCoeffMap (Φ : C ⥤ ModuleCat.{w} S) {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}
    (h_exact : Function.Exact f g) (h_surj : Function.Surjective g)
    (h_inj : ∀ c : C, Function.Injective (f.rTensor (Φ.obj c))) :
    (ShortComplex.mk (tensorCoeffMap Φ f) (tensorCoeffMap Φ g) (by
      rw [← tensorCoeffMap_comp, h_exact.linearMap_comp_eq_zero,
        tensorCoeffMap_zero])).ShortExact := by
  refine ShortComplex.shortExact_of_forall_function_exact
    (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_)
  · dsimp only
    rw [coe_tensorCoeffMap_app]
    exact h_inj c
  · dsimp only
    rw [coe_tensorCoeffMap_app, coe_tensorCoeffMap_app]
    exact rTensor_exact (Φ.obj c) h_exact h_surj
  · dsimp only
    rw [coe_tensorCoeffMap_app]
    exact LinearMap.rTensor_surjective (Φ.obj c) h_surj

/-- If `M → M' → M'' → 0` is exact via `f` and `g`, then `M ⊗ Φ` maps onto the kernel of
`M' ⊗ Φ → M'' ⊗ Φ`. -/
lemma epi_kernel_lift_tensorCoeffMap (Φ : C ⥤ ModuleCat.{w} S) {f : M →ₗ[S] M'}
    {g : M' →ₗ[S] M''} (h_exact : Function.Exact f g) (h_surj : Function.Surjective g)
    (w : tensorCoeffMap Φ f ≫ tensorCoeffMap Φ g = 0) :
    Epi (Limits.kernel.lift (tensorCoeffMap Φ g) (tensorCoeffMap Φ f) w) := by
  let β := tensorCoeffMap Φ g
  let α' : tensorCoeff Φ M ⟶ Limits.kernel β := Limits.kernel.lift β (tensorCoeffMap Φ f) w
  have hι (c : C) : Function.Injective ((Limits.kernel.ι β).app c) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have hα' (c : C) (x) : (Limits.kernel.ι β).app c (α'.app c x) = (tensorCoeffMap Φ f).app c x := by
    rw [← NatTrans.comp_app_apply, Limits.kernel.lift_ι]
  -- By right exactness of `⊗ Φ(c)` the kernel of `β` is the image of `f ⊗ Φ(c)`.
  have (c : C) : Epi (α'.app c) := (AddCommGrpCat.epi_iff_surjective _).2 fun y ↦ by
    have hy : β.app c ((Limits.kernel.ι β).app c y) = 0 := by
      rw [← NatTrans.comp_app_apply, Limits.kernel.condition, NatTrans.app_zero,
        AddCommGrpCat.zero_apply]
    rw [coe_tensorCoeffMap_app] at hy
    obtain ⟨x, hx⟩ := (rTensor_exact (Φ.obj c) h_exact h_surj _).1 hy
    exact ⟨x, hι c ((hα' c x).trans (by rw [coe_tensorCoeffMap_app]; exact hx))⟩
  exact NatTrans.epi_of_epi_app α'

section Ext

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- The biadditive push-forward map sending an `S`-linear map `f : M →ₗ[S] M'` to the induced
homomorphism `Extⁿ(K, M ⊗ Φ) →+ Extⁿ(K, M' ⊗ Φ)`. -/
noncomputable def tensorPush (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    (M →ₗ[S] M') →+ Ext.{t} K (tensorCoeff Φ M) n →+ Ext.{t} K (tensorCoeff Φ M') n where
  toFun f := (Ext.mk₀ (tensorCoeffMap Φ f)).postcomp K (add_zero n)
  map_zero' := by ext x; simp [tensorCoeffMap_zero]
  map_add' f g := by ext x; simp [tensorCoeffMap_add, Ext.mk₀_add]

lemma tensorPush_apply (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ)
    (f : M →ₗ[S] M') (x : Ext.{t} K (tensorCoeff Φ M) n) :
    tensorPush K Φ n f x = x.comp (Ext.mk₀ (tensorCoeffMap Φ f)) (add_zero n) := by
  rfl

@[simp]
lemma tensorPush_id (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ)
    (x : Ext.{t} K (tensorCoeff Φ M) n) :
    tensorPush K Φ n (LinearMap.id : M →ₗ[S] M) x = x := by
  simp [tensorPush_apply]

@[simp]
lemma tensorPush_comp (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ)
    (f : M →ₗ[S] M') (g : M' →ₗ[S] M'') (x : Ext.{t} K (tensorCoeff Φ M) n) :
    tensorPush K Φ n (g ∘ₗ f) x = tensorPush K Φ n g (tensorPush K Φ n f x) := by
  simp [tensorPush_apply, Ext.comp_assoc _ _ _ (add_zero n) (zero_add 0) (add_zero n)]

/-- If `f ⊗ id` is bijective on `M ⊗[S] Φ(c)` for every object `c`, then `tensorPush K Φ n f` is
bijective in every degree `n`. -/
lemma tensorPush_bijective_of_bijective (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S)
    (n : ℕ) (f : M →ₗ[S] M') (hf : ∀ c : C, Function.Bijective (f.rTensor (Φ.obj c))) :
    Function.Bijective (tensorPush K Φ n f) := by
  have := isIso_tensorCoeffMap_of_bijective Φ f hf
  have h : ⇑(tensorPush K Φ n f) =
      ⇑(TauCeti.extAddEquivOfIso (Iso.refl K) (asIso (tensorCoeffMap Φ f)) n) := by
    ext x
    simp [tensorPush_apply]
  rw [h]
  exact (TauCeti.extAddEquivOfIso (Iso.refl K) (asIso (tensorCoeffMap Φ f)) n).bijective

/-- If `Extⁿ(K, M i ⊗ Φ)` is zero for each `i` in a finite set, then so is
`Extⁿ(K, (Π i, M i) ⊗ Φ)`. -/
lemma subsingleton_ext_tensorCoeff_pi
    (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) {I : Type w} [Finite I]
    (M : I → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)]
    (h : ∀ i, Subsingleton (Ext.{t} K (tensorCoeff Φ (M i)) n)) :
    Subsingleton (Ext.{t} K (tensorCoeff Φ (Π i, M i)) n) := by
  classical
  have := Fintype.ofFinite I
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  rw [← tensorPush_id K Φ n x, ← LinearMap.lsum_single (R := S) (φ := M) (S := S),
    LinearMap.lsum_apply, _root_.map_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [tensorPush_comp, Subsingleton.elim (tensorPush K Φ n (LinearMap.proj i) x) 0,
    _root_.map_zero]

/-- If `M → M' → M'' → 0` is exact via `f` and `g`, `f ⊗ id` is injective on `M ⊗[S] Φ(c)` for
every object `c`, and `Extᵐ(K, M'' ⊗ Φ)` is subsingleton whenever `m + 1 = n`, then
`tensorPush K Φ n f` is injective (unconditionally for `n = 0`). -/
lemma tensorPush_injective_of_exact (K : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S)
    {n : ℕ} {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''} (h_exact : Function.Exact f g)
    (h_surj : Function.Surjective g) (h_inj : ∀ c : C, Function.Injective (f.rTensor (Φ.obj c)))
    (h_vanish : ∀ m, m + 1 = n → Subsingleton (Ext.{t} K (tensorCoeff Φ M'') m)) :
    Function.Injective (tensorPush K Φ n f) := by
  have hS := shortExact_tensorCoeffMap Φ h_exact h_surj h_inj
  cases n with
  | zero =>
    have := hS.mono_f
    exact Ext.postcomp_mk₀_injective_of_mono K (tensorCoeffMap Φ f)
  | succ m =>
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ K hS x hx rfl
    have := h_vanish m rfl
    rw [Subsingleton.elim z 0, Ext.zero_comp]

/-- Let `N` be such that `Extⁿ(N, H) = 0` for all `n` whenever `H` vanishes on the objects
satisfying `Q`. If `M → M' → M'' → 0` is exact via `f` and `g`, `f ⊗ id` is injective on
`M ⊗[S] Φ(c)` for every `c` satisfying `Q`, and `Extᵐ(N, M'' ⊗ Φ) = 0` whenever `m + 1 = n`, then
`tensorPush N Φ n f` is injective. -/
lemma tensorPush_injective_of_exact_of_forall (N : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S)
    (Q : ObjectProperty C)
    (hNQ : ∀ H : C ⥤ AddCommGrpCat.{w}, (∀ c, Q c → Subsingleton (H.obj c)) →
      ∀ n, Subsingleton (Ext.{t} N H n))
    {n : ℕ} {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''} (h_exact : Function.Exact f g)
    (h_surj : Function.Surjective g)
    (h_inj : ∀ c, Q c → Function.Injective (f.rTensor (Φ.obj c)))
    (h_vanish : ∀ m, m + 1 = n → Subsingleton (Ext.{t} N (tensorCoeff Φ M'') m)) :
    Function.Injective (tensorPush N Φ n f) := by
  let α := tensorCoeffMap Φ f
  let β := tensorCoeffMap Φ g
  have hαβ : α ≫ β = 0 := by
    rw [← tensorCoeffMap_comp, h_exact.linearMap_comp_eq_zero, tensorCoeffMap_zero]
  have (c : C) : Epi (β.app c) := (AddCommGrpCat.epi_iff_surjective _).2 <| by
    rw [coe_tensorCoeffMap_app]
    exact LinearMap.rTensor_surjective _ h_surj
  have : Epi β := NatTrans.epi_of_epi_app β
  -- `α` factors as `α' : M ⊗ Φ ⟶ ker β` followed by the inclusion `ι` of `ker β`.
  let α' : tensorCoeff Φ M ⟶ Limits.kernel β := Limits.kernel.lift β α hαβ
  have hα' (c : C) (x) : (Limits.kernel.ι β).app c (α'.app c x) = α.app c x := by
    rw [← NatTrans.comp_app_apply, Limits.kernel.lift_ι]
  have : Epi α' := epi_kernel_lift_tensorCoeffMap Φ h_exact h_surj hαβ
  -- The kernel of `α'` vanishes on `Q`, where `α` is injective.
  have hK := hNQ (Limits.kernel α') (fun c hc ↦ ⟨fun y y' ↦ (AddCommGrpCat.mono_iff_injective _).1
    (inferInstance : Mono ((Limits.kernel.ι α').app c)) <| by
      have h0 (z) : α'.app c ((Limits.kernel.ι α').app c z) = 0 := by
        rw [← NatTrans.comp_app_apply, Limits.kernel.condition, NatTrans.app_zero,
          AddCommGrpCat.zero_apply]
      have hinj : Function.Injective (α'.app c) := fun x x' hx ↦ h_inj c hc <| by
        have h := (hα' c x).symm.trans
          ((congrArg ((Limits.kernel.ι β).app c) hx).trans (hα' c x'))
        rwa [coe_tensorCoeffMap_app] at h
      exact hinj (by rw [h0, h0])⟩)
  have hS := TauCeti.kernelSequence_shortExact α'
  have hS' := TauCeti.kernelSequence_shortExact β
  have hfac (x : Ext.{t} N (tensorCoeff Φ M) n) :
      tensorPush N Φ n f x =
        (x.comp (Ext.mk₀ α') (add_zero n)).comp (Ext.mk₀ (Limits.kernel.ι β)) (add_zero n) := by
    rw [tensorPush_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Limits.kernel.lift_ι]
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  rw [hfac] at hx
  -- Postcomposition with `ι` is injective below the vanishing of `Extⁿ⁻¹(N, M'' ⊗ Φ)`.
  have hx' : x.comp (Ext.mk₀ α') (add_zero n) = 0 := by
    cases n with
    | zero =>
      refine Ext.postcomp_mk₀_injective_of_mono N (Limits.kernel.ι β) ?_
      rw [map_zero]
      exact hx
    | succ m =>
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ N hS' _ hx rfl
      have : Subsingleton (Ext.{t} N (ShortComplex.kernelSequence β).X₃ m) := h_vanish m rfl
      rw [← hz, Subsingleton.elim z 0]
      exact Ext.zero_comp _ _ _ _ _
  -- Postcomposition with `α'` is injective, as `Extⁿ(N, ker α') = 0`.
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₂ N hS x hx'
  have : Subsingleton (Ext.{t} N (ShortComplex.kernelSequence α').X₁ n) := hK n
  rw [← hz, Subsingleton.elim z 0]
  exact Ext.zero_comp _ _ _ _ _

end Ext

end CategoryTheory.Functor

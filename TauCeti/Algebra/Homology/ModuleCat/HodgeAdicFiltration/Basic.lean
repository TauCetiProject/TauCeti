/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.QuotSMulTop
public import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# The Hodge filtration combined with an adic filtration

Let `R` be a commutative ring, `f ∈ R` and `C` a `ℤ`-graded cochain complex of `R`-modules. The
*Hodge-adic filtration* of `C` is the decreasing filtration whose step `Fⁱ C`, `i ∈ ℤ`, is the
subcomplex with the term `f ^ max (i - n) 0 • Cⁿ` in degree `n`:

`⋯ ⟶ f ^ i C⁰ ⟶ f ^ (i - 1) C¹ ⟶ ⋯ ⟶ f Cⁱ⁻¹ ⟶ Cⁱ ⟶ Cⁱ⁺¹ ⟶ ⋯`

It combines the Hodge filtration, given by the brutal truncations of `C`, with the `f`-adic one.
Multiplication by `f` maps `Fⁱ C` into `Fⁱ⁺¹ C`. If `f` acts as zero on `C`, then `Fⁱ C` is the
brutal truncation of `C` in degrees at least `i`, so the filtration is the Hodge filtration.

If `f` is a nonzerodivisor on the terms of `C`, the filtration deforms the Hodge filtration of the
reduction `C / f`: multiplication by `f` and the projection form a short exact sequence
`0 ⟶ Fⁱ C ⟶ Fⁱ⁺¹ C ⟶ Fⁱ⁺¹ (C / f) ⟶ 0`, whose last term is a step of the Hodge filtration. For
`f = q - 1` and the `q`-de Rham complex of a framed algebra this is the coordinate `q`-Hodge
filtration.

## Main definitions

* `CochainComplex.hodgeAdicSubmodule C f i n`: the submodule `f ^ max (i - n) 0 • Cⁿ` of `Cⁿ`.
* `CochainComplex.hodgeAdicFiltration C f i`: the step `Fⁱ C`, with its inclusion
  `CochainComplex.hodgeAdicFiltrationι` into `C`.
* `CochainComplex.hodgeAdicFiltrationIsoStupidTrunc`: if `f` acts as zero on `C`, then `Fⁱ C` is
  isomorphic to the brutal truncation of `C` in degrees at least `i`.
* `CochainComplex.hodgeAdicFiltrationLE`: the inclusion `Fⁱ C ⟶ Fʲ C` for `j ≤ i`.
* `CochainComplex.hodgeAdicFiltrationSMul`: multiplication by `f` as a map `Fⁱ C ⟶ Fʲ C` for
  `j ≤ i + 1`.
* `CochainComplex.hodgeAdicFiltrationMap`: the map `Fⁱ C ⟶ Fⁱ D` induced by a cochain map.
* `CochainComplex.hodgeAdicFiltrationFunctor`: the filtration as a functor of `C` with values in
  decreasing sequences of complexes.

## Main results

* `CochainComplex.isIso_hodgeAdicFiltrationι_f`: `Fⁱ C` is `C` in the degrees `n ≥ i`.
* `CochainComplex.isStrictlyGE_hodgeAdicFiltration`: if `f` acts as zero on `C`, then `Fⁱ C`
  vanishes in the degrees `n < i`.
* `CochainComplex.shortExact_hodgeAdicFiltration`: the short exact sequence
  `0 ⟶ Fⁱ C ⟶ Fⁱ⁺¹ C ⟶ Fⁱ⁺¹ D ⟶ 0` for a surjection `C ⟶ D` with kernel `f C`, if `f` is a
  nonzerodivisor on the terms of `C`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 3.12.
-/

public section

open CategoryTheory
open scoped Pointwise

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R]

section Submodule

variable (C : CochainComplex (ModuleCat.{v} R) ℤ) (f : R)

/-- The term `f ^ max (i - n) 0 • Cⁿ` in degree `n` of step `i` of the Hodge-adic filtration. -/
def hodgeAdicSubmodule (i n : ℤ) : Submodule R (C.X n) :=
  f ^ (i - n).toNat • ⊤

lemma hodgeAdicSubmodule_def (i n : ℤ) : C.hodgeAdicSubmodule f i n = f ^ (i - n).toNat • ⊤ :=
  (rfl)

variable {C f}

@[simp]
lemma mem_hodgeAdicSubmodule_iff {i n : ℤ} {x : C.X n} :
    x ∈ C.hodgeAdicSubmodule f i n ↔ ∃ y, f ^ (i - n).toNat • y = x := by
  simp [hodgeAdicSubmodule_def]

/-- In the degrees `n ≥ i`, step `i` is everything. -/
lemma hodgeAdicSubmodule_eq_top {i n : ℤ} (h : i ≤ n) : C.hodgeAdicSubmodule f i n = ⊤ := by
  rw [hodgeAdicSubmodule_def, Int.toNat_of_nonpos (by lia), pow_zero, one_smul]

/-- If `f` acts as zero on `Cⁿ`, step `i` vanishes in degree `n < i`. -/
lemma hodgeAdicSubmodule_eq_bot {i n : ℤ} (hf : ∀ x : C.X n, f • x = 0) (h : n < i) :
    C.hodgeAdicSubmodule f i n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := mem_hodgeAdicSubmodule_iff.1 hx
  rw [← Nat.sub_add_cancel (by lia : 1 ≤ (i - n).toNat), pow_succ', mul_smul, hf]

variable (C f) in
/-- The Hodge-adic filtration is decreasing. -/
lemma hodgeAdicSubmodule_antitone (n : ℤ) : Antitone fun i ↦ C.hodgeAdicSubmodule f i n :=
  fun _ _ h ↦ by
    simpa only [hodgeAdicSubmodule_def] using
      Submodule.pow_smul_antitone ⊤ (Int.toNat_le_toNat (by lia))

/-- Multiplication by `f` raises the Hodge-adic filtration by one. -/
lemma smul_mem_hodgeAdicSubmodule {i j n : ℤ} (h : j ≤ i + 1) {x : C.X n}
    (hx : x ∈ C.hodgeAdicSubmodule f i n) : f • x ∈ C.hodgeAdicSubmodule f j n := by
  obtain ⟨y, rfl⟩ := mem_hodgeAdicSubmodule_iff.1 hx
  rw [smul_smul, ← pow_succ', hodgeAdicSubmodule_def]
  exact Submodule.pow_smul_antitone ⊤ (by lia : (j - n).toNat ≤ (i - n).toNat + 1)
    (Submodule.smul_mem_pointwise_smul y _ ⊤ trivial)

/-- The differential of `C` preserves the Hodge-adic filtration. -/
lemma d_mem_hodgeAdicSubmodule {i m : ℤ} (n : ℤ) {x : C.X m} (hx : x ∈ C.hodgeAdicSubmodule f i m) :
    C.d m n x ∈ C.hodgeAdicSubmodule f i n := by
  by_cases hmn : m + 1 = n
  · obtain ⟨y, rfl⟩ := mem_hodgeAdicSubmodule_iff.1 hx
    rw [map_smul, hodgeAdicSubmodule_def]
    exact Submodule.pow_smul_antitone ⊤ (Int.toNat_le_toNat (by lia : i - n ≤ i - m))
      (Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial)
  · simp [C.shape m n hmn]

/-- Cochain maps preserve the Hodge-adic filtration. -/
lemma map_mem_hodgeAdicSubmodule {D : CochainComplex (ModuleCat.{v} R) ℤ} (φ : C ⟶ D) {i n : ℤ}
    {x : C.X n} (hx : x ∈ C.hodgeAdicSubmodule f i n) : φ.f n x ∈ D.hodgeAdicSubmodule f i n := by
  obtain ⟨y, rfl⟩ := mem_hodgeAdicSubmodule_iff.1 hx
  exact mem_hodgeAdicSubmodule_iff.2 ⟨φ.f n y, (map_smul _ _ _).symm⟩

end Submodule

section Filtration

variable (C : CochainComplex (ModuleCat.{v} R) ℤ) (f : R)

/-- Step `i` of the **Hodge-adic filtration** of a cochain complex `C` of `R`-modules: the
subcomplex with the term `f ^ max (i - n) 0 • Cⁿ` in degree `n`.

The body is exposed so that the term of degree `n` is, definitionally, the submodule
`C.hodgeAdicSubmodule f i n` of `Cⁿ`. -/
@[expose] noncomputable def hodgeAdicFiltration (i : ℤ) : CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (C.hodgeAdicSubmodule f i n)
  d m n := ModuleCat.ofHom ((C.d m n).hom.restrict fun _ ↦ d_mem_hodgeAdicSubmodule n)
  -- In `shape` and `d_comp_d'`, the maps are restrictions of maps of `C`, so their values are equal
  -- by definition to values of these maps. `rw` cannot evaluate the composites,
  -- since the terms of the complex are submodules only after unfolding it.
  shape m n h := by
    ext x : 2
    exact Subtype.ext (congrArg (fun φ : C.X m ⟶ C.X n ↦ φ x.val) (C.shape m n h))
  d_comp_d' k m n _ _ := by
    ext x : 2
    exact Subtype.ext (C.d_comp_d_apply k m n x.val)

variable {C f} in
/-- The differential of `Fⁱ C` is the differential of `C`. -/
@[simp]
lemma hodgeAdicFiltration_d_apply_val {i m n : ℤ} (x : C.hodgeAdicSubmodule f i m) :
    Subtype.val ((C.hodgeAdicFiltration f i).d m n x) = C.d m n x.val :=
  (rfl)

@[simp]
lemma hodgeAdicFiltration_X_zero_val {i n : ℤ} :
    Subtype.val (0 : (C.hodgeAdicFiltration f i).X n) = 0 :=
  (rfl)

/-- The inclusion of `Fⁱ C` into `C`. -/
noncomputable def hodgeAdicFiltrationι (i : ℤ) : C.hodgeAdicFiltration f i ⟶ C where
  f n := ModuleCat.ofHom (C.hodgeAdicSubmodule f i n).subtype
  comm' _ _ _ := rfl

variable {C f} in
@[simp]
lemma hodgeAdicFiltrationι_f_apply {i n : ℤ} (x : C.hodgeAdicSubmodule f i n) :
    (C.hodgeAdicFiltrationι f i).f n x = x.val :=
  (rfl)

instance (i : ℤ) : Mono (C.hodgeAdicFiltrationι f i) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective

/-- The image of `Fⁱ C` in `Cⁿ` is `f ^ max (i - n) 0 • Cⁿ`. -/
@[simp]
lemma range_hodgeAdicFiltrationι_f (i n : ℤ) :
    LinearMap.range ((C.hodgeAdicFiltrationι f i).f n).hom = C.hodgeAdicSubmodule f i n :=
  Submodule.range_subtype _

/-- **`Fⁱ C` is `C` in the degrees `n ≥ i`.** -/
lemma isIso_hodgeAdicFiltrationι_f {i n : ℤ} (h : i ≤ n) :
    IsIso ((C.hodgeAdicFiltrationι f i).f n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 ⟨Subtype.val_injective,
    fun x ↦ ⟨⟨x, (hodgeAdicSubmodule_eq_top h).ge Submodule.mem_top⟩, rfl⟩⟩

/-- If `C` is concentrated in degrees at least `m`, the steps `Fⁱ C` with `i ≤ m` are `C`. -/
lemma isIso_hodgeAdicFiltrationι {i : ℤ} (m : ℤ) [C.IsStrictlyGE m] (h : i ≤ m) :
    IsIso (C.hodgeAdicFiltrationι f i) := by
  have (n : ℤ) : IsIso ((C.hodgeAdicFiltrationι f i).f n) := by
    rcases le_or_gt m n with hn | hn
    · exact isIso_hodgeAdicFiltrationι_f C f (h.trans hn)
    · have := ModuleCat.isZero_iff_subsingleton.1 (C.isZero_of_isStrictlyGE m n hn)
      exact (ConcreteCategory.isIso_iff_bijective _).2
        ⟨Subtype.val_injective, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable {C f} in
/-- **The Hodge filtration.** If `f` acts as zero on `C` in the degrees `n < i`, then `Fⁱ C`
vanishes in these degrees. So it is the brutal truncation of `C` in degrees at least `i`
(`CochainComplex.hodgeAdicFiltrationIsoStupidTrunc`). -/
lemma isStrictlyGE_hodgeAdicFiltration {i : ℤ} (hf : ∀ n < i, ∀ x : C.X n, f • x = 0) :
    (C.hodgeAdicFiltration f i).IsStrictlyGE i :=
  (isStrictlyGE_iff _ _).2 fun n hn ↦
    have : Subsingleton (C.hodgeAdicSubmodule f i n) := by
      rw [hodgeAdicSubmodule_eq_bot (hf n hn) hn]
      infer_instance
    ModuleCat.isZero_of_subsingleton (ModuleCat.of R (C.hodgeAdicSubmodule f i n))

variable {C f} in
/-- If `f` acts as zero on `C` in the degrees `n < i`, then `Fⁱ C` is the brutal truncation of `C`
in degrees at least `i`. -/
noncomputable def hodgeAdicFiltrationIsoStupidTrunc {i : ℤ}
    (hf : ∀ n < i, ∀ x : C.X n, f • x = 0) :
    C.hodgeAdicFiltration f i ≅ C.stupidTrunc (ComplexShape.embeddingUpIntGE i) :=
  have := isStrictlyGE_hodgeAdicFiltration hf
  have (n : ℤ) : IsIso ((HomologicalComplex.stupidTruncMap (C.hodgeAdicFiltrationι f i)
      (ComplexShape.embeddingUpIntGE i)).f n) := by
    by_cases hn : ∃ k, (ComplexShape.embeddingUpIntGE i).f k = n
    · obtain ⟨k, hk⟩ := hn
      have := isIso_hodgeAdicFiltrationι_f C f (i := i) (n := n) (by simp at hk; lia)
      rw [← isIso_comp_right_iff _ (C.stupidTruncXIso _ hk).hom,
        HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom]
      infer_instance
    · have h (K : CochainComplex (ModuleCat.{v} R) ℤ) :=
        K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE i) n (not_exists.1 hn)
      exact (h _).isIso (h _) _
  have := HomologicalComplex.Hom.isIso_of_components (HomologicalComplex.stupidTruncMap
    (C.hodgeAdicFiltrationι f i) (ComplexShape.embeddingUpIntGE i))
  (asIso ((C.hodgeAdicFiltration f i).ιStupidTrunc (ComplexShape.embeddingUpIntGE i))).symm ≪≫
    asIso (HomologicalComplex.stupidTruncMap (C.hodgeAdicFiltrationι f i) _)

/-- The isomorphism with the brutal truncation is compatible with the inclusions into `C`. -/
@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationIsoStupidTrunc_hom_ι {i : ℤ} (hf : ∀ n < i, ∀ x : C.X n, f • x = 0) :
    (hodgeAdicFiltrationIsoStupidTrunc hf).hom ≫ C.ιStupidTrunc _ =
      C.hodgeAdicFiltrationι f i := by
  simp [hodgeAdicFiltrationIsoStupidTrunc]

/-- The inclusion `Fⁱ C ⟶ Fʲ C` for `j ≤ i`. -/
noncomputable def hodgeAdicFiltrationLE {i j : ℤ} (h : j ≤ i) :
    C.hodgeAdicFiltration f i ⟶ C.hodgeAdicFiltration f j where
  f n := ModuleCat.ofHom (Submodule.inclusion (C.hodgeAdicSubmodule_antitone f n h))
  comm' _ _ _ := rfl

variable {C f} in
@[simp]
lemma hodgeAdicFiltrationLE_f_apply_val {i j : ℤ} (h : j ≤ i) {n : ℤ}
    (x : C.hodgeAdicSubmodule f i n) :
    Subtype.val ((C.hodgeAdicFiltrationLE f h).f n x) = x.val :=
  (rfl)

@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationLE_ι {i j : ℤ} (h : j ≤ i) :
    C.hodgeAdicFiltrationLE f h ≫ C.hodgeAdicFiltrationι f j = C.hodgeAdicFiltrationι f i :=
  (rfl)

/-- Rewriting the scalar of the filtration is compatible with the inclusions into `C`. -/
@[reassoc (attr := simp)]
lemma eqToHom_hodgeAdicFiltrationι {f g : R} (h : f = g) (i : ℤ) :
    eqToHom (by rw [h]) ≫ C.hodgeAdicFiltrationι g i = C.hodgeAdicFiltrationι f i := by
  subst h
  simp

@[simp]
lemma hodgeAdicFiltrationLE_refl (i : ℤ) : C.hodgeAdicFiltrationLE f (le_refl i) = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationLE_comp {i j k : ℤ} (h : j ≤ i) (h' : k ≤ j) :
    C.hodgeAdicFiltrationLE f h ≫ C.hodgeAdicFiltrationLE f h' =
      C.hodgeAdicFiltrationLE f (h'.trans h) :=
  (rfl)

/-- **Multiplication by `f` raises the filtration by one**: the cochain map `Fⁱ C ⟶ Fʲ C`,
`x ↦ f x`, for `j ≤ i + 1`. -/
noncomputable def hodgeAdicFiltrationSMul {i j : ℤ} (h : j ≤ i + 1) :
    C.hodgeAdicFiltration f i ⟶ C.hodgeAdicFiltration f j where
  f n := ModuleCat.ofHom ((LinearMap.lsmul R (C.X n) f).restrict fun _ ↦
    smul_mem_hodgeAdicSubmodule h)
  comm' m n _ := by
    ext x : 2
    -- The composites are evaluated by definition, as in `hodgeAdicFiltration`.
    exact Subtype.ext (map_smul (C.d m n).hom f x.val)

variable {C f} in
@[simp]
lemma hodgeAdicFiltrationSMul_f_apply_val {i j : ℤ} (h : j ≤ i + 1) {n : ℤ}
    (x : C.hodgeAdicSubmodule f i n) :
    Subtype.val ((C.hodgeAdicFiltrationSMul f h).f n x) = f • x.val :=
  (rfl)

@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationSMul_ι {i j : ℤ} (h : j ≤ i + 1) :
    C.hodgeAdicFiltrationSMul f h ≫ C.hodgeAdicFiltrationι f j =
      f • C.hodgeAdicFiltrationι f i :=
  (rfl)

/-- For `j ≤ i`, multiplication by `f` from `Fⁱ C` to `Fʲ C` is `f` times the inclusion. -/
lemma hodgeAdicFiltrationSMul_eq_smul_hodgeAdicFiltrationLE {i j : ℤ} (h : j ≤ i) :
    C.hodgeAdicFiltrationSMul f (h.trans (Int.le_add_one le_rfl)) =
      f • C.hodgeAdicFiltrationLE f h :=
  (rfl)

/-- Multiplication by `f` is compatible with the inclusions of the steps. -/
@[reassoc]
lemma hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationLE {i j i' j' : ℤ} (h : j ≤ i + 1)
    (hj : j' ≤ j) (hi : i' ≤ i) (h' : j' ≤ i' + 1) :
    C.hodgeAdicFiltrationSMul f h ≫ C.hodgeAdicFiltrationLE f hj =
      C.hodgeAdicFiltrationLE f hi ≫ C.hodgeAdicFiltrationSMul f h' :=
  (rfl)

end Filtration

section Map

variable {C D E : CochainComplex (ModuleCat.{v} R) ℤ} (f : R)

/-- The map `Fⁱ C ⟶ Fⁱ D` induced by a cochain map `C ⟶ D`. -/
noncomputable def hodgeAdicFiltrationMap (φ : C ⟶ D) (i : ℤ) :
    C.hodgeAdicFiltration f i ⟶ D.hodgeAdicFiltration f i where
  f n := ModuleCat.ofHom ((φ.f n).hom.restrict fun _ ↦ map_mem_hodgeAdicSubmodule φ)
  comm' m n _ := by
    ext x : 2
    -- The composites are evaluated by definition, as in `hodgeAdicFiltration`.
    exact Subtype.ext (ConcreteCategory.congr_hom (φ.comm m n) x.val)

variable {f} in
@[simp]
lemma hodgeAdicFiltrationMap_f_apply_val (φ : C ⟶ D) {i n : ℤ} (x : C.hodgeAdicSubmodule f i n) :
    Subtype.val ((hodgeAdicFiltrationMap f φ i).f n x) = φ.f n x.val :=
  (rfl)

@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationMap_ι (φ : C ⟶ D) (i : ℤ) :
    hodgeAdicFiltrationMap f φ i ≫ D.hodgeAdicFiltrationι f i = C.hodgeAdicFiltrationι f i ≫ φ :=
  (rfl)

@[simp]
lemma hodgeAdicFiltrationMap_id (i : ℤ) : hodgeAdicFiltrationMap f (𝟙 C) i = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationMap_comp (φ : C ⟶ D) (ψ : D ⟶ E) (i : ℤ) :
    hodgeAdicFiltrationMap f φ i ≫ hodgeAdicFiltrationMap f ψ i =
      hodgeAdicFiltrationMap f (φ ≫ ψ) i :=
  (rfl)

/-- The maps induced by a cochain map are compatible with the inclusions of the steps. -/
@[reassoc]
lemma hodgeAdicFiltrationLE_comp_hodgeAdicFiltrationMap (φ : C ⟶ D) {i j : ℤ} (h : j ≤ i) :
    C.hodgeAdicFiltrationLE f h ≫ hodgeAdicFiltrationMap f φ j =
      hodgeAdicFiltrationMap f φ i ≫ D.hodgeAdicFiltrationLE f h :=
  (rfl)

/-- The maps induced by a cochain map are compatible with multiplication by `f`. -/
@[reassoc]
lemma hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationMap (φ : C ⟶ D) {i j : ℤ} (h : j ≤ i + 1) :
    C.hodgeAdicFiltrationSMul f h ≫ hodgeAdicFiltrationMap f φ j =
      hodgeAdicFiltrationMap f φ i ≫ D.hodgeAdicFiltrationSMul f h := by
  simp [← cancel_mono (D.hodgeAdicFiltrationι f j)]

/-- **The Hodge-adic filtration as a functor**, from cochain complexes of `R`-modules to decreasing
sequences of such complexes. The body is exposed because the types of the lemmas on its values
reduce only if its objects do. -/
@[expose, simps]
noncomputable def hodgeAdicFiltrationFunctor :
    CochainComplex (ModuleCat.{v} R) ℤ ⥤ ℤᵒᵖ ⥤ CochainComplex (ModuleCat.{v} R) ℤ where
  obj C :=
    { obj i := C.hodgeAdicFiltration f i.unop
      map h := C.hodgeAdicFiltrationLE f (leOfHom h.unop) }
  map φ := { app i := hodgeAdicFiltrationMap f φ i.unop }

end Map

section ShortExact

variable {C D : CochainComplex (ModuleCat.{v} R) ℤ} {f : R} (φ : C ⟶ D)

/-- Multiplication by `f`, followed by the map induced by a cochain map that kills `f C`, is
zero. -/
@[reassoc]
lemma hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationMap_eq_zero
    (hφ : ∀ n (x : C.X n), φ.f n (f • x) = 0) {i j : ℤ} (h : j ≤ i + 1) :
    C.hodgeAdicFiltrationSMul f h ≫ hodgeAdicFiltrationMap f φ j = 0 := by
  have hφ' : f • φ = 0 := by
    ext n x
    simpa using hφ n x
  simp [← cancel_mono (D.hodgeAdicFiltrationι f j), ← Linear.comp_smul, hφ']

/-- **The Hodge-adic filtration deforms the Hodge filtration.** Let `f` be a nonzerodivisor on the
terms of `C`, and let `φ : C ⟶ D` be surjective in every degree with kernel `f C`. Then
multiplication by `f` and `φ` form a short exact sequence `0 ⟶ Fⁱ C ⟶ Fⁱ⁺¹ C ⟶ Fⁱ⁺¹ D ⟶ 0`. Since
`f` acts as zero on `D`, the last term is step `i + 1` of the Hodge filtration of `D`
(`CochainComplex.isStrictlyGE_hodgeAdicFiltration`). -/
theorem shortExact_hodgeAdicFiltration (hC : ∀ n, IsSMulRegular (C.X n) f)
    (hsurj : ∀ n, Function.Surjective (φ.f n))
    (hker : ∀ n (x : C.X n), φ.f n x = 0 ↔ ∃ y, f • y = x) (i : ℤ) :
    (ShortComplex.mk _ _ (hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationMap_eq_zero φ
      (fun n x ↦ (hker n _).2 ⟨x, rfl⟩) (le_refl (i + 1)))).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ModuleCat.shortComplex_shortExact _
      (fun (x : C.hodgeAdicSubmodule f (i + 1) n) ↦ ⟨fun hx ↦ ?_, ?_⟩)
      (fun (x y : C.hodgeAdicSubmodule f i n) h ↦ Subtype.ext (hC n ?_))
      fun (x : D.hodgeAdicSubmodule f (i + 1) n) ↦ ?_
  · -- `x = f ^ k z` with `k = max (i + 1 - n) 0`, and `x = f y`.
    obtain ⟨y, hy⟩ := (hker n x.val).1 (by simpa using congrArg Subtype.val hx)
    have hmem : y ∈ C.hodgeAdicSubmodule f i n := by
      rcases le_or_gt n i with hn | hn
      · obtain ⟨z, hz⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
        rw [(by lia : (i + 1 - n).toNat = (i - n).toNat + 1), pow_succ', mul_smul, ← hy] at hz
        exact mem_hodgeAdicSubmodule_iff.2 ⟨z, hC n hz⟩
      · exact (hodgeAdicSubmodule_eq_top (C := C) hn.le).ge Submodule.mem_top
    exact ⟨(⟨y, hmem⟩ : C.hodgeAdicSubmodule f i n), Subtype.ext (by simp [hy])⟩
  · rintro ⟨y, rfl⟩
    -- The maps of the short complex in degree `n` are those of the filtrations by definition.
    exact Subtype.ext ((hodgeAdicFiltrationMap_f_apply_val φ _).trans
      ((hker n _).2 ⟨_, (hodgeAdicFiltrationSMul_f_apply_val le_rfl y).symm⟩))
  · simpa using congrArg Subtype.val h
  · obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
    obtain ⟨y, rfl⟩ := hsurj n y
    exact ⟨(⟨_, mem_hodgeAdicSubmodule_iff.2 ⟨y, rfl⟩⟩ : C.hodgeAdicSubmodule f (i + 1) n),
      Subtype.ext (by simp [hy])⟩

/-- If `f` is a nonzerodivisor on the terms of `C`, multiplication by `f` and the projection to the
reduction `C / f` form a short exact sequence `0 ⟶ Fⁱ C ⟶ Fⁱ⁺¹ C ⟶ Fⁱ⁺¹ (C / f) ⟶ 0`. -/
theorem shortExact_hodgeAdicFiltration_quotSMulTop (hC : ∀ n, IsSMulRegular (C.X n) f) (i : ℤ) :
    (ShortComplex.mk _ _ (hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationMap_eq_zero
      (C.moduleCatToQuotSMulTop f)
      (fun _ x ↦ HomologicalComplex.moduleCatToQuotSMulTop_f_apply_eq_zero_iff.2 ⟨x, rfl⟩)
      (le_refl (i + 1)))).ShortExact :=
  shortExact_hodgeAdicFiltration _ hC (C.moduleCatToQuotSMulTop_f_surjective f)
    (fun _ _ ↦ HomologicalComplex.moduleCatToQuotSMulTop_f_apply_eq_zero_iff) i

end ShortExact

end CochainComplex

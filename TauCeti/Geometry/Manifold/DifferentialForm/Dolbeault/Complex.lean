/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# The Dolbeault complex and its cohomology

For each fixed holomorphic degree `p`, the smooth forms of types `(p,q)` with differential
`∂bar` form a nonnegative cochain complex in `ModuleCat ℂ`. Its cohomology is Mathlib's
categorical homology, with a complex-linear class map from the `∂bar`-closed forms. Every
class has a representative, and a representative has zero class exactly when it is
`∂bar`-exact. In degree zero, exact forms are zero. The quotient of closed forms by exact
forms is identified complex-linearly with this same categorical cohomology.

The holomorphic de Rham complex consists of the `∂bar`-closed forms of type `(p,0)`, with
exterior differentiation. Holomorphic maps induce pullbacks of this complex, contravariantly.

Type forms are submodules of the generic smooth form carrier, not a new form carrier.
Coefficients may lie in any complex normed space. Neither finite dimensionality nor
compactness of the manifold is needed.

A holomorphic map, a smooth map of the underlying real manifolds whose differential is
complex-linear, induces by pullback of type forms a cochain map of Dolbeault complexes
(`TauCeti.dolbeaultComplex.map`), contravariantly functorial in the map. This follows the cochain
map `TauCeti.deRhamComplex.map` of `TauCeti.Geometry.Manifold.DeRham.Map`.

The Dolbeault complex is indexed by `ℕ`. Extended by zero to negative degrees along
`ComplexShape.embeddingUpNat`, its term of degree `q` is identified with the type forms of type
`(p,q)` (`TauCeti.dolbeaultComplex.extendXEquiv`); in these coordinates the differential is `∂bar`
and the extended cochain map of a holomorphic map is pullback.

## Main declarations

* `TauCeti.holomorphicFormD` and `TauCeti.holomorphicDeRhamComplex`: exterior differentiation
  on holomorphic forms and the resulting complex, with its functorial pullback.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Sections 1.3 and 2.6.
* Mathlib's `CochainComplex.of` and `HomologicalComplex.homology` supply the complex and
  cohomology; the concrete class-map API is `HomologicalComplex.moduleCatCohomologyClassOfIso`.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

open SmoothAlmostComplexStructure

variable (E M F)

/-- The Dolbeault complex of forms of holomorphic degree `p`, with coefficients in `F`. -/
def dolbeaultComplex (p : ℕ) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of
    (fun q ↦ ModuleCat.of ℂ ((ofComplexManifold E M).typeForms (F := F) p q))
    (fun q ↦ ModuleCat.ofHom ((ofComplexManifold E M).delBarType p q))
    (fun q ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ Subtype.ext <| by simp)

variable {E M F}

/-- The degree-`q` term of the Dolbeault complex is the complex module of type-`(p,q)` forms. -/
def dolbeaultComplexXIso (p q : ℕ) :
    (dolbeaultComplex E M F p).X q ≅
      ModuleCat.of ℂ ((ofComplexManifold E M).typeForms (F := F) p q) :=
  Iso.refl _

/-- Under the canonical identifications of terms, the differential is `∂bar`. -/
@[reassoc]
theorem dolbeaultComplex_d (p q : ℕ) :
    (dolbeaultComplex E M F p).d q (q + 1) ≫ (dolbeaultComplexXIso p (q + 1)).hom =
      (dolbeaultComplexXIso p q).hom ≫
        ModuleCat.ofHom ((ofComplexManifold E M).delBarType (F := F) p q) := by
  simp [dolbeaultComplex, dolbeaultComplexXIso, CochainComplex.of_d]

/-- The differential of the Dolbeault complex, evaluated on an element. -/
theorem dolbeaultComplex_d_apply (p q : ℕ) (φ : (dolbeaultComplex E M F p).X q) :
    (dolbeaultComplex E M F p).d q (q + 1) φ =
      (dolbeaultComplexXIso p (q + 1)).inv
        ((ofComplexManifold E M).delBarType p q ((dolbeaultComplexXIso p q).hom φ)) := by
  rw [(Iso.eq_comp_inv _).mpr (dolbeaultComplex_d p q), ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.ofHom_apply]

-- Fix the scalar ring before searching for the group structure on nested submodules of forms;
-- otherwise synthesis for closed forms and their quotient exceeds the default instance budget,
-- here and in importing modules.
/-- The native additive group of type forms, with complex coefficients fixed. -/
instance typeFormsAddCommGroup (p q : ℕ) :
    AddCommGroup ((ofComplexManifold E M).typeForms (F := F) p q) :=
  Submodule.addCommGroup _

namespace Dolbeault

variable (E M F)

/-- The complex submodule of smooth type-`(p,q)` forms annihilated by `∂bar`. -/
def closedForms (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q) :=
  LinearMap.ker ((ofComplexManifold E M).delBarType p q)

/-- The `∂bar`-exact forms: zero in degree zero, and derivatives of type-`(p,q)` forms in
antiholomorphic degree `q+1`. -/
def exactForms (p : ℕ) :
    (q : ℕ) → Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q)
  | 0 => ⊥
  | q + 1 => LinearMap.range ((ofComplexManifold E M).delBarType p q)

variable {E M F}

/-- A type form is closed exactly when its underlying smooth form has vanishing `∂bar`. -/
@[simp]
theorem mem_closedForms (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    φ ∈ closedForms E M F p q ↔ (ofComplexManifold E M).delBar φ.val = 0 := by
  simp only [closedForms, LinearMap.mem_ker, Subtype.ext_iff, coe_delBarType,
    Submodule.coe_zero]

/-- A type form is closed exactly when its image under the Dolbeault differential on type forms
vanishes. -/
theorem mem_closedForms_iff_delBarType_eq_zero (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    φ ∈ closedForms E M F p q ↔ (ofComplexManifold E M).delBarType p q φ = 0 :=
  LinearMap.mem_ker

/-- The `∂bar`-closed forms of type `(p,q)` are the kernel of `∂bar` on forms of type `(p,q)`. -/
theorem closedForms_eq_ker (p q : ℕ) :
    closedForms E M F p q = LinearMap.ker ((ofComplexManifold E M).delBarType p q) :=
  (rfl)

/-- No nonzero form is exact in antiholomorphic degree zero. -/
@[simp]
theorem exactForms_zero (p : ℕ) : exactForms E M F p 0 = ⊥ := (rfl)

/-- The `∂bar`-exact forms of type `(p, q + 1)` are the image of `∂bar` on forms of type
`(p,q)`. -/
theorem exactForms_succ_eq_range (p q : ℕ) :
    exactForms E M F p (q + 1) = LinearMap.range ((ofComplexManifold E M).delBarType p q) :=
  (rfl)

/-- Exact forms in positive antiholomorphic degree are derivatives of type forms. -/
@[simp]
theorem mem_exactForms_succ (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p (q + 1)) :
    φ ∈ exactForms E M F p (q + 1) ↔
      ∃ ψ : (ofComplexManifold E M).typeForms (F := F) p q,
        (ofComplexManifold E M).delBar ψ.val = φ.val := by
  simp only [exactForms, LinearMap.mem_range, Subtype.ext_iff, coe_delBarType]

/-- A type form is exact if, after identifying its antiholomorphic degree with a successor,
it is the Dolbeault differential of a type form in the preceding degree. -/
theorem mem_exactForms_of_eq_delBar {p q n : ℕ} (hq : q = n + 1)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q)
    (α : (ofComplexManifold E M).typeForms (F := F) p n)
    (hφ : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M F k)
      (congrArg (p + ·) hq) φ.val = (ofComplexManifold E M).delBar α.val) :
    φ ∈ exactForms E M F p q := by
  subst q
  exact (mem_exactForms_succ p n φ).mpr ⟨α, hφ.symm⟩

/-- Every `∂bar`-exact form is `∂bar`-closed. -/
theorem exactForms_le_closedForms (p q : ℕ) :
    exactForms E M F p q ≤ closedForms E M F p q := by
  cases q with
  | zero => simp
  | succ q =>
    rintro _ ⟨ψ, rfl⟩
    exact (mem_closedForms p (q + 1) _).mpr (by simp)

end Dolbeault

variable (E M F)

/-- Dolbeault cohomology is the native categorical cohomology of the Dolbeault complex. -/
abbrev dolbeaultCohomology (p q : ℕ) : Type _ :=
  (dolbeaultComplex E M F p).homology q

namespace dolbeaultCohomology

open Dolbeault

variable {E M F}

private theorem mem_closedForms_iff_complex (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    φ ∈ closedForms E M F p q ↔
      (dolbeaultComplex E M F p).d q (q + 1) ((dolbeaultComplexXIso p q).inv φ) = 0 := by
  rw [closedForms, LinearMap.mem_ker, (dolbeaultComplex E M F p).moduleCat_d_inv_eq_zero_iff
    ((ofComplexManifold E M).delBarType p) (dolbeaultComplex_d p)]

private theorem mem_exactForms_iff_complex (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    φ ∈ exactForms E M F p q ↔
      ∃ ψ : (dolbeaultComplex E M F p).X ((ComplexShape.up ℕ).prev q),
        (dolbeaultComplex E M F p).d ((ComplexShape.up ℕ).prev q) q ψ =
          (dolbeaultComplexXIso p q).inv φ := by
  exact (dolbeaultComplex E M F p).moduleCat_mem_iff_exists_d_eq_inv (exactForms E M F p)
    ((ofComplexManifold E M).delBarType p) (dolbeaultComplex_d p)
    (exactForms_zero p) (fun _ ↦ rfl) q φ

/-- The complex-linear cohomology class map on `∂bar`-closed type forms. -/
def mk (p q : ℕ) : closedForms E M F p q →ₗ[ℂ] dolbeaultCohomology E M F p q :=
  (dolbeaultComplex E M F p).moduleCatCohomologyClassOfIso
    (fun q ↦ (ofComplexManifold E M).typeForms (F := F) p q) (closedForms E M F p)
    (dolbeaultComplexXIso p) (mem_closedForms_iff_complex p) q

/-- The class of a closed type form is the native homology class of any corresponding cycle. -/
theorem mk_eq_homologyπ (p q : ℕ) (φ : closedForms E M F p q)
    (z : (dolbeaultComplex E M F p).cycles q)
    (hz : (dolbeaultComplexXIso p q).hom
      ((dolbeaultComplex E M F p).iCycles q z) = φ.val) :
    mk p q φ = (dolbeaultComplex E M F p).homologyπ q z :=
  (dolbeaultComplex E M F p).moduleCatCohomologyClassOfIso_eq_homologyπ
    (fun q ↦ (ofComplexManifold E M).typeForms (F := F) p q) (closedForms E M F p)
    (dolbeaultComplexXIso p) (mem_closedForms_iff_complex p) φ z hz

/-- The class map is the homology class map of the closed forms, embedded into the Dolbeault
complex through the canonical identification of its terms. -/
theorem mk_eq_moduleCatHomologyClass (p q : ℕ) :
    mk (E := E) (M := M) (F := F) p q =
      (dolbeaultComplex E M F p).moduleCatHomologyClass (Z := closedForms E M F p q)
        (CochainComplex.next ℕ q)
        ((dolbeaultComplexXIso p q).inv.hom ∘ₗ (closedForms E M F p q).subtype) fun φ ↦ by
          rw [LinearMap.comp_apply, Submodule.subtype_apply, dolbeaultComplex_d_apply,
            Iso.inv_hom_id_apply, (mem_closedForms_iff_delBarType_eq_zero p q φ.val).mp φ.property,
            map_zero] :=
  LinearMap.ext fun φ ↦ by
    rw [mk, HomologicalComplex.moduleCatCohomologyClassOfIso_apply,
      HomologicalComplex.moduleCatHomologyClass_apply]
    rfl

/-- Every Dolbeault cohomology class has a `∂bar`-closed representative. -/
theorem mk_surjective (p q : ℕ) : Function.Surjective (mk (E := E) (M := M) (F := F) p q) := by
  exact (dolbeaultComplex E M F p).moduleCatCohomologyClassOfIso_surjective
    (fun q ↦ (ofComplexManifold E M).typeForms (F := F) p q) (closedForms E M F p)
    (dolbeaultComplexXIso p) (mem_closedForms_iff_complex p) q

/-- A closed type form represents zero exactly when it is `∂bar`-exact. -/
@[simp]
theorem mk_eq_zero_iff (p q : ℕ) (φ : closedForms E M F p q) :
    mk p q φ = 0 ↔ φ.val ∈ exactForms E M F p q :=
  (dolbeaultComplex E M F p).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun q ↦ (ofComplexManifold E M).typeForms (F := F) p q)
    (closedForms E M F p) (exactForms E M F p) (dolbeaultComplexXIso p)
    (mem_closedForms_iff_complex p) (mem_exactForms_iff_complex p) q φ

/-- Two closed type forms represent the same class exactly when their difference is exact. -/
theorem mk_eq_iff (p q : ℕ) (φ ψ : closedForms E M F p q) :
    mk p q φ = mk p q ψ ↔ (φ - ψ).val ∈ exactForms E M F p q :=
  (dolbeaultComplex E M F p).moduleCatCohomologyClassOfIso_eq_iff
    (fun q ↦ (ofComplexManifold E M).typeForms (F := F) p q)
    (closedForms E M F p) (exactForms E M F p) (dolbeaultComplexXIso p)
    (mem_closedForms_iff_complex p) (mem_exactForms_iff_complex p) q φ ψ

/-- The kernel of the class map is the submodule of exact forms inside closed forms. -/
theorem ker_mk (p q : ℕ) :
    LinearMap.ker (mk (E := E) (M := M) (F := F) p q) =
      (exactForms E M F p q).comap (closedForms E M F p q).subtype := by
  ext φ
  exact mk_eq_zero_iff p q φ

-- Inferring the coefficient ring through the nested smooth-form submodule exceeds the default
-- typeclass synthesis budget, so specify it before elaborating the quotient comparison.
/-- The native submodule quotient instance, with complex coefficients fixed. -/
local instance closedFormsHasQuotient (p q : ℕ) : HasQuotient ↥(closedForms E M F p q)
    (Submodule ℂ ↥(closedForms E M F p q)) :=
  Submodule.hasQuotient (R := ℂ) (M := ↥(closedForms E M F p q))

/-- The quotient of closed forms by exact forms is complex-linearly equivalent to native
Dolbeault cohomology. -/
def quotientEquiv (p q : ℕ) :
    (closedForms E M F p q ⧸
      (exactForms E M F p q).comap (closedForms E M F p q).subtype) ≃ₗ[ℂ]
        dolbeaultCohomology E M F p q :=
  (Submodule.quotEquivOfEq _ _ (ker_mk (E := E) (M := M) (F := F) p q).symm).trans
    ((mk p q).quotKerEquivOfSurjective (mk_surjective p q))

/-- The quotient comparison sends the quotient of a closed form to its cohomology class. -/
@[simp]
theorem quotientEquiv_mk (p q : ℕ) (φ : closedForms E M F p q) :
    quotientEquiv (E := E) (M := M) (F := F) p q (Submodule.Quotient.mk φ) = mk p q φ := by
  simp [quotientEquiv]

end dolbeaultCohomology

/-! ### The cochain map of a holomorphic map -/

section Map

/-! The induced cochain maps compare complexes in one universe, so the model spaces share a
universe, as do the manifolds. -/

universe u v

variable {E M F}

variable {E₁ E₂ E₃ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {M₁ M₂ M₃ : Type v} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂]
  [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold 𝓘(ℂ, E₃) ∞ M₃]

namespace dolbeaultComplex

/-- The cochain map of Dolbeault complexes induced by a holomorphic map `f`, given as a smooth
map of the underlying real manifolds whose differential is complex-linear: in each degree it is
pullback of type forms along `f`. -/
def map {f : M₁ → M₂} (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f) (p : ℕ) :
    dolbeaultComplex E₂ M₂ F p ⟶ dolbeaultComplex E₁ M₁ F p :=
  CochainComplex.ofHom (fun q ↦ (dolbeaultComplexXIso p q).hom ≫
      ModuleCat.ofHom (mpullbackType hf hJ p q) ≫ (dolbeaultComplexXIso p q).inv)
    fun q ↦ by
      have hcomm : ModuleCat.ofHom (mpullbackType (F := F) hf hJ p q) ≫
          ModuleCat.ofHom ((ofComplexManifold E₁ M₁).delBarType p q) =
            ModuleCat.ofHom ((ofComplexManifold E₂ M₂).delBarType p q) ≫
              ModuleCat.ofHom (mpullbackType hf hJ p (q + 1)) := by
        ext φ : 2
        exact delBarType_mpullbackType _ hf hJ p q φ
      rw [(Iso.eq_comp_inv _).mpr (dolbeaultComplex_d (M := M₁) p q),
        (Iso.eq_comp_inv _).mpr (dolbeaultComplex_d (M := M₂) p q)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hcomm]

/-- Under the canonical identifications of the terms, the induced cochain map is pullback of
type forms. -/
@[reassoc]
theorem map_f {f : M₁ → M₂} (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (p q : ℕ) :
    (map (F := F) hf hJ p).f q ≫ (dolbeaultComplexXIso p q).hom =
      (dolbeaultComplexXIso p q).hom ≫ ModuleCat.ofHom (mpullbackType hf hJ p q) := by
  simp [map]

/-- The induced cochain map, on a type form read through the canonical identification of the
degree-`q` term, is pullback of that form. -/
theorem map_f_inv_apply {f : M₁ → M₂} (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (p q : ℕ) (φ : (ofComplexManifold E₂ M₂).typeForms (F := F) p q) :
    (map hf hJ p).f q ((dolbeaultComplexXIso p q).inv φ) =
      (dolbeaultComplexXIso p q).inv (mpullbackType hf hJ p q φ) := by
  rw [(Iso.eq_comp_inv _).mpr (map_f hf hJ p q)]
  simp

/-- The cochain map induced by a holomorphic map depends only on the map. -/
theorem map_congr {f f' : M₁ → M₂} (h : f = f') (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (hf' : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f')
    (hJ' : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f') (p : ℕ) :
    map (F := F) hf hJ p = map hf' hJ' p := by
  subst h
  rfl

/-- The identity map induces the identity cochain map. -/
@[simp]
theorem map_id (p : ℕ) :
    map (F := F) (f := (id : M₁ → M₁)) contMDiff_id
      (isPseudoholomorphic_id (ofComplexManifold E₁ M₁)) p = 𝟙 _ := by
  ext q : 2
  simp [map, ModuleCat.ofHom_id]

/-- The induced cochain maps reverse composition of holomorphic maps. -/
theorem map_comp {f : M₁ → M₂} {g : M₂ → M₃} (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (hg : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₃) ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E₂ M₂) (ofComplexManifold E₃ M₃) g)
    (p : ℕ) :
    map (F := F) (hg.comp hf) (hJ'.comp hJ) p = map hg hJ' p ≫ map hf hJ p := by
  ext q : 2
  simp only [map, HomologicalComplex.comp_f, Category.assoc, Iso.inv_hom_id_assoc,
    mpullbackType_comp hf hJ hg hJ' p q, ModuleCat.ofHom_comp]

end dolbeaultComplex

end Map

/-! ### The Dolbeault complex extended by zero to `ℤ` -/

namespace dolbeaultComplex

open HomologicalComplex

variable {E M F}

variable (E M F) in
/-- The degree-`n` term of the Dolbeault complex extended by zero, for `n = q`, is the module of
type-`(p,q)` forms. -/
def extendXEquiv (p q : ℕ) (n : ℤ) (hn : (q : ℤ) = n) :
    ((dolbeaultComplex E M F p).extend ComplexShape.embeddingUpNat).X n ≃ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := F) p q :=
  ((extendXIso _ _ (i := q) (by simp [← hn])) ≪≫ dolbeaultComplexXIso p q).toLinearEquiv

/-- `extendXEquiv` is the composite of the canonical identifications. -/
theorem extendXEquiv_apply (p q : ℕ) (n : ℤ) (hn : (q : ℤ) = n)
    (x : ((dolbeaultComplex E M F p).extend ComplexShape.embeddingUpNat).X n) :
    extendXEquiv E M F p q n hn x =
      (dolbeaultComplexXIso p q).hom
        ((extendXIso (dolbeaultComplex E M F p) ComplexShape.embeddingUpNat (i := q)
          (by simp [← hn])).hom x) :=
  (rfl)

/-- The inverse of `extendXEquiv` is the inverse of the canonical identifications. -/
theorem extendXEquiv_symm_apply (p q : ℕ) (n : ℤ) (hn : (q : ℤ) = n)
    (α : (ofComplexManifold E M).typeForms (F := F) p q) :
    (extendXEquiv E M F p q n hn).symm α =
      (extendXIso (dolbeaultComplex E M F p) ComplexShape.embeddingUpNat (i := q)
        (by simp [← hn])).inv ((dolbeaultComplexXIso p q).inv α) :=
  (rfl)

/-- In the coordinates `extendXEquiv`, the differential of the extended Dolbeault complex is
`∂bar`. -/
theorem extend_d_extendXEquiv_symm (p q : ℕ) (n m : ℤ) (hn : (q : ℤ) = n) (hm : n + 1 = m)
    (α : (ofComplexManifold E M).typeForms (F := F) p q) :
    ((dolbeaultComplex E M F p).extend ComplexShape.embeddingUpNat).d n m
        ((extendXEquiv E M F p q n hn).symm α) =
      (extendXEquiv E M F p (q + 1) m (by push_cast; omega)).symm
        ((ofComplexManifold E M).delBarType p q α) := by
  subst hn hm
  rw [extend_d_eq _ _ (i := q) (j := q + 1) (by simp) (by simp)]
  simp [extendXEquiv_symm_apply, dolbeaultComplex_d_apply]

section Map

universe u v

variable {E₁ E₂ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {M₁ M₂ : Type v} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂]

/-- In the coordinates `extendXEquiv`, the extension of the cochain map of a holomorphic map is
pullback of type forms. -/
theorem extendMap_map_f_extendXEquiv_symm {f : M₁ → M₂} (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (p q : ℕ) (n : ℤ) (hn : (q : ℤ) = n) (α : (ofComplexManifold E₂ M₂).typeForms (F := F) p q) :
    (extendMap (map (F := F) hf hJ p) ComplexShape.embeddingUpNat).f n
        ((extendXEquiv E₂ M₂ F p q n hn).symm α) =
      (extendXEquiv E₁ M₁ F p q n hn).symm (mpullbackType hf hJ p q α) := by
  subst hn
  rw [extendMap_f _ _ (i := q) (by simp)]
  simp only [extendXEquiv_symm_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  rw [map_f_inv_apply]

end Map

end dolbeaultComplex

end TauCeti

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault CategoryTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℂ, E'') ∞ M'']

namespace Dolbeault.closedForms

/-- Pullback of `∂bar`-closed forms of type `(p,q)` along a holomorphic map `f`, given as a smooth
map of the underlying real manifolds whose differential is complex-linear. -/
def mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    closedForms E' M' F p q →ₗ[ℂ] closedForms E M F p q :=
  (mpullbackType hf hJ p q).restrict fun φ hφ ↦ by
    rw [mem_closedForms, coe_mpullbackType, ← mpullback_delBar _ hf hJ,
      (mem_closedForms p q φ).1 hφ, map_zero]

/-- The underlying smooth form of the pullback of a `∂bar`-closed form is its pullback. -/
@[simp]
theorem coe_mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) :
    (mpullback hf hJ p q φ).val.val = SmoothForm.mpullback f hf φ.val.val :=
  coe_mpullbackType hf hJ p q φ.val

/-- Pullback of `∂bar`-closed forms along the identity is the identity. -/
@[simp]
theorem mpullback_id (p q : ℕ) :
    mpullback (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M))
      p q = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext <| LinearMap.congr_fun (mpullbackType_id _ p q) φ.val

/-- Pullback of `∂bar`-closed forms reverses composition. -/
theorem mpullback_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    mpullback (F := F) (hg.comp hf) (hJ'.comp hJ) p q =
      mpullback hf hJ p q ∘ₗ mpullback hg hJ' p q :=
  LinearMap.ext fun φ ↦ Subtype.ext <|
    LinearMap.congr_fun (mpullbackType_comp hf hJ hg hJ' p q) φ.val

/-- Pullback along a holomorphic map preserves `∂bar`-exact forms. -/
theorem mpullback_mem_exactForms {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) (hφ : φ.val ∈ exactForms E' M' F p q) :
    (mpullback hf hJ p q φ).val ∈ exactForms E M F p q := by
  cases q with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ ⊢
    refine Subtype.ext ?_
    rw [coe_mpullback, hφ, Submodule.coe_zero, map_zero, Submodule.coe_zero]
  | succ q =>
    obtain ⟨ψ, hψ⟩ := (mem_exactForms_succ p q φ.val).1 hφ
    exact (mem_exactForms_succ p q _).2
      ⟨mpullbackType hf hJ p q ψ, by
        rw [coe_mpullbackType, ← mpullback_delBar _ hf hJ, hψ, coe_mpullback]⟩

end Dolbeault.closedForms

end TauCeti

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace Dolbeault.closedForms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem cast_complex_eq_real {a b : ℕ} (h : a = b) (φ : SmoothForm 𝓘(ℝ, E) M F a) :
    LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h φ =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h φ := by
  subst b
  rfl

/-- The holomorphic-degree differential on `∂bar`-closed forms of type `(p,q)`. -/
def del (p q : ℕ) :
    closedForms E M F p q →ₗ[ℂ] closedForms E M F (p + 1) q := by
  let J := ofComplexManifold E M
  let h : (p + q) + 1 = (p + 1) + q := by omega
  let c := LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h
  let L : J.typeForms (F := F) p q →ₗ[ℂ] J.typeForms (F := F) (p + 1) q :=
    ((c.toLinearMap.comp J.del).comp (J.typeForms (F := F) p q).subtype).codRestrict _
      fun φ ↦ (J.mem_typeForms _ _ _).2 <| by
        change (c (J.del φ.val)).IsOfType J (p + 1) q
        dsimp only [c]
        rw [cast_complex_eq_real]
        exact (((J.mem_typeForms p q _).1 φ.property).del).cast h
  exact L.restrict fun φ hφ ↦ by
    apply (mem_closedForms _ _ _).2
    change J.delBar (c (J.del φ.val)) = 0
    dsimp only [c]
    rw [cast_complex_eq_real]
    rw [delBar_cast, delBar_del_ofComplexManifold, (mem_closedForms p q φ).1 hφ,
      map_zero, neg_zero, map_zero]

/-- On underlying smooth forms the differential is `∂`, with total degree transported. -/
@[simp]
theorem coe_del (p q : ℕ) (φ : closedForms E M F p q) :
    (del p q φ).val.val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n)
        (show (p + q) + 1 = (p + 1) + q by omega) ((ofComplexManifold E M).del φ.val.val) :=
  cast_complex_eq_real _ _

private theorem del_ofComplexManifold_cast {k l : ℕ} (h : k = l)
    (φ : SmoothForm 𝓘(ℝ, E) M F k) :
    (ofComplexManifold E M).del
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n)
        (congrArg (· + 1) h) ((ofComplexManifold E M).del φ) := by
  subst l
  rfl

/-- Successive holomorphic differentials of closed forms compose to zero. -/
@[simp]
theorem del_comp_del (p q : ℕ) :
    (del (E := E) (M := M) (F := F) (p + 1) q).comp (del p q) = 0 := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply Subtype.ext
  simp only [LinearMap.comp_apply, coe_del, LinearMap.zero_apply, Submodule.coe_zero]
  rw [del_ofComplexManifold_cast, del_del_ofComplexManifold]
  simp only [map_zero]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

/-- The holomorphic differential of closed forms commutes with holomorphic pullback. -/
theorem del_mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (p q : ℕ) (φ : closedForms E' M' F p q) :
    del p q (mpullback hf hJ p q φ) = mpullback hf hJ (p + 1) q (del p q φ) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [coe_del, coe_mpullback]
  rw [SmoothForm.mpullback_cast, ← (ofComplexManifold E M).mpullback_del hf hJ]

end Dolbeault.closedForms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Exterior differentiation of a holomorphic form. -/
def holomorphicFormD (p : ℕ) :
    closedForms E M F p 0 →ₗ[ℂ] closedForms E M F (p + 1) 0 :=
  closedForms.del p 0

/-- The holomorphic differential agrees with the exterior derivative. -/
@[simp]
theorem coe_holomorphicFormD (p : ℕ) (φ : closedForms E M F p 0) :
    ((holomorphicFormD p φ).val.val : SmoothForm 𝓘(ℝ, E) M F (p + 1)) =
      mextDerivₗ 𝓘(ℝ, E) (p + 0) φ.val.val := by
  -- The degree cast in closedForms.del reduces at p + 0.
  change (ofComplexManifold E M).del φ.val.val = _
  symm
  have hbar := (mem_closedForms p 0 φ.val).1 φ.property
  simpa only [hbar, add_zero] using
    (mextDerivₗ_eq_del_add_delBar_ofComplexManifold φ.val.val)

/-- Two successive holomorphic exterior derivatives compose to zero. -/
@[simp]
theorem holomorphicFormD_comp_holomorphicFormD (p : ℕ) :
    (holomorphicFormD (E := E) (M := M) (F := F) (p + 1)).comp (holomorphicFormD p) = 0 := by
  exact closedForms.del_comp_del p 0

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']

/-- Holomorphic exterior differentiation commutes with pullback along holomorphic maps. -/
theorem holomorphicFormD_mpullback {f : M → M'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (p : ℕ) (φ : closedForms E' M' F p 0) :
    holomorphicFormD p (closedForms.mpullback hf hJ p 0 φ) =
      closedForms.mpullback hf hJ (p + 1) 0 (holomorphicFormD p φ) :=
  closedForms.del_mpullback hf hJ p 0 φ

end TauCeti


namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The holomorphic de Rham complex consists of holomorphic forms with exterior derivative. -/
def holomorphicDeRhamComplex (E M F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of
    (fun p ↦ ModuleCat.of ℂ (Dolbeault.closedForms E M F p 0))
    (fun p ↦ ModuleCat.ofHom (holomorphicFormD p))
    (fun p ↦ ModuleCat.hom_ext (holomorphicFormD_comp_holomorphicFormD p))

/-- The terms of the holomorphic de Rham complex are holomorphic forms. -/
def holomorphicDeRhamComplexXIso {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (p : ℕ) :
    (holomorphicDeRhamComplex E M F).X p ≅
      ModuleCat.of ℂ (Dolbeault.closedForms E M F p 0) := Iso.refl _

/-- The differential of the holomorphic de Rham complex is exterior differentiation. -/
theorem holomorphicDeRhamComplex_d_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : ℕ)
    (φ : (holomorphicDeRhamComplex E M F).X p) :
    (holomorphicDeRhamComplex E M F).d p (p + 1) φ =
      (holomorphicDeRhamComplexXIso (E := E) (M := M) (F := F) (p + 1)).inv
        (holomorphicFormD p ((holomorphicDeRhamComplexXIso p).hom φ)) := by
  simp [holomorphicDeRhamComplex, holomorphicDeRhamComplexXIso, CochainComplex.of_d]; rfl

end TauCeti

universe u v

namespace TauCeti

open SmoothAlmostComplexStructure Dolbeault

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E₁ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  {E₂ : Type u} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {M₁ : Type v} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℂ, E₁) ∞ M₁]
  {M₂ : Type v} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℂ, E₂) ∞ M₂]

/-- Holomorphic pullback as a map of de Rham complexes. -/
def holomorphicDeRhamComplex.map {f : M₁ → M₂}
    (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f) :
    holomorphicDeRhamComplex E₂ M₂ F ⟶
      holomorphicDeRhamComplex E₁ M₁ F :=
  CochainComplex.ofHom
    (fun p ↦ ModuleCat.ofHom (Dolbeault.closedForms.mpullback (F := F) hf hJ p 0)) fun p ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      holomorphicDeRhamComplex, CochainComplex.of_d]
    exact (holomorphicFormD_mpullback (F := F) hf hJ p φ).symm

/-- The cochain map is degreewise pullback under the canonical identifications. -/
@[reassoc]
theorem holomorphicDeRhamComplex.map_f {f : M₁ → M₂}
    (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f) (p : ℕ) :
    (holomorphicDeRhamComplex.map hf hJ).f p ≫
      (holomorphicDeRhamComplexXIso (E := E₁) (M := M₁) (F := F) p).hom =
      (holomorphicDeRhamComplexXIso (E := E₂) (M := M₂) (F := F) p).hom ≫
        ModuleCat.ofHom (Dolbeault.closedForms.mpullback hf hJ p 0) := by
  -- The degree component of CochainComplex.ofHom is the given pullback.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identity induces the identity on the holomorphic de Rham complex. -/
@[simp]
theorem holomorphicDeRhamComplex.map_id :
    holomorphicDeRhamComplex.map (F := F) (f := (id : M₁ → M₁)) contMDiff_id
      (isPseudoholomorphic_id (ofComplexManifold E₁ M₁)) = 𝟙 _ := by
  ext p : 2
  -- The degree component reduces to pullback along the identity.
  simp [holomorphicDeRhamComplex.map, ModuleCat.ofHom_id]; rfl

variable {E₃ : Type u} [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {M₃ : Type v} [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold 𝓘(ℂ, E₃) ∞ M₃]

/-- Pullback on holomorphic de Rham complexes reverses composition. -/
theorem holomorphicDeRhamComplex.map_comp {f : M₁ → M₂} {g : M₂ → M₃}
    (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E₁ M₁) (ofComplexManifold E₂ M₂) f)
    (hg : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₃) ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E₂ M₂) (ofComplexManifold E₃ M₃) g) :
    holomorphicDeRhamComplex.map (F := F) (hg.comp hf) (hJ'.comp hJ) =
      holomorphicDeRhamComplex.map (F := F) hg hJ' ≫ holomorphicDeRhamComplex.map hf hJ := by
  ext p : 2
  simp only [holomorphicDeRhamComplex.map, HomologicalComplex.comp_f,
    Dolbeault.closedForms.mpullback_comp hf hJ hg hJ', ModuleCat.ofHom_comp]; rfl


end TauCeti

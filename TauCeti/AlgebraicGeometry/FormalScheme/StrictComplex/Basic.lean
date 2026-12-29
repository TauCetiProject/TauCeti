/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.ObjectProperty
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport
public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
import TauCeti.Algebra.Homology.CochainComplex.Double

/-!
# Strict complexes with formal support

Let `X` be a formal scheme and `Y = V(𝒥)` the closed formal subscheme cut out by an ideal sheaf
`𝒥`. The *strict complexes with support in `Y`* are the bounded complexes of finite locally free
`𝒪_X`-modules all of whose homology modules are formally supported on `Y`, that is, locally on `X`
killed by a power of `𝒥` (`TauCeti.FormalScheme.IdealSheafData.strictComplexes`). They are often
written `C^b_Y(X)`, and are the complexes from which the group `K₀^Y(X)` of Gillet and Soulé is
built.

The class is closed under shifts, mapping cones, direct sums and degreewise split extensions. It
grows with `Y`, and depends on `𝒥` only up to powers. For `Y = X` the support condition is empty,
and for `Y = ∅` the class consists of the acyclic complexes.

Complexes are graded cohomologically, by `ℤ`, so a chain complex `E` has `E_i` in degree `-i`.

## Main results

* `strictComplexes_eq_inf`, `strictComplexes_iff`: characterizations.
* `exists_finset_isZero_homology`: the homology of a strict complex vanishes outside a finite set of
  degrees.
* `strictComplexes_X₂_of_splitting`, and the instances for direct sums, shifts and mapping cones:
  the closure properties.
* `strictComplexes_anti`, `strictComplexes_pow`, `strictComplexes_bot_iff`,
  `strictComplexes_top_iff`: the dependence on `𝒥`.
* `strictComplexes_single_iff`: a module in one degree is strict with support in `Y` exactly when it
  is finite locally free and formally supported on `Y`.
* `strictComplexes_double_iff`: a two-term complex `E ⟶ F` of finite locally free modules is
  strict with support in `Y` exactly when its kernel and cokernel are formally supported on `Y`.
* `strictComplexes_double_unitHomEquiv_symm`: the complex `𝒪_X ⟶ 𝒪_X` given by multiplication by a
  function `a` is strict with support in `V(a)`, whether or not `a` is a zero divisor.
* `strictComplexes_double_zero_iff`: the complex `0 : 𝒪_X ⟶ 𝒪_X` is strict with support in `V(𝒥)`
  only if `𝒥` is locally nilpotent, whatever the underlying space of `V(𝒥)` is.
* `strictComplexes_bot_toFormalScheme_iff`: on an ordinary scheme, the strict complexes with full
  support are the strictly perfect complexes.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. 35 (2022), 705–797, Section 1.8.
-/

public section

open CategoryTheory Limits HomologicalComplex TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace TauCeti.FormalScheme

namespace IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 𝒦 : X.IdealSheafData}

/-- The strict complexes on `X` with support in the closed formal subscheme `V(𝒥)`: the bounded
complexes of finite locally free `𝒪_X`-modules whose homology modules are formally supported on
`V(𝒥)`. -/
def strictComplexes (𝒥 : X.IdealSheafData) : ObjectProperty (CochainComplex X.Modules ℤ) :=
  CochainComplex.bounded X.Modules ⊓
    (termsIn (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf) (.up ℤ) ⊓
      homologyIn 𝒥.formallySupported (.up ℤ))

/-- The strict complexes with support in `V(𝒥)` are the intersection of the bounded complexes, the
complexes with finite locally free terms and those with formally supported homology. -/
theorem strictComplexes_eq_inf (𝒥 : X.IdealSheafData) :
    𝒥.strictComplexes = CochainComplex.bounded X.Modules ⊓
      (termsIn (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf) (.up ℤ) ⊓
        homologyIn 𝒥.formallySupported (.up ℤ)) :=
  (rfl)

theorem strictComplexes_iff {E : CochainComplex X.Modules ℤ} :
    𝒥.strictComplexes E ↔ CochainComplex.bounded X.Modules E ∧
      (∀ i, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X i)) ∧
        ∀ i, 𝒥.formallySupported (E.homology i) := by
  rw [strictComplexes_eq_inf, ← termsIn_iff (c := .up ℤ), ← homologyIn_iff (c := .up ℤ)]
  exact Iff.rfl

/-- The homology of a strict complex vanishes outside a finite set of degrees. -/
theorem exists_finset_isZero_homology {E : CochainComplex X.Modules ℤ}
    (hE : 𝒥.strictComplexes E) : ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (E.homology n) := by
  obtain ⟨s, hs⟩ :=
    (CochainComplex.bounded_iff_exists_finset_isZero_X _ E).mp (strictComplexes_iff.mp hE).1
  exact ⟨s, fun n hn ↦ (E.sc n).isZero_homology_of_isZero_X₂ (hs n hn)⟩

/-! ### Closure properties -/

instance : 𝒥.strictComplexes.IsClosedUnderIsomorphisms := by
  rw [strictComplexes_eq_inf]; infer_instance

instance : 𝒥.strictComplexes.ContainsZero := by
  -- instance search does not find the instance for the whole intersection without this step
  have : (CochainComplex.bounded X.Modules).ContainsZero := inferInstance
  rw [strictComplexes_eq_inf]; infer_instance

instance : 𝒥.strictComplexes.IsStableUnderShift ℤ := by
  rw [strictComplexes_eq_inf]; infer_instance

instance : 𝒥.strictComplexes.IsStableUnderMappingCone := by
  rw [strictComplexes_eq_inf]; infer_instance

/-- Strict complexes with support in `V(𝒥)` are closed under direct sums. -/
instance : 𝒥.strictComplexes.IsClosedUnderBinaryProducts := by
  rw [strictComplexes_eq_inf]; infer_instance

/-- Strict complexes with support in `V(𝒥)` are closed under degreewise split extensions. -/
theorem strictComplexes_X₂_of_splitting {S : ShortComplex (CochainComplex X.Modules ℤ)}
    (σ : ∀ i, (S.map (eval X.Modules (.up ℤ) i)).Splitting) (h₁ : 𝒥.strictComplexes S.X₁)
    (h₃ : 𝒥.strictComplexes S.X₃) : 𝒥.strictComplexes S.X₂ := by
  rw [strictComplexes_eq_inf] at h₁ h₃ ⊢
  have hS := shortExact_of_degreewise_shortExact S fun i ↦ (σ i).shortExact
  refine ⟨?_, termsIn_X₂_of_splitting σ h₁.2.1 h₃.2.1,
    (homologyIn _ _).prop_X₂_of_shortExact hS h₁.2.2 h₃.2.2⟩
  exact (CochainComplex.bounded _).prop_X₂_of_shortExact hS h₁.1 h₃.1

/-! ### Dependence on the support -/

/-- The class of strict complexes grows with the support: if `𝒦 ≤ 𝒥`, a strict complex with support
in `V(𝒥)` has support in the larger `V(𝒦)`. -/
@[gcongr]
theorem strictComplexes_anti (h : 𝒦 ≤ 𝒥) : 𝒥.strictComplexes ≤ 𝒦.strictComplexes := by
  rw [strictComplexes_eq_inf, strictComplexes_eq_inf]
  exact inf_le_inf_left _ (inf_le_inf_left _ (homologyIn_monotone (formallySupported_anti h)))

/-- An ideal sheaf and its nonzero powers have the same strict complexes. -/
theorem strictComplexes_pow (𝒥 : X.IdealSheafData) {n : ℕ} (hn : n ≠ 0) :
    (𝒥 ^ n).strictComplexes = 𝒥.strictComplexes := by
  rw [strictComplexes_eq_inf, formallySupported_pow 𝒥 hn, strictComplexes_eq_inf]

/-- The strict complexes with full support are the bounded complexes of finite locally free
modules. -/
@[simp]
theorem strictComplexes_bot_iff {E : CochainComplex X.Modules ℤ} :
    (⊥ : X.IdealSheafData).strictComplexes E ↔ CochainComplex.bounded X.Modules E ∧
      ∀ i, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X i) := by
  simp [strictComplexes_iff]

/-- The strict complexes with empty support are the acyclic bounded complexes of finite locally free
modules. -/
@[simp]
theorem strictComplexes_top_iff {E : CochainComplex X.Modules ℤ} :
    (⊤ : X.IdealSheafData).strictComplexes E ↔ CochainComplex.bounded X.Modules E ∧
      (∀ i, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X i)) ∧ E.Acyclic := by
  simp only [strictComplexes_iff, formallySupported_top_iff, Acyclic, exactAt_iff_isZero_homology]

/-- An acyclic bounded complex of finite locally free modules is strict with any support. -/
theorem strictComplexes_of_acyclic {E : CochainComplex X.Modules ℤ}
    (hb : CochainComplex.bounded X.Modules E)
    (hE : ∀ i, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X i)) (h : E.Acyclic) :
    𝒥.strictComplexes E :=
  strictComplexes_iff.mpr ⟨hb, hE, homologyIn_iff.mp (homologyIn_of_acyclic h)⟩

/-! ### Complexes with one or two terms -/

variable {E F : X.Modules} {i j : ℤ}

/-- A module `E`, placed in degree `n`, is a strict complex with support in `V(𝒥)` exactly when it
is finite locally free and formally supported on `V(𝒥)`. -/
@[simp]
theorem strictComplexes_single_iff {n : ℤ} :
    𝒥.strictComplexes ((single X.Modules (.up ℤ) n).obj E) ↔
      SheafOfModules.isFiniteLocallyFree X.ringCatSheaf E ∧ 𝒥.formallySupported E := by
  rw [strictComplexes_eq_inf]
  exact (and_iff_right (CochainComplex.bounded_single n E)).trans
    (and_congr termsIn_single_iff homologyIn_single_iff)

/-- A two-term complex `E ⟶ F` is strict with support in `V(𝒥)` exactly when `E` and `F` are finite
locally free and the kernel and the cokernel are formally supported on `V(𝒥)`. -/
theorem strictComplexes_double_iff (φ : E ⟶ F) (hij : (ComplexShape.up ℤ).Rel i j) :
    𝒥.strictComplexes (double φ hij) ↔
      (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf E ∧
        SheafOfModules.isFiniteLocallyFree X.ringCatSheaf F) ∧
      𝒥.formallySupported (kernel φ) ∧ 𝒥.formallySupported (cokernel φ) := by
  have h := ComplexShape.ne_of_up_rel hij
  rw [strictComplexes_eq_inf]
  exact (and_iff_right (CochainComplex.bounded_double φ hij)).trans
    (and_congr (termsIn_double_iff φ hij h) (homologyIn_double_iff φ hij h))

/-- The two-term complex of an isomorphism of finite locally free modules is strict with any
support. -/
theorem strictComplexes_double_of_isIso (φ : E ⟶ F) [IsIso φ]
    (hij : (ComplexShape.up ℤ).Rel i j)
    (hE : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf E) :
    𝒥.strictComplexes (double φ hij) :=
  (strictComplexes_double_iff φ hij).mpr ⟨⟨hE, ObjectProperty.prop_of_iso _ (asIso φ) hE⟩,
    ObjectProperty.prop_of_isZero _ (isZero_kernel_of_mono φ),
    ObjectProperty.prop_of_isZero _ (isZero_cokernel_of_epi φ)⟩

/-- The complex `0 : 𝒪_X ⟶ 𝒪_X` is strict with support in `V(𝒥)` exactly when `𝒥` is locally
nilpotent. On `Spf ℤ_p` it is thus not supported on `V(p)`, although `V(p)` has the same underlying
space as `Spf ℤ_p`. -/
theorem strictComplexes_double_zero_iff (hij : (ComplexShape.up ℤ).Rel i j) :
    𝒥.strictComplexes (double (0 : SheafOfModules.unit X.ringCatSheaf ⟶
      SheafOfModules.unit X.ringCatSheaf) hij) ↔
      ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ n : ℕ, ∀ V ≤ U, (𝒥 ^ n).sections (op V) = ⊥ := by
  rw [strictComplexes_double_iff, ← formallySupported_unit_iff,
    𝒥.formallySupported.prop_iff_of_iso kernelZeroIsoSource,
    𝒥.formallySupported.prop_iff_of_iso cokernelZeroIsoTarget, and_self,
    and_self, and_iff_right (isFiniteLocallyFree_unit X)]

/-- For a global section `a` of `𝒪_X`, the complex `𝒪_X ⟶ 𝒪_X` given by multiplication by `a` is
strict with support in the closed formal subscheme `V(a)`. The section `a` may be a zero divisor. -/
theorem strictComplexes_double_unitHomEquiv_symm
    (a : (SheafOfModules.unit X.ringCatSheaf).sections) (hij : (ComplexShape.up ℤ).Rel i j) :
    strictComplexes (SheafOfModules.Submodule.ofSections (R := X.sheaf) {a})
      (double ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm a) hij) :=
  (strictComplexes_double_iff _ hij).mpr
    ⟨⟨isFiniteLocallyFree_unit X, isFiniteLocallyFree_unit X⟩,
      formallySupported_of_pow_le_annihilator (n := 1) <| (pow_one _).trans_le <|
        SheafOfModules.ofSections_singleton_le_annihilator_kernel (R := X.sheaf) a,
      formallySupported_of_pow_le_annihilator (n := 1) <| (pow_one _).trans_le <|
        SheafOfModules.ofSections_singleton_le_annihilator_cokernel (R := X.sheaf) a⟩

/-! ### Ordinary schemes -/

/-- On an ordinary scheme, regarded as a formal scheme, the strict complexes with full support are
the strictly perfect complexes. -/
theorem strictComplexes_bot_toFormalScheme_iff {S : Scheme.{u}} {E : CochainComplex S.Modules ℤ} :
    (⊥ : S.toFormalScheme.IdealSheafData).strictComplexes
      ((S.toFormalSchemeModulesEquiv.inverse.mapHomologicalComplex (.up ℤ)).obj E) ↔
      Scheme.Modules.isStrictlyPerfect S E := by
  rw [strictComplexes_bot_iff, Scheme.Modules.isStrictlyPerfect_iff]
  -- `S.toFormalScheme.Modules` is by definition `S.Modules`, and the equivalence is the identity
  exact Iff.rfl

end IdealSheafData

end TauCeti.FormalScheme

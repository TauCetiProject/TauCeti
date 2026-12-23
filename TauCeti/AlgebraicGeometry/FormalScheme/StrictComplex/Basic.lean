/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Homology.HomologicalComplex.ObjectProperty
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport
public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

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

* `strictComplexes_X₂_of_splitting`, `strictComplexes_biprod`, and the instances for shifts and
  mapping cones: the closure properties.
* `strictComplexes_anti`, `strictComplexes_pow`, `strictComplexes_bot_iff`,
  `strictComplexes_top_iff`: the dependence on `𝒥`.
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

/-- The zero module is finite locally free. This is
`TauCeti.SheafOfModules.containsZero_isFiniteLocallyFree`, which instance search does not find on
its own because it cannot solve for the universe levels of the site. -/
instance containsZero_isFiniteLocallyFree (X : FormalScheme.{u}) :
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).ContainsZero :=
  TauCeti.SheafOfModules.containsZero_isFiniteLocallyFree.{u, u, u}

/-- A direct sum of finite locally free modules is finite locally free. This is
`TauCeti.SheafOfModules.isClosedUnderBinaryProducts_isFiniteLocallyFree`, which instance search does
not find on its own because it cannot solve for the universe levels of the site. -/
instance isClosedUnderBinaryProducts_isFiniteLocallyFree (X : FormalScheme.{u}) :
    (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).IsClosedUnderBinaryProducts :=
  TauCeti.SheafOfModules.isClosedUnderBinaryProducts_isFiniteLocallyFree.{u, u, u}

/-- The structure sheaf is finite locally free. -/
theorem isFiniteLocallyFree_unit (X : FormalScheme.{u}) :
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) :=
  (SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).prop_unit

namespace IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 𝒦 : X.IdealSheafData}

/-- The strict complexes on `X` with support in the closed formal subscheme `V(𝒥)`: the bounded
complexes of finite locally free `𝒪_X`-modules whose homology modules are formally supported on
`V(𝒥)`. -/
def strictComplexes (𝒥 : X.IdealSheafData) : ObjectProperty (CochainComplex X.Modules ℤ) :=
  CochainComplex.bounded X.Modules ⊓
    (termsIn (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf) (.up ℤ) ⊓
      homologyIn 𝒥.formallySupported (.up ℤ))

theorem strictComplexes_iff {E : CochainComplex X.Modules ℤ} :
    𝒥.strictComplexes E ↔ CochainComplex.bounded X.Modules E ∧
      (∀ i, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X i)) ∧
        ∀ i, 𝒥.formallySupported (E.homology i) := by
  rw [← termsIn_iff (c := .up ℤ), ← homologyIn_iff (c := .up ℤ)]
  exact Iff.rfl

/-! ### Closure properties -/

instance : 𝒥.strictComplexes.IsClosedUnderIsomorphisms := by
  unfold strictComplexes; infer_instance

instance : 𝒥.strictComplexes.ContainsZero where
  exists_zero := ⟨_, Limits.isZero_zero _, ObjectProperty.prop_of_isZero _ (Limits.isZero_zero _),
    ObjectProperty.prop_of_isZero _ (Limits.isZero_zero _),
    ObjectProperty.prop_of_isZero _ (Limits.isZero_zero _)⟩

instance : 𝒥.strictComplexes.IsStableUnderShift ℤ := by
  unfold strictComplexes; infer_instance

instance : CochainComplex.IsStableUnderMappingCone 𝒥.strictComplexes := by
  unfold strictComplexes; infer_instance

/-- Strict complexes with support in `V(𝒥)` are closed under degreewise split extensions. -/
theorem strictComplexes_X₂_of_splitting {S : ShortComplex (CochainComplex X.Modules ℤ)}
    (σ : ∀ i, (S.map (eval X.Modules (.up ℤ) i)).Splitting) (h₁ : 𝒥.strictComplexes S.X₁)
    (h₃ : 𝒥.strictComplexes S.X₃) : 𝒥.strictComplexes S.X₂ := by
  have hS := shortExact_of_degreewise_shortExact S fun i ↦ (σ i).shortExact
  refine ⟨?_, termsIn_X₂_of_splitting σ h₁.2.1 h₃.2.1,
    (homologyIn _ _).prop_X₂_of_shortExact hS h₁.2.2 h₃.2.2⟩
  exact (CochainComplex.bounded _).prop_X₂_of_shortExact hS h₁.1 h₃.1

/-- A direct sum of strict complexes with support in `V(𝒥)` is one. -/
theorem strictComplexes_biprod {E F : CochainComplex X.Modules ℤ} (hE : 𝒥.strictComplexes E)
    (hF : 𝒥.strictComplexes F) : 𝒥.strictComplexes (E ⊞ F) :=
  strictComplexes_X₂_of_splitting
    (S := ShortComplex.mk (biprod.inl : E ⟶ E ⊞ F) (biprod.snd : E ⊞ F ⟶ F) biprod.inl_snd)
    (fun i ↦ (ShortComplex.Splitting.ofHasBinaryBiproduct E F).map (eval X.Modules (.up ℤ) i))
    hE hF

/-! ### Dependence on the support -/

/-- The class of strict complexes grows with the support: if `𝒦 ≤ 𝒥`, a strict complex with support
in `V(𝒥)` has support in the larger `V(𝒦)`. -/
theorem strictComplexes_anti (h : 𝒦 ≤ 𝒥) : 𝒥.strictComplexes ≤ 𝒦.strictComplexes :=
  inf_le_inf_left _ (inf_le_inf_left _ (homologyIn_monotone (formallySupported_anti h)))

/-- An ideal sheaf and its nonzero powers have the same strict complexes. -/
theorem strictComplexes_pow (𝒥 : X.IdealSheafData) {n : ℕ} (hn : n ≠ 0) :
    (𝒥 ^ n).strictComplexes = 𝒥.strictComplexes := by
  rw [strictComplexes, formallySupported_pow 𝒥 hn, strictComplexes]

/-- The strict complexes with full support are the bounded complexes of finite locally free
modules. -/
theorem strictComplexes_bot_iff {E : CochainComplex X.Modules ℤ} :
    (⊥ : X.IdealSheafData).strictComplexes E ↔ CochainComplex.bounded X.Modules E ∧
      ∀ i, SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (E.X i) := by
  simp [strictComplexes_iff]

/-- The strict complexes with empty support are the acyclic bounded complexes of finite locally free
modules. -/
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

/-! ### Two-term complexes -/

variable {E F : X.Modules} {i j : ℤ}

/-- A two-term complex `E ⟶ F` is strict with support in `V(𝒥)` exactly when `E` and `F` are finite
locally free and the kernel and the cokernel are formally supported on `V(𝒥)`. -/
theorem strictComplexes_double_iff (φ : E ⟶ F) (hij : (ComplexShape.up ℤ).Rel i j) :
    𝒥.strictComplexes (double φ hij) ↔
      (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf E ∧
        SheafOfModules.isFiniteLocallyFree X.ringCatSheaf F) ∧
      𝒥.formallySupported (kernel φ) ∧ 𝒥.formallySupported (cokernel φ) := by
  have h : i ≠ j := by rintro rfl; simp at hij
  exact (and_iff_right (CochainComplex.bounded_double φ hij)).trans
    (and_congr (termsIn_double_iff φ hij h) (homologyIn_double_iff φ hij h))

/-- The two-term complex of an isomorphism of finite locally free modules is strict with any
support. -/
theorem strictComplexes_double_of_isIso (φ : E ⟶ F) [IsIso φ]
    (hij : (ComplexShape.up ℤ).Rel i j)
    (hE : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf E)
    (hF : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf F) :
    𝒥.strictComplexes (double φ hij) :=
  (strictComplexes_double_iff φ hij).mpr ⟨⟨hE, hF⟩,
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
      (double ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm a) hij) := by
  let φ := (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm a
  -- `φ` is multiplication by the restrictions of `a` in the commutative rings of sections; the two
  -- sides differ by unfolding the module structure of `𝒪_X`
  have hφ {U V} (f : U ⟶ V) (r : X.sheaf.obj.obj V) :
      (X.sheaf.obj.map f).hom (a.eval U) * r = φ.val.app V r :=
    (congrArg (· * r) (a.property f)).trans
      ((mul_comm _ r).trans (SheafOfModules.unitHomEquiv_symm_val_app a V r).symm)
  refine (strictComplexes_double_iff _ hij).mpr
    ⟨⟨isFiniteLocallyFree_unit X, isFiniteLocallyFree_unit X⟩,
      formallySupported_of_pow_le_annihilator (n := 1) ?_,
      formallySupported_of_pow_le_annihilator (n := 1) ?_⟩ <;>
    rw [pow_one, SheafOfModules.Submodule.ofSections_le_iff (R := X.sheaf)] <;>
    rintro _ rfl U
  · -- `a` kills the sections `r` of the kernel, for which `a * r = 0`
    refine (SheafOfModules.mem_annihilator_sections_iff (R := X.sheaf)).mpr fun V f m ↦ ?_
    have : Mono (kernel.ι φ).val := inferInstanceAs (Mono ((SheafOfModules.forget _).map _))
    refine PresheafOfModules.injective_of_mono (kernel.ι φ).val V ?_
    refine (SheafOfModules.val_app_smul (kernel.ι φ) _ m).trans (.trans ?_ (map_zero _).symm)
    exact (hφ f _).trans
      congr($(congrArg SheafOfModules.Hom.val (kernel.condition φ)).app V m)
  · -- `a` kills the classes of sections `r` of `𝒪_X` in the cokernel, since `a * r = φ r`
    refine SheafOfModules.mem_annihilator_sections_of_isLocallySurjective (R := X.sheaf)
      (cokernel.π φ).val fun V f r ↦ ?_
    refine (SheafOfModules.val_app_smul (cokernel.π φ) _ r).symm.trans
      ((congrArg ((cokernel.π φ).val.app V) (hφ f r)).trans ?_)
    exact congr($(congrArg SheafOfModules.Hom.val (cokernel.condition φ)).app V r)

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

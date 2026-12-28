/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Augmentation
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Exact
import TauCeti.AlgebraicGeometry.Modules.Epi
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

/-!
# Koszul resolutions on a scheme

Let `M` be a quasi-coherent sheaf on a scheme `X` and `φ : M ⟶ 𝒪_X` a morphism. Over an affine open
`U` the sections of the Koszul complex of `φ` form the Koszul complex of the functional
`Γ(M, U) → Γ(X, U)`. Exactness of the complex of sheaves can therefore be checked on the modules
of sections over the members of one affine open cover.

This applies to a regular section `s` of a vector bundle `E`, with `M` the dual of `E` and `φ` the
contraction with `s`: the Koszul complex resolves the structure sheaf of the zero scheme of `s`.
Regularity is assumed on the members of an affine open cover that trivializes `E`: there the
coordinates of `s` form a weakly regular sequence.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.koszulComplex`: the Koszul complex `⋯ ⟶ ⋀² M ⟶ M ⟶ 𝒪_X` of
  `φ : M ⟶ 𝒪_X` as a complex in the category `X.Modules`, for every `M`.
* `AlgebraicGeometry.Scheme.Modules.sectionsFunctional_apply_eq_app`: the functional
  `Γ(M, U) → Γ(X, U)` is the action of `φ` on sections, for every `M` and `U`.
* `AlgebraicGeometry.Scheme.Modules.koszulDifferential_app_exteriorPowerMk`: the Koszul differential
  of a wedge of sections, for every `M` and `U`.
* `AlgebraicGeometry.Scheme.Modules.koszulDifferential_app_exteriorPowerSections`: the map
  `⋀ⁿ Γ(M, U) → Γ(⋀ⁿ M, U)` is compatible with the Koszul differentials, for every `M` and `U`.
* `AlgebraicGeometry.Scheme.Modules.exact_koszulDifferential_app_iff`: for `M` quasi-coherent and
  `U` affine, exactness of the sections of the Koszul complex is exactness of the Koszul complex of
  modules.
* `AlgebraicGeometry.Scheme.Modules.exactAt_koszulComplex_succ_iff`: for `M` quasi-coherent,
  exactness of the Koszul complex in positive degrees can be tested on one affine open cover.
* `AlgebraicGeometry.Scheme.Modules.quasiIso_koszulComplex_augmentation`: for `M` and `N`
  quasi-coherent, the Koszul complex resolves `N` with an epimorphism `ε : 𝒪_X ⟶ N` as augmentation,
  if the corresponding sequences of modules of sections are exact on one affine open cover.
* `AlgebraicGeometry.Scheme.IdealSheafData.quasiIso_koszulComplex_augmentation_of_isWeaklyRegular`:
  for `M` quasi-coherent and `φ` vanishing on a closed subscheme, the Koszul complex resolves the
  structure sheaf of the subscheme if, on each member of an affine open cover, the values of `φ` on
  a finite basis of the sections of `M` form a weakly regular sequence that generates the ideal.
  The version `quasiIso_koszulComplex_augmentation_of_forall_exists_isWeaklyRegular` allows bases of
  any cardinality.

## References

* [Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F), for the Koszul complex of a
  regular sequence in a ring.
* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and Multidimensional
  Determinants*, Birkhäuser, 1994, Chapter 2, Proposition 1.4(b), (c): the Koszul resolution of the
  zero locus of a section of a vector bundle on a variety. There the variety and the zero locus are
  smooth, or smooth over a base, and the section meets the zero section transversally, or does so on
  each fiber. Here regularity on an affine open cover is the hypothesis.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Proposition (3.3.3)(a): the case of the tautological subbundle `ℛ ⊆ E × Grass(r, E)`, the zero
  scheme of a section of the pullback of the tautological quotient bundle.
-/

public section

open CategoryTheory MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- The Koszul complex `⋯ ⟶ ⋀² M ⟶ M ⟶ 𝒪_X` of a morphism `φ : M ⟶ 𝒪_X`, as a complex in
`X.Modules`. It is `SheafOfModules.koszulComplex φ`, whose terms are modules over `X.sheaf`: that
category is `X.Modules`, with unit object the structure sheaf, only after unfolding `Scheme.sheaf`.
Every lemma about `SheafOfModules.koszulComplex` applies to this reducible abbreviation. -/
noncomputable abbrev koszulComplex (φ : M ⟶ 𝟙_ X.Modules) : ChainComplex X.Modules ℕ :=
  SheafOfModules.koszulComplex (R := X.sheaf) φ

variable (φ : M ⟶ Scheme.Modules.unit X)

/-- The functional `sectionsFunctional φ (op U)` is the action of `φ` on sections over `U`. -/
-- Not `@[simp]`: the right side is a section of the module `𝒪_X`, which `simp` does not identify
-- with an element of the ring `Γ(X, U)`. If this lemma rewrites the sum in
-- `koszulDifferential_app_exteriorPowerMk`, `simp` does not simplify products such as
-- `(-1) ^ i * 0` in it.
theorem sectionsFunctional_apply_eq_app (U : X.Opens) (m : Γ(M, U)) :
    SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op U) m = Hom.app φ U m :=
  (SheafOfModules.sectionsFunctional_apply (R := X.sheaf) φ (op U) m).trans
    (Hom.app_apply φ U m).symm

/-- The Koszul differential of a wedge of sections over `U` is the alternating sum of deletions:
`d(m₀ ∧ ⋯ ∧ mₙ) = ∑ᵢ (-1) ^ i φ(mᵢ) m₀ ∧ ⋯ ∧ m̂ᵢ ∧ ⋯ ∧ mₙ`. -/
@[simp]
theorem koszulDifferential_app_exteriorPowerMk (U : X.Opens) (n : ℕ) (m : Fin (n + 1) → Γ(M, U)) :
    Hom.app (SheafOfModules.koszulDifferential (R := X.sheaf) φ n) U
        (M.exteriorPowerMk (R := X.sheaf) (op U) m) =
      ∑ i : Fin (n + 1), ((-1 : X.sheaf.obj.obj (op U)) ^ (i : ℕ) *
          SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op U) (m i)) •
        (M.exteriorPowerMk (R := X.sheaf) (op U) (i.removeNth m) :
          ((SheafOfModules.exteriorPower X.sheaf n).obj M).val.obj (op U)) :=
  (Hom.app_apply _ U _).trans
    (SheafOfModules.koszulDifferential_val_app_mk (R := X.sheaf) φ n (op U) m)

/-- The map `⋀ⁿ Γ(M, U) → Γ(⋀ⁿ M, U)` is compatible with the Koszul differentials of
`φ : M ⟶ 𝒪_X` and of the functional `Γ(M, U) → Γ(X, U)`. -/
-- If `x` is a wedge, `simp` first rewrites the argument by `exteriorPowerSections_mk`. Then
-- `koszulDifferential_app_exteriorPowerMk` applies.
@[simp]
theorem koszulDifferential_app_exteriorPowerSections (U : X.Opens) (n : ℕ)
    (x : ⋀[Γ(X, U)]^(n + 1) Γ(M, U)) :
    Hom.app (SheafOfModules.koszulDifferential (R := X.sheaf) φ n) U
        (M.exteriorPowerSections U (n + 1) x) =
      M.exteriorPowerSections U n (TauCeti.koszulDifferential
        (SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op U)) n x) := by
  have h k (y : ⋀[Γ(X, U)]^k Γ(M, U)) : M.exteriorPowerSections U k y =
      exteriorPower.alternatingMapLinearEquiv
        (M.exteriorPowerAlternatingMap (R := X.sheaf) k (op U)) y :=
    LinearMap.congr_fun (M.hom_exteriorPowerSections U k) y
  exact (congrArg _ (h (n + 1) x)).trans <| (Hom.app_apply _ U _).trans <|
    (SheafOfModules.koszulDifferential_val_app_alternatingMapLinearEquiv (R := X.sheaf) φ n
      (op U) x).trans (h n _).symm

/-- Over an affine open `U`, the sections of the Koszul complex of `φ : M ⟶ 𝒪_X`, with `M`
quasi-coherent, are exact at `⋀ⁿ⁺¹ M` if and only if the Koszul complex of the functional
`Γ(M, U) → Γ(X, U)` is exact at `⋀ⁿ⁺¹ Γ(M, U)`. -/
theorem exact_koszulDifferential_app_iff [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (n : ℕ) :
    Function.Exact
        (Hom.app (SheafOfModules.koszulDifferential (R := X.sheaf) φ (n + 1)) U)
        (Hom.app (SheafOfModules.koszulDifferential (R := X.sheaf) φ n) U) ↔
      Function.Exact
        (TauCeti.koszulDifferential
          (SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op U)) (n + 1))
        (TauCeti.koszulDifferential
          (SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op U)) n) := by
  -- `d` and `f` are the Koszul differential in `X.Modules` and the functional over `Γ(X, U)`. In
  -- their original types, over `X.sheaf`, instance search finds no module structure on the sections
  -- of the target of `d k`, and `LinearMap.comp_apply` does not apply.
  let d (k : ℕ) : (exteriorPower (k + 1)).obj M ⟶ (exteriorPower k).obj M :=
    SheafOfModules.koszulDifferential (R := X.sheaf) φ k
  let f : Module.Dual Γ(X, U) Γ(M, U) := SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op U)
  have hd (k : ℕ) : (d k).appₗ U ∘ₗ (M.exteriorPowerSectionsEquiv hU (k + 1)).toLinearMap =
      (M.exteriorPowerSectionsEquiv hU k).toLinearMap ∘ₗ TauCeti.koszulDifferential f k := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [Hom.appₗ_apply, exteriorPowerSectionsEquiv_apply, exteriorPowerSectionsEquiv_apply]
    exact koszulDifferential_app_exteriorPowerSections φ U k x
  have h := Function.Exact.iff_of_ladder_linearEquiv (hd (n + 1)) (hd n)
  rwa [Hom.coe_appₗ, Hom.coe_appₗ] at h

variable {ι : Type*} {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
include hV hcov

/-- **Exactness of the Koszul complex on an affine open cover.** For `M` quasi-coherent, the Koszul
complex of `φ : M ⟶ 𝒪_X` is exact in degree `n + 1` if and only if, for each member `V i` of an
affine open cover, the Koszul complex of the functional `Γ(M, V i) → Γ(X, V i)` is exact in that
degree. -/
theorem exactAt_koszulComplex_succ_iff [M.IsQuasicoherent] (n : ℕ) :
    (SheafOfModules.koszulComplex (R := X.sheaf) φ).ExactAt (n + 1) ↔
      ∀ i, (TauCeti.koszulComplex
        (SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op (V i)))).ExactAt (n + 1) := by
  -- `X.Modules` is defined as `SheafOfModules X.ringCatSheaf`, so exactness of `S` means the same
  -- in both categories.
  let S : ShortComplex X.Modules := ShortComplex.mk _ _
    (SheafOfModules.koszulDifferential_comp_koszulDifferential (R := X.sheaf) φ n)
  have : S.X₁.IsQuasicoherent := isQuasicoherent_exteriorPower (n + 2) M
  have : S.X₂.IsQuasicoherent := isQuasicoherent_exteriorPower (n + 1) M
  have : S.X₃.IsQuasicoherent := isQuasicoherent_exteriorPower n M
  simp only [TauCeti.koszulComplex.exactAt_succ_iff]
  exact (SheafOfModules.koszulComplex.exactAt_succ_iff (R := X.sheaf) φ n).trans
    ⟨fun h i ↦ (exact_koszulDifferential_app_iff φ (hV i) n).1
        (exact_app_of_isAffineOpen h _ (hV i)),
      fun h ↦ exact_of_forall_exact_app hV hcov fun i ↦
        (exact_koszulDifferential_app_iff φ (hV i) n).2 (h i)⟩

/-- **Koszul resolutions from an affine open cover.** Let `φ : M ⟶ 𝒪_X` be a morphism and
`ε : 𝒪_X ⟶ N` an epimorphism of quasi-coherent sheaves with `φ ≫ ε = 0`. The Koszul complex of `φ`
resolves `N` if, on each member `V i` of an affine open cover, the Koszul complex of the functional
`Γ(M, V i) → Γ(X, V i)` is exact in positive degrees and `Γ(M, V i) → Γ(X, V i) → Γ(N, V i)` is
exact. -/
theorem quasiIso_koszulComplex_augmentation {N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (ε : Scheme.Modules.unit X ⟶ N) [Epi ε] (hε : φ ≫ ε = 0)
    (h : ∀ i n, (TauCeti.koszulComplex
      (SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op (V i)))).ExactAt (n + 1))
    (h₀ : ∀ i, Function.Exact (Hom.app φ (V i)) (Hom.app ε (V i))) :
    QuasiIso (SheafOfModules.koszulComplex.augmentation (R := X.sheaf) φ ε hε) :=
  have := ε.epi_sheafOfModules
  -- Exactness in `X.Modules` is by definition exactness in `SheafOfModules X.ringCatSheaf`.
  SheafOfModules.koszulComplex.quasiIso_augmentation (R := X.sheaf) φ ε hε
    (exact_of_forall_exact_app (S := ShortComplex.mk φ ε hε) hV hcov h₀)
    fun n ↦ (exactAt_koszulComplex_succ_iff φ hV hcov n).2 fun i ↦ h i n

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Modules

variable {X : Scheme.{u}} (I : X.IdealSheafData) {M : X.Modules} [M.IsQuasicoherent]
  (φ : M ⟶ Scheme.Modules.unit X) (hφ : φ ≫ I.toPushforwardSubscheme = 0)
  {ι : Type*} {V : ι → X.Opens} (hV : ∀ j, IsAffineOpen (V j)) (hcov : ⨆ j, V j = ⊤)
include hV hcov

/-- **The Koszul resolution of a zero scheme, in any rank.** Let `φ : M ⟶ 𝒪_X` be a morphism from a
quasi-coherent sheaf that vanishes on the closed subscheme `i : V(I) ⟶ X`. Suppose that on each
member `V j` of an affine open cover `Γ(M, V j)` has a basis `b j` such that the values `x j` of `φ`
on it generate the ideal `I(V j)`, and every finite set of basis vectors is contained in a finite
list on which these values form a weakly regular sequence. Then the Koszul complex of `φ` resolves
`i_* 𝒪_{V(I)}`. -/
theorem quasiIso_koszulComplex_augmentation_of_forall_exists_isWeaklyRegular {κ : ι → Type*}
    (b : ∀ j, Module.Basis (κ j) Γ(X, V j) Γ(M, V j))
    {x : ∀ j, κ j → Γ(X, V j)} (hx : ∀ j k, Modules.Hom.app φ (V j) (b j k) = x j k)
    (hreg : ∀ j (s : Finset (κ j)), ∃ l : List (κ j), (∀ k ∈ s, k ∈ l) ∧
      RingTheory.Sequence.IsWeaklyRegular Γ(X, V j) (l.map (x j)))
    (hI : ∀ j, I.ideal ⟨V j, hV j⟩ ≤ Ideal.span (Set.range (x j))) :
    QuasiIso (SheafOfModules.koszulComplex.augmentation (R := X.sheaf) φ
      I.toPushforwardSubscheme hφ) := by
  obtain rfl : x = fun j ↦ SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op (V j)) ∘ b j :=
    funext₂ fun j k ↦ (hx j k).symm.trans (sectionsFunctional_apply_eq_app φ (V j) (b j k)).symm
  refine quasiIso_koszulComplex_augmentation φ hV hcov _ hφ
    (fun j n ↦ (TauCeti.koszulComplex.exactAt_succ_iff _ n).2
      ((b j).exact_koszulDifferential_of_forall_exists_isWeaklyRegular (hreg j) n))
    fun j ↦ (I.exact_app_toPushforwardSubscheme_iff hφ (V j)).2 fun a ha ↦ ?_
  obtain ⟨m, hm⟩ : a ∈ LinearMap.range
      (SheafOfModules.sectionsFunctional (R := X.sheaf) φ (op (V j))) :=
    (hI j).trans (Ideal.span_le.2 (Set.range_comp_subset_range _ _))
      ((I.sections_eq_ideal ⟨V j, hV j⟩).le ha)
  exact ⟨m, (sectionsFunctional_apply_eq_app φ (V j) m).symm.trans hm⟩

/-- **The Koszul resolution of the zero scheme of a regular section.** Let `φ : M ⟶ 𝒪_X` be a
morphism from a quasi-coherent sheaf that vanishes on the closed subscheme `i : V(I) ⟶ X`. Suppose
that on each member `V j` of an affine open cover `Γ(M, V j)` has a finite basis on which the values
`x j` of `φ` form a weakly regular sequence generating the ideal `I(V j)`. Then the Koszul complex
of `φ` resolves `i_* 𝒪_{V(I)}`.

The sequence may contain units, so members of the cover that miss `V(I)` are allowed: there it is
enough that the first value of `φ` is a unit. -/
theorem quasiIso_koszulComplex_augmentation_of_isWeaklyRegular {r : ι → ℕ}
    (b : ∀ j, Module.Basis (Fin (r j)) Γ(X, V j) Γ(M, V j))
    {x : ∀ j, Fin (r j) → Γ(X, V j)} (hx : ∀ j k, Modules.Hom.app φ (V j) (b j k) = x j k)
    (hreg : ∀ j, RingTheory.Sequence.IsWeaklyRegular Γ(X, V j) (List.ofFn (x j)))
    (hI : ∀ j, I.ideal ⟨V j, hV j⟩ ≤ Ideal.span (Set.range (x j))) :
    QuasiIso (SheafOfModules.koszulComplex.augmentation (R := X.sheaf) φ
      I.toPushforwardSubscheme hφ) :=
  I.quasiIso_koszulComplex_augmentation_of_forall_exists_isWeaklyRegular φ hφ hV hcov b hx
    (fun j _ ↦ ⟨List.finRange (r j), fun k _ ↦ List.mem_finRange k, by
      rw [← List.ofFn_eq_map]
      exact hreg j⟩) hI

end AlgebraicGeometry.Scheme.IdealSheafData

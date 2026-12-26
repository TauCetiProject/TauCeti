/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExactImageSieve
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Exactness of the Koszul complex of a morphism to the structure sheaf

Let `R` be a sheaf of commutative rings on a site, `M` a sheaf of `R`-modules and `φ : M ⟶ R` a
morphism. The Koszul complex

`⋯ ⟶ ⋀² M ⟶ ⋀¹ M ⟶ ⋀⁰ M ⟶ 0`

of `φ` is exact in every degree if and only if `φ` is an epimorphism. Neither `M` nor its exterior
powers need to be locally free, quasi-coherent or of finite type.

Exactness at `⋀ⁿ⁺¹ M` can be checked on sections before sheafifying: it is enough that, locally on
the site, the Koszul complexes of the functionals `φ(V) : M(V) ⟶ R(V)` are exact at `⋀ⁿ⁺¹ M(V)`.
If `φ` is an epimorphism, then locally there is a section `e` of `M` with `φ(e) = 1`, and
exterior multiplication by `e` is a contracting homotopy: `e ∧ d x + d (e ∧ x) = φ(e) x`. The
sections `e` need not glue, so the complex is in general not contractible. In degree zero,
`⋀¹ M ⟶ ⋀⁰ M` is `φ`.

On the projective bundle `π : P(E) ⟶ S` of a vector bundle `E`, the tautological quotient
`π^* E ⟶ 𝒪(1)` gives an epimorphism `π^* E ⊗ 𝒪(-1) ⟶ 𝒪`, whose Koszul complex is the exact complex
used to compute the direct images of the sheaves `𝒪(n)`.

## Main declarations

* `SheafOfModules.exact_koszulDifferential_of_locally_exact`: `⋀ⁿ⁺² M ⟶ ⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` is exact if
  the Koszul complexes of the modules of sections of `M` are exact at `⋀ⁿ⁺¹` locally.
* `SheafOfModules.exact_koszulDifferential`: if `φ` is an epimorphism, then
  `⋀ⁿ⁺² M ⟶ ⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` is exact.
* `SheafOfModules.epi_koszulDifferential_zero_iff`: the differential `⋀¹ M ⟶ ⋀⁰ M` is an
  epimorphism if and only if `φ` is.
* `SheafOfModules.koszulComplex.exactAt_zero_iff` and
  `SheafOfModules.koszulComplex.exactAt_succ_iff`: exactness of the complex in degree `0` means that
  `φ` is an epimorphism, and in degree `n + 1` that `⋀ⁿ⁺² M ⟶ ⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` is exact.
* `SheafOfModules.acyclic_koszulComplex_iff`: the Koszul complex of `φ` is acyclic if and only if
  `φ` is an epimorphism.
* `SheafOfModules.cyclesKoszulComplexZeroIso`: the degree-zero cycles of the Koszul complex are `R`.
* `SheafOfModules.shortExact_cycles_koszulComplex`: if `φ` is an epimorphism, the Koszul complex
  breaks up into the short exact sequences `0 ⟶ Zₙ₊₁ ⟶ ⋀ⁿ⁺¹ M ⟶ Zₙ ⟶ 0` of its cycles.

## References

* [The Stacks Project, Lemma 15.29.5](https://stacks.math.columbia.edu/tag/0626), for the homotopy
  over a ring.
-/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v₁ u₁

namespace PresheafOfModulesOfCommRing

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {M : PresheafOfModulesOfCommRing.{u} R}

/-- Let `x` be a section of `⋀ⁿ⁺¹ M` over `U` killed by the Koszul differential of `φ`. Along
`f : V ⟶ U` it comes from `⋀ⁿ⁺² M` as soon as the Koszul complex of the functional `φ(V)` on `M(V)`
is exact at `⋀ⁿ⁺¹ M(V)`. -/
private theorem imageSieve_koszulDifferential_of_exact (φ : M ⟶ unit R) (n : ℕ) {U V : C}
    (f : V ⟶ U)
    (hf : Function.Exact
      (TauCeti.koszulDifferential (sectionsFunctional φ (Opposite.op V)) (n + 1))
      (TauCeti.koszulDifferential (sectionsFunctional φ (Opposite.op V)) n))
    (x : ((exteriorPower (n + 1)).obj M).obj (Opposite.op U))
    (hx : (koszulDifferential φ n).app (Opposite.op U) x = 0) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map (koszulDifferential φ (n + 1)))
      x f := by
  -- The restriction of `x` to `V` is a cycle for the functional `φ(V)`.
  have hy : (koszulDifferential φ n).app (Opposite.op V)
      (((exteriorPower (n + 1)).obj M).map f.op x) = 0 := by
    have h := PresheafOfModules.naturality_apply (koszulDifferential φ n) f.op x
    rwa [hx, map_zero] at h
  rw [koszulDifferential_app] at hy
  obtain ⟨z, hz⟩ := (hf _).1 hy
  have hz' := ConcreteCategory.congr_hom (koszulDifferential_app φ (n + 1) (Opposite.op V)) z
  -- By definition, `f` is in the image sieve if some `z` maps to the restriction of `x` along `f`.
  exact ⟨z, hz'.trans hz⟩

end PresheafOfModulesOfCommRing

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {R : Sheaf J CommRingCat.{u}} {M : SheafOfModules.{u} (ringCatSheaf R)}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (φ : M ⟶ unit (ringCatSheaf R))

/-- **Exactness of the Koszul complex can be checked locally on sections.** The sequence
`⋀ⁿ⁺² M ⟶ ⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` is exact if every object `U` is covered by morphisms `V ⟶ U` for which the
Koszul complex of the functional `sectionsFunctional φ V` on the module `M(V)` is exact at
`⋀ⁿ⁺¹ M(V)`. On a topological space it is enough to check this for `V` in a basis. -/
theorem exact_koszulDifferential_of_locally_exact (n : ℕ)
    (h : ∀ U : C, ∃ S : Presieve U, Sieve.generate S ∈ J U ∧ ∀ ⦃V : C⦄ ⦃f : V ⟶ U⦄, S f →
      Function.Exact
        (TauCeti.koszulDifferential (sectionsFunctional φ (Opposite.op V)) (n + 1))
        (TauCeti.koszulDifferential (sectionsFunctional φ (Opposite.op V)) n)) :
    (ShortComplex.mk _ _ (koszulDifferential_comp_koszulDifferential φ n)).Exact := by
  simp only [sectionsFunctional_def] at h
  -- The sequence is the sheafification of the sectionwise one, so cycles must lift locally.
  let T : ShortComplex (PresheafOfModules (ringCatSheaf R).obj) := ShortComplex.mk _ _
    (PresheafOfModulesOfCommRing.koszulDifferential_comp_koszulDifferential (R := R.obj) φ.val n)
  have hT : (T.map (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj))).Exact := by
    refine (PresheafOfModules.exact_map_sheafification_iff _ T).2 fun U x hx ↦ ?_
    obtain ⟨S, hS, hexact⟩ := h U
    -- `R.obj` and `(ringCatSheaf R).obj` have the same modules by definition.
    exact J.superset_covering ((Sieve.generate_le_iff _ _).2 fun V f hf ↦
      PresheafOfModulesOfCommRing.imageSieve_koszulDifferential_of_exact (R := R.obj)
        φ.val n f (hexact hf) x hx) hS
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    (S₂ := T.map (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)))
    (exteriorPowerIso (n + 2) M) (exteriorPowerIso (n + 1) M)
    (exteriorPowerIso n M) ?_ ?_)).2 hT
  · simp [koszulDifferential_def, T]
  · simp [koszulDifferential_def, T]

/-- **The Koszul complex of an epimorphism is exact in positive degrees.** If `φ : M ⟶ R` is an
epimorphism of sheaves of modules, then `⋀ⁿ⁺² M ⟶ ⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` is exact. -/
theorem exact_koszulDifferential [Epi φ] (n : ℕ) :
    (ShortComplex.mk _ _ (koszulDifferential_comp_koszulDifferential φ n)).Exact := by
  refine exact_koszulDifferential_of_locally_exact φ n fun U ↦ ?_
  -- `φ` takes the value `1` locally.
  have hU := Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map φ.val)
    (1 : R.obj.obj (Opposite.op U))
  refine ⟨Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map φ.val)
    (1 : R.obj.obj (Opposite.op U)), by rwa [Sieve.generate_sieve], ?_⟩
  -- Over such a `V`, the functional `φ(V)` is surjective.
  rintro V f ⟨(e : M.val.obj (Opposite.op V)), he⟩
  replace he : sectionsFunctional φ (Opposite.op V) e = 1 := by
    -- By definition of the image sieve, `he` says that `φ(e)` is the restriction of `1`.
    rw [sectionsFunctional_apply]
    exact he.trans (PresheafOfModules.unit_map_one _ f.op)
  exact TauCeti.exact_koszulDifferential_of_surjective
    (fun r ↦ ⟨r • e, by rw [map_smul, he, smul_eq_mul, mul_one]⟩) n

/-- The Koszul differential `⋀¹ M ⟶ ⋀⁰ M` of `φ` is an epimorphism if and only if `φ` is. -/
@[simp]
theorem epi_koszulDifferential_zero_iff : Epi (koszulDifferential φ 0) ↔ Epi φ := by
  rw [← epi_comp_iff_of_isIso _ ((exteriorPowerZeroIso R).hom.app M),
    koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app, epi_comp_iff_of_epi]

/-- The Koszul complex of `φ` is exact in degree `0` if and only if `φ` is an epimorphism. -/
@[simp]
theorem koszulComplex.exactAt_zero_iff : (koszulComplex φ).ExactAt 0 ↔ Epi φ := by
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{u}
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.exact_iff_epi _ (by simp), ← epi_koszulDifferential_zero_iff, ← koszulComplex_d]
  -- The first map of the short complex `sc' 1 0 0` is `d 1 0` by definition.
  rfl

/-- The Koszul complex of `φ` is exact in degree `n + 1` if and only if
`⋀ⁿ⁺² M ⟶ ⋀ⁿ⁺¹ M ⟶ ⋀ⁿ M` is exact. -/
-- Not `@[simp]`, as for `TauCeti.koszulComplex.exactAt_succ_iff`: the right side is not simpler.
theorem koszulComplex.exactAt_succ_iff (n : ℕ) :
    (koszulComplex φ).ExactAt (n + 1) ↔
      (ShortComplex.mk _ _ (koszulDifferential_comp_koszulDifferential φ n)).Exact := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  simp only [← koszulComplex_d]
  -- The terms of the Koszul complex are the exterior powers by definition.
  rfl

/-- **The Koszul complex of `φ : M ⟶ R` is acyclic if and only if `φ` is an epimorphism.** -/
@[simp]
theorem acyclic_koszulComplex_iff : (koszulComplex φ).Acyclic ↔ Epi φ := by
  refine ⟨fun h ↦ (koszulComplex.exactAt_zero_iff φ).1 (h 0), fun _ n ↦ ?_⟩
  cases n with
  | zero => exact (koszulComplex.exactAt_zero_iff φ).2 inferInstance
  | succ n => exact (koszulComplex.exactAt_succ_iff φ n).2 (exact_koszulDifferential φ n)

end SheafOfModules

/-! ### Cycles -/

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {R : Sheaf J CommRingCat.{u}} {M : SheafOfModules.{u} (ringCatSheaf R)}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (φ : M ⟶ unit (ringCatSheaf R))

/-- The degree-zero cycles of the Koszul complex of `φ : M ⟶ R` are the structure sheaf `R`. -/
noncomputable def cyclesKoszulComplexZeroIso :
    (koszulComplex φ).cycles 0 ≅ unit (ringCatSheaf R) :=
  -- The terms of the Koszul complex are the exterior powers by definition (`koszulComplex_X`).
  (koszulComplex φ).iCyclesIso 0 0 (by simp) (by simp) ≪≫ (exteriorPowerZeroIso R).app M

/-- `cyclesKoszulComplexZeroIso` is the inclusion of the cycles into `⋀⁰ M`, followed by the
identification of `⋀⁰ M` with `R`. -/
theorem cyclesKoszulComplexZeroIso_hom :
    (cyclesKoszulComplexZeroIso φ).hom =
      (koszulComplex φ).iCycles 0 ≫ (exteriorPowerZeroIso R).hom.app M :=
  (rfl)

/-- The inverse of `cyclesKoszulComplexZeroIso`, followed by the inclusion of the cycles into
`⋀⁰ M`, is the identification of `R` with `⋀⁰ M`. -/
@[reassoc (attr := simp)]
theorem cyclesKoszulComplexZeroIso_inv_iCycles :
    (cyclesKoszulComplexZeroIso φ).inv ≫ (koszulComplex φ).iCycles 0 =
      (exteriorPowerZeroIso R).inv.app M :=
  -- A term, because `rw` does not identify the degree-zero term of the complex with `⋀⁰ M`.
  ((cyclesKoszulComplexZeroIso φ).inv_comp_eq).2 <| ((congrArg (· ≫ _)
    (cyclesKoszulComplexZeroIso_hom φ)).trans <| (Category.assoc _ _ _).trans <|
      (congrArg _ ((exteriorPowerZeroIso R).hom_inv_id_app M)).trans (Category.comp_id _)).symm

/-- Up to `⋀¹ M ≅ M` and `cyclesKoszulComplexZeroIso`, the map from `⋀¹ M` to the degree-zero cycles
of the Koszul complex of `φ` is `φ`. -/
@[reassoc (attr := simp)]
theorem toCycles_cyclesKoszulComplexZeroIso_hom :
    (koszulComplex φ).toCycles 1 0 ≫ (cyclesKoszulComplexZeroIso φ).hom =
      (exteriorPowerOneIso R).hom.app M ≫ φ := by
  rw [← koszulDifferential_zero_comp_exteriorPowerZeroIso_hom_app, ← koszulComplex_d,
    cyclesKoszulComplexZeroIso_hom]
  exact HomologicalComplex.toCycles_i_assoc _ _ _ _

/-- For an epimorphism `φ : M ⟶ R`, the Koszul complex breaks up into the short exact sequences
`0 ⟶ Zₙ₊₁ ⟶ ⋀ⁿ⁺¹ M ⟶ Zₙ ⟶ 0` of its cycles. -/
theorem shortExact_cycles_koszulComplex [Epi φ] (n : ℕ) :
    (ShortComplex.mk ((koszulComplex φ).iCycles (n + 1)) ((koszulComplex φ).toCycles (n + 1) n)
      ((koszulComplex φ).iCycles_toCycles (n + 1) n)).ShortExact :=
  (koszulComplex φ).shortExact_mk_iCycles_toCycles (n + 1) n (by simp)
    ((acyclic_koszulComplex_iff φ).2 ‹_› n)

end SheafOfModules

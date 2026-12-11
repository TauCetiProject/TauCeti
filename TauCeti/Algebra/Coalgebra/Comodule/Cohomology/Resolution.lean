/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Cofree
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# The cobar resolution of a comodule

Let `H` be a bialgebra over a commutative ring `R` and `M` a right `H`-comodule. The cobar
resolution of `M` is the complex of comodules

`0 → M → M ⊗ H → M ⊗ H ⊗ H → ⋯`,

whose term of degree `n` is the cofree comodule on the Hochschild cochains `Cⁿ(H, M) = M ⊗ H^⊗n`,
that is `M ⊗ H^⊗(n+1)` with `H` coacting on the last factor. The augmentation `M → M ⊗ H` is the
coaction, and the differential `M ⊗ H^⊗(n+1) → M ⊗ H^⊗(n+2)` is the alternating sum of the
cofaces `δ₀, …, δₙ₊₁` of the Hochschild complex in degree `n + 1`, all except the last coface,
which appends a unit (`cobarResolutionD`). These maps are comodule morphisms, and on underlying
modules the augmented complex is contracted by the counit of the last factor, so it is a resolution
(`quasiIso_toCobarResolution_app`) when `H` is flat. Its terms are cofree, hence have vanishing
positive Hochschild cohomology.

On the invariants `n ⊗ 1` of a cofree term, the differential restricts to the Hochschild
differential (`cobarResolutionD_tmul_one`), so the invariants of the cobar resolution are the
Hochschild complex. This is the comparison of Hochschild cohomology with the right derived
functors of the invariants.

The resolution is functorial in `M`: a comodule morphism acts on the first tensor factor.

## Main declarations

* `TauCeti.Comodule.Cohomology.cobarResolutionD`: the differential of the cobar resolution.
* `TauCeti.Comodule.Cohomology.cobarResolution`: the cobar resolution, as a functor to complexes of
  comodules.
* `TauCeti.Comodule.Cohomology.toCobarResolution`: its augmentation, given by the coaction.
* `TauCeti.Comodule.Cohomology.quasiIso_toCobarResolution_app`: the cobar resolution is a
  resolution.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v

variable (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]
variable (M : Type v) [AddCommGroup M] [Module R M] [Comodule R H M]

attribute [local instance] cofree

/-! ### The differential -/

/-- The differential `M ⊗ H^⊗(n+1) → M ⊗ H^⊗(n+2)` of the cobar resolution: the alternating sum
`∑ᵢ (-1)ⁱ δᵢ` of the Hochschild cofaces of degree `n + 1` over `0 ≤ i ≤ n + 1`, omitting the
last coface, which appends the unit of `H`. -/
noncomputable def cobarResolutionD (n : ℕ) :
    hochschildCochains R H M (n + 1) →ₗ[R] hochschildCochains R H M (n + 2) :=
  hochschildDifferential R H M (n + 1) +
    ((-1 : R) ^ (n + 1)) • hochschildCoface R H M (n + 1) (Fin.last (n + 2))

/-- The differential of the cobar resolution is the Hochschild differential, with the last coface
removed. -/
theorem cobarResolutionD_apply (n : ℕ) (x : hochschildCochains R H M (n + 1)) :
    cobarResolutionD R H M n x =
      hochschildDifferential R H M (n + 1) x +
        ((-1 : R) ^ (n + 1)) • (x ⊗ₜ[R] (1 : H) : hochschildCochains R H M (n + 2)) := by
  rw [cobarResolutionD, LinearMap.add_apply, LinearMap.smul_apply, hochschildCoface_last_apply]

/-- On `x ⊗ h`, the differential of the cobar resolution is
`d x ⊗ h + (-1)ⁿ⁺¹ (x ⊗ Δ h - x ⊗ 1 ⊗ h)`. -/
theorem cobarResolutionD_tmul (n : ℕ) (x : hochschildCochains R H M n) (h : H) :
    cobarResolutionD R H M n (x ⊗ₜ h) =
      (hochschildDifferential R H M n x ⊗ₜ h : hochschildCochains R H M (n + 2)) +
      ((-1 : R) ^ (n + 1)) • ((TensorProduct.assoc R (hochschildCochains R H M n) H H).symm
        (x ⊗ₜ Coalgebra.comul h) - (x ⊗ₜ 1) ⊗ₜ h : hochschildCochains R H M (n + 2)) := by
  rw [cobarResolutionD_apply, hochschildDifferential_succ_tmul]
  module

/-- On the invariants `x ⊗ 1` of a cofree term, the differential of the cobar resolution is the
Hochschild differential: it sends `x ⊗ 1` to `d x ⊗ 1`. -/
@[simp]
theorem cobarResolutionD_tmul_one (n : ℕ) (x : hochschildCochains R H M n) :
    cobarResolutionD R H M n (x ⊗ₜ 1) =
      (hochschildDifferential R H M n x ⊗ₜ 1 : hochschildCochains R H M (n + 2)) := by
  rw [cobarResolutionD_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.assoc_symm_tmul, sub_self, smul_zero, add_zero]

/-- The differential of the cobar resolution squares to zero. -/
@[simp]
theorem cobarResolutionD_cobarResolutionD (n : ℕ) (x : hochschildCochains R H M (n + 1)) :
    cobarResolutionD R H M (n + 1) (cobarResolutionD R H M n x) = 0 := by
  rw [cobarResolutionD_apply R H M n x, map_add, map_smul, cobarResolutionD_tmul_one,
    cobarResolutionD_apply, hochschildDifferential_hochschildDifferential, zero_add, pow_succ]
  module

/-- The coaction is followed by zero in the cobar resolution. -/
@[simp]
theorem cobarResolutionD_zero_coact (m : M) :
    cobarResolutionD R H M 0 (Comodule.coact (R := R) (C := H) (M := M) m) = 0 := by
  have h : Comodule.coact (R := R) (C := H) (M := M) m =
      hochschildDifferential R H M 0 m + (m ⊗ₜ (1 : H) : hochschildCochains R H M 1) := by
    rw [hochschildDifferential_zero_apply, sub_add_cancel]
  rw [h, map_add, cobarResolutionD_tmul_one, cobarResolutionD_apply,
    hochschildDifferential_hochschildDifferential]
  module

/-- The differential of the cobar resolution in terms of the cofree structure: `d ⊗ id`, plus
`(-1)ⁿ⁺¹` times the cofree coaction, plus `(-1)ⁿ⁺²` times the insertion of a unit before the last
factor. -/
theorem cobarResolutionD_eq (n : ℕ) :
    cobarResolutionD R H M n = (hochschildDifferential R H M n).rTensor H +
      ((-1 : R) ^ (n + 1)) • cofreeCoact R H (hochschildCochains R H M n) +
        ((-1 : R) ^ (n + 2)) • (hochschildCoface R H M n (Fin.last (n + 1))).rTensor H :=
  TensorProduct.ext' fun x h ↦ by
    rw [cobarResolutionD_tmul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.rTensor_tmul,
      cofreeCoact_tmul]
    rw [hochschildCoface_last_apply, pow_succ]
    module

/-- The differential of the cobar resolution as a morphism of cofree comodules. -/
noncomputable def cobarResolutionDHom (n : ℕ) :
    Hom R H (hochschildCochains R H M n ⊗[R] H)
      (hochschildCochains R H M (n + 1) ⊗[R] H) :=
  Hom.cofreeMap (C := H) (hochschildDifferential R H M n) +
    ((-1 : R) ^ (n + 1)) • Hom.cofreeUnit (hochschildCochains R H M n ⊗[R] H) +
      ((-1 : R) ^ (n + 2)) •
        Hom.cofreeMap (C := H) (hochschildCoface R H M n (Fin.last (n + 1)))

/-- The underlying linear map of `cobarResolutionDHom` is `cobarResolutionD`. -/
@[simp]
theorem cobarResolutionDHom_toLinearMap (n : ℕ) :
    (cobarResolutionDHom R H M n).toLinearMap = cobarResolutionD R H M n := by
  rw [cobarResolutionD_eq]
  simp only [cobarResolutionDHom, Hom.add_toLinearMap, Hom.smul_toLinearMap,
    Hom.cofreeMap_toLinearMap, Hom.cofreeUnit_toLinearMap]
  rfl

/-- `cobarResolutionDHom` acts as `cobarResolutionD`. -/
@[simp]
theorem cobarResolutionDHom_apply (n : ℕ) (x : hochschildCochains R H M (n + 1)) :
    cobarResolutionDHom R H M n x = cobarResolutionD R H M n x :=
  LinearMap.congr_fun (cobarResolutionDHom_toLinearMap R H M n) x

/-! ### The contraction by the counit of the last factor -/

/-- In positive degrees, the counit of the last factor contracts the cobar resolution, up to
sign: `ε ∘ d - d ∘ ε = (-1)ⁿ`. -/
theorem cofreeCounit_cobarResolutionD_sub (n : ℕ) (y : hochschildCochains R H M (n + 2)) :
    cofreeCounit R H (hochschildCochains R H M (n + 2)) (cobarResolutionD R H M (n + 1) y) -
        cobarResolutionD R H M n (cofreeCounit R H (hochschildCochains R H M (n + 1)) y) =
      ((-1 : R) ^ n) • y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, smul_add, ← hy, ← hz]; abel
  | tmul x h =>
    rw [cobarResolutionD_tmul, cofreeCounit_tmul, map_smul, cobarResolutionD_apply, map_add,
      map_smul, map_sub, cofreeCounit_tmul, ← cofreeCoact_tmul, cofreeCounit_comp_cofreeCoact_apply,
      cofreeCounit_tmul, pow_succ, pow_succ]
    module

/-- In degree zero, the counit of the last factor and the coaction contract the augmented cobar
resolution, up to sign: `ε ∘ d - ρ ∘ ε = -1`. -/
theorem cofreeCounit_cobarResolutionD_zero_sub (y : hochschildCochains R H M 1) :
    cofreeCounit R H (hochschildCochains R H M 1) (cobarResolutionD R H M 0 y) -
        Comodule.coact (R := R) (C := H) (M := M) (cofreeCounit R H M y) = -y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, neg_add, ← hy, ← hz]; abel
  | tmul m h =>
    rw [cobarResolutionD_tmul, cofreeCounit_tmul, map_smul, map_add, map_smul, map_sub,
      cofreeCounit_tmul, ← cofreeCoact_tmul, cofreeCounit_comp_cofreeCoact_apply, cofreeCounit_tmul,
      hochschildDifferential_zero_apply]
    module

/-- The cobar resolution is exact in positive degrees, on underlying modules. -/
theorem cobarResolutionD_exact (n : ℕ) :
    Function.Exact (cobarResolutionD R H M n) (cobarResolutionD R H M (n + 1)) := by
  intro y
  refine ⟨fun hy ↦
    ⟨-((-1 : R) ^ n) • cofreeCounit R H (hochschildCochains R H M (n + 1)) y, ?_⟩, ?_⟩
  · have h := cofreeCounit_cobarResolutionD_sub R H M n y
    rw [hy, map_zero, zero_sub] at h
    rw [map_smul, neg_smul, ← smul_neg, h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]
  · rintro ⟨x, rfl⟩
    exact cobarResolutionD_cobarResolutionD R H M n x

/-- The augmented cobar resolution is exact at its term of degree zero, on underlying modules: the
kernel of the differential is the image of the coaction. -/
theorem coact_cobarResolutionD_exact :
    Function.Exact (Comodule.coact (R := R) (C := H) (M := M)) (cobarResolutionD R H M 0) := by
  intro y
  refine ⟨fun hy ↦ ⟨cofreeCounit R H M y, ?_⟩, ?_⟩
  · have h := cofreeCounit_cobarResolutionD_zero_sub R H M y
    rw [hy, map_zero, zero_sub, neg_inj] at h
    exact h
  · rintro ⟨m, rfl⟩
    exact cobarResolutionD_zero_coact R H M m

/-! ### The cobar resolution as a complex of comodules -/

/-- The cobar resolution of `M`: the complex of cofree comodules `M ⊗ H^⊗(n+1)` with differential
`cobarResolutionD`. -/
-- Exposed so that the terms of the complex unfold to the cofree comodules in the statements
-- below.
@[expose] noncomputable def cobarResolutionObj : CochainComplex (ComoduleCat.{u, v, v} R H) ℕ :=
  CochainComplex.of (fun n ↦ ComoduleCat.of R H (hochschildCochains R H M n ⊗[R] H))
    (fun n ↦ ComoduleCat.ofHom R H (cobarResolutionDHom R H M n)) fun n ↦
      ComoduleCat.hom_ext R H fun x ↦
        (congrArg _ (cobarResolutionDHom_apply R H M n x)).trans
          ((cobarResolutionDHom_apply R H M (n + 1) _).trans
            (cobarResolutionD_cobarResolutionD R H M n x))

/-- The term of degree `n` of the cobar resolution is the cofree comodule `M ⊗ H^⊗(n+1)`. -/
@[simp]
theorem cobarResolutionObj_X (n : ℕ) :
    (cobarResolutionObj R H M).X n = ComoduleCat.of R H (hochschildCochains R H M n ⊗[R] H) :=
  (rfl)

/-- The differential of the cobar resolution is `cobarResolutionDHom`. -/
theorem cobarResolutionObj_d (n : ℕ) :
    (cobarResolutionObj R H M).d n (n + 1) = ComoduleCat.ofHom R H (cobarResolutionDHom R H M n) :=
  CochainComplex.of_d (d := fun n ↦ ComoduleCat.ofHom R H (cobarResolutionDHom R H M n)) _ n

/-- The differential of the cobar resolution is `cobarResolutionD`. -/
theorem cobarResolutionObj_d_apply (n : ℕ) (x : hochschildCochains R H M (n + 1)) :
    (cobarResolutionObj R H M).d n (n + 1) x = cobarResolutionD R H M n x := by
  rw [cobarResolutionObj_d]
  exact cobarResolutionDHom_apply R H M n x

/-! ### Functoriality -/

section Functoriality

variable {R H M} {N : Type v} [AddCommGroup N] [Module R N] [Comodule R H N]

/-- The differential of the cobar resolution commutes with the maps induced by a comodule
morphism. -/
theorem cobarResolutionD_cochainsMap (f : Hom R H M N) (n : ℕ)
    (x : hochschildCochains R H M (n + 1)) :
    cobarResolutionD R H N n (cochainsMap f (n + 1) x) =
      cochainsMap f (n + 2) (cobarResolutionD R H M n x) := by
  rw [cobarResolutionD_apply, cobarResolutionD_apply, map_add, map_smul, cochainsMap_succ_tmul]
  exact congrArg (· + _) (LinearMap.congr_fun (hochschildDifferential_comp_cochainsMap f (n + 1)) x)

/-- The differential of the cobar resolution commutes with the cofree maps induced by a comodule
morphism, as comodule morphisms. -/
private theorem cobarResolutionDHom_comp_cofreeMap (f : Hom R H M N) (n : ℕ) :
    (cobarResolutionDHom R H N n).comp (Hom.cofreeMap (cochainsMap f n)) =
      (Hom.cofreeMap (cochainsMap f (n + 1))).comp (cobarResolutionDHom R H M n) :=
  Hom.ext fun x ↦ by
    rw [Hom.comp_apply, Hom.comp_apply, Hom.cofreeMap_apply, Hom.cofreeMap_apply,
      ← cochainsMap_succ, ← cochainsMap_succ, cobarResolutionDHom_apply, cobarResolutionDHom_apply]
    exact cobarResolutionD_cochainsMap f n x

/-- The map of cobar resolutions induced by a comodule morphism, acting on the first factor. -/
noncomputable def cobarResolutionMap (f : Hom R H M N) :
    cobarResolutionObj R H M ⟶ cobarResolutionObj R H N :=
  CochainComplex.ofHom (fun n ↦ ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap f n)))
    fun n ↦ by
      rw [cobarResolutionObj_d, cobarResolutionObj_d]
      -- Composition in `ComoduleCat` is composition of comodule morphisms.
      exact (cobarResolutionDHom_comp_cofreeMap f n).symm

/-- The components of `cobarResolutionMap f` are the cofree maps of the maps induced on cochains. -/
@[simp]
theorem cobarResolutionMap_f (f : Hom R H M N) (n : ℕ) :
    (cobarResolutionMap f).f n = ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap f n)) :=
  (rfl)

end Functoriality

/-- The coaction is followed by zero in the cobar resolution, as comodule morphisms. -/
private theorem cobarResolutionDHom_comp_cofreeUnit :
    (cobarResolutionDHom R H M 0).comp (Hom.cofreeUnit M) = 0 :=
  Hom.ext fun m ↦ by
    rw [Hom.comp_apply, Hom.cofreeUnit_apply, cobarResolutionDHom_apply, Hom.zero_apply]
    exact cobarResolutionD_zero_coact R H M m

/-- The cobar resolution, as a functor from comodules to complexes of comodules. -/
-- Exposed so that its value on a comodule `M` is, by definition, `cobarResolutionObj R H M`.
@[expose, simps obj]
noncomputable def cobarResolution :
    ComoduleCat.{u, v, v} R H ⥤ CochainComplex (ComoduleCat.{u, v, v} R H) ℕ where
  obj M := cobarResolutionObj R H M
  map f := cobarResolutionMap f
  map_id M := by
    ext n : 1
    rw [cobarResolutionMap_f, HomologicalComplex.id_f]
    -- The identity of `ComoduleCat` is the identity comodule morphism.
    exact congrArg (ComoduleCat.ofHom R H)
      ((congrArg Hom.cofreeMap (cochainsMap_id n)).trans Hom.cofreeMap_id)
  map_comp f g := by
    ext n : 1
    rw [cobarResolutionMap_f, HomologicalComplex.comp_f, cobarResolutionMap_f, cobarResolutionMap_f]
    -- Composition in `ComoduleCat` is composition of comodule morphisms.
    exact congrArg (ComoduleCat.ofHom R H)
      ((congrArg Hom.cofreeMap (cochainsMap_comp g f n)).trans (Hom.cofreeMap_comp _ _))

/-- The cobar resolution acts on morphisms by `cobarResolutionMap`. -/
@[simp]
theorem cobarResolution_map {M N : ComoduleCat.{u, v, v} R H} (f : M ⟶ N) :
    (cobarResolution R H).map f = cobarResolutionMap f :=
  (rfl)

/-- The augmentation on one comodule, given by the coaction. -/
private noncomputable def toCobarResolutionApp (M : ComoduleCat.{u, v, v} R H) :
    (CochainComplex.single₀ (ComoduleCat R H)).obj M ⟶ (cobarResolution R H).obj M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨ComoduleCat.ofHom R H (Hom.cofreeUnit M),
      (congrArg (ComoduleCat.ofHom R H (Hom.cofreeUnit M) ≫ ·)
        (cobarResolutionObj_d R H M 0)).trans
        (cobarResolutionDHom_comp_cofreeUnit R H M)⟩

/-- The augmentation on one comodule is the coaction in degree zero. -/
@[simp]
private theorem toCobarResolutionApp_f_zero (M : ComoduleCat.{u, v, v} R H) :
    (toCobarResolutionApp R H M).f 0 = ComoduleCat.ofHom R H (Hom.cofreeUnit M) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The augmentation `M → M ⊗ H` of the cobar resolution, given by the coaction. -/
noncomputable def toCobarResolution :
    CochainComplex.single₀ (ComoduleCat.{u, v, v} R H) ⟶ cobarResolution R H where
  app M := toCobarResolutionApp R H M
  naturality M N f := HomologicalComplex.from_single_hom_ext <| by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
      toCobarResolutionApp_f_zero, toCobarResolutionApp_f_zero,
      cobarResolution_map, cobarResolutionMap_f]
    have hunit (X : ComoduleCat.{u, v, v} R H) :
        (ComoduleCat.cofreeAdjunction R H).unit.app X =
          ComoduleCat.ofHom R H (Hom.cofreeUnit X) := by
      refine (ComoduleCat.ofHom_hom R H
        ((ComoduleCat.cofreeAdjunction R H).unit.app X)).symm.trans ?_
      apply congrArg (ComoduleCat.ofHom R H)
      apply Hom.ext
      intro x
      exact LinearMap.congr_fun
        ((ComoduleCat.cofreeAdjunction_unit_app_toLinearMap R H X).trans
          (Hom.cofreeUnit_toLinearMap (R := R) (C := H) (P := X)).symm) x
    have hmap : (ComoduleCat.cofreeFunctor R H).map
          ((forget₂ (ComoduleCat R H) (ModuleCat R)).map f) =
        ComoduleCat.ofHom R H (Hom.cofreeMap (cochainsMap f 0)) := by
      refine (ComoduleCat.ofHom_hom R H ((ComoduleCat.cofreeFunctor R H).map
        ((forget₂ (ComoduleCat R H) (ModuleCat R)).map f))).symm.trans ?_
      apply congrArg (ComoduleCat.ofHom R H)
      apply Hom.ext
      intro x
      change (((ComoduleCat.cofreeFunctor R H).map
        ((forget₂ (ComoduleCat R H) (ModuleCat R)).map f)).toLinearMap x) =
        ((Hom.cofreeMap (cochainsMap f 0)).toLinearMap x)
      rw [ComoduleCat.cofreeFunctor_map_toLinearMap, Hom.cofreeMap_toLinearMap,
        cochainsMap_zero]
      rfl
    have h := ((ComoduleCat.cofreeAdjunction R H).unit_naturality f).symm
    rw [hunit N, hunit M, hmap] at h
    exact h

/-- The augmentation of the cobar resolution is the coaction. -/
@[simp]
theorem toCobarResolution_app_f_zero (M : ComoduleCat.{u, v, v} R H) :
    ((toCobarResolution R H).app M).f 0 = ComoduleCat.ofHom R H (Hom.cofreeUnit M) :=
  toCobarResolutionApp_f_zero R H M

/-- **The cobar resolution is a resolution.** For a flat bialgebra `H`, the augmentation
`M → M ⊗ H` makes `M ⊗ H → M ⊗ H^⊗2 → ⋯` a resolution of `M` by cofree comodules. -/
instance quasiIso_toCobarResolution_app [Module.Flat R H] (M : ComoduleCat.{u, v, v} R H) :
    QuasiIso ((toCobarResolution R H).app M) where
  quasiIsoAt n := by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have e₀ : ⇑(((toCobarResolution R H).app M).f 0) =
            ⇑(Comodule.coact (R := R) (C := H) (M := ↑M.toSemimoduleCat)) := by
          rw [toCobarResolution_app_f_zero]
          exact funext (Hom.cofreeUnit_apply (R := R) (C := H) (P := ↑M.toSemimoduleCat))
        have e₁ : ⇑(((cobarResolution R H).obj M).d 0 1) =
            ⇑(cobarResolutionD R H M 0) := funext (cobarResolutionObj_d_apply R H M 0)
        refine ⟨ShortComplex.comoduleCat_exact_iff_function_exact _ |>.2 ?_,
          (forget₂ _ (ModuleCat.{v} R)).mono_of_mono_map
            ((ModuleCat.mono_iff_injective _).2 ?_)⟩
        · simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂,
            HomologicalComplex.shortComplexFunctor'_obj_g]
          rw [e₀, e₁]
          exact coact_cobarResolutionD_exact R H M
        · simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂]
          rw [toCobarResolution_app_f_zero]
          exact coact_injective (R := R) (C := H) (M := M)
      all_goals simp
    | succ n =>
      rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
        ShortComplex.comoduleCat_exact_iff_function_exact]
      simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
        HomologicalComplex.shortComplexFunctor'_obj_g]
      have e₁ : ⇑(((cobarResolution R H).obj M).d n (n + 1)) = ⇑(cobarResolutionD R H M n) :=
        funext (cobarResolutionObj_d_apply R H M n)
      have e₂ : ⇑(((cobarResolution R H).obj M).d (n + 1) (n + 1 + 1)) =
          ⇑(cobarResolutionD R H M (n + 1)) :=
        funext (cobarResolutionObj_d_apply R H M (n + 1))
      rw [e₁, e₂]
      exact cobarResolutionD_exact R H M n

end TauCeti.Comodule.Cohomology

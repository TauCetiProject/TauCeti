/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ExtendedAffine.Verma
public import TauCeti.Algebra.Lie.Current.Positive
import TauCeti.Algebra.Lie.Current.Coefficient
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Character

/-!
# Extended Verma modules are induced, and nonzero

Let `ĝ' = (L((t)) ⊕ R K) ⋊ R d` be the extended affine algebra of an invariant symmetric form on a
Lie algebra `L`, let `B` be a Lie subalgebra of `L` with a character `χ`, and let `a, δ ∈ R`. The
extended Verma module `M(χ, δ)` at the central value `a` was presented as a quotient of
`U' = U(ĝ') / (ι K - a)` by explicit relations. This file identifies it with the module induced from
a character of a Lie subalgebra of `ĝ'`, and deduces that it is nonzero.

The currents `u` of nonnegative order whose constant term lies in `B`, together with `K` and `d`,
form a Lie subalgebra `P` of `ĝ'` (`TauCeti.CurrentAlgebra.extendedVermaSubalgebra`): the constant
term is multiplicative on currents of nonnegative order, and the degree derivation kills it. The
residue cocycle vanishes on currents of nonnegative order, so

`u + z K + t d ↦ χ(u₀) + a z + δ t`, for `u₀` the constant term of `u`,

is a character of `P` (`TauCeti.CurrentAlgebra.extendedVermaCharacter`). The class of `w ∈ U(ĝ')`
in `U'` lies in the left ideal defining `M(χ, δ)` exactly when `w` lies in the left ideal of `U(ĝ')`
induced from this character (`TauCeti.CurrentAlgebra.mk_mem_extendedVermaLeftIdeal_iff`). This is
the form to which the Poincaré--Birkhoff--Witt theorem for induced modules applies. Over a field
the induced left ideal is proper, so the generator of `M(χ, δ)` is nonzero
(`TauCeti.CurrentAlgebra.extendedVermaGenerator_ne_zero`), for every `χ`, `δ` and `a`.

## Main definitions

* `TauCeti.CurrentAlgebra.extendedVermaSubalgebra`: the Lie subalgebra `P` of `ĝ'`.
* `TauCeti.CurrentAlgebra.extendedVermaCharacter`: the character of `P` inducing `M(χ, δ)`.

## Main results

* `TauCeti.CurrentAlgebra.mk_mem_extendedVermaLeftIdeal_iff`: `M(χ, δ)` is induced from this
  character.
* `TauCeti.CurrentAlgebra.extendedVermaLeftIdeal_ne_top` and
  `TauCeti.CurrentAlgebra.extendedVermaGenerator_ne_zero`: over a field, `M(χ, δ)` is nonzero.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, 3rd ed., Cambridge University Press, 1990,
  §9.2, for Verma modules over Kac--Moody algebras as induced modules.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open HahnSeries LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι ι_ofProd ofProd_symm_centralElement)

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "C" => currentAlgebra R L

/-! ### The inducing subalgebra and its character -/

section Subalgebra

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "E" => ofTwoCocycle c
local notation "E'" => extendedResidueExtension Φ hΦ hΦs
local notation "eE" => extendedResidueExtensionProdEquiv Φ hΦ hΦs
local notation "∂" => vectorFieldExtensionDerivation Φ hΦ hΦs (single 1 1)

/-- The constant term of a bracket of currents of nonnegative order is the bracket of the constant
terms. -/
private theorem coeff_zero_lie {u v : C} (hu : u ∈ orderSubmodule R L 0)
    (hv : v ∈ orderSubmodule R L 0) :
    coeff R L 0 ⁅u, v⁆ = ⁅coeff R L 0 u, coeff R L 0 v⁆ := by
  simp [coeff_lie_eq_sum R L hu hv]

/-- The current underlying a bracket in `ĝ'`, for elements written in the coordinates `(x, t)` of
`x + t d`. -/
private theorem proj_fst_symm_lie (y y' : E') :
    ofTwoCocycle.proj c ((eE).symm ⁅y, y'⁆).1 =
      ⁅ofTwoCocycle.proj c ((eE).symm y).1, ofTwoCocycle.proj c ((eE).symm y').1⁆ +
        ((eE).symm y).2 • vectorFieldDerivation R L (single 1 1)
          (ofTwoCocycle.proj c ((eE).symm y').1) -
        ((eE).symm y').2 • vectorFieldDerivation R L (single 1 1)
          (ofTwoCocycle.proj c ((eE).symm y).1) := by
  obtain ⟨p, rfl⟩ := (eE).surjective y
  obtain ⟨q, rfl⟩ := (eE).surjective y'
  rw [lie_extendedResidueExtensionProdEquiv]
  simp only [LinearEquiv.symm_apply_apply, map_sub, map_add, map_smul, LieHom.map_lie,
    proj_vectorFieldExtensionDerivation]

/-- A bracket in `ĝ'` has no component along `d`. -/
private theorem snd_symm_lie (y y' : E') : ((eE).symm ⁅y, y'⁆).2 = 0 := by
  obtain ⟨p, rfl⟩ := (eE).surjective y
  obtain ⟨q, rfl⟩ := (eE).surjective y'
  rw [lie_extendedResidueExtensionProdEquiv, LinearEquiv.symm_apply_apply]

/-- The central coordinate vanishes on the brackets of elements of `ĝ'` whose currents have
nonnegative order. -/
private theorem centralCoordinateForm_fst_symm_lie (a : R) {y y' : E'}
    (hy : ofTwoCocycle.proj c ((eE).symm y).1 ∈ orderSubmodule R L 0)
    (hy' : ofTwoCocycle.proj c ((eE).symm y').1 ∈ orderSubmodule R L 0) :
    centralCoordinateForm Φ hΦ hΦs a ((eE).symm ⁅y, y'⁆).1 = 0 := by
  have hd (x : E) : centralCoordinateForm Φ hΦ hΦs a (∂ x) = 0 := by
    simp [centralCoordinateForm_apply]
  obtain ⟨p, rfl⟩ := (eE).surjective y
  obtain ⟨q, rfl⟩ := (eE).surjective y'
  rw [LinearEquiv.symm_apply_apply] at hy hy'
  rw [lie_extendedResidueExtensionProdEquiv, LinearEquiv.symm_apply_apply, map_sub, map_add,
    map_smul, map_smul, hd, hd, centralCoordinateForm_lie_eq_zero Φ hΦ hΦs a 0 _ (by simpa using hy)
      _ (by simpa using hy')]
  simp

/-- The degree derivation preserves the currents of nonnegative order. -/
private theorem vectorFieldDerivation_single_one_mem {u : C} (hu : u ∈ orderSubmodule R L 0) :
    vectorFieldDerivation R L (single 1 1) u ∈ orderSubmodule R L 0 := by
  simpa using vectorFieldDerivation_mem_orderSubmodule (P := 1)
    (HahnSeries.orderTop_single_le (r := (1 : R))) hu

/-- The constant term of the current underlying a bracket in `ĝ'` is the bracket of the constant
terms, for currents of nonnegative order: the degree derivation kills constant terms. -/
private theorem coeff_zero_proj_lie {y y' : E'}
    (hy : ofTwoCocycle.proj c ((eE).symm y).1 ∈ orderSubmodule R L 0)
    (hy' : ofTwoCocycle.proj c ((eE).symm y').1 ∈ orderSubmodule R L 0) :
    coeff R L 0 (ofTwoCocycle.proj c ((eE).symm ⁅y, y'⁆).1) =
      ⁅coeff R L 0 (ofTwoCocycle.proj c ((eE).symm y).1),
        coeff R L 0 (ofTwoCocycle.proj c ((eE).symm y').1)⁆ := by
  rw [proj_fst_symm_lie, map_sub, map_add, map_smul, map_smul,
    coeff_vectorFieldDerivation_single_one, coeff_vectorFieldDerivation_single_one, zero_smul,
    zero_smul, smul_zero, smul_zero, sub_zero, add_zero, coeff_zero_lie hy hy']

/-- **The inducing subalgebra of an extended Verma module**: for a Lie subalgebra `B` of `L`, the
elements `u + z K + t d` of the extended affine algebra for which `u` has nonnegative order and its
constant term lies in `B`. For `L` semisimple and `B` a Borel subalgebra, it is the Borel
subalgebra `(B ⊗ 1 ⊕ t L⟦t⟧) ⊕ R K ⊕ R d` of `ĝ'`. -/
def extendedVermaSubalgebra (B : LieSubalgebra R L) : LieSubalgebra R E' where
  toSubmodule := (orderSubmodule R L 0 ⊓ B.toSubmodule.comap (coeff R L 0)).comap
    ((ofTwoCocycle.proj c).toLinearMap ∘ₗ LinearMap.fst R E R ∘ₗ (eE).symm.toLinearMap)
  lie_mem' {y y'} hy hy' := by
    obtain ⟨h₁, h₂⟩ := hy
    obtain ⟨h₁', h₂'⟩ := hy'
    refine ⟨?_, ?_⟩
    · change ofTwoCocycle.proj c ((eE).symm ⁅y, y'⁆).1 ∈ orderSubmodule R L 0
      rw [proj_fst_symm_lie]
      exact sub_mem (add_mem (by simpa using lie_mem_orderSubmodule R L h₁ h₁')
        (Submodule.smul_mem _ _ (vectorFieldDerivation_single_one_mem h₁')))
        (Submodule.smul_mem _ _ (vectorFieldDerivation_single_one_mem h₁))
    · change coeff R L 0 (ofTwoCocycle.proj c ((eE).symm ⁅y, y'⁆).1) ∈ B
      rw [coeff_zero_proj_lie Φ hΦ hΦs h₁ h₁']
      exact B.lie_mem h₂ h₂'

variable {B : LieSubalgebra R L}

/-- Membership in the inducing subalgebra, in the coordinates `(x, t)` of `x + t d`. -/
theorem mem_extendedVermaSubalgebra {y : E'} : y ∈ extendedVermaSubalgebra Φ hΦ hΦs B ↔
    ofTwoCocycle.proj c ((eE).symm y).1 ∈ orderSubmodule R L 0 ∧
      coeff R L 0 (ofTwoCocycle.proj c ((eE).symm y).1) ∈ B :=
  Iff.rfl

/-- The element `u + z K + t d` lies in the inducing subalgebra exactly when `u` has nonnegative
order and constant term in `B`. -/
@[simp]
theorem toExtendedResidueExtension_add_smul_degreeElement_mem_extendedVermaSubalgebra {x : E}
    {t : R} : toExtendedResidueExtension Φ hΦ hΦs x + t • degreeElement Φ hΦ hΦs ∈
        extendedVermaSubalgebra Φ hΦ hΦs B ↔
      ofTwoCocycle.proj c x ∈ orderSubmodule R L 0 ∧
        coeff R L 0 (ofTwoCocycle.proj c x) ∈ B := by
  simp [mem_extendedVermaSubalgebra]

/-- **The inducing character of an extended Verma module**:
`u + z K + t d ↦ χ(u₀) + a z + δ t`, for `u₀` the constant term of `u`. -/
def extendedVermaCharacter (a : R) (χ : LieCharacter R B) (δ : R) :
    LieCharacter R (extendedVermaSubalgebra Φ hΦ hΦs B) where
  toLinearMap := χ.toLinearMap ∘ₗ
      LinearMap.codRestrict B.toSubmodule (coeff R L 0 ∘ₗ (ofTwoCocycle.proj c).toLinearMap ∘ₗ
        LinearMap.fst R E R ∘ₗ (eE).symm.toLinearMap ∘ₗ
          (extendedVermaSubalgebra Φ hΦ hΦs B).toSubmodule.subtype) (fun y ↦ y.property.2) +
    (centralCoordinateForm Φ hΦ hΦs a ∘ₗ LinearMap.fst R E R + δ • LinearMap.snd R E R) ∘ₗ
      (eE).symm.toLinearMap ∘ₗ (extendedVermaSubalgebra Φ hΦ hΦs B).toSubmodule.subtype
  map_lie' {y y'} := by
    have hB : (⟨coeff R L 0 (ofTwoCocycle.proj c ((eE).symm ⁅(y : E'), (y' : E')⁆).1),
        ⁅y, y'⁆.property.2⟩ : B) =
          ⁅(⟨coeff R L 0 (ofTwoCocycle.proj c ((eE).symm y).1), y.property.2⟩ : B),
            ⟨coeff R L 0 (ofTwoCocycle.proj c ((eE).symm y').1), y'.property.2⟩⁆ :=
      Subtype.ext (coeff_zero_proj_lie Φ hΦ hΦs y.property.1 y'.property.1)
    change χ ⟨coeff R L 0 (ofTwoCocycle.proj c ((eE).symm ⁅(y : E'), (y' : E')⁆).1), _⟩ +
      (centralCoordinateForm Φ hΦ hΦs a ((eE).symm ⁅(y : E'), (y' : E')⁆).1 +
        δ * ((eE).symm ⁅(y : E'), (y' : E')⁆).2) = ⁅_, _⁆
    rw [hB, lieCharacter_apply_lie, snd_symm_lie,
      centralCoordinateForm_fst_symm_lie Φ hΦ hΦs a y.property.1 y'.property.1,
      LieRing.of_associative_ring_bracket]
    ring

/-- The value of the inducing character, in the coordinates `(x, t)` of `x + t d`. -/
theorem extendedVermaCharacter_apply (a : R) (χ : LieCharacter R B) (δ : R)
    (y : extendedVermaSubalgebra Φ hΦ hΦs B) :
    extendedVermaCharacter Φ hΦ hΦs a χ δ y =
      χ ⟨coeff R L 0 (ofTwoCocycle.proj c ((eE).symm y).1),
          ((mem_extendedVermaSubalgebra Φ hΦ hΦs).1 y.property).2⟩ +
        (centralCoordinateForm Φ hΦ hΦs a ((eE).symm y).1 + δ * ((eE).symm y).2) :=
  (rfl)

/-- **The inducing character on `u + z K + t d`** is `χ(u₀) + a z + δ t`. -/
@[simp]
theorem extendedVermaCharacter_mk (a : R) (χ : LieCharacter R B) (δ : R) {u : C}
    {z : TrivialLieModule R C R} {t : R}
    (h : toExtendedResidueExtension Φ hΦ hΦs (ofProd c (u, z)) + t • degreeElement Φ hΦ hΦs ∈
      extendedVermaSubalgebra Φ hΦ hΦs B) :
    extendedVermaCharacter Φ hΦ hΦs a χ δ ⟨_, h⟩ =
      χ ⟨coeff R L 0 u, by simpa using
        ((toExtendedResidueExtension_add_smul_degreeElement_mem_extendedVermaSubalgebra
          Φ hΦ hΦs).1 h).2⟩ + (a * TrivialLieModule.equiv R C R z + δ * t) := by
  simp [extendedVermaCharacter_apply]

end Subalgebra

/-! ### The extended Verma module as an induced module -/

section Induced

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)
  {B : LieSubalgebra R L} (χ : LieCharacter R B) (δ : R)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "E'" => extendedResidueExtension Φ hΦ hΦs
local notation "UE'" => UniversalEnvelopingAlgebra R E'
local notation "K'" => toExtendedResidueExtension Φ hΦ hΦs (centralElement c)
local notation "UK'" => CentralQuotient R K' a
local notation "mk'" => CentralQuotient.mk K' a
local notation "𝔍" => Submodule.span UE' (Set.range fun y : extendedVermaSubalgebra Φ hΦ hΦs B ↦
  UniversalEnvelopingAlgebra.ι R (y : E') -
    algebraMap R UE' (extendedVermaCharacter Φ hΦ hΦs a χ δ y))

/-- The relation of the inducing character at `u + z K + t d` lies in the induced left ideal. -/
private theorem ι_sub_algebraMap_mem_induced {u : C} (z : TrivialLieModule R C R) (t : R) (x : B)
    (hu : u ∈ orderSubmodule R L 0) (hx : coeff R L 0 u = x) :
    UniversalEnvelopingAlgebra.ι R (toExtendedResidueExtension Φ hΦ hΦs (ofProd c (u, z)) +
        t • degreeElement Φ hΦ hΦs) -
      algebraMap R UE' (χ x + (a * TrivialLieModule.equiv R C R z + δ * t)) ∈ 𝔍 := by
  have h : toExtendedResidueExtension Φ hΦ hΦs (ofProd c (u, z)) + t • degreeElement Φ hΦ hΦs ∈
      extendedVermaSubalgebra Φ hΦ hΦs B := by simpa [hx] using hu
  have hx' (hu : coeff R L 0 u ∈ B) : (⟨coeff R L 0 u, hu⟩ : B) = x := Subtype.ext hx
  exact Submodule.subset_span ⟨⟨_, h⟩, by simp only [extendedVermaCharacter_mk, hx']⟩

/-- The class in `U'` of the relation of the inducing character at `u + z K + t d` does not depend
on `z`, as `K` acts by `a`. -/
private theorem mk_ι_sub_algebraMap (u : C) (z : TrivialLieModule R C R) (t r : R) :
    mk' (UniversalEnvelopingAlgebra.ι R (toExtendedResidueExtension Φ hΦ hΦs (ofProd c (u, z)) +
        t • degreeElement Φ hΦ hΦs) -
      algebraMap R UE' (r + (a * TrivialLieModule.equiv R C R z + δ * t))) =
      (toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a u) - algebraMap R UK' r) +
        t • (CentralQuotient.ι K' a (degreeElement Φ hΦ hΦs) - algebraMap R UK' δ) := by
  rw [map_sub, AlgHom.commutes, ← CentralQuotient.ι_apply, map_add, map_smul,
    ← toExtendedEnveloping_ι, ι_ofProd, map_add, AlgHom.commutes, map_add, map_add, mul_comm δ,
    smul_sub, Algebra.smul_def t (algebraMap R UK' δ), ← map_mul _ t]
  abel

/-- The left ideal defining `M(χ, δ)` is contained in the image in `U'` of the left ideal induced
from the character of `P`. -/
private theorem exists_mk_eq_of_mem_extendedVermaLeftIdeal {x : UK'}
    (hx : x ∈ extendedVermaLeftIdeal Φ hΦ hΦs a χ δ) : ∃ w ∈ 𝔍, mk' w = x := by
  have : RingHomSurjective (mk' : UE' →+* UK') := ⟨CentralQuotient.mk_surjective _ _⟩
  suffices extendedVermaLeftIdeal Φ hΦ hΦs a χ δ ≤ (𝔍).map (mk' : UE' →+* UK').toSemilinearMap from
    this hx
  refine extendedVermaLeftIdeal_le_iff.2 ⟨fun u hu ↦ ?_, fun x ↦ ?_, ?_⟩
  · refine ⟨_, ι_sub_algebraMap_mem_induced Φ hΦ hΦs a χ δ 0 0 0
      (orderSubmodule_antitone R L zero_le_one hu)
      ((mem_orderSubmodule_iff R L 1 u).1 hu 0 one_pos), ?_⟩
    exact (mk_ι_sub_algebraMap Φ hΦ hΦs a δ u 0 0 _).trans (by simp)
  · refine ⟨_, ι_sub_algebraMap_mem_induced Φ hΦ hΦs a χ δ (u := 1 ⊗ₜ (x : L)) 0 0 x
      (single_zero_one (Γ := ℤ) (R := R) ▸ single_tmul_mem_orderSubmodule R L le_rfl 1 (x : L))
      (by simp [coeff_tmul]), ?_⟩
    exact (mk_ι_sub_algebraMap Φ hΦ hΦs a δ _ 0 0 _).trans (by simp)
  · refine ⟨_, ι_sub_algebraMap_mem_induced Φ hΦ hΦs a χ δ (u := 0) 0 1 0 (zero_mem _)
      (map_zero _), ?_⟩
    exact (mk_ι_sub_algebraMap Φ hΦ hΦs a δ 0 0 1 _).trans (by simp)

/-- **The extended Verma module is an induced module.** The class of `w ∈ U(ĝ')` in
`U' = U(ĝ') / (ι K - a)` lies in the left ideal defining `M(χ, δ)` exactly when `w` lies in the left
ideal of `U(ĝ')` induced from the character `u + z K + t d ↦ χ(u₀) + a z + δ t` of the subalgebra
`extendedVermaSubalgebra`. -/
theorem mk_mem_extendedVermaLeftIdeal_iff {w : UE'} :
    mk' w ∈ extendedVermaLeftIdeal Φ hΦ hΦs a χ δ ↔
      w ∈ Submodule.span UE' (Set.range fun y : extendedVermaSubalgebra Φ hΦ hΦs B ↦
        UniversalEnvelopingAlgebra.ι R (y : E') -
          algebraMap R UE' (extendedVermaCharacter Φ hΦ hΦs a χ δ y)) := by
  constructor
  · intro hw
    obtain ⟨w', hw', h⟩ := exists_mk_eq_of_mem_extendedVermaLeftIdeal Φ hΦ hΦs a χ δ hw
    -- `w - w'` is a multiple of `ι K - a`, the relation of the inducing character at `K`.
    obtain ⟨q, hq⟩ := (CentralQuotient.mk_eq_mk_iff a
      (toExtendedResidueExtension_centralElement_mem_center Φ hΦ hΦs)).1 h.symm
    rw [← sub_add_cancel w w', hq]
    refine add_mem (Submodule.smul_mem _ q ?_) hw'
    have hK := ι_sub_algebraMap_mem_induced Φ hΦ hΦs a χ δ (u := 0)
      ((TrivialLieModule.equiv R C R).symm 1) 0 0 (zero_mem _) (map_zero _)
    rw [← ofProd_symm_centralElement, Equiv.apply_symm_apply] at hK
    simpa using hK
  · intro hw
    suffices 𝔍 ≤ Ideal.comap (mk' : UE' →+* UK') (extendedVermaLeftIdeal Φ hΦ hΦs a χ δ) from
      this hw
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨x, t, rfl⟩ := exists_eq_add_smul_degreeElement Φ hΦ hΦs y
    obtain ⟨⟨u, z⟩, rfl⟩ := (ofProd c).surjective x
    have hu : u ∈ orderSubmodule R L 0 ∧ coeff R L 0 u ∈ B := by simpa using hy
    beta_reduce
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe, extendedVermaCharacter_mk,
      mk_ι_sub_algebraMap]
    refine add_mem ?_ (Submodule.smul_of_tower_mem _ t
      ι_degreeElement_sub_algebraMap_mem_extendedVermaLeftIdeal)
    -- `u` is its constant term plus a current of positive order.
    have h1 : u - 1 ⊗ₜ coeff R L 0 u ∈ orderSubmodule R L 1 := by
      refine (mem_orderSubmodule_iff R L 1 _).2 fun n hn ↦ ?_
      rcases (Int.le_sub_one_of_lt hn).lt_or_eq with h | rfl
      · have h0 : n < 0 := by simpa using h
        simp [coeff_tmul, (mem_orderSubmodule_iff R L 0 u).1 hu.1 n h0, HahnSeries.coeff_one,
          h0.ne]
      · simp [coeff_tmul]
    rw [← sub_add_cancel (envelopingι c a u) (envelopingι c a (1 ⊗ₜ coeff R L 0 u)), ← map_sub,
      map_add, add_sub_assoc]
    exact add_mem (extendedOrderLeftIdeal_le_extendedVermaLeftIdeal
      (toExtendedEnveloping_envelopingι_mem_extendedOrderLeftIdeal h1))
      (toExtendedEnveloping_envelopingι_one_tmul_sub_algebraMap_mem_extendedVermaLeftIdeal
        ⟨_, hu.2⟩)

end Induced

section Field

variable {K : Type*} [Field K] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  {B : LieSubalgebra K L} {χ : LieCharacter K B} {δ : K}

/-- **The left ideal defining the extended Verma module is proper** over a field. -/
theorem extendedVermaLeftIdeal_ne_top : extendedVermaLeftIdeal Φ hΦ hΦs a χ δ ≠ ⊤ := fun h ↦
  span_range_ι_sub_algebraMap_ne_top _ (extendedVermaCharacter Φ hΦ hΦs a χ δ) <|
    eq_top_iff.2 fun w _ ↦ (mk_mem_extendedVermaLeftIdeal_iff Φ hΦ hΦs a χ δ).1 <| by
      rw [h]; exact Submodule.mem_top

/-- **Extended Verma modules over a field are nonzero**, for every character `χ` of every Lie
subalgebra `B`, every `δ` and every central value `a`. -/
instance : Nontrivial (ExtendedVermaModule Φ hΦ hΦs a χ δ) :=
  Submodule.Quotient.nontrivial_iff.2 extendedVermaLeftIdeal_ne_top

/-- **The generator of an extended Verma module over a field is nonzero.** -/
theorem extendedVermaGenerator_ne_zero : extendedVermaGenerator Φ hΦ hΦs a χ δ ≠ 0 := fun h ↦ by
  have hspan := span_extendedVermaGenerator_eq_top (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)
    (χ := χ) (δ := δ)
  rw [h, Submodule.span_zero_singleton] at hspan
  exact bot_ne_top hspan

/-- The generator is an eigenvector of `d` for the eigenvalue `δ`, over a field. -/
theorem hasEigenvector_extendedVermaGenerator : Module.End.HasEigenvector
    (Algebra.lsmul K K (ExtendedVermaModule Φ hΦ hΦs a χ δ)
      (CentralQuotient.ι (toExtendedResidueExtension Φ hΦ hΦs
        (centralElement (twoCocycleOfBilinear K L Φ hΦ hΦs))) a (degreeElement Φ hΦ hΦs))) δ
    (extendedVermaGenerator Φ hΦ hΦs a χ δ) :=
  ⟨Module.End.mem_eigenspace_iff.2 (by simp), extendedVermaGenerator_ne_zero⟩

end Field

end TauCeti.CurrentAlgebra

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.Topology.Algebra.Quaternion.ModuleTopology
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.Quaternion.Adelic.Commutator
import TauCeti.NumberTheory.Quaternion.Adelic.NormImage
import TauCeti.NumberTheory.Quaternion.NormImage
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# One-dimensional automorphic representations of a quaternion algebra

Let `F` be a number field, `a, b ∈ Fˣ` and `D = ℍ[F,a,b]`. A one-dimensional automorphic
representation of `Dˣ` is a continuous character of `ℍ[𝔸_F,a,b]ˣ` that is trivial on the diagonal
copy of `Dˣ`. This file shows that these characters are exactly `χ ∘ Nrd` for the Hecke characters
`χ` of `F`, and that `χ` is unique
(`TauCeti.QuaternionAlgebra.existsUnique_heckeCharacter_comp_normIdeleClass`). The central
character of `χ ∘ Nrd` is `χ²` (`TauCeti.QuaternionAlgebra.normIdeleClass_algebraMap`). These are
the representations of `Dˣ` left out of the Jacquet–Langlands correspondence with cuspidal
representations of `GL₂`. Neither statement needs `D` to be a division algebra.

The proof has three parts.

* A continuous character is trivial on adelic units of reduced norm `1`, since these lie in the
  closure of the commutator subgroup.
* An element `c ∈ Fˣ` that is the reduced norm of an adelic unit is the reduced norm of an
  element of `Dˣ`, by the Hasse–Schilling–Maass theorem. So an adelic unit with principal reduced
  norm is the product of an element of `Dˣ` and a unit of reduced norm `1`.
* Every idele class contains an idele that is positive at the real places, and such ideles are
  reduced norms. So the reduced norm maps `ℍ[𝔸_F,a,b]ˣ` onto the idele class group, and this map is
  open by the open mapping theorem for σ-compact groups.

## Main definitions and results

* `TauCeti.QuaternionAlgebra.adelicUnitEmbedding`: the diagonal map `Dˣ → ℍ[𝔸_F,a,b]ˣ`.
* `TauCeti.QuaternionAlgebra.normIdeleClass`: the reduced norm `ℍ[𝔸_F,a,b]ˣ → C_F`.
* `TauCeti.QuaternionAlgebra.isOpenQuotientMap_normIdeleClass`: it is an open quotient map.
* `TauCeti.QuaternionAlgebra.normIdeleClass_eq_one_iff`: its kernel is the product of `Dˣ` and the
  closure of the commutator subgroup.
* `TauCeti.QuaternionAlgebra.ideleClassHomEquiv`: composition with it identifies the continuous
  homomorphisms from `C_F` to a commutative `T₁` monoid with those of `ℍ[𝔸_F,a,b]ˣ` that are
  trivial on `Dˣ`.
* `TauCeti.QuaternionAlgebra.existsUnique_heckeCharacter_comp_normIdeleClass`: the case of complex
  characters.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, LNM 114, Springer (1970), §14.
* M.-F. Vignéras, *Arithmétique des algèbres de quaternions*, LNM 800, Springer (1980),
  Chapter III.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace Topology
open scoped Quaternion NumberField.AdeleRing
open _root_.QuaternionAlgebra

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] (a b : Fˣ)

/-- **The diagonal embedding** `ℍ[F,a,b]ˣ → ℍ[𝔸_F,a,b]ˣ`, whose image is the group of rational
points inside the adelic points. -/
def adelicUnitEmbedding :
    ℍ[F,(a : F),(b : F)]ˣ →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ :=
  Units.map (map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl).toMonoidHom

/-- The diagonal embedding applies `F → 𝔸_F` to the coordinates. -/
@[simp]
theorem coe_adelicUnitEmbedding (γ : ℍ[F,(a : F),(b : F)]ˣ) :
    (adelicUnitEmbedding a b γ : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) =
      map (a : F) 0 (b : F) (algebraMap F 𝔸[F]) rfl (map_zero _) rfl γ := (rfl)

/-- The reduced norm of a rational quaternion unit, computed adelically, is the principal idele of
its reduced norm. -/
theorem units_map_normFormMonoidHom_adelicUnitEmbedding (γ : ℍ[F,(a : F),(b : F)]ˣ) :
    Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))
        (adelicUnitEmbedding a b γ) =
      IdeleGroup.unitEmbedding (𝓞 F) F (Units.map (normFormMonoidHom (a : F) 0 (b : F)) γ) := by
  refine Units.ext ?_
  rw [Units.coe_map, normFormMonoidHom_apply, coe_adelicUnitEmbedding, normForm_map,
    ← normFormMonoidHom_apply]
  rfl

variable [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]

/-- **The reduced norm to the idele class group**, `ℍ[𝔸_F,a,b]ˣ → C_F`. -/
def normIdeleClass :
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →ₜ* IdeleClassGroup (𝓞 F) F where
  toMonoidHom := (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)).comp
    (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)))
  continuous_toFun :=
    QuotientGroup.continuous_mk.comp (continuous_units_map_normFormMonoidHom ..)

/-- `normIdeleClass` sends a unit to the idele class of its reduced norm. -/
theorem normIdeleClass_apply (x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :
    normIdeleClass a b x = QuotientGroup.mk
      (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)) x) := (rfl)

/-- The reduced norm to the idele class group is trivial on rational units. -/
@[simp]
theorem normIdeleClass_adelicUnitEmbedding (γ : ℍ[F,(a : F),(b : F)]ˣ) :
    normIdeleClass a b (adelicUnitEmbedding a b γ) = 1 := by
  rw [normIdeleClass_apply, units_map_normFormMonoidHom_adelicUnitEmbedding,
    QuotientGroup.eq_one_iff]
  exact ⟨_, rfl⟩

/-- **The central character is a square**: on a central idele `z` the reduced norm to the idele
class group is the square of the class of `z`. So `χ ∘ Nrd` has central character `χ²`. -/
@[simp]
theorem normIdeleClass_algebraMap (z : 𝔸[F]ˣ) :
    normIdeleClass a b (Units.map (algebraMap 𝔸[F]
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] : 𝔸[F] →* _) z) =
        (QuotientGroup.mk z : IdeleClassGroup (𝓞 F) F) ^ 2 := by
  rw [normIdeleClass_apply, ← QuotientGroup.mk_pow]
  refine congrArg _ (Units.ext ?_)
  rw [Units.coe_map, normFormMonoidHom_apply, Units.val_pow_eq_pow_val]
  simp [normForm_apply_coordinates, algebraMap_eq]

/-- Every idele class is the class of a reduced norm: multiply an idele by an element of `Fˣ` to
make it positive at the real places. -/
theorem normIdeleClass_surjective : Function.Surjective (normIdeleClass a b) := by
  intro c
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  let s (w : {w : InfinitePlace F // w.IsReal}) : ℝ :=
    Completion.extensionEmbeddingOfIsReal w.property ((u : 𝔸[F]).1 w)
  have hs (w) : s w ≠ 0 := by
    have := ((u.isUnit.map (AdeleRing.infiniteProj F w.val)).map
      (Completion.extensionEmbeddingOfIsReal w.property)).ne_zero
    rwa [AdeleRing.infiniteProj_apply] at this
  obtain ⟨t, -, ht⟩ := GlobalNumberFields.exists_fieldUnit_valuation_eq_and_signHom_eq (K := F) ∅ 0
    fun w ↦ if 0 < s w then 1 else -1
  have hmem : u * IdeleGroup.unitEmbedding (𝓞 F) F t ∈
      (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b))).range := by
    refine mem_range_units_map_normFormMonoidHom_adeleRing_iff.mpr fun w _ ↦ ?_
    have hval : Completion.extensionEmbeddingOfIsReal w.property
        (((u * IdeleGroup.unitEmbedding (𝓞 F) F t : 𝔸[F]ˣ) : 𝔸[F]).1 w) =
          s w * embedding_of_isReal w.property (t : F) := by
      rw [← Completion.extensionEmbeddingOfIsReal_algebraMap w.property]
      exact map_mul (Completion.extensionEmbeddingOfIsReal w.property) _ _
    rw [hval]
    have htw := congrFun ht w
    split_ifs at htw with h
    · exact mul_pos h ((GlobalNumberFields.signHom_apply_eq_one_iff t w).mp htw)
    · exact mul_pos_of_neg_of_neg ((not_lt.mp h).lt_of_ne (hs w))
        ((GlobalNumberFields.signHom_apply_eq_neg_one_iff t w).mp htw)
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, ?_⟩
  rw [normIdeleClass_apply, hx]
  exact QuotientGroup.mk_mul_of_mem u (MonoidHom.mem_range.mpr ⟨t, rfl⟩)

/-- **The reduced norm to the idele class group is an open quotient map.** -/
theorem isOpenQuotientMap_normIdeleClass : IsOpenQuotientMap (normIdeleClass a b) := by
  have := IsModuleTopology.isTopologicalRing 𝔸[F]
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]
  have := sigmaCompactSpace_units (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)
  exact ⟨normIdeleClass_surjective a b, (normIdeleClass a b).continuous,
    (normIdeleClass a b).toMonoidHom.isOpenMap_of_sigmaCompact (normIdeleClass_surjective a b)
      (normIdeleClass a b).continuous⟩

/-- A unit of `ℍ[𝔸_F,a,b]` with principal reduced norm is the product of a rational unit and a unit
of reduced norm `1`. -/
theorem exists_eq_adelicUnitEmbedding_mul_of_normIdeleClass_eq_one
    {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ} (hx : normIdeleClass a b x = 1) :
    ∃ (γ : ℍ[F,(a : F),(b : F)]ˣ) (y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ),
      normForm _ 0 _ (y : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]) = 1 ∧
        x = adelicUnitEmbedding a b γ * y := by
  rw [normIdeleClass_apply, QuotientGroup.eq_one_iff] at hx
  obtain ⟨c, hc⟩ := hx
  -- The principal idele `c` is an adelic reduced norm, hence a reduced norm of a rational unit.
  have hpos := mem_range_units_map_normFormMonoidHom_adeleRing_iff.mp ⟨x, hc.symm⟩
  obtain ⟨γ, hγ⟩ := (mem_range_units_map_normFormMonoidHom_iff_forall_pos_of_isRamifiedAtReal
    (a := a) (b := b) (c := c)).mpr fun w hw ↦ by
      rw [← Completion.extensionEmbeddingOfIsReal_algebraMap w.property]
      exact hpos w hw
  refine ⟨γ, (adelicUnitEmbedding a b γ)⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [← normFormMonoidHom_apply]
  refine congrArg Units.val (a₂ := (1 : 𝔸[F]ˣ)) (?_ : Units.map _ _ = 1)
  rw [map_mul, map_inv, units_map_normFormMonoidHom_adelicUnitEmbedding, hγ, hc, inv_mul_cancel]

/-- **The kernel of the reduced norm to the idele class group** is the product of the group of
rational units and the closure of the commutator subgroup. -/
theorem normIdeleClass_eq_one_iff {x : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ} :
    normIdeleClass a b x = 1 ↔ ∃ γ : ℍ[F,(a : F),(b : F)]ˣ,
      ∃ y ∈ closure (commutator ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ : Set _),
        x = adelicUnitEmbedding a b γ * y := by
  simp only [← coe_ker_units_map_normFormMonoidHom_adeleRing, SetLike.mem_coe, MonoidHom.mem_ker]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨γ, y, hy, rfl⟩ := exists_eq_adelicUnitEmbedding_mul_of_normIdeleClass_eq_one a b hx
    exact ⟨γ, y, Units.ext ((normFormMonoidHom_apply ..).trans hy), rfl⟩
  · rintro ⟨γ, y, hy, rfl⟩
    have hy' : normIdeleClass a b y = 1 := congrArg QuotientGroup.mk hy
    exact (normIdeleClass a b).toMonoidHom.ker.mul_mem
      (normIdeleClass_adelicUnitEmbedding a b γ) hy'

variable {M : Type*} [CommMonoid M] [TopologicalSpace M] [T1Space M]

/-- A continuous homomorphism from `ℍ[𝔸_F,a,b]ˣ` to a commutative `T₁` monoid is trivial on the
kernel of the reduced norm to the idele class group exactly when it is trivial on the rational
units. -/
theorem ker_normIdeleClass_le_ker_iff
    {π : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →ₜ* M} :
    (normIdeleClass a b).toMonoidHom.ker ≤ π.toMonoidHom.ker ↔
      ∀ γ, π (adelicUnitEmbedding a b γ) = 1 := by
  refine ⟨fun h γ ↦ h (normIdeleClass_adelicUnitEmbedding a b γ), fun h x hx ↦ ?_⟩
  obtain ⟨γ, y, hy, rfl⟩ := exists_eq_adelicUnitEmbedding_mul_of_normIdeleClass_eq_one a b hx
  refine (map_mul π _ _).trans ?_
  rw [h, one_mul, map_eq_one_of_normForm_eq_one_adeleRing π hy]

/-- **One-dimensional automorphic representations of a quaternion algebra.** Composition with the
reduced norm is a bijection from the continuous homomorphisms `C_F → M` onto the continuous
homomorphisms `ℍ[𝔸_F,a,b]ˣ → M` that are trivial on `ℍ[F,a,b]ˣ`, for every commutative `T₁` monoid
`M`. -/
def ideleClassHomEquiv : (IdeleClassGroup (𝓞 F) F →ₜ* M) ≃
    {π : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →ₜ* M //
      ∀ γ, π (adelicUnitEmbedding a b γ) = 1} :=
  (ContinuousMonoidHom.homEquivOfIsQuotientMap (normIdeleClass a b)
    (isOpenQuotientMap_normIdeleClass a b).isQuotientMap).trans <|
      Equiv.subtypeEquivRight fun _ ↦ ker_normIdeleClass_le_ker_iff a b

/-- `ideleClassHomEquiv` is composition with the reduced norm. -/
@[simp]
theorem coe_ideleClassHomEquiv_apply (χ : IdeleClassGroup (𝓞 F) F →ₜ* M) :
    (ideleClassHomEquiv a b χ : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →ₜ* M) =
      χ.comp (normIdeleClass a b) :=
  ContinuousMonoidHom.homEquivOfIsQuotientMap_apply_coe ..

variable {a b}

/-- **The characters `χ ∘ Nrd`.** A continuous complex character of `ℍ[𝔸_F,a,b]ˣ` that is trivial on
`ℍ[F,a,b]ˣ` is `χ ∘ Nrd` for a unique Hecke character `χ` of `F`. -/
theorem existsUnique_heckeCharacter_comp_normIdeleClass
    (π : ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ →ₜ* ℂ)
    (hπ : ∀ γ, π (adelicUnitEmbedding a b γ) = 1) :
    ∃! χ : HeckeCharacter (𝓞 F) F, χ.comp (normIdeleClass a b) = π := by
  simpa [Subtype.ext_iff] using (ideleClassHomEquiv a b).bijective.existsUnique ⟨π, hπ⟩

end TauCeti.QuaternionAlgebra

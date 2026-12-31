/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.Algebra.TensorProduct.CommonOverfield
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.RingTheory.IsTensorProduct.Pushout

/-!
# Scalar extension of a generated field extension

For a tower `K → K₁ → E` and `K → L → E`, if `E` is generated over `L` by the image of a set
`s ⊆ K₁` of elements algebraic over `L`, then the canonical multiplication homomorphism
`K₁ ⊗[K] L →ₐ[K₁] E` is surjective
(`TauCeti.IntermediateField.surjective_productLeftAlgHom_of_adjoin_image_eq_top`). Conversely,
if a surjective `K₁`-algebra homomorphism `K₁ ⊗[K] L →ₐ[K₁] E` restricts to `algebraMap L E` on
`1 ⊗ l` and `s` generates `K₁` over `K`, then the image of `s` generates `E` over `L`
(`TauCeti.IntermediateField.adjoin_image_eq_top_of_surjective_tensorProduct`). In particular the
image of `s` generates every residue field of `K₁ ⊗[K] L` over `L`
(`Ideal.adjoin_image_algebraMap_residueField_eq_top`, and
`Ideal.adjoin_map_algebraMap_residueField_eq_top` for a list of generators).

Any two extensions `K₁` and `L` of `K` have a compositum `E`, generated over `L` by the image of
`K₁` (`TauCeti.IntermediateField.exists_field_adjoin_image_eq_top`). If `K₁ / K` is
Galois, then so is `E / L` for some compositum
(`TauCeti.IntermediateField.exists_isGalois_fieldRange_sup_fieldRange_eq_top`). If both `K₁ / K` and
`L / K` are finite separable, then they lie in a common finite Galois extension of `K`
(`Algebra.IsSeparable.exists_common_isGalois_extension`). If `K₁ / K` is
normal or purely inseparable, then so is `E / L`
(`TauCeti.IntermediateField.normal_of_adjoin_image_eq_top`,
`TauCeti.IntermediateField.isPurelyInseparable_of_adjoin_image_eq_top`). If `K₁ / K` is algebraic,
then the rank of `E / L` is at most that of `K₁ / K`
(`TauCeti.IntermediateField.lift_rank_le_of_adjoin_image_eq_top`). If `K₁ / K` is finite, then
so is `E / L` (`TauCeti.IntermediateField.finiteDimensional_of_adjoin_image_eq_top`), and
`[E : L] ≤ [K₁ : K]` (`TauCeti.IntermediateField.finrank_le_of_adjoin_image_eq_top`). If `K₁ / K` is
normal, then `[E : L]` divides `[K₁ : K]`
(`TauCeti.IntermediateField.finrank_dvd_of_adjoin_image_eq_top`). When the two degrees agree and are
prime to `[L : K]`, the image of any set of generators of `K₁ / K` generates `E / L`
(`TauCeti.IntermediateField.adjoin_image_eq_top_of_coprime_finrank`).

In particular, for fields `K ⊆ L ⊆ Ω`, the canonical inclusion `K(α) → L(α)` makes `L(α)` a field
quotient of `K(α) ⊗[K] L` whenever `α` is algebraic over `L`
(`TauCeti.IntermediateField.surjective_adjoinBaseChange_tensorProduct`). If `α` lies in a field `M`
between `K` and `Ω`, the inclusion `M → Ω` restricts in the same way to a homomorphism from the
subfield `K(α)` of `M` to `L(α)` (`TauCeti.IntermediateField.adjoinAlgebraMapBaseChange`).

If `E = F(x)` and the minimal polynomial of an integral generator `x` over `F` lifts to `k`,
then the multiplication map `F ⊗[k] k(x) → E` is an algebra equivalence
(`TauCeti.adjoinSimpleBaseChangeEquiv`). Its simp lemmas identify pure tensors and the
images of the two scalar factors and the primitive generator under the inverse.
-/

public section

open scoped TensorProduct

universe u v

namespace TauCeti.IntermediateField

open _root_.IntermediateField

/-- If `E` is generated over `L` by the image of a set `s ⊆ K₁` whose elements are algebraic over
`L`, then the canonical multiplication homomorphism `K₁ ⊗[K] L →ₐ[K₁] E` is surjective. -/
theorem surjective_productLeftAlgHom_of_adjoin_image_eq_top (K : Type*) {K₁ L E : Type*}
    [CommSemiring K] [CommSemiring K₁] [Field L] [Field E]
    [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E] [Algebra L E]
    [IsScalarTower K K₁ E] [IsScalarTower K L E]
    {s : Set K₁} (hs : ∀ x ∈ s, IsAlgebraic L (algebraMap K₁ E x))
    (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) :
    Function.Surjective
      (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K₁ E)
        (IsScalarTower.toAlgHom K L E)) := by
  let ψ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K₁ E)
    (IsScalarTower.toAlgHom K L E)
  -- Regard the range of `ψ` as an `L`-subalgebra containing `algebraMap K₁ E '' s`.
  let S : Subalgebra L E :=
    { ψ.range.toSubsemiring with
      algebraMap_mem' := fun l ↦ ⟨1 ⊗ₜ[K] l, by simp [ψ]⟩ }
  have hsub : algebraMap K₁ E '' s ⊆ S := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x ⊗ₜ[K] 1, by simp [ψ]⟩
  have hadj : Algebra.adjoin L (algebraMap K₁ E '' s) = ⊤ := by
    have h := congrArg IntermediateField.toSubalgebra hgen
    rwa [adjoin_toSubalgebra_of_isAlgebraic
      (by rintro _ ⟨x, hx, rfl⟩; exact hs x hx), IntermediateField.top_toSubalgebra] at h
  have htop : S = ⊤ := top_unique (hadj ▸ Algebra.adjoin_le hsub)
  intro x
  have hx : x ∈ S := htop ▸ Algebra.mem_top
  exact (AlgHom.mem_range ψ).mp hx

/-- **The rank does not increase under base change.** If `K₁ / K` is algebraic and `E` is generated
over `L` by the image of a set `s ⊆ K₁`, then the rank of `E / L` is at most that of `K₁ / K`. -/
theorem lift_rank_le_of_adjoin_image_eq_top {K L : Type*} {K₁ : Type u} {E : Type v} [Field K]
    [Field K₁] [Field L] [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E]
    [Algebra L E] [IsScalarTower K K₁ E] [IsScalarTower K L E] [Algebra.IsAlgebraic K K₁]
    {s : Set K₁} (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) :
    Cardinal.lift.{u} (Module.rank L E) ≤ Cardinal.lift.{v} (Module.rank K K₁) := by
  -- `E` is generated over `L` by the image `C` of `K₁`, which is an intermediate field of `E / K`.
  let e := (IsScalarTower.toAlgHom K K₁ E).equivFieldRange
  let C := (IsScalarTower.toAlgHom K K₁ E).fieldRange
  have : Algebra.IsAlgebraic K C := e.isAlgebraic
  have hC : adjoin L (C : Set E) = ⊤ :=
    top_unique (hgen ▸ adjoin.mono L _ _ (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩))
  have h := adjoin_rank_le_of_isAlgebraic_right L C
  rw [hC, rank_top'] at h
  rw [e.toLinearEquiv.lift_rank_eq]
  exact Cardinal.lift_le.2 h

/-- **Finiteness is stable under base change.** If `K₁ / K` is finite and `E` is generated over `L`
by the image of a set `s ⊆ K₁`, then `E / L` is finite. -/
theorem finiteDimensional_of_adjoin_image_eq_top (K : Type*) {K₁ L E : Type*} [Field K] [Field K₁]
    [Field L] [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E] [Algebra L E]
    [IsScalarTower K K₁ E] [IsScalarTower K L E] [FiniteDimensional K K₁] {s : Set K₁}
    (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) : FiniteDimensional L E :=
  Module.rank_lt_aleph0_iff.1 <| Cardinal.lift_lt_aleph0.1 <|
    (lift_rank_le_of_adjoin_image_eq_top (K := K) hgen).trans_lt
      (Cardinal.lift_lt_aleph0.2 (Module.rank_lt_aleph0 K K₁))

/-- **Degrees do not increase under base change.** If `K₁ / K` is finite and `E` is generated over
`L` by the image of a set `s ⊆ K₁`, then `[E : L] ≤ [K₁ : K]`. -/
theorem finrank_le_of_adjoin_image_eq_top {K K₁ L E : Type*} [Field K] [Field K₁] [Field L]
    [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E] [Algebra L E]
    [IsScalarTower K K₁ E] [IsScalarTower K L E] [FiniteDimensional K K₁] {s : Set K₁}
    (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) :
    Module.finrank L E ≤ Module.finrank K K₁ :=
  Module.finrank_le_of_rank_le <| by
    simpa only [← Module.finrank_eq_rank K K₁, Cardinal.lift_natCast,
      Cardinal.lift_le_natCast_iff] using lift_rank_le_of_adjoin_image_eq_top (K := K) hgen

/-- **Normality is stable under base change.** If `K₁ / K` is normal and `E` is generated over `L`
by the image of a set `s ⊆ K₁`, then `E / L` is normal. -/
theorem normal_of_adjoin_image_eq_top {K K₁ L E : Type*} [Field K] [Field K₁] [Field L]
    [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E] [Algebra L E]
    [IsScalarTower K K₁ E] [IsScalarTower K L E] [Normal K K₁] {s : Set K₁}
    (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) : Normal L E := by
  have hint (y : K₁) : IsIntegral L (algebraMap K₁ E y) :=
    ((Normal.isIntegral ‹_› y).map (IsScalarTower.toAlgHom K K₁ E)).tower_top
  have := isAlgebraic_of_adjoin_eq_top hgen (by rintro _ ⟨y, -, rfl⟩; exact hint y)
  refine normal_iff.2 fun x ↦ ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
  have hx : x ∈ IntermediateField.adjoin L (algebraMap K₁ E '' s) := hgen ▸ mem_top
  -- It suffices that the minimal polynomials of the generators split in `E`.
  refine splits_of_mem_adjoin L E ?_ hx
  rintro _ ⟨y, -, rfl⟩
  refine ⟨hint y, .of_dvd (g := (minpoly K y).map (algebraMap K E)) ?_ ?_ ?_⟩
  · rw [IsScalarTower.algebraMap_eq K K₁ E, ← Polynomial.map_map]
    exact (Normal.splits ‹_› y).map _
  · exact Polynomial.map_ne_zero (minpoly.ne_zero (Normal.isIntegral ‹_› y))
  · rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map, Polynomial.map_dvd_map']
    exact minpoly.dvd _ _ (by simp [Polynomial.aeval_algebraMap_apply])

/-- **Pure inseparability is stable under base change.** If `K₁ / K` is purely inseparable and `E`
is generated over `L` by the image of a set `s ⊆ K₁`, then `E / L` is purely inseparable. -/
theorem isPurelyInseparable_of_adjoin_image_eq_top (K : Type*) {K₁ L E : Type*} [Field K]
    [Field K₁] [Field L] [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E]
    [Algebra L E] [IsScalarTower K K₁ E] [IsScalarTower K L E] [IsPurelyInseparable K K₁]
    {s : Set K₁} (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) :
    IsPurelyInseparable L E := by
  obtain ⟨q, _⟩ := ExpChar.exists K
  have := expChar_of_injective_algebraMap (algebraMap K L).injective q
  rw [isPurelyInseparable_iff_perfectClosure_eq_top, eq_top_iff, ← hgen, adjoin_le_iff]
  rintro _ ⟨x, -, rfl⟩
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K q x
  exact (mem_perfectClosure_iff_pow_mem q).2 ⟨n, algebraMap K L y, by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K K₁ E, hy, map_pow]⟩

/-- The case of a Galois extension `K₁ / K`: then `E / L` is Galois, and its Galois group embeds
into that of `K₁ / K` by restriction. -/
private theorem finrank_dvd_of_adjoin_image_eq_top_of_isGalois {K K₁ L E : Type*} [Field K]
    [Field K₁] [Field L] [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E]
    [Algebra L E] [IsScalarTower K K₁ E] [IsScalarTower K L E] [FiniteDimensional K K₁]
    [IsGalois K K₁] {s : Set K₁} (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) :
    Module.finrank L E ∣ Module.finrank K K₁ := by
  have := finiteDimensional_of_adjoin_image_eq_top K hgen
  -- `E` is the compositum of the images of `L` and `K₁`.
  have hsup : (IsScalarTower.toAlgHom K L E).fieldRange ⊔
      (IsScalarTower.toAlgHom K K₁ E).fieldRange = ⊤ := by
    rw [← AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top,
      IsScalarTower.coe_toAlgHom', ← top_le_iff, ← hgen]
    exact adjoin.mono L _ _ (Set.image_subset_range _ _)
  have : IsGalois L E := .tower_top_of_fieldRange_sup_fieldRange_eq_top hsup
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_dvd_of_injective _
    (restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top hsup)

/-- The case of a purely inseparable extension `K₁ / K`: then `E / L` is purely inseparable, and
both degrees are powers of the exponential characteristic. -/
private theorem finrank_dvd_of_adjoin_image_eq_top_of_isPurelyInseparable {K K₁ L E : Type*}
    [Field K] [Field K₁] [Field L] [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E]
    [Algebra K₁ E] [Algebra L E] [IsScalarTower K K₁ E] [IsScalarTower K L E]
    [FiniteDimensional K K₁] [IsPurelyInseparable K K₁] {s : Set K₁}
    (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) :
    Module.finrank L E ∣ Module.finrank K K₁ := by
  have := finiteDimensional_of_adjoin_image_eq_top K hgen
  obtain ⟨q, _⟩ := ExpChar.exists K
  have := expChar_of_injective_algebraMap (algebraMap K L).injective q
  have := isPurelyInseparable_of_adjoin_image_eq_top K hgen
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow L E q
  obtain ⟨k, hk⟩ := IsPurelyInseparable.finrank_eq_pow K K₁ q
  have hle := finrank_le_of_adjoin_image_eq_top (K := K) hgen
  rw [hm, hk] at hle ⊢
  obtain rfl | hq := (expChar_is_prime_or_one K q).symm
  · simp
  · exact pow_dvd_pow q ((Nat.pow_le_pow_iff_right hq.one_lt).1 hle)

/-- **Degrees of normal extensions divide under base change.** If `K₁ / K` is normal and `E` is
generated over `L` by the image of a set `s ⊆ K₁`, then `[E : L]` divides `[K₁ : K]`. If `K₁ / K` is
infinite this holds because `Module.finrank K K₁ = 0`. For `K₁ / K` not normal it fails: if `K₁` and
`L` are the subfields of `ℂ` generated over `ℚ` by two different cube roots of `2`, then
`[E : L] = 2` and `[K₁ : K] = 3`. -/
theorem finrank_dvd_of_adjoin_image_eq_top {K K₁ L E : Type*} [Field K] [Field K₁] [Field L]
    [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E] [Algebra L E]
    [IsScalarTower K K₁ E] [IsScalarTower K L E] [Normal K K₁] {s : Set K₁}
    (hgen : IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤) :
    Module.finrank L E ∣ Module.finrank K K₁ := by
  by_cases hfin : FiniteDimensional K K₁
  swap
  · exact Module.finrank_of_not_finite hfin ▸ dvd_zero _
  -- `K₁` is Galois over a purely inseparable extension `P` of `K`; let `L'` be generated by `P`.
  let P := fixedField (⊤ : Subgroup Gal(K₁/K))
  have : IsPurelyInseparable K P := isPurelyInseparable_fixedField_top K K₁
  let L' := adjoin L (Set.range (algebraMap P E))
  have := finiteDimensional_of_adjoin_image_eq_top K hgen
  let : Algebra P L' := ((algebraMap P E).codRestrict L' fun x ↦
    subset_adjoin L _ ⟨x, rfl⟩).toAlgebra
  have : IsScalarTower P L' E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K P L' := .of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K P E x)
  have h₁ : Module.finrank L L' ∣ Module.finrank K P := by
    -- The image of `P` in `L'` consists of the elements that lie in the image of `P` in `E`.
    have hP : algebraMap P L' '' Set.univ = Subtype.val ⁻¹' Set.range (algebraMap P E) := by
      ext y
      simp [Subtype.ext_iff, ← IntermediateField.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply P L' E]
    refine finrank_dvd_of_adjoin_image_eq_top_of_isPurelyInseparable (s := Set.univ) ?_
    rw [hP, adjoin_preimage_val_eq_top]
  have h₂ : Module.finrank L' E ∣ Module.finrank P K₁ := by
    have : IsGalois P K₁ := IsGalois.of_fixed_field K₁ (⊤ : Subgroup Gal(K₁/K))
    refine finrank_dvd_of_adjoin_image_eq_top_of_isGalois (s := s)
      (restrictScalars_injective L ?_)
    rw [restrictScalars_top, ← top_le_iff, ← hgen]
    exact adjoin_le_iff.2 (subset_adjoin L' _)
  rw [← Module.finrank_mul_finrank L L' E, ← Module.finrank_mul_finrank K P K₁]
  exact mul_dvd_mul h₁ h₂

/-- If `φ : K₁ ⊗[K] L →ₐ[K₁] E` is a surjective `K₁`-algebra homomorphism sending `1 ⊗ l` to
`algebraMap L E l`, and `s` generates `K₁` over `K`, then the image of `s` generates `E` over
`L`. -/
theorem adjoin_image_eq_top_of_surjective_tensorProduct {K K₁ L E : Type*}
    [Field K] [Field K₁] [Field L] [Field E]
    [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E] [Algebra L E]
    [IsScalarTower K K₁ E] [IsScalarTower K L E]
    (φ : K₁ ⊗[K] L →ₐ[K₁] E) (hφ : Function.Surjective φ)
    (hφL : ∀ l : L, φ (1 ⊗ₜ[K] l) = algebraMap L E l)
    {s : Set K₁} (hs : IntermediateField.adjoin K s = ⊤) :
    IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤ := by
  have htop : IntermediateField.adjoin L (Set.range (IsScalarTower.toAlgHom K K₁ E)) = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨t, rfl⟩ := hφ y
    refine TensorProduct.inductionOn t (fun k₁ l ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, Algebra.smul_def, hφL]
    exact mul_mem (subset_adjoin L _ ⟨k₁, rfl⟩) (_root_.algebraMap_mem _ l)
  simpa [IsScalarTower.coe_toAlgHom'] using
    ((IsScalarTower.toAlgHom K K₁ E).adjoin_range_eq_adjoin_image (F := L) hs).symm.trans htop

/-- **Generators of the residue fields of a base change.** Let `A` be the base change `L ⊗[K] K₁` of
a field extension `K₁ / K` to `L`, and let `P` be a prime of `A`. If the set `s` generates `K₁` over
`K`, then its image generates the residue field `κ(P)` over `L`. -/
theorem _root_.Ideal.adjoin_image_algebraMap_residueField_eq_top {K K₁ L A : Type*} [Field K]
    [Field K₁] [Field L] [CommRing A] [Algebra K K₁] [Algebra K L] [Algebra K₁ A] [Algebra L A]
    [Algebra K A] [IsScalarTower K K₁ A] [IsScalarTower K L A] [Algebra.IsPushout K L K₁ A]
    (P : Ideal A) [P.IsPrime] {s : Set K₁} (hs : adjoin K s = ⊤) :
    adjoin L (algebraMap K₁ P.ResidueField '' s) = ⊤ := by
  have : Algebra.IsPushout K K₁ L A := .symm ‹_›
  -- `κ(P)` is the fraction field of `A ⧸ P`, so it is generated by the image of `A`.
  have hP : Subfield.closure (Set.range (algebraMap A P.ResidueField)) = ⊤ := by
    rw [← IsFractionRing.closure_range_algebraMap (A ⧸ P) P.ResidueField,
      IsScalarTower.algebraMap_eq A (A ⧸ P) P.ResidueField, RingHom.coe_comp,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mk_surjective.range_comp]
  -- `A` is generated over `L` by the image of `K₁`.
  have hA := adjoin_image_eq_top_of_algebra_adjoin_eq_top_of_closure_range (K := L) hP
    (Algebra.IsPushout.adjoin_image_eq_top (R' := L) (S' := A) (Algebra.adjoin_univ K K₁))
  rw [Set.image_image, Set.image_univ] at hA
  simp_rw [← IsScalarTower.algebraMap_apply] at hA
  exact ((IsScalarTower.toAlgHom K K₁ P.ResidueField).adjoin_range_eq_adjoin_image hs).symm.trans hA

/-- **Generators of the residue fields of a base change, as a list.** Let `A` be the base change
`L ⊗[K] K₁` of a field extension `K₁ / K` to `L`, and let `P` be a prime of `A`. If the list `l`
generates `K₁` over `K`, then its image generates the residue field `κ(P)` over `L`. -/
theorem _root_.Ideal.adjoin_map_algebraMap_residueField_eq_top {K K₁ L A : Type*} [Field K]
    [Field K₁] [Field L] [CommRing A] [Algebra K K₁] [Algebra K L] [Algebra K₁ A] [Algebra L A]
    [Algebra K A] [IsScalarTower K K₁ A] [IsScalarTower K L A] [Algebra.IsPushout K L K₁ A]
    (P : Ideal A) [P.IsPrime] {l : List K₁} (hl : adjoin K {b | b ∈ l} = ⊤) :
    adjoin L {b | b ∈ l.map (algebraMap K₁ P.ResidueField)} = ⊤ := by
  simpa [Set.image] using P.adjoin_image_algebraMap_residueField_eq_top (L := L) hl

/-- **Existence of a compositum.** Any two field extensions `K₁` and `L` of `K` embed over `K` into
a field `E` that is generated over `L` by the image of `K₁`, and so by the image of every set of
generators of `K₁ / K`. -/
theorem exists_field_adjoin_image_eq_top (K : Type*) (K₁ : Type u) (L : Type v)
    [Field K] [Field K₁] [Field L] [Algebra K K₁] [Algebra K L] :
    ∃ (E : Type max u v) (_ : Field E) (_ : Algebra K₁ E) (_ : Algebra L E) (_ : Algebra K E)
      (_ : IsScalarTower K K₁ E) (_ : IsScalarTower K L E),
      ∀ s : Set K₁, IntermediateField.adjoin K s = ⊤ →
        IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤ := by
  let d := Algebra.TensorProduct.commonOverfield K K₁ L
  let := d.right.toRingHom.toAlgebra
  refine ⟨d.Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_algHom d.right, fun s hs ↦ adjoin_image_eq_top_of_surjective_tensorProduct _
      (Algebra.TensorProduct.surjective_productLeftAlgHom_commonOverfield K K₁ L) (fun x ↦ ?_) hs⟩
  simp [RingHom.algebraMap_toAlgebra, d]

/-- **A Galois extension has a compositum with every extension.** If `K₁ / K` is Galois and `L / K`
is any field extension, then there is a Galois extension `E / L` which contains `K₁` and is
generated by the images of `L` and `K₁`. If `K₁ / K` is finite, so is `E / L`. -/
theorem exists_isGalois_fieldRange_sup_fieldRange_eq_top (K : Type*) (K₁ : Type u) (L : Type v)
    [Field K] [Field K₁] [Field L] [Algebra K K₁] [Algebra K L] [IsGalois K K₁] :
    ∃ (E : Type max u v) (_ : Field E) (_ : Algebra K₁ E) (_ : Algebra L E) (_ : Algebra K E)
      (_ : IsScalarTower K K₁ E) (_ : IsScalarTower K L E),
      (FiniteDimensional K K₁ → FiniteDimensional L E) ∧ IsGalois L E ∧
        (IsScalarTower.toAlgHom K L E).fieldRange ⊔ (IsScalarTower.toAlgHom K K₁ E).fieldRange =
          ⊤ := by
  obtain ⟨E, _, _, _, _, _, _, h⟩ := exists_field_adjoin_image_eq_top K K₁ L
  have hgen := h Set.univ (adjoin_univ K K₁)
  have hs : (IsScalarTower.toAlgHom K L E).fieldRange ⊔
      (IsScalarTower.toAlgHom K K₁ E).fieldRange = ⊤ := by
    rwa [← AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top,
      IsScalarTower.coe_toAlgHom', ← Set.image_univ]
  exact ⟨E, _, _, _, _, inferInstance, inferInstance,
    fun _ ↦ finiteDimensional_of_adjoin_image_eq_top K hgen,
    .tower_top_of_fieldRange_sup_fieldRange_eq_top hs, hs⟩

/-- **Two finite separable extensions lie in a common finite Galois extension.** -/
theorem _root_.Algebra.IsSeparable.exists_common_isGalois_extension (K : Type*) (K₁ : Type u)
    (L : Type v) [Field K] [Field K₁] [Field L] [Algebra K K₁] [Algebra K L]
    [Algebra.IsSeparable K K₁] [Algebra.IsSeparable K L] [FiniteDimensional K K₁]
    [FiniteDimensional K L] :
    ∃ (E : Type max u v) (_ : Field E) (_ : Algebra K E) (_ : Algebra K₁ E) (_ : Algebra L E),
      IsScalarTower K K₁ E ∧ IsScalarTower K L E ∧ FiniteDimensional K E ∧ IsGalois K E := by
  let N := normalClosure K K₁ (AlgebraicClosure K₁)
  obtain ⟨F, _, _, _, _, _, _, hfin, _, -⟩ :=
    exists_isGalois_fieldRange_sup_fieldRange_eq_top K N L
  have := hfin inferInstance
  let _ : Algebra K₁ F := Algebra.compHom F (algebraMap K₁ N)
  have : IsScalarTower K₁ N F := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K K₁ F := .to₁₂₄ K K₁ N F
  have : FiniteDimensional K F := .trans K L F
  have : Algebra.IsSeparable K F := .trans K L F
  -- `F` need not be normal over `K`, but its normal closure is Galois.
  let E := normalClosure K F (AlgebraicClosure F)
  let _ : Algebra K₁ E := Algebra.compHom E (algebraMap K₁ F)
  let _ : Algebra L E := Algebra.compHom E (algebraMap L F)
  have : IsScalarTower K₁ F E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower L F E := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, .to₁₂₄ K K₁ F E,
    .to₁₂₄ K L F E, inferInstance, inferInstance⟩

/-- **Generators after a base change of coprime degree.** Let `K₁ / K` be a finite extension
generated by `s`, and let `L / K` have degree prime to `[K₁ : K]`. If an extension `E / L` contains
`K₁` and has degree `[K₁ : K]`, then it is generated over `L` by the image of `s`. -/
theorem adjoin_image_eq_top_of_coprime_finrank {K K₁ L E : Type*} [Field K] [Field K₁] [Field L]
    [Field E] [Algebra K K₁] [Algebra K L] [Algebra K E] [Algebra K₁ E] [Algebra L E]
    [IsScalarTower K K₁ E] [IsScalarTower K L E] [FiniteDimensional K K₁] {s : Set K₁}
    (hs : IntermediateField.adjoin K s = ⊤)
    (hcop : (Module.finrank K K₁).Coprime (Module.finrank K L))
    (hE : Module.finrank L E = Module.finrank K K₁) :
    IntermediateField.adjoin L (algebraMap K₁ E '' s) = ⊤ := by
  have : FiniteDimensional L E := Module.finite_of_finrank_pos (hE ▸ Module.finrank_pos)
  -- The subfield `C` generated by the image of `s` contains `K₁`, so `[K₁ : K]` divides
  -- `[C : K] = [L : K] [C : L]`, hence `[C : L]`.
  set C := IntermediateField.adjoin L (algebraMap K₁ E '' s) with hC
  have hmem (x : K₁) : algebraMap K₁ E x ∈ C := by
    have h := (IsScalarTower.toAlgHom K K₁ E).adjoin_range_eq_adjoin_image (F := L) hs
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [hC, ← h]
    exact subset_adjoin L _ ⟨x, rfl⟩
  let : Algebra K₁ C := ((algebraMap K₁ E).codRestrict C hmem).toAlgebra
  have : IsScalarTower K K₁ C := .of_algebraMap_eq fun x ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply K K₁ E x)
  have hdvd : Module.finrank K K₁ ∣ Module.finrank L C := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [Module.finrank_mul_finrank K L C, ← Module.finrank_mul_finrank K K₁ C]
    exact dvd_mul_right _ _
  refine eq_of_le_of_finrank_le le_top ?_
  rw [finrank_top', hE]
  exact Nat.le_of_dvd Module.finrank_pos hdvd

section AdjoinBaseChange

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

/-- The canonical inclusion `K(α) → L(α)` induced by extending the coefficient field. -/
def adjoinBaseChange (α : Ω) : K⟮α⟯ →ₐ[K] L⟮α⟯ :=
  inclusion (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L α) :
    K⟮α⟯ ≤ (L⟮α⟯).restrictScalars K)

/-- Extending the coefficient field does not change the element of the ambient field. -/
@[simp]
theorem coe_adjoinBaseChange (α : Ω) (x : K⟮α⟯) :
    (adjoinBaseChange K L α x : Ω) = x :=
  (rfl)

/-- The canonical inclusion sends the distinguished generator to the distinguished generator. -/
@[simp]
theorem adjoinBaseChange_gen (α : Ω) :
    adjoinBaseChange K L α (AdjoinSimple.gen K α) = AdjoinSimple.gen L α :=
  (rfl)

/-- The `K(α)`-algebra structure on `L(α)` induced by `adjoinBaseChange` is compatible with the
inclusions into `Ω`. -/
theorem isScalarTower_adjoinBaseChange (α : Ω) :
    letI := (adjoinBaseChange K L α).toAlgebra
    IsScalarTower K⟮α⟯ L⟮α⟯ Ω :=
  letI := (adjoinBaseChange K L α).toAlgebra
  .of_algebraMap_eq fun _ ↦ by
    simp [RingHom.algebraMap_toAlgebra]

section AlgebraMap

variable {M : Type*} (Ω) [Field M] [Algebra K M] [Algebra M Ω] [IsScalarTower K M Ω]

/-- For `α` in a field `M` between `K` and `Ω`, the homomorphism `K(α) → L(α)` from the subfield
`K(α)` of `M` to the subfield `L(α)` of `Ω` that is the restriction of `M → Ω`. -/
noncomputable def adjoinAlgebraMapBaseChange (α : M) : K⟮α⟯ →ₐ[K] L⟮algebraMap M Ω α⟯ :=
  (adjoinBaseChange K L (algebraMap M Ω α)).comp
    (adjoinSimpleAlgebraMapEquiv K Ω α : K⟮α⟯ →ₐ[K] K⟮algebraMap M Ω α⟯)

/-- The homomorphism `adjoinAlgebraMapBaseChange K L Ω α` acts on elements by `algebraMap M Ω`. -/
@[simp]
theorem coe_adjoinAlgebraMapBaseChange (α : M) (x : K⟮α⟯) :
    (adjoinAlgebraMapBaseChange K L Ω α x : Ω) = algebraMap M Ω x := by
  simp [adjoinAlgebraMapBaseChange]

/-- The homomorphism `adjoinAlgebraMapBaseChange K L Ω α` sends the distinguished generator to the
distinguished generator. -/
@[simp]
theorem adjoinAlgebraMapBaseChange_gen (α : M) :
    adjoinAlgebraMapBaseChange K L Ω α (AdjoinSimple.gen K α) =
      AdjoinSimple.gen L (algebraMap M Ω α) :=
  Subtype.ext (by simp)

/-- The `K(α)`-algebra structure on `L(α)` induced by `adjoinAlgebraMapBaseChange` is compatible
with the maps to `Ω`. -/
theorem isScalarTower_adjoinAlgebraMapBaseChange (α : M) :
    letI := (adjoinAlgebraMapBaseChange K L Ω α).toAlgebra
    IsScalarTower K⟮α⟯ L⟮algebraMap M Ω α⟯ Ω :=
  letI := (adjoinAlgebraMapBaseChange K L Ω α).toAlgebra
  .of_algebraMap_eq fun x ↦ by
    simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply K⟮α⟯ M Ω]

end AlgebraMap

/-- Multiplication into the compositum, with its `K(α)`-algebra structure induced by the
canonical inclusion. -/
def adjoinBaseChangeTensorLift (α : Ω) :
    letI := (adjoinBaseChange K L α).toAlgebra
    K⟮α⟯ ⊗[K] L →ₐ[K⟮α⟯] L⟮α⟯ :=
  letI := (adjoinBaseChange K L α).toAlgebra
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K⟮α⟯ L⟮α⟯)
    (IsScalarTower.toAlgHom K L L⟮α⟯)

/-- The compositum multiplication map sends a pure tensor to the product of its factors. -/
@[simp]
theorem adjoinBaseChangeTensorLift_tmul (α : Ω) (x : K⟮α⟯) (l : L) :
    adjoinBaseChangeTensorLift K L α (x ⊗ₜ[K] l) =
      adjoinBaseChange K L α x * algebraMap L L⟮α⟯ l := by
  let := (adjoinBaseChange K L α).toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) x l

/-- If `α` is algebraic over `L`, multiplication maps `K(α) ⊗[K] L` onto `L(α)`. -/
theorem surjective_adjoinBaseChange_tensorProduct {α : Ω} (hα : IsAlgebraic L α) :
    Function.Surjective (adjoinBaseChangeTensorLift K L α) := by
  let := (adjoinBaseChange K L α).toAlgebra
  have : IsScalarTower K K⟮α⟯ L⟮α⟯ := IsScalarTower.of_algHom (adjoinBaseChange K L α)
  have hα' : IsAlgebraic L (AdjoinSimple.gen L α) :=
    ((AdjoinSimple.isIntegral_gen L α).mpr hα.isIntegral).isAlgebraic
  exact surjective_productLeftAlgHom_of_adjoin_image_eq_top K
    (K₁ := K⟮α⟯) (L := L) (E := L⟮α⟯) (s := {AdjoinSimple.gen K α})
    (by simpa [RingHom.algebraMap_toAlgebra] using hα')
    (by simp [RingHom.algebraMap_toAlgebra])

end AdjoinBaseChange

end TauCeti.IntermediateField

namespace TauCeti

open _root_.Polynomial _root_.IntermediateField
open scoped IntermediateField

variable {k F E : Type*} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

private theorem productLeftAlgHom_bijective_of_minpoly_mem_lifts {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) :
    Function.Bijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E) (k⟮x⟯).val) := by
  constructor
  · have hmap : (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E)
        (k⟮x⟯).val).restrictScalars k =
        Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F E)
          (IsScalarTower.toAlgHom k k⟮x⟯ E) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp [AlgHom.restrictScalars_apply, Algebra.TensorProduct.lift_tmul,
        IsScalarTower.toAlgHom_apply, IntermediateField.algebraMap_apply]
    rw [← AlgHom.coe_restrictScalars' k, hmap, productMap_injective_iff_linearDisjoint]
    have hval : IsScalarTower.toAlgHom k k⟮x⟯ E = (k⟮x⟯).val := by
      ext b
      simp [IntermediateField.algebraMap_apply]
    rw [hval, IntermediateField.fieldRange_val]
    exact IntermediateField.linearDisjoint_adjoin_simple_of_minpoly_mem_lifts h
  · rw [← AlgHom.range_eq_top]
    apply top_unique
    have hgenAlg : Algebra.adjoin F {x} = ⊤ :=
      Algebra.adjoin_eq_top_of_primitive_element hx.isAlgebraic hgen
    rw [← hgenAlg]
    apply Algebra.adjoin_le
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨(1 : F) ⊗ₜ[k] AdjoinSimple.gen k x, by simp⟩

/-- When the minimal polynomial of a primitive element lifts, the canonical multiplication
map from the scalar extension of the descended simple field is an algebra equivalence. -/
noncomputable def adjoinSimpleBaseChangeEquiv {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) :
    F ⊗[k] k⟮x⟯ ≃ₐ[F] E :=
  AlgEquiv.ofBijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E) (k⟮x⟯).val)
    (productLeftAlgHom_bijective_of_minpoly_mem_lifts hx hgen h)

/-- The scalar extension equivalence sends a pure tensor to the product of its factors. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_tmul {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F))
    (a : F) (b : k⟮x⟯) :
    adjoinSimpleBaseChangeEquiv hx hgen h (a ⊗ₜ[k] b) = algebraMap F E a * (b : E) := by
  rw [adjoinSimpleBaseChangeEquiv, AlgEquiv.ofBijective_apply]
  simp [Algebra.TensorProduct.productLeftAlgHom]

/-- The inverse sends an element of the descended simple field to the right tensor factor. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_symm_coe {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) (b : k⟮x⟯) :
    (adjoinSimpleBaseChangeEquiv hx hgen h).symm (b : E) = (1 : F) ⊗ₜ[k] b := by
  apply (adjoinSimpleBaseChangeEquiv hx hgen h).injective
  simp

/-- The inverse sends an element of the larger base field to the left tensor factor. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_symm_algebraMap {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) (a : F) :
    (adjoinSimpleBaseChangeEquiv hx hgen h).symm (algebraMap F E a) = a ⊗ₜ[k] (1 : k⟮x⟯) := by
  apply (adjoinSimpleBaseChangeEquiv hx hgen h).injective
  simp

/-- The inverse sends the primitive element to the generator in the right tensor factor. -/
@[simp]
theorem adjoinSimpleBaseChangeEquiv_symm_gen {x : E} (hx : IsIntegral F x)
    (hgen : F⟮x⟯ = ⊤) (h : minpoly F x ∈ lifts (algebraMap k F)) :
    (adjoinSimpleBaseChangeEquiv hx hgen h).symm x = (1 : F) ⊗ₜ[k] AdjoinSimple.gen k x := by
  simpa using adjoinSimpleBaseChangeEquiv_symm_coe hx hgen h (AdjoinSimple.gen k x)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.HopfAlgebra.Dilatation.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.TensorProduct.Quotient
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.RingTheory.RingHom.Etale

/-!
# Fibers of Néron dilatations

Let `𝒢 = Spec A` be an affine group scheme over a commutative ring `O`, and let `ϖ` be a
nonzerodivisor of `O` with `O / ϖ = κ`. A closed subgroup scheme of the fiber `𝒢_κ`, given by a Hopf
ideal of `κ ⊗[O] A`, defines a dilatation center of `A`, and hence a dilatation of `𝒢`. This file
describes the dilatation over the locus where `ϖ` is invertible and, when the subgroup is open in
`𝒢_κ`, over `κ`: it does not change the first and replaces `𝒢_κ` by the subgroup. In the open case
the dilatation is an open subgroup scheme of `𝒢`, which is smooth when `𝒢` is.

The openness of the subgroup enters through an element `f` of `A` which reduces to the idempotent of
`κ ⊗[O] A` that is `1` on the subgroup and `0` on its complement. In terms of the center `I`, the
conditions used are `1 - f ∈ I` and `f I ⊆ ϖ A`. Inverting `ϖ` or `f` then gives the same ring
for `A` and for `A[I/ϖ]`, and `ϖ` and `f` generate the unit ideal of `A[I/ϖ]`.

## Main declarations

* `TauCeti.DilatationCenter.ofHopfIdeal`: the dilatation center of a closed subgroup of the fiber.
* `TauCeti.DilatationCenter.baseChange_toDilatation_bijective`: the dilatation does not change the
  base change to a flat `O`-algebra in which `ϖ` is invertible.
* `TauCeti.DilatationCenter.isOpenImmersion_dilatation`,
  `TauCeti.DilatationCenter.etale_dilatation`, `TauCeti.DilatationCenter.smooth_dilatation`: the
  dilatation in an open subgroup of the fiber is an open subgroup scheme, and is smooth if the
  group is.
* `TauCeti.DilatationCenter.baseChange_toDilatation_surjective`,
  `TauCeti.DilatationCenter.ker_baseChange_toDilatation`: the fiber of the dilatation in an open
  subgroup is that subgroup.

## References

* The dilatation is used for smooth integral models of reductive groups in
  `TauCetiRoadmap/ReductiveGroupsPartII/README.md`, RG2.3.1, which cites F. Bruhat and J. Tits,
  *Groupes réductifs sur un corps local II*, 1.2.2-1.2.5 and 1.2.12.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace TauCeti.DilatationCenter

universe u v w

variable {O : Type u} [CommRing O] {ϖ : O} {A : Type v} [CommRing A] [HopfAlgebra O A]

section OfHopfIdeal

variable {κ : Type w} [CommRing κ] [Algebra O κ]

/-- The map `A ⊗[O] A → (κ ⊗[O] A) ⊗[κ] (κ ⊗[O] A)` which reduces both factors. -/
private noncomputable def tensorReduction :
    A ⊗[O] A →ₐ[O] (κ ⊗[O] A) ⊗[κ] (κ ⊗[O] A) :=
  ((Algebra.TensorProduct.mapOfCompatibleSMul κ O κ (κ ⊗[O] A) (κ ⊗[O] A)).restrictScalars O).comp
    (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
      Algebra.TensorProduct.includeRight)

private theorem tensorReduction_tmul (a b : A) :
    tensorReduction (O := O) (κ := κ) (a ⊗ₜ b) = (1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b) :=
  (rfl)

private theorem comul_one_tmul (x : A) :
    Coalgebra.comul (R := κ) (1 ⊗ₜ[O] x : κ ⊗[O] A) =
      tensorReduction (O := O) (κ := κ) (Coalgebra.comul (R := O) x) := by
  rw [TensorProduct.comul_tmul]
  generalize Coalgebra.comul (R := O) x = y
  induction y with
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, map_add]
  | tmul a b => rw [tensorReduction_tmul]; simp [CommSemiring.comul_apply]

private theorem mem_of_tensorReduction_mem (hκ : Function.Surjective (algebraMap O κ))
    (J : Ideal (κ ⊗[O] A)) {y : A ⊗[O] A}
    (hy : tensorReduction (O := O) (κ := κ) y ∈ J.leftTensorIdeal κ _ ⊔ J.rightTensorIdeal κ _) :
    y ∈ (J.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A)).leftTensorIdeal O A ⊔
      (J.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A)).rightTensorIdeal O A := by
  let q : A →ₐ[O] (κ ⊗[O] A) ⧸ J :=
    ((Ideal.Quotient.mkₐ κ J).restrictScalars O).comp Algebra.TensorProduct.includeRight
  have hq : Function.Surjective q := (Ideal.Quotient.mkₐ_surjective κ J).comp
    (Algebra.TensorProduct.includeRight_surjective A hκ)
  have hker : RingHom.ker (q : A →+* (κ ⊗[O] A) ⧸ J) =
      J.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A) := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← Ideal.ker_tensorProduct_map_quotient_quotient] at hy
  rw [← hker, ← AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q hq hq]
  have : TensorProduct.CompatibleSMul O κ ((κ ⊗[O] A) ⧸ J) ((κ ⊗[O] A) ⧸ J) := ⟨fun r m n ↦ by
    obtain ⟨r, rfl⟩ := hκ r
    simp only [algebraMap_smul, TensorProduct.smul_tmul]⟩
  let e := Algebra.TensorProduct.equivOfCompatibleSMul κ O κ ((κ ⊗[O] A) ⧸ J) ((κ ⊗[O] A) ⧸ J)
  have he : (e.toAlgHom.restrictScalars O).comp (Algebra.TensorProduct.map q q) =
      ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ κ J)
        (Ideal.Quotient.mkₐ κ J)).restrictScalars O).comp tensorReduction :=
    Algebra.TensorProduct.ext' fun a b ↦ rfl
  exact e.injective ((DFunLike.congr_fun he y).trans ((RingHom.mem_ker.mp hy).trans
    (map_zero e).symm))

/-- **The dilatation center of a closed subgroup of the special fiber.** If `O → κ` is surjective
with kernel generated by a nonzerodivisor `ϖ`, a Hopf ideal of `κ ⊗[O] A`, that is, a closed
subgroup scheme of the fiber of `Spec A` over `κ`, defines a dilatation center: its preimage in
`A`. -/
noncomputable def ofHopfIdeal (hϖ : IsRegular ϖ) (hκ : Function.Surjective (algebraMap O κ))
    (hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}) (J : HopfIdeal κ (κ ⊗[O] A)) :
    DilatationCenter ϖ A where
  toIdeal := J.toIdeal.comap (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A)
  isRegular := hϖ
  algebraMap_mem := by
    have h : algebraMap O κ ϖ = 0 :=
      RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self ϖ)
    have h' : (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A) (algebraMap O A ϖ) = 0 := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O κ, h, map_zero]
    exact Ideal.mem_comap.mpr (h' ▸ zero_mem _)
  comul_mem x hx := by
    refine mem_of_tensorReduction_mem hκ J.toIdeal ?_
    rw [← comul_one_tmul]
    exact J.comul_mem hx
  counit_mem x hx := by
    rw [← hker, RingHom.mem_ker]
    have : Coalgebra.counit (R := κ) (1 ⊗ₜ[O] x : κ ⊗[O] A) = 0 := J.counit_eq_zero hx
    rwa [TensorProduct.counit_tmul,
      CommSemiring.counit_apply, Algebra.smul_def, mul_one] at this
  antipode_mem x hx := by
    have : HopfAlgebra.antipode κ (1 ⊗ₜ[O] x : κ ⊗[O] A) ∈ J := J.antipode_mem hx
    rwa [TensorProduct.antipode_def,
      TensorProduct.AlgebraTensorModule.map_tmul, HopfAlgebra.antipode_one] at this

/-- An element of `A` lies in the dilatation center of a closed subgroup of the special fiber
exactly when its reduction vanishes on that subgroup. -/
@[simp]
theorem mem_toIdeal_ofHopfIdeal {hϖ : IsRegular ϖ}
    {hκ : Function.Surjective (algebraMap O κ)}
    {hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}} {J : HopfIdeal κ (κ ⊗[O] A)} {x : A} :
    x ∈ (ofHopfIdeal hϖ hκ hker J).toIdeal ↔ 1 ⊗ₜ[O] x ∈ J :=
  Iff.rfl

end OfHopfIdeal

/-! ### Fibers over which `ϖ` is invertible -/

section GenericFiber

variable (Z : DilatationCenter ϖ A) (K : Type w) [CommRing K] [Algebra O K]

/-- The dilatation does not change the base change to a flat `O`-algebra in which `ϖ` is
invertible. -/
theorem baseChange_toDilatation_bijective [Module.Flat O K] [Module.Flat O A]
    (hK : IsUnit (algebraMap O K ϖ)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id K K)
      (IsScalarTower.toAlgHom O A Z.Dilatation)) := by
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := K)
    (IsScalarTower.toAlgHom O A Z.Dilatation).toLinearMap Z.algebraMap_injective, fun y ↦ ?_⟩
  induction y with
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | tmul k b =>
    obtain ⟨n, x, -, hx⟩ := Z.exists_pow_smul_eq b
    obtain ⟨u, hu⟩ := hK.pow n
    refine ⟨(↑u⁻¹ * k) ⊗ₜ x, ?_⟩
    have hk : k = ϖ ^ n • (↑u⁻¹ * k) := by
      rw [Algebra.smul_def, map_pow, ← hu, Units.mul_inv_cancel_left]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply, ← hx,
      ← TensorProduct.smul_tmul, ← hk]

end GenericFiber

/-! ### Dilatations in open subgroups -/

section Open

variable (Z : DilatationCenter ϖ A) {f : A}

/-- If `f` multiplies the center into the multiples of `ϖ`, then every element of the dilatation
becomes an element of `A` after multiplication by a power of `f`. -/
theorem exists_pow_mul_eq_algebraMap [Module.Flat O A]
    (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) (y : Z.Dilatation) :
    ∃ n : ℕ, ∃ x : A, algebraMap A Z.Dilatation f ^ n * y = algebraMap A Z.Dilatation x := by
  obtain ⟨n, x, hx, hxy⟩ := Z.exists_pow_smul_eq y
  have hle : Ideal.span {f} * Z.toIdeal ≤ Ideal.span {algebraMap O A ϖ} :=
    Ideal.span_singleton_mul_le_iff.mpr fun z hz ↦ Ideal.mem_span_singleton.mpr (hf z hz)
  have hmem : f ^ n * x ∈ Ideal.span {algebraMap O A ϖ ^ n} := by
    rw [← Ideal.span_singleton_pow]
    refine Ideal.pow_right_mono hle n ?_
    rw [mul_pow, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨n, a,
    (Z.isSMulRegular_dilatation (Module.Flat.isSMulRegular_of_isRegular Z.isRegular)).pow n ?_⟩
  dsimp only
  rw [← mul_smul_comm, hxy, ← map_pow, ← map_mul, ha, map_mul, ← map_pow,
    ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]

/-- Inverting an element `r` of `A` some power of which multiplies each element of the dilatation
into `A` gives the same ring as inverting it in the dilatation. -/
theorem isLocalizationAway_dilatation [Module.Flat O A] {r : A}
    (hr : ∀ y : Z.Dilatation, ∃ n : ℕ, ∃ x : A,
      algebraMap A Z.Dilatation r ^ n * y = algebraMap A Z.Dilatation x) (B : Type*) [CommRing B]
    [Algebra Z.Dilatation B] [Algebra A B] [IsScalarTower A Z.Dilatation B]
    [IsLocalization.Away (algebraMap A Z.Dilatation r) B] : IsLocalization.Away r B := by
  have hu : IsUnit (algebraMap A B r) := by
    rw [IsScalarTower.algebraMap_apply A Z.Dilatation B]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa using hu.pow n
  · intro z
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (algebraMap A Z.Dilatation r) z
    obtain ⟨m, x, hx⟩ := hr b
    refine ⟨⟨x, ⟨r ^ (n + m), n + m, rfl⟩⟩, ?_⟩
    simp only [map_pow]
    rw [IsScalarTower.algebraMap_apply A Z.Dilatation B r,
      IsScalarTower.algebraMap_apply A Z.Dilatation B x, ← hx, map_mul, ← hb, map_pow]
    ring
  · intro x y hxy
    rw [IsScalarTower.algebraMap_apply A Z.Dilatation B,
      IsScalarTower.algebraMap_apply A Z.Dilatation B] at hxy
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (algebraMap A Z.Dilatation r) hxy
    refine ⟨⟨r ^ n, n, rfl⟩, Z.algebraMap_injective ?_⟩
    simpa using hn

private theorem exists_pow_mul_algebraMap_eq (y : Z.Dilatation) :
    ∃ n : ℕ, ∃ x : A, algebraMap A Z.Dilatation (algebraMap O A ϖ) ^ n * y =
      algebraMap A Z.Dilatation x := by
  obtain ⟨n, x, -, hx⟩ := Z.exists_pow_smul_eq y
  exact ⟨n, x, by rw [← hx, ← IsScalarTower.algebraMap_apply, ← map_pow, Algebra.smul_def]⟩

private theorem isCoprime_algebraMap (h1 : 1 - f ∈ Z.toIdeal) :
    IsCoprime (algebraMap A Z.Dilatation (algebraMap O A ϖ)) (algebraMap A Z.Dilatation f) := by
  obtain ⟨y, hy⟩ := Z.exists_smul_eq_algebraMap h1
  refine ⟨y, 1, ?_⟩
  rw [mul_comm, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, hy, map_sub, map_one]
  ring

/-- **The dilatation in an open subgroup of the special fiber is étale over the group.** The
openness of the center is expressed by an element `f` of `A` which is `1` on the subgroup and
`0` on its complement in the fiber: `1 - f` lies in the center, and `f` multiplies the center into
the multiples of `ϖ`. -/
theorem etale_dilatation [Module.Flat O A] (h1 : 1 - f ∈ Z.toIdeal)
    (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) : Algebra.Etale A Z.Dilatation := by
  rw [← RingHom.etale_algebraMap]
  have hspan : Ideal.span {algebraMap A Z.Dilatation (algebraMap O A ϖ),
      algebraMap A Z.Dilatation f} = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_pair.mpr (Z.isCoprime_algebraMap h1))
  refine RingHom.Etale.ofLocalizationSpanTarget (algebraMap A Z.Dilatation) _ hspan ?_
  rintro ⟨r, hr⟩
  have key (a : A) (ha : algebraMap A Z.Dilatation a = r) (H : ∀ y : Z.Dilatation, ∃ n : ℕ,
      ∃ x : A, algebraMap A Z.Dilatation a ^ n * y = algebraMap A Z.Dilatation x) :
      ((algebraMap Z.Dilatation (Localization.Away r)).comp
        (algebraMap A Z.Dilatation)).Etale := by
    subst ha
    have := Z.isLocalizationAway_dilatation H
      (Localization.Away (algebraMap A Z.Dilatation a))
    rw [← IsScalarTower.algebraMap_eq, RingHom.etale_algebraMap]
    exact .of_isLocalizationAway a
  rcases hr with rfl | rfl
  · exact key (algebraMap O A ϖ) rfl Z.exists_pow_mul_algebraMap_eq
  · exact key f rfl (Z.exists_pow_mul_eq_algebraMap hf)

/-- **The dilatation of a smooth group in an open subgroup of its special fiber is smooth.** The
hypotheses on `f` are those of `etale_dilatation`. -/
theorem smooth_dilatation [Algebra.Smooth O A]
    (h1 : 1 - f ∈ Z.toIdeal) (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) :
    Algebra.Smooth O Z.Dilatation :=
  have := Z.etale_dilatation h1 hf
  .comp O A _

/-- **The dilatation in an open subgroup of the special fiber is an open subgroup scheme.** The
hypotheses on `f` are those of `etale_dilatation`. -/
theorem isOpenImmersion_dilatation [Module.Flat O A]
    (h1 : 1 - f ∈ Z.toIdeal) (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation))) := by
  have := Z.etale_dilatation h1 hf
  have : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr this)
  have : Epi (CommRingCat.ofHom (algebraMap A Z.Dilatation)) := by
    refine ⟨fun {C} g g' h ↦ CommRingCat.hom_ext (RingHom.ext fun y ↦ ?_)⟩
    have hA (x : A) : g.hom (algebraMap A Z.Dilatation x) = g'.hom (algebraMap A Z.Dilatation x) :=
      congrArg (fun φ ↦ φ.hom x) h
    -- The maps agree on `y` after multiplication by powers of the images of `ϖ` and `f`, which
    -- generate the unit ideal.
    have key (r : A) (H : ∃ n : ℕ, ∃ x : A,
        algebraMap A Z.Dilatation r ^ n * y = algebraMap A Z.Dilatation x) :
        ∃ n : ℕ, g.hom (algebraMap A Z.Dilatation r) ^ n * (g.hom y - g'.hom y) = 0 := by
      obtain ⟨n, x, hx⟩ := H
      refine ⟨n, ?_⟩
      rw [mul_sub, sub_eq_zero, ← map_pow, ← map_mul, hx, hA, ← hx, map_mul, map_pow, map_pow, hA]
    obtain ⟨m, hm⟩ := key _ (Z.exists_pow_mul_algebraMap_eq y)
    obtain ⟨n, hn⟩ := key _ (Z.exists_pow_mul_eq_algebraMap hf y)
    obtain ⟨a, b, hab⟩ := ((Z.isCoprime_algebraMap h1).map g.hom).pow (m := m) (n := n)
    rw [← sub_eq_zero, ← one_mul (g.hom y - g'.hom y), ← hab, add_mul, mul_assoc, mul_assoc, hm, hn,
      mul_zero, mul_zero, add_zero]
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation))) :=
    inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap A Z.Dilatation)).op))
  exact .of_flat_of_mono _

end Open

/-! ### The special fiber -/

section SpecialFiber

variable {κ : Type w} [CommRing κ] [Algebra O κ] (Z : DilatationCenter ϖ A) {f : A}

omit [HopfAlgebra O A] in
/-- If `O → κ` is surjective with kernel generated by `ϖ`, an element of `A` whose image in
`κ ⊗[O] A` vanishes is a multiple of `ϖ`. -/
theorem dvd_of_one_tmul_eq_zero [Algebra O A] (hκ : Function.Surjective (algebraMap O κ))
    (hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}) {x : A} (hx : (1 : κ) ⊗ₜ[O] x = 0) :
    algebraMap O A ϖ ∣ x := by
  have h := Algebra.TensorProduct.ker_includeRight_of_surjective (T := A) hκ
  rw [hker, Ideal.map_span, Set.image_singleton] at h
  rw [← Ideal.mem_span_singleton, ← h]
  exact hx

/-- If the center is the preimage of an ideal `J` of `κ ⊗[O] A` generated by the complement `1 - e`
of an idempotent `e`, any lift `f` of `e` multiplies the center into the multiples of `ϖ`. -/
theorem dvd_mul_of_one_tmul_eq (hκ : Function.Surjective (algebraMap O κ))
    (hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}) {e : κ ⊗[O] A} (he : IsIdempotentElem e)
    (hf : 1 ⊗ₜ[O] f = e) (hZ : ∀ x ∈ Z.toIdeal, 1 ⊗ₜ[O] x ∈ Ideal.span {1 - e}) :
    ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x := by
  intro x hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hZ x hx)
  refine dvd_of_one_tmul_eq_zero hκ hker ?_
  rw [← one_mul (1 : κ), ← Algebra.TensorProduct.tmul_mul_tmul, hf, hy, ← mul_assoc, mul_sub,
    mul_one, he.eq, sub_self, zero_mul]

/-- The special fiber of a dilatation in an open subgroup is a closed subgroup of the special fiber
of the original group. -/
theorem baseChange_toDilatation_surjective [Module.Flat O A]
    (hκ : Function.Surjective (algebraMap O κ)) (h1 : 1 - f ∈ Z.toIdeal)
    (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) (h0 : algebraMap O κ ϖ = 0) :
    Function.Surjective (Algebra.TensorProduct.map (AlgHom.id κ κ)
      (IsScalarTower.toAlgHom O A Z.Dilatation)) := by
  have hf1 : (1 : κ) ⊗ₜ[O] algebraMap A Z.Dilatation f = 1 := by
    obtain ⟨y, hy⟩ := Z.exists_smul_eq_algebraMap h1
    have : (1 : κ) ⊗ₜ[O] algebraMap A Z.Dilatation (1 - f) = 0 := by
      rw [← hy, ← TensorProduct.smul_tmul, Algebra.smul_def, h0, zero_mul, TensorProduct.zero_tmul]
    rw [map_sub, map_one, TensorProduct.tmul_sub, sub_eq_zero] at this
    rw [← this, Algebra.TensorProduct.one_def]
  intro z
  obtain ⟨b, rfl⟩ := Algebra.TensorProduct.includeRight_surjective Z.Dilatation hκ z
  obtain ⟨n, a, ha⟩ := Z.exists_pow_mul_eq_algebraMap hf b
  refine ⟨1 ⊗ₜ a, ?_⟩
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply, ← ha,
    ← one_mul (1 : κ), ← Algebra.TensorProduct.tmul_mul_tmul, ← one_pow n,
    ← Algebra.TensorProduct.tmul_pow, hf1, one_pow, one_mul, one_pow]
  rfl

/-- **The special fiber of the dilatation in an open subgroup is that subgroup**: the kernel of the
surjection `κ ⊗ A → κ ⊗ A[I/ϖ]` is generated by the center `I`. -/
theorem ker_baseChange_toDilatation [Module.Flat O A]
    (hκ : Function.Surjective (algebraMap O κ))
    (hker : RingHom.ker (algebraMap O κ) = Ideal.span {ϖ}) (h1 : 1 - f ∈ Z.toIdeal)
    (hf : ∀ x ∈ Z.toIdeal, algebraMap O A ϖ ∣ f * x) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id κ κ)
      (IsScalarTower.toAlgHom O A Z.Dilatation)).toRingHom =
      Z.toIdeal.map (Algebra.TensorProduct.includeRight : A →ₐ[O] κ ⊗[O] A).toRingHom := by
  have h0 : algebraMap O κ ϖ = 0 := RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self ϖ)
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
  · obtain ⟨a, rfl⟩ := Algebra.TensorProduct.includeRight_surjective A hκ z
    refine Ideal.mem_map_of_mem _ ?_
    have hz' : (1 : κ) ⊗ₜ[O] algebraMap A Z.Dilatation a = 0 := hz
    obtain ⟨b, hb⟩ := dvd_of_one_tmul_eq_zero hκ hker hz'
    obtain ⟨n, c, hc⟩ := Z.exists_pow_mul_eq_algebraMap hf b
    have hac : f ^ n * a = algebraMap O A ϖ * c := by
      apply Z.algebraMap_injective
      rw [map_mul, map_mul, map_pow, hb, ← hc, ← IsScalarTower.algebraMap_apply]
      ring
    have ha : a = algebraMap O A ϖ * c + (1 - f ^ n) * a := by rw [← hac]; ring
    rw [ha]
    refine add_mem (Ideal.mul_mem_right _ _ Z.algebraMap_mem) (Ideal.mul_mem_right _ _ ?_)
    rw [← one_pow n]
    exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow 1 f n) h1
  · obtain ⟨y, hy⟩ := Z.exists_smul_eq_algebraMap hx
    change (1 : κ) ⊗ₜ[O] algebraMap A Z.Dilatation x = 0
    rw [← hy, ← TensorProduct.smul_tmul, Algebra.smul_def, h0, zero_mul, TensorProduct.zero_tmul]

end SpecialFiber

end TauCeti.DilatationCenter

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.OpenKerHom
import TauCeti.Algebra.Group.Hom.Powers

/-!
# Smooth characters of the Weil group and of the multiplicative group

Let `K` be a nonarchimedean local field and `A` a commutative group. A homomorphism
`ψ : W_K → A` with open kernel factors through `W_K^ab`, so the local Artin map
`TauCeti.ClassFieldTheory.weilArtinMap K : Kˣ → W_K^ab` pulls it back to a smooth character of
`Kˣ`, that is a homomorphism `Kˣ → A` with open kernel. This is the local Langlands correspondence
for `GL₁`, as a homomorphism `TauCeti.ClassFieldTheory.artinCharacter`.

Because the Artin map is surjective, the correspondence is injective, and its image consists of the
smooth characters which are trivial on the kernel of the Artin map
(`TauCeti.ClassFieldTheory.mem_range_artinCharacter_iff`). When the Artin map is injective, as it is
in characteristic zero, every smooth character of `Kˣ` therefore occurs.

The normalization is that of `weilArtinMap`, for which a uniformizer corresponds to an element of
degree `1`, an arithmetic Frobenius lift. For the normalization by geometric Frobenius lifts,
replace `ψ` by `ψ⁻¹`.

## Main definitions

* `TauCeti.ClassFieldTheory.artinCharacter`: the smooth character of `Kˣ` attached to a smooth
  character of `W_K`.

## Main results

* `TauCeti.ClassFieldTheory.artinCharacter_apply_of_mk_eq`: `artinCharacter ψ x = ψ w` if `w`
  represents the Artin symbol of `x`.
* `TauCeti.ClassFieldTheory.injective_artinCharacter`,
  `TauCeti.ClassFieldTheory.mem_range_artinCharacter_iff`: `ψ` is determined by its character of
  `Kˣ`, and which characters occur.
* `TauCeti.ClassFieldTheory.isOfFinOrder_artinCharacter_apply`: the values on units of `𝒪[K]` have
  finite order.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4 and §2.2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

section Finite

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {M : Type*} [Monoid M]

/-- A homomorphism with open kernel from the Weil group sends every element of degree `0`, that is
every element of the inertia group, to an element of finite order. -/
theorem isOfFinOrder_apply_of_weilDegree_eq_one {φ : WeilGroup K →* M}
    (hφ : IsOpen (φ.ker : Set (WeilGroup K))) {w : WeilGroup K} (hw : weilDegree K w = 1) :
    IsOfFinOrder (φ w) := by
  obtain ⟨n, hn, h⟩ := φ.exists_pow_eq_pow_of_finite_image_ker (weilDegree K)
    (finite_image_ker_weilDegree φ hφ) (hw.trans (map_one _).symm)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, by simpa using h⟩

end Finite

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {A : Type*} [CommGroup A]

/-- **The smooth character of `Kˣ` attached to a smooth character of `W_K`**: the composite of the
local Artin map `Kˣ → W_K^ab` with the factorization of `ψ` through `W_K^ab`. -/
def artinCharacter : openKerHom (WeilGroup K) A →* openKerHom Kˣ A where
  toFun ψ := ⟨(openKerHom.lift ψ).comp (weilArtinMap K), mem_openKerHom.mpr <|
    (openKerHom.isOpen_ker_lift ψ).preimage (continuous_weilArtinMap K)⟩
  map_one' := by ext; simp
  map_mul' ψ ψ' := by ext; simp

theorem artinCharacter_apply (ψ : openKerHom (WeilGroup K) A) (x : Kˣ) :
    (artinCharacter ψ).val x = openKerHom.lift ψ (weilArtinMap K x) :=
  (rfl)

/-- The character `artinCharacter ψ` takes at `x` the value of `ψ` at any element of the Weil group
representing the Artin symbol of `x`. -/
theorem artinCharacter_apply_of_mk_eq (ψ : openKerHom (WeilGroup K) A) {x : Kˣ} {w : WeilGroup K}
    (h : (w : TopologicalAbelianization (WeilGroup K)) = weilArtinMap K x) :
    (artinCharacter ψ).val x = ψ.val w := by
  rw [artinCharacter_apply, ← h, openKerHom.lift_mk]

/-- Every value `artinCharacter ψ x` is the value of `ψ` at an element of the Weil group whose
degree is the normalized valuation of `x`. -/
theorem exists_weilDegree_eq_and_artinCharacter_apply_eq (ψ : openKerHom (WeilGroup K) A) (x : Kˣ) :
    ∃ w : WeilGroup K, weilDegree K w = normalizedValuation K x ∧
      (artinCharacter ψ).val x = ψ.val w := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
  refine ⟨w, ?_, artinCharacter_apply_of_mk_eq ψ hw⟩
  rw [← weilDegreeAbelianization_mk, hw, weilDegreeAbelianization_weilArtinMap]

/-- A smooth character of the Weil group is determined by the attached character of `Kˣ`, because
the Artin map onto `W_K^ab` is surjective. -/
theorem injective_artinCharacter :
    Function.Injective (artinCharacter : openKerHom (WeilGroup K) A →* openKerHom Kˣ A) := by
  intro ψ ψ' h
  ext w
  obtain ⟨x, hx⟩ := surjective_weilArtinMap K w
  rw [← artinCharacter_apply_of_mk_eq ψ hx.symm, h, artinCharacter_apply_of_mk_eq ψ' hx.symm]

/-- A smooth character of `Kˣ` comes from a smooth character of the Weil group exactly when it is
trivial on the kernel of the Artin map. -/
theorem mem_range_artinCharacter_iff {χ : openKerHom Kˣ A} :
    χ ∈ (artinCharacter (K := K) (A := A)).range ↔ (weilArtinMap K).ker ≤ χ.val.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [artinCharacter_apply, hx, map_one]
  · let χ' : TopologicalAbelianization (WeilGroup K) →* A :=
      (weilArtinMap K).liftOfSurjective (surjective_weilArtinMap K) ⟨χ.val, h⟩
    have hχ' : χ'.comp (weilArtinMap K) = χ.val :=
      (weilArtinMap K).liftOfRightInverse_comp _ _ ⟨χ.val, h⟩
    -- The kernel of `χ'` is the image of that of `χ`, and the Artin map is open.
    have hopen : IsOpen (χ'.ker : Set (TopologicalAbelianization (WeilGroup K))) := by
      rw [← Subgroup.map_comap_eq_self_of_surjective (surjective_weilArtinMap K) χ'.ker,
        MonoidHom.comap_ker, hχ', Subgroup.coe_map]
      exact isOpenMap_weilArtinMap K _ (mem_openKerHom.mp χ.property)
    refine ⟨⟨χ'.comp (QuotientGroup.mk' _),
      mem_openKerHom.mpr (hopen.preimage continuous_quot_mk)⟩, ?_⟩
    ext x
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
    rw [artinCharacter_apply_of_mk_eq _ hw, ← hχ', MonoidHom.comp_apply, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, hw]

/-- A smooth character of `Kˣ` attached to a character of the Weil group takes values of finite
order on the units of the ring of integers. -/
theorem isOfFinOrder_artinCharacter_apply (ψ : openKerHom (WeilGroup K) A) {u : Kˣ}
    (hu : normalizedValuation K u = 1) : IsOfFinOrder ((artinCharacter ψ).val u) := by
  obtain ⟨w, hw, h⟩ := exists_weilDegree_eq_and_artinCharacter_apply_eq ψ u
  exact h ▸ isOfFinOrder_apply_of_weilDegree_eq_one (mem_openKerHom.mp ψ.property) (hw.trans hu)

end TauCeti.ClassFieldTheory

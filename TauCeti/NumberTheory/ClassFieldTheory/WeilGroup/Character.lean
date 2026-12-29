/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.OpenKerHom

/-!
# Smooth characters of the Weil group and of the multiplicative group

Let `K` be a nonarchimedean local field and `A` a commutative group. A homomorphism
`ψ : W_K → A` with open kernel factors through `W_K^ab`, so the local Artin map
`TauCeti.ClassFieldTheory.weilArtinMap K : Kˣ → W_K^ab` pulls it back to a smooth character of
`Kˣ`, that is a homomorphism `Kˣ → A` with open kernel. This is the local Langlands correspondence
for `GL₁`, as a homomorphism `TauCeti.ClassFieldTheory.comapWeilArtinMap`.

Because the Artin map is surjective, the correspondence is injective, and its image consists of the
smooth characters which are trivial on the kernel of the Artin map
(`TauCeti.ClassFieldTheory.mem_range_comapWeilArtinMap_iff`). As the Artin map is injective
(`TauCeti.ClassFieldTheory.injective_weilArtinMap`), every smooth character of `Kˣ` occurs.

The normalization is that of `weilArtinMap`, for which a uniformizer corresponds to an element of
degree `1`, an arithmetic Frobenius lift. For the normalization by geometric Frobenius lifts,
replace `ψ` by `ψ⁻¹`.

## Main definitions

* `TauCeti.ClassFieldTheory.comapWeilArtinMap`: the smooth character of `Kˣ` attached to a smooth
  character of `W_K`.

## Main results

* `TauCeti.ClassFieldTheory.comapWeilArtinMap_apply_of_mk_eq`: `comapWeilArtinMap ψ x = ψ w` if `w`
  represents the Artin symbol of `x`.
* `TauCeti.ClassFieldTheory.injective_comapWeilArtinMap`,
  `TauCeti.ClassFieldTheory.mem_range_comapWeilArtinMap_iff`: `ψ` is determined by its character of
  `Kˣ`, and which characters occur.
* `TauCeti.ClassFieldTheory.isOfFinOrder_comapWeilArtinMap_apply`: the values on units of `𝒪[K]`
  have finite order.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4 and §2.2.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {A : Type*} [CommGroup A]

/-- **The smooth character of `Kˣ` attached to a smooth character of `W_K`**: the composite of the
local Artin map `Kˣ → W_K^ab` with the factorization of `ψ` through `W_K^ab`. -/
def comapWeilArtinMap : openKerHom (WeilGroup K) A →* openKerHom Kˣ A where
  toFun ψ := ⟨(openKerHom.lift ψ).comp (weilArtinMap K), mem_openKerHom.mpr <|
    (openKerHom.isOpen_ker_lift ψ).preimage (continuous_weilArtinMap K)⟩
  map_one' := by ext; simp
  map_mul' ψ ψ' := by ext; simp

theorem comapWeilArtinMap_apply (ψ : openKerHom (WeilGroup K) A) (x : Kˣ) :
    (comapWeilArtinMap ψ).val x = openKerHom.lift ψ (weilArtinMap K x) :=
  (rfl)

/-- The character `comapWeilArtinMap ψ` takes at `x` the value of `ψ` at any element of the Weil
group representing the Artin symbol of `x`. -/
theorem comapWeilArtinMap_apply_of_mk_eq (ψ : openKerHom (WeilGroup K) A) {x : Kˣ} {w : WeilGroup K}
    (h : (w : TopologicalAbelianization (WeilGroup K)) = weilArtinMap K x) :
    (comapWeilArtinMap ψ).val x = ψ.val w := by
  rw [comapWeilArtinMap_apply, ← h, openKerHom.lift_mk]

/-- Every value `comapWeilArtinMap ψ x` is the value of `ψ` at an element of the Weil group whose
degree is the normalized valuation of `x`. -/
theorem exists_weilDegree_eq_and_comapWeilArtinMap_apply_eq (ψ : openKerHom (WeilGroup K) A)
    (x : Kˣ) :
    ∃ w : WeilGroup K, weilDegree K w = normalizedValuation K x ∧
      (comapWeilArtinMap ψ).val x = ψ.val w := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
  refine ⟨w, ?_, comapWeilArtinMap_apply_of_mk_eq ψ hw⟩
  rw [← weilDegreeAbelianization_mk, hw, weilDegreeAbelianization_weilArtinMap]

/-- A smooth character of the Weil group is determined by the attached character of `Kˣ`, because
the Artin map onto `W_K^ab` is surjective. -/
theorem injective_comapWeilArtinMap :
    Function.Injective (comapWeilArtinMap : openKerHom (WeilGroup K) A →* openKerHom Kˣ A) := by
  intro ψ ψ' h
  ext w
  obtain ⟨x, hx⟩ := surjective_weilArtinMap K w
  rw [← comapWeilArtinMap_apply_of_mk_eq ψ hx.symm, h, comapWeilArtinMap_apply_of_mk_eq ψ' hx.symm]

/-- A smooth character of `Kˣ` comes from a smooth character of the Weil group exactly when it is
trivial on the kernel of the Artin map. -/
theorem mem_range_comapWeilArtinMap_iff {χ : openKerHom Kˣ A} :
    χ ∈ (comapWeilArtinMap (K := K) (A := A)).range ↔ (weilArtinMap K).ker ≤ χ.val.ker := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [comapWeilArtinMap_apply, hx, map_one]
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
    rw [comapWeilArtinMap_apply_of_mk_eq _ hw, ← hχ', MonoidHom.comp_apply, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, hw]

/-- A smooth character of `Kˣ` attached to a character of the Weil group takes values of finite
order on the units of the ring of integers. -/
theorem isOfFinOrder_comapWeilArtinMap_apply (ψ : openKerHom (WeilGroup K) A) {u : Kˣ}
    (hu : normalizedValuation K u = 1) : IsOfFinOrder ((comapWeilArtinMap ψ).val u) := by
  obtain ⟨w, hw, h⟩ := exists_weilDegree_eq_and_comapWeilArtinMap_apply_eq ψ u
  exact h ▸ isOfFinOrder_apply_of_weilDegree_eq_one (mem_openKerHom.mp ψ.property) (hw.trans hu)

end TauCeti.ClassFieldTheory

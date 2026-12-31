/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.GaloisCohomology
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Torus.Basic

/-!
# The zero fibre of the Newton map for an unramified torus

Let `T = Spec H` be a torus over a nonarchimedean local field `E` splitting over `Breve E`,
the completed maximal unramified extension. Write `σ` for arithmetic Frobenius. The map from
`H¹(Gal(Eᵘʳ/E), T(Eᵘʳ))` to `B(T)` obtained by evaluating a cocycle at `σ` identifies its
source with the classes of Newton point zero. Under the Kottwitz map these are precisely
the torsion classes in the integral coinvariants of the cocharacter lattice.

The two inputs are `mem_range_nonabelianH1ToKottwitzSet_iff`, which tests the image by a
norm-one representative, and `torusKottwitzEquiv_symm_mk`, which gives the representative
`λ(π)` attached to a cocharacter `λ` and a uniformizer `π`. Its norm over a period of `λ`
evaluates the orbit sum of `λ` at `π`.

## References

* R. Kottwitz, *Isocrystals with additional structure* (1985), §2.
* R. Kottwitz, *B(G) for all local and global fields* (2014), §1.3.3.
-/

public section

open Function Representation ValuativeRel
open TauCeti.MultiplicativeType

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type*} [CommRing H] [HopfAlgebra E H]
  (hsplit : SplitsOver E (Breve E) H) [Group.FG (CharacterGroup E (Breve E) H)]

/-- Evaluation of a continuous unramified cocycle gives a class of Newton point zero. -/
@[simp]
theorem torusNewtonPoint_nonabelianH1ToKottwitzSet
    (c : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    torusNewtonPoint hsplit (nonabelianH1ToKottwitzSet E H c) = 0 := by
  have := hsplit.finiteType
  have hx : nonabelianH1ToKottwitzSet E H c ∈ Set.range (nonabelianH1ToKottwitzSet E H) :=
    ⟨c, rfl⟩
  obtain ⟨n, hn, b, hb, he⟩ :=
    (mem_range_nonabelianH1ToKottwitzSet_iff (E := E) (H := H)).mp hx
  rw [← he, torusNewtonPoint_mk, cocharacterAverage_eq_zero_iff_isOfFinAddOrder,
    isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
  have h := MonoidHom.TwistedConjClasses.toCoinvariants_mk_twistedNorm
    (toAdd_cocharacterOfPoint_mapValue hsplit normalizedValuation_comp_frobenius) n b
  simpa only [hb, MonoidHom.TwistedConjClasses.toCoinvariants_mk, map_one, toAdd_one,
    map_zero] using h.symm

variable [IsMulTorsionFree (CharacterGroup E (Breve E) H)]

/-- **The zero Newton fibre of an unramified torus.** A class comes from a continuous cocycle
of the maximal unramified extension precisely when its Newton point is zero. -/
theorem mem_range_nonabelianH1ToKottwitzSet_iff_torusNewtonPoint_eq_zero
    {x : KottwitzSet E H} :
    x ∈ Set.range (nonabelianH1ToKottwitzSet E H) ↔ torusNewtonPoint hsplit x = 0 := by
  have := hsplit.finiteType
  constructor
  · rintro ⟨c, rfl⟩
    exact torusNewtonPoint_nonabelianH1ToKottwitzSet hsplit c
  · rw [mem_range_nonabelianH1ToKottwitzSet_iff (E := E) (H := H)]
    obtain ⟨c, rfl⟩ := (torusKottwitzEquiv hsplit).symm.surjective x
    obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ c
    obtain ⟨π, hπ⟩ := exists_isUniformizer E
    obtain ⟨n, hn, hl⟩ := mem_periodicPts_cocharacterAut (frobenius E) l
    rw [torusNewtonPoint_torusKottwitzEquiv_symm_mk,
      cocharacterAverage_eq_zero_iff_sum_eq_zero hn.ne' hl]
    intro hs
    refine ⟨n, hn.ne', _, ?_, (torusKottwitzEquiv_symm_mk hsplit hπ l).symm⟩
    have hu : Units.map (frobenius E : Breve E →* Breve E)
        (Units.map (algebraMap E (Breve E) : E →* Breve E) π) =
        Units.map (algebraMap E (Breve E) : E →* Breve E) π := by
      apply Units.ext
      exact (frobenius E).commutes π
    rw [twistedNorm_pointOfCocharacter hsplit hu, hs, ofAdd_zero, map_one]

include hsplit in
/-- For inversion on the characters, as for an unramified quadratic norm-one torus,
every class is represented by an unramified cocycle. -/
theorem nonabelianH1ToKottwitzSet_surjective_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup E (Breve E) H, frobenius E • χ = χ⁻¹) :
    Surjective (nonabelianH1ToKottwitzSet E H) :=
  fun x ↦ (mem_range_nonabelianH1ToKottwitzSet_iff_torusNewtonPoint_eq_zero hsplit).mpr
    (torusNewtonPoint_eq_zero_of_smul_eq_inv hsplit hinv x)

variable [Coalgebra.IsCocomm E H]

/-- **The integral cohomology comparison for an unramified torus.** Evaluation at Frobenius
followed by the Kottwitz invariant identifies unramified Galois cohomology with the torsion
subgroup of the integral cocharacter coinvariants. -/
noncomputable def nonabelianH1EquivTorsionCoinvariants :
    Additive (NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) ≃+
      AddCommGroup.torsion (cocharacterAut H (frobenius E)).zpowersRepresentation.Coinvariants := by
  let f := MonoidHom.toAdditiveLeft ((torusKottwitzMulEquiv hsplit).toMonoidHom.comp
    (nonabelianH1ToKottwitzSetHom E H))
  have hf (c) : f c = torusKottwitzEquiv hsplit (nonabelianH1ToKottwitzSet E H c.toMul) := by
    simp [f]
  have hmem (c) : f c ∈ AddCommGroup.torsion _ := by
    rw [hf, AddCommGroup.mem_torsion, ← torusNewtonPoint_eq_zero_iff_isOfFinAddOrder]
    exact torusNewtonPoint_nonabelianH1ToKottwitzSet hsplit _
  refine AddEquiv.ofBijective (f.codRestrict _ hmem) ⟨?_, ?_⟩
  · have := hsplit.finiteType
    rw [AddMonoidHom.injective_codRestrict]
    intro c d h
    rw [hf, hf] at h
    exact Additive.toMul.injective (nonabelianH1ToKottwitzSet_injective E H
      ((torusKottwitzEquiv hsplit).injective h))
  · rintro ⟨a, ha⟩
    have hx : (torusKottwitzEquiv hsplit).symm a ∈ Set.range (nonabelianH1ToKottwitzSet E H) := by
      rw [mem_range_nonabelianH1ToKottwitzSet_iff_torusNewtonPoint_eq_zero hsplit,
        torusNewtonPoint_eq_zero_iff_isOfFinAddOrder, Equiv.apply_symm_apply]
      exact (AddCommGroup.mem_torsion _).mp ha
    obtain ⟨c, hc⟩ := hx
    refine ⟨.ofMul c, Subtype.ext ?_⟩
    exact (hf (.ofMul c)).trans ((torusKottwitzEquiv hsplit).eq_symm_apply.mp hc)

/-- The integral comparison takes the class of a cocycle to the Kottwitz invariant of
its value on arithmetic Frobenius. -/
@[simp]
theorem coe_nonabelianH1EquivTorsionCoinvariants
    (c : Additive (NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E)))) :
    (nonabelianH1EquivTorsionCoinvariants hsplit c).val =
      torusKottwitzEquiv hsplit (nonabelianH1ToKottwitzSet E H c.toMul) := by
  simp [nonabelianH1EquivTorsionCoinvariants, AddEquiv.ofBijective]

/-- The inverse comparison realizes a torsion class by the corresponding class in `B(T)`. -/
@[simp]
theorem nonabelianH1ToKottwitzSet_nonabelianH1EquivTorsionCoinvariants_symm
    (a : AddCommGroup.torsion
      (cocharacterAut H (frobenius E)).zpowersRepresentation.Coinvariants) :
    nonabelianH1ToKottwitzSet E H ((nonabelianH1EquivTorsionCoinvariants hsplit).symm a).toMul =
      (torusKottwitzEquiv hsplit).symm a.val := by
  rw [Equiv.eq_symm_apply, ← coe_nonabelianH1EquivTorsionCoinvariants,
    AddEquiv.apply_symm_apply]

end TauCeti.MaxUnramifiedCompletion

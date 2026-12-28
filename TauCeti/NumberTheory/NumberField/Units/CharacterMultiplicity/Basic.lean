/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.InfinitePlace.CharacterMultiplicity
public import TauCeti.NumberTheory.NumberField.Units.Log.BaseChange
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Algebra.TensorProduct.CommonOverfield
import TauCeti.NumberTheory.NumberField.Units.TensorProduct
import TauCeti.RepresentationTheory.BaseChange.Invariants
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RingTheory.Invariant.Units

/-!
# The multiplicity of a character in the units of a number field

Let `L` be a number field and `G = Aut(L/K)` for a subfield `K`. For a field `k` which is an
`ℝ`-algebra, for instance `ℂ`, Dirichlet's unit theorem says that the logarithmic map
`k ⊗[ℤ] (𝓞 L)ˣ → k[S_∞(L)]` (`TauCeti.NumberField.Units.unitsLog`) into the permutation module of
the infinite places of `L` is `G`-equivariant and injective, with image the augmentation submodule
of vectors with coefficient sum zero (`TauCeti.NumberField.Units.range_unitsLog`).

For a nontrivial character `χ : G →* kˣ`, every `χ`-eigenvector of `k[S_∞(L)]` has coefficient sum
zero, so the logarithmic map identifies the `χ`-eigenspaces of `k ⊗[ℤ] (𝓞 L)ˣ` and of
`k[S_∞(L)]` (`TauCeti.NumberField.Units.unitsLogCharEquiv`).

The multiplicity of a character does not depend on the domain in which it takes its values, and
every domain `R` of characteristic zero embeds in a field containing `ℝ`. So the two eigenspaces
have the same rank over every such `R`, in particular over `ℤ_p`, where there is no logarithmic map
to compare them. For a Galois extension `L/F` and a nontrivial character `χ` of `Gal(L/F)` that is
odd, in the sense that it is not trivial on the stabilizer of any infinite place of `L` above a real
place of `F`, the rank of the `χ`-eigenspace of `R ⊗[ℤ] (𝓞 L)ˣ` is therefore the number `r₂(F)` of
complex places of `F` (`TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces`).
The hypothesis concerns the actual stabilizers, so no assumption on the roots of unity in the Galois
closure of `F` is needed. The trivial character has multiplicity `r₁(F) + r₂(F) - 1` instead,
because the units of `L` fixed by `Gal(L/F)` are the units of `F`
(`TauCeti.Algebra.IsInvariant.invariantsUnitsEquiv`); see
`TauCeti.NumberField.Units.finrank_invariants_units`. A nontrivial character that is even, in the
sense that it is trivial on the stabilizer of every infinite place of `L` (for instance any
nontrivial character when `L` is totally real), has multiplicity the number `r₁(F) + r₂(F)` of
infinite places of `F`, which is `1` for `F = ℚ`. If moreover `R` is a principal ideal domain in
which the number of roots of unity of `L` is a unit, such as `ℤ_p` for an odd prime `p` when `L` is
totally real, then `R ⊗[ℤ] (𝓞 L)ˣ` is free, and so is its `χ`-eigenspace, of that rank.

## Main definitions

* `TauCeti.NumberField.Units.unitsLogCharEquiv`: for a nontrivial character `χ`, the
  isomorphism of `χ`-eigenspaces induced by the logarithmic map.

## Main results

* `TauCeti.NumberField.Units.finrank_charEigenspace_units`: over a domain of characteristic zero,
  the multiplicity of a nontrivial character in the units is its multiplicity in the permutation
  module of the infinite places.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces`: the
  multiplicity of a nontrivial odd character in the units is `r₂(F)`;
  `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_nrComplexPlaces_of_injective` is the
  case of a faithful character for `L` totally complex.
* `TauCeti.NumberField.Units.finrank_invariants_units`: the multiplicity of the trivial character
  in the units is the unit rank of `F`.
* `TauCeti.NumberField.Units.finrank_charEigenspace_units_eq_card_infinitePlace`: the multiplicity
  of a nontrivial even character in the units is the number of infinite places of `F`.
* `TauCeti.NumberField.Units.free_charEigenspace_units`: over a principal ideal domain in which
  the number of roots of unity of `L` is a unit, the eigenspaces of the units are free.
* `TauCeti.NumberField.Units.nonempty_charEigenspace_units_linearEquiv`: the eigenspace of the
  units for a nontrivial even character is then free on the infinite places of `F`, and
  `TauCeti.NumberField.Units.nonempty_charEigenspace_units_linearEquiv_rat`: free of rank one for
  `F = ℚ`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Proposition 2.12.
-/

public noncomputable section

open Module MonoidAlgebra NumberField NumberField.InfinitePlace NumberField.Units Representation
  TensorProduct

namespace TauCeti.NumberField.Units

variable {K L k R : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [Field k] [Algebra ℝ k]
  [CommRing R] [IsDomain R] [CharZero R]

/-- For a nontrivial character, the logarithmic map is bijective on eigenspaces: it is injective,
and every eigenvector of `k[S_∞(L)]` lies in its image, the augmentation submodule. -/
private theorem bijective_charEigenspaceMap_unitsLog (χ : (L ≃ₐ[K] L) →* kˣ)
    (hχ : χ ≠ 1) : Function.Bijective ((unitsLog K L k).charEigenspaceMap χ) := by
  refine ⟨IntertwiningMap.charEigenspaceMap_injective χ unitsLog_injective, fun v ↦ ?_⟩
  obtain ⟨x, hx⟩ : (v : k[InfinitePlace L]) ∈
      LinearMap.range (unitsLog K L k).toLinearMap := by
    rw [range_unitsLog]
    exact charEigenspace_ofMulAction_le_augmentationSubrepresentation χ hχ v.property
  rw [IntertwiningMap.toLinearMap_apply] at hx
  -- the preimage `x` of `v` is an eigenvector, by injectivity and equivariance
  refine ⟨⟨x, (mem_charEigenspace_iff _ χ).2 fun g ↦ unitsLog_injective (K := K) ?_⟩,
    Subtype.ext ((IntertwiningMap.coe_charEigenspaceMap_apply _ _ _).trans hx)⟩
  rw [(unitsLog K L k).isIntertwining, map_smul, hx]
  exact (mem_charEigenspace_iff _ χ).1 v.property g

/-- **The units and the infinite places have the same eigenspaces for a nontrivial character.**
For a field `k` which is an `ℝ`-algebra and a nontrivial character `χ : Aut(L/K) →* kˣ`, the
logarithmic map restricts to an isomorphism from the `χ`-eigenspace of `k ⊗[ℤ] (𝓞 L)ˣ` onto the
`χ`-eigenspace of the permutation module `k[S_∞(L)]` of the infinite places of `L`
(`TauCeti.NumberField.Units.coe_unitsLogCharEquiv_apply`). -/
def unitsLogCharEquiv (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1) :
    ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ ≃ₗ[k]
      (ofMulAction k (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ :=
  LinearEquiv.ofBijective _ (bijective_charEigenspaceMap_unitsLog χ hχ)

/-- The isomorphism of eigenspaces is the restriction of the logarithmic map. -/
@[simp]
theorem coe_unitsLogCharEquiv_apply (χ : (L ≃ₐ[K] L) →* kˣ) (hχ : χ ≠ 1)
    (u : ((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ) :
    (unitsLogCharEquiv χ hχ u : k[InfinitePlace L]) = unitsLog K L k u := by
  rw [unitsLogCharEquiv, LinearEquiv.ofBijective_apply,
    IntertwiningMap.coe_charEigenspaceMap_apply]

/-- **The multiplicity of a nontrivial character in the units** of a number field `L` equals its
multiplicity in the permutation module `R[S_∞(L)]` of the infinite places of `L`, over any domain
`R` of characteristic zero, for instance `ℂ` or `ℤ_p`. -/
theorem finrank_charEigenspace_units (χ : (L ≃ₐ[K] L) →* Rˣ) (hχ : χ ≠ 1) :
    finrank R (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange R).charEigenspace χ) =
      finrank R ((ofMulAction R (L ≃ₐ[K] L) (InfinitePlace L)).charEigenspace χ) := by
  have : CharZero K := ((algebraMap K L).charZero_iff (algebraMap K L).injective).2 inferInstance
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  -- compute both ranks over a common overfield `E` of `ℝ` and the fraction field of `R`
  let d := Algebra.TensorProduct.commonOverfield ℚ ℝ (FractionRing R)
  let E := d.Ω
  let _ : Algebra R E := (d.right.toRingHom.comp (algebraMap R (FractionRing R))).toAlgebra
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).2 <|
    d.right.toRingHom.injective.comp (FaithfulSMul.algebraMap_injective R (FractionRing R))
  have hE : (Units.map (algebraMap R E : R →* E)).comp χ ≠ 1 :=
    (MonoidHom.comp_eq_one_iff
      (Units.map_injective (FaithfulSMul.algebraMap_injective R E))).not.2 hχ
  -- the rank for the infinite places does not change from `R` to `E`
  have hplaces := finrank_charEigenspace_baseChange (A := E)
    (ofMulAction R (L ≃ₐ[K] L) (InfinitePlace L)) χ
  rw [((baseChangeOfMulActionEquiv R E _ _).charEigenspaceEquiv _).finrank_eq] at hplaces
  -- nor does the rank for the units, and over `E` the logarithmic map compares the two
  rw [← finrank_charEigenspace_baseChange_tower (B := E), (unitsLogCharEquiv _ hE).finrank_eq,
    hplaces]

variable {F : Type*} [Field F] [NumberField F]
  [Algebra F L]

/-- **The multiplicity of an odd character in the units is `r₂(F)`.** Let `L/F` be a finite
Galois extension of number fields and `R` a domain of characteristic zero, such as `ℂ` or `ℤ_p`.
Let `χ` be a nontrivial character of `Gal(L/F)` with values in `R` that is not trivial on the
stabilizer of any infinite place of `L` above a real place of `F`. Then the `χ`-eigenspace of
`R ⊗[ℤ] (𝓞 L)ˣ` has rank the number `r₂(F)` of complex places of `F`. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces [IsGalois F L] {χ : Gal(L/F) →* Rˣ}
    (hχ : χ ≠ 1) (hodd : ∀ w : InfinitePlace L, (w.comap (algebraMap F L)).IsReal →
      ¬ MulAction.stabilizer Gal(L/F) w ≤ χ.ker) :
    finrank R (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange R).charEigenspace χ) =
      nrComplexPlaces F := by
  rw [finrank_charEigenspace_units χ hχ,
    finrank_charEigenspace_ofMulAction_infinitePlace_eq_nrComplexPlaces hodd]

/-- **The multiplicity of a faithful character in the units is `r₂(F)`.** Let `L/F` be a nontrivial
finite Galois extension of number fields with `L` totally complex, and `R` a domain of
characteristic zero. For an injective character `χ` of `Gal(L/F)` with values in `R`, the
`χ`-eigenspace of `R ⊗[ℤ] (𝓞 L)ˣ` has rank the number `r₂(F)` of complex places of `F`. -/
theorem finrank_charEigenspace_units_eq_nrComplexPlaces_of_injective [IsGalois F L]
    [IsTotallyComplex L] [Nontrivial Gal(L/F)] {χ : Gal(L/F) →* Rˣ}
    (hχ : Function.Injective χ) :
    finrank R (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange R).charEigenspace χ) =
      nrComplexPlaces F :=
  finrank_charEigenspace_units_eq_nrComplexPlaces
    (fun h ↦ not_subsingleton Gal(L/F) ⟨fun _ _ ↦ hχ (by simp [h])⟩)
    fun w ↦ not_stabilizer_le_ker_of_injective hχ (IsTotallyComplex.isComplex w)

/-- **The multiplicity of an even character in the units.** Let `L/F` be a finite Galois extension
of number fields and `R` a domain of characteristic zero, such as `ℂ` or `ℤ_p`. Let `χ` be a
nontrivial character of `Gal(L/F)` with values in `R` that is trivial on the stabilizer of every
infinite place of `L`, for instance any nontrivial character when `L` is totally real
(`NumberField.InfinitePlace.IsUnramified.stabilizer_eq_bot`). Then the `χ`-eigenspace of
`R ⊗[ℤ] (𝓞 L)ˣ` has rank the number `r₁(F) + r₂(F)` of infinite places of `F`. -/
theorem finrank_charEigenspace_units_eq_card_infinitePlace [IsGalois F L] {χ : Gal(L/F) →* Rˣ}
    (hχ : χ ≠ 1) (heven : ∀ w : InfinitePlace L, MulAction.stabilizer Gal(L/F) w ≤ χ.ker) :
    finrank R (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange R).charEigenspace χ) =
      Fintype.card (InfinitePlace F) := by
  rw [finrank_charEigenspace_units χ hχ,
    finrank_charEigenspace_ofMulAction_infinitePlace_eq_card heven]

omit [CharZero R] in
/-- **The eigenspaces of the units are free** over a principal ideal domain `R` in which the number
of roots of unity of `L` is a unit, for instance over `ℤ_p` for an odd prime `p` when `L` has a real
place: then `R ⊗[ℤ] (𝓞 L)ˣ` is free of finite rank (`TauCeti.NumberField.Units.free_tensorProduct`),
and so is each of its submodules. -/
theorem free_charEigenspace_units [IsPrincipalIdealRing R] (h : IsUnit (torsionOrder L : R))
    (χ : (L ≃ₐ[K] L) →* Rˣ) :
    Module.Free R (((ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange R).charEigenspace χ) := by
  have := free_tensorProduct L R h
  -- a submodule of a free module of finite rank over a principal ideal domain is free
  exact .of_basis (Submodule.basisOfPid (Free.chooseBasis R (R ⊗[ℤ] Additive (𝓞 L)ˣ)) _).2

/-- **The `χ`-part of the units is free.** Let `L/F` be a finite Galois extension of number fields
and `R` a principal ideal domain of characteristic zero in which the number of roots of unity of `L`
is a unit, for instance `ℤ_p` for an odd prime `p` when `L` has a real place. For a nontrivial
character `χ` of `Gal(L/F)` with values in `R` that is trivial on the stabilizer of every infinite
place of `L`, the `χ`-eigenspace of `R ⊗[ℤ] (𝓞 L)ˣ` is free on the infinite places of `F`. -/
theorem nonempty_charEigenspace_units_linearEquiv [IsPrincipalIdealRing R] [IsGalois F L]
    (h : IsUnit (torsionOrder L : R)) {χ : Gal(L/F) →* Rˣ} (hχ : χ ≠ 1)
    (heven : ∀ w : InfinitePlace L, MulAction.stabilizer Gal(L/F) w ≤ χ.ker) :
    Nonempty (((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange R).charEigenspace χ ≃ₗ[R]
      (InfinitePlace F → R)) := by
  have := free_charEigenspace_units h χ
  exact ⟨.ofFinrankEq _ _ <| by
    rw [finrank_charEigenspace_units_eq_card_infinitePlace hχ heven, finrank_fintype_fun_eq_card]⟩

/-- **The `χ`-part of the units is free of rank one** for a number field `L` Galois over `ℚ`, a
nontrivial character `χ` of `Gal(L/ℚ)` that is trivial on the stabilizer of every infinite place of
`L`, and coefficients in a principal ideal domain `R` of characteristic zero in which the number of
roots of unity of `L` is a unit. For `L` totally real every character has the stabilizer property
(`NumberField.InfinitePlace.IsUnramified.stabilizer_eq_bot`) and the number of roots of unity is
`2`, so this applies to `R = ℤ_p` for every odd prime `p`. -/
theorem nonempty_charEigenspace_units_linearEquiv_rat [IsPrincipalIdealRing R] [IsGalois ℚ L]
    (h : IsUnit (torsionOrder L : R)) {χ : Gal(L/ℚ) →* Rˣ} (hχ : χ ≠ 1)
    (heven : ∀ w : InfinitePlace L, MulAction.stabilizer Gal(L/ℚ) w ≤ χ.ker) :
    Nonempty (((ofMulDistribMulAction Gal(L/ℚ) (𝓞 L)ˣ).baseChange R).charEigenspace χ ≃ₗ[R] R) :=
  (nonempty_charEigenspace_units_linearEquiv h hχ heven).map
    (·.trans (LinearEquiv.funUnique (InfinitePlace ℚ) R R))

/-- **The multiplicity of the trivial character in the units** of a finite Galois extension `L/F`
of number fields is the unit rank `r₁(F) + r₂(F) - 1` of `F`, over any domain `R` of
characteristic zero. -/
theorem finrank_invariants_units [IsGalois F L] :
    finrank R ((ofMulDistribMulAction Gal(L/F) (𝓞 L)ˣ).baseChange R).invariants =
      NumberField.Units.rank F := by
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  rw [finrank_invariants_baseChange_of_fg,
    (Algebra.IsInvariant.invariantsUnitsEquiv (𝓞 F) (𝓞 L) Gal(L/F)).finrank_eq,
    NumberField.Units.finrank_eq]

end TauCeti.NumberField.Units

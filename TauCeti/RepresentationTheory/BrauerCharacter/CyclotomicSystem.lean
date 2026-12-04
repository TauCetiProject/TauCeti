/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Completion
public import TauCeti.RepresentationTheory.BrauerCharacter.Lattice
public import TauCeti.RingTheory.RootsOfUnity.Henselian

/-!
# Brauer characters at the cyclotomic `p`-modular system

Let `F = ℚ⟮complexRoot e⟯ ⊆ ℂ` and let `v` be a finite place of `F`, with completion `F_v`,
valuation ring `O` and residue field `k`. For `m ∣ e` invertible in `O`, the `m`-th roots of unity
of `k` correspond to those of `O` by reduction, those of `O` to those of `F_v`, and those of `F_v`
to those of `F` and then of `ℂ`. The composite
`TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex v hm hmv : rootsOfUnity m k ≃* rootsOfUnity m ℂ`
is the inverse of the root bijection of the system followed by `F ⊆ ℂ`: it sends the reduction of
an `m`-th root of unity `x` of `𝓞 F` to `x` read in `ℂ`
(`TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex_residue`). With `m = e'`, the part of `e` prime
to `p`, it is the default identification under which Brauer characters over `k` are read.

For a `G`-stable lattice `M` over `O` and an element `g` whose order divides `m`, the Brauer
character of the reduction `k ⊗[O] M` at `g` is the ordinary character `tr (g | M)`, an element of
`O`, read in `ℂ` through `F`: there is `c ∈ F` mapping to `tr (g | M)` in `F_v`, and the Brauer
character is `c ∈ ℂ` (`TauCeti.Cyclotomic.exists_brauerCharacter_baseChange_eq`).

## Main definitions

* `TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex`: the root bijection of the system, read in
  `ℂ`.

## Main results

* `TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex_residue`: it sends the reduction of an
  `m`-th root of unity of `𝓞 F` to that root of unity in `ℂ`.
* `TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex_residue_zetaInteger_pow`: it sends the
  reduction of `complexRoot e ^ (e / m)` to `complexRoot e ^ (e / m)`.
* `TauCeti.Cyclotomic.exists_brauerCharacter_baseChange_eq`: Brauer characters of reductions of
  lattices are the ordinary characters read in `ℂ` through `F`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Lemma 10.1.1, p. 170, and Proposition 10.1.3,
  pp. 170–171.
-/

public section

noncomputable section

open IsDedekindDomain NumberField IsLocalRing HeightOneSpectrum

namespace TauCeti.Cyclotomic

variable {e : ℕ} [NeZero e] (v : HeightOneSpectrum (𝓞 (complexField e))) {m : ℕ} [NeZero m]

local notation "F" => complexField e
local notation "O" => v.adicCompletionIntegers (complexField e)
local notation "Fv" => v.adicCompletion (complexField e)

omit [NeZero m] in
/-- For `m ∣ e`, the power `complexRoot e ^ (e / m)` is a primitive `m`-th root of unity of
`𝓞 F`. -/
theorem isPrimitiveRoot_zetaInteger_pow_div (hm : m ∣ e) :
    IsPrimitiveRoot (complexField.zetaInteger e ^ (e / m)) m :=
  (complexField.isPrimitiveRoot_zetaInteger e).pow (NeZero.pos e)
    (by rw [Nat.div_mul_cancel hm])

/-- The `m`-th roots of unity of `F` and of `O` for `m ∣ e`: both rings contain a primitive one. -/
private theorem primitiveRoots_nonempty (hm : m ∣ e) :
    (primitiveRoots m F).Nonempty ∧ (primitiveRoots m O).Nonempty := by
  have h := isPrimitiveRoot_zetaInteger_pow_div hm
  refine ⟨⟨_, (mem_primitiveRoots (NeZero.pos m)).2
    (h.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F))⟩,
    ⟨_, (mem_primitiveRoots (NeZero.pos m)).2
    (h.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) O))⟩⟩

omit [NeZero m] in
/-- An integer `m` outside `v` is a unit of the completed integers `O`. -/
theorem isUnit_natCast_adicCompletionIntegers (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    IsUnit (m : O) := by
  simpa using (v.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) (m : 𝓞 F)).2 hmv

/-- **The root bijection of the system, read in `ℂ`.** For `m ∣ e` outside `v`, the `m`-th roots of
unity of the residue field `k` of `F_v` are identified with those of `ℂ`: lift to `O` by the
inverse of reduction, pass to `F_v`, take the root of unity of `F` with the same image in `F_v`,
and read it in `ℂ` through `F ⊆ ℂ`. -/
def residueRootsOfUnityEquivComplex (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m ℂ :=
  (rootsOfUnityEquivResidueField (isUnit_natCast_adicCompletionIntegers v hmv)).symm.trans <|
    (rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective O Fv)
      (primitiveRoots_nonempty v hm).2).trans <|
    (rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective F Fv)
      (primitiveRoots_nonempty v hm).1).symm.trans <|
    rootsOfUnityEquivOfPrimitiveRoots (complexField e).val.injective
      (primitiveRoots_nonempty v hm).1

/-- **The root bijection on reductions.** For an `m`-th root of unity `x` of `𝓞 F`, the root
bijection read in `ℂ` sends the reduction of `x` to `x`, read in `ℂ` through `F ⊆ ℂ`. -/
theorem residueRootsOfUnityEquivComplex_residue (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal)
    {x : 𝓞 F} (hx : x ^ m = 1) :
    ((residueRootsOfUnityEquivComplex v hm hmv (rootsOfUnity.mkOfPowEq
        (residue O (algebraMap (𝓞 F) O x)) (by rw [← map_pow, ← map_pow, hx, map_one, map_one])) :
        ℂˣ) : ℂ) = ((x : F) : ℂ) := by
  set ζO : rootsOfUnity m O :=
    rootsOfUnity.mkOfPowEq (algebraMap (𝓞 F) O x) (by rw [← map_pow, hx, map_one])
  set ζF : rootsOfUnity m F :=
    rootsOfUnity.mkOfPowEq (algebraMap (𝓞 F) F x) (by rw [← map_pow, hx, map_one])
  have h1 : (rootsOfUnityEquivResidueField (isUnit_natCast_adicCompletionIntegers v hmv)).symm
      (rootsOfUnity.mkOfPowEq (residue O (algebraMap (𝓞 F) O x))
        (by rw [← map_pow, ← map_pow, hx, map_one, map_one])) = ζO := by
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext (Units.ext (by simp [ζO]))
  have h2 : rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective O Fv)
      (primitiveRoots_nonempty v hm).2 ζO =
      rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective F Fv)
        (primitiveRoots_nonempty v hm).1 ζF := by
    refine Subtype.ext (Units.ext ?_)
    simp only [val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe, ζO, ζF,
      rootsOfUnity.val_mkOfPowEq_coe]
    rfl
  simp only [residueRootsOfUnityEquivComplex, MulEquiv.trans_apply, h1, h2,
    MulEquiv.symm_apply_apply, val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe, ζF,
    rootsOfUnity.val_mkOfPowEq_coe]
  rfl

/-- The root bijection read in `ℂ` sends the reduction of `complexRoot e ^ (e / m)`, a primitive
`m`-th root of unity of `𝓞 F`, to `complexRoot e ^ (e / m)`. Its reduction depends on the place
`v`, and so does the root bijection. -/
theorem residueRootsOfUnityEquivComplex_residue_zetaInteger_pow (hm : m ∣ e)
    (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    ((residueRootsOfUnityEquivComplex v hm hmv (rootsOfUnity.mkOfPowEq
        (residue O (algebraMap (𝓞 F) O (complexField.zetaInteger e ^ (e / m))))
        (by rw [← map_pow, ← map_pow, (isPrimitiveRoot_zetaInteger_pow_div hm).pow_eq_one,
          map_one, map_one])) : ℂˣ) : ℂ) = complexRoot e ^ (e / m) := by
  rw [residueRootsOfUnityEquivComplex_residue v hm hmv
    (isPrimitiveRoot_zetaInteger_pow_div hm).pow_eq_one, complexField.coe_zetaInteger_pow]

/-- The root bijection into the `m`-th roots of unity of `F`: lift to `O` by the inverse of
reduction, pass to `F_v` and take the root of unity of `F` with the same image. -/
private def residueRootsOfUnityEquivField (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    rootsOfUnity m (ResidueField O) ≃* rootsOfUnity m F :=
  (rootsOfUnityEquivResidueField (isUnit_natCast_adicCompletionIntegers v hmv)).symm.trans <|
    (rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective O Fv)
      (primitiveRoots_nonempty v hm).2).trans <|
    (rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective F Fv)
      (primitiveRoots_nonempty v hm).1).symm

/-- **Brauer characters of reductions of lattices at the cyclotomic system.** Let `σ` be a
representation of `G` on a finite free `O`-module `M` (a `G`-stable lattice), and let `g` be a
`p`-regular element whose order divides `m`. Then the ordinary character `tr (σ g)` comes from an
element `c` of `F`, and the Brauer character of the reduction `k ⊗[O] M` at `g`, read through the
root bijection of the system, is `c` in `ℂ`. -/
theorem exists_brauerCharacter_baseChange_eq {G M : Type*} [Monoid G] [AddCommGroup M]
    [Module O M] [Module.Free O M] [Module.Finite O M] (σ : Representation O G M) (p : ℕ)
    (hm : m ∣ e) (hmv : (m : 𝓞 F) ∉ v.asIdeal) {g : G} (hg : p.Coprime (orderOf g))
    (hgm : orderOf g ∣ m) :
    ∃ c : F, algebraMap F Fv c = algebraMap O Fv (LinearMap.trace O M (σ g)) ∧
      (σ.baseChange (ResidueField O)).brauerCharacter p
        (residueRootsOfUnityEquivComplex v hm hmv) g = (c : ℂ) := by
  set τF := residueRootsOfUnityEquivField v hm hmv
  set τv := (rootsOfUnityEquivResidueField (isUnit_natCast_adicCompletionIntegers v hmv)).symm.trans
    (rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective O Fv)
      (primitiveRoots_nonempty v hm).2)
  refine ⟨(σ.baseChange (ResidueField O)).brauerCharacter p τF g, ?_, ?_⟩
  · -- Read in `F_v`, the Brauer character for `τF` is the one for `τv`, which is the trace.
    have : HasEnoughRootsOfUnity O m :=
      ⟨(primitiveRoots_nonempty v hm).2.imp fun _ h ↦ (mem_primitiveRoots (NeZero.pos m)).1 h,
        inferInstance⟩
    rw [← Representation.brauerCharacter_eq_map p τF _ (algebraMap F Fv) τv (fun ζ ↦ ?_) g,
      Representation.brauerCharacter_baseChange_eq_character p τv σ (algebraMap O Fv)
        (fun x hx ↦ ?_) hg hgm]
    · rw [TauCeti.rootsOfUnityLift_of_pow_eq_one τv
        (by rw [← map_pow, hx, map_one] : (algebraMap O (ResidueField O) x) ^ m = 1)]
      have h : (rootsOfUnityEquivResidueField
          (isUnit_natCast_adicCompletionIntegers v hmv)).symm
          (rootsOfUnity.mkOfPowEq (algebraMap O (ResidueField O) x)
            (by rw [← map_pow, hx, map_one])) = rootsOfUnity.mkOfPowEq x hx := by
        rw [MulEquiv.symm_apply_eq]
        exact Subtype.ext (Units.ext (by simp [IsLocalRing.ResidueField.algebraMap_eq]))
      simp only [τv, MulEquiv.trans_apply, h, val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe,
        rootsOfUnity.val_mkOfPowEq_coe]
    · simp only [τF, τv, residueRootsOfUnityEquivField, MulEquiv.trans_apply]
      exact (rootsOfUnityEquivOfPrimitiveRoots_symm_apply _ _ _).symm
  · -- Read in `ℂ`, the Brauer character for `τF` is the one for the root bijection.
    refine Representation.brauerCharacter_eq_map p τF _ (complexField e).val.toRingHom _
      (fun ζ ↦ ?_) g
    simp only [residueRootsOfUnityEquivComplex, τF, residueRootsOfUnityEquivField,
      MulEquiv.trans_apply, val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe]

end TauCeti.Cyclotomic

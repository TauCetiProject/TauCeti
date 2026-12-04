/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Completion
public import TauCeti.RepresentationTheory.BrauerCharacter.Lattice

/-!
# Brauer characters at the cyclotomic `p`-modular system

Let `F = ℚ⟮complexRoot e⟯ ⊆ ℂ` and let `v` be a finite place of `F`, with completion `F_v`,
valuation ring `O` and residue field `k`. For `m ∣ e` invertible in `O`, Brauer characters over `k`
are read in `ℂ` through the root bijection of the system
`TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex v hm hmv`, from the `m`-th roots of unity of
`k` to those of `ℂ`. It sends the reduction of an `m`-th root of unity `x` of `𝓞 F` to `x` read in
`ℂ` (`TauCeti.Cyclotomic.residueRootsOfUnityEquivComplex_residue`). With `m = e'`, the part of `e`
prime to `p`, it is the default identification under which Brauer characters over `k` are read.

For a `G`-stable lattice `M` over `O` and a `p`-regular element `g` whose order divides `m`, the
Brauer character of the reduction `k ⊗[O] M` at `g` is the ordinary character `tr (g | M)`, an
element of `O`, read in `ℂ` through `F`: there is `c ∈ F` mapping to `tr (g | M)` in `F_v`, and the
Brauer character is `c ∈ ℂ` (`TauCeti.Cyclotomic.exists_brauerCharacter_baseChange_eq`).

## Main results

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
  have := complexField.hasEnoughRootsOfUnity_of_dvd hm
  have : HasEnoughRootsOfUnity O m := .of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) O)
  have hmO := (v.isUnit_natCast_adicCompletionIntegers_iff (K := F) m).2 hmv
  set τF := residueRootsOfUnityEquivField v hm hmv
  set τv := (rootsOfUnityEquivResidueField hmO).symm.trans
    (rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective O Fv)
      (HasEnoughRootsOfUnity.primitiveRoots_nonempty O m))
  refine ⟨(σ.baseChange (ResidueField O)).brauerCharacter p τF g, ?_, ?_⟩
  · -- Read in `F_v`, the Brauer character for `τF` is the one for `τv`, which is the trace.
    rw [← Representation.brauerCharacter_eq_map p τF _ (algebraMap F Fv) τv (fun ζ ↦ ?_) g,
      Representation.brauerCharacter_baseChange_eq_character p τv σ (algebraMap O Fv)
        (fun x hx ↦ ?_) hg hgm]
    · rw [TauCeti.rootsOfUnityLift_of_pow_eq_one τv
        (by rw [← map_pow, hx, map_one] : (algebraMap O (ResidueField O) x) ^ m = 1)]
      simp only [τv, MulEquiv.trans_apply, IsLocalRing.ResidueField.algebraMap_eq,
        rootsOfUnityEquivResidueField_symm_mkOfPowEq hmO hx,
        val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe, rootsOfUnity.val_mkOfPowEq_coe]
    · rw [algebraMap_residueRootsOfUnityEquivField, MulEquiv.trans_apply,
        val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe]
  · -- Read in `ℂ`, the Brauer character for `τF` is the one for the root bijection.
    exact Representation.brauerCharacter_eq_map p τF _ (complexField e).val.toRingHom _
      (coe_residueRootsOfUnityEquivComplex v hm hmv) g

end TauCeti.Cyclotomic

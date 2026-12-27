/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.Operators
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Restrict
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic

/-!
# Crystal bases and restriction to the algebra of a set of simple roots

Let `D` be a Cartan datum, `f : κ ↪ ι` an embedding in the index type of its simple roots, and
`U_J = U_q(D.restrict f)`, which acts on every module `M` over `U = U_q(D)` through
`TauCeti.QuantizedEnvelopingAlgebra.ofRestrict`. The string decomposition of a vector along the
simple root `f j` depends only on the torus and on `E_(f j)` and `F_(f j)`. So Kashiwara's and
Lusztig's operators on `M` for the index `j` of `U_J` are those for the index `f j` of `U`. Hence a
crystal basis of `M` is also a crystal basis of its restriction to `U_J`.

The local ring of the crystal basis is arbitrary, so the statement for Kashiwara's operators applies
at `q = 0` and the one for Lusztig's operators at `q = ∞`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isStringDecomposition_restrict_iff`: string decompositions
  over `U_J` and over `U` agree.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigF_restrict`,
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigE_restrict`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_restrict`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraE_restrict`: the operators agree.
* `TauCeti.QuantizedEnvelopingAlgebra.isCrystalBasis_restrict_lusztig_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isCrystalBasis_restrict_kashiwara_iff`: a crystal basis over
  `U_J` is a crystal basis for the operators of `U` with index in the image of `f`.
* `TauCeti.IsCrystalBasis.restrict_lusztig`, `TauCeti.IsCrystalBasis.restrict_kashiwara`: a crystal
  basis of a `U`-module is a crystal basis of its restriction to `U_J`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.6.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι κ X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  [DecidableEq κ] {D : CartanDatum ι X Y} {f : κ ↪ ι} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  [Module (QuantizedEnvelopingAlgebra (D.restrict f) q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra (D.restrict f) q) M]
  (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
    u • m = ofRestrict D f q u • m)
include h

/-- A string decomposition over `U_J` for the index `j` and the element `x` of `U_J` is a string
decomposition over `U` for the index `f j` and the image of `x`. -/
theorem isStringDecomposition_restrict_iff {j : κ} {x : QuantizedEnvelopingAlgebra (D.restrict f) q}
    {mu : X} {u : M} {us : ℕ →₀ M} :
    IsStringDecomposition (D.restrict f) q j x mu u us ↔
      IsStringDecomposition D q (f j) (ofRestrict D f q x) mu u us := by
  simp only [isStringDecomposition_iff, weightSpace_restrict h, h, map_quantumDividedPower,
    ofRestrict_e, CartanDatum.restrict_root, CartanDatum.restrict_coroot,
    CartanDatum.restrict_pairing, CartanDatum.restrict_symmetrizer, Function.comp_apply]

/-! ### The operators -/

section Operators

variable {j : κ} (hM : IsIntegrableAlong D q M {f j})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer (f j)))
  (hM' : IsIntegrableAlong (D.restrict f) q M {j})
  (hgen' : IsGenericQuantumParameter (q ^ (D.restrict f).symmetrizer j))

/-- Lusztig's lowering operator on `M` for the index `j` of `U_J` is the one for the index `f j` of
`U`. -/
theorem lusztigF_restrict :
    lusztigF (D.restrict f) q M j hM' hgen' = lusztigF D q M (f j) hM hgen := by
  refine (eq_lusztigF hM' hgen' fun mu u us hu => ?_).symm
  have hu' := (isStringDecomposition_restrict_iff h).mp hu
  rw [ofRestrict_f] at hu'
  rw [hu'.lusztigF_apply hM hgen]
  simp only [h, map_quantumDividedPower, ofRestrict_f, CartanDatum.restrict_symmetrizer,
    Function.comp_apply]

/-- Lusztig's raising operator on `M` for the index `j` of `U_J` is the one for the index `f j` of
`U`. -/
theorem lusztigE_restrict :
    lusztigE (D.restrict f) q M j hM' hgen' = lusztigE D q M (f j) hM hgen := by
  refine (eq_lusztigE hM' hgen' fun mu u us hu => ?_).symm
  have hu' := (isStringDecomposition_restrict_iff h).mp hu
  rw [ofRestrict_f] at hu'
  rw [hu'.lusztigE_apply hM hgen]
  simp only [h, map_quantumDividedPower, ofRestrict_f, CartanDatum.restrict_symmetrizer,
    Function.comp_apply]

/-- Kashiwara's lowering operator on `M` for the index `j` of `U_J` is the one for the index `f j`
of `U`. -/
theorem kashiwaraF_restrict :
    kashiwaraF (D.restrict f) q M j hM' hgen' = kashiwaraF D q M (f j) hM hgen := by
  refine (eq_kashiwaraF hM' hgen' fun mu u us hu => ?_).symm
  have hu' := (isStringDecomposition_restrict_iff h).mp hu
  rw [ofRestrict_normalizedF] at hu'
  rw [hu'.kashiwaraF_apply hM hgen]
  simp only [h, map_quantumDividedPower, ofRestrict_normalizedF, CartanDatum.restrict_symmetrizer,
    Function.comp_apply]

/-- Kashiwara's raising operator on `M` for the index `j` of `U_J` is the one for the index `f j` of
`U`. -/
theorem kashiwaraE_restrict :
    kashiwaraE (D.restrict f) q M j hM' hgen' = kashiwaraE D q M (f j) hM hgen := by
  refine (eq_kashiwaraE hM' hgen' fun mu u us hu => ?_).symm
  have hu' := (isStringDecomposition_restrict_iff h).mp hu
  rw [ofRestrict_normalizedF] at hu'
  rw [hu'.kashiwaraE_apply hM hgen]
  simp only [h, map_quantumDividedPower, ofRestrict_normalizedF, CartanDatum.restrict_symmetrizer,
    Function.comp_apply]

end Operators

/-! ### Crystal bases -/

section CrystalBasis

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  {L : Submodule O M} {B : Set M}
  (hM' : ∀ j, IsIntegrableAlong (D.restrict f) q M {j})
  (hgen' : ∀ j, IsGenericQuantumParameter (q ^ (D.restrict f).symmetrizer j))

/-- For Lusztig's operators, `(L, B)` is a crystal basis of `M` over `U_J` if and only if it is one
for the operators of `U` with index in the image of `f`. Here `M` need only be integrable along
these indices. -/
theorem isCrystalBasis_restrict_lusztig_iff (hM : ∀ j, IsIntegrableAlong D q M {f j})
    (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer (f j))) :
    IsCrystalBasis (fun j => lusztigF (D.restrict f) q M j (hM' j) (hgen' j))
        (fun j => lusztigE (D.restrict f) q M j (hM' j) (hgen' j))
        (weightSpace (D.restrict f) q M) L B ↔
      IsCrystalBasis (fun j => lusztigF D q M (f j) (hM j) (hgen j))
        (fun j => lusztigE D q M (f j) (hM j) (hgen j)) (weightSpace D q M) L B := by
  simp only [lusztigF_restrict h (hM _) (hgen _), lusztigE_restrict h (hM _) (hgen _),
    funext (weightSpace_restrict h)]

/-- For Kashiwara's operators, `(L, B)` is a crystal basis of `M` over `U_J` if and only if it is
one for the operators of `U` with index in the image of `f`. Here `M` need only be integrable along
these indices. -/
theorem isCrystalBasis_restrict_kashiwara_iff (hM : ∀ j, IsIntegrableAlong D q M {f j})
    (hgen : ∀ j, IsGenericQuantumParameter (q ^ D.symmetrizer (f j))) :
    IsCrystalBasis (fun j => kashiwaraF (D.restrict f) q M j (hM' j) (hgen' j))
        (fun j => kashiwaraE (D.restrict f) q M j (hM' j) (hgen' j))
        (weightSpace (D.restrict f) q M) L B ↔
      IsCrystalBasis (fun j => kashiwaraF D q M (f j) (hM j) (hgen j))
        (fun j => kashiwaraE D q M (f j) (hM j) (hgen j)) (weightSpace D q M) L B := by
  simp only [kashiwaraF_restrict h (hM _) (hgen _), kashiwaraE_restrict h (hM _) (hgen _),
    funext (weightSpace_restrict h)]

/-- **Restriction of crystal bases, for Lusztig's operators.** A crystal basis of a `U`-module is a
crystal basis of its restriction to `U_J`. -/
theorem _root_.TauCeti.IsCrystalBasis.restrict_lusztig {hM : ∀ i, IsIntegrableAlong D q M {i}}
    {hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)}
    (hL : IsCrystalBasis (fun i => lusztigF D q M i (hM i) (hgen i))
      (fun i => lusztigE D q M i (hM i) (hgen i)) (weightSpace D q M) L B) :
    IsCrystalBasis (fun j => lusztigF (D.restrict f) q M j (hM' j) (hgen' j))
      (fun j => lusztigE (D.restrict f) q M j (hM' j) (hgen' j))
      (weightSpace (D.restrict f) q M) L B :=
  (isCrystalBasis_restrict_lusztig_iff h hM' hgen' (fun j => hM (f j)) fun j => hgen (f j)).mpr
    (hL.comp_index f)

/-- **Restriction of crystal bases, for Kashiwara's operators.** A crystal basis of a `U`-module is
a crystal basis of its restriction to `U_J`. -/
theorem _root_.TauCeti.IsCrystalBasis.restrict_kashiwara
    {hM : ∀ i, IsIntegrableAlong D q M {i}}
    {hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)}
    (hL : IsCrystalBasis (fun i => kashiwaraF D q M i (hM i) (hgen i))
      (fun i => kashiwaraE D q M i (hM i) (hgen i)) (weightSpace D q M) L B) :
    IsCrystalBasis (fun j => kashiwaraF (D.restrict f) q M j (hM' j) (hgen' j))
      (fun j => kashiwaraE (D.restrict f) q M j (hM' j) (hgen' j))
      (weightSpace (D.restrict f) q M) L B :=
  (isCrystalBasis_restrict_kashiwara_iff h hM' hgen' (fun j => hM (f j)) fun j => hgen (f j)).mpr
    (hL.comp_index f)

end CrystalBasis

end TauCeti.QuantizedEnvelopingAlgebra

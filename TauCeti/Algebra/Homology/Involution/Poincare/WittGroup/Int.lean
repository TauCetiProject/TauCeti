/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.WittGroup.Even
public import TauCeti.Algebra.Module.Involution.WittGroup.Int

/-!
# The zeroth short symmetric L-groups of the integers

The zeroth short symmetric L-group of `ℤ`, with the identity involution, is the Witt group of
nonsingular symmetric forms over `ℤ`, and the zeroth short even L-group is the Witt group of even
forms. This file combines these isomorphisms with the computation of the Witt groups:

* the signature is an isomorphism from the zeroth short symmetric L-group of `ℤ` to `ℤ`;
* the signature divided by eight is an isomorphism from the zeroth short even L-group of `ℤ` to `ℤ`.

Under these isomorphisms, the homomorphism which forgets evenness is the multiplication by eight.

## Main definitions

* `TauCeti.ModuleWithInvolution.ShortSymmetricLGroup.signatureEquiv`: the signature on the zeroth
  short symmetric L-group of `ℤ`.
* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.signatureDivEightEquiv`: the signature
  divided by eight on the zeroth short even L-group of `ℤ`.

## Main results

* `TauCeti.ModuleWithInvolution.EvenShortSymmetricLGroup.eight_mul_signatureDivEightEquiv`: the
  comparison of the two isomorphisms.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4.
* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192.
-/

public section

noncomputable section

namespace TauCeti.ModuleWithInvolution

open NonsingularSymmetricForm

namespace ShortSymmetricLGroup

/-- **The zeroth short symmetric L-group of `ℤ` is `ℤ`**, by the signature. -/
def signatureEquiv : (trivial ℤ ℤ).ShortSymmetricLGroup 0 ≃+ ℤ :=
  (SymmetricWittGroup.equivShortSymmetricLGroup (isInvertible_trivial ℤ ℤ)).symm.trans
    SymmetricWittGroup.signatureEquiv

/-- The isomorphism `signatureEquiv` corresponds to the signature on the symmetric Witt group. -/
@[simp]
theorem signatureEquiv_equivShortSymmetricLGroup (x : (trivial ℤ ℤ).SymmetricWittGroup) :
    signatureEquiv (SymmetricWittGroup.equivShortSymmetricLGroup (isInvertible_trivial ℤ ℤ) x) =
      SymmetricWittGroup.signatureEquiv x := by
  simp [signatureEquiv]

/-- The isomorphism `signatureEquiv` sends the class of the Poincaré complex of a form to the
signature of the form. -/
@[simp]
theorem signatureEquiv_mk_toPoincareComplex (X : (trivial ℤ ℤ).NonsingularSymmetricForm) :
    signatureEquiv (.mk X.toPoincareComplex) = X.signature ℚ := by
  simp [signatureEquiv]

/-- The inverse of `signatureEquiv` sends `n` to `n` times the class of the Poincaré complex of
`⟨1⟩`. -/
@[simp]
theorem signatureEquiv_symm_apply (n : ℤ) :
    signatureEquiv.symm n = n • .mk (unit ℤ).toPoincareComplex := by
  simp [signatureEquiv]

end ShortSymmetricLGroup

namespace EvenShortSymmetricLGroup

/-- **The zeroth short even L-group of `ℤ` is `ℤ`**, by the signature divided by eight. -/
def signatureDivEightEquiv : (trivial ℤ ℤ).EvenShortSymmetricLGroup 0 ≃+ ℤ :=
  (EvenSymmetricWittGroup.equivEvenShortSymmetricLGroup (isInvertible_trivial ℤ ℤ)).symm.trans
    EvenSymmetricWittGroup.signatureDivEightEquiv

/-- The isomorphism `signatureDivEightEquiv` corresponds to that on the Witt group of even forms. -/
@[simp]
theorem signatureDivEightEquiv_equivEvenShortSymmetricLGroup
    (x : (trivial ℤ ℤ).EvenSymmetricWittGroup) :
    signatureDivEightEquiv
        (EvenSymmetricWittGroup.equivEvenShortSymmetricLGroup (isInvertible_trivial ℤ ℤ) x) =
      EvenSymmetricWittGroup.signatureDivEightEquiv x := by
  simp [signatureDivEightEquiv]

/-- The isomorphism `signatureDivEightEquiv` sends the class of the Poincaré complex of an even form
to the signature of the form divided by eight. -/
@[simp]
theorem signatureDivEightEquiv_mk_toPoincareComplex
    {X : (trivial ℤ ℤ).NonsingularSymmetricForm} (h : X.toPoincareComplex.IsEven) :
    signatureDivEightEquiv (.mk X.toPoincareComplex h) = X.signature ℚ / 8 := by
  simp [signatureDivEightEquiv]

/-- The inverse of `signatureDivEightEquiv` sends `n` to `n` times the class of the Poincaré complex
of the `E₈` lattice. -/
@[simp]
theorem signatureDivEightEquiv_symm_apply (n : ℤ) : signatureDivEightEquiv.symm n =
    n • .mk typeE₈.toPoincareComplex (isEven_toPoincareComplex_iff.2 isEven_typeE₈) := by
  simp [signatureDivEightEquiv]

/-- The signature of a class in the zeroth short even L-group of `ℤ` is eight times its image under
`signatureDivEightEquiv`. Therefore the homomorphism to the zeroth short symmetric L-group is the
multiplication by eight on `ℤ`. -/
theorem eight_mul_signatureDivEightEquiv (x : (trivial ℤ ℤ).EvenShortSymmetricLGroup 0) :
    8 * signatureDivEightEquiv x =
      ShortSymmetricLGroup.signatureEquiv (toShortSymmetricLGroup (trivial ℤ ℤ) 0 x) := by
  obtain ⟨x, rfl⟩ :=
    (EvenSymmetricWittGroup.equivEvenShortSymmetricLGroup (isInvertible_trivial ℤ ℤ)).surjective x
  induction x with | mk X hX =>
  simp [Int.mul_ediv_cancel' hX.eight_dvd_signature]

end EvenShortSymmetricLGroup

end TauCeti.ModuleWithInvolution

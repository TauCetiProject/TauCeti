/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# Homomorphisms of root pairings respecting bases

Let `f : P → Q` be a homomorphism of root pairings, in the sense of Mathlib's `RootPairing.Hom`:
its index bijection matches the roots of `P` with those of `Q`, and its weight map carries each
root to the matching one. Let `b` and `c` be bases of `P` and `Q`, and suppose that `f` carries
simple roots to simple roots. Then `f` preserves the height of every root. So it preserves and
reflects positive roots and simple roots, and it matches the sum of the positive coroots of `P`
with that of `Q`.

The weight map is not assumed to be injective or surjective. An isogeny of root data whose
exponents are all `1` is such a homomorphism
(`TauCeti.RootPairingIsogeny.toHom`), for instance the inclusion of the root lattice of a
semisimple root datum in its weight lattice. The corresponding results for equivalences and for
automorphisms are `RootPairing.Base.height_map` and `RootPairing.Base.height_indexEquiv`.

## Main definitions

* `RootPairing.Hom.supportEquiv`: the bijection between the simple roots of `b` and those of `c`.

## Main results

* `RootPairing.Hom.height_indexEquiv`: the height of a root is that of its image.
* `RootPairing.Hom.isPos_indexEquiv_iff` and `RootPairing.Hom.indexEquiv_mem_support_iff`: a root is
  positive, respectively simple, exactly when its image is.
* `RootPairing.Hom.posCorootSum_weightMap`: the sum of the positive coroots takes the same value on
  a weight and on its image.
* `RootPairing.Hom.monoidHom_comp_weightMap_eq_one_iff`: if the roots of `P` span its weight
  lattice, then a character of the weights of `Q` is trivial on the image of `f` exactly when it is
  trivial on the roots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.6.
-/

public section

open TauCeti

namespace RootPairing.Hom

variable {ι ι' R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {P : RootPairing ι R M N} {Q : RootPairing ι' R M' N'} {b : P.Base} {c : Q.Base} {f : P.Hom Q}

/-- Let `f : P → Q` be a homomorphism of root pairings, and suppose that the roots of `P` span its
weight lattice. Then a character of the weights of `Q` is trivial on the image of `f` exactly when
it is trivial on the roots of `Q`. -/
theorem monoidHom_comp_weightMap_eq_one_iff (f : P.Hom Q) (hspan : P.rootSpan ℤ = ⊤) {G : Type*}
    [MulOneClass G] (χ : Multiplicative M' →* G) :
    χ.comp f.weightMap.toAddMonoidHom.toMultiplicative = 1 ↔
      ∀ i, χ (Multiplicative.ofAdd (Q.root i)) = 1 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · simpa [root_weightMap_apply] using
      DFunLike.congr_fun h (Multiplicative.ofAdd (P.root (f.indexEquiv.symm i)))
  · have hle : P.rootSpan ℤ ≤ AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup'
        (χ.comp f.weightMap.toAddMonoidHom.toMultiplicative).ker) :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩
        simpa [root_weightMap_apply] using h (f.indexEquiv i)
    exact MonoidHom.ext fun x ↦ (hspan ▸ hle) (Submodule.mem_top (x := x.toAdd))

variable [CharZero R] (hf : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
include hf

/-- **Heights are preserved by the homomorphisms of root pairings which respect the bases**: if `f`
carries simple roots to simple roots, then a root and its image have the same height. -/
theorem height_indexEquiv (i : ι) : c.height (f.indexEquiv i) = b.height i := by
  classical
  obtain ⟨n, hn, -, hroot⟩ := b.exists_root_eq_sum_int i
  -- Extend the coefficients `n` by zero to the simple roots of `c`.
  have hsub : b.support.map f.indexEquiv.toEmbedding ⊆ c.support := fun j hj ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact hf k hk
  have hzero (j : ι') (hj : j ∉ b.support.map f.indexEquiv.toEmbedding) :
      n (f.indexEquiv.symm j) = 0 :=
    Function.notMem_support.mp fun h ↦ hj (Finset.mem_map_equiv.mpr (hn h))
  have h : Q.root (f.indexEquiv i) = ∑ j ∈ c.support, n (f.indexEquiv.symm j) • Q.root j := by
    rw [← Finset.sum_subset hsub fun j _ hj ↦ by rw [hzero j hj, zero_smul], Finset.sum_map,
      ← root_weightMap_apply, hroot, map_sum]
    simp [root_weightMap_apply]
  rw [Base.height_eq_sum h, ← Finset.sum_subset hsub fun j _ hj ↦ hzero j hj, Finset.sum_map,
    Base.height_eq_sum hroot]
  simp

/-- A root is positive exactly when its image is. -/
theorem isPos_indexEquiv_iff (i : ι) : c.IsPos (f.indexEquiv i) ↔ b.IsPos i := by
  rw [Base.isPos_iff, Base.isPos_iff, height_indexEquiv hf]

/-- A root is simple exactly when its image is. -/
theorem indexEquiv_mem_support_iff (i : ι) : f.indexEquiv i ∈ c.support ↔ i ∈ b.support := by
  rw [← Base.height_eq_one_iff, ← Base.height_eq_one_iff, height_indexEquiv hf]

/-- The bijection between the simple roots of `b` and the simple roots of `c` induced by `f`. -/
def supportEquiv : b.support ≃ c.support :=
  f.indexEquiv.subtypeEquiv fun i ↦ (indexEquiv_mem_support_iff hf i).symm

@[simp]
theorem coe_supportEquiv_apply (i : b.support) : (supportEquiv hf i : ι') = f.indexEquiv i :=
  (rfl)

@[simp]
theorem coe_supportEquiv_symm_apply (i : c.support) :
    ((supportEquiv hf).symm i : ι) = f.indexEquiv.symm i :=
  (rfl)

/-- **The sum of the positive coroots is preserved by the homomorphisms of root pairings which
respect the bases**, as a functional on the weights. -/
theorem posCorootSum_weightMap [Finite ι] [Finite ι'] (x : M) :
    posCorootSum Q c (f.weightMap x) = posCorootSum P b x := by
  rw [posCorootSum_def, posCorootSum_def]
  refine (Finset.sum_equiv f.indexEquiv (fun i ↦ ?_) fun i _ ↦ (coroot'_weightMap f i x).symm).symm
  rw [mem_posRootsFinset, mem_posRootsFinset, mem_posRoots, mem_posRoots, isPos_indexEquiv_iff hf]

end RootPairing.Hom

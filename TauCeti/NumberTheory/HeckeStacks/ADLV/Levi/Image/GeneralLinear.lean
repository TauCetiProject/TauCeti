/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.KottwitzInvariant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Frobenius
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.Image.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.Fundamental
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Levi images in the affine Deligne–Lusztig sets of `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
that are upper triangular modulo `π`, and let `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I w I}` be the affine
Deligne–Lusztig set of `b ∈ GL_n(L)` and an element `w` of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n`.

Let `ν` be a labelling of the indices which is invariant under the permutation of `w`, and let `M`
be the Levi subgroup of the block diagonal matrices for `ν`. Suppose that `w` is a `P`-alcove
element for the parabolic subgroup `P` with Levi subgroup `M` which `ν` defines: conjugation by `w`
maps the part of `I` at the position `(i, j)` into `I`, for all `i` and `j` with `ν i < ν j`. This
file shows that the `J_b`-orbits on `X_w(b)` are the disjoint union of the `J_c`-orbits on the
affine Deligne–Lusztig sets `X^M_w(c)` of `M`, where `c` runs through representatives of the
`σ`-conjugacy classes of `M` which map to the class of `b` and have the same Kottwitz invariant as
`w`. Here `J_b` and `J_c` are the `σ`-centralizers, and the Kottwitz invariant of `M` is the family
of the orders of the determinants of the blocks. The class of `b` can contain several such classes
of `M`, so the results are stated for a family of representatives. The labels need not increase with
the indices, so `P` need not be a standard parabolic subgroup.

## The proof

By the theorem of Görtz, Haines, Kottwitz and Reuman, every element of `I w I` is `σ`-conjugate
under `I` to an element of `(M ∩ I) w`. This gives surjectivity. For injectivity, let `a` and `a'`
be elements of `M` and let `i ∈ I` with `i a σ(i)⁻¹ = a'`. Comparing the block diagonal parts of
`i a = a' σ(i)` shows that the block diagonal part `d` of `i` satisfies `d a σ(d)⁻¹ = a'`, and `d`
lies in `M ∩ I` because it is upper triangular modulo `π` with units on the diagonal.

## Main results

* `TauCeti.ADLV.toCell_surjective_iwahoriWeylLift`: the comparison map from the twisted product for
  `M ∩ I` is surjective.
* `TauCeti.ADLV.exists_mul_mul_inv_eq_of_mem_twistedCell`: elements of `(M ∩ I) w σ(M ∩ I)` which
  are `σ`-conjugate under `I` are `σ`-conjugate under `M ∩ I`.
* `TauCeti.ADLV.leviKottwitzHom_eq_of_nonempty`: if `X^M_w(c)` is nonempty, then `c` and `w` have
  the same Kottwitz invariant.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_exists_leviSubgroup`: the set `X_w(b)` is
  nonempty exactly when one of the sets `X^M_w(c)` is.
* `TauCeti.ADLV.affineDeligneLusztigPoints_eq_iUnion_smul_image_leviMap_leviSubgroup`: the
  `J_b`-translates of the images of the sets `X^M_w(c)` cover `X_w(b)`.
* `TauCeti.ADLV.leviOrbitMap_leviSubgroup_bijective`: the bijection on orbits.
* `TauCeti.ADLV.leviOrbitMap_leviSubgroup_bijective_wittVector` and
  `TauCeti.ADLV.leviOrbitMap_leviSubgroup_bijective_breve`: the same over the fraction field of the
  Witt vectors of an algebraically closed field, and over the completion `Breve E` of the maximal
  unramified extension of a nonarchimedean local field `E`.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, Theorems 2.1.2 and 2.1.4.
* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, Theorem 3.3.1, and its
  [erratum](https://www.esaga.uni-due.de/f/ulrich.goertz/pdf/Erratum-GHN.pdf).
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.5.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom MulAction TauCeti.GeneralLinear WithZero
open scoped Isocrystal

namespace TauCeti.ADLV

/-- If the entrywise action of an injective endomorphism `σ` preserves the subgroup `I` of
`GL_m(L)`, then it preserves the intersection of `I` with a block diagonal Levi subgroup. -/
theorem map_leviLevel_leviSubgroup {m α : Type*} [Fintype m] [DecidableEq m] {ν : m → α}
    {L : Type*} [CommRing L] {σ : L →+* L} (hσ : Injective σ) {I : Subgroup (GL m L)}
    (hI : I.map (GeneralLinearGroup.map σ) = I) :
    (leviLevel I (leviSubgroup ν L) 1).map (leviSubgroupMap ν σ) =
      leviLevel I (leviSubgroup ν L) 1 :=
  (map_leviLevel hI (subtype_comp_leviSubgroupMap ν σ) fun _ ha ↦ by
    rwa [← Subgroup.mem_comap, comap_generalLinearGroupMap_leviSubgroup _ hσ] at ha).trans
      (by rw [map_one])

/-- Let `J` be an ideal of `O` in the Jacobson radical, let `I` be the image in `GL_m(L)` of the
invertible matrices over `O` which are upper triangular modulo `J`, and let `w₀` lie in a block
diagonal Levi subgroup `M`. Two elements of the twisted cell of `w₀` for `M ∩ I` which are
`σ`-conjugate under `I` are `σ`-conjugate under `M ∩ I`. -/
theorem exists_mul_mul_inv_eq_of_mem_twistedCell {m α O L : Type*} [Fintype m] [LinearOrder m]
    [CommRing O] [CommRing L] [Algebra O L] {σ : L →+* L} {ν : m → α} {J : Ideal O}
    (hJ : J ≤ Ring.jacobson O) {w₀ i a a' : GL m L} (hw₀ : w₀ ∈ leviSubgroup ν L)
    (hi : i ∈ (upperTriangularCongruenceSubgroup m J).map (GeneralLinearGroup.map (algebraMap O L)))
    (ha : a ∈ twistedCell (GeneralLinearGroup.map σ) (leviSubgroup ν L ⊓
      (upperTriangularCongruenceSubgroup m J).map (GeneralLinearGroup.map (algebraMap O L))) w₀)
    (ha' : a' ∈ twistedCell (GeneralLinearGroup.map σ) (leviSubgroup ν L ⊓
      (upperTriangularCongruenceSubgroup m J).map (GeneralLinearGroup.map (algebraMap O L))) w₀)
    (h : i * a * (GeneralLinearGroup.map σ i)⁻¹ = a') :
    ∃ d ∈ leviSubgroup ν L ⊓
        (upperTriangularCongruenceSubgroup m J).map (GeneralLinearGroup.map (algebraMap O L)),
      d * a * (GeneralLinearGroup.map σ d)⁻¹ = a' := by
  have hmem {a : GL m L} (ha : a ∈ twistedCell (GeneralLinearGroup.map σ) (leviSubgroup ν L ⊓
      (upperTriangularCongruenceSubgroup m J).map (GeneralLinearGroup.map (algebraMap O L))) w₀) :
      a ∈ leviSubgroup ν L := by
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_twistedCell_iff.mp ha
    exact mul_mem (mul_mem hc.1 hw₀) (map_mem_leviSubgroup _ hd.1)
  exact exists_mem_leviSubgroup_mul_mul_inv_eq hJ hi (hmem ha) (hmem ha') h

/-- **The Kottwitz obstruction for the Levi subgroup.** Let `v` be a valuation of `L` which `σ`
preserves and which is at most one on `O`, let `I` be a subgroup of the image of `GL_m(O)` in
`GL_m(L)`, and let `M` be a block diagonal Levi subgroup. If the affine Deligne–Lusztig set of `M`
for `c` and `w₀` at the level `M ∩ I` is nonempty, then the determinants of the corresponding blocks
of `c` and `w₀` have the same order. -/
theorem leviKottwitzHom_eq_of_nonempty {m α O L : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq α] [CommRing O] [CommRing L] [Algebra O L] {σ : L →+* L} {ν : m → α}
    {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x) (hvO : ∀ x, v (algebraMap O L x) ≤ 1)
    {I : Subgroup (GL m L)} (hI : I ≤ (GeneralLinearGroup.map (algebraMap O L)).range)
    {c w₀ : leviSubgroup ν L}
    (hX : (affineDeligneLusztigPoints (leviSubgroupMap ν σ) (leviLevel I (leviSubgroup ν L) 1)
      c w₀).Nonempty) :
    leviKottwitzHom v ν c = leviKottwitzHom v ν w₀ := by
  have hK : leviLevel I (leviSubgroup ν L) 1 ≤ (leviKottwitzHom v ν).ker := fun g hg ↦ by
    rw [leviLevel_one, Subgroup.mem_subgroupOf] at hg
    exact leviKottwitzHom_eq_one_of_mem_range ν hvO (hI hg)
  obtain ⟨z, hz⟩ := exists_twistedConjugate_eq_of_nonempty (τ := MonoidHom.id _)
    (MonoidHom.ext fun g ↦ leviKottwitzHom_leviSubgroupMap ν hv g) hK hX
  simpa using hz

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n : ℕ} {α : Type*}
  [LinearOrder α] {ν : Fin n → α} {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L} {u : Lˣ}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}

/-- The normalized valuation of `L`. -/
local notation "v" => IsDedekindDomain.HeightOneSpectrum.valuation L
  (IsDiscreteValuationRing.maximalIdeal O)

/-- The Iwahori subgroup of `GL_n(L)`. -/
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin n) O)

/-- The intersection of the Iwahori subgroup with the Levi subgroup. -/
local notation "K" => leviLevel I (leviSubgroup ν L) 1

/-- The Kottwitz obstruction at the Iwahori level, for an endomorphism of `O` which fixes a
uniformizer. -/
private theorem leviKottwitzHom_eq_of_nonempty_iwahori
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hπ : Irreducible π) (hφπ : φ π = π)
    {c w₀ : leviSubgroup ν L}
    (hX : (affineDeligneLusztigPoints (leviSubgroupMap ν σ) K c w₀).Nonempty) :
    leviKottwitzHom v ν c = leviKottwitzHom v ν w₀ :=
  leviKottwitzHom_eq_of_nonempty
    (IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ))
    (IsDiscreteValuationRing.maximalIdeal O).valuation_le_one (Subgroup.map_le_range _ _) hX

variable {p f : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O]
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  (hu : (u : L) = algebraMap O L π)
  (hν : ∀ i, ν (w.right i) = ν i)
  (hc : ∀ i j, ν i < ν j → (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)

include hσ hf hφ hπ hφπ hu hν hc in
/-- **The comparison map of a `P`-alcove element of `GL_n` is surjective.** Let `ν` be a labelling
of the indices which is invariant under the permutation of `w`, let `M` be its Levi subgroup, and
suppose that conjugation by the lift of `w` maps the part of the Iwahori subgroup `I` at the
position `(i, j)` into `I`, for all `i` and `j` with `ν i < ν j`. Then the comparison map
`I ×^(M ∩ I) ((M ∩ I) w σ(M ∩ I)) → I w σ(I)` is surjective. -/
theorem toCell_surjective_iwahoriWeylLift :
    Surjective (TwistedProduct.toCell : TwistedProduct (GeneralLinearGroup.map σ)
      (iwahoriWeylLift u w) (inf_le_right : leviSubgroup ν L ⊓ I ≤ I) → _) := by
  refine TwistedProduct.toCell_surjective_iff.mpr fun y hy ↦ ?_
  rw [twistedCell_eq_doubleCoset (map_map_algebraMap_iwahori_of_residue_eq_pow (Fin n) hσ hφ
    hπ.maximalIdeal_eq hφπ)] at hy
  obtain ⟨g, hg, a, ha, h⟩ := exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le hσ hf
    hφ hπ hφπ hu (fun i j ↦ by rw [hν, hν]) hc hy
  refine ⟨g, hg, mem_twistedCell_iff.mpr ⟨a, ha, 1, one_mem _, ?_⟩⟩
  rw [h, map_one, mul_one]

include hσ hf hφ hπ hφπ hu hν hc in
/-- The surjectivity of the comparison map in the form in which the general results on Levi images
ask for it, for the conjugate of the Levi subgroup by `1`. -/
private theorem toCell_surjective_map_conj_one :
    Surjective (TwistedProduct.toCell : TwistedProduct (GeneralLinearGroup.map σ)
      (iwahoriWeylLift u w) (inf_le_right :
        (leviSubgroup ν L).map (MulAut.conj (1 : GL (Fin n) L)).toMonoidHom ⊓ I ≤ I) → _) := by
  rw [TwistedProduct.toCell_surjective_iff, Subgroup.map_conj_one]
  exact TwistedProduct.toCell_surjective_iff.mp
    (toCell_surjective_iwahoriWeylLift hσ hf hφ hπ hφπ hu hν hc)

include hσ hf hφ hπ hφπ hu hc in
/-- **Nonemptiness for `P`-alcove elements.** Let `ν` be a labelling of the indices which is
invariant under the permutation of `w`, and suppose that conjugation by the lift of `w` maps the
part of the Iwahori subgroup `I` at the position `(i, j)` into `I`, for all `i` and `j` with
`ν i < ν j`. Then `X_w(b)` is nonempty exactly when the affine Deligne–Lusztig set of `w` and some
element `c` of the Levi subgroup for `ν` is nonempty, where `c` is `σ`-conjugate to `b` in
`GL_n(L)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_exists_leviSubgroup {b : GL (Fin n) L} :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w)).Nonempty ↔
      ∃ c : leviSubgroup ν L, TwistedConjClasses.mk (GeneralLinearGroup.map σ) c.val =
          .mk (GeneralLinearGroup.map σ) b ∧
        (affineDeligneLusztigPoints (leviSubgroupMap ν σ) K c
          ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩).Nonempty :=
  have hI := map_map_algebraMap_iwahori_of_residue_eq_pow (Fin n) hσ hφ hπ.maximalIdeal_eq hφπ
  affineDeligneLusztigPoints_nonempty_iff_exists_levi hI (map_leviLevel_leviSubgroup σ.injective hI)
    (subtype_comp_leviSubgroupMap ν σ) (by simp)
    (toCell_surjective_map_conj_one hσ hf hφ hπ hφπ hu hν hc)

variable {ι : Type*} {B : ι → leviSubgroup ν L} {h : ι → GL (Fin n) L} {b : GL (Fin n) L}
  (hB : ∀ i, h i * B i * (GeneralLinearGroup.map σ (h i))⁻¹ = b)
  (hcov : ∀ c : leviSubgroup ν L,
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) c.val = .mk (GeneralLinearGroup.map σ) b →
    leviKottwitzHom ((IsDiscreteValuationRing.maximalIdeal O).valuation L) ν c =
      leviKottwitzHom ((IsDiscreteValuationRing.maximalIdeal O).valuation L) ν
        ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩ →
      ∃ i, TwistedConjClasses.mk (leviSubgroupMap ν σ) (B i) = .mk (leviSubgroupMap ν σ) c)

include hσ hf hφ hπ hφπ hu hc hcov hB in
/-- **The Levi images cover `X_w(b)`.** Let `ν` be a labelling of the indices which is invariant
under the permutation of `w`, let `M` be its Levi subgroup, and suppose that conjugation by the lift
of `w` maps the part of the Iwahori subgroup `I` at the position `(i, j)` into `I`, for all `i` and
`j` with `ν i < ν j`. Let `B i` be elements of `M` which are conjugated to `b` by `h i`, such that
every element of `M` which is `σ`-conjugate to `b` in `GL_n(L)` and has the Kottwitz invariant of
`w` is `σ`-conjugate in `M` to one of the `B i`. Then the translates of the images of the sets
`X^M_w(B i)` by the `σ`-centralizer of `b` cover `X_w(b)`. -/
theorem affineDeligneLusztigPoints_eq_iUnion_smul_image_leviMap_leviSubgroup :
    affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u w) =
      ⋃ i, ⋃ j ∈ @stabilizer _ _ _ (GeneralLinearGroup.map σ).twistedConjAction b,
        (fun p ↦ j • h i • leviMap I (leviSubgroup ν L) 1 p) ''
          affineDeligneLusztigPoints (leviSubgroupMap ν σ) K (B i)
            ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩ :=
  have hI := map_map_algebraMap_iwahori_of_residue_eq_pow (Fin n) hσ hφ hπ.maximalIdeal_eq hφπ
  affineDeligneLusztigPoints_eq_iUnion_smul_image_leviMap hI
    (map_leviLevel_leviSubgroup σ.injective hI)
    (subtype_comp_leviSubgroupMap ν σ) (by simp) hB
    (toCell_surjective_map_conj_one hσ hf hφ hπ hφπ hu hν hc)
    fun c hcb hX ↦ hcov c hcb (leviKottwitzHom_eq_of_nonempty_iwahori hσ hπ hφπ hX)

include hσ hf hφ hπ hφπ hu hc hcov in
/-- **The orbits on `X_w(b)` for a `P`-alcove element.** Let `ν` be a labelling of the indices which
is invariant under the permutation of `w`, let `M` be its Levi subgroup, and suppose that
conjugation by the lift of `w` maps the part of the Iwahori subgroup `I` at the position `(i, j)`
into `I`, for all `i` and `j` with `ν i < ν j`. Let `B i` be representatives of the `σ`-conjugacy
classes of `M` which map to the class of `b` and have the Kottwitz invariant of `w`, conjugated to
`b` by `h i`. There may be further classes among those of the `B i`; their sets `X^M_w(B i)` are
empty. Then the orbits of the `σ`-centralizers of the `B i` in `M` on the sets `X^M_w(B i)`
correspond bijectively to the orbits of the `σ`-centralizer of `b` on `X_w(b)`. -/
theorem leviOrbitMap_leviSubgroup_bijective
    (hinj : Injective fun i ↦ TwistedConjClasses.mk (leviSubgroupMap ν σ) (B i)) :
    Bijective (leviOrbitMap (w := iwahoriWeylLift u w)
      (w₀ := ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩)
      (map_map_algebraMap_iwahori_of_residue_eq_pow (Fin n) hσ hφ hπ.maximalIdeal_eq hφπ).le
      (map_leviLevel_leviSubgroup σ.injective
        (map_map_algebraMap_iwahori_of_residue_eq_pow (Fin n) hσ hφ hπ.maximalIdeal_eq hφπ)).ge
      (subtype_comp_leviSubgroupMap ν σ) (by simp) hB) :=
  have hI := map_map_algebraMap_iwahori_of_residue_eq_pow (Fin n) hσ hφ hπ.maximalIdeal_eq hφπ
  ⟨leviOrbitMap_injective _ _ _ _ _
      (by
        rw [Subgroup.map_conj_one]
        exact fun _ hi _ hm _ hm' ↦ exists_mul_mul_inv_eq_of_mem_twistedCell
          (ringJacobson_eq_maximalIdeal O).ge (iwahoriWeylLift_mem_leviSubgroup u hν) hi hm hm')
      hinj,
    leviOrbitMap_surjective hI (map_leviLevel_leviSubgroup σ.injective hI) _ _ hB
      (toCell_surjective_map_conj_one hσ hf hφ hπ hφπ hu hν hc) fun c hcb hX ↦
        hcov c hcb (leviKottwitzHom_eq_of_nonempty_iwahori hσ hπ hφπ hX)⟩

end DiscreteValuationRing

section WittVector

variable {p n : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  {α : Type*} [LinearOrder α] {ν : Fin n → α} {u : K(p, k)ˣ}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
  {ι : Type*} {B : ι → leviSubgroup ν K(p, k)} {h : ι → GL (Fin n) K(p, k)}
  {b : GL (Fin n) K(p, k)}

/-- **The orbits on `X_w(b)` for a `P`-alcove element, over the Witt vectors** of an algebraically
closed field of characteristic `p`. Let `ν` be a labelling of the indices which is invariant under
the permutation of `w`, let `M` be its Levi subgroup, and suppose that conjugation by the lift of
`w` for the uniformizer `p` maps the part of the Iwahori subgroup `I` at the position `(i, j)` into
`I`, for all `i` and `j` with `ν i < ν j`. Let `B i`, conjugated to `b` by `h i`, represent the
distinct `σ`-conjugacy classes of `M` which map to the class of `b` and have the Kottwitz invariant
of `w`. Then the orbits of the `σ`-centralizers of the `B i` on the sets `X^M_w(B i)` correspond
bijectively to the orbits of the `σ`-centralizer of `b` on `X_w(b)`. -/
theorem leviOrbitMap_leviSubgroup_bijective_wittVector (hu : (u : K(p, k)) = p)
    (hν : ∀ i, ν (w.right i) = ν i)
    (hc : ∀ i j, ν i < ν j → (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    (hB : ∀ i, h i * B i * (GeneralLinearGroup.map φ(p, k) (h i))⁻¹ = b)
    (hcov : ∀ c : leviSubgroup ν K(p, k), TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k))
        c.val = .mk (GeneralLinearGroup.map φ(p, k)) b →
      leviKottwitzHom ((IsDiscreteValuationRing.maximalIdeal (_root_.WittVector p k)).valuation
          K(p, k)) ν c =
        leviKottwitzHom ((IsDiscreteValuationRing.maximalIdeal (_root_.WittVector p k)).valuation
          K(p, k)) ν ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩ →
      ∃ i, TwistedConjClasses.mk (leviSubgroupMap ν φ(p, k)) (B i) =
        .mk (leviSubgroupMap ν φ(p, k)) c)
    (hinj : Injective fun i ↦ TwistedConjClasses.mk (leviSubgroupMap ν φ(p, k)) (B i)) :
    Bijective (leviOrbitMap (w := iwahoriWeylLift u w)
      (w₀ := ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩)
      (map_map_algebraMap_iwahori_wittVector (Fin n) p k).le
      (map_leviLevel_leviSubgroup φ(p, k).injective
        (map_map_algebraMap_iwahori_wittVector (Fin n) p k)).ge
      (subtype_comp_leviSubgroupMap ν φ(p, k)) (by simp) hB) :=
  leviOrbitMap_leviSubgroup_bijective (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast]) hν hc hB hcov hinj

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ}

/-- The arithmetic Frobenius of `Breve E`, acting entrywise on `GL_n(Breve E)`. -/
local notation "Φ" => GeneralLinearGroup.map (n := Fin n) (frobenius E : Breve E →+* Breve E)

variable {π : 𝒪[E]} {α : Type*} [LinearOrder α] {ν : Fin n → α} {u : (Breve E)ˣ}
  {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
  {ι : Type*} {B : ι → leviSubgroup ν (Breve E)} {h : ι → GL (Fin n) (Breve E)}
  {b : GL (Fin n) (Breve E)}

/-- **The orbits on `X_w(b)` for a `P`-alcove element, over `Breve E`**, for the arithmetic
Frobenius and a uniformizer `π` of the nonarchimedean local field `E`. Let `ν` be a labelling of the
indices which is invariant under the permutation of `w`, let `M` be its Levi subgroup, and suppose
that conjugation by the lift of `w` for `π` maps the part of the Iwahori subgroup `I` at the
position `(i, j)` into `I`, for all `i` and `j` with `ν i < ν j`. Let `B i`, conjugated to `b` by
`h i`, represent the distinct `σ`-conjugacy classes of `M` which map to the class of `b` and have
the Kottwitz invariant of `w`. Then the orbits of the `σ`-centralizers of the `B i` on the sets
`X^M_w(B i)` correspond bijectively to the orbits of the `σ`-centralizer of `b` on `X_w(b)`. -/
theorem leviOrbitMap_leviSubgroup_bijective_breve (hπ : Irreducible π)
    (hu : (u : Breve E) = algebraMap E (Breve E) π)
    (hν : ∀ i, ν (w.right i) = ν i)
    (hc : ∀ i j, ν i < ν j → (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    (hB : ∀ i, h i * B i * (Φ (h i))⁻¹ = b)
    (hcov : ∀ c : leviSubgroup ν (Breve E),
      TwistedConjClasses.mk Φ c.val = .mk Φ b →
      leviKottwitzHom ((IsDiscreteValuationRing.maximalIdeal 𝒪[Breve E]).valuation (Breve E)) ν c =
        leviKottwitzHom ((IsDiscreteValuationRing.maximalIdeal 𝒪[Breve E]).valuation (Breve E)) ν
          ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩ →
      ∃ i, TwistedConjClasses.mk (leviSubgroupMap ν (frobenius E : Breve E →+* Breve E)) (B i) =
        .mk (leviSubgroupMap ν (frobenius E : Breve E →+* Breve E)) c)
    (hinj : Injective fun i ↦
      TwistedConjClasses.mk (leviSubgroupMap ν (frobenius E : Breve E →+* Breve E)) (B i)) :
    Bijective (leviOrbitMap (w := iwahoriWeylLift u w)
      (w₀ := ⟨iwahoriWeylLift u w, iwahoriWeylLift_mem_leviSubgroup u hν⟩)
      (map_map_algebraMap_iwahori_breve (Fin n) E).le
      (map_leviLevel_leviSubgroup (frobenius E : Breve E →+* Breve E).injective
        (map_map_algebraMap_iwahori_breve (Fin n) E)).ge
      (subtype_comp_leviSubgroupMap ν (frobenius E : Breve E →+* Breve E)) (by simp) hB) := by
  refine of_integer_breve (E := E) fun hσ hf hφ h ↦ ?_
  obtain ⟨ϖ, hϖ, hφϖ, hϖπ⟩ := h hπ
  exact leviOrbitMap_leviSubgroup_bijective hσ hf hφ hϖ hφϖ (hu.trans hϖπ.symm) hν hc hB hcov hinj

end LocalField

end TauCeti.ADLV

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.GroupTheory.TitsSystem.Bruhat.Demazure
import TauCeti.GroupTheory.TitsSystem.Comap

/-!
# Iwahori double cosets of permutations and the Demazure product

Let `O` be a local ring with residue field `k` and let `I` be the Iwahori subgroup of `GL_n(O)`, the
matrices that are upper triangular modulo the maximal ideal. For permutations `a` and `b` of the
coordinates, with permutation matrices of the same name, this file shows that the product
`(I a I)(I b I)` contains the double coset of the Demazure product `a ⋆ b`:

`I (a ⋆ b) I ⊆ (I a I) (I b I)`.

The subgroup `I` is the preimage of the Borel subgroup `B` of upper triangular matrices under the
reduction map `GL_n(O) → GL_n(k)`, and `I a I` is the preimage of the Bruhat cell `B a B`. So the
inclusion follows from `TauCeti.TitsSystem.bruhatCell_demazureMul_subset` for the standard Tits
system of `GL_n(k)`.

## Main results

* `TauCeti.doubleCoset_permutationGL_eq_preimage_bruhatCell`: `I a I` is the preimage of `B a B`.
* `TauCeti.doubleCoset_permutationGL_demazureMul_subset`: the inclusion for `a ⋆ b`.
* `TauCeti.exists_permutationGL_mul_mul_permutationGL_mem_doubleCoset_demazureMul`: over an
  `O`-algebra `L`, some `a g b` with `g` in the image of `I` lies in the double coset of `a ⋆ b` for
  the image of `I` in `GL_n(L)`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
-/

public section

open DoubleCoset Equiv IsLocalRing _root_.Matrix
open scoped Pointwise

namespace TauCeti

open BraidGroup

variable {O : Type*} [CommRing O] [IsLocalRing O] {n : ℕ}

/-- **Iwahori double cosets of permutations are preimages of Bruhat cells.** For a local ring `O`
with residue field `k`, the double coset of a permutation `a` for the Iwahori subgroup of
`GL_(n+1)(O)` is the preimage of the Bruhat cell of `a` in `GL_(n+1)(k)`. -/
theorem doubleCoset_permutationGL_eq_preimage_bruhatCell (a : Perm (Fin (n + 1))) :
    doubleCoset (permutationGL a) (iwahori (Fin (n + 1)) O : Set (GL (Fin (n + 1)) O))
        (iwahori (Fin (n + 1)) O) =
      GeneralLinearGroup.map (residue O) ⁻¹' (glTitsSystem (ResidueField O) n).bruhatCell
        ((glTitsSystemWeylGroupMulEquivPerm (ResidueField O) n).symm a) := by
  rw [glTitsSystemWeylGroupMulEquivPerm_symm_apply, TitsSystem.bruhatCell_mk,
    ← comap_generalLinearGroupMap_residue_upperTriangularGroup, ← glTitsSystem_subgroupB]
  have h := (glTitsSystem (ResidueField O) n).preimage_doubleCoset
    (f := GeneralLinearGroup.map (residue O)) (w := permutationGL a)
    (fun g _ ↦ TitsSystem.exists_mul_eq_of_surjective _
      (GeneralLinearGroup.map_surjective _ residue_surjective) g) (by simp)
  simpa using h.symm

/-- **The double coset of the Demazure product.** Let `I` be the Iwahori subgroup of `GL_n(O)` for a
local ring `O`. For all permutations `a` and `b` the double coset of the Demazure product `a ⋆ b` is
contained in the product of the double cosets of `a` and `b`. -/
theorem doubleCoset_permutationGL_demazureMul_subset (a b : Perm (Fin n)) :
    doubleCoset (permutationGL ((permCoxeterSystem n).demazureMul a b))
        (iwahori (Fin n) O : Set (GL (Fin n) O)) (iwahori (Fin n) O) ⊆
      doubleCoset (permutationGL a) (iwahori (Fin n) O : Set (GL (Fin n) O)) (iwahori (Fin n) O) *
        doubleCoset (permutationGL b) (iwahori (Fin n) O : Set (GL (Fin n) O))
          (iwahori (Fin n) O) := by
  obtain _ | n := n
  · exact fun x _ ↦ ⟨_, mem_doubleCoset_self _ _ _, _, mem_doubleCoset_self _ _ _,
      Subsingleton.elim _ _⟩
  let e := (glTitsSystemWeylGroupMulEquivPerm (ResidueField O) n).symm
  -- `e` sends adjacent transpositions to simple reflections, so it preserves Demazure products
  have he : e ((permCoxeterSystem (n + 1)).demazureMul a b) =
      (glTitsSystem _ n).coxeterSystem.demazureMul (e a) (e b) := by
    refine CoxeterSystem.map_demazureMul_of_injective _ (φ := e.toMonoidHom) e.injective
      (f := glTitsSystemSimple _ n) (fun i ↦ ?_) a b
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq, TitsSystem.coxeterSystem_simple,
      glTitsSystemWeylGroupMulEquivPerm_glTitsSystemSimple, permCoxeterSystem_simple,
      transposition_eq_swap]
    exact congrArg₂ swap (Fin.ext (by simp)) (Fin.ext (by simp))
  simp only [doubleCoset_permutationGL_eq_preimage_bruhatCell]
  intro z hz
  rw [Set.mem_preimage, he] at hz
  obtain ⟨x, hx, y, hy, hxy⟩ := TitsSystem.bruhatCell_demazureMul_subset _ _ _ hz
  obtain ⟨x, rfl⟩ := GeneralLinearGroup.map_surjective _ residue_surjective x
  refine ⟨x, hx, x⁻¹ * z, ?_, mul_inv_cancel_left x z⟩
  rwa [Set.mem_preimage, map_mul, map_inv, ← hxy, inv_mul_cancel_left]

/-- Let `O` be a local ring, let `L` be an `O`-algebra, and let `I` be the image in `GL_n(L)` of the
Iwahori subgroup of `GL_n(O)`. For all permutations `a` and `b` there is `g ∈ I` such that `a g b`
lies in the double coset `I (a ⋆ b) I` of the Demazure product. -/
theorem exists_permutationGL_mul_mul_permutationGL_mem_doubleCoset_demazureMul
    {L : Type*} [CommRing L] [Algebra O L] (a b : Perm (Fin n)) :
    ∃ g ∈ (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)),
      permutationGL a * g * permutationGL b ∈
        doubleCoset (permutationGL ((permCoxeterSystem n).demazureMul a b))
          ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)) : Set (GL (Fin n) L))
          ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L))) := by
  obtain ⟨_, hy, _, hz, h⟩ :=
    doubleCoset_permutationGL_demazureMul_subset (O := O) a b (mem_doubleCoset_self _ _ _)
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_doubleCoset.1 hy
  obtain ⟨p', hp', q', hq', rfl⟩ := mem_doubleCoset.1 hz
  refine ⟨_, Subgroup.mem_map_of_mem _ (mul_mem hq hp'), mem_doubleCoset.2
    ⟨_, Subgroup.mem_map_of_mem _ (inv_mem hp), _, Subgroup.mem_map_of_mem _ (inv_mem hq'), ?_⟩⟩
  have h := congrArg (GeneralLinearGroup.map (algebraMap O L)) h
  simp only [map_mul, map_permutationGL] at h
  simp only [map_mul, map_inv, ← h]
  group

end TauCeti

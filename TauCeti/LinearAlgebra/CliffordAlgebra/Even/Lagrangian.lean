/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Center
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# The half-sum of the interleaved Clifford volume and one

For a basis `b` indexed by `Fin n × Fin 2`, the Clifford volume uses the order that puts
`b (i, 0)` immediately before `b (i, 1)` for each `i`. In the diagonalization of a hyperbolic
basis these two vectors play the roles of the sum and difference of a hyperbolic pair, but the
construction does not require such a presentation.

`QuadraticForm.halfOneAddBasisVolume_mem_center_even` gives centrality in `even Q` for a pairwise
`Q`-orthogonal basis. `QuadraticForm.isIdempotentElem_halfOneAddBasisVolume` gives idempotence
when the product of the quadratic values is `(-1)^n` as well. Together they give a central
idempotent for splitting the even Clifford algebra when `2` is invertible.
idempotent for splitting the even Clifford algebra when `2` is invertible.
-/

public section

noncomputable section

namespace CliffordAlgebra

open scoped BigOperators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {Q : QuadraticForm R M} {n : ℕ}

private abbrev splitVolumeList (b : Module.Basis (Fin n × Fin 2) R M) : List M :=
  List.ofFn (b ∘ (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2)).symm)

private theorem even_length_splitVolumeList (b : Module.Basis (Fin n × Fin 2) R M) :
    Even (splitVolumeList b).length := by
  simpa only [List.length_ofFn] using (even_two : Even 2).mul_left n

private theorem pairwise_isOrtho_splitVolumeList {b : Module.Basis (Fin n × Fin 2) R M}
    (hb : Pairwise fun i j => Q.IsOrtho (b i) (b j)) :
    (splitVolumeList b).Pairwise Q.IsOrtho :=
  List.pairwise_ofFn.mpr fun _ _ hij => hb (finProdFinEquiv.symm.injective.ne hij.ne)

variable [Invertible (2 : R)]

/-- The half-sum of `1` and the Clifford product of the interleaved basis vectors. -/
def _root_.QuadraticForm.halfOneAddBasisVolume (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n × Fin 2) R M) : even Q :=
  TauCeti.halfOneAdd R (Q.evenVectorProduct (splitVolumeList b) (even_length_splitVolumeList b))

/-- In the full Clifford algebra, `Q.halfOneAddBasisVolume b` is the average of `1` and the
interleaved Clifford product. -/
@[simp]
theorem _root_.QuadraticForm.coe_halfOneAddBasisVolume {b : Module.Basis (Fin n × Fin 2) R M} :
    (Q.halfOneAddBasisVolume b : CliffordAlgebra Q) =
      (⅟ (2 : R)) • (1 + (List.ofFn
        (ι Q ∘ b ∘ (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2)).symm)).prod) := by
  rw [QuadraticForm.halfOneAddBasisVolume, TauCeti.halfOneAdd_def]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_add, Subalgebra.coe_one,
    QuadraticForm.coe_evenVectorProduct, splitVolumeList, List.map_ofFn]

/-- The half-sum `Q.halfOneAddBasisVolume b` lies in the centre of `even Q` for a
pairwise `Q`-orthogonal basis `b`, without any normalization of the quadratic values. -/
theorem _root_.QuadraticForm.halfOneAddBasisVolume_mem_center_even
    {b : Module.Basis (Fin n × Fin 2) R M}
    (hb : Pairwise fun i j => Q.IsOrtho (b i) (b j)) :
    Q.halfOneAddBasisVolume b ∈ Subalgebra.center R (even Q) := by
  have hspan : Submodule.span R {v | v ∈ splitVolumeList b} = ⊤ := by
    have hset : {v | v ∈ splitVolumeList b} = Set.range b := by
      have hsurj := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2)).symm.surjective
      rw [← hsurj.range_comp b]
      ext v
      exact List.mem_ofFn' _ _
    rw [hset, b.span_eq]
  have hω := prod_map_ι_mem_center_even_of_even_length
    (pairwise_isOrtho_splitVolumeList hb) (even_length_splitVolumeList b) hspan
  rw [QuadraticForm.halfOneAddBasisVolume, TauCeti.halfOneAdd_def]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) hω) _

/-- For a pairwise `Q`-orthogonal basis whose paired quadratic values have product `(-1)^n`,
`Q.halfOneAddBasisVolume b` is idempotent. -/
theorem _root_.QuadraticForm.isIdempotentElem_halfOneAddBasisVolume
    {b : Module.Basis (Fin n × Fin 2) R M}
    (hb : Pairwise fun i j => Q.IsOrtho (b i) (b j))
    (hQ : ∏ i : Fin n, (Q (b (i, 0)) * Q (b (i, 1))) = (-1 : R) ^ n) :
    IsIdempotentElem (Q.halfOneAddBasisVolume b) := by
  have hval : ((splitVolumeList b).map Q).prod = (-1 : R) ^ n := by
    rw [splitVolumeList, List.map_ofFn, List.prod_ofFn]
    calc
      _ = ∏ p : Fin n × Fin 2, Q (b p) :=
        Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
      _ = _ := by
        rw [← Finset.univ_product_univ, Finset.prod_product]
        simpa only [Fin.prod_univ_two] using hQ
  have hsign :
      (-1 : R) ^ (splitVolumeList b).length.choose 2 * ((splitVolumeList b).map Q).prod = 1 := by
    rw [hval, List.length_ofFn, Nat.neg_one_pow_choose_two]
    have hn : n * 2 / 2 = n := by omega
    simp [hn, ← mul_pow]
  let ω := Q.evenVectorProduct (splitVolumeList b) (even_length_splitVolumeList b)
  have hω : ω * ω = 1 := by
    apply Subtype.ext
    simpa only [ω, QuadraticForm.coe_evenVectorProduct, Subalgebra.coe_mul, Subalgebra.coe_one,
      hsign, map_one] using prod_map_ι_sq_scalar (pairwise_isOrtho_splitVolumeList hb)
  exact TauCeti.isIdempotentElem_halfOneAdd R hω

end CliffordAlgebra

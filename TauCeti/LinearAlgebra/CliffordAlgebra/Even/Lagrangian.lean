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
# The split Lagrangian projector

In an ordered hyperbolic basis with pairs `eᵢ, fᵢ` and `Q (eᵢ + fᵢ) = 1`, the Lagrangian is
spanned by the `eᵢ`. The interleaved diagonal basis consists of `eᵢ + fᵢ, eᵢ - fᵢ`. Its Clifford
volume is the product of the involutions `ι Q fᵢ * ι Q eᵢ - ι Q eᵢ * ι Q fᵢ`. Thus averaging
this volume with `1` implements the parity addition formula, with the plane convention
`e(W) = ι Q f * ι Q e` from SGA 7 II, XII, 1.12.

`QuadraticForm.lagrangianIdempotent_mem_center_even` uses the even-volume centrality theorem,
and `QuadraticForm.isIdempotentElem_lagrangianIdempotent` uses the volume square formula.
-/

public section

noncomputable section

namespace CliffordAlgebra

open scoped BigOperators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {Q : QuadraticForm R M} {n : ℕ}

private abbrev splitVolumeList (b : Module.Basis (Fin n × Fin 2) R M) : List M :=
  List.ofFn (b ∘ (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2)).symm)

private def splitVolume (Q : QuadraticForm R M) (b : Module.Basis (Fin n × Fin 2) R M) : even Q :=
  have hlen : Even (splitVolumeList b).length := by
    simpa only [List.length_ofFn] using (even_two : Even 2).mul_left n
  ⟨((splitVolumeList b).map (ι Q)).prod, prod_map_ι_mem_even_of_even_length hlen⟩

@[simp]
private theorem splitVolume_coe (b : Module.Basis (Fin n × Fin 2) R M) :
    (splitVolume Q b : CliffordAlgebra Q) = ((splitVolumeList b).map (ι Q)).prod := rfl

variable [Invertible (2 : R)]

/-- The half-sum of `1` and the interleaved Clifford volume. For an orthogonal basis with
quadratic values `1, -1` in each pair, it is idempotent by
`QuadraticForm.isIdempotentElem_lagrangianIdempotent`. -/
def _root_.QuadraticForm.lagrangianIdempotent (Q : QuadraticForm R M)
    (b : Module.Basis (Fin n × Fin 2) R M) : even Q :=
  TauCeti.halfOneAdd R (splitVolume Q b)

/-- In the full Clifford algebra, `Q.lagrangianIdempotent b` is the average of `1` and the
interleaved Clifford product. -/
@[simp]
theorem _root_.QuadraticForm.lagrangianIdempotent_coe {b : Module.Basis (Fin n × Fin 2) R M} :
    (Q.lagrangianIdempotent b : CliffordAlgebra Q) =
      (⅟ (2 : R)) • (1 + (List.ofFn
        (ι Q ∘ b ∘ (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2)).symm)).prod) := by
  rw [QuadraticForm.lagrangianIdempotent, TauCeti.halfOneAdd_def]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_add, Subalgebra.coe_one,
    splitVolume_coe, splitVolumeList, List.map_ofFn]

/-- The projector `Q.lagrangianIdempotent b` lies in the centre of `even Q` for an orthogonal
adapted basis `b`. Centrality alone does not require the normalization of the quadratic values. -/
theorem _root_.QuadraticForm.lagrangianIdempotent_mem_center_even
    {b : Module.Basis (Fin n × Fin 2) R M}
    (hb : Pairwise fun i j => Q.IsOrtho (b i) (b j)) :
    Q.lagrangianIdempotent b ∈ Subalgebra.center R (even Q) := by
  have hspan : Submodule.span R {v | v ∈ splitVolumeList b} = ⊤ := by
    have hset : {v | v ∈ splitVolumeList b} = Set.range b := by
      have hsurj := (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2)).symm.surjective
      rw [← hsurj.range_comp b]
      ext v
      exact List.mem_ofFn' _ _
    rw [hset, b.span_eq]
  have hpair : (splitVolumeList b).Pairwise Q.IsOrtho :=
    List.pairwise_ofFn.mpr fun _ _ hij => hb (finProdFinEquiv.symm.injective.ne hij.ne)
  have hlen : Even (splitVolumeList b).length := by
    simpa only [List.length_ofFn] using (even_two : Even 2).mul_left n
  have hω : splitVolume Q b ∈ Subalgebra.center R (even Q) :=
    prod_map_ι_mem_center_even_of_even_length hpair hlen hspan
  rw [QuadraticForm.lagrangianIdempotent, TauCeti.halfOneAdd_def]
  exact Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) hω) _

/-- For an orthogonal basis with quadratic values `1, -1` in each pair,
`Q.lagrangianIdempotent b` is idempotent. -/
theorem _root_.QuadraticForm.isIdempotentElem_lagrangianIdempotent
    {b : Module.Basis (Fin n × Fin 2) R M}
    (hb : Pairwise fun i j => Q.IsOrtho (b i) (b j))
    (hQ : ∀ i j, Q (b (i, j)) = if j = 0 then 1 else -1) :
    IsIdempotentElem (Q.lagrangianIdempotent b) := by
  have hpair : (splitVolumeList b).Pairwise Q.IsOrtho :=
    List.pairwise_ofFn.mpr fun _ _ hij => hb (finProdFinEquiv.symm.injective.ne hij.ne)
  have hval : ((splitVolumeList b).map Q).prod = (-1 : R) ^ n := by
    rw [splitVolumeList, List.map_ofFn, List.prod_ofFn]
    calc
      _ = ∏ p : Fin n × Fin 2, Q (b p) :=
        Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
      _ = _ := by
        rw [← Finset.univ_product_univ, Finset.prod_product]
        simp only [Fin.prod_univ_two, hQ, ↓reduceIte, one_ne_zero, one_mul,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsign :
      (-1 : R) ^ (splitVolumeList b).length.choose 2 * ((splitVolumeList b).map Q).prod = 1 := by
    -- The reordering sign and the product of the quadratic values each contribute `(-1)^n`.
    rw [hval, List.length_ofFn, Nat.neg_one_pow_choose_two, Nat.mul_div_cancel _ (by decide),
      ← pow_add, ← two_mul]
    exact ((even_two : Even 2).mul_right n).neg_one_pow
  have hω : splitVolume Q b * splitVolume Q b = 1 := by
    apply Subtype.ext
    simpa only [splitVolume_coe, Subalgebra.coe_mul, Subalgebra.coe_one, hsign, map_one]
      using prod_map_ι_sq_scalar hpair
  exact TauCeti.isIdempotentElem_halfOneAdd R hω

end CliffordAlgebra

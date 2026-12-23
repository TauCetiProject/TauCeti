/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocalLift
import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
import TauCeti.AlgebraicGeometry.SpecialFiber.Flat
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.LinearAlgebra.Matrix.WeightSupport.CyclicLift
import TauCeti.RingTheory.Grassmannian.Chart.Columns
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.Topology.Sober

/-!
# The incidence scheme of a standard lattice chain is universally generalizing

Let `O` be a commutative ring, `π ∈ O`, and let `a : Fin r → Fin h` be strictly increasing. For a
quotient rank `q`, the incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π q a`
classifies the families `F_i ⊆ A^h`, `i ∈ ℤ/r`, of kernels of quotients of rank `q` that are
compatible with the transitions of the standard periodic lattice chain `a`. This file proves that
all its base changes are generalizing over the base, for every `q`, `O` and `π`. Consequently, over
a domain every point is a specialization of a point of the generic fibre. Over a discrete
valuation ring this is the topological half of the flatness of the local model of `GL_h`: a locally
Noetherian scheme with reduced special fibre is flat when its generic fibre is dense. So the scheme
is flat over a discrete valuation ring if its special fibre is reduced; this file does not prove
that it is.

## The proof

A point of the scheme over a field `k` is given by surjections `U_i : k^h → k^q`, and compatibility
with the `i`th transition says that `U_i D_i = C_i U_{i+1}` for a square matrix `C_i`, where `D_i`
is the diagonal matrix of the transition, with entries `1` and `π`. As the `D_i` multiply to `π` and
the `U_i` are surjective, each composite of the `C_i` once around the cycle is multiplication by
`π`. So the `C_i` are the blocks of a cyclic matrix of degree one over `ℤ/r` whose `r`th power is
`π`, and by `Matrix.exists_isLocalRing_map_eq_of_pow_eq_smul_one` they lift to matrices `C_i'` with
the same property over a local domain `R`, with any prescribed kernel in the base below the given
point.

It remains to lift the `U_i`. Let `s(j)` be the unique step that rescales the basis vector `e_j`.
Away from `s(j)` the transitions fix `e_j`, so the equations determine the `j`th columns of all the
`U_i` from that of `U_{s(j)}`: it is `C_i C_{i+1} ⋯ C_{s(j)-1}` applied to the latter. Any lift of
this one column therefore extends to a solution over `R`, where the equation at the step `s(j)`
holds because the composite of the `C_i'` around the cycle is `π`. The lifted matrices are
surjective since `R` is local.

The argument does not use the decomposition of the special fibre into Schubert varieties.

## Main results

* `TauCeti.AlgebraicGeometry.universally_generalizingMap_standardChainScheme_hom`: every base change
  of the incidence scheme is generalizing.
* `TauCeti.AlgebraicGeometry.dense_preimage_genericPoint_standardChainScheme`: its generic fibre
  over a domain is dense.
* `TauCeti.AlgebraicGeometry.flat_standardChainScheme_hom_of_isReduced_specialFiber`: it is flat
  over a discrete valuation ring if its special fibre is reduced.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4, for the incidence scheme, its flatness, and the reduction of flatness to
  reducedness of the special fibre and lifting of its generic points.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Matrix
open Module.Grassmannian (ofColumns columnMap)

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ}

/-! ### Cyclic families of matrices as one graded matrix -/

section Cyclic

/-- The degree on the coordinates of `⨁ i, A^q`: the `i`th summand has degree `-i`, so that a
transition from the `(i + 1)`st to the `i`th summand has degree one. -/
private def chainDegree (r q : ℕ) (p : Fin r × Fin q) : ZMod r := -((p.1 : ℕ) : ZMod r)

private theorem card_chainDegree_fiber [NeZero r] (i : ZMod r) :
    Fintype.card {p : Fin r × Fin q // chainDegree r q p = i} = q := by
  have h1 : Fintype.card {s : Fin r // -((s : ℕ) : ZMod r) = i} = 1 := by
    rw [Fintype.card_congr (((ZMod.finEquiv r).toEquiv.trans (.neg _)).subtypeEquiv
      (q := (· = i)) fun s ↦ by simp [ZMod.finEquiv_apply]), Fintype.card_subtype_eq]
  exact (Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun s : Fin r ↦ -((s : ℕ) : ZMod r) = i))).trans
      (by rw [Fintype.card_prod, h1, one_mul, Fintype.card_fin])

variable {A : Type*} [CommRing A]

/-- For a matrix `T` of degree one, the `i`th component of `T v` is the product of the block of `T`
from the `(i + 1)`st to the `i`th summand with the `(i + 1)`st component of `v`. -/
private theorem mulVec_apply_of_mem {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (chainDegree r q) 1) (v : Fin r × Fin q → A) (i : Fin r)
    (x : Fin q) : (T *ᵥ v) (i, x) =
      ((of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ fun y ↦ v (finRotate r i, y)) x := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (finRotate r i)]
  · simp only [mulVec, dotProduct, of_apply]
  · refine fun j _ hj ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [mem_weightSubmodule.1 hT _ _ fun hd ↦ hj (ZMod.natCast_fin_val_injective ?_), zero_mul]
    simp only [chainDegree] at hd
    simp only [ZMod.natCast_finRotate]
    linear_combination hd
  · simp

/-- The matrix of degree one with the blocks `C i` from the `(i + 1)`st to the `i`th summand. -/
private def cyclicMatrix (C : Fin r → Matrix (Fin q) (Fin q) A) :
    Matrix (Fin r × Fin q) (Fin r × Fin q) A :=
  of fun p p' ↦ if p'.1 = finRotate r p.1 then C p.1 p.2 p'.2 else 0

private theorem cyclicMatrix_mem (C : Fin r → Matrix (Fin q) (Fin q) A) :
    cyclicMatrix C ∈ weightSubmodule A (chainDegree r q) 1 :=
  mem_weightSubmodule.2 fun p p' hpp ↦ by
    refine ite_eq_right fun hp ↦ hpp ?_
    rw [chainDegree, chainDegree, hp, ZMod.natCast_finRotate]
    ring

private theorem cyclicMatrix_pow_mem (C : Fin r → Matrix (Fin q) (Fin q) A) (n : ℕ) :
    cyclicMatrix C ^ n ∈ weightSubmodule A (chainDegree r q) n := by
  simpa using SetLike.pow_mem_graded n (cyclicMatrix_mem C)

private theorem cyclicMatrix_mulVec_apply (C : Fin r → Matrix (Fin q) (Fin q) A)
    (v : Fin r × Fin q → A) (i : Fin r) (x : Fin q) :
    (cyclicMatrix C *ᵥ v) (i, x) = (C i *ᵥ fun y ↦ v (finRotate r i, y)) x := by
  rw [mulVec_apply_of_mem (cyclicMatrix_mem C)]
  congr 2
  ext x y
  exact ite_eq_left rfl

end Cyclic

/-! ### Columns satisfying the equations of the chain -/

section Column

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (π : O) {a : Fin r → Fin h}
  {s : Fin h → Fin r}

/-- The columns obtained from a matrix `T` of degree one and vectors `y k`: the `k`th column at the
index `i` is the `i`th component of `T ^ n (y k)`, where `n` is the number of steps from `i` to the
index `s k` of the transition that rescales the basis vector `k`. -/
private noncomputable def chainColumn (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A)
    (s : Fin h → Fin r) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) (x : Fin q) : A :=
  (T ^ (Grid.cIco i (s k)).card *ᵥ y k) (i, x)

/-- If `T ^ r = π`, the columns obtained from `T` satisfy the equations of the chain. -/
private theorem smul_chainColumn (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (chainDegree r q) 1) (hTr : T ^ r = algebraMap O A π • 1)
    (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) :
    algebraMap O A (standardChainDiag π a i k) • chainColumn T s y i k =
      (of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ chainColumn T s y (finRotate r i) k := by
  ext x
  refine Eq.trans ?_ (mulVec_apply_of_mem hT _ i x)
  rw [mulVec_mulVec, ← pow_succ', Pi.smul_apply, chainColumn]
  by_cases hik : i = s k
  · rw [standardChainDiag_of_mem π ((hs i k).2 hik), ← hik, Grid.cIco_self, Finset.card_empty,
      Grid.cIco_finRotate_self, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.sub_add_cancel i.pos, hTr, smul_mulVec, one_mulVec, pow_zero,
      one_mulVec, Pi.smul_apply]
  · rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul,
      Grid.cIco_eq_insert_cIco_finRotate hik, Finset.card_insert_of_notMem (by simp)]

variable {U : Fin r → Fin h → Fin q → A} {C : Fin r → Matrix (Fin q) (Fin q) A}

/-- Columns that satisfy the equations of the chain with the matrices `C` are obtained from the
matrix with blocks `C`. -/
private theorem chainColumn_cyclicMatrix (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) :
    chainColumn (cyclicMatrix C) s (fun k p ↦ U p.1 k p.2) i k = U i k := by
  induction hn : (Grid.cIco i (s k)).card generalizing i with
  | zero =>
    ext x
    rw [chainColumn, hn, pow_zero, one_mulVec]
  | succ n ih =>
    have hik : i ≠ s k := by rintro rfl; simp at hn
    have hn' := hn
    rw [Grid.cIco_eq_insert_cIco_finRotate hik, Finset.card_insert_of_notMem (by simp)] at hn'
    have hi := ih _ (Nat.succ_injective hn')
    have h1 := hU i k
    rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul, ← hi] at h1
    ext x
    rw [chainColumn, hn, pow_succ', ← mulVec_mulVec, cyclicMatrix_mulVec_apply, h1,
      ← Nat.succ_injective hn']
    -- both sides are now `C i` applied to the column at `finRotate r i`, by definition
    rfl

/-- The composite of the matrices `C i` once around the chain, from the index `i` to itself,
multiplies the `k`th column at `i` by `π`. -/
private theorem cyclicMatrix_pow_mulVec (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) (x : Fin q) :
    (cyclicMatrix C ^ r *ᵥ cyclicMatrix C ^ (Grid.cIco i (s k)).card *ᵥ fun p ↦ U p.1 k p.2)
      (i, x) = algebraMap O A π * U i k x := by
  have key := chainColumn_cyclicMatrix π hs hU
  -- once around the chain from the index `s k` to itself
  have h1 (x : Fin q) : (cyclicMatrix C ^ r *ᵥ fun p ↦ U p.1 k p.2) (s k, x) =
      algebraMap O A π * U (s k) k x := by
    have h2 := congr_fun (hU (s k) k) x
    rw [standardChainDiag_of_mem π ((hs _ _).2 rfl), ← key (finRotate r _)] at h2
    have h3 : cyclicMatrix C ^ r =
        cyclicMatrix C * cyclicMatrix C ^ (Grid.cIco (finRotate r (s k)) (s k)).card := by
      rw [← pow_succ', Grid.cIco_finRotate_self, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel (s k).pos]
    rw [h3, ← mulVec_mulVec]
    exact (cyclicMatrix_mulVec_apply C _ _ _).trans h2.symm
  rw [mulVec_mulVec, ← pow_add, add_comm, pow_add, ← mulVec_mulVec, ← key i k, chainColumn,
    ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul]
  refine mulVec_congr_of_mem_weightSubmodule (cyclicMatrix_pow_mem C _) fun ⟨j, z⟩ hj ↦ ?_
  obtain rfl : j = s k := ZMod.natCast_fin_val_injective <| by
    simp only [chainDegree] at hj
    beta_reduce
    rw [← Grid.natCast_add_card_cIco i (s k), ← hj]
    ring
  exact h1 z

/-- If columns that satisfy the equations of the chain with the matrices `C` span at every index,
then the composite of the `C i` around the chain is multiplication by `π`. -/
private theorem cyclicMatrix_pow (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (hspan : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) :
    cyclicMatrix C ^ r = algebraMap O A π • 1 := by
  refine ext_of_mulVec_single fun p ↦ funext fun ⟨i, x⟩ ↦ ?_
  generalize (Pi.single p 1 : Fin r × Fin q → A) = v
  -- the `i`th component of `v` is a combination of the columns at `i`
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
    (hspan i ▸ Submodule.mem_top : (fun x ↦ v (i, x)) ∈ Submodule.span A (Set.range (U i)))
  let w := ∑ k, c k • cyclicMatrix C ^ (Grid.cIco i (s k)).card *ᵥ fun p ↦ U p.1 k p.2
  have hv (z : Fin q) : v (i, z) = w (i, z) := by
    have hw : w (i, z) = ∑ k, (c k • cyclicMatrix C ^ (Grid.cIco i (s k)).card *ᵥ
        fun p ↦ U p.1 k p.2) (i, z) := Finset.sum_apply _ _ _
    rw [← congr_fun hc z, hw, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦
      congrArg (c k * ·) (congr_fun (chainColumn_cyclicMatrix π hs hU i k) z).symm
  have hvw : (cyclicMatrix C ^ r *ᵥ v) (i, x) = (cyclicMatrix C ^ r *ᵥ w) (i, x) := by
    refine mulVec_congr_of_mem_weightSubmodule (cyclicMatrix_pow_mem C r) fun ⟨j, z⟩ hj ↦ ?_
    obtain rfl : i = j := ZMod.natCast_fin_val_injective <| by
      rw [ZMod.natCast_self, sub_eq_zero, chainDegree, chainDegree, neg_inj] at hj
      exact hj
    exact hv z
  rw [hvw, smul_mulVec, one_mulVec, Pi.smul_apply, ← congr_fun hc x, mulVec_sum]
  simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, cyclicMatrix_pow_mulVec π hs hU,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _

end Column

/-! ### Lifting points over fields -/

section Lift

variable {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin h}

/-- **Lifting columns.** Columns over a field `k` that satisfy the equations of the chain lift to
columns over a local domain with the prescribed kernel `𝔮`. -/
private theorem exists_lift_columns (ha : StrictMono a) {A k : Type u} [CommRing A] [Field k]
    [Algebra O A] [Algebra A k] {𝔮 : Ideal A} [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k))
    {U : Fin r → Fin h → Fin q → k} (hU : ∀ i, Submodule.span k (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) k, ∀ j,
      algebraMap A k (algebraMap O A (standardChainDiag π a i j)) • U i j =
        C *ᵥ U (finRotate r i) j) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (f : R →ₐ[A] k) (V : Fin r → Fin h → Fin q → R), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧ (∀ i j x, f (V i j x) = U i j x) ∧
      ∀ i, ∃ C : Matrix (Fin q) (Fin q) R, ∀ j,
        algebraMap A R (algebraMap O A (standardChainDiag π a i j)) • V i j =
          C *ᵥ V (finRotate r i) j := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- for the empty chain there are no equations, and any local domain with the given kernel works
    obtain ⟨R, _, _, _, _, f, -, hf, hker, -⟩ :=
      exists_isLocalRing_map_eq_of_pow_eq_smul_one (π := (0 : A)) h𝔮 (r := 1) (J := PEmpty.{1})
        (d := nofun) (q := 0) (fun _ ↦ Fintype.card_eq_zero) (T := 0) (zero_mem _)
        (Subsingleton.elim _ _)
    exact ⟨R, _, inferInstance, inferInstance, _, f, nofun, hf, hker, nofun, nofun⟩
  have : NeZero r := ⟨hr.ne'⟩
  let : Algebra O k := ((algebraMap A k).comp (algebraMap O A)).toAlgebra
  choose s hs using existsUnique_mem_standardChainStep ha
  have hs' (i k) : k ∈ standardChainStep a i ↔ i = s k :=
    ⟨(hs k).2 i, fun h ↦ h ▸ (hs k).1⟩
  choose C hC using hc
  obtain ⟨R, _, _, _, _, f, T, hf, hker, hT, hTr, hfT⟩ :=
    exists_isLocalRing_map_eq_of_pow_eq_smul_one (π := algebraMap O A π) h𝔮
      card_chainDegree_fiber (cyclicMatrix_mem C) (cyclicMatrix_pow π hs' hC hU)
  let : Algebra O R := ((algebraMap A R).comp (algebraMap O A)).toAlgebra
  -- lift the columns at the steps that rescale them, and transport them by the powers of `T`
  let y (j : Fin h) (p : Fin r × Fin q) : R := Function.surjInv hf (U p.1 j p.2)
  refine ⟨R, _, inferInstance, inferInstance, _, f, chainColumn T s y, hf, hker, fun i j x ↦ ?_,
    fun i ↦ ⟨_, smul_chainColumn π hs' hT hTr y i⟩⟩
  rw [← chainColumn_cyclicMatrix π hs' hC i j, chainColumn, chainColumn, ← hfT]
  have hy : f ∘ y j = fun p ↦ U p.1 j p.2 := funext fun p ↦ Function.surjInv_eq hf _
  rw [← hy]
  refine ((f : R →+* k).map_mulVec _ _ _).trans ?_
  rw [← RingHom.mapMatrix_apply, map_pow]
  rfl

end Lift

/-! ### Families of points given by columns -/

section ColumnFamily

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] (π : O) {a : Fin r → Fin h}

/-- The `i`th transition carries the point with columns `V` into the point with columns `U` exactly
when the rescaled columns `U` are the images of the columns `V` under a square matrix. -/
private theorem map_transition_ofColumns_le_iff (i : Fin r) {U V : Fin h → Fin q → A}
    (hU : Submodule.span A (Set.range U) = ⊤) (hV : Submodule.span A (Set.range V) = ⊤) :
    (ofColumns O V hV).toSubmodule.map ((standardChainTransition O π a i).baseChange A) ≤
        (ofColumns O U hU).toSubmodule ↔
      ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
        algebraMap O A (standardChainDiag π a i k) • U k = C *ᵥ V k := by
  have (k : Fin h) : standardChainTransition O π a i (Pi.single k 1) =
      standardChainDiag π a i k • Pi.single k 1 := by
    ext l
    rcases eq_or_ne l k with rfl | hl <;> simp [*]
  simp_rw [Module.Grassmannian.map_toSubmodule_ofColumns_le_iff, LinearMap.baseChange_tmul, this,
    TensorProduct.tmul_smul, ← algebraMap_smul A (standardChainDiag π a i _), map_smul,
    Module.Grassmannian.columnMap_tmul_single, one_smul]

/-- The point of the incidence scheme given by columns satisfying the equations of the chain. -/
private noncomputable def columnFamily (U : Fin r → Fin h → Fin q → A)
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
      algebraMap O A (standardChainDiag π a i k) • U i k = C *ᵥ U (finRotate r i) k) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π q a :=
  transitionSchemeHomEquiv.symm ⟨fun i ↦ ofColumns O (U i) (hU i), fun i ↦
    (map_transition_ofColumns_le_iff π i _ _).2 (hc i)⟩

/-- Over a local ring, every point of the incidence scheme is given by columns. -/
private theorem exists_columnFamily_eq [IsLocalRing A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶
      standardChainScheme O π q a) : ∃ U hU hc, columnFamily π (a := a) U hU hc = g := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := transitionSchemeHomEquiv.symm.surjective g
  choose U hU hUN using fun i ↦ Module.Grassmannian.exists_ofColumns_eq (N i)
  obtain rfl : (fun i ↦ ofColumns O (U i) (hU i)) = N := funext hUN
  exact ⟨U, hU, fun i ↦ (map_transition_ofColumns_le_iff π i _ _).1 (hN i), rfl⟩

/-- Base change of a point given by columns applies the ring map to the entries. -/
private theorem specMap_comp_columnFamily {B : Type u} [CommRing B] [Algebra O B] (f : A →ₐ[O] B)
    {U : Fin r → Fin h → Fin q → A} {hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤} {hc}
    {V : Fin r → Fin h → Fin q → B} {hV : ∀ i, Submodule.span B (Set.range (V i)) = ⊤} {hc'}
    (hf : ∀ i k x, f (U i k x) = V i k x) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ (columnFamily π (a := a) U hU hc).left =
      (columnFamily π V hV hc').left := by
  refine transitionScheme_hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, Over.w, Over.w]
    simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap]
  · rw [Category.assoc, columnFamily, columnFamily, transitionSchemeHomEquiv_symm_apply_π,
      transitionSchemeHomEquiv_symm_apply_π]
    exact (Module.Grassmannian.toSchemeHom_map f _).symm.trans congr(Module.Grassmannian.toSchemeHom
      $(Module.Grassmannian.map_ofColumns f (hU i) (hV i) (hf i)))

end ColumnFamily

/-! ### The incidence scheme is universally generalizing -/

section Main

variable {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin h}

/-- Every point of the incidence scheme over a field `k` lifts to a point over a domain. For a ring
`A` over `O` that maps to `k` and a prime `𝔮` of `A` below the kernel of this map, the domain can be
chosen to be an `A`-algebra with kernel `𝔮`. -/
private theorem exists_lift (ha : StrictMono a) {A : CommRingCat.{u}} {k : Type u} [Field k]
    (α : .of O ⟶ A) (κ : A ⟶ .of k) {𝔮 : Ideal A} [𝔮.IsPrime] (h𝔮 : 𝔮 ≤ RingHom.ker κ.hom)
    (g : Spec (.of k) ⟶ (standardChainScheme O π q a).left)
    (hg : g ≫ (standardChainScheme O π q a).hom = Spec.map κ ≫ Spec.map α) :
    ∃ (R : CommRingCat.{u}) (_ : IsDomain R) (φ : A ⟶ R) (ψ : R ⟶ .of k)
      (p : Spec R ⟶ (standardChainScheme O π q a).left), RingHom.ker φ.hom = 𝔮 ∧ φ ≫ ψ = κ ∧
        Spec.map ψ ≫ p = g ∧
        p ≫ (standardChainScheme O π q a).hom = Spec.map φ ≫ Spec.map α := by
  let : Algebra O A := α.hom.toAlgebra
  let : Algebra A k := κ.hom.toAlgebra
  let : Algebra O k := (κ.hom.comp α.hom).toAlgebra
  obtain ⟨U, hU, hc, hUg⟩ := exists_columnFamily_eq π (A := k)
    (Over.homMk (V := standardChainScheme O π q a) g (by
      simp only [hg, Over.mk_hom, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
        CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]))
  obtain ⟨R, _, _, _, _, f, V, hf, hker, hfV, hV⟩ := exists_lift_columns π ha h𝔮 hU hc
  let : Algebra O R := ((algebraMap A R).comp α.hom).toAlgebra
  have : IsLocalHom (f : R →+* k) := .of_surjective _ hf
  have hspan (i : Fin r) : Submodule.span R (Set.range (V i)) = ⊤ :=
    IsLocalHom.span_range_eq_top_of_span_range_comp_eq_top (f : R →+* k) hf <| by
      rw [← hU i]
      congr 2
      ext j x
      exact hfV i j x
  let f' : R →ₐ[O] k := { (f : R →+* k) with commutes' := fun x ↦ f.commutes (α.hom x) }
  refine ⟨.of R, inferInstance, CommRingCat.ofHom (algebraMap A R), CommRingCat.ofHom f,
    (columnFamily π V hspan hV).left, hker, CommRingCat.hom_ext f.comp_algebraMap, ?_, ?_⟩
  · exact (specMap_comp_columnFamily π f' hfV).trans congr(($hUg).left)
  · exact (Over.w _).trans (Spec.map_comp α (CommRingCat.ofHom (algebraMap A R)))

/-- **The incidence scheme is universally generalizing.** For a strictly increasing lattice chain
and every quotient rank, all base changes of the incidence scheme are generalizing over the base,
as they would be if it were flat. There is no hypothesis on `O` or `π`.

The chain has to be strictly increasing. For `h = 2`, `q = 1` and the constant family `a` on two
indices, both transitions are multiplication by `π`; over a discrete valuation ring with uniformizer
`π` the generic fibre is then the diagonal `ℙ¹` and the special fibre is `ℙ¹ × ℙ¹`, whose generic
point does not lift. -/
theorem universally_generalizingMap_standardChainScheme_hom (ha : StrictMono a) :
    (topologically GeneralizingMap).universally (standardChainScheme O π q a).hom := by
  intro X Y i₁ i₂ f hf
  refine f.generalizingMap_of_forall_exists_lift fun x 𝔮 _ ↦ ?_
  obtain ⟨α, hα⟩ := Spec.map_surjective (Y.fromSpecStalk (f x) ≫ i₂)
  -- the prime `𝔮` lies in the maximal ideal, which is the kernel of `𝒪_{Y, f x} → κ(x)`
  have h𝔮 : 𝔮 ≤ RingHom.ker (Y.residue (f x) ≫ f.residueFieldMap x).hom := by
    have h1 : RingHom.ker (Y.residue (f x)).hom = IsLocalRing.maximalIdeal _ :=
      IsLocalRing.eq_maximalIdeal
        (RingHom.ker_isMaximal_of_surjective _ (Y.residue_surjective (f x)))
    refine (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)).trans
      (h1.ge.trans fun y hy ↦ ?_)
    rw [RingHom.mem_ker] at hy ⊢
    rw [CommRingCat.hom_comp, RingHom.comp_apply, hy, map_zero]
  have hx : Spec.map (Y.residue (f x) ≫ f.residueFieldMap x) ≫ Y.fromSpecStalk (f x) =
      X.fromSpecResidueField x ≫ f := by
    rw [Spec.map_comp, Category.assoc]
    exact f.SpecMap_residueFieldMap_fromSpecResidueField x
  obtain ⟨R, _, φ, ψ, p, hφ, hψ, hp, hpα⟩ := exists_lift π ha (k := X.residueField x) α _ h𝔮
    (X.fromSpecResidueField x ≫ i₁)
    (by rw [Category.assoc, ← hf.w, hα, reassoc_of% hx])
  rw [hα] at hpα
  refine ⟨R, inferInstance, φ, ψ, hf.lift (Spec.map φ ≫ Y.fromSpecStalk (f x)) p
    (by rw [Category.assoc, hpα]), hφ, hf.hom_ext ?_ ?_, hf.lift_fst _ _ _⟩
  · rw [Category.assoc, hf.lift_fst, ← Spec.map_comp_assoc, hψ, hx]
  · rw [Category.assoc, hf.lift_snd, hp]

/-- The incidence scheme of a strictly increasing lattice chain is generalizing over the base. -/
theorem generalizingMap_standardChainScheme_hom (ha : StrictMono a) :
    GeneralizingMap (standardChainScheme O π q a).hom :=
  universally_generalizingMap_standardChainScheme_hom π ha _ _ _ IsPullback.of_id_snd

/-- **The generic fibre is dense.** Over a domain, every point of the incidence scheme of a strictly
increasing lattice chain is a specialization of a point of the generic fibre. -/
theorem dense_preimage_genericPoint_standardChainScheme [IsDomain O] (ha : StrictMono a) :
    Dense ((standardChainScheme O π q a).hom ⁻¹' {genericPoint (Spec (.of O))}) :=
  (generalizingMap_standardChainScheme_hom π ha).dense_preimage_genericPoint

/-- **Flatness from the special fibre.** Over a discrete valuation ring, the incidence scheme of a
strictly increasing lattice chain is flat if its special fibre is reduced. -/
theorem flat_standardChainScheme_hom_of_isReduced_specialFiber [IsDomain O]
    [IsDiscreteValuationRing O] (ha : StrictMono a)
    [IsReduced (specialFiber O (standardChainScheme O π q a).hom).left] :
    Flat (standardChainScheme O π q a).hom := by
  have : IsLocallyNoetherian (standardChainScheme O π q a).left :=
    LocallyOfFiniteType.isLocallyNoetherian (standardChainScheme O π q a).hom
  refine (Scheme.Hom.flat_iff_dense_setOf_ne_closedPoint _).2
    ((dense_preimage_genericPoint_standardChainScheme π ha).mono fun x hx h ↦
      IsDiscreteValuationRing.not_a_field O ?_)
  rw [Set.mem_preimage, Set.mem_singleton_iff, genericPoint_eq_bot_of_affine, h] at hx
  exact congrArg PrimeSpectrum.asIdeal hx

end Main

end TauCeti.AlgebraicGeometry

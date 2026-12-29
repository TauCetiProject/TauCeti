/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.KnotTheory.Grid.CyclicInterval.Basic
public import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.Block
public import TauCeti.RingTheory.Grassmannian.Columns
import TauCeti.Data.ZMod.Basic
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RingTheory.Grassmannian.Chart.Locus

/-!
# Points of the standard chain incidence scheme given by columns

Let `O` be a commutative ring, `π ∈ O`, `a : Fin r → Fin h`, and let `A` be an `O`-algebra. A point
over `A` of the incidence scheme `TauCeti.AlgebraicGeometry.standardChainScheme O π q a` is a
family of points `F_i` of the Grassmannian of `A^h`, with quotients of rank `q`. If `F_i` is the
kernel of the map `A^h → A^q` with columns `U i k`, `k : Fin h`, then compatibility with the `i`th
transition says that the columns `D_i(k) U i k`, where `D_i` is the diagonal of the transition, are
the images of the columns `U (i + 1) k` under a square matrix. This file constructs the point of the
incidence scheme given by such a family of columns. Over a local ring every point is of this form.

If `a` is strictly increasing, there is an explicit description of the solutions of these equations.
Let `s k` be the unique step that rescales the basis vector `e_k`. The matrices `C_i` with
`D_i(k) U i k = C_i U (i + 1) k` are the blocks of a cyclic matrix `T` of degree one, with
`T ^ r = π` if the columns span, and away from `s k` the equations determine the `k`th columns from
the one at `s k`: the column `U i k` is `C_i C_{i+1} ⋯ C_{s k - 1} (U (s k) k)`. Conversely, any
matrix `T` of degree one with `T ^ r = π` and any vectors `y k` give columns that satisfy the
equations.

In quotient rank one the columns have one entry, and the points are given by rows `U i : Fin h → A`
with `D_i(k) U i k = c_i U (i + 1) k` for scalars `c_i`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardChainColumn T s y`: the columns obtained from a matrix `T` of
  degree one and the vectors `y k`.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns π U hU hc`: the point given by the
  columns `U`.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfRows π U hU hc`: in quotient rank one, the
  point given by the rows `U`.

## Main results

* `TauCeti.AlgebraicGeometry.standardChainDiag_smul_standardChainColumn`,
  `TauCeti.AlgebraicGeometry.standardChainColumn_cyclicBlockMatrix`,
  `TauCeti.AlgebraicGeometry.cyclicBlockMatrix_pow_eq_smul_one_of_span_eq_top`: these columns
  satisfy the equations of the chain if `T ^ r = π`; conversely, columns satisfying the equations
  are of this form, with `T ^ r = π` if they span.
* `TauCeti.AlgebraicGeometry.map_standardChainTransition_ofColumns_le_iff`: compatibility with a
  transition in terms of columns.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns_left_π`: the `i`th projection of the
  point given by the columns `U` is the point of the Grassmannian with columns `U i`.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfColumns_eq_iff`: two families of columns give
  the same point exactly when they differ by invertible matrices.
* `TauCeti.AlgebraicGeometry.exists_standardChainSchemeHomOfColumns_eq`: over a local ring, every
  point is given by columns.
* `TauCeti.AlgebraicGeometry.SpecMap_comp_standardChainSchemeHomOfColumns_left`: base change applies
  the ring map to the columns.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfRows_eq_iff`,
  `TauCeti.AlgebraicGeometry.exists_standardChainSchemeHomOfRows_eq`,
  `TauCeti.AlgebraicGeometry.SpecMap_comp_standardChainSchemeHomOfRows_left`: the same for rows.
* `TauCeti.AlgebraicGeometry.range_standardChainSchemeHomOfRows_left_π_subset_iff`,
  `TauCeti.AlgebraicGeometry.exists_standardChainSchemeHomOfRows_eq_of_range_subset`: in quotient
  rank one, the points lying over given charts of the Grassmannians are those given by rows with
  units, or equivalently with ones, at the corresponding entries.
* `TauCeti.AlgebraicGeometry.standardChainSchemeHomOfRows_left_π_apply_mem_iff`: the same for the
  image of a single point of `Spec A`.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry TensorProduct Matrix
open Module.Grassmannian (chartι ofColumns toSchemeHom)

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ}

/-! ### Columns satisfying the equations of the chain -/

section Column

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] (π : O) {a : Fin r → Fin h}
  {s : Fin h → Fin r}

/-- The columns obtained from a matrix `T` of degree one and vectors `y k`: the `k`th column at the
index `i` is the `i`th component of `T ^ n (y k)`, where `n` is the number of steps from `i` to the
index `s k` of the transition that rescales the basis vector `k`. -/
noncomputable def standardChainColumn (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A)
    (s : Fin h → Fin r) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) (x : Fin q) : A :=
  (T ^ (Grid.cIco i (s k)).card *ᵥ y k) (i, x)

/-- The entries of the columns obtained from `T` and `y`. -/
theorem standardChainColumn_apply (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A)
    (s : Fin h → Fin r) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) (x : Fin q) :
    standardChainColumn T s y i k x = (T ^ (Grid.cIco i (s k)).card *ᵥ y k) (i, x) :=
  (rfl)

/-- The `k`th column at the index `s k` is the component of `y k` at `s k`. -/
@[simp]
theorem standardChainColumn_apply_self (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A)
    (s : Fin h → Fin r) (y : Fin h → Fin r × Fin q → A) (k : Fin h) (x : Fin q) :
    standardChainColumn T s y (s k) k x = y k (s k, x) := by
  simp [standardChainColumn_apply]

/-- Applying a ring homomorphism to the columns obtained from `T` and `y` applies it to `T` and
`y`. -/
theorem comp_standardChainColumn {B : Type*} [CommRing B] (f : A →+* B)
    (T : Matrix (Fin r × Fin q) (Fin r × Fin q) A) (s : Fin h → Fin r)
    (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) :
    f ∘ standardChainColumn T s y i k = standardChainColumn (T.map f) s (fun k ↦ f ∘ y k) i k := by
  ext x
  rw [Function.comp_apply, standardChainColumn, standardChainColumn, f.map_mulVec,
    ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]

/-- The block of `T` from the `(i + 1)`st to the `i`th summand sends the `k`th column at `i + 1` to
the `i`th component of `T ^ (n + 1) (y k)`, where `n` is the number of steps from `i + 1` to
`s k`. -/
theorem mulVec_standardChainColumn {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (cyclicBlockDegree r (Fin q)) 1) (y : Fin h → Fin r × Fin q → A)
    (i : Fin r) (k : Fin h) (x : Fin q) :
    ((of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ standardChainColumn T s y (finRotate r i) k) x =
      (T ^ ((Grid.cIco (finRotate r i) (s k)).card + 1) *ᵥ y k) (i, x) := by
  rw [pow_succ', ← mulVec_mulVec, mulVec_apply_of_mem_weightSubmodule_cyclicBlockDegree hT]
  simp only [standardChainColumn, mulVec, dotProduct]

/-- If `T ^ r = π`, the columns obtained from `T` satisfy the equations of the chain. -/
theorem standardChainDiag_smul_standardChainColumn (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (cyclicBlockDegree r (Fin q)) 1)
    (hTr : T ^ r = algebraMap O A π • 1) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) :
    algebraMap O A (standardChainDiag π a i k) • standardChainColumn T s y i k =
      (of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ
        standardChainColumn T s y (finRotate r i) k := by
  ext x
  rw [mulVec_standardChainColumn hT, Pi.smul_apply, standardChainColumn]
  by_cases hik : i = s k
  · rw [standardChainDiag_of_mem π ((hs i k).2 hik), ← hik, Grid.card_cIco_finRotate_self_add_one,
      hTr, Grid.cIco_self, Finset.card_empty, pow_zero, smul_mulVec, Pi.smul_apply]
  · rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul,
      Grid.card_cIco_finRotate_add_one hik]

variable {U : Fin r → Fin h → Fin q → A} {C : Fin r → Matrix (Fin q) (Fin q) A}

/-- Columns that satisfy the equations of the chain with the matrices `C` are obtained from the
matrix with blocks `C`. -/
theorem standardChainColumn_cyclicBlockMatrix (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) :
    standardChainColumn (cyclicBlockMatrix C) s (fun k p ↦ U p.1 k p.2) i k = U i k := by
  induction i using Fin.finRotate_induction (s k) with
  | self =>
    ext x
    rw [standardChainColumn_apply_self]
  | step i hik ih =>
    have h1 := hU i k
    rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul, ← ih,
      ← cyclicBlockMatrix_block C i] at h1
    ext x
    rw [h1, mulVec_standardChainColumn (cyclicBlockMatrix_mem_weightSubmodule C),
      Grid.card_cIco_finRotate_add_one hik, standardChainColumn]

/-- The composite of the matrices `C i` once around the chain, from the index `i` to itself,
multiplies the `k`th column at `i` by `π`. -/
private theorem cyclicBlockMatrix_pow_mulVec (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) (x : Fin q) :
    (cyclicBlockMatrix C ^ r *ᵥ cyclicBlockMatrix C ^ (Grid.cIco i (s k)).card *ᵥ
      fun p ↦ U p.1 k p.2) (i, x) = algebraMap O A π * U i k x := by
  have key := standardChainColumn_cyclicBlockMatrix π hs hU
  -- once around the chain from the index `s k` to itself
  have h1 (x : Fin q) : (cyclicBlockMatrix C ^ r *ᵥ fun p ↦ U p.1 k p.2) (s k, x) =
      algebraMap O A π * U (s k) k x := by
    have h2 := congr_fun (hU (s k) k) x
    rw [standardChainDiag_of_mem π ((hs _ _).2 rfl), ← key (finRotate r _),
      ← cyclicBlockMatrix_block C (s k),
      mulVec_standardChainColumn (cyclicBlockMatrix_mem_weightSubmodule C),
      Grid.card_cIco_finRotate_self_add_one] at h2
    exact h2.symm
  rw [mulVec_mulVec, pow_mul_comm, ← mulVec_mulVec, ← key i k, standardChainColumn,
    ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul]
  refine mulVec_congr_of_mem_weightSubmodule
    (pow_mem_weightSubmodule_natCast (cyclicBlockMatrix_mem_weightSubmodule C) _) fun ⟨j, z⟩ hj ↦ ?_
  obtain rfl : j = s k := ZMod.natCast_fin_val_injective <| by
    simp only [cyclicBlockDegree_apply] at hj
    beta_reduce
    rw [← Grid.natCast_add_card_cIco i (s k), ← hj]
    ring
  exact h1 z

/-- If columns that satisfy the equations of the chain with the matrices `C` span at every index,
then the composite of the `C i` around the chain is multiplication by `π`. -/
theorem cyclicBlockMatrix_pow_eq_smul_one_of_span_eq_top
    (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (hspan : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) :
    cyclicBlockMatrix C ^ r = algebraMap O A π • 1 := by
  refine ext_of_mulVec_single fun p ↦ funext fun ⟨i, x⟩ ↦ ?_
  generalize (Pi.single p 1 : Fin r × Fin q → A) = v
  -- the `i`th component of `v` is a combination of the columns at `i`
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
    (hspan i ▸ Submodule.mem_top : (fun x ↦ v (i, x)) ∈ Submodule.span A (Set.range (U i)))
  let w := ∑ k, c k • cyclicBlockMatrix C ^ (Grid.cIco i (s k)).card *ᵥ fun p ↦ U p.1 k p.2
  have hv (z : Fin q) : v (i, z) = w (i, z) := by
    have hw : w (i, z) = ∑ k, (c k • cyclicBlockMatrix C ^ (Grid.cIco i (s k)).card *ᵥ
        fun p ↦ U p.1 k p.2) (i, z) := Finset.sum_apply _ _ _
    rw [← congr_fun hc z, hw, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, ← standardChainColumn_cyclicBlockMatrix π hs hU i k,
        standardChainColumn]
  have hvw : (cyclicBlockMatrix C ^ r *ᵥ v) (i, x) = (cyclicBlockMatrix C ^ r *ᵥ w) (i, x) := by
    refine mulVec_congr_of_mem_weightSubmodule
      (pow_mem_weightSubmodule_natCast (cyclicBlockMatrix_mem_weightSubmodule C) r)
      fun ⟨j, z⟩ hj ↦ ?_
    obtain rfl : i = j := ZMod.natCast_fin_val_injective <| by
      simp only [ZMod.natCast_self, sub_eq_zero, cyclicBlockDegree_apply, neg_inj] at hj
      exact hj
    exact hv z
  rw [hvw, smul_mulVec, one_mulVec, Pi.smul_apply, ← congr_fun hc x, mulVec_sum]
  simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, cyclicBlockMatrix_pow_mulVec π hs hU,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _

end Column

/-! ### Points given by columns -/

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] (π : O)
  {a : Fin r → Fin h}

/-- The `i`th transition carries the point with columns `V` into the point with columns `U` exactly
when the rescaled columns `U` are the images of the columns `V` under a square matrix. -/
theorem map_standardChainTransition_ofColumns_le_iff (i : Fin r) {U V : Fin h → Fin q → A}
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

/-- The point of the incidence scheme given by columns `U` satisfying the equations of the chain:
its `i`th member is the kernel of the map with columns `U i`. -/
noncomputable def standardChainSchemeHomOfColumns (U : Fin r → Fin h → Fin q → A)
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) A, ∀ k,
      algebraMap O A (standardChainDiag π a i k) • U i k = C *ᵥ U (finRotate r i) k) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π q a :=
  transitionSchemeHomEquiv.symm ⟨fun i ↦ ofColumns O (U i) (hU i), fun i ↦
    (map_standardChainTransition_ofColumns_le_iff π i _ _).2 (hc i)⟩

/-- The `i`th projection of the point given by the columns `U` classifies the point of the
Grassmannian with columns `U i`. -/
@[reassoc (attr := simp)]
theorem standardChainSchemeHomOfColumns_left_π (U : Fin r → Fin h → Fin q → A)
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) (hc) (i : Fin r) :
    (standardChainSchemeHomOfColumns π (a := a) U hU hc).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ q) (finRotate r) id
          (standardChainTransition O π a) i =
      toSchemeHom (ofColumns O (U i) (hU i)) :=
  transitionSchemeHomEquiv_symm_apply_π _ i

/-- Two families of columns give the same point of the incidence scheme exactly when, at every
index, they differ by an invertible matrix. -/
theorem standardChainSchemeHomOfColumns_eq_iff {U V : Fin r → Fin h → Fin q → A}
    {hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤} {hc}
    {hV : ∀ i, Submodule.span A (Set.range (V i)) = ⊤} {hc'} :
    standardChainSchemeHomOfColumns π (a := a) U hU hc =
        standardChainSchemeHomOfColumns π V hV hc' ↔
      ∀ i, ∃ g : GL (Fin q) A, ∀ k, g.val *ᵥ U i k = V i k := by
  rw [standardChainSchemeHomOfColumns, standardChainSchemeHomOfColumns, Equiv.apply_eq_iff_eq,
    Subtype.mk.injEq, funext_iff]
  exact forall_congr' fun i ↦ Module.Grassmannian.ofColumns_eq_ofColumns_iff

/-- Over a local ring, every point of the incidence scheme is given by columns. -/
theorem exists_standardChainSchemeHomOfColumns_eq [IsLocalRing A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π q a) :
    ∃ U hU hc, standardChainSchemeHomOfColumns π (a := a) U hU hc = g := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := transitionSchemeHomEquiv.symm.surjective g
  choose U hU hUN using fun i ↦ Module.Grassmannian.exists_ofColumns_eq (N i)
  obtain rfl : (fun i ↦ ofColumns O (U i) (hU i)) = N := funext hUN
  exact ⟨U, hU, fun i ↦ (map_standardChainTransition_ofColumns_le_iff π i _ _).1 (hN i), rfl⟩

/-- Base change of a point given by columns applies the ring map to the entries. -/
theorem SpecMap_comp_standardChainSchemeHomOfColumns_left {B : Type u} [CommRing B] [Algebra O B]
    (f : A →ₐ[O] B) {U : Fin r → Fin h → Fin q → A}
    {hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤} {hc} {V : Fin r → Fin h → Fin q → B}
    {hV : ∀ i, Submodule.span B (Set.range (V i)) = ⊤} {hc'}
    (hf : ∀ i k x, f (U i k x) = V i k x) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (standardChainSchemeHomOfColumns π (a := a) U hU hc).left =
      (standardChainSchemeHomOfColumns π V hV hc').left := by
  obtain rfl : (fun i k ↦ f ∘ U i k) = V := funext₂ fun i k ↦ funext (hf i k)
  refine transitionScheme_hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, Over.w, Over.w]
    simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap]
  · rw [Category.assoc, standardChainSchemeHomOfColumns_left_π,
      standardChainSchemeHomOfColumns_left_π, ← Module.Grassmannian.map_ofColumns f _ (hU i),
      Module.Grassmannian.toSchemeHom_map]

/-! ### Quotient rank one -/

section Rows

private theorem exists_eq_mulVec_iff {d : Fin h → O} {U V : Fin h → A} :
    (∃ C : Matrix (Fin 1) (Fin 1) A, ∀ k,
        algebraMap O A (d k) • (fun _ ↦ U k) = C *ᵥ fun _ ↦ V k) ↔
      ∃ c : A, ∀ k, algebraMap O A (d k) * U k = c * V k := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C 0 0, fun k ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨Matrix.of fun _ _ ↦ c, fun k ↦ ?_⟩⟩
  · simpa [Matrix.mulVec_apply_eq_sum] using congr_fun (hC k) 0
  · ext
    simp [Matrix.mulVec_apply_eq_sum, hc]

/-- The point of the incidence scheme in quotient rank one given by rows `U` satisfying the
equations of the chain: its `i`th member is the kernel of the linear form with coefficients
`U i`. -/
noncomputable def standardChainSchemeHomOfRows (U : Fin r → Fin h → A)
    (hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ c : A, ∀ k,
      algebraMap O A (standardChainDiag π a i k) * U i k = c * U (finRotate r i) k) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π 1 a :=
  standardChainSchemeHomOfColumns π (fun i k _ ↦ U i k)
    (fun i ↦ Submodule.span_range_eq_top_iff_of_unique.2 (hU i))
    (fun i ↦ exists_eq_mulVec_iff.2 (hc i))

/-- The `i`th projection of the point given by the rows `U` classifies the kernel of the linear
form with coefficients `U i`. -/
@[reassoc (attr := simp)]
theorem standardChainSchemeHomOfRows_left_π (U : Fin r → Fin h → A)
    (hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤) (hc) (i : Fin r) :
    (standardChainSchemeHomOfRows π (a := a) U hU hc).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
          (standardChainTransition O π a) i =
      toSchemeHom (ofColumns O (fun k _ ↦ U i k)
        (Submodule.span_range_eq_top_iff_of_unique.2 (hU i))) :=
  standardChainSchemeHomOfColumns_left_π π _ _ _ i

/-- Two families of rows give the same point of the incidence scheme exactly when, at every index,
they differ by a unit. -/
theorem standardChainSchemeHomOfRows_eq_iff {U V : Fin r → Fin h → A}
    {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc}
    {hV : ∀ i, Ideal.span (Set.range (V i)) = ⊤} {hc'} :
    standardChainSchemeHomOfRows π (a := a) U hU hc = standardChainSchemeHomOfRows π V hV hc' ↔
      ∀ i, ∃ u : Aˣ, ∀ k, u * U i k = V i k := by
  rw [standardChainSchemeHomOfRows, standardChainSchemeHomOfRows,
    standardChainSchemeHomOfColumns_eq_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨g, hg⟩ ↦ ⟨Matrix.GeneralLinearGroup.det g, fun k ↦ ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u, fun k ↦ ?_⟩⟩
  · simpa [Matrix.mulVec_apply_eq_sum] using congr_fun (hg k) 0
  · ext x
    rw [Subsingleton.elim x 0]
    simp [Matrix.mulVec_apply_eq_sum, hu]

/-- Base change of a point given by rows applies the ring map to the entries. -/
theorem SpecMap_comp_standardChainSchemeHomOfRows_left {B : Type u} [CommRing B] [Algebra O B]
    (f : A →ₐ[O] B) {U : Fin r → Fin h → A} {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc}
    {V : Fin r → Fin h → B} {hV : ∀ i, Ideal.span (Set.range (V i)) = ⊤} {hc'}
    (hf : ∀ i k, f (U i k) = V i k) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (standardChainSchemeHomOfRows π (a := a) U hU hc).left =
      (standardChainSchemeHomOfRows π V hV hc').left :=
  SpecMap_comp_standardChainSchemeHomOfColumns_left π f fun i k _ ↦ hf i k

/-- In quotient rank one, a family of columns is a family of rows. -/
private theorem exists_standardChainSchemeHomOfRows_eq_ofColumns {U : Fin r → Fin h → Fin 1 → A}
    (hU : ∀ i, Submodule.span A (Set.range (U i)) = ⊤) (hc) :
    ∃ hU' hc', standardChainSchemeHomOfRows π (a := a) (fun i k ↦ U i k 0) hU' hc' =
      standardChainSchemeHomOfColumns π U hU hc := by
  obtain ⟨V, rfl⟩ : ∃ V : Fin r → Fin h → A, (fun i k _ ↦ V i k) = U :=
    ⟨fun i k ↦ U i k 0, funext₂ fun i k ↦ funext fun x ↦ by rw [Subsingleton.elim x 0]⟩
  exact ⟨fun i ↦ Submodule.span_range_eq_top_iff_of_unique.1 (hU i),
    fun i ↦ exists_eq_mulVec_iff.1 (hc i), rfl⟩

/-- Over a local ring, every point of the incidence scheme in quotient rank one is given by
rows. -/
theorem exists_standardChainSchemeHomOfRows_eq [IsLocalRing A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π 1 a) :
    ∃ U hU hc, standardChainSchemeHomOfRows π (a := a) U hU hc = g := by
  obtain ⟨U, hU, hc, rfl⟩ := exists_standardChainSchemeHomOfColumns_eq π g
  exact ⟨_, exists_standardChainSchemeHomOfRows_eq_ofColumns π hU hc⟩

/-- The image of a point given by rows `U` lies over the chart of the `i`th Grassmannian at the
basis vector `k` exactly when the entry `U i k` is a unit. -/
theorem range_standardChainSchemeHomOfRows_left_π_subset_iff {U : Fin r → Fin h → A}
    {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc} {i : Fin r} {k : Fin h} :
    Set.range ((standardChainSchemeHomOfRows π (a := a) U hU hc).left ≫
        transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
          (standardChainTransition O π a) i) ⊆
        Set.range (chartι O fun _ : Fin 1 ↦ (Pi.single k 1 : Fin h → O)) ↔ IsUnit (U i k) := by
  rw [standardChainSchemeHomOfRows_left_π,
    Module.Grassmannian.range_toSchemeHom_subset_range_chartι_iff,
    Module.Grassmannian.ofColumns_mem_chart_iff, Matrix.isUnit_iff_isUnit_det]
  simp

/-- For a point given by rows `U` over `A`, the image of `p ∈ Spec A` lies over the chart of the
`i`th Grassmannian at the basis vector `k` exactly when the entry `U i k` does not vanish at
`p`. -/
theorem standardChainSchemeHomOfRows_left_π_apply_mem_iff {U : Fin r → Fin h → A}
    {hU : ∀ i, Ideal.span (Set.range (U i)) = ⊤} {hc} {i : Fin r} {k : Fin h}
    (p : Spec (.of A)) :
    transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a) i
          ((standardChainSchemeHomOfRows π (a := a) U hU hc).left p) ∈
        (chartι O fun _ : Fin 1 ↦ (Pi.single k 1 : Fin h → O)).opensRange ↔
      U i k ∉ p.asIdeal := by
  rw [← Scheme.Hom.comp_apply, standardChainSchemeHomOfRows_left_π]
  have : p.asIdeal.IsPrime := p.isPrime
  let f : A →ₐ[O] p.asIdeal.ResidueField := IsScalarTower.toAlgHom O _ _
  obtain ⟨x, hx⟩ : ∃ x, Spec.map (CommRingCat.ofHom (f : A →+* p.asIdeal.ResidueField)) x = p :=
    (PrimeSpectrum.residueField_comap p).ge rfl
  conv_lhs => rw [← hx]
  rw [← Scheme.Hom.comp_apply, ← Module.Grassmannian.toSchemeHom_map,
    Module.Grassmannian.toSchemeHom_apply_mem_opensRange_chartι_iff,
    Module.Grassmannian.map_ofColumns, Module.Grassmannian.ofColumns_mem_chart_iff,
    Matrix.isUnit_iff_isUnit_det]
  simp [f]

/-- A point of the incidence scheme in quotient rank one whose `i`th projection lands in the chart
at the basis vector `κ i`, for every `i`, is given by rows with `κ i`th entries `1`. -/
theorem exists_standardChainSchemeHomOfRows_eq_of_range_subset (κ : Fin r → Fin h)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O A))) ⟶ standardChainScheme O π 1 a)
    (hg : ∀ i, Set.range (g.left ≫ transitionSchemeπ O (Fin h → O) (fun _ ↦ 1) (finRotate r) id
        (standardChainTransition O π a) i) ⊆
      Set.range (chartι O fun _ : Fin 1 ↦ (Pi.single (κ i) 1 : Fin h → O))) :
    ∃ U hU hc, standardChainSchemeHomOfRows π (a := a) U hU hc = g ∧ ∀ i, U i (κ i) = 1 := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := transitionSchemeHomEquiv.symm.surjective g
  choose U hU hUN hUκ using fun i ↦ Module.Grassmannian.exists_ofColumns_eq_of_mem_chart <|
    Module.Grassmannian.range_toSchemeHom_subset_range_chartι_iff.1 <|
      transitionSchemeHomEquiv_symm_apply_π ⟨N, hN⟩ i ▸ hg i
  obtain rfl : (fun i ↦ ofColumns O (U i) (hU i)) = N := funext hUN
  obtain ⟨hU', hc', h⟩ := exists_standardChainSchemeHomOfRows_eq_ofColumns π (a := a) hU
    fun i ↦ (map_standardChainTransition_ofColumns_le_iff π i _ _).1 (hN i)
  exact ⟨_, hU', hc', h, fun i ↦ by simpa using congr_fun (hUκ i 0) 0⟩

end Rows

end TauCeti.AlgebraicGeometry

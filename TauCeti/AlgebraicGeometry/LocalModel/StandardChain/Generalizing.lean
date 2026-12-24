/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Columns
import TauCeti.AlgebraicGeometry.Morphisms.LocalLift
import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Forget
import TauCeti.AlgebraicGeometry.SpecialFiber.Flat
import TauCeti.Data.ZMod.Basic
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.Block
import TauCeti.LinearAlgebra.Matrix.WeightSupport.Cyclic.Lift
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.LocalRing.Module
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

namespace TauCeti.AlgebraicGeometry

variable {h r q : ℕ}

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

/-- The block of `T` from the `(i + 1)`st to the `i`th summand sends the `k`th column at `i + 1` to
the `i`th component of `T ^ (n + 1) (y k)`, where `n` is the number of steps from `i + 1` to
`s k`. -/
private theorem mulVec_chainColumn {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (cyclicBlockDegree r (Fin q)) 1) (y : Fin h → Fin r × Fin q → A)
    (i : Fin r) (k : Fin h) (x : Fin q) :
    ((of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ chainColumn T s y (finRotate r i) k) x =
      (T ^ ((Grid.cIco (finRotate r i) (s k)).card + 1) *ᵥ y k) (i, x) := by
  rw [pow_succ', ← mulVec_mulVec, mulVec_apply_of_mem_weightSubmodule_cyclicBlockDegree hT]
  simp only [chainColumn, mulVec, dotProduct]

/-- If `T ^ r = π`, the columns obtained from `T` satisfy the equations of the chain. -/
private theorem smul_chainColumn (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    {T : Matrix (Fin r × Fin q) (Fin r × Fin q) A}
    (hT : T ∈ weightSubmodule A (cyclicBlockDegree r (Fin q)) 1)
    (hTr : T ^ r = algebraMap O A π • 1) (y : Fin h → Fin r × Fin q → A) (i : Fin r) (k : Fin h) :
    algebraMap O A (standardChainDiag π a i k) • chainColumn T s y i k =
      (of fun x y ↦ T (i, x) (finRotate r i, y)) *ᵥ chainColumn T s y (finRotate r i) k := by
  ext x
  rw [mulVec_chainColumn hT, Pi.smul_apply, chainColumn]
  by_cases hik : i = s k
  · rw [standardChainDiag_of_mem π ((hs i k).2 hik), ← hik, Grid.card_cIco_finRotate_self_add_one,
      hTr, Grid.cIco_self, Finset.card_empty, pow_zero, smul_mulVec, Pi.smul_apply]
  · rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul,
      Grid.card_cIco_finRotate_add_one hik]

variable {U : Fin r → Fin h → Fin q → A} {C : Fin r → Matrix (Fin q) (Fin q) A}

/-- Columns that satisfy the equations of the chain with the matrices `C` are obtained from the
matrix with blocks `C`. -/
private theorem chainColumn_cyclicBlockMatrix (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) :
    chainColumn (cyclicBlockMatrix C) s (fun k p ↦ U p.1 k p.2) i k = U i k := by
  induction hn : (Grid.cIco i (s k)).card generalizing i with
  | zero =>
    ext x
    rw [chainColumn, hn, pow_zero, one_mulVec]
  | succ n ih =>
    have hik : i ≠ s k := by rintro rfl; simp at hn
    have hi := ih _ (Nat.succ_injective ((Grid.card_cIco_finRotate_add_one hik).trans hn))
    have h1 := hU i k
    rw [standardChainDiag_of_notMem π (mt (hs i k).1 hik), map_one, one_smul, ← hi,
      ← cyclicBlockMatrix_block C i] at h1
    ext x
    rw [h1, mulVec_chainColumn (cyclicBlockMatrix_mem_weightSubmodule C),
      Grid.card_cIco_finRotate_add_one hik, chainColumn]

/-- The composite of the matrices `C i` once around the chain, from the index `i` to itself,
multiplies the `k`th column at `i` by `π`. -/
private theorem cyclicBlockMatrix_pow_mulVec (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
    (hU : ∀ i k, algebraMap O A (standardChainDiag π a i k) • U i k = C i *ᵥ U (finRotate r i) k)
    (i : Fin r) (k : Fin h) (x : Fin q) :
    (cyclicBlockMatrix C ^ r *ᵥ cyclicBlockMatrix C ^ (Grid.cIco i (s k)).card *ᵥ
      fun p ↦ U p.1 k p.2) (i, x) = algebraMap O A π * U i k x := by
  have key := chainColumn_cyclicBlockMatrix π hs hU
  -- once around the chain from the index `s k` to itself
  have h1 (x : Fin q) : (cyclicBlockMatrix C ^ r *ᵥ fun p ↦ U p.1 k p.2) (s k, x) =
      algebraMap O A π * U (s k) k x := by
    have h2 := congr_fun (hU (s k) k) x
    rw [standardChainDiag_of_mem π ((hs _ _).2 rfl), ← key (finRotate r _),
      ← cyclicBlockMatrix_block C (s k),
      mulVec_chainColumn (cyclicBlockMatrix_mem_weightSubmodule C),
      Grid.card_cIco_finRotate_self_add_one] at h2
    exact h2.symm
  rw [mulVec_mulVec, pow_mul_comm, ← mulVec_mulVec, ← key i k, chainColumn,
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
private theorem cyclicBlockMatrix_pow (hs : ∀ i k, k ∈ standardChainStep a i ↔ i = s k)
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
      rw [Pi.smul_apply, Pi.smul_apply, ← chainColumn_cyclicBlockMatrix π hs hU i k, chainColumn]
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

/-! ### Lifting points over fields -/

section Lift

variable {O : Type u} [CommRing O] (π : O) {a : Fin r → Fin h}

/-- **Lifting columns.** Columns over a field `k` that satisfy the equations of the chain lift to
columns over a local domain with the prescribed kernel `𝔮`. -/
private theorem exists_lift_columns (ha : StrictMono a) {A k : Type u} [CommRing A] [Field k]
    [Algebra O A] [Algebra A k] [Algebra O k] [IsScalarTower O A k] {𝔮 : Ideal A} [𝔮.IsPrime]
    (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k))
    {U : Fin r → Fin h → Fin q → k} (hU : ∀ i, Submodule.span k (Set.range (U i)) = ⊤)
    (hc : ∀ i, ∃ C : Matrix (Fin q) (Fin q) k, ∀ j,
      algebraMap O k (standardChainDiag π a i j) • U i j = C *ᵥ U (finRotate r i) j) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (_ : Algebra O R) (_ : IsScalarTower O A R) (f : R →ₐ[A] k)
      (V : Fin r → Fin h → Fin q → R), Function.Surjective f ∧
      RingHom.ker (algebraMap A R) = 𝔮 ∧ (∀ i j x, f (V i j x) = U i j x) ∧
      ∀ i, ∃ C : Matrix (Fin q) (Fin q) R, ∀ j,
        algebraMap O R (standardChainDiag π a i j) • V i j = C *ᵥ V (finRotate r i) j := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- for the empty chain there are no equations, and any local domain with the given kernel works
    obtain ⟨R, _, _, _, _, f, hf, hker⟩ := Ideal.exists_isLocalRing_ker_algebraMap_eq h𝔮
    let : Algebra O R := ((algebraMap A R).comp (algebraMap O A)).toAlgebra
    exact ⟨R, _, inferInstance, inferInstance, _, _, .of_algebraMap_eq' rfl, f, nofun,
      hf, hker, nofun, nofun⟩
  have : NeZero r := ⟨hr.ne'⟩
  choose s hs using existsUnique_mem_standardChainStep ha
  have hs' (i k) : k ∈ standardChainStep a i ↔ i = s k :=
    ⟨(hs k).2 i, fun h ↦ h ▸ (hs k).1⟩
  choose C hC using hc
  obtain ⟨R, _, _, _, _, f, T, hf, hker, hT, hTr, hfT⟩ :=
    exists_isLocalRing_map_eq_of_pow_eq_smul_one (π := algebraMap O A π) h𝔮
      card_cyclicBlockDegree_eq (cyclicBlockMatrix_mem_weightSubmodule C) (by
        rw [← IsScalarTower.algebraMap_apply]
        exact cyclicBlockMatrix_pow π hs' hC hU)
  let : Algebra O R := ((algebraMap A R).comp (algebraMap O A)).toAlgebra
  have : IsScalarTower O A R := .of_algebraMap_eq' rfl
  rw [← IsScalarTower.algebraMap_apply] at hTr
  -- lift the columns at the steps that rescale them, and transport them by the powers of `T`
  let y (j : Fin h) (p : Fin r × Fin q) : R := Function.surjInv hf (U p.1 j p.2)
  refine ⟨R, _, inferInstance, inferInstance, _, _, inferInstance, f, chainColumn T s y,
    hf, hker, fun i j x ↦ ?_, fun i ↦ ⟨_, smul_chainColumn π hs' hT hTr y i⟩⟩
  have hy : f ∘ y j = fun p ↦ U p.1 j p.2 := funext fun p ↦ Function.surjInv_eq hf _
  rw [← chainColumn_cyclicBlockMatrix π hs' hC i j, chainColumn, chainColumn, ← hfT, ← hy,
    ← AlgHom.mapMatrix_apply, ← map_pow, AlgHom.mapMatrix_apply]
  exact (f : R →+* k).map_mulVec _ _ _

end Lift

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
  have : IsScalarTower O A k := .of_algebraMap_eq' rfl
  obtain ⟨U, hU, hc, hUg⟩ := exists_standardChainSchemeHomOfColumns_eq π (A := k)
    (Over.homMk (V := standardChainScheme O π q a) g (by
      simp only [hg, Over.mk_hom, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
        CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]))
  obtain ⟨R, _, _, _, _, _, _, f, V, hf, hker, hfV, hV⟩ := exists_lift_columns π ha h𝔮 hU hc
  have : IsLocalHom (f : R →+* k) := .of_surjective _ hf
  have hspan (i : Fin r) : Submodule.span R (Set.range (V i)) = ⊤ :=
    RingHom.span_range_eq_top_of_span_range_comp_eq_top (f : R →+* k) hf <| by
      rw [← hU i]
      congr 2
      ext j x
      exact hfV i j x
  refine ⟨.of R, inferInstance, CommRingCat.ofHom (algebraMap A R), CommRingCat.ofHom f,
    (standardChainSchemeHomOfColumns π V hspan hV).left, hker,
    CommRingCat.hom_ext f.comp_algebraMap, ?_, ?_⟩
  · exact (SpecMap_comp_standardChainSchemeHomOfColumns_left π (f.restrictScalars O)
      hfV).trans congr(($hUg).left)
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_hom α, ← CommRingCat.ofHom_comp,
      ← RingHom.algebraMap_toAlgebra α.hom, ← IsScalarTower.algebraMap_eq O A R]
    exact Over.w _

/-- **The incidence scheme is universally generalizing.** For a strictly increasing lattice chain
and every quotient rank, all base changes of the incidence scheme are generalizing over the base,
as they would be if it were flat. There is no hypothesis on `O` or `π`.

The chain has to be strictly increasing. For `h = 2`, `q = 1` and the constant family `a` on two
indices, both transitions are multiplication by `π`; over a discrete valuation ring with uniformizer
`π` the generic fibre is then the diagonal `ℙ¹` and the special fibre is `ℙ¹ × ℙ¹`, whose generic
point does not lift. -/
theorem universally_generalizingMap_standardChainScheme_hom (ha : StrictMono a) :
    (topologically GeneralizingMap).universally (standardChainScheme O π q a).hom := by
  refine Scheme.Hom.universally_generalizingMap_of_forall_exists_lift _
    fun κ g b hg 𝔮 _ h𝔮 ↦ ?_
  obtain ⟨α, rfl⟩ := Spec.map_surjective b
  exact exists_lift π ha α κ h𝔮 g hg

/-- The incidence scheme of a strictly increasing lattice chain is generalizing over the base. -/
theorem generalizingMap_standardChainScheme_hom (ha : StrictMono a) :
    GeneralizingMap (standardChainScheme O π q a).hom :=
  universally_generalizingMap_standardChainScheme_hom π ha _ _ _ IsPullback.of_id_snd

/-- **The generic fibre is dense.** Over a domain, the generic fibre of the incidence scheme of a
strictly increasing lattice chain is dense. -/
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
  exact (Scheme.Hom.flat_iff_dense_setOf_ne_closedPoint _).2
    (Scheme.Hom.dense_setOf_ne_closedPoint_of_generalizingMap
      (IsDiscreteValuationRing.not_a_field O) _ (generalizingMap_standardChainScheme_hom π ha))

end Main

end TauCeti.AlgebraicGeometry

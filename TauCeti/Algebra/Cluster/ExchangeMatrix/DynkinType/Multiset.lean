/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.DynkinType.Connected
public import Mathlib.Data.Multiset.Basic
import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Blocks
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Multiset.Fintype

/-!
# Classification of finite-type mutation classes by multisets of Dynkin types

For a skew-symmetrizable integer matrix admitting a finite-type Cartan companion after
mutation, the multiset of Dynkin types of its connected components is a complete invariant
up to mutation and simultaneous relabelling. The multiplicities record repeated components.
The proof matches components of equal type, then assembles their mutation words using
the block decomposition along the connected component map.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1, Theorem 1.7.
-/

public section

open scoped _root_.Matrix
open TauCeti

namespace Matrix.IsSkewSymmetrizable

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
  {B : Matrix K K ℤ} {B₁ : Matrix K₁ K₁ ℤ} {B₂ : Matrix K₂ K₂ ℤ}

private theorem offBlock (h : B.IsSkewSymmetrizable) (i j : K)
    (hne : (diagramGraph B.cartanCompanion).connectedComponentMk i ≠
      (diagramGraph B.cartanCompanion).connectedComponentMk j) : B i j = 0 :=
  (isSkewSymmetrizable_iff.mp h).choose_spec.apply_eq_zero_of_connectedComponentMk_ne hne

/-- Mutation to finite type can be tested independently on each connected component. -/
theorem exists_isFiniteType_cartanCompanion_iff_components (h : B.IsSkewSymmetrizable) :
    (∃ w : List K, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) ↔
      Finite K ∧ ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
        ∃ w : List C.supp, IsFiniteType
          (matrixMutationWord (Function.Embedding.refl C.supp)
            (B.submatrix Subtype.val Subtype.val) w).cartanCompanion :=
  exists_isFiniteType_cartanCompanion_iff_finite_and_forall_fiber h.offBlock

/-- The Cartan companion of a component block has connected diagram. -/
theorem connected_diagramGraph_cartanCompanion_component
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    (diagramGraph (B.submatrix (fun x : C.supp ↦ x.val)
      Subtype.val).cartanCompanion).Connected := by
  rw [Matrix.cartanCompanion_submatrix _ Subtype.val_injective,
    diagramGraph_submatrix Subtype.val_injective]
  exact C.connected_toSimpleGraph

open scoped Classical in
/-- The multiset of Dynkin types of the connected components of a finite-type skew-symmetrizable
matrix. -/
noncomputable def dynkinTypeMultiset (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    Multiset DynkinType :=
  have : Finite K :=
    (h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).1
  letI : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  Finset.univ.val.map fun C : (diagramGraph B.cartanCompanion).ConnectedComponent ↦
    (h.submatrix Subtype.val).dynkinTypeOfConnected
      (connected_diagramGraph_cartanCompanion_component C)
      ((h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).2 C)

/-- Express `dynkinTypeMultiset` using any `Fintype` instance on the connected components. -/
theorem dynkinTypeMultiset_eq_map_univ
    [Fintype (diagramGraph B.cartanCompanion).ConnectedComponent]
    (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeMultiset hft =
      Finset.univ.val.map fun C : (diagramGraph B.cartanCompanion).ConnectedComponent ↦
        (h.submatrix Subtype.val).dynkinTypeOfConnected
          (connected_diagramGraph_cartanCompanion_component C)
          ((h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).2 C) := by
  classical
  have : Finite K :=
    (h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).1
  exact congrArg (fun inst ↦ (@Finset.univ _ inst).val.map _) (Subsingleton.elim _ _)

/-- A Dynkin type occurs in `h.dynkinTypeMultiset hft` iff it is the Dynkin type of a connected
component block of `B`. -/
theorem mem_dynkinTypeMultiset_iff (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) {t : DynkinType} :
    t ∈ h.dynkinTypeMultiset hft ↔ ∃ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
      (h.submatrix Subtype.val).dynkinTypeOfConnected
        (connected_diagramGraph_cartanCompanion_component C)
        ((h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).2 C) =
          t := by
  classical
  have : Finite K :=
    (h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).1
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  rw [h.dynkinTypeMultiset_eq_map_univ hft, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_univ, true_and]

/-- Every Dynkin type occurring in `h.dynkinTypeMultiset hft` is valid. -/
theorem valid_of_mem_dynkinTypeMultiset (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    {t : DynkinType} (ht : t ∈ h.dynkinTypeMultiset hft) : t.Valid := by
  obtain ⟨C, rfl⟩ := (h.mem_dynkinTypeMultiset_iff hft).mp ht
  exact (h.submatrix Subtype.val).valid_dynkinTypeOfConnected _ _

private theorem dynkinTypeOfConnected_congr_matrix {I : Type*} [DecidableEq I]
    {M₁ M₂ : Matrix I I ℤ} (hM : M₁ = M₂)
    (ht₁ : M₁.IsSkewSymmetrizable) (ht₂ : M₂.IsSkewSymmetrizable)
    (hc₁ : (diagramGraph M₁.cartanCompanion).Connected)
    (hft₁ : ∃ w, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl I) M₁ w).cartanCompanion) :
    ht₁.dynkinTypeOfConnected hc₁ hft₁ = ht₂.dynkinTypeOfConnected (hM ▸ hc₁) (hM ▸ hft₁) := by
  subst hM
  rfl

/-- On a connected diagram, `dynkinTypeMultiset` is the singleton `{h.dynkinTypeOfConnected}`. -/
@[simp]
theorem dynkinTypeMultiset_of_connected (h : B.IsSkewSymmetrizable)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeMultiset hft = {h.dynkinTypeOfConnected hconn hft} := by
  classical
  have : Finite K :=
    (h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).1
  have : Subsingleton (diagramGraph B.cartanCompanion).ConnectedComponent :=
    hconn.preconnected.subsingleton_connectedComponent
  have : Unique (diagramGraph B.cartanCompanion).ConnectedComponent :=
    uniqueOfSubsingleton ((diagramGraph B.cartanCompanion).connectedComponentMk hconn.nonempty.some)
  rw [h.dynkinTypeMultiset_eq_map_univ hft, Finset.univ_unique, Finset.singleton_val,
    Multiset.map_singleton, Multiset.singleton_inj]
  let C₀ : (diagramGraph B.cartanCompanion).ConnectedComponent := default
  let eC : C₀.supp ≃ K := Equiv.subtypeUnivEquiv fun x ↦
    (SimpleGraph.ConnectedComponent.mem_supp_iff C₀ x).mpr (Subsingleton.elim _ _)
  have hval : (fun x : C₀.supp ↦ x.val) = eC :=
    funext fun x ↦ (Equiv.subtypeUnivEquiv_apply _ x).symm
  have hB : B.submatrix (fun x : C₀.supp ↦ x.val) (fun x : C₀.supp ↦ x.val) =
      B.submatrix eC eC := by
    rw [hval]
  exact (dynkinTypeOfConnected_congr_matrix hB (h.submatrix Subtype.val) (h.submatrix eC) _ _).trans
    (h.dynkinTypeOfConnected_submatrix eC hconn hft)

/-- On an empty index type, `dynkinTypeMultiset` is zero. -/
@[simp]
theorem dynkinTypeMultiset_of_isEmpty [IsEmpty K] (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeMultiset hft = 0 := by
  classical
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofIsEmpty
  rw [h.dynkinTypeMultiset_eq_map_univ hft]
  simp

/-- Mutating a finite-type exchange matrix preserves `dynkinTypeMultiset`. -/
@[simp]
theorem dynkinTypeMultiset_matrixMutationWord (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    (u : List K) :
    (h.matrixMutationWord u).dynkinTypeMultiset
        ((exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff B u).mpr
          hft) =
      h.dynkinTypeMultiset hft := by
  classical
  have : Finite K :=
    (h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).1
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  have hs := (isSkewSymmetrizable_iff.mp h).choose_spec
  let eC := hs.connectedComponentEquivMatrixMutationWord u
  let Bu := matrixMutationWord (Function.Embedding.refl K) B u
  let _ : Fintype (diagramGraph Bu.cartanCompanion).ConnectedComponent :=
    Fintype.ofEquiv _ eC
  rw [(h.matrixMutationWord u).dynkinTypeMultiset_eq_map_univ _,
    h.dynkinTypeMultiset_eq_map_univ hft]
  refine (Multiset.map_univ_val_eq_of_equiv eC fun C ↦ ?_).symm
  have hsupp : C.supp = (eC C).supp := (hs.supp_connectedComponentEquivMatrixMutationWord u C).symm
  let eV : C.supp ≃ (eC C).supp := Set.equivOfEq hsupp
  have hB :
      matrixMutationWord (Function.Embedding.refl C.supp)
          (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val))
          (u.subtype ((diagramGraph B.cartanCompanion).connectedComponentMk · = C)) =
        ((matrixMutationWord (Function.Embedding.refl K) B u).submatrix
          (fun x : (eC C).supp ↦ x.val) (fun x : (eC C).supp ↦ x.val)).submatrix eV eV := by
    refine (submatrix_matrixMutationWord_fiber h.offBlock C u).symm.trans ?_
    rfl
  have hft_u : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K)
        (matrixMutationWord (Function.Embedding.refl K) B u) w).cartanCompanion :=
    (exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff B u).mpr hft
  have hu := h.matrixMutationWord u
  have h1 := (hu.submatrix Subtype.val).dynkinTypeOfConnected_submatrix
    eV (connected_diagramGraph_cartanCompanion_component (eC C))
    ((hu.exists_isFiniteType_cartanCompanion_iff_components.mp hft_u).2 (eC C))
  have h2 := (h.submatrix Subtype.val).dynkinTypeOfConnected_matrixMutationWord
    (connected_diagramGraph_cartanCompanion_component C)
    ((h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).2 C)
    (u.subtype ((diagramGraph B.cartanCompanion).connectedComponentMk · = C))
  rw [← h2, ← h1]
  exact dynkinTypeOfConnected_congr_matrix hB _ _ _ _

/-- Simultaneous relabelling preserves `dynkinTypeMultiset`. -/
@[simp]
theorem dynkinTypeMultiset_submatrix (e : K₁ ≃ K₂) (h : B₂.IsSkewSymmetrizable)
    (hft : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (h.submatrix e).dynkinTypeMultiset
        ((exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff e B₂).mpr hft) =
      h.dynkinTypeMultiset hft := by
  classical
  have : Finite K₂ :=
    (h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).1
  have : Finite K₁ := Finite.of_equiv K₂ e.symm
  let _ : Fintype (diagramGraph B₂.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  let φ : diagramGraph (B₂.submatrix e e).cartanCompanion ≃g diagramGraph B₂.cartanCompanion :=
    { __ := e
      map_rel_iff' := by
        rw [cartanCompanion_submatrix B₂ e.injective, diagramGraph_submatrix e.injective]
        rfl }
  let eC := φ.connectedComponentEquiv
  let _ : Fintype (diagramGraph (B₂.submatrix e e).cartanCompanion).ConnectedComponent :=
    Fintype.ofEquiv _ eC.symm
  rw [(h.submatrix e).dynkinTypeMultiset_eq_map_univ _, h.dynkinTypeMultiset_eq_map_univ hft]
  refine Multiset.map_univ_val_eq_of_equiv eC fun C ↦ ?_
  let eV := SimpleGraph.ConnectedComponent.isoEquivSupp φ C
  have hB :
      (B₂.submatrix e e).submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
        (B₂.submatrix (fun x : (eC C).supp ↦ x.val)
          (fun x : (eC C).supp ↦ x.val)).submatrix eV eV := by
    ext i j
    have hv (x : C.supp) : (eV x : K₂) = e x := by
      rfl
    simp [hv]
  have h1 := (h.submatrix Subtype.val).dynkinTypeOfConnected_submatrix eV
    (connected_diagramGraph_cartanCompanion_component (eC C))
    ((h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).2 (eC C))
  exact (dynkinTypeOfConnected_congr_matrix hB _ _ _ _).trans h1

/-- The sum of the ranks of the Dynkin types in `h.dynkinTypeMultiset hft` equals the cardinality
of `K`. -/
theorem sum_rank_dynkinTypeMultiset (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    ((h.dynkinTypeMultiset hft).map DynkinType.rank).sum = Nat.card K := by
  classical
  have : Finite K :=
    (h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).1
  let G := diagramGraph B.cartanCompanion
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [h.dynkinTypeMultiset_eq_map_univ hft, Multiset.map_map, Function.comp_def,
    ← G.sum_connectedComponent_ncard_supp, Finset.sum_eq_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun C _ ↦ ?_)
  obtain ⟨_, e, -⟩ := (h.submatrix Subtype.val).exists_matrixMutationWord_dynkinTypeOfConnected
    (connected_diagramGraph_cartanCompanion_component C)
    ((h.exists_isFiniteType_cartanCompanion_iff_components.mp hft).2 C)
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem exists_equiv_and_word_of_dynkinTypeMultiset_eq
    (h₁ : B₁.IsSkewSymmetrizable)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizable)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion)
    (hm : h₁.dynkinTypeMultiset hft₁ = h₂.dynkinTypeMultiset hft₂) :
    ∃ (e : K₁ ≃ K₂) (w : List K₂),
      B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e := by
  classical
  have : Finite K₁ :=
    (h₁.exists_isFiniteType_cartanCompanion_iff_components.mp hft₁).1
  have : Finite K₂ :=
    (h₂.exists_isFiniteType_cartanCompanion_iff_components.mp hft₂).1
  let _ : Fintype (diagramGraph B₁.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (diagramGraph B₂.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  let f₁ (C : (diagramGraph B₁.cartanCompanion).ConnectedComponent) : DynkinType :=
    (h₁.submatrix Subtype.val).dynkinTypeOfConnected
      (connected_diagramGraph_cartanCompanion_component C)
      ((h₁.exists_isFiniteType_cartanCompanion_iff_components.mp hft₁).2 C)
  let f₂ (C : (diagramGraph B₂.cartanCompanion).ConnectedComponent) : DynkinType :=
    (h₂.submatrix Subtype.val).dynkinTypeOfConnected
      (connected_diagramGraph_cartanCompanion_component C)
      ((h₂.exists_isFiniteType_cartanCompanion_iff_components.mp hft₂).2 C)
  have hocc : ∀ t : DynkinType, Function.occCount f₁ t = Function.occCount f₂ t := fun t ↦ by
    rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ,
      ← h₁.dynkinTypeMultiset_eq_map_univ hft₁, ← h₂.dynkinTypeMultiset_eq_map_univ hft₂, hm]
  obtain ⟨eC, heC⟩ := Function.exists_equiv_of_occCount_eq hocc
  have hpair : ∀ C : (diagramGraph B₁.cartanCompanion).ConnectedComponent,
      ∃ (eB : C.supp ≃ (eC C).supp) (wC : List (eC C).supp),
        B₁.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
          (matrixMutationWord (Function.Embedding.refl (eC C).supp)
            (B₂.submatrix (fun x : (eC C).supp ↦ x.val) (fun x : (eC C).supp ↦ x.val))
            wC).submatrix eB eB := fun C ↦
    (exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
      (h₁.submatrix Subtype.val) (connected_diagramGraph_cartanCompanion_component C)
      ((h₁.exists_isFiniteType_cartanCompanion_iff_components.mp hft₁).2 C)
      (h₂.submatrix Subtype.val) (connected_diagramGraph_cartanCompanion_component (eC C))
      ((h₂.exists_isFiniteType_cartanCompanion_iff_components.mp hft₂).2
        (eC C))).mpr
        (congrFun heC C).symm
  choose eBlk wC hwC using hpair
  exact exists_equiv_matrixMutationWord_eq_of_forall_fiber h₁.offBlock h₂.offBlock
    (Set.finite_range _) eC eBlk wC hwC

/-- **General finite-type classification modulo mutation and relabelling.**
Two finite-type skew-symmetrizable matrices are related by a mutation word and simultaneous
relabelling iff their Dynkin-type multisets coincide. -/
theorem exists_equiv_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq
    (h₁ : B₁.IsSkewSymmetrizable)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizable)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ (e : K₁ ≃ K₂) (w : List K₂),
        B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e) ↔
      h₁.dynkinTypeMultiset hft₁ = h₂.dynkinTypeMultiset hft₂ := by
  constructor
  · rintro ⟨e, w, rfl⟩
    exact (dynkinTypeMultiset_submatrix e (h₂.matrixMutationWord w)
      ((exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff B₂ w).mpr
        hft₂)).trans (h₂.dynkinTypeMultiset_matrixMutationWord hft₂ w)
  · exact exists_equiv_and_word_of_dynkinTypeMultiset_eq h₁ hft₁ h₂ hft₂

/-- Two finite-type skew-symmetrizable matrices have the same mutation class up to simultaneous
relabelling iff their Dynkin-type multisets coincide. -/
theorem exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq
    (h₁ : B₁.IsSkewSymmetrizable)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizable)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ e : K₁ ≃ K₂, Set.range (matrixMutationWord (Function.Embedding.refl K₁) B₁) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂)) ↔
      h₁.dynkinTypeMultiset hft₁ = h₂.dynkinTypeMultiset hft₂ :=
  (exists_equiv_range_matrixMutationWord_eq_iff B₁ B₂).trans
    (exists_equiv_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq h₁ hft₁ h₂ hft₂)


end Matrix.IsSkewSymmetrizable

namespace TauCeti.ExchangeMatrix

section Classification

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]

omit [DecidableEq K] in
/-- The matrix of a square exchange matrix is skew-symmetrizable. -/
theorem isSkewSymmetrizable_matrix (B : ExchangeMatrix (Function.Embedding.refl K)) :
    B.matrix.IsSkewSymmetrizable :=
  B.isSkewSymmetrizer.isSkewSymmetrizable

/-- Unique Dynkin type of a connected finite-type square `ExchangeMatrix`. -/
theorem existsUnique_dynkinType_of_connected (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    ∃! t : DynkinType, t.Valid ∧ ∃ (w : List K) (e : K ≃ Fin t.rank),
      ∀ i j, (B.mutationWord w).matrix.cartanCompanion i j = t.cartanMatrixᵀ (e i) (e j) := by
  simpa only [mutationWord_matrix] using
    B.isSkewSymmetrizable_matrix.existsUnique_dynkinType_of_connected hconn
      (by simpa only [mutationWord_matrix] using hft)

/-- The unique valid `DynkinType` of a connected finite-type square `ExchangeMatrix`. -/
noncomputable def dynkinTypeOfConnected (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    DynkinType :=
  B.isSkewSymmetrizable_matrix.dynkinTypeOfConnected hconn
    (by simpa only [mutationWord_matrix] using hft)

/-- `B.dynkinTypeOfConnected` is the Dynkin type of the underlying matrix `B.matrix` with
respect to the symmetrizer of `B`. -/
theorem dynkinTypeOfConnected_def (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    B.dynkinTypeOfConnected hconn hft =
      B.isSkewSymmetrizable_matrix.dynkinTypeOfConnected hconn
        (by simpa only [mutationWord_matrix] using hft) :=
  (rfl)

/-- `B.dynkinTypeOfConnected` is valid. -/
theorem valid_dynkinTypeOfConnected (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    (B.dynkinTypeOfConnected hconn hft).Valid :=
  B.isSkewSymmetrizable_matrix.valid_dynkinTypeOfConnected hconn _

/-- Some exchange matrix in the mutation class of `B` has Cartan companion equal to the transposed
Cartan matrix of `B.dynkinTypeOfConnected hconn hft` after simultaneous relabelling of its indices
along an equivalence `e`. -/
theorem exists_mutationWord_dynkinTypeOfConnected (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    ∃ (w : List K) (e : K ≃ Fin (B.dynkinTypeOfConnected hconn hft).rank),
      ∀ i j, (B.mutationWord w).matrix.cartanCompanion i j =
        (B.dynkinTypeOfConnected hconn hft).cartanMatrixᵀ (e i) (e j) := by
  obtain ⟨w, e, he⟩ := B.isSkewSymmetrizable_matrix.exists_matrixMutationWord_dynkinTypeOfConnected
    hconn (by simpa only [mutationWord_matrix] using hft)
  exact ⟨w, e, fun i j ↦ by rw [mutationWord_matrix]; exact he i j⟩

/-- Uniqueness characterization of `ExchangeMatrix.dynkinTypeOfConnected`. -/
theorem dynkinTypeOfConnected_eq_of_valid (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion)
    {t : DynkinType} (ht : t.Valid) (w : List K) (e : K ≃ Fin t.rank)
    (he : ∀ i j, (B.mutationWord w).matrix.cartanCompanion i j = t.cartanMatrixᵀ (e i) (e j)) :
    B.dynkinTypeOfConnected hconn hft = t :=
  B.isSkewSymmetrizable_matrix.dynkinTypeOfConnected_eq_of_valid hconn _ ht w e
    (by simpa only [mutationWord_matrix] using he)

/-- The multiset of Dynkin types of the connected components of a finite-type square
`ExchangeMatrix`. -/
noncomputable def dynkinTypeMultiset (B : ExchangeMatrix (Function.Embedding.refl K))
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    Multiset DynkinType :=
  B.isSkewSymmetrizable_matrix.dynkinTypeMultiset (by simpa only [mutationWord_matrix] using hft)

/-- `B.dynkinTypeMultiset` is the Dynkin-type multiset of the underlying matrix `B.matrix` with
respect to the symmetrizer of `B`. -/
theorem dynkinTypeMultiset_def (B : ExchangeMatrix (Function.Embedding.refl K))
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    B.dynkinTypeMultiset hft =
      B.isSkewSymmetrizable_matrix.dynkinTypeMultiset
        (by simpa only [mutationWord_matrix] using hft) :=
  (rfl)

/-- Every Dynkin type in `B.dynkinTypeMultiset hft` is valid. -/
theorem valid_of_mem_dynkinTypeMultiset (B : ExchangeMatrix (Function.Embedding.refl K))
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion)
    {t : DynkinType} (ht : t ∈ B.dynkinTypeMultiset hft) : t.Valid :=
  B.isSkewSymmetrizable_matrix.valid_of_mem_dynkinTypeMultiset _ ht

/-- Two finite-type square exchange matrices have the same underlying matrix mutation class up to
simultaneous relabelling iff their Dynkin-type multisets agree. -/
theorem exists_equiv_range_mutationWord_matrix_eq_iff_dynkinTypeMultiset_eq
    (B₁ : ExchangeMatrix (Function.Embedding.refl K₁))
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType (B₁.mutationWord w).matrix.cartanCompanion)
    (B₂ : ExchangeMatrix (Function.Embedding.refl K₂))
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType (B₂.mutationWord w).matrix.cartanCompanion) :
    (∃ e : K₁ ≃ K₂, Set.range (fun w ↦ (B₁.mutationWord w).matrix) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (fun w ↦ (B₂.mutationWord w).matrix)) ↔
      B₁.dynkinTypeMultiset hft₁ = B₂.dynkinTypeMultiset hft₂ := by
  simpa only [dynkinTypeMultiset, mutationWord_matrix] using
    B₁.isSkewSymmetrizable_matrix.exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq
      (by simpa only [mutationWord_matrix] using hft₁) B₂.isSkewSymmetrizable_matrix
      (by simpa only [mutationWord_matrix] using hft₂)

end Classification

end TauCeti.ExchangeMatrix

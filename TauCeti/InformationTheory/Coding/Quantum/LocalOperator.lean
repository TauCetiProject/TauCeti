/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Data.Finset.Pi
public import TauCeti.InformationTheory.Coding.Quantum.Distance
import TauCeti.Data.Finset.Update

/-!
# Operators acting on a set of qubits

For a register of qubits indexed by a finite type `ι` and a set `A : Finset ι` of qubits, an
operator `x` on the qubits of `A` defines the operator `Finset.localOp A x = x ⊗ 1` on the whole
register: it acts as `x` on the qubits of `A` and as the identity on the others. Its entry in row
`s` and column `t` is `x (s|_A) (t|_A)` when the configurations `s` and `t` agree outside `A`, and
`0` otherwise (`Finset.localOp_apply`). It is the inclusion `TauCeti.QuantumSpin.inclusion` of the
local algebra of the region `A` into that of the whole register, read on the configurations
`ι → ZMod 2`; so `Finset.localOp A` is a unital ⋆-algebra homomorphism, and it is compatible with
the inclusions between regions (`Finset.localOp_inclusion`). Splitting a configuration into its
restrictions to `A` and to the complement of `A` turns it into the Kronecker product `x ⊗ₖ 1`
(`Finset.reindex_localOp`), the form used by the partial traces.

The main result is the locality of the Pauli basis: the operators acting only on `A` are exactly
the linear combinations of the Pauli operators `X(a) Z(b)` with `a` and `b` vanishing outside `A`
(`Finset.range_localOp`). The Pauli operator of the labels `(a|_A, b|_A)` on the qubits of `A` is
sent to `X(a) Z(b)` (`Finset.localOp_pauliOp`), and the Pauli operators on the qubits of `A` span
all the operators on them.

Since such Pauli operators have weight at most `|A|`, a code that detects every Pauli error of
weight at most `t` detects every operator acting on at most `t` qubits
(`Submodule.DetectsUpTo.isDetectable_localOp`), and a code that corrects every Pauli error of
weight at most `t` corrects every family of operators each acting on at most `t` qubits
(`Submodule.isCorrectable_localOp_of_isCorrectable_pauliOp`). This is how statements about the
Pauli errors of bounded weight apply to arbitrary errors on few qubits.

## Main definitions

* `Finset.localOp A x`: the operator `x ⊗ 1` on the register, acting as `x` on the qubits of `A`.
* `Finset.coarseSubregion Λ A`: the qubit subregion of `↥Λ × κ` corresponding to composite sites
  `A ⊆ Λ`.
* `Finset.coarseSubregionEquiv`: identifies configurations on `Λ.coarseSubregion A` with
  composite-site configurations `↥A → κ → S`.

## Main statements

* `Finset.localOp_pauliOp`: a Pauli operator whose labels vanish outside `A` is the operator
  `x ⊗ 1` for `x` the Pauli operator of the restricted labels.
* `Finset.reindex_localOp`: the operator `x ⊗ 1`, reindexed along the splitting of the qubits
  into `A` and its complement, is the Kronecker product `x ⊗ₖ 1`.
* `Finset.range_localOp`: the operators acting only on `A` are the linear combinations of the
  Pauli operators supported in `A`.
* `Finset.submatrix_localOp_coarse_eq_inclusion` and
  `Finset.exists_inclusion_eq_pauliOp_submatrix`: transport between local operators on composite
  `κ`-qubit sites and local operators on `↥Λ × κ`.
* `Submodule.DetectsUpTo.isDetectable_localOp`: detecting the Pauli errors of weight at most `t`
  implies detecting every operator acting on at most `t` qubits.
* `Submodule.isCorrectable_localOp_of_isCorrectable_pauliOp`: correcting the Pauli errors of
  weight at most `t` implies correcting every family of operators each acting on at most `t`
  qubits.

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, *Quantum error correction via codes
  over GF(4)*, IEEE Transactions on Information Theory 44 (1998), §2, p. 3; arXiv:quant-ph/9608006.
* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), Theorem 2, p. 4;
  arXiv:0904.2557.
-/

public section

open Matrix

open scoped Kronecker

namespace Finset

open TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator `x ⊗ 1` on the qubits indexed by `ι`, acting as the operator `x` on the qubits of
`A` and as the identity on the other qubits. It is the inclusion
`TauCeti.QuantumSpin.inclusion` of the local algebra of `A` into that of the whole register. -/
noncomputable def localOp (A : Finset ι) :
    Matrix (A → ZMod 2) (A → ZMod 2) ℂ →⋆ₐ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (reindexStarAlgEquiv ℂ ℂ univConfigEquiv).toStarAlgHom.comp
    (QuantumSpin.inclusion (Finset.subset_univ A))

/-- Reindexing `A.localOp x` back along `TauCeti.univConfigEquiv` recovers
`TauCeti.QuantumSpin.inclusion (Finset.subset_univ A) x`. -/
theorem submatrix_localOp_univConfigEquiv (A : Finset ι)
    (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    (A.localOp x).submatrix univConfigEquiv univConfigEquiv =
      QuantumSpin.inclusion (Finset.subset_univ A) x := by
  simp [localOp, coe_reindexStarAlgEquiv, reindex_apply]

/-- The entries of `x ⊗ 1`: the entry in row `s` and column `t` is `x (s|_A) (t|_A)` when `s` and
`t` agree outside `A`, and `0` otherwise. -/
theorem localOp_apply (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ)
    (s t : ι → ZMod 2) :
    A.localOp x s t = if ∀ i ∉ A, s i = t i then x (A.restrict s) (A.restrict t) else 0 := by
  simp only [localOp, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    coe_reindexStarAlgEquiv, reindex_apply, submatrix_apply, QuantumSpin.inclusion_apply,
    restrict₂_univConfigEquiv_symm, univConfigEquiv_symm_apply]
  exact if_congr ⟨fun h i hi ↦ h ⟨i, Finset.mem_univ i⟩ hi, fun h i hi ↦ h i hi⟩ rfl rfl

/-- Splitting a configuration of the register into its restrictions to `A` and to the complement
of `A`, the operator `x ⊗ 1` is the Kronecker product `x ⊗ₖ 1`. -/
theorem reindex_localOp (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    reindex (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2)
      (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2) (A.localOp x) = x ⊗ₖ 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have hres (u : A → ZMod 2) (w : {i // i ∉ A} → ZMod 2) :
      A.restrict ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm (u, w)) = u := by
    funext i
    simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  rw [reindex_apply, submatrix_apply, localOp_apply, hres, hres]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h i hi ↦ ?_⟩ rfl rfl
  · simpa [Equiv.piEquivPiSubtypeProd_symm_apply, i.property] using h i i.property
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, h]

/-- For regions `A ⊆ B`, the operator `x ⊗ 1` on the register is also the operator
`(x ⊗ 1) ⊗ 1`, first extended from `A` to `B`. -/
@[simp]
theorem localOp_inclusion {A B : Finset ι} (h : A ⊆ B) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    B.localOp (QuantumSpin.inclusion h x) = A.localOp x := by
  simp only [localOp, StarAlgHom.comp_apply, QuantumSpin.inclusion_inclusion]

/-- The conjugate transpose of `x ⊗ 1` is `xᴴ ⊗ 1`. -/
@[simp]
theorem conjTranspose_localOp (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    (A.localOp x)ᴴ = A.localOp xᴴ := by
  simp only [← star_eq_conjTranspose, map_star]

/-- The operator `x ⊗ 1` determines `x`. -/
theorem localOp_injective (A : Finset ι) : Function.Injective A.localOp :=
  (reindexStarAlgEquiv ℂ ℂ univConfigEquiv).injective.comp
    (QuantumSpin.inclusion_injective (Finset.subset_univ A))

/-- A Pauli operator `X(a) Z(b)` whose labels vanish outside `A` is the operator `x ⊗ 1` for `x`
the Pauli operator `X(a|_A) Z(b|_A)` on the qubits of `A`. -/
theorem localOp_pauliOp {A : Finset ι} {a b : ι → ZMod 2} (ha : ∀ i ∉ A, a i = 0)
    (hb : ∀ i ∉ A, b i = 0) :
    A.localOp (pauliOp (A.restrict a) (A.restrict b)) = pauliOp a b := by
  ext s t
  have hdot : A.restrict b ⬝ᵥ A.restrict t = b ⬝ᵥ t := by
    simp only [dotProduct, Finset.restrict]
    rw [Finset.sum_coe_sort A fun i ↦ b i * t i]
    exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [hb i hi]
  have hcond : ((∀ i ∉ A, s i = t i) ∧ A.restrict s = A.restrict t + A.restrict a) ↔
      s = t + a := by
    refine ⟨fun ⟨hoff, hA⟩ ↦ funext fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ A
      · simpa using congr_fun hA ⟨i, hi⟩
      · simp [hoff i hi, ha i hi]
    · rintro rfl
      exact ⟨fun i hi ↦ by simp [ha i hi], rfl⟩
  rw [localOp_apply, pauliOp_apply, pauliOp_apply, ← ite_and, hdot]
  exact if_congr hcond rfl rfl

/-- The operators `x ⊗ 1` acting only on the qubits of `A` are exactly the linear combinations of
the Pauli operators `X(a) Z(b)` whose labels `a` and `b` vanish outside `A`. -/
theorem range_localOp (A : Finset ι) :
    Set.range A.localOp = Submodule.span ℂ
      ((fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0}) := by
  have hgen : Set.range (fun v : (A → ZMod 2) × (A → ZMod 2) ↦ A.localOp (pauliOp v.1 v.2)) =
      (fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0} := by
    ext M
    constructor
    · rintro ⟨v, rfl⟩
      have h0 (c : A → ZMod 2) : ∀ i ∉ A, Function.updateFinset (0 : ι → ZMod 2) A c i = 0 :=
        fun i hi ↦ Function.updateFinset_apply_of_notMem hi
      refine ⟨(Function.updateFinset (0 : ι → ZMod 2) A v.1, Function.updateFinset 0 A v.2),
        fun i hi ↦ ⟨h0 _ i hi, h0 _ i hi⟩, ?_⟩
      simp only [← localOp_pauliOp (h0 v.1) (h0 v.2), Function.restrict_updateFinset]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(A.restrict v.1, A.restrict v.2),
        localOp_pauliOp (fun i hi ↦ (hv i hi).1) fun i hi ↦ (hv i hi).2⟩
  have hmap := Submodule.map_span A.localOp.toAlgHom.toLinearMap
    (Set.range fun v : (A → ZMod 2) × (A → ZMod 2) ↦ pauliOp v.1 v.2)
  rw [span_pauliOp_eq_top, ← LinearMap.range_eq_map, ← Set.range_comp] at hmap
  rw [← hgen]
  exact (LinearMap.coe_range _).symm.trans (congrArg SetLike.coe hmap)

/-- An operator acting only on the qubits of `A` is a linear combination of the Pauli operators
`X(a) Z(b)` whose labels `a` and `b` vanish outside `A`. -/
theorem localOp_mem_span_pauliOp (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    A.localOp x ∈ Submodule.span ℂ
      ((fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0}) := by
  rw [← SetLike.mem_coe, ← range_localOp]
  exact Set.mem_range_self x

section CoarseGraining

variable {L : Type*} [DecidableEq L]

/-- The qubit subregion of `↥Λ × κ` corresponding to composite sites `A ⊆ Λ`. -/
def coarseSubregion {κ : Type*} [Fintype κ] (Λ A : Finset L) : Finset (↥Λ × κ) :=
  A.subtype (· ∈ Λ) ×ˢ (Finset.univ : Finset κ)

/-- The defining formula for `Finset.coarseSubregion`. -/
theorem coarseSubregion_def {κ : Type*} [Fintype κ] (Λ A : Finset L) :
    Λ.coarseSubregion A (κ := κ) = A.subtype (· ∈ Λ) ×ˢ (Finset.univ : Finset κ) :=
  (rfl)

/-- Equivalence identifying configurations on `Λ.coarseSubregion A` with composite-site
configurations on `A`. -/
def coarseSubregionEquiv {κ S : Type*} [Fintype κ] {Λ A : Finset L} (hA : A ⊆ Λ) :
    (↥(Λ.coarseSubregion A (κ := κ)) → S) ≃ (↥A → κ → S) :=
  let e1 : ↥(Λ.coarseSubregion A (κ := κ)) ≃ {p : ↥Λ × κ // p.1 ∈ A.subtype (· ∈ Λ)} :=
    Equiv.subtypeEquivRight fun _ => by simp [coarseSubregion]
  let e2 : {p : ↥Λ × κ // p.1 ∈ A.subtype (· ∈ Λ)} ≃ {i : ↥Λ // i ∈ A.subtype (· ∈ Λ)} × κ :=
    Equiv.prodSubtypeFstEquivSubtypeProd
  let e3 : {i : ↥Λ // i ∈ A.subtype (· ∈ Λ)} ≃ ↥A :=
    (Equiv.subtypeEquivRight fun (_ : ↥Λ) => Finset.mem_subtype).trans
      (Equiv.subtypeSubtypeEquivSubtype fun {x : L} (hx : x ∈ A) => hA hx)
  let eIdx : ↥(Λ.coarseSubregion A (κ := κ)) ≃ ↥A × κ :=
    (e1.trans e2).trans (e3.prodCongr (.refl κ))
  (eIdx.arrowCongr (.refl S)).trans (Equiv.curry ↥A κ S)

/-- Evaluating `Finset.coarseSubregionEquiv` reads the value at the corresponding pair `(a, k)`. -/
@[simp]
theorem coarseSubregionEquiv_apply {κ S : Type*} [Fintype κ] {Λ A : Finset L} (hA : A ⊆ Λ)
    (f : ↥(Λ.coarseSubregion A (κ := κ)) → S) (a : ↥A) (k : κ) :
    coarseSubregionEquiv hA f a k =
      f ⟨(⟨a.val, hA a.property⟩, k), by simp [coarseSubregion, a.property]⟩ :=
  (rfl)

/-- Evaluating `(Finset.coarseSubregionEquiv hA).symm` reads the value at the corresponding site
and internal index. -/
@[simp]
theorem coarseSubregionEquiv_symm_apply {κ S : Type*} [Fintype κ] {Λ A : Finset L} (hA : A ⊆ Λ)
    (g : ↥A → κ → S) (p : ↥(Λ.coarseSubregion A (κ := κ))) :
    (coarseSubregionEquiv hA).symm g p =
      g ⟨p.val.1.val, by simpa [coarseSubregion] using p.property⟩ p.val.2 :=
  (rfl)

/-- Embedding a local operator on composite `κ`-qubit sites `A ⊆ Λ` into `↥Λ × κ`. -/
theorem submatrix_localOp_coarse_eq_inclusion {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Λ A : Finset L} (hA : A ⊆ Λ) (O : Matrix (↥A → κ → ZMod 2) (↥A → κ → ZMod 2) ℂ) :
    ((Λ.coarseSubregion A (κ := κ)).localOp
      (O.submatrix (coarseSubregionEquiv hA) (coarseSubregionEquiv hA))).submatrix
      (Equiv.curry ↥Λ κ (ZMod 2)).symm (Equiv.curry ↥Λ κ (ZMod 2)).symm =
      QuantumSpin.inclusion hA O := by
  ext σ τ
  simp only [submatrix_apply, Finset.localOp_apply, QuantumSpin.inclusion_apply,
    Equiv.curry_symm_apply]
  have hcond : (∀ p : ↥Λ × κ, p ∉ Λ.coarseSubregion A → σ p.1 p.2 = τ p.1 p.2) ↔
      ∀ i : ↥Λ, (i : L) ∉ A → σ i = τ i := by
    constructor
    · intro H i hi; funext k
      exact H (i, k) fun hm => by simp [coarseSubregion, hi] at hm
    · intro H ⟨i, k⟩ hp
      have hi : (i : L) ∉ A := fun hiA => hp (by simp [coarseSubregion, hiA])
      exact congrFun (H i hi) k
  have hres (ξ : ↥Λ → κ → ZMod 2) :
      coarseSubregionEquiv hA ((Λ.coarseSubregion A).restrict (Function.uncurry ξ)) =
      Finset.restrict₂ (π := fun _ => κ → ZMod 2) hA ξ := by
    funext a k
    simp only [coarseSubregionEquiv_apply, Function.uncurry_apply_pair,
      Finset.restrict, Finset.restrict₂]
  refine if_congr hcond ?_ rfl
  rw [hres, hres]

/-- A Pauli operator whose support projects into `A ⊆ Λ` lifts under
`(Equiv.curry ↥Λ κ (ZMod 2)).symm` to a site-local operator on `A`. -/
theorem exists_inclusion_eq_pauliOp_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Λ A : Finset L} (hAsub : A ⊆ Λ) (a b : ↥Λ × κ → ZMod 2)
    (hS : ∀ p : ↥Λ × κ, a p ≠ 0 ∨ b p ≠ 0 → p.1.val ∈ A) :
    ∃ O_site : Matrix (↥A → κ → ZMod 2) (↥A → κ → ZMod 2) ℂ,
      QuantumSpin.inclusion hAsub O_site =
        (pauliOp a b).submatrix
          (Equiv.curry ↥Λ κ (ZMod 2)).symm (Equiv.curry ↥Λ κ (ZMod 2)).symm := by
  let B := Λ.coarseSubregion A (κ := κ)
  let eA := coarseSubregionEquiv hAsub (κ := κ) (S := ZMod 2)
  let O_site := (pauliOp (B.restrict a) (B.restrict b)).submatrix eA.symm eA.symm
  refine ⟨O_site, ?_⟩
  rw [← submatrix_localOp_coarse_eq_inclusion hAsub O_site]
  have hsub : O_site.submatrix eA eA = pauliOp (B.restrict a) (B.restrict b) := by
    ext σ τ; simp [O_site]
  rw [hsub, Finset.localOp_pauliOp
    (fun p hp => by_contra fun ha => hp (by simp [coarseSubregion, hS p (Or.inl ha)]))
    (fun p hp => by_contra fun hb => hp (by simp [coarseSubregion, hS p (Or.inr hb)]))]

end CoarseGraining

end Finset

namespace Submodule

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {t : ℕ}

/-- A code that detects every Pauli error of weight at most `t` detects every operator acting only
on a set of at most `t` qubits. -/
theorem DetectsUpTo.isDetectable_localOp (hQ : Q.DetectsUpTo t) {A : Finset ι}
    (hA : A.card ≤ t) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    Q.IsDetectable (A.localOp x) := by
  refine mem_detectableOperators.1 <|
    (span_le (p := Q.detectableOperators)).2 ?_ (A.localOp_mem_span_pauliOp x)
  rintro _ ⟨v, hv, rfl⟩
  exact mem_detectableOperators.2 <|
    detectsUpTo_iff.1 hQ v.1 v.2 ((TauCeti.pauliWeight_le_card_of_forall_notMem hv).trans hA)

/-- A code that corrects every Pauli error of weight at most `t` corrects every family of operators
each acting only on a set of at most `t` qubits. -/
theorem isCorrectable_localOp_of_isCorrectable_pauliOp
    (hQ : Q.IsCorrectable
      (fun v : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} ↦
        TauCeti.pauliOp v.val.1 v.val.2))
    {A : κ → Finset ι} (hA : ∀ k, (A k).card ≤ t)
    (x : ∀ k, Matrix (A k → ZMod 2) (A k → ZMod 2) ℂ) :
    Q.IsCorrectable fun k ↦ (A k).localOp (x k) := by
  rw [isCorrectable_pauliOp_iff] at hQ
  refine isCorrectable_iff_isDetectable.2 fun k l ↦ ?_
  have hcard : (A k ∪ A l).card ≤ 2 * t :=
    (Finset.card_union_le _ _).trans (by have := hA k; have := hA l; omega)
  rw [Finset.conjTranspose_localOp,
    ← Finset.localOp_inclusion (Finset.subset_union_left : A k ⊆ A k ∪ A l),
    ← Finset.localOp_inclusion (Finset.subset_union_right : A l ⊆ A k ∪ A l), ← map_mul]
  exact hQ.isDetectable_localOp hcard _

end Submodule

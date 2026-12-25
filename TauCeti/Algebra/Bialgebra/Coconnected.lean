/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Flag.Induction
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
import TauCeti.LinearAlgebra.TensorProduct.Directed

/-!
# Coconnected bialgebras

A bialgebra `H` over a commutative ring `R` is *coconnected* when it has an increasing exhaustive
filtration `F 0 ⊆ F 1 ⊆ ⋯` by submodules, starting at the scalars `F 0 = R ∙ 1`, such that the
comultiplication sends `F n` into the sum of the `F i ⊗ F j` with `i + j ≤ n` (Milne,
*Algebraic Groups*, Definition 14.4). The polynomial ring `k[x]` of the additive group, filtered by
degree, is the basic example: `Δ(xⁿ) = ∑ (n choose i) xⁱ ⊗ xⁿ⁻ⁱ`.

Over a field, coconnectedness is the coalgebra form of unipotence: a bialgebra is coconnected
exactly when every nonzero comodule has a nonzero fixed vector, that is, a vector `v` with
coaction `v ↦ v ⊗ 1` (Milne, Theorem 14.5, (a) ⇔ (c)). For the coordinate Hopf algebra of an
affine group this says that the group is unipotent; that translation is made in
`TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected`. Unlike the fixed-vector condition,
coconnectedness visibly passes to quotient coalgebras, which is how closed subgroups of unipotent
groups are seen to be unipotent.

## Main declarations

* `TauCeti.Bialgebra.IsCoconnected`: coconnected bialgebras.
* `TauCeti.Bialgebra.IsCoconnected.of_surjective`: the image of a coconnected bialgebra under a
  surjective coalgebra map preserving `1` is coconnected.
* `TauCeti.Bialgebra.IsCoconnected.hasNonzeroFixedVector`: over a field, every nonzero comodule
  over a coconnected bialgebra has a nonzero fixed vector.
* `TauCeti.Bialgebra.isCoconnected_of_forall_hasNonzeroFixedVector`: over a field, a bialgebra all
  of whose nonzero finite-dimensional comodules have a nonzero fixed vector is coconnected.
* `TauCeti.Bialgebra.isCoconnected_iff_forall_hasNonzeroFixedVector`: the resulting equivalence.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definition 14.4 and Theorem 14.5, p. 281.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §8.3.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Bialgebra

open Comodule

universe u v w

section Definition

variable (R : Type u) (H : Type v) [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- A bialgebra `H` over `R` is **coconnected** when it has an increasing exhaustive filtration
`F 0 ⊆ F 1 ⊆ ⋯` by submodules with `F 0` the scalars `R ∙ 1`, written `1 : Submodule R H`, such
that the comultiplication sends `F n` into the sum of the images of the `F i ⊗ F j` with
`i + j ≤ n`, written `tensorFiltration F F n`. -/
def IsCoconnected : Prop :=
  ∃ F : ℕ → Submodule R H, Monotone F ∧ F 0 = 1 ∧ ⨆ n, F n = ⊤ ∧
    ∀ n, (F n).map (Coalgebra.comul (R := R) (A := H)) ≤ tensorFiltration F F n

/-- The defining characterization of a coconnected bialgebra. -/
theorem isCoconnected_iff :
    IsCoconnected R H ↔ ∃ F : ℕ → Submodule R H, Monotone F ∧ F 0 = 1 ∧ ⨆ n, F n = ⊤ ∧
      ∀ n, (F n).map (Coalgebra.comul (R := R) (A := H)) ≤ tensorFiltration F F n :=
  Iff.rfl

end Definition

section Surjective

variable {R : Type u} {H : Type v} {K : Type w} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [Bialgebra R K]

/-- **Quotient coalgebras of coconnected bialgebras are coconnected.** If `f : H → K` is a
surjective morphism of coalgebras with `f 1 = 1` and `H` is coconnected, then so is `K`. The map
need not be multiplicative. -/
theorem IsCoconnected.of_surjective (hH : IsCoconnected R H) (f : H →ₗc[R] K)
    (hf : Function.Surjective f) (h1 : f 1 = 1) : IsCoconnected R K := by
  obtain ⟨F, hmono, h0, htop, hΔ⟩ := hH
  -- The images of a filtration of `H` filter `K`.
  refine ⟨fun n ↦ (F n).map f.toLinearMap, fun a b hab ↦ Submodule.map_mono (hmono hab), ?_, ?_,
    fun n ↦ ?_⟩
  · simp [h0, Submodule.one_eq_span, Submodule.map_span, h1]
  · rw [← Submodule.map_iSup, htop, Submodule.map_top, LinearMap.range_eq_top]
    exact hf
  · rw [← Submodule.map_comp, ← f.map_comp_comul, Submodule.map_comp,
      Submodule.map_le_iff_le_comap]
    exact (hΔ n).trans (tensorFiltration_le_comap_map (fun _ ↦ Submodule.le_comap_map _ _)
      (fun _ ↦ Submodule.le_comap_map _ _) n)

end Surjective

/-! ### Fixed vectors of comodules over a coconnected bialgebra -/

section FixedVector

variable {R : Type u} {H : Type v} {M : Type w} [CommRing R] [Ring H] [Bialgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M]

/-- The bottom of the filtration: a vector whose coaction lies in `M ⊗ (R ∙ 1)`, that is, vanishes
in `M ⊗ (H ⧸ R ∙ 1)`, is fixed. -/
private theorem coact_eq_tmul_one_of_lTensor_mkQ_coact_eq_zero {P : Submodule R H} (hP : P = 1)
    {m : M} (hm : P.mkQ.lTensor M (coact (R := R) (C := H) m) = 0) :
    coact (R := R) (C := H) m = m ⊗ₜ[R] (1 : H) := by
  subst hP
  have hex : Function.Exact ((Algebra.linearMap R H).lTensor M)
      ((1 : Submodule R H).mkQ.lTensor M) := by
    rw [Submodule.one_eq_range]
    exact lTensor_exact M (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  obtain ⟨t, ht⟩ := (hex _).mp hm
  -- The counit recovers `t` from `coact m`, and `m ⊗ 1` from the counit law.
  have hcounit : Coalgebra.counit ∘ₗ Algebra.linearMap R H = LinearMap.id := by
    ext
    simp
  have ht' : t = m ⊗ₜ[R] (1 : R) := by
    rw [← lTensor_counit_coact (C := H), ← ht, ← LinearMap.lTensor_comp_apply, hcounit,
      LinearMap.lTensor_id, LinearMap.id_apply]
  rw [← ht, ht', LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]

end FixedVector

section Field

variable {k : Type u} {H : Type v} {M : Type w} [Field k] [Ring H] [Bialgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- The filtration step: if no nonzero vector has coaction in `M ⊗ F n`, then none has coaction in
`M ⊗ F (n + 1)`. -/
private theorem eq_zero_of_lTensor_mkQ_succ_coact_eq_zero {F : ℕ → Submodule k H}
    (hmono : Monotone F)
    (hΔ : ∀ n, (F n).map (Coalgebra.comul (R := k) (A := H)) ≤ tensorFiltration F F n) (n : ℕ)
    (hinj : Function.Injective ((F n).mkQ.lTensor M ∘ₗ coact (R := k) (C := H) (M := M)))
    {m : M} (hm : (F (n + 1)).mkQ.lTensor M (coact (R := k) (C := H) m) = 0) : m = 0 := by
  let ψ : H →ₗ[k] (H ⧸ F n) ⊗[k] (H ⧸ F n) :=
    TensorProduct.map (F n).mkQ (F n).mkQ ∘ₗ Coalgebra.comul
  -- `ψ` kills `F (n + 1)`: in `F i ⊗ F j` with `i + j ≤ n + 1`, either `i ≤ n` or `j ≤ n`.
  have hψ : F (n + 1) ≤ LinearMap.ker ψ := by
    intro x hx
    refine (tensorFiltration_le_iff
      (P := LinearMap.ker (TensorProduct.map (F n).mkQ (F n).mkQ))).mpr
      (fun i j hij a ha b hb ↦ ?_) (hΔ (n + 1) (Submodule.mem_map_of_mem hx))
    rw [LinearMap.mem_ker, TensorProduct.map_tmul, Submodule.mkQ_apply, Submodule.mkQ_apply]
    rcases Nat.lt_or_ge n i with h | h
    · rw [(Submodule.Quotient.mk_eq_zero _).mpr (hmono (by omega : j ≤ n) hb),
        TensorProduct.tmul_zero]
    · rw [(Submodule.Quotient.mk_eq_zero _).mpr (hmono h ha), TensorProduct.zero_tmul]
  -- So `(id ⊗ ψ) (coact m) = 0`, and by coassociativity this is `coact m` pushed twice to
  -- `M ⊗ (H ⧸ F n)`, an injective operation over a field.
  have h0 : ψ.lTensor M (coact (R := k) (C := H) m) = 0 := by
    rw [← (F (n + 1)).liftQ_mkQ ψ hψ, LinearMap.lTensor_comp_apply, hm, map_zero]
  have hco := lTensor_map_comp_comul_rTensor_coact (LinearMap.id : M →ₗ[k] M) (F n).mkQ
    (F n).mkQ m
  rw [LinearMap.rTensor_id, LinearMap.id_apply, h0, eq_comm, LinearEquiv.map_eq_zero_iff,
    ← LinearMap.lTensor_def] at hco
  refine hinj ((Module.Flat.rTensor_preserves_injective_linearMap (M := H ⧸ F n) _ hinj) ?_)
  rw [map_zero, map_zero]
  exact hco

/-- **Every nonzero comodule over a coconnected bialgebra has a nonzero fixed vector** (Milne,
Theorem 14.5, (c) ⇒ (a)), over a field and with no finiteness assumed. -/
theorem IsCoconnected.hasNonzeroFixedVector (hH : IsCoconnected k H) [Nontrivial M] :
    HasNonzeroFixedVector k H M := by
  obtain ⟨F, hmono, h0, htop, hΔ⟩ := hH
  by_contra hfix
  -- Without a fixed vector, no nonzero vector has coaction in any `M ⊗ F n`.
  have hinj (n : ℕ) :
      Function.Injective ((F n).mkQ.lTensor M ∘ₗ coact (R := k) (C := H) (M := M)) := by
    induction n with
    | zero =>
      refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ by_contra fun hm0 ↦
        hfix (hasNonzeroFixedVector_iff.mpr ⟨m, hm0, ?_⟩)
      exact coact_eq_tmul_one_of_lTensor_mkQ_coact_eq_zero h0 hm
    | succ n ih =>
      exact (injective_iff_map_eq_zero _).mpr fun m hm ↦
        eq_zero_of_lTensor_mkQ_succ_coact_eq_zero hmono hΔ n ih hm
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  -- But every coaction lies in some `M ⊗ F n`, as the filtration is exhaustive.
  obtain ⟨n, t, ht⟩ := TensorProduct.exists_mem_range_lTensor_subtype_of_directed F
    hmono.directed_le htop (coact (R := k) (C := H) m)
  refine hm ((injective_iff_map_eq_zero _).mp (hinj n) m ?_)
  rw [LinearMap.comp_apply, ← ht]
  exact (lTensor_exact M (LinearMap.exact_subtype_mkQ (F n))
    (Submodule.mkQ_surjective _)).apply_apply_eq_zero t

/-! ### The filtration by entries of unitriangular coefficient matrices -/

variable (k H) in
/-- The entries `X i j` with `j ≤ i + n` of the upper-unitriangular coefficient matrices `X` of the
finite-dimensional subcomodules of the regular comodule. -/
private def unitriangularEntrySet (n : ℕ) : Set H :=
  {x | ∃ (S : Subcomodule k H H) (m : ℕ) (b : Module.Basis (Fin m) k S),
    (coefficientMatrix (C := H) b).IsUpperUnitriangular ∧
      ∃ i j : Fin m, (j : ℕ) ≤ i + n ∧ coefficientMatrix (C := H) b i j = x}

variable (k H) in
/-- The scalars together with the span of the entries at distance at most `n` above the diagonal
of the upper-unitriangular coefficient matrices. -/
private def unitriangularEntryFiltration (n : ℕ) : Submodule k H :=
  1 ⊔ Submodule.span k (unitriangularEntrySet k H n)

/-- An entry at distance at most `n` above the diagonal lies in the `n`-th step. -/
private theorem coefficientMatrix_mem_unitriangularEntryFiltration {S : Subcomodule k H H} {m : ℕ}
    (b : Module.Basis (Fin m) k S) (hb : (coefficientMatrix (C := H) b).IsUpperUnitriangular)
    {i j : Fin m} {n : ℕ} (hij : (j : ℕ) ≤ i + n) :
    coefficientMatrix (C := H) b i j ∈ unitriangularEntryFiltration k H n :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨S, m, b, hb, i, j, hij, rfl⟩)

/-- Every step of the filtration by entries contains `1`. -/
private theorem one_mem_unitriangularEntryFiltration (n : ℕ) :
    (1 : H) ∈ unitriangularEntryFiltration k H n :=
  Submodule.mem_sup_left (Submodule.one_le.mp le_rfl)

/-- The filtration by entries is increasing. -/
private theorem unitriangularEntryFiltration_mono :
    Monotone (unitriangularEntryFiltration k H) := by
  refine fun _ _ hab ↦ sup_le_sup_left (Submodule.span_mono ?_) _
  rintro _ ⟨S, m, b, hb, i, j, hij, rfl⟩
  exact ⟨S, m, b, hb, i, j, hij.trans (Nat.add_le_add_left hab _), rfl⟩

/-- The filtration by entries starts at the scalars. -/
private theorem unitriangularEntryFiltration_zero : unitriangularEntryFiltration k H 0 = 1 := by
  -- On or below the diagonal an upper-unitriangular matrix has entries `1` and `0`.
  refine sup_eq_left.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨S, m, b, hb, i, j, hij, rfl⟩
  rcases (show (j : ℕ) ≤ i from hij).lt_or_eq with h | h
  · rw [hb.isUpperTriangular (Fin.lt_def.mpr h)]
    exact zero_mem _
  · rw [Fin.ext h, hb.apply_diag]
    exact Submodule.one_le.mp le_rfl

/-- The comultiplication respects the filtration by entries. -/
private theorem map_comul_unitriangularEntryFiltration_le (n : ℕ) :
    (unitriangularEntryFiltration k H n).map (Coalgebra.comul (R := k) (A := H)) ≤
      tensorFiltration (unitriangularEntryFiltration k H) (unitriangularEntryFiltration k H) n := by
  rw [unitriangularEntryFiltration, Submodule.map_sup, Submodule.map_span, Submodule.one_eq_span,
    Submodule.map_span, ← Submodule.span_union, Submodule.span_le]
  rintro _ (⟨_, rfl, rfl⟩ | ⟨_, ⟨S, m, b, hb, i, j, hij, rfl⟩, rfl⟩)
  · rw [Bialgebra.comul_one]
    exact one_mem_tensorFiltration (one_mem_unitriangularEntryFiltration 0)
      (one_mem_unitriangularEntryFiltration 0) n
  · -- In `Δ(X i j) = ∑ X i l ⊗ X l j` a nonzero term has `i ≤ l ≤ j`, and the two distances from
    -- the diagonal add up to that of `X i j`.
    rw [comul_coefficientMatrix_eq_sum]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rcases lt_or_ge l i with hl | hl
    · rw [hb.isUpperTriangular hl, TensorProduct.zero_tmul]
      exact zero_mem _
    · have hil : (i : ℕ) ≤ l := Fin.le_def.mp hl
      rcases Nat.lt_or_ge (i + n) l with hln | hln
      · rw [hb.isUpperTriangular (Fin.lt_def.mpr (hij.trans_lt hln)), TensorProduct.tmul_zero]
        exact zero_mem _
      · exact tmul_mem_tensorFiltration (i := l - i) (j := n - (l - i)) (by omega)
          (coefficientMatrix_mem_unitriangularEntryFiltration b hb (Nat.add_sub_cancel' hil).ge)
          (coefficientMatrix_mem_unitriangularEntryFiltration b hb (by omega))

/-- **Fixed vectors make a bialgebra coconnected** (Milne, Theorem 14.5, (a) ⇒ (c)). Over a
field, if every nonzero finite-dimensional comodule over the bialgebra `H`, in the universe of
`H`, has a nonzero fixed vector, then `H` is coconnected. -/
theorem isCoconnected_of_forall_hasNonzeroFixedVector
    (h : ∀ (V : Type v) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
      [Nontrivial V], HasNonzeroFixedVector k H V) : IsCoconnected k H := by
  -- The entries at distance at most `n` above the diagonal of the upper-unitriangular coefficient
  -- matrices of finite-dimensional subcomodules of the regular comodule span the `n`-th step of a
  -- filtration, and every element of `H` is a combination of such entries.
  refine ⟨unitriangularEntryFiltration k H, unitriangularEntryFiltration_mono,
    unitriangularEntryFiltration_zero, eq_top_iff.mpr fun x _ ↦ ?_,
    map_comul_unitriangularEntryFiltration_le⟩
  obtain ⟨S, hS, hx⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) (M := H) x
  -- `↥S` and `↥S.toSubmodule` subtype the same carrier, so `hS` is finite-dimensionality of `S`.
  have : FiniteDimensional k S := hS
  obtain ⟨m, b, hb⟩ := exists_basis_coefficientMatrix_isUpperUnitriangular_of_fixed_vectors
    (M := S) h
  refine Submodule.mem_iSup_of_mem m (b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem
    (fun i j ↦ coefficientMatrix_mem_unitriangularEntryFiltration b hb ?_)
    (S.toSubmodule_le_matrixCoefficientSubmodule hx))
  exact (Nat.le_add_left _ _).trans' j.isLt.le

/-- **Coconnectedness by fixed vectors** (Milne, Theorem 14.5, (a) ⇔ (c)). A bialgebra `H` over a
field is coconnected exactly when every nonzero finite-dimensional `H`-comodule, in the universe
of `H`, has a nonzero fixed vector. -/
theorem isCoconnected_iff_forall_hasNonzeroFixedVector :
    IsCoconnected k H ↔
      ∀ (V : Type v) [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
        [Nontrivial V], HasNonzeroFixedVector k H V :=
  ⟨fun hH _ _ _ _ _ _ ↦ hH.hasNonzeroFixedVector, isCoconnected_of_forall_hasNonzeroFixedVector⟩

end Field

end Bialgebra

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
import TauCeti.LinearAlgebra.CliffordAlgebra.VectorCommutator

/-!
# Conjugation by an even Clifford unit has determinant one on vectors

Let `Q` be a quadratic form on a module `M` over a commutative ring `R`. If `g` is an
even unit of `C(Q)` and `f` is an endomorphism of `M` with `ι(f(m)) = g ι(m) g⁻¹`, then `det f = 1`
(`CliffordAlgebra.det_eq_one_of_mem_even_of_forall_ι_eq_conj`). Nothing is assumed of `Q` or
of `2`. The content is the case of a finite free module, of any rank; otherwise the determinant is
one by convention.

## Proof

Fix a basis `b` of `M` (finite free), with `l` elements. Reading off the top exterior degree gives a
linear form `τ : C(Q) → R` such that `τ(ι(v₁) ⋯ ι(v_l)) = det_b(v₁, …, v_l)` and `τ` vanishes on
every contraction `d ⌋ x`. Since `ι(v) x - α(x) ι(v)` is a contraction
(`CliffordAlgebra.contractLeft_polarBilin`), `τ(ι(v) x) = τ(α(x) ι(v))`, and hence `τ(a x) = τ(x a)`
for every even `a`. So `τ(g x g⁻¹) = τ(x)`, and for `x = ι(b₁) ⋯ ι(b_l)` the two sides are
`det_b(f(b₁), …, f(b_l)) = det f` and `1`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the vector action of the special
  Clifford group, which lands in the special orthogonal group.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An exterior product, as a product of a mapped list. -/
private theorem ιMulti_eq_prod_map_ι {n : ℕ} (v : Fin n → M) :
    ExteriorAlgebra.ιMulti R n v = ((List.ofFn v).map (ι (0 : QuadraticForm R M))).prod := by
  rw [ExteriorAlgebra.ιMulti_apply, List.map_ofFn, Function.comp_def, ExteriorAlgebra.ι]

/-- An exterior product of more vectors than the rank is zero. -/
private theorem prod_map_ι_zero_eq_zero {l : ℕ} (b : Module.Basis (Fin l) R M) {L : List M}
    (hL : l < L.length) : (L.map (ι (0 : QuadraticForm R M))).prod = 0 := by
  have h : ExteriorAlgebra.ιMulti R L.length (M := M) = 0 := by
    refine b.ext_alternating fun v hv ↦ ?_
    have := Fintype.card_le_of_injective v hv
    simp only [Fintype.card_fin] at this
    omega
  have h' := DFunLike.congr_fun h L.get
  rwa [ιMulti_eq_prod_map_ι, List.ofFn_get] at h'

/-- The top-degree coefficient with respect to a basis: a linear form which is the determinant on
products of `l = rank M` vectors and vanishes on contractions. -/
private theorem exists_topCoefficient {l : ℕ} (b : Module.Basis (Fin l) R M)
    (Q : QuadraticForm R M) :
    ∃ τ : CliffordAlgebra Q →ₗ[R] R,
      (∀ v : Fin l → M, τ ((List.ofFn v).map (ι Q)).prod = b.det v) ∧
        ∀ (d : Module.Dual R M) (x : CliffordAlgebra Q), τ (contractLeft d x) = 0 := by
  have := Module.Free.of_basis b
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (-Q)
  have hB : B.toQuadraticMap = 0 - Q := hB.trans (zero_sub Q).symm
  let F : ∀ i, M [⋀^Fin i]→ₗ[R] R := fun i ↦
    if h : i = l then b.det.domDomCongr (finCongr h.symm) else 0
  let τ₀ : ExteriorAlgebra R M →ₗ[R] R := ExteriorAlgebra.liftAlternating F
  have hτ₀ (L : List M) : τ₀ (L.map (ι (0 : QuadraticForm R M))).prod = F L.length L.get := by
    rw [← ExteriorAlgebra.liftAlternating_apply_ιMulti F, ιMulti_eq_prod_map_ι, List.ofFn_get]
  -- `τ₀` kills products of fewer than `l` vectors
  have hlow {k : ℕ} (hk : k < l) {x : ExteriorAlgebra R M}
      (hx : x ∈ filtration (0 : QuadraticForm R M) k) : τ₀ x = 0 := by
    have h : filtration (0 : QuadraticForm R M) k ≤ LinearMap.ker τ₀ :=
      (filtration_le_iff _).mpr fun L hL ↦ by
        rw [LinearMap.mem_ker, hτ₀]
        simp [F, (hL.trans_lt hk).ne]
    exact LinearMap.mem_ker.mp (h hx)
  refine ⟨τ₀ ∘ₗ changeForm hB, fun v ↦ ?_, fun d x ↦ ?_⟩
  · have hv : τ₀ ((List.ofFn v).map (ι (0 : QuadraticForm R M))).prod = b.det v := by
      rw [← ιMulti_eq_prod_map_ι, ExteriorAlgebra.liftAlternating_apply_ιMulti]
      simp [F]
    rw [LinearMap.comp_apply, ← hv, ← sub_eq_zero, ← map_sub]
    cases l with
    | zero => simp
    | succ l =>
      exact hlow (Nat.lt_succ_self l)
        (changeForm_prod_map_ι_sub_prod_map_ι_mem_filtration Q hB _ (by simp))
  · rw [LinearMap.comp_apply, changeForm_contractLeft]
    generalize changeForm hB x = y
    have h : ⨆ k, filtration (0 : QuadraticForm R M) k ≤
        LinearMap.ker (τ₀ ∘ₗ contractLeft d) := by
      refine iSup_le fun k ↦ (filtration_le_iff _).mpr fun L _ ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      rcases lt_or_ge l L.length with hl | hl
      · rw [prod_map_ι_zero_eq_zero b hl, map_zero, map_zero]
      · cases l with
        | zero => rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]; simp
        | succ l =>
          exact hlow (Nat.lt_succ_self l)
            (contractLeft_mem_filtration_succ _ d (prod_map_ι_mem_filtration _ hl))
    rw [iSup_filtration_eq_top] at h
    exact LinearMap.mem_ker.mp (h (Submodule.mem_top (x := y)))

/-- A linear form which vanishes on contractions is symmetric against even elements. -/
private theorem apply_mul_comm_of_mem_even {Q : QuadraticForm R M} {τ : CliffordAlgebra Q →ₗ[R] R}
    (hτ : ∀ (d : Module.Dual R M) (x : CliffordAlgebra Q), τ (contractLeft d x) = 0)
    {a : CliffordAlgebra Q} (ha : a ∈ even Q) (x : CliffordAlgebra Q) : τ (a * x) = τ (x * a) := by
  have hι (v : M) (x : CliffordAlgebra Q) : τ (ι Q v * x) = τ (involute x * ι Q v) := by
    rw [← sub_eq_zero, ← map_sub, ← contractLeft_polarBilin, hτ]
  induction a, ha using even_induction generalizing x with
  | algebraMap r => rw [Algebra.commutes]
  | add a a' _ _ h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
  | ι_mul_ι_mul v w a _ h =>
    have h1 : involute (ι Q w * (a * x)) * ι Q v = -(ι Q w * (involute (a * x) * ι Q v)) := by
      rw [map_mul involute, involute_ι, neg_mul, neg_mul, mul_assoc]
    have h2 : involute (involute (a * x) * ι Q v) * ι Q w = -(a * (x * ι Q v * ι Q w)) := by
      rw [map_mul involute, involute_involute, involute_ι, mul_neg, neg_mul]
      simp only [mul_assoc]
    rw [mul_assoc, mul_assoc, hι, h1, map_neg, hι, h2, map_neg, neg_neg, h]
    simp only [mul_assoc]

/-- **Conjugation by an even Clifford unit has determinant one on vectors**, for every quadratic
form on a module over a commutative ring. If the module has no finite basis, the determinant is
one by convention. -/
theorem det_eq_one_of_mem_even_of_forall_ι_eq_conj
    {Q : QuadraticForm R M} {g : (CliffordAlgebra Q)ˣ} (hg : (g : CliffordAlgebra Q) ∈ even Q)
    {f : M →ₗ[R] M} (hf : ∀ m, ι Q (f m) = g * ι Q m * ↑g⁻¹) : LinearMap.det f = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  by_contra hf1
  have := Module.Free.of_det_ne_one hf1
  have : Module.Finite R M :=
    not_not.mp fun h ↦ hf1 (LinearMap.det_eq_one_of_not_module_finite h f)
  let b := Module.finBasis R M
  obtain ⟨τ, hdet, hτ⟩ := exists_topCoefficient b Q
  have hconj (L : List M) : ((L.map f).map (ι Q)).prod = g * (L.map (ι Q)).prod * ↑g⁻¹ := by
    induction L with
    | nil => simp
    | cons m L h =>
      rw [List.map_cons, List.map_cons, List.prod_cons, h, hf, List.map_cons, List.prod_cons]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
  have h := hdet (f ∘ b)
  rw [← List.map_ofFn, hconj, mul_assoc, apply_mul_comm_of_mem_even hτ hg, mul_assoc,
    Units.inv_mul, mul_one, hdet, b.det_comp, b.det_self, mul_one] at h
  exact hf1 h.symm

end CliffordAlgebra

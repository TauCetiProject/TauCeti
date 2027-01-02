/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.Gram.DiscriminantIdeal
public import TauCeti.NumberTheory.Quaternion.Order.Discriminant
public import TauCeti.NumberTheory.Quaternion.Order.ReducedDiscriminant
public import TauCeti.NumberTheory.Quaternion.Order.TraceDual
public import TauCeti.RingTheory.IntegralOrder.Matrix
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
import TauCeti.Algebra.Quaternion.MatrixSplitting
-- `TauCeti.QuaternionAlgebra.oneEquivMatrix`, for the example of a split algebra.
import TauCeti.Algebra.Quaternion.Split

/-!
# Maximal orders and the trace discriminant

Let `R` be a commutative ring with an algebra map to a field `F`, and let `I` be an `R`-submodule
of `B = ℍ[F,c₁,c₂,c₃]` on which the reduced trace pairing `(x, y) ↦ trd (x y)` takes values in
`R`, that is `I ⊆ I^♯` (`TauCeti.QuaternionAlgebra.traceDual`). Then the trace discriminant
`disc I` (`TauCeti.QuaternionAlgebra.latticeDiscr`) lies in `R`, and it is the image of the
discriminant ideal of `I` for the reduced trace form (`LinearMap.BilinForm.discrIdeal`). When
`R → F` is injective, Cramer's rule shows that this ideal multiplies the trace dual into the
lattice, `disc(I) I^♯ ⊆ I`, so such a lattice with trace discriminant `R` is its own trace dual.
For an order `O` over an integrally closed domain `R` with fraction field `F` this shows that
`disc O = R` forces `O` to be maximal: an order `Γ ⊇ O` lies in `Γ^♯ ⊆ O^♯ = O`.

In a split algebra the converse holds over a principal ideal domain. For every presentation
`e : B ≃ M₂(F)` the preimage of `M₂(R)` has trace discriminant `R`: the reduced trace is the matrix
trace, and the Gram matrix of the trace pairing on the matrix units `E₁₁, E₁₂, E₂₁, E₂₂` is a
permutation matrix of determinant `-1` (`TauCeti.gramDet_traceBilinForm_single`). Over a
principal ideal domain the maximal orders of `M₂(F)` are the conjugates `g M₂(R) g⁻¹`
(`TauCeti.IntegralOrder.isMaximalOrder_iff_exists_eq_map_innerAut_bot_matrix`), so every maximal
order of `B` is the preimage of `M₂(R)` under some presentation. Hence an order of a split
quaternion algebra over a principal ideal domain is maximal exactly when its trace discriminant is
`R`. Since the trace discriminant is the square of the reduced discriminant, which lies in `R`, it
is also maximal exactly when its reduced discriminant is `R`. This is the split case, over a
principal ideal domain, of the criterion that an order over the ring of integers of a number field
is maximal exactly when its reduced discriminant is the discriminant of the algebra
(Voight, 15.5.5).

The splitting hypothesis cannot be dropped: in Hamilton's quaternions `ℍ[ℚ,-1,-1]` the Hurwitz
order is maximal (`TauCeti.QuaternionAlgebra.isMaximalOrder_hurwitzOrder`) with reduced
discriminant `2 ℤ` (`TauCeti.QuaternionAlgebra.latticeCubic_hurwitzOrder`), so with trace
discriminant `4 ℤ`.

## Main results

* `TauCeti.QuaternionAlgebra.latticeDiscr_eq_map_discrIdeal`: for a lattice on which the reduced
  trace pairing is integral, the trace discriminant is the image of the discriminant ideal of the
  reduced trace form; in particular it lies in `R`
  (`TauCeti.QuaternionAlgebra.latticeDiscr_le_one`).
* `TauCeti.QuaternionAlgebra.smul_mem_of_algebraMap_mem_latticeDiscr`: `disc(I) I^♯ ⊆ I`, and
  `TauCeti.QuaternionAlgebra.traceDual_eq_of_latticeDiscr_eq_one`: `I^♯ = I` if `disc I = R`.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_of_latticeDiscr_eq_one`: an order with trace
  discriminant `R` is maximal.
* `TauCeti.QuaternionAlgebra.latticeDiscr_map_bot_matrix`: for a presentation `B ≃ M₂(F)`, the
  preimage of `M₂(R)` has trace discriminant `R`.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeDiscr_eq_one`: over a principal ideal
  domain, an order of a split quaternion algebra is maximal exactly when its trace discriminant is
  `R`, and `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeCubic_eq_one`: exactly when its
  reduced discriminant is `R`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288 (2021), 15.5.3 (maximality
  in a split algebra, there over a discrete valuation ring), 15.5.5 (the maximality criterion over
  the ring of integers of a number field) and §15.6 (trace duals).
-/

public section

open Submodule Module Matrix Matrix.GeneralLinearGroup TauCeti.IntegralOrder QuaternionAlgebra
open LinearMap (BilinForm)
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] {c₁ c₂ c₃ : F}

section Lattice

variable {I : Submodule R ℍ[F,c₁,c₂,c₃]}

/-- **The trace discriminant of an integral lattice lies in `R`.** If the reduced trace pairing
takes values in `R` on `I`, so do the discriminants of the quadruples of elements of `I`. -/
theorem latticeDiscr_le_one (hI : I ≤ traceDual I) : latticeDiscr I ≤ 1 :=
  latticeDiscr_le_iff.2 fun x hx ↦ mem_one.2 <| discr_eq_gramDet x ▸
    BilinForm.exists_algebraMap_eq_gramDet (hI.trans_eq (traceDual_eq_dualSubmodule I)) hx

/-- **The trace discriminant is the discriminant ideal of the reduced trace form.** If the reduced
trace pairing takes values in `R` on `I`, the trace discriminant of `I` is the image in `F` of the
discriminant ideal `LinearMap.BilinForm.discrIdeal` of `I` for the reduced trace form. -/
theorem latticeDiscr_eq_map_discrIdeal (hI : I ≤ traceDual I) :
    latticeDiscr I =
      Submodule.map (Algebra.linearMap R F)
        (BilinForm.discrIdeal (reducedTraceForm c₁ c₂ c₃) I) := by
  have h4 : Fintype.card (Fin 4) = finrank F ℍ[F,c₁,c₂,c₃] := by
    rw [Fintype.card_fin, QuaternionAlgebra.finrank_eq_four]
  refine le_antisymm (latticeDiscr_le_iff.2 fun x hx ↦ ?_) (map_le_iff_le_comap.2 ?_)
  · obtain ⟨a, ha⟩ :=
      BilinForm.exists_algebraMap_eq_gramDet (hI.trans_eq (traceDual_eq_dualSubmodule I)) hx
    exact ⟨a, BilinForm.mem_discrIdeal_of_algebraMap_eq_gramDet h4 hx ha,
      by rw [Algebra.linearMap_apply, ha, discr_eq_gramDet]⟩
  · refine BilinForm.discrIdeal_le_iff.2 fun b hb a ha ↦ ?_
    let e : Fin 4 ≃ Fin (finrank F ℍ[F,c₁,c₂,c₃]) := Fintype.equivFinOfCardEq h4
    have hdiscr : discr (b ∘ e) = algebraMap R F a := by
      rw [ha, discr_eq_gramDet, BilinForm.gramDet_comp_equiv]
    rw [mem_comap, Algebra.linearMap_apply, ← hdiscr]
    exact discr_mem_latticeDiscr fun i ↦ hb (e i)

variable [FaithfulSMul R F]

/-- **The trace discriminant multiplies the trace dual into the lattice.** If the reduced trace
pairing takes values in `R` on `I`, then `d x ∈ I` for every `d ∈ R` whose image lies in the trace
discriminant of `I` and every `x` in the trace dual `I^♯`. The lattice need not be free. -/
theorem smul_mem_of_algebraMap_mem_latticeDiscr (hI : I ≤ traceDual I) {d : R}
    (hd : algebraMap R F d ∈ latticeDiscr I) {x : ℍ[F,c₁,c₂,c₃]} (hx : x ∈ traceDual I) :
    d • x ∈ I := by
  rw [latticeDiscr_eq_map_discrIdeal hI] at hd
  obtain ⟨a, ha, had⟩ := hd
  have hx' : d • x = a • x := by
    rw [← algebraMap_smul F d x, ← algebraMap_smul F a x, ← had, Algebra.linearMap_apply]
  rw [hx']
  rw [traceDual_eq_dualSubmodule] at hI hx
  exact BilinForm.smul_mem_of_mem_discrIdeal hI ha hx

/-- **A lattice with trace discriminant `R` is self-dual**, if the reduced trace pairing takes
values in `R` on it. -/
theorem traceDual_eq_of_latticeDiscr_eq_one (hI : I ≤ traceDual I) (h : latticeDiscr I = 1) :
    traceDual I = I :=
  le_antisymm (fun x hx ↦ one_smul R x ▸ smul_mem_of_algebraMap_mem_latticeDiscr hI
    (by rw [h]; exact mem_one.2 ⟨1, rfl⟩) hx) hI

end Lattice

section Order

variable [IsFractionRing R F] [IsIntegrallyClosed R] {Λ : Subalgebra R ℍ[F,c₁,c₂,c₃]}

/-- **The trace discriminant of an order lies in `R`**, for an integrally closed domain `R` with
fraction field `F`. -/
theorem latticeDiscr_le_one_of_isOrder (h : IsOrder F Λ) :
    latticeDiscr (Subalgebra.toSubmodule Λ) ≤ 1 :=
  latticeDiscr_le_one (toSubmodule_le_traceDual_of_isOrder h)

/-- **An order with trace discriminant `R` is maximal**, for an integrally closed domain `R` with
fraction field `F`: it is its own codifferent, which contains every order containing it. -/
theorem isMaximalOrder_of_latticeDiscr_eq_one (h : IsOrder F Λ)
    (hd : latticeDiscr (Subalgebra.toSubmodule Λ) = 1) : IsMaximalOrder F Λ :=
  ⟨h, fun _ hΓ hle ↦ Subalgebra.toSubmodule.le_iff_le.mp <|
    (toSubmodule_le_traceDual_of_isOrder hΓ).trans <|
      (traceDual_anti (Subalgebra.toSubmodule.monotone hle)).trans_eq <|
        traceDual_eq_of_latticeDiscr_eq_one (toSubmodule_le_traceDual_of_isOrder h) hd⟩

end Order

section Matrix

/-- **The trace discriminant of `M₂(R)` is `R`.** For every presentation `e : B ≃ M₂(F)` of a
quaternion algebra as a matrix algebra, the preimage under `e` of the matrices with entries in `R`
has trace discriminant `R`. -/
theorem latticeDiscr_map_bot_matrix (e : ℍ[F,c₁,c₂,c₃] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :
    latticeDiscr (Subalgebra.toSubmodule ((⊥ : Subalgebra R F).matrix.map
      (e.symm.restrictScalars R : Matrix (Fin 2) (Fin 2) F →ₐ[R] ℍ[F,c₁,c₂,c₃]))) = 1 := by
  set Λ := (⊥ : Subalgebra R F).matrix.map
      (e.symm.restrictScalars R : Matrix (Fin 2) (Fin 2) F →ₐ[R] ℍ[F,c₁,c₂,c₃])
  refine le_antisymm (latticeDiscr_le_one fun x hx ↦ mem_traceDual.2 fun y hy ↦ ?_) ?_
  · obtain ⟨M, hM, rfl⟩ := Subalgebra.mem_map.1 hx
    obtain ⟨N, hN, rfl⟩ := Subalgebra.mem_map.1 hy
    have hMN : M * N ∈ (⊥ : Subalgebra R F).matrix := Subalgebra.mul_mem _ hM hN
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_restrictScalars]
    rw [← map_mul,
      ← trace_apply_eq_reducedTrace_of_algEquiv_matrix e, AlgEquiv.apply_symm_apply, trace]
    exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mem_matrix.1 hMN i i
  · rw [Submodule.one_le]
    -- the matrix units `E₁₁, E₁₂, E₂₁, E₂₂`, indexed by `Fin 4`
    let u : Fin 4 → Matrix (Fin 2) (Fin 2) F :=
      (fun p : Fin 2 × Fin 2 ↦ single p.1 p.2 1) ∘ (finProdFinEquiv (m := 2) (n := 2)).symm
    have hu (i : Fin 4) : u i ∈ (⊥ : Subalgebra R F).matrix := by
      refine Subalgebra.mem_matrix.2 fun j k ↦ ?_
      simp only [u, Function.comp_apply, single_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    have hmem (i : Fin 4) : e.symm (u i) ∈ Subalgebra.toSubmodule Λ :=
      Subalgebra.mem_map.2 ⟨u i, hu i, rfl⟩
    have hd : discr (fun i ↦ e.symm (u i)) = -1 := by
      rw [show (-1 : F) = (-1) ^ (Fintype.card (Fin 2)).choose 2 by simp,
        ← gramDet_traceBilinForm_single F,
        ← BilinForm.gramDet_comp_equiv _ _ (finProdFinEquiv (m := 2) (n := 2)).symm,
        discr_eq_gramDet, BilinForm.gramDet_def, BilinForm.gramDet_def]
      congr 1
      ext i j
      rw [of_apply, of_apply, reducedTraceForm_apply, traceBilinForm_apply, ← map_mul,
        ← trace_apply_eq_reducedTrace_of_algEquiv_matrix e, AlgEquiv.apply_symm_apply]
    have := discr_mem_latticeDiscr (R := R) hmem
    rw [hd] at this
    simpa using neg_mem this

end Matrix

section PrincipalIdealRing

variable [IsPrincipalIdealRing R] [IsFractionRing R F] {Λ : Subalgebra R ℍ[F,c₁,c₂,c₃]}

/-- **A maximal order of a split quaternion algebra has trace discriminant `R`**, over a principal
ideal domain `R` with fraction field `F`. -/
theorem latticeDiscr_eq_one_of_isMaximalOrder (e : ℍ[F,c₁,c₂,c₃] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)
    (h : IsMaximalOrder F Λ) : latticeDiscr (Subalgebra.toSubmodule Λ) = 1 := by
  obtain ⟨g, hg⟩ :=
    isMaximalOrder_iff_exists_eq_map_innerAut_bot_matrix.1 ((isMaximalOrder_map_iff e).2 h)
  -- `Λ` is the preimage of `M₂(R)` under `e` followed by conjugation by `g⁻¹`
  let e' := e.trans (innerAut g).symm
  have hΛ : Λ = (⊥ : Subalgebra R F).matrix.map
      (e'.symm.restrictScalars R : Matrix (Fin 2) (Fin 2) F →ₐ[R] ℍ[F,c₁,c₂,c₃]) := by
    rw [← Λ.map_id, ← (e.restrictScalars R).symm_comp, ← Subalgebra.map_map, hg,
      Subalgebra.map_map]
    exact congrArg (Subalgebra.map · _) (AlgHom.ext fun M ↦ by simp [e'])
  rw [hΛ]
  exact latticeDiscr_map_bot_matrix e'

/-- **The maximality criterion in a split quaternion algebra.** Over a principal ideal domain `R`
with fraction field `F`, an order of a quaternion algebra isomorphic to `M₂(F)` is maximal exactly
when its trace discriminant is `R`. -/
theorem isMaximalOrder_iff_latticeDiscr_eq_one
    (e : ℍ[F,c₁,c₂,c₃] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) (h : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ latticeDiscr (Subalgebra.toSubmodule Λ) = 1 := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  exact ⟨latticeDiscr_eq_one_of_isMaximalOrder e, isMaximalOrder_of_latticeDiscr_eq_one h⟩

/-- **The maximality criterion in a split algebra, by the reduced discriminant.** Over a principal
ideal domain `R` with fraction field `F`, an order of a quaternion algebra isomorphic to `M₂(F)` is
maximal exactly when its reduced discriminant is the unit ideal. -/
theorem isMaximalOrder_iff_latticeCubic_eq_one
    (e : ℍ[F,c₁,c₂,c₃] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) (h : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ latticeCubic (Subalgebra.toSubmodule Λ) = 1 := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  rw [isMaximalOrder_iff_latticeDiscr_eq_one e h, latticeDiscr_eq_latticeCubic_sq_of_isOrder h]
  refine ⟨fun hsq ↦ (latticeCubic_le_one_of_isOrder h).antisymm ?_, fun h1 ↦ by rw [h1, one_pow]⟩
  calc (1 : Submodule R F) = latticeCubic (Subalgebra.toSubmodule Λ) *
        latticeCubic (Subalgebra.toSubmodule Λ) := by rw [← sq, hsq]
    _ ≤ latticeCubic (Subalgebra.toSubmodule Λ) * 1 := by
        gcongr
        exact latticeCubic_le_one_of_isOrder h
    _ = _ := mul_one _

end PrincipalIdealRing

/-! ### The standard order of a split algebra -/

/-- In the split algebra `ℍ[ℚ,1,1] ≃ M₂(ℚ)` the standard order `ℤ⟨i, j⟩` is not maximal: its trace
discriminant is `16 ℤ`, not `ℤ`. -/
example : ¬ IsMaximalOrder ℚ (standardOrder ℤ (1 : ℚ) 0 1) := by
  -- `oneEquivMatrix 1` presents `ℍ[ℚ,1,((1 : ℚˣ) : ℚ)]`, and `((1 : ℚˣ) : ℚ)` is `1` by definition
  rw [isMaximalOrder_iff_latticeDiscr_eq_one (c₃ := 1) (oneEquivMatrix 1)
      (isOrder_standardOrder ⟨1, by simp⟩ ⟨0, by simp⟩ ⟨1, by simp⟩),
    latticeDiscr_standardOrder_symbol ⟨1, by simp⟩ ⟨1, by simp⟩]
  intro h
  obtain ⟨n, hn⟩ := mem_span_singleton.1
    (h ▸ mem_one.2 ⟨1, map_one _⟩ : (1 : ℚ) ∈ span ℤ {(4 * 1 * 1) ^ 2})
  rw [zsmul_eq_mul] at hn
  have : (n : ℚ) * 16 = 1 := by linarith
  have : n * 16 = 1 := by exact_mod_cast this
  omega

end TauCeti.QuaternionAlgebra

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Absolute values of eigenvalues from the real part

Let `φ : D(X) → G` have coordinate map `π`, let `V` be a representation of `G`, and let `s` be a
rational point of `G` with real part `ν` along `φ` (`TauCeti.DiagonalizableGroup.HasRealPart`). Let
`q ≠ 1` be positive. Under an embedding `ι : k → ℂ`, the eigenvalues of `s` on `V` have absolute
values `q ^ ν(x)`, where `x` runs over the weights of `D(X)` on `V` with multiplicity. In terms of
`ι`-weights relative to `q`, the eigenvalues of `s` on `V` have weights `2 ν(x)`.

The point `s` need not lie in the torus, so it may permute the weight spaces. The statement is about
all roots of the characteristic polynomial, counted with multiplicity. In particular, all
eigenvalues of `s` on `V` have integral weights exactly when `2 ν` is integral on the weights of
`V`, and they all have absolute value `1` exactly when `ν` vanishes on the weights of `V`. When the
weights of `V` generate `X`, as for a faithful representation of `D(X)`, the last condition says
that `ν = 0`.

## Main results

* `TauCeti.DiagonalizableGroup.HasRealPart.eigenspace_le`: the eigenspace of `s` for `μ` lies in the
  sum of the weight spaces of the characters `x` with `ν(x) = log_q |ι μ|`.
* `TauCeti.DiagonalizableGroup.HasRealPart.map_iSup_weightSpace_le` and
  `TauCeti.DiagonalizableGroup.HasRealPart.logb_norm_eq_of_hasEigenvector`: `s` preserves the sum
  `V_c` of the weight spaces of the `x` with `ν(x) = c`, and its eigenvalues on `V_c` have absolute
  value `q ^ c`.
* `TauCeti.DiagonalizableGroup.HasRealPart.exists_iotaWeight_eq`: every eigenvalue of `s` has
  `ι`-weight `2 ν(x)` for a weight `x` of `V`.
* `TauCeti.DiagonalizableGroup.HasRealPart.map_logb_norm_roots_charpoly`: the multiset of the
  `log_q |z|`, for `z` a root of the characteristic polynomial, from a basis of weight vectors.
* `TauCeti.DiagonalizableGroup.HasRealPart.count_map_logb_norm_roots_charpoly`: the multiplicity of
  `c` in it is the dimension of the sum of the weight spaces of the `x` with `ν(x) = c`.
* `TauCeti.DiagonalizableGroup.HasRealPart.forall_mem_roots_charpoly_iff`: a property holds for all
  `log_q |z|` exactly when it holds for `ν` at the weights of `V`.
* `TauCeti.DiagonalizableGroup.HasRealPart.forall_exists_iotaWeight_eq_intCast_iff` and
  `TauCeti.DiagonalizableGroup.HasRealPart.forall_exists_isIotaPure_intCast_iff`: the integrality
  criterion.
* `TauCeti.DiagonalizableGroup.HasRealPart.forall_norm_eq_one_iff` and
  `TauCeti.DiagonalizableGroup.HasRealPart.forall_norm_eq_one_iff_eq_zero`: the criterion for
  absolute value `1`.
* `TauCeti.DiagonalizableGroup.HasRealPart.forall_hasEigenvalue_iff`: over an algebraically closed
  field, a property holds for `log_q |ι μ|` at all eigenvalues `μ` exactly when it holds for `ν` at
  the weights of `V`.
* `TauCeti.DiagonalizableGroup.HasRealPart.forall_isIotaPure_zero_iff_eq_zero`: the same criterion
  as `ι`-purity of weight `0`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5, (5.1), and §6.
-/

public section

open Module WithConv
open Real (logb logb_pow)

namespace TauCeti.DiagonalizableGroup.HasRealPart

variable {k H X V : Type*} [Field k] [Semiring H] [HopfAlgebra k H] [Group X]
variable [AddCommGroup V] [Module k V] [Comodule k H V]
variable {ι : k →+* ℂ} {q : ℝ} {π : H →ₐc[k] MonoidAlgebra k X}
variable {s : WithConv (H →ₐ[k] k)} {ν : Additive X →+ ℝ}

/-- On a representation `V`, some nonzero power `s ^ n` of a point `s` with real part `ν` acts on
the weight space of each character `x` by a scalar `a x` with `log_q |ι (a x)| = n ν(x)`. -/
theorem exists_pow_apply_eq_smul (h : HasRealPart ι q π s ν) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a : X →* kˣ, (∀ x, logb q ‖ι (a x)‖ = n * ν (.ofMul x)) ∧
      ∀ x, ∀ v ∈ weightSpace V π.toCoalgHom x,
        (Comodule.basePointsRepresentation (H := H) V s ^ n) v = (a x : k) • v := by
  obtain ⟨n, hn, t, ht, hν⟩ := (hasRealPart_iff ι q π).mp h
  refine ⟨n, hn, charOfPoint t.ofConv, fun x ↦ ?_, fun x v hv ↦ ?_⟩
  · simpa using (DFunLike.congr_fun hν (.ofMul x)).symm
  · rw [← map_pow, ht, basePointsRepresentation_mapDomain_of_mem_weightSpace π t hv, Units.smul_def]

/-- If an endomorphism `f` acts on each weight space by a scalar `a x` with `log_q |ι (a x)|` equal
to `r ν(x)`, and `r ≠ 0`, then its eigenspace for `μ` lies in the sum of the weight spaces of the
characters `x` with `ν(x) = r⁻¹ log_q |ι μ|`. -/
private theorem eigenspace_le_of_apply_eq_smul {f : End k V} {a : X → k} {r : ℝ} (hr : r ≠ 0)
    (ha : ∀ x, logb q ‖ι (a x)‖ = r * ν (.ofMul x))
    (hf : ∀ x, ∀ v ∈ weightSpace V π.toCoalgHom x, f v = a x • v) (μ : k) :
    f.eigenspace μ ≤ ⨆ x ∈ {x : X | ν (.ofMul x) = r⁻¹ * logb q ‖ι μ‖},
      weightSpace V π.toCoalgHom x := by
  classical
  let b := (isInternal_weightSpace V π.toCoalgHom).collectedBasis fun x ↦
    Free.chooseBasis k (weightSpace V π.toCoalgHom x)
  have hb (i) : b i ∈ weightSpace V π.toCoalgHom i.1 :=
    (isInternal_weightSpace V π.toCoalgHom).collectedBasis_mem _ i
  rw [b.eigenspace_eq_span_image fun i ↦ hf i.1 _ (hb i), Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  refine Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem ?_ (hb i))
  rw [Set.mem_ofPred_eq, ← Set.mem_ofPred_eq.mp hi, ha, inv_mul_cancel_left₀ hr]

/-- **Eigenspaces of a point with real part `ν`.** The eigenspace of `s` for the eigenvalue `μ` is
contained in the sum of the weight spaces of the characters `x` with `ν(x) = log_q |ι μ|`. -/
theorem eigenspace_le (h : HasRealPart ι q π s ν) (μ : k) :
    (Comodule.basePointsRepresentation (H := H) V s).eigenspace μ ≤
      ⨆ x ∈ {x : X | ν (.ofMul x) = logb q ‖ι μ‖}, weightSpace V π.toCoalgHom x := by
  obtain ⟨n, hn, a, ha, hs⟩ := h.exists_pow_apply_eq_smul (V := V)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hle := eigenspace_le_of_apply_eq_smul hn' ha hs (μ ^ n)
  rw [map_pow, norm_pow, logb_pow, inv_mul_cancel_left₀ hn'] at hle
  exact fun v hv ↦ hle (End.mem_eigenspace_iff.mpr
    (End.pow_apply_of_eq_smul (End.mem_eigenspace_iff.mp hv) n))

/-- **A point with real part `ν` preserves the grading of a representation by the values of `ν`**,
although it may permute the weight spaces inside each summand. -/
theorem map_iSup_weightSpace_le (h : HasRealPart ι q π s ν) (c : ℝ) :
    (⨆ x ∈ {x : X | ν (.ofMul x) = c}, weightSpace V π.toCoalgHom x).map
      (Comodule.basePointsRepresentation (H := H) V s) ≤
        ⨆ x ∈ {x : X | ν (.ofMul x) = c}, weightSpace V π.toCoalgHom x := by
  obtain ⟨n, hn, a, ha, hs⟩ := h.exists_pow_apply_eq_smul (V := V)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Submodule.map_iSup]
  refine iSup₂_le fun x hx ↦ ?_
  have hle := eigenspace_le_of_apply_eq_smul hn' ha hs (a x)
  rw [ha, inv_mul_cancel_left₀ hn', Set.mem_ofPred_eq.mp hx] at hle
  -- `s` commutes with `s ^ n`, so it preserves the eigenspace of `s ^ n` for `a x`.
  rintro _ ⟨v, hv, rfl⟩
  exact hle (End.mapsTo_genEigenspace_of_comm (Commute.pow_self _ n) _ 1
    (End.mem_eigenspace_iff.mpr (hs x v hv)))

/-- **Absolute values on a summand.** If an eigenvector of `s` for the eigenvalue `μ` lies in the
sum of the weight spaces of the characters `x` with `ν(x) = c`, then `log_q |ι μ| = c`. -/
theorem logb_norm_eq_of_hasEigenvector (h : HasRealPart ι q π s ν) {μ : k} {v : V} {c : ℝ}
    (hv : (Comodule.basePointsRepresentation (H := H) V s).HasEigenvector μ v)
    (hvc : v ∈ ⨆ x ∈ {x : X | ν (.ofMul x) = c}, weightSpace V π.toCoalgHom x) :
    logb q ‖ι μ‖ = c := by
  classical
  by_contra hne
  have hdisj : Disjoint {x : X | ν (.ofMul x) = logb q ‖ι μ‖} {x | ν (.ofMul x) = c} :=
    Set.disjoint_left.mpr fun x hx hx' ↦ hne (hx.symm.trans hx')
  exact hv.2 (Submodule.disjoint_def.mp ((isInternal_weightSpace V
    π.toCoalgHom).submodule_iSupIndep.disjoint_biSup_biSup hdisj) v (h.eigenspace_le μ hv.1) hvc)

/-- **Weights of eigenvalues.** Every eigenvalue of a point with real part `ν` on a representation
has `ι`-weight `2 ν(x)` relative to `q`, for some weight `x` of the representation. -/
theorem exists_iotaWeight_eq (h : HasRealPart ι q π s ν) {μ : k}
    (hμ : (Comodule.basePointsRepresentation (H := H) V s).HasEigenvalue μ) :
    ∃ x, weightSpace V π.toCoalgHom x ≠ ⊥ ∧ iotaWeight ι q μ = 2 * ν (.ofMul x) := by
  by_contra! hx
  refine hμ (eq_bot_iff.mpr ((h.eigenspace_le μ).trans (iSup₂_le fun x hxμ ↦ ?_)))
  by_contra hne
  refine hx x (fun h0 ↦ hne h0.le) ?_
  rw [iotaWeight_def, Set.mem_ofPred_eq.mp hxμ]

variable [FiniteDimensional k V]

/-- **Absolute values of eigenvalues.** Let `b` be a basis of `V` consisting of weight vectors `b j`
of weight `wt j`. For a point `s` with real part `ν`, the numbers `log_q |z|`, for `z` running over
the roots of the characteristic polynomial of `s` on `V`, are the numbers `ν (wt j)`, with
multiplicity. -/
theorem map_logb_norm_roots_charpoly (h : HasRealPart ι q π s ν) {J : Type*} [Fintype J]
    (b : Basis J k V) {wt : J → X} (hb : ∀ j, b j ∈ weightSpace V π.toCoalgHom (wt j)) :
    ((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots.map
      (fun z ↦ logb q ‖z‖) = Finset.univ.val.map fun j ↦ ν (.ofMul (wt j)) := by
  classical
  let _ : Algebra k ℂ := ι.toAlgebra
  obtain ⟨n, hn, a, ha, hs⟩ := h.exists_pow_apply_eq_smul (V := V)
  -- The roots for `s ^ n` are the `n`-th powers of those for `s`, and the values of the weights.
  have hroots :
      ((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots.map (· ^ n) =
        Finset.univ.val.map fun j ↦ ι (a (wt j)) := by
    have h₁ := LinearMap.aroots_charpoly_pow (S := ℂ)
      (Comodule.basePointsRepresentation (H := H) V s) (IsAlgClosed.splits _) n
    rw [Polynomial.aroots_def, Polynomial.aroots_def, RingHom.algebraMap_toAlgebra,
      LinearMap.charpoly_eq_prod_of_apply_eq_smul b fun j ↦ hs _ _ (hb j),
      Polynomial.map_prod] at h₁
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h₁
    rw [Polynomial.roots_prod_X_sub_C_map] at h₁
    exact h₁.symm
  have hlog := congrArg (Multiset.map fun z ↦ (n : ℝ)⁻¹ * logb q ‖z‖) hroots
  simpa [Multiset.map_map, Function.comp_def, logb_pow, ha, hn] using hlog

/-- **Multiplicities of absolute values.** For a point `s` with real part `ν`, the number of roots
`z` of the characteristic polynomial of `s` on `V` with `log_q |z| = c`, counted with multiplicity,
is the dimension of the sum of the weight spaces of the characters `x` with `ν(x) = c`. -/
theorem count_map_logb_norm_roots_charpoly (h : HasRealPart ι q π s ν) (c : ℝ) :
    (((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots.map
      fun z ↦ logb q ‖z‖).count c =
        finrank k ↥(⨆ x ∈ {x : X | ν (.ofMul x) = c}, weightSpace V π.toCoalgHom x) := by
  classical
  obtain ⟨J, _, b, wt, hb⟩ := exists_basis_mem_weightSpace V π.toCoalgHom
  -- The sum of weight spaces is a weight space for the characters pushed forward along `ν`.
  let f : X →* Multiplicative ℝ := AddMonoidHom.toMultiplicativeRight ν
  have hsum := weightSpace_mapDomainBialgHom_comp V π.toCoalgHom f
  have hb' (j) : b j ∈ weightSpace V
      ((MonoidAlgebra.mapDomainBialgHom k f).toCoalgHom.comp π.toCoalgHom) (f (wt j)) :=
    weightSpace_le_weightSpace_mapDomainBialgHom_comp V _ f (wt j) (hb j)
  have hc : f ⁻¹' {.ofAdd c} = {x : X | ν (.ofMul x) = c} := Set.ext fun x ↦ by simp [f]
  have hcard := b.finrank_diagonalizableGroupWeightSpace_eq_card _ hb' (.ofAdd c)
  rw [hsum, hc] at hcard
  rw [h.map_logb_norm_roots_charpoly b hb, hcard, Multiset.count_map]
  simp only [eq_comm (a := c)]
  simp [f, Fintype.card_subtype, Finset.card_def]

/-- The number `c` is `log_q |z|` for an eigenvalue `z` of a point with real part `ν` exactly when
it is the value of `ν` at a weight of the representation. -/
theorem mem_map_logb_norm_roots_charpoly_iff (h : HasRealPart ι q π s ν) {c : ℝ} :
    c ∈ ((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots.map
      (fun z ↦ logb q ‖z‖) ↔ ∃ x, weightSpace V π.toCoalgHom x ≠ ⊥ ∧ ν (.ofMul x) = c := by
  classical
  rw [← Multiset.count_ne_zero, h.count_map_logb_norm_roots_charpoly, Ne, Submodule.finrank_eq_zero,
    iSup₂_eq_bot]
  push Not
  exact exists_congr fun x ↦ and_comm

/-- A property holds for the numbers `log_q |z|`, for all eigenvalues `z` of a point with real part
`ν`, exactly when it holds for the values of `ν` at the weights of the representation. -/
theorem forall_mem_roots_charpoly_iff (h : HasRealPart ι q π s ν) (P : ℝ → Prop) :
    (∀ z ∈ ((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots,
      P (logb q ‖z‖)) ↔ ∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ → P (ν (.ofMul x)) := by
  rw [← Multiset.forall_mem_map_iff (f := fun z : ℂ ↦ logb q ‖z‖) (p := P)]
  simp only [h.mem_map_logb_norm_roots_charpoly_iff, forall_exists_index, and_imp]
  exact ⟨fun H x hx ↦ H _ x hx rfl, fun H _ x hx hc ↦ hc ▸ H x hx⟩

/-- **Integrality of the weights of the eigenvalues.** All eigenvalues of a point with real part `ν`
on a representation have integral weights relative to `q` exactly when `2 ν` takes integral values
at the weights of the representation. -/
theorem forall_exists_iotaWeight_eq_intCast_iff (h : HasRealPart ι q π s ν) :
    (∀ z ∈ ((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots,
      ∃ n : ℤ, iotaWeight (.id ℂ) q z = n) ↔
        ∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ → ∃ n : ℤ, 2 * ν (.ofMul x) = n := by
  simpa only [iotaWeight_def, RingHom.id_apply] using
    h.forall_mem_roots_charpoly_iff (V := V) fun c ↦ ∃ n : ℤ, 2 * c = n

/-- **Eigenvalues of absolute value `1`.** All eigenvalues of a point with real part `ν` on a
representation have absolute value `1` exactly when `ν` vanishes at the weights of the
representation. -/
theorem forall_norm_eq_one_iff (hq₀ : 0 < q) (hq₁ : q ≠ 1) (h : HasRealPart ι q π s ν) :
    (∀ z ∈ ((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots, ‖z‖ = 1) ↔
      ∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ → ν (.ofMul x) = 0 := by
  let _ : Algebra k ℂ := ι.toAlgebra
  rw [← h.forall_mem_roots_charpoly_iff (V := V) fun c ↦ c = 0]
  refine forall₂_congr fun z hz ↦ ?_
  have h0 := LinearMap.zero_notMem_aroots_charpoly
    ((Group.isUnit s).map (Comodule.basePointsRepresentation (H := H) V)) ℂ
  rw [Polynomial.aroots_def, RingHom.algebraMap_toAlgebra] at h0
  have hz0 : z ≠ 0 := ne_of_mem_of_not_mem hz h0
  rw [Real.logb_eq_iff_rpow_eq hq₀ hq₁ (norm_pos_iff.mpr hz0), Real.rpow_zero, eq_comm]

omit [FiniteDimensional k V] in
/-- When the weights of the representation generate the character group, as for a faithful
representation of the torus, a real cocharacter that vanishes at the weights is zero. -/
private theorem forall_apply_eq_zero_iff_eq_zero
    (hV : Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥} = ⊤) :
    (∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ → ν (.ofMul x) = 0) ↔ ν = 0 := by
  refine ⟨fun H ↦ ?_, fun hν x _ ↦ by rw [hν, zero_apply]⟩
  have := MonoidHom.eq_of_eqOn_dense hV (f := AddMonoidHom.toMultiplicativeRight ν) (g := 1)
    fun x hx ↦ by simp [H x hx]
  exact AddMonoidHom.ext fun x ↦ by simpa using DFunLike.congr_fun this x.toMul

/-- When the weights of the representation generate the character group, as for a faithful
representation of the torus, all eigenvalues of a point with real part `ν` have absolute value `1`
exactly when `ν = 0`. -/
theorem forall_norm_eq_one_iff_eq_zero (hq₀ : 0 < q) (hq₁ : q ≠ 1) (h : HasRealPart ι q π s ν)
    (hV : Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥} = ⊤) :
    (∀ z ∈ ((Comodule.basePointsRepresentation (H := H) V s).charpoly.map ι).roots, ‖z‖ = 1) ↔
      ν = 0 := by
  rw [h.forall_norm_eq_one_iff hq₀ hq₁, forall_apply_eq_zero_iff_eq_zero hV]

/-- Over an algebraically closed field, a property holds for `log_q |ι μ|`, for all eigenvalues `μ`
of a point with real part `ν`, exactly when it holds for the values of `ν` at the weights of the
representation. -/
theorem forall_hasEigenvalue_iff [IsAlgClosed k] (h : HasRealPart ι q π s ν) (P : ℝ → Prop) :
    (∀ μ, (Comodule.basePointsRepresentation (H := H) V s).HasEigenvalue μ → P (logb q ‖ι μ‖)) ↔
      ∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ → P (ν (.ofMul x)) := by
  rw [← h.forall_mem_roots_charpoly_iff, (IsAlgClosed.splits _).roots_map,
    Multiset.forall_mem_map_iff]
  simp only [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- Over an algebraically closed field, all eigenvalues of a point with real part `ν` on a
representation are `ι`-pure of integral weights exactly when `2 ν` takes integral values at the
weights of the representation. -/
theorem forall_exists_isIotaPure_intCast_iff [IsAlgClosed k] (h : HasRealPart ι q π s ν) :
    (∀ μ, (Comodule.basePointsRepresentation (H := H) V s).HasEigenvalue μ →
      ∃ n : ℤ, IsIotaPure ι q n μ) ↔
        ∀ x, weightSpace V π.toCoalgHom x ≠ ⊥ → ∃ n : ℤ, 2 * ν (.ofMul x) = n := by
  rw [← h.forall_hasEigenvalue_iff fun c ↦ ∃ n : ℤ, 2 * c = n]
  refine forall₂_congr fun μ hμ ↦ exists_congr fun n ↦ ?_
  rw [isIotaPure_iff, iotaWeight_def,
    and_iff_right (Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation hμ)]

/-- Over an algebraically closed field, when the weights of the representation generate the
character group, all eigenvalues of a point with real part `ν` are `ι`-pure of weight `0` exactly
when `ν = 0`. -/
theorem forall_isIotaPure_zero_iff_eq_zero [IsAlgClosed k] (h : HasRealPart ι q π s ν)
    (hV : Subgroup.closure {x | weightSpace V π.toCoalgHom x ≠ ⊥} = ⊤) :
    (∀ μ, (Comodule.basePointsRepresentation (H := H) V s).HasEigenvalue μ → IsIotaPure ι q 0 μ) ↔
      ν = 0 := by
  rw [← forall_apply_eq_zero_iff_eq_zero hV, ← h.forall_hasEigenvalue_iff fun c ↦ c = 0]
  refine forall₂_congr fun μ hμ ↦ ?_
  rw [isIotaPure_iff, iotaWeight_def, mul_eq_zero_iff_left two_ne_zero,
    and_iff_right (Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation hμ)]

end TauCeti.DiagonalizableGroup.HasRealPart

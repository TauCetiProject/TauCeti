/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Plane

/-!
# Regular eigenvectors of Coxeter elements

Let `b` be a base of a finite, reduced, crystallographic root pairing `P` whose Cartan matrix is of
finite type with preconnected Dynkin diagram (or `[P.IsIrreducible]`), and let `c` be any Coxeter
element (`b.IsCoxeterElement c`) of order `h = orderOf c`. This file proves Steinberg's theorem:

1. **Complexified weight space (`ℂ ⊗[R] M`)**: over any characteristic-zero domain `R` with
   `[Algebra R ℂ]`, when `ι` is nonempty (or `[P.IsIrreducible]`), `c` has a regular
   `exp (2πi / h)`-eigenvector in `ℂ ⊗[R] M` with trivial Weyl stabilizer.
2. **Fields `K` equipped with `φ : ℂ →+* K` or a primitive `h`-th root of unity**: whenever `M`
   is nontrivial (or `[P.IsIrreducible]`), `c` has a regular eigenvector `v ≠ 0` in `M` with
   trivial Weyl stabilizer whose eigenvalue is `φ (exp (2πi / h))` along `φ : ℂ →+* K`, or any
   given primitive `h`-th root of unity `μ : K` over any characteristic-zero field `K` (no
   `[Algebra ℝ K]` is needed).
3. **Algebraically closed characteristic-zero fields `K`**: `c` has a regular eigenvector in `M`
   for some primitive `h`-th root of unity `μ : K`, with no `[Algebra ℝ K]` assumption.

## The argument

By `RootPairing.Base.exists_eigenvector_exp_two_pi_I_div_orderOf_of_isFiniteType`, the integer
matrix of `c` in the simple-root basis already has a complex regular primitive `h`-th-root
eigenvector `y : b.support → ℂ` (constructed via Coleman's real Coxeter plane in rank ≥ 2, and
with coordinate `1` on the unique simple root and eigenvalue `-1` in rank 1). To descend from `ℂ`
to `L = ℚ⟮ζ⟯` (`ζ = exp (2πi / h)`), an `L`-linear functional `f : ℂ →ₗ[L] L` avoiding the finitely
many nonzero coroot evaluations and nonzero `(G - I) y` entries carries `y` to a regular
`ζ`-eigenvector over `L`. Since `ζ` and any primitive `h`-th root of unity `μ : K` share the same
minimal polynomial `cyclotomic h ℚ`, the field embedding `L →ₐ[ℚ] K` sending `ζ ↦ μ` maps this
eigenvector into `M`, and nonsingularity of `b.cartanMatrix`
(`RootPairing.Base.sum_tmul_root_injective` and `RootPairing.Base.sum_map_smul_root_injective`)
yields trivial Weyl stabilizer.

## Main results

* `RootPairing.Base.exists_eigenvector_baseChange_weylGroupRootRep` / `_of_isFiniteType`:
  regular `exp (2πi / h)`-eigenvector of any Coxeter element in `ℂ ⊗[R] M` with trivial
  stabilizer.
* `RootPairing.Base.exists_isRegularWeight_eigenvector_of_ringHom` and
  `RootPairing.Base.exists_isRegularWeight_eigenvector_of_ringHom_of_isFiniteType`:
  regular `φ (exp (2πi / h))`-eigenvector of any Coxeter element in `M` along any ring
  homomorphism `φ : ℂ →+* K`, with trivial Weyl stabilizer.
* `RootPairing.Base.exists_isRegularWeight_eigenvector_of_isPrimitiveRoot` / `_of_isFiniteType`:
  regular `μ`-eigenvector of any Coxeter element in `M` for any primitive `h`-th root of unity `μ`
  in a characteristic-zero field `K`.
* `RootPairing.Base.exists_isRegularWeight_eigenvector` / `_of_isFiniteType`:
  specialization to algebraically closed characteristic-zero fields `K` (without `[Algebra ℝ K]`).

## References

* R. Steinberg, *Finite reflection groups*, Trans. Amer. Math. Soc. **91** (1959), 493–504.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  §§3.16–3.19.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, no. 2.
-/

public section

open Matrix Submodule TauCeti TensorProduct

namespace RootPairing.Base

/-! ### Complexified weight-space regular primitive-root eigenvector -/

section BaseChangeWeightSpace

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [Algebra R ℂ]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

omit [CharZero R] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem exists_eigenvector_baseChange_isEmpty [P.IsIrreducible] [IsEmpty ι] (b : P.Base)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf c)
    ∃ v : ℂ ⊗[R] M, v ≠ 0 ∧ P.weylGroupRootRep.baseChange ℂ c v = ζ • v ∧
      IsPrimitiveRoot ζ (orderOf c) ∧
      (∀ j : ι,
        LinearMap.liftBaseChange ℂ (Algebra.linearMap R ℂ ∘ₗ P.coroot' j) v ≠ 0) ∧
      (∀ g : P.weylGroup, P.weylGroupRootRep.baseChange ℂ g v = v → g = 1) := by
  dsimp only
  have := IsIrreducible.nontrivial (P := P); obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨n₀, hr₀⟩ : ∃ n₀ : N, P.toLinearMap m₀ n₀ ≠ 0 := by
    by_contra! h; exact hm₀ ((LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
      (by ext n; simp [h]))
  set r₀ := P.toLinearMap m₀ n₀
  have hS_top : LinearMap.range (LinearMap.lsmul R M r₀) = ⊤ :=
    IsIrreducible.eq_top_of_invtSubmodule_reflection (P := P) _ (fun i ↦ (IsEmpty.false i).elim)
      fun hbot ↦ hr₀ <| mul_self_eq_zero.mp (by
        simpa [r₀] using congrArg (fun f : N →ₗ[R] R ↦ f n₀) (congrArg P.toLinearMap
          ((Submodule.mem_bot R).mp (hbot.le (LinearMap.mem_range_self _ m₀)))))
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : M, r₀ • m₁ = m₀ :=
    LinearMap.mem_range.mp (hS_top ▸ Submodule.mem_top)
  have hp₁ : P.toLinearMap m₁ n₀ = 1 := mul_left_cancel₀ hr₀ <| by
    simpa [hm₁] using (congrArg (fun f ↦ f n₀) (P.toLinearMap.map_smul r₀ m₁)).symm
  have hc1 : c = 1 := hc.eq_one_of_isEmpty
  refine ⟨1 ⊗ₜ[R] m₁, fun hv0 ↦ one_ne_zero (α := ℂ) <| by
      simpa [hp₁] using (congrArg (LinearMap.liftBaseChange ℂ
        (Algebra.linearMap R ℂ ∘ₗ P.toLinearMap.flip n₀)) hv0).symm,
    by simp [hc1], by simp [hc1], fun j ↦ (IsEmpty.false j).elim,
    fun g _ ↦ RootPairing.weylGroup.eq_one_of_isEmpty g⟩

/-- **Complexified weight-space regular primitive-root eigenvector** (Cartan-matrix form): for a
base `b` of a nonempty finite crystallographic reduced root pairing over a char-0 domain `R` with
`[Algebra R ℂ]`, when `b.cartanMatrix` is of finite type with preconnected Dynkin diagram, every
Coxeter element `c` (`b.IsCoxeterElement c`) of order `h = orderOf c` has a nonzero
`exp (2πi / h)`-eigenvector `v : ℂ ⊗[R] M` lying outside every complexified coroot hyperplane
with trivial Weyl stabilizer. -/
theorem exists_eigenvector_baseChange_weylGroupRootRep_of_isFiniteType
    [Nonempty ι] (b : P.Base) (hft : IsFiniteType b.cartanMatrix)
    (hconn : (diagramGraph b.cartanMatrix).Preconnected)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf c)
    ∃ v : ℂ ⊗[R] M,
      v ≠ 0 ∧ P.weylGroupRootRep.baseChange ℂ c v = ζ • v ∧
      IsPrimitiveRoot ζ (orderOf c) ∧
      (∀ j : ι,
        LinearMap.liftBaseChange ℂ (Algebra.linearMap R ℂ ∘ₗ P.coroot' j) v ≠ 0) ∧
      (∀ g : P.weylGroup, P.weylGroupRootRep.baseChange ℂ g v = v → g = 1) := by
  classical
  dsimp only; obtain ⟨W, hW⟩ := b.exists_actsBy c
  obtain ⟨y, -, hy_eig, hprim, hy_reg, hy_stab⟩ :=
    b.exists_eigenvector_exp_two_pi_I_div_orderOf_of_isFiniteType hft hconn hc hW
  let v : ℂ ⊗[R] M := ∑ i : b.support, y i ⊗ₜ[R] P.root i
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨v, fun hv0 ↦ hy_reg j₀
      ((b.liftBaseChange_coroot'_sum_tmul_root j₀ y).symm.trans
        ((congrArg _ hv0).trans (map_zero _))),
    by rw [Representation.baseChange_apply, hW.baseChange_weylGroupRootRep_sum_tmul_root y, hy_eig]
       simp [v, Finset.smul_sum, smul_tmul'],
    hprim, fun j ↦ b.liftBaseChange_coroot'_sum_tmul_root j y ▸ hy_reg j, fun g hg ↦ ?_⟩
  obtain ⟨G, hG⟩ := b.exists_actsBy g
  rw [Representation.baseChange_apply, hG.baseChange_weylGroupRootRep_sum_tmul_root y] at hg
  have hdet : (b.cartanMatrix.map (Int.castRingHom ℂ)).det ∈ nonZeroDivisors ℂ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using hft.det_ne_zero
  exact hy_stab g G hG (b.sum_tmul_root_injective ℂ hdet hg)

/-- **Complexified weight-space regular primitive-root eigenvector**: for any finite, reduced,
irreducible, crystallographic root pairing `P` over a char-0 domain `R` with `[Algebra R ℂ]`,
every Coxeter element `c` (`b.IsCoxeterElement c`) of order `h = orderOf c` has a nonzero
`exp (2πi / h)`-eigenvector `v : ℂ ⊗[R] M` lying outside every complexified coroot hyperplane
with trivial Weyl stabilizer. -/
theorem exists_eigenvector_baseChange_weylGroupRootRep [P.IsIrreducible] (b : P.Base)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf c)
    ∃ v : ℂ ⊗[R] M,
      v ≠ 0 ∧ P.weylGroupRootRep.baseChange ℂ c v = ζ • v ∧
      IsPrimitiveRoot ζ (orderOf c) ∧
      (∀ j : ι,
        LinearMap.liftBaseChange ℂ (Algebra.linearMap R ℂ ∘ₗ P.coroot' j) v ≠ 0) ∧
      (∀ g : P.weylGroup, P.weylGroupRootRep.baseChange ℂ g v = v → g = 1) := by
  by_cases hne : Nonempty ι
  · have : NeZero (2 : R) := ⟨by norm_num⟩
    exact b.exists_eigenvector_baseChange_weylGroupRootRep_of_isFiniteType
      (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc
  · have : IsEmpty ι := not_nonempty_iff.mp hne; exact exists_eigenvector_baseChange_isEmpty b hc

end BaseChangeWeightSpace

/-! ### Weight-space regular primitive-root eigenvectors over arbitrary fields `K` -/

section FieldRootPairing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic]
  [P.IsReduced]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem exists_isRegularWeight_eigenvector_isEmpty [Nontrivial M] [IsEmpty ι]
    (b : P.Base) {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    ∃ v : M, v ≠ 0 ∧ c • v = (1 : K) • v ∧ IsPrimitiveRoot (1 : K) (orderOf c) ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hc1 : c = 1 := hc.eq_one_of_isEmpty
  refine ⟨v, hv, by simp [hc1], by simp [hc1], (P.isRegularWeight_iff v).mpr
    fun j ↦ (IsEmpty.false j).elim, eq_bot_iff.mpr fun g _ ↦
      RootPairing.weylGroup.eq_one_of_isEmpty g⟩

/-- **Steinberg's regular primitive-root eigenvector in `M` along a ring homomorphism
`ℂ →+* K`** (Cartan-matrix form): for a base `b` of a finite crystallographic reduced root pairing
over a field `K` equipped with `φ : ℂ →+* K` with nontrivial weight space `M`, when `b.cartanMatrix`
is of finite type with preconnected Dynkin diagram, every Coxeter element `c`
(`b.IsCoxeterElement c`) of order `h = orderOf c` has a regular `φ (exp (2πi / h))`-eigenvector
in `M` with trivial Weyl stabilizer. -/
theorem exists_isRegularWeight_eigenvector_of_ringHom_of_isFiniteType [Nontrivial M]
    (b : P.Base) (hft : IsFiniteType b.cartanMatrix)
    (hconn : (diagramGraph b.cartanMatrix).Preconnected)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) (φ : ℂ →+* K) :
    let μ := φ (Complex.exp (2 * Real.pi * Complex.I / orderOf c))
    ∃ v : M, v ≠ 0 ∧ c • v = μ • v ∧ IsPrimitiveRoot μ (orderOf c) ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  by_cases hne : Nonempty ι
  · classical
    have := charZero_of_injective_ringHom φ.injective
    dsimp only; obtain ⟨W, hW⟩ := b.exists_actsBy c
    obtain ⟨y, -, hy_eig, hprim, hy_reg, hy_stab⟩ :=
      b.exists_eigenvector_exp_two_pi_I_div_orderOf_of_isFiniteType hft hconn hc hW
    let v : M := ∑ i : b.support, φ (y i) • P.root i; obtain ⟨j₀⟩ := ‹Nonempty ι›
    refine ⟨v, fun hv0 ↦ (map_ne_zero φ).mpr (hy_reg j₀)
        ((b.coroot'_sum_map_smul_root φ j₀ y).symm.trans ((congrArg _ hv0).trans (map_zero _))),
      by rw [hW.smul_sum_map_smul_root φ y, hy_eig, Finset.smul_sum]
         refine Finset.sum_congr rfl fun k _ ↦ ?_
         rw [Pi.smul_apply, smul_eq_mul, map_mul, smul_smul],
      hprim.map_of_injective φ.injective,
      (P.isRegularWeight_iff v).mpr fun j ↦ by
        rw [b.coroot'_sum_map_smul_root φ j y]; exact (map_ne_zero φ).mpr (hy_reg j),
      eq_bot_iff.mpr fun g hg ↦ ?_⟩
    obtain ⟨G, hG⟩ := b.exists_actsBy g
    rw [MulAction.mem_stabilizer_iff, hG.smul_sum_map_smul_root φ y] at hg
    have hdet : (b.cartanMatrix.map (Int.castRingHom ℂ)).det ∈ nonZeroDivisors ℂ := by
      rw [mem_nonZeroDivisors_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simpa using hft.det_ne_zero
    exact hy_stab g G hG (b.sum_map_smul_root_injective hdet φ φ.injective hg)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simpa [hc.eq_one_of_isEmpty, Complex.exp_two_pi_mul_I] using
      exists_isRegularWeight_eigenvector_isEmpty b hc

/-- **Steinberg's regular primitive-root eigenvector in `M` along a ring homomorphism
`ℂ →+* K`**: every Coxeter element of an irreducible finite crystallographic reduced root pairing
over a field `K` equipped with `φ : ℂ →+* K` has a regular `φ (exp (2πi / h))`-eigenvector with
trivial Weyl stabilizer. -/
theorem exists_isRegularWeight_eigenvector_of_ringHom [P.IsIrreducible] (b : P.Base)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) (φ : ℂ →+* K) :
    let μ := φ (Complex.exp (2 * Real.pi * Complex.I / orderOf c))
    ∃ v : M, v ≠ 0 ∧ c • v = μ • v ∧ IsPrimitiveRoot μ (orderOf c) ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  have := charZero_of_injective_ringHom φ.injective
  have := IsIrreducible.nontrivial (P := P)
  by_cases hne : Nonempty ι
  · exact b.exists_isRegularWeight_eigenvector_of_ringHom_of_isFiniteType
      (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc φ
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simpa [hc.eq_one_of_isEmpty, Complex.exp_two_pi_mul_I] using
      exists_isRegularWeight_eigenvector_isEmpty b hc

section PrimitiveRoot

private theorem exists_linearMap_ne_zero_of_forall_ne_zero (L : Type*) [Field L] [CharZero L]
    [Algebra L ℂ] (S : Finset ℂ) (hS : ∀ x ∈ S, x ≠ 0) :
    ∃ f : ℂ →ₗ[L] L, ∀ x ∈ S, f x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert s S _ ih =>
    obtain ⟨f₀, hf₀⟩ := ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    have hs0 : s ≠ 0 := hS s (Finset.mem_insert_self s S)
    let B := Module.Basis.ofVectorSpace L ℂ
    have hex : ∃ i, B.repr s i ≠ 0 := by
      by_contra! h
      exact hs0 (B.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
    obtain ⟨i₀, hi₀⟩ := hex
    let g : ℂ →ₗ[L] L := B.coord i₀
    let bad : Finset L := (insert s S).image fun x ↦ -f₀ x / g x
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨f₀ + t • g, fun x hx h ↦ ?_⟩
    have h1 : f₀ x + t * g x = 0 := by simpa [LinearMap.add_apply, LinearMap.smul_apply] using h
    have hgx : g x ≠ 0 := by
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hi₀
      · intro h0
        rw [h0, mul_zero, add_zero] at h1
        exact hf₀ x hxS h1
    have ht_eq : t = -f₀ x / g x := by field_simp [hgx]; linear_combination h1
    rw [ht_eq] at ht
    exact ht (Finset.mem_image_of_mem _ hx)

private noncomputable def adjoinLiftAlgHom (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {μ : K} (hμ : IsPrimitiveRoot μ n) :
    IntermediateField.adjoin ℚ ({ζ} : Set ℂ) →ₐ[ℚ] K :=
  have hmp : minpoly ℚ ζ = minpoly ℚ μ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hζ hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hμ hn)
  have hζ_int : IsIntegral ℚ ζ := (hζ.isIntegral hn).tower_top
  (AdjoinRoot.liftAlgHom (minpoly ℚ ζ) (Algebra.ofId ℚ K) μ (by
    simpa [Polynomial.aeval_def, hmp] using minpoly.aeval ℚ μ)).comp
    (IntermediateField.adjoinRootEquivAdjoin ℚ hζ_int).symm.toAlgHom

private theorem adjoinLiftAlgHom_gen (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {μ : K} (hμ : IsPrimitiveRoot μ n) :
    adjoinLiftAlgHom K hn hζ hμ (IntermediateField.AdjoinSimple.gen ℚ ζ) = μ := by
  rw [adjoinLiftAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.liftAlgHom_root]

variable [CharZero K]

private theorem exists_adjoin_regular_eigenvector [Nonempty ι] (b : P.Base)
    (hft : IsFiniteType b.cartanMatrix) (hconn : (diagramGraph b.cartanMatrix).Preconnected)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy c W) {G_of : P.weylGroup → Matrix b.support b.support ℤ}
    (hG_of : ∀ g, b.ActsBy g (G_of g)) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf c)
    ∃ u : b.support → IntermediateField.adjoin ℚ ({ζ} : Set ℂ),
      IsPrimitiveRoot ζ (orderOf c) ∧
      (W.map (Int.castRingHom (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)))) *ᵥ u =
        IntermediateField.AdjoinSimple.gen ℚ ζ • u ∧
      (∀ j : ι, b.corootEval (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) j u ≠ 0) ∧
      (∀ g : P.weylGroup,
        (G_of g).map (Int.castRingHom (IntermediateField.adjoin ℚ ({ζ} : Set ℂ))) *ᵥ u = u →
          g = 1) := by
  classical
  have := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite ι; have := Fintype.ofFinite P.weylGroup
  obtain ⟨y, -, hy_eig, hζ, hy_reg, hy_stab⟩ :=
    b.exists_eigenvector_exp_two_pi_I_div_orderOf_of_isFiniteType hft hconn hc hW
  set ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf c)
  set L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let ζ_L : L := IntermediateField.AdjoinSimple.gen ℚ ζ
  have hG_ne {g : P.weylGroup} (hg : g ≠ 1) :
      ∃ i : b.support, ((G_of g).map (Int.castRingHom ℂ) *ᵥ y) i ≠ y i :=
    Function.ne_iff.mp fun h ↦ hg (hy_stab g (G_of g) (hG_of g) h)
  let witness : P.weylGroup → ℂ := fun g ↦
    if hg : g = 1 then 1 else
      ((G_of g).map (Int.castRingHom ℂ) *ᵥ y - y) (Classical.choose (hG_ne hg))
  have hwitness_ne (g : P.weylGroup) : witness g ≠ 0 := by
    by_cases hg : g = 1
    · simp [witness, hg]
    · simp only [witness, hg, ↓reduceDIte, Pi.sub_apply, sub_ne_zero]
      exact Classical.choose_spec (hG_ne hg)
  let S : Finset ℂ := (Finset.univ.image fun j : ι ↦ b.corootEval ℂ j y) ∪
    (Finset.univ.image fun g : P.weylGroup ↦ witness g)
  obtain ⟨f, hf⟩ := exists_linearMap_ne_zero_of_forall_ne_zero L S fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; exact hy_reg j
    · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp h; exact hwitness_ne g
  refine ⟨fun i ↦ f (y i), hζ, ?_, fun j ↦ ?_, fun g hGu ↦ ?_⟩
  · funext i
    have h1 : (W.map (Int.castRingHom L) *ᵥ fun i ↦ f (y i)) i =
        f ((W.map (Int.castRingHom ℂ) *ᵥ y) i) := by
      simp only [mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, map_sum,
        ← zsmul_eq_mul, map_zsmul]
    rw [h1, hy_eig, Pi.smul_apply]
    change f (ζ_L • y i) = ζ_L * f (y i); rw [map_smul, smul_eq_mul]
  · rw [b.corootEval_comp_addMonoidHom f j y]
    exact hf _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · by_contra hg
    have h0 : f (witness g) = 0 := by
      simp only [witness, hg, ↓reduceDIte, Pi.sub_apply, map_sub, mulVec, dotProduct,
        Matrix.map_apply, Int.coe_castRingHom, map_sum, ← zsmul_eq_mul, map_zsmul]
      have hi := congrFun hGu (Classical.choose (hG_ne hg))
      simpa [mulVec, dotProduct, ← zsmul_eq_mul] using sub_eq_zero.mpr hi
    exact hf (witness g)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))) h0

private theorem exists_isRegularWeight_eigenvector_of_isPrimitiveRoot_nonempty
    [Nonempty ι] (b : P.Base) (hft : IsFiniteType b.cartanMatrix)
    (hconn : (diagramGraph b.cartanMatrix).Preconnected)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c)
    {μ : K} (hμ : IsPrimitiveRoot μ (orderOf c)) :
    ∃ v : M, v ≠ 0 ∧ c • v = μ • v ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  classical
  have := P.finite_weylGroup_of_base b
  obtain ⟨W, hW⟩ := b.exists_actsBy c
  let G_of : P.weylGroup → Matrix b.support b.support ℤ := fun g ↦ (b.exists_actsBy g).choose
  have hG_of (g : P.weylGroup) : b.ActsBy g (G_of g) := (b.exists_actsBy g).choose_spec
  obtain ⟨u, hζ, hu_eig, hu_reg, hu_stab⟩ :=
    exists_adjoin_regular_eigenvector b hft hconn hc hW hG_of
  let ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf c)
  let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let ζ_L : L := IntermediateField.AdjoinSimple.gen ℚ ζ
  let φ : L →+* K := (adjoinLiftAlgHom K (orderOf_pos c) hζ hμ).toRingHom
  let v : M := ∑ i : b.support, φ (u i) • P.root i
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hdetL : (b.cartanMatrix.map (Int.castRingHom L)).det ∈ nonZeroDivisors L := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using hft.det_ne_zero
  refine ⟨v, fun hv0 ↦ (map_ne_zero φ).mpr (hu_reg j₀)
      ((b.coroot'_sum_map_smul_root φ j₀ u).symm.trans ((congrArg _ hv0).trans (map_zero _))),
    ?_, (P.isRegularWeight_iff v).mpr fun j ↦ by
      rw [b.coroot'_sum_map_smul_root φ j u]; exact (map_ne_zero φ).mpr (hu_reg j),
    eq_bot_iff.mpr fun g hg ↦ ?_⟩
  · rw [hW.smul_sum_map_smul_root φ u, hu_eig, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    change (adjoinLiftAlgHom K (orderOf_pos c) hζ hμ ζ_L * φ (u k)) • P.root k = _
    rw [adjoinLiftAlgHom_gen, smul_smul]
  · rw [MulAction.mem_stabilizer_iff, (hG_of g).smul_sum_map_smul_root φ u] at hg
    exact hu_stab g (b.sum_map_smul_root_injective hdetL φ φ.injective hg)

/-- **Steinberg's regular primitive-root eigenvector in `M` for any primitive root of unity**
(Cartan-matrix form): for a base `b` of a finite crystallographic reduced root pairing over a
characteristic-zero field `K` with nontrivial weight space `M`, when `b.cartanMatrix` is of finite
type with preconnected Dynkin diagram, every Coxeter element `c` (`b.IsCoxeterElement c`) of
order `h = orderOf c` has a regular `μ`-eigenvector in `M` with trivial Weyl stabilizer for every
primitive `h`-th root of unity `μ : K`. -/
theorem exists_isRegularWeight_eigenvector_of_isPrimitiveRoot_of_isFiniteType
    [Nontrivial M] (b : P.Base) (hft : IsFiniteType b.cartanMatrix)
    (hconn : (diagramGraph b.cartanMatrix).Preconnected)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c)
    {μ : K} (hμ : IsPrimitiveRoot μ (orderOf c)) :
    ∃ v : M, v ≠ 0 ∧ c • v = μ • v ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  by_cases hne : Nonempty ι
  · exact b.exists_isRegularWeight_eigenvector_of_isPrimitiveRoot_nonempty hft hconn hc hμ
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hμ1 : μ = 1 := by simpa [hc.eq_one_of_isEmpty] using hμ.pow_eq_one
    obtain ⟨v, hv_ne, hv_eig, -, hv_reg, hv_stab⟩ :=
      exists_isRegularWeight_eigenvector_isEmpty (K := K) b hc
    exact ⟨v, hv_ne, hμ1 ▸ hv_eig, hv_reg, hv_stab⟩

/-- **Steinberg's regular primitive-root eigenvector in `M` for any primitive root of unity**:
every Coxeter element of an irreducible finite crystallographic reduced root pairing over a
characteristic-zero field `K` has a regular `μ`-eigenvector with trivial Weyl stabilizer for every
primitive `orderOf c`-th root of unity `μ : K`. -/
theorem exists_isRegularWeight_eigenvector_of_isPrimitiveRoot [P.IsIrreducible] (b : P.Base)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c)
    {μ : K} (hμ : IsPrimitiveRoot μ (orderOf c)) :
    ∃ v : M, v ≠ 0 ∧ c • v = μ • v ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  have := IsIrreducible.nontrivial (P := P)
  by_cases hne : Nonempty ι
  · exact b.exists_isRegularWeight_eigenvector_of_isPrimitiveRoot_of_isFiniteType
      (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc hμ
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hμ1 : μ = 1 := by simpa [hc.eq_one_of_isEmpty] using hμ.pow_eq_one
    obtain ⟨v, hv_ne, hv_eig, -, hv_reg, hv_stab⟩ :=
      exists_isRegularWeight_eigenvector_isEmpty (K := K) b hc
    exact ⟨v, hv_ne, hμ1 ▸ hv_eig, hv_reg, hv_stab⟩

section AlgClosed

variable [IsAlgClosed K]

/-- **Steinberg's regular primitive-root eigenvector in `M`** (Cartan-matrix form): for a base `b`
of a finite crystallographic reduced root pairing over an algebraically closed characteristic-zero
field `K` with nontrivial weight space `M`, when `b.cartanMatrix` is of finite type with
preconnected Dynkin diagram, every Coxeter element `c` (`b.IsCoxeterElement c`) of order
`h = orderOf c` has a regular eigenvector in `M` with trivial Weyl stabilizer whose eigenvalue is a
primitive `h`-th root of unity. -/
theorem exists_isRegularWeight_eigenvector_of_isFiniteType [Nontrivial M] (b : P.Base)
    (hft : IsFiniteType b.cartanMatrix) (hconn : (diagramGraph b.cartanMatrix).Preconnected)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    ∃ (v : M) (μ : K), v ≠ 0 ∧ c • v = μ • v ∧ IsPrimitiveRoot μ (orderOf c) ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  have := P.finite_weylGroup_of_base b
  have : NeZero ((orderOf c : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (orderOf_pos c).ne'⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (orderOf c)
  obtain ⟨v, hv_ne, hv_eig, hv_reg, hv_stab⟩ :=
    b.exists_isRegularWeight_eigenvector_of_isPrimitiveRoot_of_isFiniteType hft hconn hc hμ
  exact ⟨v, μ, hv_ne, hv_eig, hμ, hv_reg, hv_stab⟩

/-- **Every Coxeter element of an irreducible finite crystallographic reduced root pairing over an
algebraically closed characteristic-zero field `K` has a regular primitive-root eigenvector with
trivial Weyl stabilizer.** -/
theorem exists_isRegularWeight_eigenvector [P.IsIrreducible] (b : P.Base)
    {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    ∃ (v : M) (μ : K), v ≠ 0 ∧ c • v = μ • v ∧ IsPrimitiveRoot μ (orderOf c) ∧
      P.IsRegularWeight v ∧ MulAction.stabilizer P.weylGroup v = ⊥ := by
  have := P.finite_weylGroup_of_base b
  have : NeZero ((orderOf c : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (orderOf_pos c).ne'⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (orderOf c)
  obtain ⟨v, hv_ne, hv_eig, hv_reg, hv_stab⟩ :=
    b.exists_isRegularWeight_eigenvector_of_isPrimitiveRoot hc hμ
  exact ⟨v, μ, hv_ne, hv_eig, hμ, hv_reg, hv_stab⟩

end AlgClosed

end PrimitiveRoot

end FieldRootPairing

end RootPairing.Base

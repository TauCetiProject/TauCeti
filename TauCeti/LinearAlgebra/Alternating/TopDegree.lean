/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Alternating.Curry
public import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Top-degree alternating forms and hyperplanes

Let `M` be a free module of rank `n + 1` over a commutative ring, let `f` be a covector, `v` a
vector, and `ω` an alternating map of top degree with values in a module `N` on which `f v` acts
injectively; over a field `f v ≠ 0` suffices. Then `ω` is determined by the interior product
`ι_v ω` restricted to the hyperplane `ker f`: it vanishes exactly when this restriction does
(`AlternatingMap.curryLeft_compLinearMap_subtype_eq_zero_iff`). Indeed `f v • u - f u • v` lies in
`ker f` for every vector `u`, and `ι_v ω` does not see the multiples of `v`. Over a commutative
domain, with both modules torsion-free, `ι_v ω = 0` for a nonzero vector `v` already forces `ω = 0`
(`AlternatingMap.eq_zero_of_curryLeft_eq_zero`).

If all vectors in a tuple `u` lie in `ker f`, evaluations on `Matrix.vecCons W u` are
proportional to `f W` (`AlternatingMap.smul_map_vecCons_eq`). In dimension two this compares
area contractions with conormal values, providing the linear-algebra input for independence
of boundary orientation from the choice of inward transverse vector.

Over any domain, a nonzero top-degree map with values in a torsion-free module vanishes exactly on
the linearly dependent families (`AlternatingMap.map_eq_zero_iff_not_linearIndependent`): every
vector has a nonzero multiple in the span of a linearly independent family of the right size. Over a
division ring, in dimension two, this says that `ω (u, w) = 0` for a nonzero `u` exactly when `w` is
a multiple of `u` (`AlternatingMap.map_eq_zero_iff_exists_smul_eq`). It also gives
`ω' v = (ω v / ω u) • ω' u` for a scalar-valued `ω` with `ω u ≠ 0` and any `ω'`
(`AlternatingMap.apply_eq_div_smul`).

An alternating map of top degree is determined by its value on a basis
(`AlternatingMap.map_basis_inj`), over any semiring and with values in any module. In particular it
vanishes exactly when it vanishes on a basis (`AlternatingMap.map_basis_eq_zero_iff'`), the
module-valued form of Mathlib's `AlternatingMap.map_basis_eq_zero_iff`, and proportionality on a
basis extends to every tuple even across an equivalence of finite index types
(`AlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis`, with a `Fin.cast` specialization
`AlternatingMap.apply_comp_fin_cast_eq_smul_of_apply_basis`). Over a commutative semiring, any
scalar-valued top-degree form `ω` and module-valued top-degree map `ω'` satisfy
`ω u • ω' v = ω v • ω' u` (`AlternatingMap.apply_smul_apply_comm`); on a free module of rank the
degree, `ω u = 1` turns this into `ω' v = ω v • ω' u`
(`AlternatingMap.apply_eq_smul_of_apply_eq_one`). A top-degree form on a product `V × W` agreeing
with a product of top-degree forms on one block basis agrees with it on every block family
(`AlternatingMap.apply_sumElim_eq_smul_of_apply_basis` and
`AlternatingMap.apply_append_eq_smul_of_apply_basis`).

Above the top degree, over any domain, an alternating map valued in a torsion-free module vanishes
whenever the cardinal rank of its domain is strictly less than the cardinality of its index type
(`AlternatingMap.eq_zero_of_rank_lt`), and so does its pullback along a linear map whose range has
cardinal rank less than that cardinality (`AlternatingMap.compLinearMap_eq_zero_of_rank_range_lt`).

On a free rank-two module over a commutative ring, any alternating 2-form `f` satisfies the
expansion `f ![z, y] • x + f ![x, z] • y = f ![x, y] • z`
(`AlternatingMap.smul_add_smul_eq_smul_of_finrank_eq_two`), and if `f ![x, y]` is a
unit then `x` and `y` span the module (`AlternatingMap.mem_span_pair_of_isUnit_map`) and `f` is
nondegenerate (`AlternatingMap.eq_zero_of_forall_map_vecCons_eq_zero`).

These are the steps from a top wedge power to nondegeneracy: a two-form with a nonzero vector in
its kernel has vanishing top power, and the top-degree form `α ∧ (dα)ⁿ` on a space of dimension
`2 n + 1` is determined by `(dα)ⁿ` on the hyperplane `ker α`.

* `AlternatingMap.dualEquivOfIsUnit` gives rank-two duality from a unit determinant.
-/

public section

open Module

namespace AlternatingMap

section Semiring

variable {ι R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **A top-degree alternating map is determined by its value on a basis.** Neither the scalars nor
the modules need subtraction, and the scalars need not commute. -/
theorem map_basis_inj [Finite ι] (e : Basis ι R M) {f g : M [⋀^ι]→ₗ[R] N} :
    f e = g e ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  classical
  cases nonempty_fintype ι
  -- `f` and `g` agree on every permutation of the basis, by uniqueness of additive inverses.
  have hperm (σ : Equiv.Perm ι) : f (e ∘ σ) = g (e ∘ σ) := by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => simpa using h
    | mul_swap σ i j hij hσ =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      have hf := f.map_add_swap (e ∘ σ) hij
      rw [hσ] at hf
      exact neg_unique hf (g.map_add_swap (e ∘ σ) hij)
  -- Free the arguments one at a time.
  have hfree (s : Finset ι) : ∀ v : ι → M, (∀ i ∉ s, v i ∈ Set.range e) → f v = g v := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hv
      choose σ hσ using fun i ↦ hv i (Finset.notMem_empty i)
      obtain rfl : e ∘ σ = v := funext hσ
      by_cases hi : Function.Injective σ
      · exact hperm (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hi))
      · have hi' : ¬Function.Injective (e ∘ σ) := hi ∘ Function.Injective.of_comp
        rw [f.map_eq_zero_of_not_injective _ hi', g.map_eq_zero_of_not_injective _ hi']
    | insert i s _ ih =>
      intro v hv
      have hlin : f.toMultilinearMap.toLinearMap v i = g.toMultilinearMap.toLinearMap v i :=
        e.ext fun k ↦ ih _ fun j hj ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simp
          · simpa [hji] using hv j (by simp [hji, hj])
      simpa using congr($hlin (v i))
  exact ext fun v ↦ hfree Finset.univ v (by simp)

/-- **A top-degree alternating map vanishing on a basis vanishes.** This is Mathlib's
`AlternatingMap.map_basis_eq_zero_iff` with values in an arbitrary module rather than in `R`. -/
theorem map_basis_eq_zero_iff' [Finite ι] (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N) :
    f e = 0 ↔ f = 0 :=
  map_basis_inj e (g := 0)

/-- **A nonzero top-degree alternating map does not vanish on a basis.** This is Mathlib's
`AlternatingMap.map_basis_ne_zero_iff` with values in an arbitrary module rather than in `R`. -/
theorem map_basis_ne_zero_iff' [Finite ι] (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N) :
    f e ≠ 0 ↔ f ≠ 0 :=
  not_congr (f.map_basis_eq_zero_iff' e)

/-- Proportionality of top-degree alternating maps on a basis extends to every tuple, even when
their finite index types are identified by an equivalence. The factor may be any scalar whose action
on the codomain commutes with that of `R`. -/
theorem apply_comp_equiv_eq_smul_of_apply_basis {ι' S : Type*} [Finite ι] [DistribSMul S N]
    [SMulCommClass R S N] (e : ι' ≃ ι) (α : M [⋀^ι']→ₗ[R] N)
    (ω : M [⋀^ι]→ₗ[R] N) (B : Basis ι R M) (c : S) (hB : α (B ∘ e) = c • ω B) (v : ι → M) :
    α (v ∘ e) = c • ω v :=
  have := SMulCommClass.symm R S N
  congr($((map_basis_inj B (f := α.domDomCongr e)
    (g := (DistribSMul.toLinearMap R N c).compAlternatingMap ω)).1 hB) v)

/-- `Fin.cast` specialization of `AlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis`. -/
theorem apply_comp_fin_cast_eq_smul_of_apply_basis {S : Type*} [DistribSMul S N]
    [SMulCommClass R S N] {m n : ℕ} (h : m = n) (α : M [⋀^Fin m]→ₗ[R] N)
    (ω : M [⋀^Fin n]→ₗ[R] N) (B : Basis (Fin n) R M) (c : S)
    (hB : α (B ∘ Fin.cast h) = c • ω B) (v : Fin n → M) :
    α (v ∘ Fin.cast h) = c • ω v := by
  have hcast : ⇑(finCongr h) = Fin.cast h := funext (finCongr_apply h)
  simpa only [hcast] using
    apply_comp_equiv_eq_smul_of_apply_basis (finCongr h) α ω B c
      (by simpa only [hcast] using hB) v

end Semiring

section CommSemiring

variable {ι R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **Proportionality of top-degree alternating maps over a commutative semiring.** Given a finite
basis `b` of `M`, any scalar-valued top-degree alternating form `ω` and module-valued top-degree
alternating map `ω'` satisfy `ω u • ω' v = ω v • ω' u` for all tuples `u` and `v`. -/
theorem apply_smul_apply_comm [Finite ι] (b : Basis ι R M)
    (ω : M [⋀^ι]→ₗ[R] R) (ω' : M [⋀^ι]→ₗ[R] N) (u v : ι → M) :
    ω u • ω' v = ω v • ω' u := by
  -- Both sides are alternating in `u`, so it suffices to take `u = b`, and then also `v = b`.
  have h (w : ι → M) : ω w • ω' b = ω b • ω' w :=
    congr($((map_basis_inj b (f := ω.smulRight (ω' b)) (g := ω b • ω')).1 rfl) w)
  exact congr($((map_basis_inj b (f := ω.smulRight (ω' v)) (g := ω v • ω')).1 (h v).symm) u)

/-- **A top-degree alternating map is determined by its value where a scalar form takes the value
`1`.** On a free module whose rank is the number of variables, `φ v = ω v • φ b` whenever
`ω b = 1`, for `φ` with values in any module. -/
theorem apply_eq_smul_of_apply_eq_one [Fintype ι] [Module.Free R M]
    (h : finrank R M = Fintype.card ι) (φ : M [⋀^ι]→ₗ[R] N) (ω : M [⋀^ι]→ₗ[R] R)
    {b : ι → M} (hb : ω b = 1) (v : ι → M) : φ v = ω v • φ b := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R N
    exact Subsingleton.elim _ _
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim v b, hb, one_smul]
  let B := Module.Free.chooseBasis R M
  -- Over a semiring a basis may have fewer elements than the rank, but not more.
  have hcard : Cardinal.mk (Module.Free.ChooseBasisIndex R M) ≤ Fintype.card ι :=
    ((Cardinal.toNat_eq_iff Fintype.card_ne_zero).1 h) ▸ B.linearIndependent.cardinal_le_rank
  have : Finite (Module.Free.ChooseBasisIndex R M) :=
    Cardinal.mk_lt_aleph0_iff.1 (hcard.trans_lt Cardinal.natCast_lt_aleph0)
  cases nonempty_fintype (Module.Free.ChooseBasisIndex R M)
  rw [Cardinal.mk_fintype, Nat.cast_le] at hcard
  rcases hcard.eq_or_lt with hcard | hcard
  · have := apply_smul_apply_comm (B.reindex (Fintype.equivOfCardEq hcard)) ω φ b v
    rwa [hb, one_smul] at this
  · -- With fewer basis vectors than variables `ω` vanishes, which contradicts `ω b = 1`.
    have hω : ω = 0 := B.ext_alternating fun w hw ↦
      absurd (Fintype.card_le_of_injective w hw) hcard.not_ge
    simp [hω] at hb

/-- **Top-degree alternating forms on a product are multiplicative on block families once they are
on one block basis.** Let `Φ`, `Φ₁`, and `Φ₂` be top-degree forms on `V × W`, `V`, and `W`, where
`Φ₁` is scalar-valued and `Φ` and `Φ₂` take values in the same module. If
`Φ((B₁, 0), (0, B₂)) = Φ₁(B₁) • Φ₂(B₂)` for bases `B₁` of `V` and `B₂` of `W`, then
`Φ((u, 0), (0, w)) = Φ₁(u) • Φ₂(w)` for all families `u` in `V` and `w` in `W`. -/
theorem apply_sumElim_eq_smul_of_apply_basis {V W ι₁ ι₂ : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] [Finite ι₁] [Finite ι₂]
    (Φ : (V × W) [⋀^ι₁ ⊕ ι₂]→ₗ[R] N) (Φ₁ : V [⋀^ι₁]→ₗ[R] R) (Φ₂ : W [⋀^ι₂]→ₗ[R] N)
    (B₁ : Basis ι₁ R V) (B₂ : Basis ι₂ R W)
    (h : Φ (Sum.elim (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))) = Φ₁ B₁ • Φ₂ B₂)
    (u : ι₁ → V) (w : ι₂ → W) :
    Φ (Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j))) = Φ₁ u • Φ₂ w := by
  let restrict : ((V × W) [⋀^ι₂]→ₗ[R] N) →ₗ[R] W [⋀^ι₂]→ₗ[R] N :=
    { toFun g := g.compLinearMap (LinearMap.inr R V W)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  -- `Ψ u w` is the left-hand side, alternating in `u` with values in alternating maps of `w`.
  let Ψ : V [⋀^ι₁]→ₗ[R] W [⋀^ι₂]→ₗ[R] N :=
    (restrict.compAlternatingMap Φ.currySum).compLinearMap (LinearMap.inl R V W)
  have hΨ (u : ι₁ → V) (w : ι₂ → W) :
      Ψ u w = Φ (Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j))) :=
    currySum_apply Φ _ _
  have h' : Ψ = Φ₁.smulRight Φ₂ :=
    (map_basis_inj B₁).1 ((map_basis_inj B₂).1 ((hΨ B₁ B₂).trans h))
  rw [← hΨ, h']
  rfl

/-- `Fin.append` form of `AlternatingMap.apply_sumElim_eq_smul_of_apply_basis`: if a top-degree
form `Φ` on `V × W` agrees with `Φ₁ • Φ₂` on the concatenated block basis `((B₁, 0), (0, B₂))`,
then it agrees with `Φ₁ • Φ₂` on every concatenated block family `((u, 0), (0, w))`. -/
theorem apply_append_eq_smul_of_apply_basis {V W : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] {k l K : ℕ} (hK : K = k + l)
    (Φ : (V × W) [⋀^Fin K]→ₗ[R] N) (Φ₁ : V [⋀^Fin k]→ₗ[R] R) (Φ₂ : W [⋀^Fin l]→ₗ[R] N)
    (B₁ : Basis (Fin k) R V) (B₂ : Basis (Fin l) R W)
    (h : Φ (fun r ↦ Fin.append (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))
      (Fin.cast hK r)) = Φ₁ B₁ • Φ₂ B₂) (u : Fin k → V) (w : Fin l → W) :
    Φ (fun r ↦ Fin.append (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j)) (Fin.cast hK r)) =
      Φ₁ u • Φ₂ w := by
  -- `Φ'` is `Φ` with its variables indexed by the two blocks.
  let Φ' := Φ.domDomCongr ((finCongr hK).trans finSumFinEquiv.symm)
  have hΦ' (a : Fin k → V × W) (b : Fin l → V × W) :
      Φ' (Sum.elim a b) = Φ fun r ↦ Fin.append a b (Fin.cast hK r) := by
    simp [Φ', ← Fin.sumElim_comp_finSumFinEquiv_symm, Function.comp_def]
  rw [← hΦ'] at h ⊢
  exact apply_sumElim_eq_smul_of_apply_basis Φ' Φ₁ Φ₂ B₁ B₂ h u w

end CommSemiring

section RankTwo

/-- **Rank-two expansion for an alternating 2-form.** On a free module of rank two, every
alternating 2-form `f` satisfies `f ![z, y] • x + f ![x, z] • y = f ![x, y] • z`. -/
theorem smul_add_smul_eq_smul_of_finrank_eq_two {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S)
    (hM : Module.finrank S M = 2) (x y z : M) :
    f ![z, y] • x + f ![x, z] • y = f ![x, y] • z := by
  rcases subsingleton_or_nontrivial S with _ | _
  · have := Module.subsingleton S M
    exact Subsingleton.elim _ _
  have := Module.finite_of_finrank_eq_succ hM
  let b : Module.Basis (Fin 2) S M := Module.finBasisOfFinrankEq S M hM
  have hexp (v w : M) :
      f ![v, w] = f b * (b.repr v 0 * b.repr w 1 - b.repr w 0 * b.repr v 1) := by
    have hdet := congrArg (fun g : M [⋀^Fin 2]→ₗ[S] S ↦ g ![v, w]) (f.eq_smul_basis_det b)
    rw [smul_apply, smul_eq_mul, b.det_apply, Matrix.det_fin_two] at hdet
    simpa [b.toMatrix_apply] using hdet
  apply b.repr.injective
  ext k
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hexp]
  fin_cases k <;> dsimp <;> ring

/-- **Two vectors on which an alternating 2-form takes a unit value span the module.** On a free
module of rank two, if `f ![x, y]` is a unit, then every vector is a linear combination of `x` and
`y`. -/
theorem mem_span_pair_of_isUnit_map {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S) (hM : Module.finrank S M = 2) {x y : M}
    (hxy : IsUnit (f ![x, y])) (z : M) : z ∈ Submodule.span S {x, y} := by
  rw [← Submodule.smul_mem_iff_of_isUnit _ hxy,
    ← f.smul_add_smul_eq_smul_of_finrank_eq_two hM x y z]
  exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩

/-- On a free module of rank two, an alternating 2-form taking a unit value on some pair is
nondegenerate: any vector orthogonal to all vectors is zero. -/
theorem eq_zero_of_forall_map_vecCons_eq_zero {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S) (hM : Module.finrank S M = 2)
    {x y : M} (hxy : IsUnit (f ![x, y])) {z : M} (hz : ∀ w, f ![z, w] = 0) : z = 0 := by
  have hexp := f.smul_add_smul_eq_smul_of_finrank_eq_two hM x y z
  have hxz : f ![x, z] = 0 := by
    have hswap := f.map_swap ![z, x] (i := 0) (j := 1) Fin.zero_ne_one
    simpa [hz x] using hswap
  rw [hz y, hxz, zero_smul, zero_smul, add_zero] at hexp
  obtain ⟨u, hu⟩ := hxy
  have hzu : u • z = 0 := by rw [Units.smul_def, hu, ← hexp]
  simpa using congrArg (u⁻¹ • ·) hzu

/-- A rank-two alternating form that takes a unit value induces a perfect pairing. -/
theorem isPerfPair_toBilinMap_of_isUnit {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S)
    (hM : Module.finrank S M = 2) {x y : M} (hxy : IsUnit (f ![x, y])) :
    f.toMultilinearMap.toBilinMap.IsPerfPair := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact LinearMap.isPerfPair_of_subsingleton _
  have := Module.finite_of_finrank_eq_succ hM
  let b := Module.finBasisOfFinrankEq S M hM
  have hu : IsUnit (f b) := by
    have h := congrArg (fun g : M [⋀^Fin 2]→ₗ[S] S ↦ g ![x, y]) (f.eq_smul_basis_det b)
    rw [smul_apply, smul_eq_mul] at h
    exact isUnit_of_mul_isUnit_left (h ▸ hxy)
  apply b.isPerfPair_of_isUnit_det b
  have hb : ![b 0, b 1] = (b : Fin 2 → M) := by ext i; fin_cases i <;> rfl
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix₂_apply, MultilinearMap.toBilinMap_apply, coe_multilinearMap,
    f.map_vecCons_self, f.map_vecCons_swap (b 1) (b 0), hb, zero_mul, mul_neg, sub_neg_eq_add,
    zero_add]
  exact hu.mul hu

/-- On a free module of rank two, an alternating 2-form taking a unit value on some pair
identifies the module with its dual via `v ↦ (w ↦ f ![v, w])`. -/
noncomputable def dualEquivOfIsUnit {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S)
    (hM : Module.finrank S M = 2) {x y : M} (hxy : IsUnit (f ![x, y])) :
    M ≃ₗ[S] Dual S M :=
  letI := f.isPerfPair_toBilinMap_of_isUnit hM hxy
  f.toMultilinearMap.toBilinMap.toPerfPair

/-- Evaluation of `AlternatingMap.dualEquivOfIsUnit`:
`(dualEquivOfIsUnit f hM hxy v) w = f ![v, w]`. -/
@[simp]
theorem dualEquivOfIsUnit_apply_apply {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S)
    (hM : Module.finrank S M = 2) {x y : M} (hxy : IsUnit (f ![x, y])) (v w : M) :
    dualEquivOfIsUnit f hM hxy v w = f ![v, w] := by
  rw [dualEquivOfIsUnit, LinearMap.toPerfPair_apply, MultilinearMap.toBilinMap_apply,
    coe_multilinearMap]

/-- The linear map underlying orientation duality is the associated bilinear form. -/
theorem dualEquivOfIsUnit_toLinearMap {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S)
    (hM : Module.finrank S M = 2) {x y : M} (hxy : IsUnit (f ![x, y])) :
    (dualEquivOfIsUnit f hM hxy).toLinearMap = f.toMultilinearMap.toBilinMap := by
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.coe_toLinearMap, dualEquivOfIsUnit, LinearMap.toLinearMap_toPerfPair]

end RankTwo

section AboveTopDegree

universe uM uN uP uι

/-- Over any domain, an alternating map valued in a torsion-free module vanishes when the cardinal
rank of its domain is strictly less than the cardinality of its index type. -/
theorem eq_zero_of_rank_lt {K : Type*} {M : Type uM} {N : Type uN} {ι : Type uι}
    [Ring K] [IsDomain K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [Module.IsTorsionFree K N] (f : M [⋀^ι]→ₗ[K] N)
    (h : Cardinal.lift.{uι} (Module.rank K M) < Cardinal.lift.{uM} (Cardinal.mk ι)) : f = 0 := by
  ext v
  exact f.map_linearDependent v fun hv ↦ hv.cardinal_lift_le_rank.not_gt h

/-- Over any domain, the pullback of an alternating map valued in a torsion-free module along a
linear map vanishes when the cardinal rank of the map's range is strictly less than the cardinality
of the index type. -/
theorem compLinearMap_eq_zero_of_rank_range_lt {K : Type*} {M : Type uM} {N : Type uN}
    {P : Type uP} {ι : Type uι} [Ring K] [IsDomain K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] [Module.IsTorsionFree K P]
    (f : N [⋀^ι]→ₗ[K] P) (A : M →ₗ[K] N)
    (h : Cardinal.lift.{uι} (Module.rank K (LinearMap.range A)) <
      Cardinal.lift.{uN} (Cardinal.mk ι)) :
    f.compLinearMap A = 0 := by
  have h0 : f.compLinearMap (LinearMap.range A).subtype = 0 := eq_zero_of_rank_lt _ h
  ext v
  simpa [Function.comp_def] using congr($h0 fun i ↦ ⟨A (v i), LinearMap.mem_range_self _ _⟩)

end AboveTopDegree

section Domain

variable {ι K M N : Type*} [Ring K] [IsDomain K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

/-- Over a domain, every vector has a nonzero multiple in the span of a linearly independent family
with as many members as the rank. -/
private theorem exists_smul_mem_span_range [Fintype ι] [Nonempty ι]
    (hι : Fintype.card ι = finrank K M) {v : ι → M} (hv : LinearIndependent K v) (x : M) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ Submodule.span K (Set.range v) := by
  by_contra! h
  let e := Fintype.equivFin ι
  have hli : LinearIndependent K (Fin.cons x (v ∘ e.symm) : Fin (Fintype.card ι + 1) → M) := by
    refine (hv.comp _ e.symm.injective).finCons' _ _ fun c y hy hcy ↦ ?_
    by_contra hc
    refine h c hc ?_
    rw [eq_neg_of_add_eq_zero_left hcy]
    exact neg_mem (by rwa [e.symm.surjective.range_comp] at hy)
  have hle := hli.cardinal_lift_le_rank
  rw [(Cardinal.toNat_eq_iff Fintype.card_ne_zero).1 hι.symm, Cardinal.mk_fin,
    Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le] at hle
  omega

/-- **A nonzero top-degree map vanishes exactly on linearly dependent families.** Over any domain,
a nonzero alternating map `ω` of degree `finrank K M`, with values in a torsion-free module,
vanishes on a family `v` exactly when `v` is linearly dependent. -/
theorem map_eq_zero_iff_not_linearIndependent [IsTorsionFree K N] [Fintype ι]
    (hι : Fintype.card ι = finrank K M) {ω : M [⋀^ι]→ₗ[K] N} (hω : ω ≠ 0)
    {v : ι → M} : ω v = 0 ↔ ¬LinearIndependent K v := by
  refine ⟨fun h hv ↦ hω (ext fun w ↦ ?_), fun hv ↦ ω.map_linearDependent v hv⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim w v, h, zero_apply]
  classical
  -- Free the arguments one at a time, starting from tuples of members of `v`.
  have hfree (s : Finset ι) : ∀ w : ι → M, (∀ i ∉ s, w i ∈ Set.range v) → ω w = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      choose σ hσ using fun i ↦ hw i (Finset.notMem_empty i)
      obtain rfl : v ∘ σ = w := funext hσ
      by_cases hi : Function.Injective σ
      · simpa [h] using ω.map_perm v (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hi))
      · exact ω.map_eq_zero_of_not_injective _ (hi ∘ Function.Injective.of_comp)
    | insert i s _ ih =>
      intro w hw
      obtain ⟨a, ha, hmem⟩ := exists_smul_mem_span_range hι hv (w i)
      have hker : Submodule.span K (Set.range v) ≤ (ω.toMultilinearMap.toLinearMap w i).ker :=
        Submodule.span_le.2 <| by
          rintro _ ⟨k, rfl⟩
          exact ih _ fun j hj ↦ by
            rcases eq_or_ne j i with rfl | hji
            · simp
            · simpa [hji] using hw j (by simp [hji, hj])
      have h0 : a • ω w = 0 := by simpa using hker hmem
      exact (smul_eq_zero.1 h0).resolve_left ha
  exact hfree Finset.univ w (by simp)

end Domain

/-- **A top-degree map with a nonzero vector in its kernel vanishes.** Over a commutative domain, if
`M` is torsion-free of rank `n + 1` and `ι_v ω = 0` for a nonzero vector `v`, then the top-degree
alternating map `ω`, with values in any torsion-free module, is zero. -/
theorem eq_zero_of_curryLeft_eq_zero {R M N : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [IsTorsionFree R M] [AddCommGroup N] [Module R N] [IsTorsionFree R N] {n : ℕ}
    (hn : finrank R M = n + 1) (ω : M [⋀^Fin (n + 1)]→ₗ[R] N) {v : M} (hv : v ≠ 0)
    (hω : ω.curryLeft v = 0) : ω = 0 := by
  by_contra h
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank hn.ge
  have hι : Fintype.card (Fin (n + 1)) = finrank R M := by simp [hn]
  -- Some member `b j` of an independent family can be exchanged for a multiple of `v`.
  obtain ⟨a, ha, hav⟩ := exists_smul_mem_span_range hι hb v
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hav
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! hc0
    exact smul_ne_zero ha hv (by simpa [hc0] using hc.symm)
  have hsum : c j • ω b = 0 := by
    rw [← ω.map_update_sum_smul b (Finset.mem_univ j), hc, ω.map_update_smul,
      map_eq_zero_of_curryLeft_eq_zero hω (Function.update_self j v b), smul_zero]
  exact (map_eq_zero_iff_not_linearIndependent hι h).1 ((smul_eq_zero.1 hsum).resolve_left hj) hb

/-- **A top-degree map is determined by an interior product on a hyperplane.** Let `M` be free of
rank `n + 1` over a commutative ring and let `f v` act injectively on `N`; over a field `f v ≠ 0`
suffices. A top-degree alternating map `ω` with values in `N` vanishes exactly when
the interior product `ι_v ω` vanishes on the hyperplane `ker f`. -/
theorem curryLeft_compLinearMap_subtype_eq_zero_iff {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [AddCommGroup N] [Module R N] {n : ℕ}
    (hn : finrank R M = n + 1) (ω : M [⋀^Fin (n + 1)]→ₗ[R] N) {f : Dual R M} {v : M}
    (hv : IsSMulRegular N (f v)) :
    (ω.curryLeft v).compLinearMap (LinearMap.ker f).subtype = 0 ↔ ω = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, zero_compLinearMap]⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R N
    exact ext fun _ ↦ Subsingleton.elim _ _
  -- `f v • u i - f (u i) • v` lies in `ker f`, and `ι_v ω` does not see the multiples of `v`.
  have hcurry : ω.curryLeft v = 0 := by
    ext u
    refine hv.pow n (?_ : f v ^ n • ω.curryLeft v u = f v ^ n • (0 : N))
    have hu := congr($h fun i ↦ ⟨f v • u i + -f (u i) • v, by simp [mul_comm]⟩)
    rw [zero_apply] at hu
    rw [smul_zero, ← hu]
    cases n with
    | zero =>
      rw [pow_zero, one_smul]
      exact congrArg (ω.curryLeft v) (Subsingleton.elim _ _)
    | succ n =>
      have := map_add_smul_of_curryLeft_eq_zero (ω.curryLeft_same v) (fun i ↦ f v • u i)
        fun i ↦ -f (u i)
      simpa [Function.comp_def, (ω.curryLeft v).map_smul_univ] using this.symm
  -- Hence the coordinates of `v` kill the value of `ω` on a basis, and so does `f v`.
  have := Module.finite_of_finrank_eq_succ hn
  let b := Module.finBasisOfFinrankEq R M hn
  have hcoord (i : Fin (n + 1)) : b.repr v i • ω b = 0 := by
    have hi := ω.map_update_sum_smul b (Finset.mem_univ i) (b.repr v)
    rw [b.sum_repr] at hi
    rw [← hi]
    exact map_eq_zero_of_curryLeft_eq_zero hcurry (Function.update_self i v b)
  refine (map_basis_eq_zero_iff' b ω).1 (hv (?_ : f v • ω b = f v • (0 : N)))
  rw [smul_zero, ← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul, mul_comm (b.repr v _), mul_smul,
    hcoord, smul_zero, Finset.sum_const_zero]

section DivisionRing

variable {K V N : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup N]
  [Module K N]

/-- **A top-degree alternating map is determined by any tuple on which a scalar top-degree form
does not vanish.** Over a division ring `K`, if `ω` is a scalar-valued top-degree form on `V` with
`ω u ≠ 0`, then every module-valued top-degree alternating map `ω'` on `V` satisfies
`ω' v = (ω v / ω u) • ω' u`. -/
theorem apply_eq_div_smul {ι : Type*} [Fintype ι] (hV : finrank K V = Fintype.card ι)
    (ω : V [⋀^ι]→ₗ[K] K) (ω' : V [⋀^ι]→ₗ[K] N) {u : ι → V} (hω : ω u ≠ 0) (v : ι → V) :
    ω' v = (ω v / ω u) • ω' u := by
  -- The difference of the two sides vanishes on `u`, which is linearly independent.
  let α := ω' - (LinearMap.toSpanSingleton K N ((ω u)⁻¹ • ω' u)).compAlternatingMap ω
  have hu : LinearIndependent K u := by
    by_contra hu
    exact hω (ω.map_linearDependent u hu)
  have hα : α = 0 := by
    by_contra hα
    exact (map_eq_zero_iff_not_linearIndependent hV.symm hα).1 (by simp [α, hω]) hu
  simpa [α, sub_eq_zero, div_eq_mul_inv, mul_smul] using congr($hα v)

/-- **A nonzero area form vanishes exactly on parallel pairs.** On a space of dimension two, a
nonzero alternating map `ω` of degree two, with values in any module, vanishes on `(u, w)`, for a
nonzero `u`, exactly when `w` is a multiple of `u`. -/
theorem map_eq_zero_iff_exists_smul_eq (hV : finrank K V = 2) {ω : V [⋀^Fin 2]→ₗ[K] N}
    (hω : ω ≠ 0) {u : V} (hu : u ≠ 0) (w : V) : ω ![u, w] = 0 ↔ ∃ a : K, a • u = w := by
  rw [map_eq_zero_iff_not_linearIndependent (by simp [hV]) hω, LinearIndependent.pair_iff' hu]
  simp only [not_forall, not_not]

end DivisionRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- In dimension `n + 1`, if every `u i` lies in `ker f`, then
`f W • ω (Matrix.vecCons W' u) = f W' • ω (Matrix.vecCons W u)`.
This proportionality identity holds for any module codomain, including when either
functional value vanishes. -/
theorem smul_map_vecCons_eq {N : Type*} [AddCommGroup N] [Module K N]
    (ω : V [⋀^Fin (n + 1)]→ₗ[K] N) (hn : finrank K V = n + 1) (f : Dual K V)
    {u : Fin n → V} (hu : ∀ i, f (u i) = 0) (W W' : V) :
    f W • ω (Matrix.vecCons W' u) = f W' • ω (Matrix.vecCons W u) := by
  by_cases hf : f = 0
  · simp [hf]
  have := Module.finite_of_finrank_eq_succ hn
  have hker : finrank K (LinearMap.ker f) = n := by
    have := Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  -- The difference and all the `u i` lie in the `n`-dimensional kernel.
  let v : LinearMap.ker f := ⟨f W • W' - f W' • W, by simp [mul_comm]⟩
  let u' : Fin n → LinearMap.ker f := fun i ↦ ⟨u i, LinearMap.mem_ker.mpr (hu i)⟩
  have hz := (ω.compLinearMap (LinearMap.ker f).subtype).map_linearDependent
    (Matrix.vecCons v u') (by
      intro hli
      have := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, hker] at this
      omega)
  rw [← curryLeft_apply_apply] at hz
  simpa [v, u', sub_eq_zero] using hz

end AlternatingMap

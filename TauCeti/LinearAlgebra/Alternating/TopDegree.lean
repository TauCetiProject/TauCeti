/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Top-degree alternating forms and hyperplanes

Let `V` be a vector space of dimension `n + 1`, let `f` be a covector and `v` a vector with
`f v = 1`, so that `V = K v ⊕ ker f`. A top-degree alternating map `ω` on `V`, with
values in any module, is determined by the interior product `ι_v ω` restricted to the hyperplane
`ker f`: a basis `b` of `ker f` extends to the basis `(v, b₀, …, b_(n-1))` of `V`, on which `ω`
takes the value `(ι_v ω)(b)`. Hence `ω` vanishes exactly when this restriction does
(`AlternatingMap.curryLeft_compLinearMap_subtype_eq_zero_iff`). For a nonzero vector `v`
some covector takes the value `1` at `v`, so a top-degree form `ω` with `ι_v ω = 0` vanishes
(`AlternatingMap.eq_zero_of_curryLeft_eq_zero`).

If all vectors in a tuple `u` lie in `ker f`, evaluations on `Matrix.vecCons W u` are
proportional to `f W` (`AlternatingMap.smul_map_vecCons_eq`). In dimension two this compares
area contractions with conormal values, providing the linear-algebra input for independence
of boundary orientation from the choice of inward transverse vector.

A nonzero top-degree form vanishes exactly on the linearly dependent families
(`AlternatingMap.map_eq_zero_iff_not_linearIndependent`): a linearly independent family of the
right size is a basis, on which a nonzero form does not vanish. In dimension two this says that
`ω (u, w) = 0` for a nonzero `u` exactly when `w` is a multiple of `u`
(`AlternatingMap.map_eq_zero_iff_exists_smul_eq`).

An alternating map of top degree with values in any module vanishes exactly when it vanishes on a
basis (`AlternatingMap.map_basis_eq_zero_iff'`), the module-valued form of Mathlib's
`AlternatingMap.map_basis_eq_zero_iff`. Over a commutative ring, any scalar-valued top-degree form
`ω` and module-valued top-degree map `ω'` satisfy `ω u • ω' v = ω v • ω' u`
(`AlternatingMap.apply_smul_apply_comm`); on a free module of rank the degree, `ω u = 1` turns this
into `ω' v = ω v • ω' u` (`AlternatingMap.apply_eq_smul_of_apply_eq_one`). Moreover, proportionality
on a basis extends to every tuple even across an equivalence of finite index types
(`AlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis`, with a `Fin.cast` specialization
`AlternatingMap.apply_comp_fin_cast_eq_smul_of_apply_basis`), and a top-degree form on a product
`V × W` agreeing with a product of top-degree forms on one block basis agrees with it on every block
family (`AlternatingMap.apply_sumElim_eq_smul_of_apply_basis` and
`AlternatingMap.apply_append_eq_smul_of_apply_basis`). Over a field, if `ω u ≠ 0` then
`ω' v = (ω v / ω u) • ω' u` (`AlternatingMap.apply_eq_div_smul`).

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

section Module

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **A top-degree alternating map vanishing on a basis vanishes.** This is Mathlib's
`AlternatingMap.map_basis_eq_zero_iff` with values in an arbitrary module rather than in `R`. -/
theorem map_basis_eq_zero_iff' [Finite ι] (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N) :
    f e = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_apply]⟩
  cases nonempty_fintype ι
  classical
  -- `f` is its value on `e` times the determinant of `e`.
  rw [eq_basis_det_smulRight e f, h]
  ext v
  rw [smulRight_apply, smul_zero, zero_apply]

/-- **A nonzero top-degree alternating map does not vanish on a basis.** This is Mathlib's
`AlternatingMap.map_basis_ne_zero_iff` with values in an arbitrary module rather than in `R`. -/
theorem map_basis_ne_zero_iff' [Finite ι] (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N) :
    f e ≠ 0 ↔ f ≠ 0 :=
  not_congr (f.map_basis_eq_zero_iff' e)

/-- **Proportionality of top-degree alternating maps over a commutative ring.** Given a finite
basis `b` of `M`, any scalar-valued top-degree alternating form `ω` and module-valued top-degree
alternating map `ω'` satisfy `ω u • ω' v = ω v • ω' u` for all tuples `u` and `v`. -/
theorem apply_smul_apply_comm [Finite ι] (b : Basis ι R M)
    (ω : M [⋀^ι]→ₗ[R] R) (ω' : M [⋀^ι]→ₗ[R] N) (u v : ι → M) :
    ω u • ω' v = ω v • ω' u := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hωu := congr($(eq_basis_det_smulRight b ω) u)
  have hω'v := congr($(eq_basis_det_smulRight b ω') v)
  have hωv := congr($(eq_basis_det_smulRight b ω) v)
  have hω'u := congr($(eq_basis_det_smulRight b ω') u)
  simp only [smulRight_apply, smul_eq_mul] at hωu hω'v hωv hω'u
  rw [hωu, hω'v, hωv, hω'u, smul_smul, smul_smul]
  congr 1
  ring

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
  have := Module.finite_of_finrank_pos (h.symm ▸ Fintype.card_pos)
  let e := (Module.finBasisOfFinrankEq R M h).reindex (Fintype.equivFin ι).symm
  rw [← apply_smul_apply_comm e ω φ b v, hb, one_smul]

/-- Proportionality of top-degree alternating maps on a basis extends to every tuple, even when
their finite index types are identified by an equivalence. -/
theorem apply_comp_equiv_eq_smul_of_apply_basis {ι' : Type*} [Finite ι] (e : ι' ≃ ι)
    (α : M [⋀^ι']→ₗ[R] N) (ω : M [⋀^ι]→ₗ[R] N) (B : Basis ι R M) (c : R)
    (hB : α (B ∘ e) = c • ω B) (v : ι → M) :
    α (v ∘ e) = c • ω v := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype ι' := Fintype.ofEquiv ι e.symm
  have hα := congr($(eq_basis_det_smulRight (B.reindex e.symm) α) (v ∘ e))
  have hω := congr($(eq_basis_det_smulRight B ω) v)
  simp only [smulRight_apply, Basis.coe_reindex, Equiv.symm_symm, hB, Basis.det_reindex,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hα hω
  rw [hα, smul_comm, ← hω]

/-- `Fin.cast` specialization of `AlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis`. -/
theorem apply_comp_fin_cast_eq_smul_of_apply_basis {m n : ℕ} (h : m = n)
    (α : M [⋀^Fin m]→ₗ[R] N) (ω : M [⋀^Fin n]→ₗ[R] N) (B : Basis (Fin n) R M) (c : R)
    (hB : α (B ∘ Fin.cast h) = c • ω B) (v : Fin n → M) :
    α (v ∘ Fin.cast h) = c • ω v := by
  have hcast : ⇑(finCongr h) = Fin.cast h := funext (finCongr_apply h)
  simpa only [hcast] using
    apply_comp_equiv_eq_smul_of_apply_basis (finCongr h) α ω B c
      (by simpa only [hcast] using hB) v

/-- **Top-degree alternating forms on a product are multiplicative on block families once they are
on one block basis.** Let `Φ`, `Φ₁`, and `Φ₂` be top-degree forms on `V × W`, `V`, and `W`, where
`Φ₁` is scalar-valued and `Φ` and `Φ₂` take values in the same module. If
`Φ((B₁, 0), (0, B₂)) = Φ₁(B₁) • Φ₂(B₂)` for bases `B₁` of `V` and `B₂` of `W`, then
`Φ((u, 0), (0, w)) = Φ₁(u) • Φ₂(w)` for all families `u` in `V` and `w` in `W`. -/
theorem apply_sumElim_eq_smul_of_apply_basis {V W ι₁ ι₂ : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Finite ι₁] [Finite ι₂]
    (Φ : (V × W) [⋀^ι₁ ⊕ ι₂]→ₗ[R] N) (Φ₁ : V [⋀^ι₁]→ₗ[R] R) (Φ₂ : W [⋀^ι₂]→ₗ[R] N)
    (B₁ : Basis ι₁ R V) (B₂ : Basis ι₂ R W)
    (h : Φ (Sum.elim (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))) = Φ₁ B₁ • Φ₂ B₂)
    (u : ι₁ → V) (w : ι₂ → W) :
    Φ (Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j))) = Φ₁ u • Φ₂ w := by
  classical
  let : Fintype ι₁ := Fintype.ofFinite ι₁
  let : Fintype ι₂ := Fintype.ofFinite ι₂
  have hB : ⇑(B₁.prod B₂) = Sum.elim (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j)) := by
    ext (i | j) <;> simp
  have huw : Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j)) =
      Sum.elim (LinearMap.inl R V W ∘ u) (LinearMap.inr R V W ∘ w) := by
    ext (i | j) <;> simp
  have hΦ := congr($(eq_basis_det_smulRight (B₁.prod B₂) Φ)
    (Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j))))
  have hΦ₁ := congr($(eq_basis_det_smulRight B₁ Φ₁) u)
  have hΦ₂ := congr($(eq_basis_det_smulRight B₂ Φ₂) w)
  simp only [smulRight_apply, smul_eq_mul, hB, h] at hΦ hΦ₁ hΦ₂
  rw [hΦ, huw, B₁.prod_det_sumElim B₂ u w, hΦ₁, hΦ₂, smul_smul, smul_smul, mul_right_comm]

/-- `Fin.append` form of `AlternatingMap.apply_sumElim_eq_smul_of_apply_basis`: if a top-degree
form `Φ` on `V × W` agrees with `Φ₁ • Φ₂` on the concatenated block basis `((B₁, 0), (0, B₂))`,
then it agrees with `Φ₁ • Φ₂` on every concatenated block family `((u, 0), (0, w))`. -/
theorem apply_append_eq_smul_of_apply_basis {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {k l K : ℕ} (hK : K = k + l)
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

end Module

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

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- **A top-degree alternating map is determined by any tuple on which a scalar top-degree form
does not vanish.** Over a field `K`, if `ω` is a scalar-valued top-degree form on `V` with
`ω u ≠ 0`, then every module-valued top-degree alternating map `ω'` on `V` satisfies
`ω' v = (ω v / ω u) • ω' u`. -/
theorem apply_eq_div_smul {N ι : Type*} [AddCommGroup N] [Module K N] [Fintype ι]
    (hV : finrank K V = Fintype.card ι) (ω : V [⋀^ι]→ₗ[K] K) (ω' : V [⋀^ι]→ₗ[K] N)
    {u : ι → V} (hω : ω u ≠ 0) (v : ι → V) :
    ω' v = (ω v / ω u) • ω' u := by
  simpa [div_eq_inv_mul] using
    apply_eq_smul_of_apply_eq_one hV ω' ((ω u)⁻¹ • ω) (by simp [hω]) v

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

/-- **A top-degree form is determined by an interior product on a hyperplane.** On a space of
dimension `n + 1`, let `f v = 1`. A top-degree alternating map `ω`, with values in any module,
vanishes exactly when the interior product `ι_v ω` vanishes on the hyperplane `ker f`. -/
theorem curryLeft_compLinearMap_subtype_eq_zero_iff {N : Type*} [AddCommGroup N] [Module K N]
    (hn : finrank K V = n + 1) (ω : V [⋀^Fin (n + 1)]→ₗ[K] N) {f : Dual K V} {v : V}
    (hv : f v = 1) :
    (ω.curryLeft v).compLinearMap (LinearMap.ker f).subtype = 0 ↔ ω = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, zero_compLinearMap]⟩
  have := Module.finite_of_finrank_eq_succ hn
  have hf : f ≠ 0 := fun hf ↦ by simp [hf] at hv
  have hker : finrank K (LinearMap.ker f) = n := by
    have := Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  -- A basis of `ker f`, extended by `v` to a basis of `V`.
  set b := Module.finBasisOfFinrankEq K (LinearMap.ker f) hker
  set c := Basis.mkFinCons v b
    (fun a x hx hax ↦ by simpa [hv, LinearMap.mem_ker.1 hx] using congrArg f hax)
    (fun z ↦ ⟨-f z, by simp [hv]⟩)
  rw [← map_basis_eq_zero_iff' c, Basis.coe_mkFinCons]
  -- `ω` evaluated on the extended basis is `ι_v ω` evaluated on the basis of `ker f`.
  have h' := congrArg (fun g : (LinearMap.ker f) [⋀^Fin n]→ₗ[K] N ↦ g b) h
  simp only [compLinearMap_apply, curryLeft_apply_apply, zero_apply] at h'
  -- `Matrix.vecCons` is `Fin.cons`.
  exact h'

/-- **A top-degree form with a nonzero vector in its kernel vanishes.** On a space of dimension
`n + 1`, if `ι_v ω = 0` for a nonzero vector `v`, then the top-degree alternating map `ω`, with
values in any module, is zero. -/
theorem eq_zero_of_curryLeft_eq_zero {N : Type*} [AddCommGroup N] [Module K N]
    (hn : finrank K V = n + 1) (ω : V [⋀^Fin (n + 1)]→ₗ[K] N) {v : V} (hv : v ≠ 0)
    (hω : ω.curryLeft v = 0) : ω = 0 := by
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one K hv
  rw [← curryLeft_compLinearMap_subtype_eq_zero_iff hn ω hf, hω, zero_compLinearMap]

/-- **A nonzero top-degree form vanishes exactly on linearly dependent families.** On a space
`V`, a nonzero alternating map `ω` of degree `finrank K V`, with values in any module, vanishes on
a family `v` exactly when `v` is linearly dependent. -/
theorem map_eq_zero_iff_not_linearIndependent {N ι : Type*} [AddCommGroup N] [Module K N]
    [Fintype ι] (hι : Fintype.card ι = finrank K V) {ω : V [⋀^ι]→ₗ[K] N} (hω : ω ≠ 0)
    {v : ι → V} : ω v = 0 ↔ ¬LinearIndependent K v := by
  refine ⟨fun h hv ↦ ?_, fun hv ↦ ω.map_linearDependent v hv⟩
  rcases isEmpty_or_nonempty ι with _ | _
  · exact hω (AlternatingMap.ext fun w ↦ by rw [Subsingleton.elim w v, h, zero_apply])
  have := Module.finite_of_finrank_pos (hι ▸ Fintype.card_pos)
  have hb := (map_basis_ne_zero_iff' (basisOfLinearIndependentOfCardEqFinrank' v hv hι) ω).2 hω
  rw [coe_basisOfLinearIndependentOfCardEqFinrank'] at hb
  exact hb h

/-- **A nonzero area form vanishes exactly on parallel pairs.** On a space of dimension two, a
nonzero alternating map `ω` of degree two, with values in any module, vanishes on `(u, w)`, for a
nonzero `u`, exactly when `w` is a multiple of `u`. -/
theorem map_eq_zero_iff_exists_smul_eq {N : Type*} [AddCommGroup N] [Module K N]
    (hV : finrank K V = 2) {ω : V [⋀^Fin 2]→ₗ[K] N} (hω : ω ≠ 0) {u : V} (hu : u ≠ 0)
    (w : V) : ω ![u, w] = 0 ↔ ∃ a : K, a • u = w := by
  rw [map_eq_zero_iff_not_linearIndependent (by simp [hV]) hω, LinearIndependent.pair_iff' hu]
  simp only [not_forall, not_not]

end AlternatingMap

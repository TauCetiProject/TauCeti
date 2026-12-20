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
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Top-degree alternating forms and hyperplanes

Let `V` be a vector space of dimension `n + 1`, let `f` be a covector and `v` a vector with
`f v = 1`, so that `V = K v ⊕ ker f`. A top-degree alternating form `ω` on `V` is determined by
the interior product `ι_v ω` restricted to the hyperplane `ker f`: a basis `b` of `ker f` extends
to the basis `(v, b₀, …, b_(n-1))` of `V`, on which `ω` takes the value `(ι_v ω)(b)`. Hence `ω`
vanishes exactly when this restriction does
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
`AlternatingMap.map_basis_eq_zero_iff`.

On a free rank-two module over a commutative ring, any alternating 2-form `f` satisfies the
expansion `f ![z, y] • x + f ![x, z] • y = f ![x, y] • z`
(`AlternatingMap.smul_add_smul_eq_smul_of_finrank_eq_two`), and if `f ![x, y]` is a
unit then `f` is nondegenerate (`AlternatingMap.eq_zero_of_forall_map_vecCons_eq_zero`).

These are the steps from a top wedge power to nondegeneracy: a two-form with a nonzero vector in
its kernel has vanishing top power, and the top-degree form `α ∧ (dα)ⁿ` on a space of dimension
`2 n + 1` is determined by `(dα)ⁿ` on the hyperplane `ker α`.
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

/-- On a free module of rank two, an alternating 2-form taking a unit value on some pair
identifies the module with its dual via `v ↦ (w ↦ f ![v, w])`. -/
noncomputable def dualEquivOfIsUnit {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S)
    (hM : Module.finrank S M = 2) {x y : M} (hxy : IsUnit (f ![x, y])) :
    M ≃ₗ[S] Dual S M := by
  have h0 (a b : M) : Function.update ![0, b] 0 a = ![a, b] := by ext i; fin_cases i <;> rfl
  have h1 (a b : M) : Function.update ![a, 0] 1 b = ![a, b] := by ext i; fin_cases i <;> rfl
  have hswap (a b : M) : f ![a, b] = -f ![b, a] := by
    simpa using f.map_swap ![b, a] (i := 0) (j := 1) Fin.zero_ne_one
  have hinv : ((hxy.unit⁻¹ : Sˣ) : S) * f ![x, y] = 1 := hxy.val_inv_mul
  exact {
    toFun := fun v ↦
      { toFun := fun w ↦ f ![v, w]
        map_add' := fun w₁ w₂ ↦ by simpa only [h1] using f.map_update_add ![v, 0] 1 w₁ w₂
        map_smul' := fun r w ↦ by
          simpa only [h1, smul_eq_mul, RingHom.id_apply] using f.map_update_smul ![v, 0] 1 r w }
    map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ by
      simpa only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, h0] using
        f.map_update_add ![0, w] 0 v₁ v₂
    map_smul' := fun r v ↦ LinearMap.ext fun w ↦ by
      simpa only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, h0, smul_eq_mul,
        RingHom.id_apply] using f.map_update_smul ![0, w] 0 r v
    invFun := fun φ ↦ hxy.unit⁻¹ • (φ y • x - φ x • y)
    left_inv := fun v ↦ by
      have hmain : f ![v, y] • x - f ![v, x] • y = f ![x, y] • v := by
        rw [← f.smul_add_smul_eq_smul_of_finrank_eq_two hM x y v, hswap v x, neg_smul,
          sub_neg_eq_add]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hmain, Units.smul_def, smul_smul, hinv, one_smul]
    right_inv := fun φ ↦ LinearMap.ext fun z ↦ by
      have hφ := congrArg φ (f.smul_add_smul_eq_smul_of_finrank_eq_two hM x y z)
      simp only [map_add, map_smul, smul_eq_mul] at hφ
      have heval : f ![hxy.unit⁻¹ • (φ y • x - φ x • y), z] =
          ((hxy.unit⁻¹ : Sˣ) : S) * (φ y * f ![x, z] - φ x * f ![y, z]) := by
        have hsm := f.map_update_smul ![0, z] 0 ((hxy.unit⁻¹ : Sˣ) : S) (φ y • x - φ x • y)
        have hsb := f.map_update_sub ![0, z] 0 (φ y • x) (φ x • y)
        have hs1 := f.map_update_smul ![0, z] 0 (φ y) x
        have hs2 := f.map_update_smul ![0, z] 0 (φ x) y
        simp only [h0, smul_eq_mul] at hsm hsb hs1 hs2
        rw [Units.smul_def, hsm, hsb, hs1, hs2]
      have h2 : φ y * f ![x, z] - φ x * -f ![z, y] = f ![x, y] * φ z := by
        rw [mul_neg, sub_neg_eq_add, mul_comm (φ y), mul_comm (φ x), add_comm, hφ]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, heval, hswap y z, h2, ← mul_assoc, hinv,
        one_mul] }

/-- Evaluation of `AlternatingMap.dualEquivOfIsUnit`:
`(dualEquivOfIsUnit f hM hxy v) w = f ![v, w]`. -/
@[simp]
theorem dualEquivOfIsUnit_apply_apply {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [Module.Free S M] (f : M [⋀^Fin 2]→ₗ[S] S)
    (hM : Module.finrank S M = 2) {x y : M} (hxy : IsUnit (f ![x, y])) (v w : M) :
    dualEquivOfIsUnit f hM hxy v w = f ![v, w] :=
  (rfl)

end Module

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

/-- **A top-degree form is determined by an interior product on a hyperplane.** On a space of
dimension `n + 1`, let `f v = 1`. A top-degree alternating form `ω` vanishes exactly when the
interior product `ι_v ω` vanishes on the hyperplane `ker f`. -/
theorem curryLeft_compLinearMap_subtype_eq_zero_iff (hn : finrank K V = n + 1)
    (ω : V [⋀^Fin (n + 1)]→ₗ[K] K) {f : Dual K V} {v : V} (hv : f v = 1) :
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
  rw [← map_basis_eq_zero_iff c, Basis.coe_mkFinCons]
  -- `ω` evaluated on the extended basis is `ι_v ω` evaluated on the basis of `ker f`.
  have h' := congrArg (fun g : (LinearMap.ker f) [⋀^Fin n]→ₗ[K] K ↦ g b) h
  simp only [compLinearMap_apply, curryLeft_apply_apply, zero_apply] at h'
  -- `Matrix.vecCons` is `Fin.cons`.
  exact h'

/-- **A top-degree form with a nonzero vector in its kernel vanishes.** On a space of dimension
`n + 1`, if `ι_v ω = 0` for a nonzero vector `v`, then the top-degree alternating form `ω` is
zero. -/
theorem eq_zero_of_curryLeft_eq_zero (hn : finrank K V = n + 1) (ω : V [⋀^Fin (n + 1)]→ₗ[K] K)
    {v : V} (hv : v ≠ 0) (hω : ω.curryLeft v = 0) : ω = 0 := by
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one K hv
  rw [← curryLeft_compLinearMap_subtype_eq_zero_iff hn ω hf, hω, zero_compLinearMap]

/-- **A nonzero top-degree form vanishes exactly on linearly dependent families.** On a
finite-dimensional space `V`, a nonzero alternating form `ω` of degree `finrank K V` vanishes on a
family `v` exactly when `v` is linearly dependent. -/
theorem map_eq_zero_iff_not_linearIndependent [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank K V) {ω : V [⋀^ι]→ₗ[K] K} (hω : ω ≠ 0) {v : ι → V} :
    ω v = 0 ↔ ¬LinearIndependent K v := by
  refine ⟨fun h hv ↦ ?_, fun hv ↦ ω.map_linearDependent v hv⟩
  have hb := (map_basis_ne_zero_iff (basisOfLinearIndependentOfCardEqFinrank' v hv hι) ω).2 hω
  rw [coe_basisOfLinearIndependentOfCardEqFinrank'] at hb
  exact hb h

/-- **A nonzero area form vanishes exactly on parallel pairs.** On a space of dimension two, a
nonzero alternating form `ω` of degree two vanishes on `(u, w)`, for a nonzero `u`, exactly when
`w` is a multiple of `u`. -/
theorem map_eq_zero_iff_exists_smul_eq (hV : finrank K V = 2) {ω : V [⋀^Fin 2]→ₗ[K] K}
    (hω : ω ≠ 0) {u : V} (hu : u ≠ 0) (w : V) : ω ![u, w] = 0 ↔ ∃ a : K, a • u = w := by
  have := Module.finite_of_finrank_eq_succ hV
  rw [map_eq_zero_iff_not_linearIndependent (by simp [hV]) hω, LinearIndependent.pair_iff' hu]
  simp only [not_forall, not_not]

end AlternatingMap

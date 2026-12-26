/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Torsion.Field
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear maps on bases and on spaces of linear maps

If a semilinear map carries a basis to a basis, coordinates in the first basis determine coordinates
in the second. This file compares such coordinates on two modules related by a linear map, and it
shows that a `σ`-semilinear endomorphism of a vector space carries a basis to a basis if a positive
iterate of it acts on this basis by nonzero scalars.

Let `Φ` and `Ψ` be `σ`-semilinear endomorphisms of `V` and `W`. A `σ`-semilinear endomorphism `H`
of `V →ₗ W` is compatible with evaluation if `H f (Φ x) = Ψ (f x)` for all `f` and `x`; for
invertible `Φ` this is conjugation, `H f = Ψ ∘ f ∘ Φ⁻¹`, and the linear maps fixed by `H` are those
that intertwine `Φ` and `Ψ`. Such an `H` exists as soon as `Φ` maps some basis to a basis, which is
the case if a positive iterate of `Φ` acts on a basis by nonzero scalars. When the same iterate of
`Φ` and of `Ψ` acts diagonally on two bases, compatibility with evaluation determines its action on
the elementary maps between them.

## Main results

* `LinearMap.exists_forall_apply_apply_eq`: if `Φ` maps a basis to a basis, there is a
  `σ`-semilinear `H` with `H f (Φ x) = Ψ (f x)`.
* `LinearMap.repr_eq_repr_apply_of_forall_eq`: if coordinates on a space `U` with a map `U → V` are
  coordinates on `V`, this remains true after applying compatible semilinear maps to both bases.
* `LinearMap.exists_basis_apply_eq_of_iterate_eq_smul`: if a positive iterate of `Φ` acts on a
  basis by nonzero scalars, then `Φ` maps this basis to a basis;
  `LinearMap.exists_basis_iterate_apply_eq_of_iterate_eq_smul`: so do all iterates of `Φ`.
* `LinearMap.iterate_basis_linearMap`: the action of the iterates of `H` on elementary maps.
-/

public section

open Function Module

namespace LinearMap

section Semiring

/-- Let the linear maps `f : U → V` and `f' : U' → V'` form a commutative square with the
`σ`-semilinear maps `Ψ : U → U'` and `Φ : V → V'`, let `Φ` carry a basis `e` to a basis `e'`, and
let `Ψ` carry a basis `b` to a basis `b'`. If the coordinates of `x` in `b` are the coordinates of
`f x` in `e` at the indices `g j`, the same holds for `f'`, `b'` and `e'`. -/
theorem repr_eq_repr_apply_of_forall_eq {R S U U' V V' ι κ : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module S U'] [AddCommMonoid V]
    [Module R V] [AddCommMonoid V'] [Module S V'] {Φ : V →ₛₗ[σ] V'} {Ψ : U →ₛₗ[σ] U'}
    {f : U →ₗ[R] V} {f' : U' →ₗ[S] V'} (hf : ∀ x, f' (Ψ x) = Φ (f x)) {e : Basis ι R V}
    {e' : Basis ι S V'} (he : ∀ i, e' i = Φ (e i)) {b : Basis κ R U} {b' : Basis κ S U'}
    (hb : ∀ j, b' j = Ψ (b j)) {g : κ → ι} (h : ∀ x j, b.repr x j = e.repr (f x) (g j)) (x : U')
    (j : κ) : b'.repr x j = e'.repr (f' x) (g j) := by
  have hcoord : b'.coord j = e'.coord (g j) ∘ₗ f' := b'.ext fun k ↦ by
    rw [comp_apply, Basis.coord_apply, Basis.coord_apply, hb, hf,
      repr_apply_of_forall_apply_eq_smul (a := 1) (b := b) (b' := b') fun i ↦ by simp [hb],
      repr_apply_of_forall_apply_eq_smul (a := 1) (b := e) (b' := e') fun i ↦ by simp [he], h,
      Pi.one_apply, Pi.one_apply]
  exact LinearMap.congr_fun hcoord x

end Semiring

section CommSemiring

variable {R V W ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] {σ : R →+* R}

/-- If a `σ`-semilinear map `Φ : V → V` maps a basis to a basis, then for every `σ`-semilinear map
`Ψ : W → W` there is a `σ`-semilinear map `H` on the linear maps `V → W` that is compatible with
evaluation: `H f (Φ x) = Ψ (f x)`. For invertible `Φ` it is `f ↦ Ψ ∘ f ∘ Φ⁻¹`. -/
theorem exists_forall_apply_apply_eq (Φ : V →ₛₗ[σ] V) (Ψ : W →ₛₗ[σ] W) (e e' : Basis ι R V)
    (he : ∀ i, Φ (e i) = e' i) :
    ∃ H : (V →ₗ[R] W) →ₛₗ[σ] (V →ₗ[R] W), ∀ f x, H f (Φ x) = Ψ (f x) := by
  let H : (V →ₗ[R] W) →ₛₗ[σ] (V →ₗ[R] W) :=
    { toFun f := e'.constr R fun i ↦ Ψ (f (e i))
      map_add' f g := e'.ext fun i ↦ by simp
      map_smul' c f := e'.ext fun i ↦ by simp }
  refine ⟨H, fun f x ↦ ?_⟩
  have h : (H f).comp Φ = Ψ.comp f := e.ext fun i ↦ by
    simp [he, H, Basis.constr_basis]
  exact LinearMap.congr_fun h x

end CommSemiring

section DivisionRing

variable {L V ι : Type*} [DivisionRing L] [AddCommGroup V] [Module L V] {σ : L →+* L}

/-- If a positive iterate of a `σ`-semilinear map `Φ` acts on a basis `e` by nonzero scalars, then
the vectors `Φ (e i)` form a basis. -/
theorem exists_basis_apply_eq_of_iterate_eq_smul {Φ : V →ₛₗ[σ] V} (e : Basis ι L V) {n : ℕ}
    (hn : n ≠ 0) {c : ι → L} (hc : ∀ i, c i ≠ 0) (he : ∀ i, Φ^[n] (e i) = c i • e i) :
    ∃ e' : Basis ι L V, ∀ i, e' i = Φ (e i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hli : LinearIndependent L (Φ ∘ e) := by
    refine linearIndependent_iff'.2 fun s a ha i hi ↦ ?_
    -- applying `Φ ^ m` to a linear relation between the `Φ (e i)` gives one between the `e i`
    have hm (j : ι) : Φ^[m] ((Φ ∘ e) j) = c j • e j := by
      rw [Function.comp_apply, ← iterate_succ_apply, he]
    have h := congrArg Φ^[m] ha
    simp only [TauCeti.iterate_map_sum, TauCeti.iterate_map_smulₛₗ, hm, smul_smul,
      iterate_map_zero] at h
    have h' := linearIndependent_iff'.1 e.linearIndependent s _ h i hi
    exact σ.injective.iterate m (by simpa [hc i, iterate_map_zero] using h')
  have hspan : ⊤ ≤ Submodule.span L (Set.range (Φ ∘ e)) := by
    have hΦ : (⊤ : Submodule L V) ≤ (Submodule.span L (Set.range (Φ ∘ e))).comap Φ := by
      rw [← e.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (hc i), ← he, iterate_succ_apply']
    exact hΦ trivial
  exact ⟨.mk hli hspan, fun i ↦ by simp⟩

/-- If a positive iterate of a `σ`-semilinear map `Φ` acts on a basis `e` by nonzero scalars, then
the vectors `Φ ^ m (e i)` form a basis, for every `m`. -/
theorem exists_basis_iterate_apply_eq_of_iterate_eq_smul {Φ : V →ₛₗ[σ] V} (e : Basis ι L V) {n : ℕ}
    (hn : n ≠ 0) {c : ι → L} (hc : ∀ i, c i ≠ 0) (he : ∀ i, Φ^[n] (e i) = c i • e i) (m : ℕ) :
    ∃ e' : Basis ι L V, ∀ i, e' i = Φ^[m] (e i) := by
  induction m generalizing e c with
  | zero => exact ⟨e, fun _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨e₁, he₁⟩ := exists_basis_apply_eq_of_iterate_eq_smul e hn hc he
    obtain ⟨e', he'⟩ := ih e₁ (fun i ↦ (map_ne_zero σ).2 (hc i)) fun i ↦ by
      rw [he₁, ← iterate_succ_apply, iterate_succ_apply', he, map_smulₛₗ]
    exact ⟨e', fun i ↦ by rw [he', he₁, iterate_succ_apply]⟩

end DivisionRing

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module L W] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W}
  {H : (V →ₗ[L] W) →ₛₗ[σ] (V →ₗ[L] W)}

/-- An elementary map from a source basis vector of exponent `a` to a target basis vector
of exponent `b` has exponent `b - a` in the internal Hom. -/
theorem iterate_basis_linearMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {π : L} (hπ : π ≠ 0)
    (hH : ∀ f x, H f (Φ x) = Ψ (f x))
    (e : Basis ι L V) (f : Basis κ L W) {n : ℕ} {a : ι → ℤ} {b : κ → ℤ}
    (he : ∀ i, Φ^[n] (e i) = π ^ a i • e i)
    (hf : ∀ j, Ψ^[n] (f j) = π ^ b j • f j) (p : κ × ι) :
    H^[n] (e.linearMap f p) = π ^ (b p.1 - a p.2) • e.linearMap f p := by
  apply e.ext
  intro i
  apply (smul_right_injective _ (zpow_ne_zero (a i) hπ))
  dsimp only
  have hiter (k : ℕ) (g : V →ₗ[L] W) (x : V) :
      (H^[k] g) (Φ^[k] x) = Ψ^[k] (g x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hH, ih, iterate_succ_apply']
  have h := hiter n (e.linearMap f p) (e i)
  rw [he, map_smul] at h
  rw [h, LinearMap.smul_apply, smul_smul, Basis.linearMap_apply_apply]
  by_cases hi : p.2 = i
  · subst i
    rw [ite_eq_left rfl, hf, ← zpow_add₀ hπ]
    congr 2
    omega
  · simp [hi, iterate_map_zero]

end LinearMap

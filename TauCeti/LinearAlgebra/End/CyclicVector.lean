/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Group.Submonoid.MulAction

/-!
# Endomorphisms commuting with a family that has a cyclic vector

Let `f : ι → Module.End R M` be a family of endomorphisms and `v : M` a vector such that the
vectors `f i v` span `M`. An endomorphism commuting with every `f i` is determined by its value at
`v`. If moreover `ι` is finite and the `f i` commute with each other, every endomorphism commuting
with every `f i` is a linear combination of the `f i`.

For the iterates of a single endomorphism `T`, evaluation at a cyclic vector gives a linear
equivalence between the centralizer of `T` and the module. Every endomorphism commuting with `T`
is then a polynomial in `T`, over any commutative semiring. The centralizer units act simply
transitively on the cyclic vectors.

## Main results

* `Module.End.eq_of_commute_of_span_eq_top`: two endomorphisms commuting with every `f i` that agree
  at `v` are equal.
* `Module.End.exists_eq_sum_smul_of_commute`: for a finite commuting family, the endomorphisms
  commuting with every `f i` are the linear combinations of the `f i`.
* `Module.End.centralizerEvalEquiv`: evaluation at a cyclic vector is an equivalence.
* `Module.End.exists_aeval_eq_of_commute_of_span_pow_eq_top`,
  `Module.End.centralizer_singleton_eq_adjoin_of_span_pow_eq_top`: the centralizer of an
  endomorphism with a cyclic vector is the algebra `R[T]` of polynomials in it.
* `Module.End.centralizerBasis`: if `x, T x, …, T ^ (n - 1) x` is a basis `b`, then
  `1, T, …, T ^ (n - 1)` is a basis of the centralizer (`Module.End.coe_centralizerBasis_apply`);
  by `Module.End.centralizerBasis_repr_apply`, the coordinates of `g` are those of `g x` in `b`.
* `Module.End.existsUnique_unit_smul_eq_of_span_pow_eq_top`: exactly one centralizer unit carries
  a specified cyclic vector to another.
* `Module.End.exists_linearIndependent_pair_apply`: a nonscalar endomorphism of a free
  module over a domain has a vector linearly independent of its image.
* `Module.End.span_pow_eq_top_of_finrank_eq_two`: a vector independent of its image is cyclic
  on a plane.
-/

public section

namespace Module.End

section Family

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {f : ι → Module.End R M} {v : M}

/-- If the vectors `f i v` span `M`, two endomorphisms commuting with every `f i` that agree at `v`
are equal. -/
theorem eq_of_commute_of_span_eq_top (hv : Submodule.span R (Set.range fun i ↦ f i v) = ⊤)
    {β γ : Module.End R M} (hβ : ∀ i, Commute (f i) β) (hγ : ∀ i, Commute (f i) γ)
    (h : β v = γ v) : β = γ :=
  LinearMap.ext_on_range hv fun i ↦ by
    rw [← (hβ i).apply_apply, h, (hγ i).apply_apply]

/-- **The commutant of a family with a cyclic vector.** Let `f : ι → Module.End R M` be a finite
family of pairwise commuting endomorphisms such that the vectors `f i v` span `M`. Then every
endomorphism commuting with every `f i` is a linear combination of the `f i`. -/
theorem exists_eq_sum_smul_of_commute [Fintype ι]
    (hv : Submodule.span R (Set.range fun i ↦ f i v) = ⊤) (hf : ∀ i j, Commute (f i) (f j))
    {β : Module.End R M} (hβ : ∀ i, Commute (f i) β) : ∃ c : ι → R, β = ∑ i, c i • f i := by
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun R).1 (hv ▸ Submodule.mem_top (x := β v))
  refine ⟨c, eq_of_commute_of_span_eq_top hv hβ
    (fun i ↦ Commute.sum_right _ _ _ fun j _ ↦ (hf i j).smul_right _) ?_⟩
  rw [← hc, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

end Family

open Submodule

section Cyclic

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {T : End R M} {x y : M}

local notation "Z" => Subalgebra.centralizer R (singleton T)

/-- Evaluation at a cyclic vector identifies the centralizer with the module. -/
noncomputable def centralizerEvalEquiv
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) : Z ≃ₗ[R] M :=
  LinearEquiv.ofBijective ((LinearMap.applyₗ x).comp (Z).val.toLinearMap)
    ⟨fun f g h ↦ Subtype.ext (eq_of_commute_of_span_eq_top (f := fun n : ℕ ↦ T ^ n) (v := x) hx
      (Subalgebra.mem_centralizer_singleton_iff.mp f.property).pow_left
      (Subalgebra.mem_centralizer_singleton_iff.mp g.property).pow_left h), by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hx]
      refine span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨T ^ n, Subalgebra.mem_centralizer_singleton_iff.mpr (Commute.self_pow T n)⟩, rfl⟩⟩

/-- The centralizer equivalence sends a commuting endomorphism to its value at `x`. -/
@[simp]
theorem centralizerEvalEquiv_apply
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) (f : Z) :
    centralizerEvalEquiv (T := T) (x := x) hx f = f.val x := by
  -- `LinearEquiv.ofBijective` keeps the given forward map. The composite sends `f`
  -- through the centralizer inclusion to `f.val`, then `LinearMap.applyₗ x` evaluates it at `x`.
  rfl

/-- The inverse equivalence sends `y` to the commuting endomorphism carrying `x` to `y`. -/
@[simp]
theorem centralizerEvalEquiv_symm_apply_apply
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) (y : M) :
    ((centralizerEvalEquiv (T := T) (x := x) hx).symm y).val x = y := by
  rw [← centralizerEvalEquiv_apply hx, LinearEquiv.apply_symm_apply]

/-- The units of the centralizer act simply transitively on cyclic vectors. -/
theorem existsUnique_unit_smul_eq_of_span_pow_eq_top
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤)
    (hy : span R (Set.range fun n : ℕ ↦ (T ^ n) y) = ⊤) :
    ∃! u : (Z)ˣ, u • x = y := by
  let ex := centralizerEvalEquiv (T := T) (x := x) hx
  let ey := centralizerEvalEquiv (T := T) (x := y) hy
  let f := ex.symm y
  let g := ey.symm x
  have hf : f.val x = y := centralizerEvalEquiv_symm_apply_apply hx y
  have hg : g.val y = x := centralizerEvalEquiv_symm_apply_apply hy x
  have hfg : f * g = 1 := by
    apply ey.injective
    simp [ey, hf, hg]
  have hgf : g * f = 1 := by
    apply ex.injective
    simp [ex, hf, hg]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_, ?_⟩
  · simpa only [TauCeti.setLike_units_smul_def, Module.End.smul_def] using hf
  · intro u hu
    rw [TauCeti.setLike_units_smul_def, Module.End.smul_def] at hu
    apply Units.ext
    apply ex.injective
    simp [ex, hu, hf]

/-- A centralizer orbit containing a cyclic vector consists of all cyclic vectors. -/
theorem orbit_eq_setOf_span_pow_eq_top
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) :
    MulAction.orbit (Z)ˣ x = {z | span R (Set.range fun n : ℕ ↦ (T ^ n) z) = ⊤} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    let e := DistribMulAction.toLinearEquiv R M u
    have h : (fun n : ℕ ↦ (T ^ n) (u • x)) = e.toLinearMap ∘ (fun n : ℕ ↦ (T ^ n) x) := by
      funext n
      simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, e,
        DistribMulAction.toLinearEquiv_apply, TauCeti.setLike_units_smul_def,
        Module.End.smul_def]
      exact ((Subalgebra.mem_centralizer_singleton_iff.mp u.val.property).pow_left n).apply_apply x
    rw [Set.mem_ofPred_eq, h, Set.range_comp, ← map_span, hx, Submodule.map_top, e.range]
  · intro hz
    exact (existsUnique_unit_smul_eq_of_span_pow_eq_top
      (T := T) (x := x) (y := z) hx hz).exists

open Polynomial in
/-- **An endomorphism commuting with `T` is a polynomial in `T`** when `T` has a cyclic vector:
if the iterates `T ^ n x`, `n : ℕ`, span `M` and `g` commutes with `T`, then `g = aeval T q` for
some polynomial `q`. -/
theorem exists_aeval_eq_of_commute_of_span_pow_eq_top
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) {g : End R M} (hg : Commute T g) :
    ∃ q : R[X], aeval T q = g := by
  have hle : span R (Set.range fun n : ℕ ↦ (T ^ n) x) ≤
      LinearMap.range (LinearMap.applyₗ x ∘ₗ (aeval T).toLinearMap) :=
    span_le.2 (by rintro _ ⟨n, rfl⟩; exact ⟨X ^ n, by simp⟩)
  obtain ⟨q, hq⟩ := hle (hx ▸ mem_top (x := g x))
  exact ⟨q, eq_of_commute_of_span_eq_top (f := fun n : ℕ ↦ T ^ n) hx
    (fun n ↦ Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R T)
      (Commute.self_pow T n).symm)
    (fun n ↦ hg.pow_left n) hq⟩

open Polynomial in
/-- **The centralizer of an endomorphism with a cyclic vector** is the subalgebra `R[T]` of
polynomials in `T`, when the iterates `T ^ n x`, `n : ℕ`, span `M`. -/
theorem centralizer_singleton_eq_adjoin_of_span_pow_eq_top
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) :
    Subalgebra.centralizer R {T} = Algebra.adjoin R {T} := by
  refine le_antisymm (fun g hg ↦ ?_)
    (Algebra.adjoin_singleton_le (Subalgebra.mem_centralizer_singleton_iff.2 (Commute.refl T)))
  obtain ⟨q, rfl⟩ := exists_aeval_eq_of_commute_of_span_pow_eq_top hx
    (Subalgebra.mem_centralizer_singleton_iff.mp hg)
  exact aeval_mem_adjoin_singleton R T

/-- If `x, T x, …, T ^ (n - 1) x` is a basis `b` of `M`, the powers `1, T, …, T ^ (n - 1)` form a
basis of the centralizer of `T`: the image of `b` under the inverse of evaluation at `x`. -/
noncomputable def centralizerBasis {n : ℕ} (b : Basis (Fin n) R M)
    (hb : ∀ i, b i = (T ^ (i : ℕ)) x) : Basis (Fin n) R Z :=
  b.map (centralizerEvalEquiv (T := T) (x := x) (top_unique (b.span_eq.symm.le.trans
    (span_mono (Set.range_subset_iff.2 fun i ↦ ⟨i, (hb i).symm⟩))))).symm

/-- The `i`-th vector of `Module.End.centralizerBasis` is `T ^ i`. -/
@[simp]
theorem coe_centralizerBasis_apply {n : ℕ} (b : Basis (Fin n) R M)
    (hb : ∀ i, b i = (T ^ (i : ℕ)) x) (i : Fin n) :
    (centralizerBasis b hb i : End R M) = T ^ (i : ℕ) := by
  have h : centralizerBasis b hb i =
      ⟨T ^ (i : ℕ), Subalgebra.mem_centralizer_singleton_iff.mpr (Commute.self_pow T i)⟩ := by
    rw [centralizerBasis, Basis.map_apply, LinearEquiv.symm_apply_eq, centralizerEvalEquiv_apply,
      hb]
  rw [h]

/-- The coordinates of a commuting endomorphism `g` in `Module.End.centralizerBasis` are the
coordinates of `g x` in `b`. -/
@[simp]
theorem centralizerBasis_repr_apply {n : ℕ} (b : Basis (Fin n) R M)
    (hb : ∀ i, b i = (T ^ (i : ℕ)) x) (g : Z) :
    (centralizerBasis b hb).repr g = b.repr (g.val x) := by
  rw [centralizerBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    centralizerEvalEquiv_apply]

end Cyclic

/-- A nonscalar endomorphism `T` of a free module over a domain has a vector `x` such that `x` and
`T x` are linearly independent. -/
theorem exists_linearIndependent_pair_apply {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Free R M] {T : End R M} (hT : ∀ a : R, T ≠ a • 1) :
    ∃ x, LinearIndependent R ![x, T x] := by
  by_contra! h
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h
  exact hT a ha

/-- A vector independent of its image generates the whole plane by iteration. -/
theorem span_pow_eq_top_of_finrank_eq_two {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {T : End K V} (hV : finrank K V = 2)
    {x : V} (hx : LinearIndependent K ![x, T x]) :
    span K (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤ := by
  have h := hx.span_eq_top_of_card_eq_finrank (by simp [hV])
  rw [Matrix.range_cons_cons_empty] at h
  rw [eq_top_iff, ← h]
  refine span_mono (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

end Module.End

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Descent

/-!
# Finiteness of tensor products

A surjection from an extension of scalars onto a finite module stays surjective on the extension
of some finitely generated submodule. This does not require faithful flatness: the submodule need
not be the whole original module. In particular, a scalar extension is finitely generated exactly
when some finitely generated submodule of the original module already spans it
(`Submodule.exists_fg_baseChange_eq_top_iff`). Enlarging the submodule preserves this
surjectivity.

A linear map from a finitely generated module to `P ⊗[R] Q` takes values in the image of `P ⊗[R] N`
for some finitely generated submodule `N` of `Q`. If a semiring `S` acts on `P`, commuting with `R`,
this holds for `S`-linear maps from finitely generated `S`-modules.

A finitely generated submodule of `M ⊗[R] N` lies in the range of `i ⊗ j` for all linear maps `i`
and `j` whose ranges contain suitable finitely generated submodules of `M` and `N`
(`Submodule.FG.exists_fg_forall_le_range_map`), and similarly for a scalar extension
(`Submodule.FG.exists_fg_forall_le_range_baseChange`).

The values of an element of `M ⊗[R] N` at all linear maps `N → A` lie in one finitely generated
submodule of `A ⊗[R] M` (`TensorProduct.exists_fg_forall_comm_lTensor_mem`).

A linear map out of a scalar extension `B ⊗[R] M` sends all the translates `(φ ⊗ 1) y` of an element
`y` of `A ⊗[R] M` to combinations `∑ r, φ (a r) • v r`, for one finite family of elements `a r` and
vectors `v r` (`LinearMap.exists_forall_apply_rTensor_eq_sum`).

The tensor product of a finitely generated module with a finite module is a finite type, and its
tensor product with a Noetherian module is Noetherian (`TensorProduct.isNoetherian_of_finite`).

Along a faithfully flat extension of scalars, a Noetherian submodule of `L ⊗[K] M` has a finitely
generated inverse image in `M` (`Submodule.finite_comap_mk_one`).
-/

public section

open TensorProduct

/-- Let `f` be a `B`-linear map on a scalar extension `B ⊗[R] M` and let `y ∈ A ⊗[R] M`. There are
finitely many `a r ∈ A` and vectors `v r` such that `f ((φ ⊗ 1) y) = ∑ r, φ (a r) • v r` for every
`R`-linear map `φ : A → B`. For instance, `φ` can run through the automorphisms of `A = B`. -/
theorem LinearMap.exists_forall_apply_rTensor_eq_sum {R A B M N : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module B N] (f : B ⊗[R] M →ₗ[B] N) (y : A ⊗[R] M) :
    ∃ (k : ℕ) (a : Fin k → A) (v : Fin k → N),
      ∀ φ : A →ₗ[R] B, f (φ.rTensor M y) = ∑ r, φ (a r) • v r := by
  obtain ⟨k, a, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq y
  refine ⟨k, a, fun r ↦ f (1 ⊗ₜ m r), fun φ ↦ ?_⟩
  simp only [map_sum, LinearMap.rTensor_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

namespace TauCeti

/-- If a linear map from a scalar extension `S ⊗[R] M` onto a finite `S`-module is surjective, so is
its restriction to the scalar extension of some finitely generated submodule of `M`. No flatness or
finiteness of `M` is assumed. -/
theorem _root_.LinearMap.exists_fg_surjective_comp_baseChange_subtype {R S M P : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid P] [Module S P] [Module.Finite S P] (c : S ⊗[R] M →ₗ[S] P)
    (hc : Function.Surjective c) :
    ∃ N : Submodule R M, N.FG ∧ Function.Surjective (c ∘ₗ N.subtype.baseChange S) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := P)
  choose t ht using hc
  obtain ⟨N, hN, hspan⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (t '' (s : Set P)) (s.finite_toSet.image t)
  refine ⟨N, Module.Finite.iff_fg.mp hN, LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← hs, Submodule.span_le]
  intro x hx
  obtain ⟨y, hy⟩ := hspan (Set.mem_image_of_mem t hx)
  refine ⟨y, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor, hy, ht]

/-- A scalar extension is finitely generated if and only if a finitely generated submodule of the
original module already spans it. No flatness or faithfulness of the scalar extension is
required. -/
theorem _root_.Submodule.exists_fg_baseChange_eq_top_iff {R A M : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] :
    (∃ P : Submodule R M, P.FG ∧ P.baseChange A = ⊤) ↔ Module.Finite A (A ⊗[R] M) := by
  refine ⟨fun ⟨P, ⟨s, hs⟩, hP⟩ ↦ ⟨?_⟩, fun _ ↦ ?_⟩
  · rw [← hP, ← hs, Submodule.baseChange_span]
    exact Submodule.fg_span (s.finite_toSet.image _)
  · obtain ⟨P, hP, hs⟩ := (LinearMap.id : A ⊗[R] M →ₗ[A] _)
      |>.exists_fg_surjective_comp_baseChange_subtype Function.surjective_id
    exact ⟨P, hP, LinearMap.range_eq_top.mpr hs⟩

/-- Let `P` be an `R`-module with a commuting action of a semiring `S`. An `S`-linear map from a
finite `S`-module to `P ⊗[R] Q` takes values in `P ⊗[R] N` for some finitely generated
`R`-submodule `N` of `Q`. -/
theorem _root_.LinearMap.exists_fg_forall_mem_range_lTensor {R S M P Q : Type*} [CommSemiring R]
    [Semiring S] [AddCommMonoid M] [Module S M] [Module.Finite S M]
    [AddCommMonoid P] [Module R P] [Module S P] [SMulCommClass R S P]
    [AddCommMonoid Q] [Module R Q] (f : M →ₗ[S] P ⊗[R] Q) :
    ∃ N : Submodule R Q, N.FG ∧ ∀ m, f m ∈ LinearMap.range (N.subtype.lTensor P) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := M)
  obtain ⟨N, hN, hsN⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (f '' (s : Set M)) (s.finite_toSet.image f)
  have hsmul (a : S) (t : P ⊗[R] N) :
      N.subtype.lTensor P (a • t) = a • N.subtype.lTensor P t := by
    induction t with
    | tmul p n => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  refine ⟨N, Module.Finite.iff_fg.mp hN, fun m ↦ ?_⟩
  have hm : m ∈ Submodule.span S (s : Set M) := hs ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact hsN (Set.mem_image_of_mem f hx)
  | zero => simp only [map_zero, zero_mem]
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨a • t, by rw [hsmul, ht, map_smul]⟩

/-- For a finitely generated submodule `P` of `M ⊗[R] N` there are finitely generated submodules
`M'` of `M` and `N'` of `N` such that the range of `i ⊗ j` contains `P` for all linear maps `i` and
`j` whose ranges contain `M'` and `N'`. -/
theorem _root_.Submodule.FG.exists_fg_forall_le_range_map {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {P : Submodule R (M ⊗[R] N)}
    (hP : P.FG) :
    ∃ (M' : Submodule R M) (N' : Submodule R N), M'.FG ∧ N'.FG ∧
      ∀ {D E : Type*} [AddCommMonoid D] [Module R D] [AddCommMonoid E] [Module R E]
        (i : D →ₗ[R] M) (j : E →ₗ[R] N), M' ≤ LinearMap.range i → N' ≤ LinearMap.range j →
          P ≤ LinearMap.range (TensorProduct.map i j) := by
  obtain ⟨t, rfl⟩ := hP
  obtain ⟨M', N', hM, hN, ht⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite _ t.finite_toSet
  refine ⟨M', N', Module.Finite.iff_fg.mp hM, Module.Finite.iff_fg.mp hN, fun i j hi hj ↦ ?_⟩
  exact Submodule.span_le.mpr <| ht.trans <| TensorProduct.range_map_mono
    (by rwa [Submodule.range_subtype]) (by rwa [Submodule.range_subtype])

/-- For a finitely generated submodule `P` of `S ⊗[R] M` there is a finitely generated submodule
`M'` of `M` such that the range of the scalar extension of `i` contains `P` for every linear map `i`
whose range contains `M'`. -/
theorem _root_.Submodule.FG.exists_fg_forall_le_range_baseChange {R S M : Type*} [CommSemiring R]
    [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M] {P : Submodule S (S ⊗[R] M)}
    (hP : P.FG) :
    ∃ M' : Submodule R M, M'.FG ∧
      ∀ {D : Type*} [AddCommMonoid D] [Module R D] (i : D →ₗ[R] M), M' ≤ LinearMap.range i →
        P ≤ LinearMap.range (i.baseChange S) := by
  have : Module.Finite S P := Module.Finite.iff_fg.mpr hP
  obtain ⟨M', hM, hPM⟩ := P.subtype.exists_fg_forall_mem_range_lTensor
  refine ⟨M', hM, fun i hi x hx ↦ ?_⟩
  have hle : LinearMap.range (M'.subtype.lTensor S) ≤ LinearMap.range (i.lTensor S) :=
    TensorProduct.range_map_mono le_rfl (by rwa [Submodule.range_subtype])
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hle (hPM ⟨x, hx⟩))
  exact LinearMap.mem_range.mpr ⟨y, by rwa [LinearMap.baseChange_eq_lTensor]⟩

/-- Enlarging the submodule keeps the restriction of a map from a scalar extension surjective. -/
theorem _root_.LinearMap.surjective_comp_baseChange_subtype_of_le {R S M P : Type*}
    [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid P] [Module S P] (c : S ⊗[R] M →ₗ[S] P) {N N' : Submodule R M} (hN : N ≤ N')
    (hc : Function.Surjective (c ∘ₗ N.subtype.baseChange S)) :
    Function.Surjective (c ∘ₗ N'.subtype.baseChange S) := by
  rw [← Submodule.subtype_comp_inclusion N N' hN, LinearMap.baseChange_comp,
    ← LinearMap.comp_assoc, LinearMap.coe_comp] at hc
  exact hc.of_comp

/-- The tensor product of a finitely generated module with a finite module is finite: it is a
quotient of `(Fin n → R) ⊗[R] N`, that is of `Fin n → N`. -/
instance finite_tensorProduct {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Finite R M] [Finite N] : Finite (M ⊗[R] N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have : Finite ((Fin n → R) ⊗[R] N) :=
    .of_equiv _ ((TensorProduct.comm R _ _).trans
      (TensorProduct.piScalarRight R R N (Fin n))).symm.toEquiv
  exact .of_surjective (f.rTensor N) (LinearMap.rTensor_surjective N hf)

/-- The tensor product of a finitely generated module with a Noetherian module is Noetherian: it is
a quotient of `N ⊗[R] (Fin n → R)`, that is of `Fin n → N`. This fails over semirings: `ℕ` is a
Noetherian `ℕ`-module, but `(ℕ × ℕ) ⊗[ℕ] ℕ ≃ ℕ × ℕ` is not. -/
instance _root_.TensorProduct.isNoetherian_of_finite {R Q N : Type*} [CommRing R]
    [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module R N] [Module.Finite R Q]
    [IsNoetherian R N] : IsNoetherian R (Q ⊗[R] N) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' R Q
  have : IsNoetherian R (N ⊗[R] (Fin n → R)) :=
    isNoetherian_of_linearEquiv (TensorProduct.piScalarRight R R N (Fin n)).symm
  exact isNoetherian_of_surjective ((TensorProduct.comm R N Q).toLinearMap ∘ₗ s.lTensor N)
    (LinearMap.range_eq_top.mpr
      ((TensorProduct.comm R N Q).surjective.comp (LinearMap.lTensor_surjective N hs)))

/-- The inverse image in `M` of a Noetherian submodule of a faithfully flat scalar extension
`L ⊗[K] M` is a finite module. In particular, finite-dimensional subspaces pull back to
finite-dimensional subspaces along a field extension. -/
theorem _root_.Submodule.finite_comap_mk_one {K L M : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Module.FaithfullyFlat K L] [AddCommGroup M] [Module K M]
    (D : Submodule L (L ⊗[K] M)) [IsNoetherian L D] :
    Module.Finite K ((D.restrictScalars K).comap (TensorProduct.mk K L M 1)) := by
  let A := (D.restrictScalars K).comap (TensorProduct.mk K L M 1)
  have hle : A.baseChange L ≤ D := Submodule.baseChange_le_iff_le_comap.mpr le_rfl
  have : IsNoetherian L (A.baseChange L) := isNoetherian_of_le hle
  have : Module.Finite L (L ⊗[K] A) :=
    Module.Finite.equiv (Submodule.toBaseChange.toLinearEquiv L A).symm
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L

/-- The values in `A ⊗[R] M` of a tensor `t : M ⊗[R] N` at all linear maps `φ : N → A` lie in one
finitely generated submodule. -/
theorem _root_.TensorProduct.exists_fg_forall_comm_lTensor_mem {R M N : Type*} (A : Type*)
    [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (t : M ⊗[R] N) :
    ∃ P : Submodule A (A ⊗[R] M), P.FG ∧
      ∀ φ : N →ₗ[R] A, TensorProduct.comm R M A (φ.lTensor M t) ∈ P := by
  induction t with
  | add x y hx hy =>
    obtain ⟨P, hP, hx⟩ := hx
    obtain ⟨Q, hQ, hy⟩ := hy
    refine ⟨P ⊔ Q, hP.sup hQ, fun φ ↦ ?_⟩
    rw [map_add, map_add]
    exact Submodule.add_mem_sup (hx φ) (hy φ)
  | tmul m n =>
    refine ⟨.span A {(1 : A) ⊗ₜ[R] m}, Submodule.fg_span_singleton _, fun φ ↦ ?_⟩
    rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    exact Submodule.mem_span_singleton.2 ⟨φ n, (TensorProduct.tmul_eq_smul_one_tmul _ _).symm⟩

end TauCeti

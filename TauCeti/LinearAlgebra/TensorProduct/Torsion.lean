/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Torsion in tensor products

An annihilator of either factor annihilates its tensor product with an arbitrary module.
Similarly, the tensor product of commutative additive monoids is torsion if either factor is
torsion, and the tensor product of an `S`-torsion module on the left with any module over a
commuting base semiring is `S`-torsion (`Module.IsTorsion'.tensorProduct_left`).
No flatness or finite generation is required. These facts supply the tensor closure properties
used in Hurewicz theorems modulo a class of abelian groups.

If an ideal `I` kills one factor and the other factor `X` satisfies `I • X = X`, the tensor
product vanishes. This is how modules killed by an idempotent ideal `m` are seen to be killed by
`m ⊗ -` in almost mathematics.

For an ideal `I` of `R` and an `R`-algebra `S`, scalar extension sends `I`-power torsion to
`IS`-power torsion, where `IS` is the extended ideal `I.map (algebraMap R S)`: if `J` kills `m`,
then `JS` kills `1 ⊗ m`. Conversely, for finitely generated `I`, flat scalar extension of a module
without `I`-power torsion has no `IS`-power torsion.

More generally, let the `T`-module `N'` be the base change of the `S`-module `N`, and let a ring `B`
act on `N` compatibly with the action of a ring `B'` on `N'` along `φ : B → B'`. If `T` is
projective over `S`, the `I.map φ`-primary component of `N'` is the extension of scalars of the
`I`-primary component of `N`, for every ideal `I` of `B`
(`IsBaseChange.restrictScalars_primaryComponent_map_of_projective`). If `T` is only flat over `S`,
this holds for finitely generated `I` (`IsBaseChange.restrictScalars_primaryComponent_map_of_flat`).

Extending the scalars of an abelian group `G` to a `ℚ`-vector space `A`, for instance a division
ring of characteristic zero, kills its elements of finite additive order
(`TauCeti.tmul_eq_zero_of_isOfFinAddOrder`), so `A ⊗[ℤ] G` sees `G` only modulo torsion; for
instance `ℝ ⊗[ℤ] H²(X; ℤ)` forgets torsion classes. In particular, when `A` is moreover a ring, a
set generating `G` modulo torsion spans `A ⊗[ℤ] G` over `A`
(`TauCeti.span_one_tmul_eq_top_of_isOfFinAddOrder`), and two families generating `G` modulo
torsion give two spans with sum `A ⊗[ℤ] G`
(`TauCeti.span_range_one_tmul_sup_span_range_one_tmul_eq_top_of_isOfFinAddOrder`). When `A` is
a division ring of characteristic zero, which is flat over `ℤ`, the elements of finite additive
order are the only elements `m` with `1 ⊗ m = 0` (`TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder`).
Every vector of `A ⊗[ℤ] G` is a combination of the vectors `1 ⊗ e k` for finitely many
`ℤ`-linearly independent elements `e k` of `G` (`TauCeti.exists_linearIndependent_eq_sum_tmul`).

Over a commutative ring without zero divisors, the tensor product of a nontrivial flat module with
a nontrivial torsion-free module is nontrivial
(`TauCeti.nontrivial_tensorProduct_of_flat_left_of_isTorsionFree`).

For an `S`-submodule `p : Submodule S A` of an `S`-algebra `A` and an `S`-module `M` annihilated
by `t : S`, the inclusion `p → A` vanishes after tensoring with `M` when `algebraMap S A t`
divides every element of `p` (`Submodule.rTensor_subtype_eq_zero_of_dvd`).

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953).
* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Math. 1800, Springer (2003),
  Remark 2.1.4(i).
* [ShortProof]: `grh-lean`,
  https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207,
  file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.rTensor_ideal_subtype_eq_zero`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Source of `Submodule.rTensor_subtype_eq_zero_of_dvd`.
-/

public section

open scoped TensorProduct Pointwise

namespace TauCeti

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- An annihilator for a commuting scalar action on the left factor annihilates the tensor
product. This includes integer annihilators of modules over any commutative ring. -/
theorem isTorsionBy_tensorProduct_left {S : Type*} [Semiring S] [Module S M]
    [SMulCommClass R S M] {r : S} (h : Module.IsTorsionBy S M r) :
    Module.IsTorsionBy S (M ⊗[R] N) r := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [TensorProduct.smul_tmul', h (x := x), TensorProduct.zero_tmul]
  | add x y hx hy => simp [smul_add, hx, hy]

/-- An annihilator of the right factor annihilates the tensor product when the scalar action
can be moved between its factors. -/
theorem isTorsionBy_tensorProduct_right {S : Type*} [Semiring S] [Module S M]
    [Module S N] [SMulCommClass R S M] [TensorProduct.CompatibleSMul R S M N] {r : S}
    (h : Module.IsTorsionBy S N r) : Module.IsTorsionBy S (M ⊗[R] N) r := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x y => rw [← TensorProduct.tmul_smul, h (x := y), TensorProduct.tmul_zero]
  | add x y hx hy => simp [smul_add, hx, hy]

end TauCeti

namespace Module.IsTorsion'

/-- Tensoring an `S`-torsion module on the left with any module over a commuting base semiring
yields an `S`-torsion module. -/
theorem tensorProduct_left {R R₀ M N : Type*} [CommSemiring R] [CommSemiring R₀]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Module R₀ M]
    [SMulCommClass R R₀ M] {S : Submonoid R₀} (hM : Module.IsTorsion' M S) :
    Module.IsTorsion' (M ⊗[R] N) S := by
  rw [Submodule.isTorsion'_iff_torsion'_eq_top (R := R₀), eq_top_iff]
  refine fun t _ ↦ t.inductionOn (fun x y ↦ ?_) fun _ _ ↦ add_mem
  obtain ⟨s, hs⟩ := @hM x
  exact ⟨s, by rw [Submonoid.smul_def, TensorProduct.smul_tmul', ← Submonoid.smul_def, hs,
    TensorProduct.zero_tmul]⟩

end Module.IsTorsion'

namespace TauCeti

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Tensoring a torsion commutative additive monoid on the left with any commutative additive
monoid gives a torsion monoid. -/
theorem isAddTorsion_tensorProduct_left (h : IsAddTorsion M) : IsAddTorsion (M ⊗[R] N) :=
  isAddTorsion_iff_isTorsion_nat.2
    (Module.IsTorsion'.tensorProduct_left (R₀ := ℕ) (isAddTorsion_iff_isTorsion_nat.1 h))

/-- Tensoring a torsion commutative additive monoid on the right with any commutative additive
monoid gives a torsion monoid. -/
theorem isAddTorsion_tensorProduct_right (h : IsAddTorsion N) : IsAddTorsion (M ⊗[R] N) := by
  intro t
  obtain ⟨u, rfl⟩ := (TensorProduct.comm R N M).surjective t
  exact (TensorProduct.comm R N M).toAddMonoidHom.isOfFinAddOrder
    (isAddTorsion_tensorProduct_left h u)

/-- If `I • X = X` and `I` kills `K`, then `X ⊗ K = 0`: for `i ∈ I` one has
`(i • x) ⊗ k = x ⊗ (i • k) = 0`. -/
theorem subsingleton_tensorProduct_of_isTorsionBySet_right {I : Ideal R}
    (hM : I • (⊤ : Submodule R M) = ⊤) (hN : Module.IsTorsionBySet R N I) :
    Subsingleton (M ⊗[R] N) := by
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have hx : x ∈ I • (⊤ : Submodule R M) := by rw [hM]; exact Submodule.mem_top
    refine Submodule.smul_induction_on (p := fun x ↦ x ⊗ₜ[R] y = 0) hx (fun r hr n _ ↦ ?_)
      fun x y hx hy ↦ by rw [TensorProduct.add_tmul, hx, hy, add_zero]
    rw [TensorProduct.smul_tmul, hN (a := ⟨r, hr⟩), TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- If `I` kills `M` and `I • X = X`, then `M ⊗ X = 0`. -/
theorem subsingleton_tensorProduct_of_isTorsionBySet_left {I : Ideal R}
    (hM : Module.IsTorsionBySet R M I) (hN : I • (⊤ : Submodule R N) = ⊤) :
    Subsingleton (M ⊗[R] N) :=
  have := subsingleton_tensorProduct_of_isTorsionBySet_right hN hM
  (TensorProduct.comm R M N).toEquiv.subsingleton

end TauCeti

namespace TauCeti

open TensorProduct _root_.Submodule Function

section Semiring

variable {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M]

/-- If an ideal `J` kills `m`, then the extended ideal `JS` kills `1 ⊗ m`. -/
theorem map_le_torsionOf_one_tmul {J : Ideal R} {m : M}
    (hm : m ∈ torsionBySet R M J) :
    J.map (algebraMap R S) ≤ Ideal.torsionOf S (S ⊗[R] M) (1 ⊗ₜ m) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_torsionOf_iff, algebraMap_smul, ← tmul_smul,
    (mem_torsionBySet_iff _ _).mp hm ⟨a, ha⟩, tmul_zero]

end Semiring

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Base change sends `I`-power torsion elements to `IS`-power torsion elements. -/
theorem one_tmul_mem_primaryComponent_map {m : M} (hm : m ∈ I.primaryComponent M) :
    (1 : S) ⊗ₜ[R] m ∈ (I.map (algebraMap R S)).primaryComponent (S ⊗[R] M) := by
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp hm
  refine (Ideal.primaryComponent_mem _ _ _).mpr ⟨n, (mem_torsionBySet_iff _ _).mpr fun a ↦ ?_⟩
  rw [← Ideal.mem_torsionOf_iff]
  exact map_le_torsionOf_one_tmul hn (by rw [Ideal.map_pow]; exact a.property)

/-- The base change of an `I`-power torsion module is `IS`-power torsion. -/
theorem primaryComponent_map_tensorProduct_eq_top (hM : I.primaryComponent M = ⊤) :
    (I.map (algebraMap R S)).primaryComponent (S ⊗[R] M) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ x.inductionOn (fun s m ↦ ?_) fun _ _ ↦ add_mem
  rw [← mul_one s, ← smul_eq_mul, ← smul_tmul']
  exact smul_mem _ s (one_tmul_mem_primaryComponent_map (hM ▸ mem_top))

/-- Flat base change of a module without `I`-power torsion has no `IS`-power torsion, for
finitely generated `I`. -/
theorem primaryComponent_map_tensorProduct_eq_bot [Module.Flat R S] (hI : I.FG)
    (hM : I.primaryComponent M = ⊥) :
    (I.map (algebraMap R S)).primaryComponent (S ⊗[R] M) = ⊥ := by
  classical
  obtain ⟨G, rfl⟩ := hI
  refine eq_bot_iff.mpr fun y hy ↦ ?_
  rw [Ideal.map_span, ← Finset.coe_image, Ideal.mem_primaryComponent_span_iff] at hy
  choose! n hn using fun g (hg : g ∈ G) ↦ hy _ (Finset.mem_image_of_mem _ hg)
  -- A single power `N` of every generator kills `y`.
  set N := G.sup n
  have hN (g : G) : (g.val ^ N) • y = 0 := by
    rw [← algebraMap_smul S, map_pow, ← pow_mul_pow_sub _ (Finset.le_sup g.property), mul_comm,
      mul_smul, hn _ g.property, smul_zero]
  -- Multiplication by the powers `g ^ N` is jointly injective on `M`, hence on `S ⊗[R] M`.
  let φ : M →ₗ[R] G → M := LinearMap.pi fun g ↦ g.val ^ N • LinearMap.id
  have hφ : Injective φ := by
    refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
    have : m ∈ (Ideal.span (G : Set R)).primaryComponent M :=
      (Ideal.mem_primaryComponent_span_iff G).mpr fun g hg ↦ ⟨N, congr_fun hm ⟨g, hg⟩⟩
    rwa [hM, mem_bot] at this
  have key (x : S ⊗[R] M) :
      piRight R R S (fun _ : G ↦ M) (φ.lTensor S x) = fun g ↦ g.val ^ N • x := by
    induction x using TensorProduct.inductionOn with
    | tmul s m => ext g; simp [φ, piRightHom_tmul, tmul_smul]
    | add x y hx hy => ext g; simp_all [smul_add]
  refine (mem_bot S).mpr (Module.Flat.lTensor_preserves_injective_linearMap φ hφ ?_)
  apply (piRight R R S fun _ : G ↦ M).injective
  rw [key, map_zero, map_zero]
  exact funext hN

/-- An element of finite additive order of an abelian group dies after extending scalars to a
`ℚ`-vector space, for instance a division ring of characteristic zero: if `n • m = 0` with `n > 0`,
then `a ⊗ m = (n⁻¹ a) ⊗ (n • m) = 0`. So `A ⊗[ℤ] G` sees `G` only modulo torsion. -/
theorem tmul_eq_zero_of_isOfFinAddOrder {A G : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup G] (a : A) {m : G} (hm : IsOfFinAddOrder m) : a ⊗ₜ[ℤ] m = 0 := by
  obtain ⟨n, hn, hnm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hm
  calc a ⊗ₜ[ℤ] m = ((n : ℤ) • ((n : ℚ)⁻¹ • a)) ⊗ₜ[ℤ] m := by
        rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
    _ = 0 := by rw [TensorProduct.smul_tmul, natCast_zsmul, hnm, TensorProduct.tmul_zero]

/-- **Scalar extension to a division ring of characteristic zero detects torsion**: `1 ⊗ m`
vanishes in `A ⊗[ℤ] G` exactly when `m` has finite additive order. For instance
`ℝ ⊗[ℤ] H²(X; ℤ)` sees `H²(X; ℤ)` exactly modulo torsion. -/
theorem one_tmul_eq_zero_iff_isOfFinAddOrder {A G : Type*} [DivisionRing A] [CharZero A]
    [AddCommGroup G] [Module ℤ G] {m : G} : (1 : A) ⊗ₜ[ℤ] m = 0 ↔ IsOfFinAddOrder m := by
  -- `G` has only one `ℤ`-module structure.
  obtain rfl : ‹Module ℤ G› = AddCommGroup.toIntModule G := Subsingleton.elim _ _
  refine ⟨fun h ↦ ?_, tmul_eq_zero_of_isOfFinAddOrder 1⟩
  -- For `m` of infinite order, `n ↦ n • m` is injective on `ℤ` and stays injective after
  -- tensoring with `A`, which is flat over `ℤ` because it is torsion-free; it sends the nonzero
  -- `1 ⊗ 1` to `1 ⊗ m`.
  by_contra hm
  have hinj : Function.Injective (LinearMap.toSpanSingleton ℤ G m) := fun a b hab ↦ by
    by_contra hne
    refine hm (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a - b, sub_ne_zero.mpr hne, ?_⟩)
    simpa [sub_smul, sub_eq_zero] using hab
  have h1 : (1 : A) ⊗ₜ[ℤ] (1 : ℤ) = 0 :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A) _ hinj (by simpa using h)
  simpa using congrArg (TensorProduct.rid ℤ A) h1

/-- If a set `s` generates an abelian group `G` modulo torsion, that is, every element of `G`
differs from an element of the subgroup generated by `s` by an element of finite additive order,
then the tensors `1 ⊗ x`, `x ∈ s`, span the scalar extension `A ⊗[ℤ] G` to a ring `A` that is a
`ℚ`-vector space, for instance a division ring of characteristic zero. -/
theorem span_one_tmul_eq_top_of_isOfFinAddOrder {A G : Type*} [Ring A] [Module ℚ A]
    [AddCommGroup G] {s : Set G}
    (hs : ∀ x : G, ∃ y ∈ AddSubgroup.closure s, IsOfFinAddOrder (x - y)) :
    Submodule.span A ((fun x ↦ (1 : A) ⊗ₜ[ℤ] x) '' s) = ⊤ := by
  -- The span is the base change of the subgroup generated by `s`.
  simp only [← TensorProduct.mk_apply, ← Submodule.baseChange_span]
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => exact add_mem hz hz'
  | tmul r x =>
    obtain ⟨y, hy, hxy⟩ := hs x
    rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup] at hy
    rw [← sub_add_cancel x y, TensorProduct.tmul_add, tmul_eq_zero_of_isOfFinAddOrder r hxy,
      zero_add]
    exact Submodule.tmul_mem_baseChange_of_mem r hy

/-- If every element of an abelian group `G` differs from a combination of the `v i` and the
`t k` by an element of finite additive order, then the scalar extension `A ⊗[ℤ] G` to a ring `A`
that is a `ℚ`-vector space, for instance a field of characteristic zero, is the sum of the spans
of the tensors `1 ⊗ v i` and of the tensors `1 ⊗ t k`. -/
theorem span_range_one_tmul_sup_span_range_one_tmul_eq_top_of_isOfFinAddOrder {A G : Type*}
    [Ring A] [Module ℚ A] [AddCommGroup G] [Module ℤ G] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → G} {t : κ → G}
    (h : ∀ x : G, ∃ (a : ι → ℤ) (c : κ → ℤ),
      IsOfFinAddOrder (x - (∑ i, a i • v i + ∑ k, c k • t k))) :
    Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[ℤ] v i) ⊔
      Submodule.span A (Set.range fun k ↦ (1 : A) ⊗ₜ[ℤ] t k) = ⊤ := by
  -- `G` has only one `ℤ`-module structure, the one `span_one_tmul_eq_top_of_isOfFinAddOrder` uses.
  obtain rfl : ‹Module ℤ G› = AddCommGroup.toIntModule G := Subsingleton.elim _ _
  have hs := span_one_tmul_eq_top_of_isOfFinAddOrder (A := A) (s := Set.range v ∪ Set.range t)
    fun x ↦ by
      obtain ⟨a, c, hx⟩ := h x
      refine ⟨_, add_mem
        (AddSubgroup.sum_mem _ fun i _ ↦ zsmul_mem (AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩)) _)
        (AddSubgroup.sum_mem _ fun k _ ↦
          zsmul_mem (AddSubgroup.subset_closure (Or.inr ⟨k, rfl⟩)) _), hx⟩
  rwa [Set.image_union, Submodule.span_union, ← Set.range_comp, ← Set.range_comp] at hs

/-- Every vector of the scalar extension `A ⊗[ℤ] G` of an abelian group to a ring that is a
`ℚ`-vector space is a combination `∑ k, d k ⊗ e k` of the vectors `1 ⊗ e k`, for finitely many
`ℤ`-linearly independent elements `e k` of `G`. -/
theorem exists_linearIndependent_eq_sum_tmul {A G : Type*} [Ring A] [Module ℚ A]
    [AddCommGroup G] (x : A ⊗[ℤ] G) :
    ∃ (n : ℕ) (e : Fin n → G) (d : Fin n → A), LinearIndependent ℤ e ∧
      x = ∑ k, d k ⊗ₜ e k := by
  -- `x` comes from a finitely generated subgroup `N`, which has dual families `e` and `f`
  -- spanning it modulo torsion; the duality `f i (e j) = δᵢⱼ` makes `e` independent.
  obtain ⟨N, hN, hx⟩ :=
    TensorProduct.exists_finite_submodule_right_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hx rfl
  obtain ⟨n, e, f, hef, htors⟩ := exists_apply_eq_ite_and_isOfFinAddOrder_sub_sum_smul N
  have hind : LinearIndependent ℤ e := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [hef] using congrArg (f i) hc
  have hspan := span_one_tmul_eq_top_of_isOfFinAddOrder (A := A) (s := Set.range e) fun h ↦
    ⟨∑ k, f k h • e k, AddSubgroup.sum_mem _ fun k _ ↦ AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_range_self k)) _, htors h⟩
  rw [← Set.range_comp] at hspan
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    (hspan ▸ Submodule.mem_top : y ∈ Submodule.span A _)
  refine ⟨_, fun k ↦ (e k : G), d, hind.map' N.subtype N.ker_subtype, ?_⟩
  simp [map_sum, TensorProduct.smul_tmul']

/-- The tensor product of a nontrivial flat module with a nontrivial torsion-free module over a
commutative ring without zero divisors is nontrivial. -/
theorem nontrivial_tensorProduct_of_flat_left_of_isTorsionFree
    {R P M : Type*} [CommRing R] [IsCancelMulZero R] [AddCommMonoid P] [Module R P]
    [Module.Flat R P] [Nontrivial P] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    [Nontrivial M] : Nontrivial (P ⊗[R] M) :=
  let ⟨_, hm₀⟩ := exists_ne (0 : M)
  TensorProduct.nontrivial_of_linearMap_injective_of_flat_left R P M
    (LinearMap.toSpanSingleton R M _) (smul_left_injective R hm₀)

end TauCeti

namespace IsBaseChange

/-! ### Torsion submodules and primary components under base change -/

open Submodule TensorProduct

/-- If `f : N → N'` exhibits `N'` as the base change of `N` to `T`, the equivalence `T ⊗[S] N ≃ N'`
carries the extension of scalars of a submodule `p` to the `T`-span of the image of `p`. -/
theorem map_equiv_baseChange {S T N N' : Type*} [CommSemiring S] [CommSemiring T] [Algebra S T]
    [AddCommMonoid N] [Module S N] [AddCommMonoid N'] [Module S N'] [Module T N']
    [IsScalarTower S T N'] {f : N →ₗ[S] N'} (hf : IsBaseChange T f) (p : Submodule S N) :
    (p.baseChange T).map hf.equiv.toLinearMap = span T (f '' p) := by
  rw [baseChange_eq_span, map_span, map_coe, ← Set.image_comp]
  congr 1
  exact Set.image_congr fun n _ ↦ by simp

section Torsion

variable {S T B B' N N' : Type*} [CommRing S] [CommRing T] [Algebra S T] [CommSemiring B]
  [Algebra S B] [CommSemiring B'] [Algebra T B'] [AddCommGroup N] [Module S N] [Module B N]
  [IsScalarTower S B N] [AddCommGroup N'] [Module S N'] [Module T N'] [IsScalarTower S T N']
  [Module B' N'] [IsScalarTower T B' N'] {f : N →ₗ[S] N'}

/-- The equivalence `T ⊗[S] N ≃ N'` carries the extension of the action of `b` to the action of
`φ b`. -/
private theorem equiv_baseChange_lsmul (hf : IsBaseChange T f) {φ : B →+* B'}
    (hφ : ∀ b n, f (b • n) = φ b • f n) (b : B) (y : T ⊗[S] N) :
    hf.equiv ((Algebra.lsmul S S N b).baseChange T y) = φ b • hf.equiv y := by
  induction y using TensorProduct.inductionOn with
  | tmul t n =>
    rw [LinearMap.baseChange_tmul, Algebra.lsmul_coe, hf.equiv_tmul, hf.equiv_tmul, hφ,
      smul_comm]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- Torsion submodules commute with the base change along `S → T` as soon as the common kernel of
the multiplications by the generators does. -/
private theorem restrictScalars_torsionBySet_map_aux (hf : IsBaseChange T f) {φ : B →+* B'}
    (hφ : ∀ b n, f (b • n) = φ b • f n) (s : Set B)
    (H : ∀ y : T ⊗[S] N, (∀ b : s, (Algebra.lsmul S S N b.val).baseChange T y = 0) →
      y ∈ (⨅ b : s, LinearMap.ker (Algebra.lsmul S S N b.val)).baseChange T) :
    (torsionBySet B' N' ((Ideal.span s).map φ)).restrictScalars T =
      span T (f '' torsionBySet B N (Ideal.span s)) := by
  have hinf : (torsionBySet B N (Ideal.span s)).restrictScalars S =
      ⨅ b : s, LinearMap.ker (Algebra.lsmul S S N b.val) := by
    ext n
    -- The ideal spanned by `s` and `s` itself kill the same vectors.
    simp [← Submodule.torsionBySet_eq_torsionBySet_span]
  refine le_antisymm (fun x hx ↦ ?_) (span_le.mpr ?_)
  · obtain ⟨y, rfl⟩ := hf.equiv.surjective x
    rw [← coe_restrictScalars S (torsionBySet B N _), ← map_equiv_baseChange hf, hinf]
    refine mem_map_of_mem (H y fun b ↦ hf.equiv.injective ?_)
    rw [equiv_baseChange_lsmul hf hφ, map_zero]
    exact (mem_torsionBySet_iff _ _).mp hx
      ⟨φ b, Ideal.mem_map_of_mem φ (Ideal.subset_span b.property)⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [Ideal.map_span, SetLike.mem_coe, restrictScalars_mem,
      ← Submodule.torsionBySet_eq_torsionBySet_span]
    refine (mem_torsionBySet_iff _ _).mpr ?_
    rintro ⟨_, b, hb, rfl⟩
    rw [← hφ, (mem_torsionBySet_iff _ _).mp hn ⟨b, Ideal.subset_span hb⟩, map_zero]

/-- **Torsion submodules commute with a projective base change.** Let `f : N → N'` exhibit the
`T`-module `N'` as the base change of the `S`-module `N`, and let the action of `b : B` on `N`
correspond to that of `φ b : B'` on `N'`. If `T` is projective over `S`, for instance if `S` is a
field, then for every ideal `I` of `B` the elements of `N'` killed by the extended ideal `I.map φ`
are spanned over `T` by the images of the elements of `N` killed by `I`. For finitely generated `I`
flatness is enough (`IsBaseChange.restrictScalars_torsionBySet_map_of_flat`). -/
theorem restrictScalars_torsionBySet_map_of_projective [Module.Projective S T]
    (hf : IsBaseChange T f) {φ : B →+* B'} (hφ : ∀ b n, f (b • n) = φ b • f n) (I : Ideal B) :
    (torsionBySet B' N' (I.map φ)).restrictScalars T = span T (f '' torsionBySet B N I) := by
  rw [← I.span_eq]
  refine restrictScalars_torsionBySet_map_aux hf hφ _ fun y hy ↦ ?_
  exact (forall_lTensor_eq_zero_iff_mem_range _ y).mp hy

/-- Torsion submodules for a finitely generated ideal commute with flat base change. See
`IsBaseChange.restrictScalars_torsionBySet_map_of_projective` for arbitrary ideals. -/
theorem restrictScalars_torsionBySet_map_of_flat [Module.Flat S T]
    (hf : IsBaseChange T f) {φ : B →+* B'} (hφ : ∀ b n, f (b • n) = φ b • f n) {I : Ideal B}
    (hI : I.FG) :
    (torsionBySet B' N' (I.map φ)).restrictScalars T = span T (f '' torsionBySet B N I) := by
  obtain ⟨s, rfl⟩ := hI
  refine restrictScalars_torsionBySet_map_aux hf hφ _ fun y hy ↦ ?_
  simpa only [baseChange_iInf_of_flat, ← LinearMap.ker_baseChange_of_flat, mem_iInf,
    LinearMap.mem_ker] using hy

end Torsion

section PrimaryComponent

variable {S T B B' N N' : Type*} [CommRing S] [CommRing T] [Algebra S T] [CommRing B]
  [Algebra S B] [CommRing B'] [Algebra T B'] [AddCommGroup N] [Module S N] [Module B N]
  [IsScalarTower S B N] [AddCommGroup N'] [Module S N'] [Module T N'] [IsScalarTower S T N']
  [Module B' N'] [IsScalarTower T B' N'] {f : N →ₗ[S] N'}

omit [Algebra S T] [Algebra S B] [IsScalarTower S B N] [IsScalarTower S T N'] in
/-- Primary components commute with a base change if the torsion submodules of all powers do. -/
private theorem restrictScalars_primaryComponent_map_aux {φ : B →+* B'} {I : Ideal B}
    (H : ∀ n : ℕ, (torsionBySet B' N' ((I ^ n).map φ)).restrictScalars T =
      span T (f '' torsionBySet B N ↑(I ^ n))) :
    ((I.map φ).primaryComponent N').restrictScalars T = span T (f '' I.primaryComponent N) := by
  refine le_antisymm (fun x hx ↦ ?_) (span_le.mpr ?_)
  · obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp hx
    rw [← Ideal.map_pow, ← restrictScalars_mem T, H] at hn
    exact span_mono (Set.image_mono fun y hy ↦ (Ideal.primaryComponent_mem _ _ _).mpr ⟨n, hy⟩) hn
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp hy
    refine (Ideal.primaryComponent_mem _ _ _).mpr ⟨n, ?_⟩
    rw [← Ideal.map_pow, ← restrictScalars_mem T, H]
    exact subset_span ⟨y, hn, rfl⟩

/-- **Primary components commute with a projective base change.** Let `f : N → N'` exhibit the
`T`-module `N'` as the base change of the `S`-module `N`, and let the action of `b : B` on `N`
correspond to that of `φ b : B'` on `N'`. If `T` is projective over `S`, for instance if `S` is a
field, then for every ideal `I` of `B` the `I.map φ`-primary component of `N'` is spanned over `T`
by the image of the `I`-primary component of `N`. For finitely generated `I` flatness is enough
(`IsBaseChange.restrictScalars_primaryComponent_map_of_flat`). -/
theorem restrictScalars_primaryComponent_map_of_projective [Module.Projective S T]
    (hf : IsBaseChange T f) {φ : B →+* B'} (hφ : ∀ b n, f (b • n) = φ b • f n) (I : Ideal B) :
    ((I.map φ).primaryComponent N').restrictScalars T = span T (f '' I.primaryComponent N) :=
  restrictScalars_primaryComponent_map_aux fun n ↦
    hf.restrictScalars_torsionBySet_map_of_projective hφ (I ^ n)

/-- Primary components for a finitely generated ideal commute with flat base change. See
`IsBaseChange.restrictScalars_primaryComponent_map_of_projective` for arbitrary ideals. -/
theorem restrictScalars_primaryComponent_map_of_flat [Module.Flat S T]
    (hf : IsBaseChange T f) {φ : B →+* B'} (hφ : ∀ b n, f (b • n) = φ b • f n) {I : Ideal B}
    (hI : I.FG) :
    ((I.map φ).primaryComponent N').restrictScalars T = span T (f '' I.primaryComponent N) :=
  restrictScalars_primaryComponent_map_aux fun _ ↦
    hf.restrictScalars_torsionBySet_map_of_flat hφ hI.pow

end PrimaryComponent

end IsBaseChange

namespace Submodule

section RTensorVanishing

variable {S A M : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
  [AddCommMonoid M] [Module S M]

/-- If `t : S` annihilates `M` and `algebraMap S A t` divides every element of an `S`-submodule
`p : Submodule S A`, then the inclusion `p → A` vanishes after tensoring with `M` over `S`. -/
theorem rTensor_subtype_eq_zero_of_dvd {t : S} (p : Submodule S A)
    (htM : ∀ z : M, t • z = 0) (hp : ∀ y ∈ p, algebraMap S A t ∣ y) :
    p.subtype.rTensor M = 0 := by
  refine TensorProduct.ext' fun ⟨y, hy⟩ z ↦ ?_
  obtain ⟨y', hy'⟩ := hp y hy
  simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply]
  calc
    y ⊗ₜ[S] z = (t • y') ⊗ₜ[S] z := by rw [hy', Algebra.smul_def]
    _ = y' ⊗ₜ[S] (t • z) := TensorProduct.smul_tmul t y' z
    _ = 0 := by rw [htM z, TensorProduct.tmul_zero]

end RTensorVanishing

end Submodule

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange

import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Scalar extension of dual lattices

Let `A → K` and `A' → K'` be maps from rings to fields, with compatible maps `A → A'` and
`K → K'`. A lattice spanned over `A` by a `K`-basis becomes the `A'`-span of its image
in `K' ⊗[K] V`. Taking its dual for a nondegenerate bilinear form commutes with this
extension. No flatness of `A'` over `A` is required: the assertion follows from the
dual bases over the two fields.

Over an arbitrary commutative `K`-algebra `R`, pairing with the base change of a `B`-dual basis
reads off coordinates (`LinearMap.BilinForm.baseChange_one_tmul_dualBasis`), so the base change of
a nondegenerate form on a finite-dimensional space is a perfect pairing: `y ↦ B_R (·, y)` is a
bijection onto the `R`-linear dual (`LinearMap.BilinForm.bijective_flip_baseChange`). For `τ` with
`B (τ x) y = B y x`, `τ_R` exchanges the coordinates in the base changes of the `B.flip`-dual and
the `B`-dual bases (`LinearMap.BilinForm.equivFun_baseChange_apply_of_transpose`), and
`B_R x y = ∑ᵢ xᵢ yᵢ` in the coordinates of a base-changed `B`-dual pair of bases
(`LinearMap.BilinForm.baseChange_eq_sum_dualBasis`). Here `R` need not be a field or a domain, for
instance the adele ring of a number field.

For a basis `p` of a subspace `W`, the extension of the orthogonal complement of `W` consists of the
`x` with `B_R x (1 ⊗ p j) = 0` for all `j`
(`LinearMap.BilinForm.mem_baseChange_orthogonal_flip_iff`), and if `B` maps `V` onto its dual these
pairings can be prescribed (`LinearMap.BilinForm.exists_forall_baseChange_apply_one_tmul_eq`).

Applied to a trace form, this compares complementary modules under scalar extension,
including the semilocal scalar extensions used to study differents at completed places.
-/

public section

open Module LinearMap
open scoped TensorProduct

namespace LinearMap.BilinForm

variable {K K' V ι : Type*} [Field K] [Field K'] [Algebra K K']
  [AddCommGroup V] [Module K V] [Finite ι] [DecidableEq ι]

/-- The dual basis of a scalar-extended form is the scalar extension of its dual basis. -/
@[simp]
theorem dualBasis_baseChange (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (b : Basis ι K V) :
    (B.baseChange K').dualBasis (hB.baseChange K') (b.baseChange K') =
      (B.dualBasis hB b).baseChange K' := by
  apply DFunLike.coe_injective
  apply (dualBasis_eq_iff _ _ _).mpr
  intro i j
  simp [apply_dualBasis_left]

section Ring

variable {R : Type*} [CommRing R] [Algebra K R]

/-- Pairing against the base change of a `B`-dual basis reads off the coordinates in the base
change of the basis, over any commutative `K`-algebra `R`. -/
theorem baseChange_one_tmul_dualBasis (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (b : Basis ι K V) (y : R ⊗[K] V) (i : ι) :
    B.baseChange R (1 ⊗ₜ B.dualBasis hB b i) y = (b.baseChange R).repr y i := by
  have h : B.baseChange R (1 ⊗ₜ B.dualBasis hB b i) = (b.baseChange R).coord i :=
    (b.baseChange R).ext fun j ↦ by
      simp [apply_dualBasis_left, Finsupp.single_apply, ite_smul, @eq_comm _ j]
  exact LinearMap.congr_fun h y

omit [Finite ι] [DecidableEq ι] in
/-- **Base change of a nondegenerate form is a perfect pairing**: for a nondegenerate bilinear
form `B` on a finite-dimensional `K`-vector space and any commutative `K`-algebra `R`, the map
`y ↦ B_R (·, y)` is a bijection from `R ⊗[K] V` onto its `R`-linear dual. -/
theorem bijective_flip_baseChange [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) : Function.Bijective (B.baseChange R).flip := by
  classical
  let b := Module.finBasis K V
  refine ⟨fun y y' h ↦ (b.baseChange R).ext_elem fun i ↦ ?_, fun ℓ ↦ ?_⟩
  · rw [← baseChange_one_tmul_dualBasis B hB, ← baseChange_one_tmul_dualBasis B hB]
    exact LinearMap.congr_fun h _
  · let y := (b.baseChange R).repr.symm
      (Finsupp.equivFunOnFinite.symm fun j ↦ ℓ (1 ⊗ₜ B.dualBasis hB b j))
    refine ⟨y, ((B.dualBasis hB b).baseChange R).ext fun i ↦ ?_⟩
    have h := baseChange_one_tmul_dualBasis B hB b y i
    rw [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply] at h
    rw [Basis.baseChange_apply]
    exact h

/-- **Coordinates and the transpose after base change**: if `τ` satisfies `B (τ x) y = B y x`, the
coordinates of `τ_R z` in the base change of the `B`-dual basis of `b` are those of `z` in the base
change of the `B.flip`-dual basis of `b`, over any commutative `K`-algebra `R`. -/
theorem equivFun_baseChange_apply_of_transpose {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) {τ : V →ₗ[K] V} (hτ : ∀ x y, B (τ x) y = B y x) (b : Basis ι K V)
    (z : R ⊗[K] V) :
    ((B.dualBasis hB b).baseChange R).equivFun (τ.baseChange R z) =
      ((B.flip.dualBasis hB.flip b).baseChange R).equivFun z := by
  have hrepr : (B.dualBasis hB b).repr.toLinearMap ∘ₗ τ =
      (B.flip.dualBasis hB.flip b).repr.toLinearMap :=
    (B.flip.dualBasis hB.flip b).ext fun i ↦ by
      simp [apply_flip_dualBasis_of_transpose hB hτ]
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    ext i
    have := congrArg (fun φ ↦ φ v i) hrepr
    simp_all [Basis.baseChange_repr_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The base-changed form in coordinates**: for a basis `b` of `V` and its `B`-dual basis `c`,
`B_R x y = ∑ᵢ xᵢ yᵢ`, where `xᵢ` are the coordinates of `x` in the base change of `c` and `yᵢ`
those of `y` in the base change of `b`, over any commutative `K`-algebra `R`. -/
theorem baseChange_eq_sum_dualBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (b : Basis κ K V) (x y : R ⊗[K] V) :
    B.baseChange R x y = ∑ i, ((B.dualBasis hB b).baseChange R).equivFun x i *
      (b.baseChange R).equivFun y i := by
  conv_lhs => rw [← ((B.dualBasis hB b).baseChange R).sum_equivFun x]
  simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Basis.baseChange_apply, baseChange_one_tmul_dualBasis, smul_eq_mul, Basis.equivFun_apply]

omit [Finite ι] [DecidableEq ι] in
/-- **The orthogonal complement of a subspace after base change**: for a basis `p` of a subspace `W`
of `V`, an element `x` of `R ⊗[K] V` lies in the extension of `{v | ∀ w ∈ W, B v w = 0}` exactly
when `B_R (x, 1 ⊗ p j) = 0` for all `j`, over any commutative `K`-algebra `R`. -/
theorem mem_baseChange_orthogonal_flip_iff (B : LinearMap.BilinForm K V) {W : Submodule K V}
    (p : Basis ι K W) {x : R ⊗[K] V} :
    x ∈ (B.flip.orthogonal W).baseChange R ↔ ∀ j, B.baseChange R x (1 ⊗ₜ (p j : V)) = 0 := by
  refine ⟨fun hx j ↦ ?_, fun h ↦ ?_⟩
  · suffices hle : (B.flip.orthogonal W).baseChange R ≤
        LinearMap.ker (LinearMap.flip (B.baseChange R) (1 ⊗ₜ (p j : V))) from
      LinearMap.mem_ker.1 (hle hx)
    refine Submodule.baseChange_le_iff_le_comap.2 fun v hv ↦ ?_
    have hv' : B v (p j) = 0 := hv _ (p j).property
    simp [baseChange_tmul, hv']
  · -- Expand `x` in a basis of `R` over `K`; the coefficients are orthogonal to `W`.
    let b := Basis.ofVectorSpace K R
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
    rw [Finsupp.sum]
    refine sum_mem fun i _ ↦
      Submodule.tmul_mem_baseChange_of_mem _ fun w hw ↦ ?_
    have hc : B (c i) ∘ₗ W.subtype = 0 := p.ext fun j ↦ by
      have hj := h j
      simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, baseChange_tmul] at hj
      by_cases hi : i ∈ c.support
      · simpa using linearIndependent_iff'.1 b.linearIndependent c.support
          (fun i ↦ B (c i) (p j)) (by simpa using hj) i hi
      · simp [Finsupp.notMem_support_iff.1 hi]
    exact LinearMap.congr_fun hc ⟨w, hw⟩

omit [Finite ι] [DecidableEq ι] in
/-- **Prescribed pairings with a linearly independent family**: if `B` maps `V` onto its dual and
`p` is a linearly independent family in `V`, then the values of `B_R (x, 1 ⊗ p j)` can be
prescribed, over any commutative `K`-algebra `R`. The assumption on `B` implies that `V` has finite
dimension. -/
theorem exists_forall_baseChange_apply_one_tmul_eq {B : LinearMap.BilinForm K V}
    (hB : Function.Surjective B) {p : ι → V} (hp : LinearIndependent K p) (q : ι → R) :
    ∃ x : R ⊗[K] V, ∀ j, B.baseChange R x (1 ⊗ₜ p j) = q j := by
  classical
  -- By the theorem of Erdős and Kaplansky, `V` has finite dimension, so the family is finite.
  have : FiniteDimensional K V := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    by_contra! h
    exact (Cardinal.lift_strictMono (lift_rank_lt_rank_dual h)).not_ge
      (by simpa using LinearMap.lift_rank_le_of_surjective B hB)
  have := hp.finite
  have := Fintype.ofFinite ι
  have hu (i : ι) : ∃ u, ∀ j, B u (p j) = if i = j then 1 else 0 := by
    obtain ⟨φ, hφ⟩ := ((Basis.span hp).coord i).exists_extend
    obtain ⟨u, rfl⟩ := hB φ
    exact ⟨u, fun j ↦ by simpa [Finsupp.single_apply, eq_comm, Basis.span_apply] using
      LinearMap.congr_fun hφ (Basis.span hp j)⟩
  choose u hu using hu
  exact ⟨∑ i, q i ⊗ₜ u i, fun j ↦ by simp [baseChange_tmul, hu]⟩

end Ring

variable {A A' : Type*} [CommRing A] [CommRing A']
  [Algebra A K] [Algebra A A'] [Algebra A K'] [Algebra A' K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  [Module A V] [IsScalarTower A K V]

omit [DecidableEq ι] in
/-- The dual of a lattice commutes with extending scalars, when the lattice is spanned
by a basis of its ambient vector space. The extension is taken inside `K' ⊗[K] V`. -/
theorem dualSubmodule_baseChange_of_basis (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule A V) (b : Basis ι K V) (hb : N = Submodule.span A (Set.range b)) :
    (B.baseChange K').dualSubmodule
        (Submodule.span A' ((fun x : V ↦ (1 : K') ⊗ₜ[K] x) '' (N : Set V))) =
      Submodule.span A' ((fun x : V ↦ (1 : K') ⊗ₜ[K] x) ''
        (B.dualSubmodule N : Set V)) := by
  classical
  have hspan (s : Set V) :
      Submodule.span A' ((fun x : V ↦ (1 : K') ⊗ₜ[K] x) '' Submodule.span A s) =
        Submodule.span A' ((fun x : V ↦ (1 : K') ⊗ₜ[K] x) '' s) := by
    let f : V →ₗ[A] K' ⊗[K] V := (TensorProduct.mk K K' V 1).restrictScalars A
    -- Expose the tensor lambda as an A-linear map so map_coe and map_span apply.
    -- Restricting scalars preserves its underlying function, so this equality is definitional.
    rw [show (fun x : V ↦ (1 : K') ⊗ₜ[K] x) = f from rfl, ← Submodule.map_coe,
      Submodule.map_span, Submodule.span_span_of_tower]
  rw [hb, dualSubmodule_span_of_basis B hB, hspan, hspan]
  simp only [← Set.range_comp, Function.comp_def, ← Basis.baseChange_apply]
  rw [dualSubmodule_span_of_basis _ (hB.baseChange K'), dualBasis_baseChange]

end LinearMap.BilinForm

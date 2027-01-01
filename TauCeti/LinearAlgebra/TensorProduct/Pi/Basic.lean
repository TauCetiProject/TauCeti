/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.Pi.Blocks

import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Exact.Pi

/-!
# Tensoring a finitely presented module with an arbitrary product

For an `R`-module `N` and a family of `R`-modules `(M i)`, Mathlib's comparison map
`TensorProduct.piRightHom : N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i`, `n ⊗ m ↦ (n ⊗ m i)ᵢ`, is an
isomorphism when the index type is finite (`TensorProduct.piRight`). This file shows that it is an
isomorphism for an *arbitrary* index type as soon as `N` is finitely presented.

The comparison map is natural in `N` (`TensorProduct.piRightHom_comp_rTensor`). For `N = R ^ n`
both sides are `n`-fold products of the factors, and a finite presentation
`R ^ m → R ^ n → N → 0` stays right exact after tensoring with the product and after taking the
product of the tensored sequences, so the five lemma gives the general case. Finite presentation
cannot be weakened to finite generation in general; this is why Chase's theorem, that arbitrary
products of flat modules are flat, holds over coherent rings, where finitely generated ideals are
finitely presented.

For an `R`-algebra `N` and a finite index type, the identification
`TensorProduct.piScalarRight : N ⊗[R] (ι → R) ≃ (ι → N)` sends `1 ⊗ x` to the coordinatewise image
`algebraMap R N ∘ x` (`TensorProduct.piScalarRight_one_tmul`). Transporting the base change of a
linear equivalence `(ι → R) ≃ (κ → R)` along it gives its scalar extension `(ι → A) ≃ (κ → A)`
(`LinearEquiv.extendScalarsPi`), which acts on vectors with coordinates in `R` as the original
equivalence and is compatible with identities, composition and inverses.

## Main definitions

* `LinearEquiv.extendScalarsPi`: the scalar extension of a linear equivalence between coordinate
  spaces.
* `Module.Basis.tensorPiEquiv`: for a basis `e` of an `A`-module `W`, the identification
  `A ⊗[R] (ι → R) ≃ W` of the base change of the coordinate space with `W`.

## Main results

* `TensorProduct.piRightHom_comp_rTensor`: naturality of `TensorProduct.piRightHom` in the
  left factor.
* `TensorProduct.piRightHom_bijective_of_finitePresentation`: tensoring with a finitely presented
  module commutes with arbitrary products.
* `TensorProduct.piRight_lTensor_apply_eq_lTensor_proj`: the components of an element of `N ⊗ N'`,
  for a finite product `N'`.
* `TensorProduct.ext_lTensor_proj`, `TensorProduct.ext_rTensor_proj`: elements of `N ⊗ N'` and of
  `N' ⊗ N`, for a finite product `N'`, are determined by their components.
* `TensorProduct.piLeft_tmul`: the image of a pure tensor under `TensorProduct.piLeft`.
* `TensorProduct.equivPiOfBijective`: an isomorphism `R ≃ ∀ i, M i`, `r ↦ (r • b i)ᵢ`, onto a
  finite product splits every `R`-module `N` as `∀ i, M i ⊗[R] N`, via `n ↦ (b i ⊗ n)ᵢ`.
* `TensorProduct.piRightHom_injective`: tensoring with a projective module maps injectively into
  an arbitrary product of tensor products.
* `TensorProduct.piScalarRight_one_tmul`: `1 ⊗ x` corresponds to `algebraMap R N ∘ x`.
* `TensorProduct.piScalarRightHom_bijective`: for `N` finite and free, `N ⊗[R] (ι → R) → (ι → N)`
  is bijective for every index type `ι`, with inverse given by splitting coordinates along a basis
  (`TensorProduct.piScalarRightHom_sum_tmul_compLeft_coord`).
* `TensorProduct.piScalarRightHom_bijective_of_finitePresentation`: the same for `N` finitely
  presented over a commutative ring.
* `TensorProduct.piScalarRightHom_injective`: for `N` projective, `N ⊗[R] (ι → R) → (ι → N)` is
  injective for every index type `ι`;
  `LinearMap.liftBaseChange_compLeft_algebraLinearMap_injective` is the form for the `A`-linear
  extension of the coordinatewise map `(ι → R) → (ι → A)`.
* `LinearEquiv.extendScalarsPi_apply_algebraMap_comp`: the scalar extension of `e` carries
  `algebraMap R A ∘ v` to `algebraMap R A ∘ e v`.
* `LinearEquiv.extendScalarsPi_refl`, `LinearEquiv.extendScalarsPi_trans`,
  `LinearEquiv.extendScalarsPi_symm`: functoriality of the scalar extension.
* `TensorProduct.piScalarRight_tmul_eq_smul`: for a commutative `R`-algebra `A`, the
  identification `A ⊗[R] (ι → R) ≃ (ι → A)` sends `a ⊗ v` to `a • (algebraMap R A ∘ v)`.
* `TensorProduct.piScalarRight_symm_algebraMap_comp`: conversely, `algebraMap R N ∘ v`
  corresponds to the pure tensor `1 ⊗ v`.
* `TensorProduct.piScalarRight_rTensor`: `piScalarRight` is natural in the module.
* `TensorProduct.piScalarRight_baseChange_mulLeft`: on `ι → A`, the base change of the diagonal
  endomorphism of `ι → R` with entries `c` is multiplication by `algebraMap R A ∘ c`.
* `TensorProduct.one_tmul_single_ne_zero`: the basis vector `1 ⊗ eᵢ` of `A ⊗[R] (ι → R)` is
  nonzero over a nontrivial `A`.
* `TensorProduct.piRight_comp_baseChange_ofBlocks`: under `TensorProduct.piRight`, the base change
  of a map between finite products assembled from blocks (`LinearMap.ofBlocks`) is assembled from
  the base-changed blocks.
* `TensorProduct.piRight_baseChange_single_comp_proj`,
  `TensorProduct.piRight_comp_baseChange_single`,
  `TensorProduct.map_piRight_baseChange_range_single`: under `TensorProduct.piRight`, the base
  changes of the coordinate idempotents, of the inclusions of the axes and of the axes themselves
  are the corresponding maps and submodules of the product of the tensor products.

## References

* S. U. Chase, *Direct products of modules*, Trans. Amer. Math. Soc. 97 (1960), §2.
-/

public section

open scoped TensorProduct

namespace TensorProduct

section ScalarExtension

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (ι : Type*) [Fintype ι]
  [DecidableEq ι] {N : Type*} [Semiring N] [Algebra R N] [Module S N] [IsScalarTower R S N]

/-- The identification `N ⊗[R] (ι → R) ≃ (ι → N)` sends `1 ⊗ x` to `x` read in `ι → N`. This is
the forward direction of Mathlib's `TensorProduct.piScalarRight_symm_algebraMap`. -/
theorem piScalarRight_one_tmul (x : ι → R) :
    piScalarRight R S N ι (1 ⊗ₜ x) = algebraMap R N ∘ x := by
  ext i
  simp [piScalarRight_apply, piScalarRightHom_tmul, Algebra.algebraMap_eq_smul_one]

end ScalarExtension

section FiniteFree

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  {N : Type*} [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N] {ι : Type*}

/-- Over a finite basis `b` of `N`, a vector `F : ι → N` is the image under `piScalarRightHom` of
`∑ k, b k ⊗ (b.coord k ∘ F)`: splitting each coordinate of `F` along `b` and reassembling recovers
`F`. -/
theorem piScalarRightHom_sum_tmul_compLeft_coord {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R N) (F : ι → N) :
    piScalarRightHom R S N ι (∑ k, b k ⊗ₜ[R] LinearMap.compLeft (b.coord k) ι F) = F := by
  ext j
  simp only [map_sum, piScalarRightHom_tmul, Finset.sum_apply, LinearMap.compLeft_apply,
    Function.comp_apply, Module.Basis.coord_apply]
  exact b.sum_repr (F j)

variable (R S N ι) in
/-- **Tensoring with a finite free module commutes with arbitrary powers of the scalars**: for
`N` finite and free over `R`, `N ⊗[R] (ι → R) → (ι → N)` is bijective for every index type `ι`,
finite or not. The inverse splits each coordinate along a finite basis of `N`
(`TensorProduct.piScalarRightHom_sum_tmul_compLeft_coord`). -/
theorem piScalarRightHom_bijective [Module.Free R N] [Module.Finite R N] :
    Function.Bijective (piScalarRightHom R S N ι) := by
  let b := Module.Free.chooseBasis R N
  refine ⟨Function.LeftInverse.injective (g := fun F ↦
      ∑ k, b k ⊗ₜ[R] LinearMap.compLeft (b.coord k) ι F) fun z ↦ ?_,
    Function.RightInverse.surjective (piScalarRightHom_sum_tmul_compLeft_coord b)⟩
  induction z using TensorProduct.inductionOn with
  | tmul n f =>
    -- The `k`-th coordinate vector of `f • n` is `b.coord k n • f`.
    have h (k) : LinearMap.compLeft (b.coord k) ι (piScalarRightHom R S N ι (n ⊗ₜ f)) =
        b.coord k n • f := by
      ext j
      simp [mul_comm]
    simp_rw [h, ← smul_tmul, ← sum_tmul, Module.Basis.coord_apply, b.sum_repr]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, tmul_add, Finset.sum_add_distrib, h₁, h₂]

end FiniteFree

variable {R : Type*} {ι : Type*} {M : ι → Type*}

section CommSemiring

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']

/-- The distributivity `(∀ i, M i) ⊗[R] N ≃ ∀ i, M i ⊗[R] N` sends `x ⊗ n` to `(x i ⊗ n)ᵢ`. -/
theorem piLeft_tmul [Fintype ι] [DecidableEq ι] (x : ∀ i, M i) (n : N) :
    piLeft R N M (x ⊗ₜ n) = fun i ↦ x i ⊗ₜ n :=
  rfl

variable (N) in
/-- If `r ↦ (r • b i)ᵢ` is a bijection from `R` onto the finite product `∀ i, M i` (for instance
`R → ∀ i, Bᵢ` with `b i = 1` for a decomposition of `R` as a finite product of rings `Bᵢ`), then
every `R`-module `N` splits as `∀ i, M i ⊗[R] N`, via `n ↦ (b i ⊗ n)ᵢ`
(`TensorProduct.equivPiOfBijective_apply`). It is the composite of `N ≃ R ⊗[R] N`, the
isomorphism `R ≃ ∀ i, M i` and `TensorProduct.piLeft`. -/
noncomputable def equivPiOfBijective [Finite ι] (b : ∀ i, M i)
    (hb : Function.Bijective fun (r : R) i ↦ r • b i) : N ≃ₗ[R] ∀ i, M i ⊗[R] N :=
  letI := Fintype.ofFinite ι
  open scoped Classical in
  (TensorProduct.lid R N).symm ≪≫ₗ
    (LinearEquiv.ofBijective (LinearMap.pi fun i ↦ LinearMap.toSpanSingleton R (M i) (b i))
      (by
        have h : (fun (r : R) i ↦ r • b i) =
            ⇑(LinearMap.pi fun i ↦ LinearMap.toSpanSingleton R (M i) (b i)) :=
          funext fun r ↦ funext fun i ↦ (LinearMap.toSpanSingleton_apply R (M i) (b i) r).symm
        exact h ▸ hb)).rTensor N ≪≫ₗ
    piLeft R N M

/-- Each component of `TensorProduct.equivPiOfBijective` sends `n` to `b i ⊗ₜ n`. -/
@[simp]
theorem equivPiOfBijective_apply [Finite ι] (b : ∀ i, M i)
    (hb : Function.Bijective fun (r : R) i ↦ r • b i) (n : N) (i : ι) :
    equivPiOfBijective N b hb n i = b i ⊗ₜ n := by
  let := Fintype.ofFinite ι
  classical
  rw [equivPiOfBijective, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.lid_symm_apply, LinearEquiv.rTensor_tmul, piLeft_tmul,
    LinearEquiv.ofBijective_apply]
  simp only [LinearMap.pi_apply, LinearMap.toSpanSingleton_apply, one_smul]

/-- The comparison map `N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i` is natural in `N`. -/
theorem piRightHom_comp_rTensor (f : N →ₗ[R] N') :
    piRightHom R R N' M ∘ₗ f.rTensor (∀ i, M i) =
      LinearMap.piMap (fun i ↦ f.rTensor (M i)) ∘ₗ piRightHom R R N M :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- Restricting scalars of `TensorProduct.piRightHom R S N M` to `R` recovers
`TensorProduct.piRightHom R R N M`. -/
@[simp]
theorem restrictScalars_piRightHom (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] :
    (piRightHom R S N M).restrictScalars R = piRightHom R R N M :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- For an arbitrary index type `ι` and a projective `R`-module `N`, the comparison map
`TensorProduct.piRightHom R S N M : N ⊗[R] (∀ i, M i) →ₗ[S] ∀ i, N ⊗[R] M i` is injective. -/
theorem piRightHom_injective (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] [Module.Projective R N] :
    Function.Injective (piRightHom R S N M) := by
  rw [← LinearMap.coe_restrictScalars R, restrictScalars_piRightHom]
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R N›
  have hfree : Function.Injective (piRightHom R R (N →₀ R) M) := by
    classical
    intro y z h
    apply (TensorProduct.finsuppScalarLeft R (∀ i, M i) N).injective
    ext k i
    have hproj (w : (N →₀ R) ⊗[R] (∀ i, M i)) :
        TensorProduct.finsuppScalarLeft R (∀ i, M i) N w k i =
          TensorProduct.finsuppScalarLeft R (M i) N (piRightHom R R (N →₀ R) M w i) k := by
      induction w using TensorProduct.inductionOn with
      | tmul f v => simp
      | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
    rw [hproj y, hproj z, h]
  have hs_inj : Function.Injective (s.rTensor (∀ i, M i)) :=
    Function.LeftInverse.injective (g := (Finsupp.linearCombination R id).rTensor (∀ i, M i))
      fun x ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hs, LinearMap.rTensor_id,
          LinearMap.id_apply]
  refine Function.Injective.of_comp (f := LinearMap.piMap fun i ↦ s.rTensor (M i)) ?_
  rw [← LinearMap.coe_comp, ← piRightHom_comp_rTensor s, LinearMap.coe_comp]
  exact hfree.comp hs_inj

/-- As a function, `TensorProduct.piScalarRightHom` is `TensorProduct.piRightHom` for the constant
family `R`, followed by `N ⊗[R] R ≃ N` in each coordinate. -/
theorem coe_piScalarRightHom_eq_comp (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] :
    ⇑(piScalarRightHom R S N ι) =
      ⇑(LinearEquiv.piCongrRight fun _ : ι ↦ TensorProduct.rid R N) ∘
        ⇑(piRightHom R R N fun _ : ι ↦ R) := by
  funext t
  induction t using TensorProduct.inductionOn with
  | tmul n f => ext; simp
  | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-- For an arbitrary index type `ι` and a projective `R`-module `N`, the comparison map
`TensorProduct.piScalarRightHom R S N ι : N ⊗[R] (ι → R) →ₗ[S] (ι → N)` is injective. -/
theorem piScalarRightHom_injective (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] [Module.Projective R N] :
    Function.Injective (piScalarRightHom R S N ι) := by
  rw [coe_piScalarRightHom_eq_comp]
  exact (LinearEquiv.injective _).comp (piRightHom_injective R)

/-- Tensoring a map into a product and then comparing with the product of tensor products
tensors each of its coordinate maps. -/
@[simp]
theorem piRightHom_lTensor_pi (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (f : ∀ i, N' →ₗ[R] M i) (x : N ⊗[R] N') :
    piRightHom R S N M ((LinearMap.pi f).lTensor N x) = fun i ↦ (f i).lTensor N x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => simp [hx, hy, Pi.add_def]

/-- Evaluating `TensorProduct.piRightHom` at coordinate `i` is `LinearMap.lTensor` of the `i`-th
coordinate projection `LinearMap.proj i`. -/
theorem piRightHom_apply_eq_lTensor_proj (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] (x : N ⊗[R] (∀ i, M i)) (i : ι) :
    piRightHom R S N M x i = (LinearMap.proj i).lTensor N x := by
  simpa only [LinearMap.pi_proj, LinearMap.lTensor_id, LinearMap.id_apply] using
    congrFun (piRightHom_lTensor_pi S (fun j ↦ LinearMap.proj (R := R) (φ := M) j) x) i

/-- If `e` identifies `N'` with a finite product, then the component at `i` of the element of
`∀ i, N ⊗ M i` given by `t : N ⊗ N'` is the image of `t` under `id ⊗ (proj i ∘ e)`. -/
theorem piRight_lTensor_apply_eq_lTensor_proj [Fintype ι] [DecidableEq ι]
    (e : N' ≃ₗ[R] ∀ i, M i) (t : N ⊗[R] N') (i : ι) :
    piRight R R N M (e.lTensor N t) i = (LinearMap.proj i ∘ₗ e.toLinearMap).lTensor N t := by
  rw [piRight_apply, piRightHom_apply_eq_lTensor_proj, LinearMap.lTensor_comp_apply,
    ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap]

/-- If `e` identifies `N'` with a finite product, then the elements of `N ⊗ N'` are determined by
their components. -/
theorem ext_lTensor_proj [Finite ι] (e : N' ≃ₗ[R] ∀ i, M i) {t t' : N ⊗[R] N'}
    (h : ∀ i, (LinearMap.proj i ∘ₗ e.toLinearMap).lTensor N t =
      (LinearMap.proj i ∘ₗ e.toLinearMap).lTensor N t') : t = t' := by
  classical
  let := Fintype.ofFinite ι
  refine (e.lTensor N ≪≫ₗ piRight R R N M).injective <| funext fun i ↦ ?_
  simpa only [LinearEquiv.trans_apply, piRight_lTensor_apply_eq_lTensor_proj] using h i

/-- If `e` identifies `N'` with a finite product, then the elements of `N' ⊗ N` are determined by
their components. -/
theorem ext_rTensor_proj [Finite ι] (e : N' ≃ₗ[R] ∀ i, M i) {t t' : N' ⊗[R] N}
    (h : ∀ i, (LinearMap.proj i ∘ₗ e.toLinearMap).rTensor N t =
      (LinearMap.proj i ∘ₗ e.toLinearMap).rTensor N t') : t = t' :=
  (TensorProduct.comm R N' N).injective <| ext_lTensor_proj e fun i ↦ by
    rw [LinearMap.lTensor_def, map_comm, map_comm, ← LinearMap.rTensor_def, h]

/-- Composing `TensorProduct.piRight R S N M` with `(LinearMap.pi f).lTensor N` yields
`LinearMap.pi fun i ↦ (f i).lTensor N`. -/
theorem piRight_comp_lTensor_pi (S : Type*) [CommSemiring S] [Algebra R S] [Module S N]
    [IsScalarTower R S N] [Fintype ι] [DecidableEq ι] (f : ∀ i, N' →ₗ[R] M i) :
    (piRight R S N M : N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i) ∘
        ((LinearMap.pi f).lTensor N) = LinearMap.pi fun i ↦ (f i).lTensor N :=
  funext fun x ↦ funext fun i ↦ by
    simpa only [Function.comp_apply, piRight_apply, LinearMap.pi_apply] using
      congrFun (piRightHom_lTensor_pi S f x) i

/-- For a finite family `f : ∀ i, N' →ₗ[R] M i`, `LinearMap.pi fun i ↦ (f i).lTensor N` is
injective if and only if `(LinearMap.pi f).lTensor N` is injective. -/
theorem pi_lTensor_injective_iff [Finite ι] (f : ∀ i, N' →ₗ[R] M i) :
    Function.Injective (LinearMap.pi fun i ↦ (f i).lTensor N) ↔
      Function.Injective ((LinearMap.pi f).lTensor N) := by
  classical
  let := Fintype.ofFinite ι
  rw [← piRight_comp_lTensor_pi R f, (piRight R R N M).injective.of_comp_iff]

/-- For a finite family, a tensor over a product equals a pure tensor exactly when the
corresponding coordinate equations hold. -/
theorem lTensor_pi_eq_tmul_iff [Finite ι] (f : ∀ i, N' →ₗ[R] M i)
    (x : N ⊗[R] N') (n : N) (z : ∀ i, M i) :
    (LinearMap.pi f).lTensor N x = n ⊗ₜ[R] z ↔ ∀ i, (f i).lTensor N x = n ⊗ₜ[R] z i := by
  classical
  let := Fintype.ofFinite ι
  rw [← (piRight R R N M).injective.eq_iff]
  simp only [piRight_apply, piRightHom_lTensor_pi, piRightHom_tmul, funext_iff]

end CommSemiring

section PiScalarRight

variable {A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- Read on `ι → A`, the pure tensor `a ⊗ v` is `a` times the vector `v` with coordinates mapped
into `A`. -/
theorem piScalarRight_tmul_eq_smul (a : A) (v : ι → R) :
    piScalarRight R A A ι (a ⊗ₜ v) = a • (algebraMap R A ∘ v) := by
  ext i
  simp [_root_.Algebra.smul_def, mul_comm]

/-- A vector with coordinates mapped from `R` corresponds to the pure tensor `1 ⊗ v`. This is
Mathlib's `TensorProduct.piScalarRight_symm_algebraMap` with the vector written as a composite,
the form in which it can be rewritten with. -/
theorem piScalarRight_symm_algebraMap_comp {S N : Type*} [CommSemiring S] [Algebra R S]
    [Semiring N] [Algebra R N] [Module S N] [IsScalarTower R S N] (v : ι → R) :
    (piScalarRight R S N ι).symm (algebraMap R N ∘ v) = 1 ⊗ₜ v :=
  piScalarRight_symm_algebraMap R S ι v

/-- `TensorProduct.piScalarRight` is natural in the module: a linear map `φ : N → N'` acting on
the left factor of `N ⊗ (ι → R)` acts coordinatewise on `ι → N`. The scalar ring `S` of the
right-hand side does not occur on the left, so it is explicit. -/
theorem piScalarRight_rTensor (S : Type*) {S' N N' : Type*} [CommSemiring S] [Algebra R S]
    [CommSemiring S'] [Algebra R S'] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] [AddCommMonoid N'] [Module R N'] [Module S' N'] [IsScalarTower R S' N']
    (φ : N →ₗ[R] N') (x : N ⊗[R] (ι → R)) :
    piScalarRight R S' N' ι (LinearMap.rTensor (ι → R) φ x) = φ ∘ piScalarRight R S N ι x := by
  induction x using TensorProduct.inductionOn with
  | tmul a f => ext i; simp
  | add x y hx hy => ext i; simp only [map_add, hx, hy, Pi.add_apply, Function.comp_apply]

/-- **Base change of a diagonal endomorphism.** Read on `ι → A`, the base change of the
multiplication by a vector `c : ι → R` is the multiplication by `c` with coordinates mapped into
`A`. -/
theorem piScalarRight_baseChange_mulLeft (c : ι → R) (x : A ⊗[R] (ι → R)) :
    piScalarRight R A A ι ((LinearMap.mulLeft R c).baseChange A x) =
      (algebraMap R A ∘ c) * piScalarRight R A A ι x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => ext i; simp [_root_.Algebra.smul_def, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]

omit [Fintype ι] in
/-- The basis vector `1 ⊗ eᵢ` of `A ⊗[R] (ι → R)` is nonzero over a nontrivial `A`. -/
theorem one_tmul_single_ne_zero [Nontrivial A] (i : ι) :
    (1 : A) ⊗ₜ[R] (Pi.single i 1 : ι → R) ≠ 0 := by
  intro h
  simpa using congr_arg (fun w ↦ piScalarRightHom R A A ι w i) h

end PiScalarRight

section OfBlocks

variable (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] {κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : κ → Type*} [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]

/-- **Base change of a map assembled from blocks.** For a map `LinearMap.ofBlocks f` between finite
products assembled from blocks `f i j : M i → N j`, the isomorphisms `TensorProduct.piRight` of
`A ⊗[R] Π i, M i` with `Π i, A ⊗[R] M i` carry the base change of the map to the map assembled
from the base-changed blocks `(f i j).baseChange A`. -/
theorem piRight_comp_baseChange_ofBlocks (f : ∀ i j, M i →ₗ[R] N j) :
    (piRight R A A N).toLinearMap ∘ₗ (LinearMap.ofBlocks f).baseChange A =
      LinearMap.ofBlocks (fun i j ↦ (f i j).baseChange A) ∘ₗ (piRight R A A M).toLinearMap := by
  ext a x j
  simp [LinearMap.ofBlocks_apply, tmul_sum]

end OfBlocks

section Single

variable (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι] [DecidableEq ι]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

variable {A} in
/-- Tensor distributivity `TensorProduct.piRight` carries the base change of the coordinate
idempotent `single i ∘ proj i` to the coordinate idempotent at `i` of the product of the tensor
products. -/
theorem piRight_baseChange_single_comp_proj (i : ι) (x : A ⊗[R] (∀ i, M i)) :
    piRight R A A M ((LinearMap.single R M i ∘ₗ LinearMap.proj i).baseChange A x) =
      Pi.single i (piRight R A A M x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    ext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply, Pi.single_add]

/-- Tensor distributivity `TensorProduct.piRight` carries the base change of the inclusion of the
axis `i` to the inclusion of the axis `i` of the product of the tensor products. This is the
linear-map form of Mathlib's `TensorProduct.piRight_symm_single`. -/
theorem piRight_comp_baseChange_single (i : ι) :
    (piRight R A A M).toLinearMap ∘ₗ (LinearMap.single R M i).baseChange A =
      LinearMap.single A (fun i ↦ A ⊗[R] M i) i := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.coe_single,
      LinearMap.coe_single, ← piRight_symm_single R A A M, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Tensor distributivity `TensorProduct.piRight` carries the base change of the axis `i` of
`∀ i, M i` to the axis `i` of the product of the tensor products. -/
theorem map_piRight_baseChange_range_single (i : ι) :
    ((LinearMap.range (LinearMap.single R M i)).baseChange A).map
        (piRight R A A M).toLinearMap =
      LinearMap.range (LinearMap.single A (fun i ↦ A ⊗[R] M i) i) := by
  rw [← LinearMap.range_baseChange, ← LinearMap.range_comp, piRight_comp_baseChange_single]

end Single

section CommRing

variable [CommRing R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

variable (R M) in
/-- Tensoring with a finite free module commutes with arbitrary products: both sides of the
comparison map are `κ`-fold products of the factors. -/
private theorem piRightHom_bijective_of_finite_free (κ : Type*) [Finite κ] :
    Function.Bijective (piRightHom R R (κ → R) M) := by
  classical
  have := Fintype.ofFinite κ
  let e₁ : (κ → R) ⊗[R] (∀ i, M i) ≃ₗ[R] κ → ∀ i, M i :=
    TensorProduct.comm R _ _ ≪≫ₗ piScalarRight R R (∀ i, M i) κ
  let e₂ : (∀ i, (κ → R) ⊗[R] M i) ≃ₗ[R] ∀ i, κ → M i :=
    LinearEquiv.piCongrRight fun i ↦ TensorProduct.comm R _ _ ≪≫ₗ piScalarRight R R (M i) κ
  let e₃ : (κ → ∀ i, M i) ≃ₗ[R] ∀ i, κ → M i :=
    { Equiv.piComm fun (_ : κ) i ↦ M i with
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h : e₂.toLinearMap ∘ₗ piRightHom R R (κ → R) M = (e₁ ≪≫ₗ e₃).toLinearMap :=
    TensorProduct.ext' fun x m ↦ by
      ext i k
      simp [e₁, e₂, e₃, Equiv.piComm, Function.swap]
  rw [← e₂.bijective.of_comp_iff', ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, h]
  exact LinearEquiv.bijective _

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- **Tensoring with a finitely presented module commutes with arbitrary products**: for `N`
finitely presented, `N ⊗[R] (∀ i, M i) → ∀ i, N ⊗[R] M i` is bijective for every index type,
finite or not. -/
theorem piRightHom_bijective_of_finitePresentation (S : Type*) [CommSemiring S] [Algebra R S]
    [Module S N] [IsScalarTower R S N] [Module.FinitePresentation R N] :
    Function.Bijective (piRightHom R S N M) := by
  -- `piRightHom` is `S`-linear only for bookkeeping: as a function it is the `R`-linear one.
  rw [← LinearMap.coe_restrictScalars R, restrictScalars_piRightHom]
  obtain ⟨n, m, f, g, hf, hfg⟩ := Module.FinitePresentation.exists_fin' R N
  -- Five lemma on the presentation `R ^ m → R ^ n → N → 0`, tensored with the product (top row)
  -- and tensored with each factor before taking the product (bottom row).
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (g.rTensor (∀ i, M i)) (f.rTensor (∀ i, M i))
    (LinearMap.piMap fun i ↦ g.rTensor (M i)) (LinearMap.piMap fun i ↦ f.rTensor (M i))
    (piRightHom R R (Fin m → R) M) (piRightHom R R (Fin n → R) M) (piRightHom R R N M)
    (piRightHom_comp_rTensor g).symm (piRightHom_comp_rTensor f).symm
    (rTensor_exact _ hfg hf) (Function.Exact.piMap fun i ↦ rTensor_exact (M i) hfg hf)
    (piRightHom_bijective_of_finite_free R M (Fin m)).surjective
    (piRightHom_bijective_of_finite_free R M (Fin n))
    (LinearMap.rTensor_surjective _ hf)
    (Function.Surjective.piMap fun i ↦ LinearMap.rTensor_surjective (M i) hf)

end CommRing

/-- **Tensoring with a finitely presented module commutes with arbitrary powers of the scalars**:
for `N` finitely presented over `R`, `N ⊗[R] (ι → R) → (ι → N)` is bijective for every index type
`ι`, finite or not. -/
theorem piScalarRightHom_bijective_of_finitePresentation (R S N ι : Type*) [CommRing R]
    [CommSemiring S] [Algebra R S] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module.FinitePresentation R N] :
    Function.Bijective (piScalarRightHom R S N ι) := by
  rw [coe_piScalarRightHom_eq_comp]
  exact (LinearEquiv.bijective _).comp (piRightHom_bijective_of_finitePresentation R)

end TensorProduct

namespace LinearMap

/-- The `A`-linear extension of the coordinatewise map `(ι → R) → (ι → A)` is
`TensorProduct.piScalarRightHom`. -/
theorem liftBaseChange_compLeft_algebraLinearMap (R A ι : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] :
    ((Algebra.linearMap R A).compLeft ι).liftBaseChange A =
      TensorProduct.piScalarRightHom R A A ι := by
  ext v i
  simp [Algebra.algebraMap_eq_smul_one]

/-- For an arbitrary index type `ι` and an `R`-algebra `A` which is projective as an `R`-module, the
`A`-linear extension `A ⊗[R] (ι → R) → (ι → A)` of the coordinatewise map `(ι → R) → (ι → A)` is
injective. -/
theorem liftBaseChange_compLeft_algebraLinearMap_injective (R A ι : Type*) [CommSemiring R]
    [CommSemiring A] [Algebra R A] [Module.Projective R A] :
    Function.Injective (((Algebra.linearMap R A).compLeft ι).liftBaseChange A) := by
  rw [liftBaseChange_compLeft_algebraLinearMap]
  exact TensorProduct.piScalarRightHom_injective A

end LinearMap

namespace LinearEquiv

open TensorProduct

variable {R : Type*} (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- The scalar extension of a linear equivalence `e : (ι → R) ≃ (κ → R)` to an `R`-algebra `A`:
the base change `A ⊗[R] (ι → R) ≃ A ⊗[R] (κ → R)` of `e`, transported to coordinates along
`TensorProduct.piScalarRight`. It carries `algebraMap R A ∘ v` to `algebraMap R A ∘ e v`
(`LinearEquiv.extendScalarsPi_apply_algebraMap_comp`). -/
noncomputable def extendScalarsPi (e : (ι → R) ≃ₗ[R] (κ → R)) : (ι → A) ≃ₗ[A] (κ → A) :=
  (piScalarRight R A A ι).symm ≪≫ₗ e.baseChange R A _ _ ≪≫ₗ piScalarRight R A A κ

/-- The scalar extension of `e` acts on vectors with coordinates in `R` as `e`. -/
@[simp]
theorem extendScalarsPi_apply_algebraMap_comp (e : (ι → R) ≃ₗ[R] (κ → R)) (v : ι → R) :
    e.extendScalarsPi A (algebraMap R A ∘ v) = algebraMap R A ∘ e v := by
  rw [extendScalarsPi, trans_apply, trans_apply, ← piScalarRight_one_tmul R A ι,
    symm_apply_apply, baseChange_tmul, piScalarRight_one_tmul]

/-- The scalar extension of the identity is the identity. -/
@[simp]
theorem extendScalarsPi_refl : (refl R (ι → R)).extendScalarsPi A = refl A (ι → A) := by
  ext x : 1
  simp only [extendScalarsPi, trans_apply, refl_apply]
  rw [← one_eq_refl, baseChange_one, one_eq_refl, refl_apply, apply_symm_apply]

/-- The scalar extension of a composite is the composite of the scalar extensions. -/
theorem extendScalarsPi_trans (e : (ι → R) ≃ₗ[R] (κ → R)) (f : (κ → R) ≃ₗ[R] (μ → R)) :
    (e.trans f).extendScalarsPi A = (e.extendScalarsPi A).trans (f.extendScalarsPi A) := by
  ext x : 1
  simp only [extendScalarsPi, baseChange_trans, trans_apply, symm_apply_apply]

/-- The scalar extension of the inverse is the inverse of the scalar extension. -/
theorem extendScalarsPi_symm (e : (ι → R) ≃ₗ[R] (κ → R)) :
    e.symm.extendScalarsPi A = (e.extendScalarsPi A).symm := by
  ext x : 1
  simp only [extendScalarsPi, baseChange_symm, trans_apply, symm_trans_apply, symm_symm]

end LinearEquiv

namespace Module.Basis

variable (R : Type*) {A W ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid W] [Module A W] [Fintype ι] [DecidableEq ι]

/-- For a basis `e` of an `A`-module `W` and an `R`-algebra `A`, the identification
`A ⊗[R] (ι → R) ≃ W` of the base change of `ι → R` with `W`, sending `a ⊗ x` to
`a • ∑ i, algebraMap R A (x i) • e i`. -/
noncomputable def tensorPiEquiv (e : Basis ι A W) : A ⊗[R] (ι → R) ≃ₗ[A] W :=
  (TensorProduct.piScalarRight R A A ι).trans e.equivFun.symm

/-- The pure tensor `a ⊗ x` corresponds to `a • ∑ i, algebraMap R A (x i) • e i`. -/
@[simp]
theorem tensorPiEquiv_tmul (e : Basis ι A W) (a : A) (x : ι → R) :
    e.tensorPiEquiv R (a ⊗ₜ x) = a • ∑ i, algebraMap R A (x i) • e i := by
  simp [tensorPiEquiv, Finset.smul_sum, smul_smul, Algebra.smul_def, mul_comm]

/-- The inverse of `e.tensorPiEquiv R` takes a vector to its coordinates in `e`, read in
`A ⊗[R] (ι → R)`. -/
@[simp]
theorem tensorPiEquiv_symm_apply (e : Basis ι A W) (v : W) :
    (e.tensorPiEquiv R).symm v = (TensorProduct.piScalarRight R A A ι).symm (e.repr v) := by
  simp [tensorPiEquiv]

end Module.Basis

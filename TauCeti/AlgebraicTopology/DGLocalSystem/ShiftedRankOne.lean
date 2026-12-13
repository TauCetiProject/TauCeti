/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Shift
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne

/-!
# Tensoring with a rank-one local system placed in a nonzero degree

A rank-one local system `L` on a pointed space `(B, b)` is the free module `R` in degree `0` on
which a loop `γ` acts by a unit `ρ(γ)`, and the tensor product `𝓕 ⊗ L` of a DG local system with
it is `TauCeti.RankOneLocalSystem.tensor`. Placing the generator of `L` in homological degree
`-n` instead gives the shifted local system `L[n]`, with `C[n]_j = C_{j+n}`, and the tensor product
`𝓕 ⊗ L[n]` (`TauCeti.RankOneLocalSystem.shiftedTensor`). An element `α ⊗ ℓ` with `α` of
homological degree `p` has degree `p - n`; the differential is that of `𝓕`, since `L[n]` has none;
and a cube `σ` of dimension `k` has to pass the generator of `L[n]` to act, so it acts by the
Koszul sign `(-1)^(n k)` times its action `ρ(σ 0) σ` on `𝓕 ⊗ L`
(`TauCeti.RankOneLocalSystem.shiftedTensorEquiv_op_smul_lof_ofCube`).

This is the right shift `(𝓕 ⊗ L) ⊗ R[-n]` of `TauCeti.DGRightModuleCat.rightShift`, read in the
cohomological grading `C^{-j} = C_j` of DG local systems. Exchanging the two suspensions compares
it with the shift `(𝓕 ⊗ L)[n]`, whose differential is `(-1)^n d`
(`TauCeti.RankOneLocalSystem.shiftedTensorIsoShift`): on `α ⊗ ℓ` with `α` of homological degree
`p` the comparison is multiplication by `(-1)^(n p)`
(`TauCeti.RankOneLocalSystem.shiftEquiv_shiftedTensorIsoShift_hom_app_of_mem`), natural in `𝓕`.

For odd `n` the Koszul factor cannot be dropped in general. The identity `α ⊗ ℓ ↦ α ⊗ ℓ` is a
morphism of DG local systems `𝓕 ⊗ L[n] ⟶ (𝓕 ⊗ L)[n]` exactly when `(-1)^n d = d` on `𝓕` and
every cube `σ` of dimension `k` acts on `𝓕` as `(-1)^(n k) σ` does
(`TauCeti.RankOneLocalSystem.exists_hom_eq_shiftedTensorEquiv_iff`). For odd `n`, over a ground
ring with `2 ≠ 0`, this fails already for the regular DG local system `C_*(Ω_b B; R)`
(`TauCeti.RankOneLocalSystem.not_exists_hom_eq_shiftedTensorEquiv_regular`): the `1`-chain of the
constant loops of durations in `[0, 1]` has homological degree `1`, where the Koszul factor
`(-1)^n` is `-1`, and its boundary is not killed by `2`, so the identity does not commute with the
differentials.

In the Viterbo isomorphism of Barraud–Damian–Humilière–Oancea for a closed `n`-manifold `Q`, the
graded twist is `η_gr = η₀[n]` for a degree-zero twist `η₀` on the free loop space, and this
comparison is the identification `𝓕 ⊗ η_gr ≅ (𝓕 ⊗ η₀)[n]`, with its Koszul factor, between the
twisted coefficients written with the graded twist and the shifted ones written with `η₀`.

## Main definitions

* `TauCeti.RankOneLocalSystem.shiftedTensor`: `𝓕 ⊗ L[n]`.
* `TauCeti.RankOneLocalSystem.shiftedTensorEquiv`: its underlying module is that of `𝓕`.
* `TauCeti.RankOneLocalSystem.shiftedTensorIsoShift`: `𝓕 ⊗ L[n] ≅ (𝓕 ⊗ L)[n]`, natural in `𝓕`.

## Main results

* `TauCeti.RankOneLocalSystem.shiftedTensorEquiv_op_smul_lof_ofCube`: a cube of dimension `k`
  acts on `𝓕 ⊗ L[n]` by `(-1)^(n k) ρ(σ 0) σ`.
* `TauCeti.RankOneLocalSystem.shiftEquiv_shiftedTensorIsoShift_hom_app_of_mem`: on an element of
  homological degree `p` of `𝓕`, the comparison is multiplication by `(-1)^(n p)`, and
  `TauCeti.RankOneLocalSystem.shiftedTensorEquiv_shiftedTensorIsoShift_inv_app_of_mem`, the same
  for its inverse.
* `TauCeti.RankOneLocalSystem.exists_hom_eq_shiftedTensorEquiv_iff`: the comparison without the
  Koszul factor is a morphism only when the Koszul signs act trivially on `𝓕`.
* `TauCeti.RankOneLocalSystem.not_exists_hom_eq_shiftedTensorEquiv_regular`: for odd `n` and
  `2 ≠ 0` it is not a morphism on the regular DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti.RankOneLocalSystem

universe uM

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R]
  (L : RankOneLocalSystem B b R)

/-- **The tensor product with a shifted rank-one local system** `𝓕 ⊗ L[n]`, with the generator of
`L` in homological degree `-n`: the right shift by `-n` of `𝓕 ⊗ L` in the cohomological grading. -/
abbrev shiftedTensor (n : ℤ) : DGLocalSystem.{uM} B b R ⥤ DGLocalSystem.{uM} B b R :=
  L.tensor ⋙ DGRightModuleCat.rightShiftFunctor (-n)

/-- The underlying module of `𝓕 ⊗ L[n]` over the ground ring is that of `𝓕`, through
`α ⊗ ℓ ↦ α`. -/
-- The source is `(L.shiftedTensor n).obj 𝓕` in simp-normal form, so that the characteristic
-- lemmas below can be simp lemmas.
def shiftedTensorEquiv (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R) :
    (L.tensor.obj 𝓕).rightShift (-n) ≃ₗ[R] 𝓕 :=
  ((L.tensor.obj 𝓕).rightShiftEquiv (-n)).trans (DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕)

/-- `shiftedTensorEquiv` first forgets the right shift of `𝓕 ⊗ L`, then the restriction of
scalars along the twist. -/
theorem shiftedTensorEquiv_apply (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R)
    (x : (L.tensor.obj 𝓕).rightShift (-n)) :
    L.shiftedTensorEquiv n 𝓕 x =
      DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕 ((L.tensor.obj 𝓕).rightShiftEquiv (-n) x) :=
  (rfl)

/-- The inverse of `shiftedTensorEquiv` composes the inverses in the opposite order. -/
theorem shiftedTensorEquiv_symm_apply (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R) (y : 𝓕) :
    (L.shiftedTensorEquiv n 𝓕).symm y =
      ((L.tensor.obj 𝓕).rightShiftEquiv (-n)).symm
        ((DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕).symm y) :=
  (rfl)

/-- An element of `𝓕 ⊗ L[n]` has cohomological degree `q` exactly when the corresponding element
of `𝓕` has degree `q - n`. -/
@[simp]
theorem shiftedTensorEquiv_mem_grading_iff (n q : ℤ) (𝓕 : DGLocalSystem.{uM} B b R)
    (x : (L.tensor.obj 𝓕).rightShift (-n)) :
    L.shiftedTensorEquiv n 𝓕 x ∈ 𝓕.grading (q - n) ↔
      x ∈ ((L.tensor.obj 𝓕).rightShift (-n)).grading q := by
  have hx := (L.tensor.obj 𝓕).rightShiftEquiv_mem_grading_iff (-n) q x
  rw [DGRightModuleCat.mem_restrictScalars_obj_grading, ← sub_eq_add_neg] at hx
  rwa [shiftedTensorEquiv_apply]

/-- The differential of `𝓕 ⊗ L[n]` is that of `𝓕`, with no sign. -/
@[simp]
theorem shiftedTensorEquiv_differential (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R)
    (x : (L.tensor.obj 𝓕).rightShift (-n)) :
    L.shiftedTensorEquiv n 𝓕 (((L.tensor.obj 𝓕).rightShift (-n)).differential x) =
      𝓕.differential (L.shiftedTensorEquiv n 𝓕 x) := by
  rw [shiftedTensorEquiv_apply, shiftedTensorEquiv_apply]
  exact (congrArg _ ((L.tensor.obj 𝓕).rightShiftEquiv_differential (-n) x)).trans
    (DGRightModuleCat.restrictScalarsEquiv_differential L.twist 𝓕 _)

/-- **The action on `𝓕 ⊗ L[n]`**: a cube `σ` of dimension `k` acts by the Koszul sign
`(-1)^(n k)` times `ρ(σ 0)` times its action on `𝓕`. -/
theorem shiftedTensorEquiv_op_smul_lof_ofCube (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R) {k : ℕ}
    (σ : SingularCube (MooreLoopSpace B b) k) (x : (L.shiftedTensor n).obj 𝓕) :
    L.shiftedTensorEquiv n 𝓕 (op (cubicalChainLof (MooreLoopSpace B b) R k
        (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ)) • x) =
      (n * k).negOnePow • (L.ρ (σ 0) : R) • (op (cubicalChainLof (MooreLoopSpace B b) R k
        (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ)) •
          L.shiftedTensorEquiv n 𝓕 x) := by
  rw [shiftedTensorEquiv_apply, shiftedTensorEquiv_apply,
    DGRightModuleCat.rightShiftEquiv_op_smul_of_mem _ _ (cubicalChainLof_mem _ _ _),
    map_zsmul_unit, tensor_smul_lof_ofCube, neg_mul_neg]

/-- **Exchanging the suspensions** `𝓕 ⊗ L[n] ≅ (𝓕 ⊗ L)[n]`, natural in `𝓕`: on `α ⊗ ℓ` with `α`
of homological degree `p` it is multiplication by the Koszul sign `(-1)^(n p)`. -/
def shiftedTensorIsoShift (n : ℤ) :
    L.shiftedTensor.{uM} n ≅ L.tensor ⋙ DGRightModuleCat.shiftFunctor (-n) :=
  Functor.isoWhiskerLeft L.tensor (DGRightModuleCat.rightShiftFunctorIsoShiftFunctor (-n))

/-- The component of `shiftedTensorIsoShift` at `𝓕` is the exchange of the suspensions of
`𝓕 ⊗ L`. -/
@[simp]
theorem shiftedTensorIsoShift_hom_app (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R) :
    (L.shiftedTensorIsoShift n).hom.app 𝓕 = ((L.tensor.obj 𝓕).rightShiftIsoShift (-n)).hom := by
  rw [shiftedTensorIsoShift, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    DGRightModuleCat.rightShiftFunctorIsoShiftFunctor_hom_app]

/-- The inverse component of `shiftedTensorIsoShift` at `𝓕` is the inverse exchange of the
suspensions of `𝓕 ⊗ L`. -/
@[simp]
theorem shiftedTensorIsoShift_inv_app (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R) :
    (L.shiftedTensorIsoShift n).inv.app 𝓕 = ((L.tensor.obj 𝓕).rightShiftIsoShift (-n)).inv := by
  rw [shiftedTensorIsoShift, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    DGRightModuleCat.rightShiftFunctorIsoShiftFunctor_inv_app]

/-- **The Koszul factor** of `𝓕 ⊗ L[n] ≅ (𝓕 ⊗ L)[n]`: on `α ⊗ ℓ` with `α` of homological degree
`p`, that is of cohomological degree `-p`, it is multiplication by `(-1)^(n p)`. -/
theorem shiftEquiv_shiftedTensorIsoShift_hom_app_of_mem (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R)
    {p : ℤ} {x : (L.shiftedTensor n).obj 𝓕} (hx : L.shiftedTensorEquiv n 𝓕 x ∈ 𝓕.grading (-p)) :
    DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕
        ((L.tensor.obj 𝓕).shiftEquiv (-n) ((L.shiftedTensorIsoShift n).hom.app 𝓕 x)) =
      (n * p).negOnePow • L.shiftedTensorEquiv n 𝓕 x := by
  rw [shiftedTensorEquiv_apply] at hx
  have hx' : (L.tensor.obj 𝓕).rightShiftEquiv (-n) x ∈ (L.tensor.obj 𝓕).grading (-p) :=
    (DGRightModuleCat.mem_restrictScalars_obj_grading _ _ _ _).2 hx
  rw [shiftedTensorIsoShift_hom_app,
    DGRightModuleCat.shiftEquiv_rightShiftIsoShift_hom_apply_of_mem _ _ hx', map_zsmul_unit,
    neg_mul_neg, shiftedTensorEquiv_apply]

/-- The Koszul factor of the inverse `(𝓕 ⊗ L)[n] ≅ 𝓕 ⊗ L[n]`: on `α ⊗ ℓ` with `α` of homological
degree `p`, it is again multiplication by `(-1)^(n p)`. -/
theorem shiftedTensorEquiv_shiftedTensorIsoShift_inv_app_of_mem (n : ℤ)
    (𝓕 : DGLocalSystem.{uM} B b R) {p : ℤ}
    {x : (L.tensor ⋙ DGRightModuleCat.shiftFunctor (-n)).obj 𝓕}
    (hx : DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕 ((L.tensor.obj 𝓕).shiftEquiv (-n) x) ∈
      𝓕.grading (-p)) :
    L.shiftedTensorEquiv n 𝓕 ((L.shiftedTensorIsoShift n).inv.app 𝓕 x) =
      (n * p).negOnePow •
        DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕 ((L.tensor.obj 𝓕).shiftEquiv (-n) x) := by
  have hx' : (L.tensor.obj 𝓕).shiftEquiv (-n) x ∈ (L.tensor.obj 𝓕).grading (-p) :=
    (DGRightModuleCat.mem_restrictScalars_obj_grading _ _ _ _).2 hx
  rw [shiftedTensorIsoShift_inv_app, shiftedTensorEquiv_apply,
    DGRightModuleCat.rightShiftEquiv_rightShiftIsoShift_inv_apply_of_mem _ _ hx', map_zsmul_unit,
    neg_mul_neg]

/-- Read in `𝓕`, the Koszul twist by `-n` of a cube `σ` of dimension `k` acts on `𝓕 ⊗ L` by the
sign `(-1)^(n k)` times `ρ(σ 0)` times the action of `σ` on `𝓕`. -/
private theorem restrictScalarsEquiv_koszulTwist_smul (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R)
    {k : ℕ} (σ : SingularCube (MooreLoopSpace B b) k) (y : L.tensor.obj 𝓕) :
    DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕
        (op (InternalGrading.koszulTwistAlgEquiv (R := R) (A := loopChainAlgebra B b R)
          (cubicalChainGrading (MooreLoopSpace B b) R) (-n)
          (cubicalChainLof (MooreLoopSpace B b) R k
          (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ))) • y) =
      (L.ρ (σ 0) : R) • (n * k).negOnePow • (op (cubicalChainLof (MooreLoopSpace B b) R k
        (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ)) •
          DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕 y) := by
  rw [InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ _ (cubicalChainLof_mem _ _ _),
    neg_mul_neg, op_smul, smul_assoc, map_zsmul_unit, tensor_smul_lof_ofCube, smul_comm]

/-- The chains of the cubes span the loop chains over `R`. -/
private theorem span_cubicalChainLof_ofCube_eq_top :
    Submodule.span R (Set.range fun p : Σ k, SingularCube (MooreLoopSpace B b) k ↦
      cubicalChainLof (MooreLoopSpace B b) R p.1
        (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R p.2)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a ↦ ?_
  induction a using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of k y =>
    rw [← DirectSum.lof_eq_of R]
    induction y using NormalizedCubicalChain.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
    | ofCube σ => exact Submodule.subset_span ⟨⟨k, σ⟩, rfl⟩
  | add a a' ha ha' => exact Submodule.add_mem _ ha ha'

/-- **When the Koszul factor of `𝓕 ⊗ L[n] ≅ (𝓕 ⊗ L)[n]` can be dropped**: the identity
`α ⊗ ℓ ↦ α ⊗ ℓ` is a morphism of DG local systems from `𝓕 ⊗ L[n]` to `(𝓕 ⊗ L)[n]` exactly when
`(-1)^n d = d` on `𝓕` and every cube `σ` of dimension `k` acts on `𝓕` as `(-1)^(n k) σ` does. For
odd `n` the first condition says that `2 d = 0` on `𝓕`. -/
theorem exists_hom_eq_shiftedTensorEquiv_iff (n : ℤ) (𝓕 : DGLocalSystem.{uM} B b R) :
    (∃ f : (L.shiftedTensor n).obj 𝓕 ⟶ (L.tensor ⋙ DGRightModuleCat.shiftFunctor (-n)).obj 𝓕,
        ∀ x, DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕
          ((L.tensor.obj 𝓕).shiftEquiv (-n) (f x)) = L.shiftedTensorEquiv n 𝓕 x) ↔
      (∀ x : 𝓕, n.negOnePow • 𝓕.differential x = 𝓕.differential x) ∧
        ∀ (k : ℕ) (σ : SingularCube (MooreLoopSpace B b) k) (x : 𝓕),
          (n * k).negOnePow • (op (cubicalChainLof (MooreLoopSpace B b) R k
              (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ)) • x) =
            op (cubicalChainLof (MooreLoopSpace B b) R k
              (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ)) • x := by
  let e := DGRightModuleCat.restrictScalarsEquiv L.twist 𝓕
  have h := (L.tensor.obj 𝓕).exists_hom_shiftEquiv_eq_rightShiftEquiv_iff (-n)
  rw [Int.negOnePow_neg] at h
  refine (exists_congr fun f ↦ forall_congr' fun x ↦ ?_).trans (h.trans ?_)
  · rw [shiftedTensorEquiv_apply]
    exact e.injective.eq_iff
  refine and_congr ⟨fun hd x ↦ ?_, fun hd x ↦ e.injective ?_⟩ ⟨fun hs k σ x ↦ ?_,
    fun hs ↦ (L.tensor.obj 𝓕).op_koszulTwistAlgEquiv_smul_eq_of_span_eq_top (-n)
      span_cubicalChainLof_ofCube_eq_top ?_⟩
  · simpa only [map_zsmul_unit, DGRightModuleCat.restrictScalarsEquiv_differential,
      LinearEquiv.apply_symm_apply, e] using congrArg e (hd (e.symm x))
  · rw [map_zsmul_unit, DGRightModuleCat.restrictScalarsEquiv_differential, hd]
  · have hσ := congrArg e (hs (cubicalChainLof (MooreLoopSpace B b) R k
      (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ)) (e.symm x))
    rw [restrictScalarsEquiv_koszulTwist_smul, tensor_smul_lof_ofCube,
      LinearEquiv.apply_symm_apply] at hσ
    exact (smul_left_cancel_iff (L.ρ (σ 0))).1 (by simpa only [Units.smul_def] using hσ)
  · -- The chains of the cubes span the loop chains, so it suffices to treat a cube.
    rintro _ ⟨⟨k, σ⟩, rfl⟩ x
    refine e.injective ?_
    rw [restrictScalarsEquiv_koszulTwist_smul, tensor_smul_lof_ofCube, hs]

/-- The `1`-cube of the constant loops of durations `t ∈ [0, 1]`. -/
private def constLoopCube : SingularCube (MooreLoopSpace B b) 1 :=
  ⟨fun t ↦ MooreLoopSpace.constOfLength b (unitInterval.toNNReal (t 0)), by fun_prop⟩

private theorem constLoopCube_apply (t : Fin 1 → unitInterval) :
    constLoopCube (b := b) t = MooreLoopSpace.constOfLength b (unitInterval.toNNReal (t 0)) :=
  (rfl)

/-- The boundary of the constant-loop `1`-cube is `[const₀] - [const₁]`, where `const₀` is the
unit loop, written as a formal combination of points. -/
private theorem zeroEquiv_boundary_ofCube_constLoopCube :
    NormalizedCubicalChain.zeroEquiv (MooreLoopSpace B b) R
        (NormalizedCubicalChain.boundary (MooreLoopSpace B b) R 0
          (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R (constLoopCube (b := b)))) =
      Finsupp.single 1 1 - Finsupp.single (MooreLoopSpace.constOfLength b 1) 1 := by
  simp [NormalizedCubicalChain.boundary_ofCube, SingularCube.face_eq_point, constLoopCube_apply]

/-- **On the loop chains the identity is not a comparison.** For odd `n`, over a ground ring in
which `2 ≠ 0`, the identity `α ⊗ ℓ ↦ α ⊗ ℓ` is not a morphism of DG local systems from
`𝓕 ⊗ L[n]` to `(𝓕 ⊗ L)[n]` for the regular DG local system `𝓕 = C_*(Ω_b B; R)`: the `1`-chain
of the constant loops of durations `t ∈ [0, 1]` has homological degree `1`, where the Koszul
factor is `-1`, and its boundary `[const₀] - [const₁]` is not fixed by `(-1)^n = -1`. -/
theorem not_exists_hom_eq_shiftedTensorEquiv_regular {n : ℤ} (hn : Odd n) (h2 : (2 : R) ≠ 0) :
    ¬ ∃ f : (L.shiftedTensor n).obj
          (DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule) ⟶
        (L.tensor ⋙ DGRightModuleCat.shiftFunctor (-n)).obj
          (DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule),
      ∀ x, DGRightModuleCat.restrictScalarsEquiv L.twist _
          ((L.tensor.obj _).shiftEquiv (-n) (f x)) = L.shiftedTensorEquiv n _ x := by
  intro hf
  have hd := ((L.exists_hom_eq_shiftedTensorEquiv_iff n _).1 hf).1
  let c : SingularCube (MooreLoopSpace B b) 1 := constLoopCube
  let w := NormalizedCubicalChain.boundary (MooreLoopSpace B b) R 0
    (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R c)
  have hw : -w = w := by
    have h := hd (cubicalChainLof (MooreLoopSpace B b) R 1 (NormalizedCubicalChain.ofCube _ R c))
    rw [Int.negOnePow_odd n hn, Units.neg_smul, one_smul] at h
    -- The differential of the regular module is that of the loop chains.
    have h' : -cubicalChainLof (MooreLoopSpace B b) R 0 w =
        cubicalChainLof (MooreLoopSpace B b) R 0 w := by
      simpa only [cubicalChainDifferential_lof_succ] using h
    rw [← map_neg] at h'
    exact DirectSum.of_injective (β := fun k ↦ NormalizedCubicalChain (MooreLoopSpace B b) R k) 0 h'
  -- The unit loop has length `0`, so it is not the constant loop of length `1`.
  have h1 : MooreLoopSpace.constOfLength b 1 ≠ 1 := fun h ↦ by
    simpa using congrArg MooreLoopSpace.length h
  -- At the constant loop of length `1`, `w` has coefficient `-1`.
  have hz := congrArg (fun y ↦ NormalizedCubicalChain.zeroEquiv (MooreLoopSpace B b) R y
    (MooreLoopSpace.constOfLength b 1)) hw
  simp only [map_neg, w, c, zeroEquiv_boundary_ofCube_constLoopCube, Finsupp.coe_neg,
    Pi.neg_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' h1.symm, zero_sub, neg_neg] at hz
  exact h2 (by linear_combination hz)

end TauCeti.RankOneLocalSystem

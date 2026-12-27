/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule

/-!
# Dual submodules of lattices

This file develops the duality theory for full lattices in vector spaces equipped with a
nondegenerate bilinear form over a fraction field.

## Main declarations

* `LinearMap.BilinForm.dualSubmoduleToDual_surjective`: surjectivity of
  `dualSubmoduleToDual` for a full lattice and nondegenerate bilinear form.
* `LinearMap.BilinForm.dualSubmoduleEquivDual`: the canonical linear equivalence
  `B.dualSubmodule N ≃ₗ[R] Module.Dual R N`.
* `LinearMap.BilinForm.dualSubmoduleEquivDual_apply`: evaluation of
  `dualSubmoduleEquivDual` is `B.dualSubmoduleToDual N`.
* `LinearMap.BilinForm.dualSubmodule_dualSubmodule_flip`: double duality for free
  full lattices using `B.flip`.
* `LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule`: double duality for free
  full lattices with `B.flip` on the outside.
* `LinearMap.BilinForm.isFullLattice_dualSubmodule`: the dual of a free full lattice is a full
  lattice.
* `LinearMap.BilinForm.fg_of_le_dualSubmodule`: over a Noetherian ring, a submodule which spans
  the ambient finite-dimensional space and lies in its own dual is finitely generated.

* `LinearMap.BilinForm.dualSubmodule_anti`: dualizing reverses inclusions.
* `LinearMap.BilinForm.dualSubmodule_units_smul`: the dual of `a L` is `a'⁻¹ L^∨` for units `a`
  and `a'` adjoint to each other, for one form or two.
* `LinearMap.BilinForm.dualSubmodule_neg`: the dual for `-B` is the dual for `B`.
* `LinearMap.BilinForm.dualSubmodule_le_of_nsmul_mem`: if `L₀ ⊇ n⁻¹ L`, then the dual of `L₀` for
  `n • B` lies in the dual of `L` for `B`.
* `LinearMap.BilinForm.dualSubmodule_nsmul_eq`: if `L₀ = n⁻¹ L`, then the dual of `L₀` for `n • B`
  is the dual of `L` for `B`.
* `LinearMap.BilinForm.det_toMatrix_smul_mem_span`: Cramer's rule for dual lattices; if the Gram
  matrix of a basis `b` has entries in `R`, then its determinant times any element of the dual of
  `span R b` lies in `span R b`.
-/

public section

open Module Matrix
open scoped Pointwise

namespace LinearMap.BilinForm

universe u

section Cramer

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- Taking dual submodules with respect to a bilinear form reverses inclusions. -/
theorem dualSubmodule_anti (B : LinearMap.BilinForm K V) :
    Antitone (B.dualSubmodule (R := R)) :=
  fun _ _ h _ hx y hy => hx y (h hy)

/-- **Duals of scaled submodules.** Let `a` and `a'` be units of two monoids acting on `V`, such that
`B' v (a • w) = B (a' • v) w`. The dual of `a • N` for `B'` is `a'⁻¹` times the dual of `N` for `B`.
For `B' = B` this says that `a` and `a'` are adjoint to each other. The monoids can differ, as for
left and right multiplication on an algebra. -/
theorem dualSubmodule_units_smul {A A' : Type*} [Monoid A] [DistribMulAction A V]
    [SMulCommClass A R V] [Monoid A'] [DistribMulAction A' V] [SMulCommClass A' R V]
    {B B' : LinearMap.BilinForm K V} {a : Aˣ} {a' : A'ˣ}
    (h : ∀ v w, B' v (a • w) = B (a' • v) w) (N : Submodule R V) :
    B'.dualSubmodule (a • N) = a'⁻¹ • B.dualSubmodule N := by
  have hσ (r : R) : RingHom.id K (algebraMap R K r) ∈ (1 : Submodule R K) :=
    Submodule.mem_one.2 ⟨r, rfl⟩
  rw [← dualSubmodule_eq_bilinFormDualSubmodule _ hσ, ← dualSubmodule_eq_bilinFormDualSubmodule _ hσ,
    Units.smul_def, Submodule.pointwise_smul_def,
    dualSubmodule_map B hσ B' (g := DistribSMul.toLinearMap R V (a' : A')) h N]
  ext v
  rw [Units.smul_def, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_comap,
    DistribSMul.toLinearMap_apply]
  refine ⟨fun hv ↦ ⟨(a' : A') • v, hv, by simp [smul_smul]⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  simpa [smul_smul] using hw

/-- The dual of a submodule for `-B` is its dual for `B`, the submodule `1` of integral scalars
being closed under negation. -/
@[simp]
theorem dualSubmodule_neg (B : LinearMap.BilinForm K V) (N : Submodule R V) :
    (-B).dualSubmodule N = B.dualSubmodule N := by
  ext x
  simp only [mem_dualSubmodule, LinearMap.neg_apply, neg_mem_iff]

/-- If `(n : K) ≠ 0` and `L₀` contains every `u` with `n • u ∈ L`, then the dual of `L₀` for
`n • B` lies in the dual of `L` for `B`. -/
theorem dualSubmodule_le_of_nsmul_mem (B : LinearMap.BilinForm K V) {n : ℕ} (hn : (n : K) ≠ 0)
    {L L₀ : Submodule R V} (hL₀ : ∀ u : V, n • u ∈ L → u ∈ L₀) :
    (n • B).dualSubmodule L₀ ≤ B.dualSubmodule L := by
  intro u hu l hl
  have hl' : n • ((n : K)⁻¹ • l) = l := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_inv_smul₀ hn]
  have h := hu _ (hL₀ _ (hl'.symm ▸ hl))
  rwa [LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul, hl'] at h

/-- If `(n : K) ≠ 0` and `L₀ = {u | n • u ∈ L}`, the dual of `L₀` for `n • B` is that of `L`. -/
theorem dualSubmodule_nsmul_eq (B : LinearMap.BilinForm K V) {n : ℕ} (hn : (n : K) ≠ 0)
    {L L₀ : Submodule R V} (hL₀ : ∀ u : V, u ∈ L₀ ↔ n • u ∈ L) :
    (n • B).dualSubmodule L₀ = B.dualSubmodule L := by
  refine le_antisymm (B.dualSubmodule_le_of_nsmul_mem hn fun u ↦ (hL₀ u).mpr) fun u hu ↦ ?_
  refine (mem_dualSubmodule (n • B)).mpr fun l hl ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul]
  exact (mem_dualSubmodule B).mp hu _ ((hL₀ l).mp hl)

/-- **Cramer's rule for dual lattices.** Let `b` be a basis of `V` over the field `K` such that
every Gram matrix entry `B (b i) (b j)` lies in `R`. Then the Gram determinant
`r = det (B (b i) (b j))` multiplies the dual of the `R`-span of `b` into that span: `r • x` lies in
the `R`-span of `b` whenever every `B x (b j)` lies in `R`. When `B` is nondegenerate, `r ≠ 0`
(`LinearMap.BilinForm.nondegenerate_iff_det_ne_zero`), so the dual lattice lies in
`r⁻¹ • span R (Set.range b)`.

The adjugate argument is adapted from Mathlib's `Algebra.discr_mul_isIntegral_mem_adjoin`, which
treats the trace form of a separable field extension and a power basis; here it is stated for an
arbitrary bilinear form and basis. -/
theorem det_toMatrix_smul_mem_span (B : LinearMap.BilinForm K V)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (hb : ∀ i j, B (b i) (b j) ∈ (1 : Submodule R K)) {x : V}
    (hx : x ∈ B.dualSubmodule (Submodule.span R (Set.range b))) :
    (LinearMap.BilinForm.toMatrix b B).det • x ∈ Submodule.span R (Set.range b) := by
  choose G hG using fun i j => Submodule.mem_one.1 (hb i j)
  choose t ht using fun j => Submodule.mem_one.1 (hx (b j) (Submodule.subset_span ⟨j, rfl⟩))
  have hGmap : LinearMap.BilinForm.toMatrix b B = (algebraMap R K).mapMatrix (Matrix.of G) := by
    ext i j
    simp [hG, LinearMap.BilinForm.toMatrix_apply]
  -- the coordinates `c` of `x` satisfy `c ᵥ* (Gram matrix) = t`
  have hc : b.equivFun x ᵥ* LinearMap.BilinForm.toMatrix b B = fun j => algebraMap R K (t j) := by
    ext j
    rw [ht]
    conv_rhs => rw [← b.sum_repr x]
    simp only [vecMul, dotProduct, LinearMap.BilinForm.toMatrix_apply, Basis.equivFun_apply,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  -- multiplying by the adjugate gives `det • c = t ᵥ* adjugate G`, whose entries lie in `R`
  have hdet : (LinearMap.BilinForm.toMatrix b B).det • b.equivFun x =
      fun j => algebraMap R K ((t ᵥ* (Matrix.of G).adjugate) j) := by
    rw [← vecMul_one (b.equivFun x), ← vecMul_smul, ← mul_adjugate, ← vecMul_vecMul, hc, hGmap,
      ← RingHom.map_adjugate]
    ext j
    simp [vecMul, dotProduct]
  rw [← b.sum_equivFun x, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [smul_smul, ← smul_eq_mul, ← Pi.smul_apply _ (b.equivFun x), hdet, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Cramer

variable {R K V : Type*} [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K] [Module.IsTorsionFree R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- For a nondegenerate bilinear form `B` over the fraction field and a full lattice `N`, Mathlib's
canonical pairing `B.dualSubmoduleToDual N` from the dual lattice to the dual of `N` is
surjective. No lattice basis is needed. -/
theorem dualSubmoduleToDual_surjective
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] :
    Function.Surjective (B.dualSubmoduleToDual N) := by
  -- A linear form on the lattice extends to the fraction field, where nondegeneracy represents it
  -- by an ambient vector; that vector lies in the dual lattice and maps to the form.
  have := Module.Finite.of_isFullLattice (A := K) N
  have := N.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R)
    (Submodule.IsFullLattice.span_eq_top (A := K))
  intro f
  let fK : Module.Dual K V :=
    IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) N.subtype (Algebra.linearMap R K) K f
  have hfK (n : N) : fK n = algebraMap R K (f n) :=
    IsLocalizedModule.map_apply (nonZeroDivisors R) N.subtype (Algebra.linearMap R K) f n
  let x := (B.toDual hB).symm fK
  have hx : x ∈ B.dualSubmodule N := by
    intro y hy
    rw [LinearMap.BilinForm.apply_toDual_symm_apply]
    exact Submodule.mem_one.mpr ⟨f ⟨y, hy⟩, (hfK ⟨y, hy⟩).symm⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  ext n
  apply FaithfulSMul.algebraMap_injective R K
  rw [LinearMap.BilinForm.dualSubmoduleToDual_apply_apply,
    LinearMap.BilinForm.dualSubmodulePairing_spec]
  exact (B.apply_toDual_symm_apply fK n).trans (hfK n)

/-- The dual submodule of a full lattice is canonically isomorphic to its `R`-linear dual
whenever the ambient bilinear form is nondegenerate. -/
noncomputable def dualSubmoduleEquivDual
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [hN : N.IsFullLattice K] :
    B.dualSubmodule N ≃ₗ[R] Module.Dual R N :=
  LinearEquiv.ofBijective (B.dualSubmoduleToDual N)
    ⟨B.dualSubmoduleToDual_injective hB N hN.span_eq_top,
      LinearMap.BilinForm.dualSubmoduleToDual_surjective B hB N⟩

/-- The underlying linear map of `dualSubmoduleEquivDual` is `B.dualSubmoduleToDual N`. -/
@[simp]
theorem dualSubmoduleEquivDual_apply
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] (x : B.dualSubmodule N) :
    LinearMap.BilinForm.dualSubmoduleEquivDual B hB N x = B.dualSubmoduleToDual N x :=
  LinearEquiv.ofBijective_apply (B.dualSubmoduleToDual N) x

omit [IsDomain R] [Module.IsTorsionFree R K] [IsFractionRing R K] in
/-- Dualizing by `B.flip` and then by `B` recovers the original free full lattice. -/
theorem dualSubmodule_dualSubmodule_flip
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] [Module.Free R N] :
    B.dualSubmodule (B.flip.dualSubmodule N) = N := by
  have := Submodule.IsLattice.finite K N
  let b := Module.Free.chooseBasis R N
  let b_ext := b.extendOfIsFullLattice K
  calc
    B.dualSubmodule (B.flip.dualSubmodule N) =
        B.dualSubmodule (B.flip.dualSubmodule (Submodule.span R (Set.range b_ext))) :=
      congrArg (fun S => B.dualSubmodule (B.flip.dualSubmodule S))
        (b.span_range_extendOfIsFullLattice (K := K)).symm
    _ = Submodule.span R (Set.range b_ext) :=
      B.dualSubmodule_dualSubmodule_flip_of_basis hB b_ext
    _ = N := b.span_range_extendOfIsFullLattice (K := K)

omit [IsDomain R] [Module.IsTorsionFree R K] [IsFractionRing R K] in
/-- Dualizing by `B` and then by `B.flip` recovers the original free full lattice. -/
theorem dualSubmodule_flip_dualSubmodule
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] [Module.Free R N] :
    B.flip.dualSubmodule (B.dualSubmodule N) = N := by
  have h := LinearMap.BilinForm.dualSubmodule_dualSubmodule_flip B.flip hB.flip N
  have hflip : B.flip.flip = B := by ext; rfl
  rwa [hflip] at h

omit [IsDomain R] [Module.IsTorsionFree R K] in
/-- The dual submodule of a free full lattice for a nondegenerate bilinear form is a full lattice:
it is the span of the dual basis of a lattice basis. -/
theorem isFullLattice_dualSubmodule
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] [Module.Free R N] :
    (B.dualSubmodule N).IsFullLattice K := by
  classical
  have := Submodule.IsLattice.finite K N
  let b := (Module.Free.chooseBasis R N).extendOfIsFullLattice K
  rw [← (Module.Free.chooseBasis R N).span_range_extendOfIsFullLattice (K := K),
    B.dualSubmodule_span_of_basis hB b]
  exact Submodule.isFullLattice_span (Set.finite_range _) (B.dualBasis hB b).span_eq

section FG

variable {A K M : Type*} [CommRing A] [Field K] [AddCommGroup M] [Algebra A K] [Module A M]
  [Module K M] [IsScalarTower A K M] [FiniteDimensional K M]

/-- Over a Noetherian ring `A`, a submodule `N` which spans a finite-dimensional `K`-vector space
`M` and lies in its own dual for a nondegenerate bilinear form `B` is finitely generated: it lies
in the `A`-span of the dual basis of a basis of `M` chosen inside `N`. -/
theorem fg_of_le_dualSubmodule [IsNoetherianRing A]
    {B : LinearMap.BilinForm K M}
    (hB : B.Nondegenerate) {N : Submodule A M} (hspan : Submodule.span K (N : Set M) = ⊤)
    (hN : N ≤ B.dualSubmodule N) : N.FG := by
  classical
  obtain ⟨s, hsN, hs, hli⟩ := exists_linearIndependent K (N : Set M)
  have : Finite s := hli.finite_of_isNoetherian
  let b : Module.Basis s K M := .mk hli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    hs, hspan])
  -- `N` lies in the dual of the `A`-span of `b`, which is the `A`-span of the dual basis.
  have hle : N ≤ B.dualSubmodule (Submodule.span A (Set.range b)) := fun m hm z hz ↦
    hN hm z (Submodule.span_le.2 (by simpa [b] using hsN) hz)
  rw [LinearMap.BilinForm.dualSubmodule_span_of_basis B hB b] at hle
  exact (Submodule.fg_span (Set.finite_range _)).of_le hle

end FG

end LinearMap.BilinForm

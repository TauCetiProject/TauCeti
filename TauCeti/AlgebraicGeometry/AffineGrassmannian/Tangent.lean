/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Deformation
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.RingTheory.Polynomial.Nilpotent

/-!
# Tangent matrices of subfunctors of the lattice functor

Let `F` be a subfunctor of the lattice functor of `GL_n` over a commutative ring `R`. The
first-order deformations of a lattice `Λ` are the lattices `(1 + εN) Λ` over the dual numbers, for
matrices `N` over Laurent series (`TauCeti.AffineGrassmannian.exists_latticeDeformation_eq`). This
file defines two sets of matrices `N`:

* the *tangent matrices* of `F` at `Λ`, for which `(1 + εN) Λ` lies in `F`;
* the *tangent matrices of curves* in `F` through `Λ`, for `Λ` over `R`, for which `(1 + εN) Λ` is
  the value at `ε` of a morphism from the affine line over `R` to `F` with value `Λ` at `0`.

The second set is contained in the first one, and it depends only on the points of `F` on reduced
algebras if `R` is reduced. Both facts are used to compare a subfunctor given by equations with one
given by conditions on fields.

## Main definitions

* `TauCeti.AffineGrassmannian.tangentMatrices F Λ`: the matrices `N` with `(1 + εN) Λ` in `F`.
* `TauCeti.AffineGrassmannian.curveTangentMatrices F Λ`: the matrices `N` such that `(1 + εN) Λ` is
  the value at `ε` of a curve in `F` through `Λ`.

## Main results

* `TauCeti.AffineGrassmannian.curveTangentMatrices_subset`: tangent matrices of curves in `F` are
  tangent matrices of `F`.
* `TauCeti.AffineGrassmannian.curveTangentMatrices_congr`: on a reduced base, the tangent matrices
  of curves depend only on the points on reduced algebras.
* `TauCeti.AffineGrassmannian.conj_mem_span_curveTangentMatrices_smul`: compatibility with
  translations that preserve `F`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §§4.1–4.2, where tangent spaces of affine Schubert
  varieties are compared with the tangent vectors of formal curves.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.CommAlgCat TauCeti.ProjectiveLattice
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### Tangent matrices of a subfunctor -/

/-- The matrices `N` for which the first-order deformation `(1 + εN) Λ` lies in `F`. -/
def tangentMatrices (F : Subfunctor (latticeFunctor R n)) {A : CommAlgCat.{u} R}
    (Λ : (latticeFunctor R n).obj A) : Set (Matrix (Fin n) (Fin n) A⸨X⸩) :=
  {N | latticeDeformation Λ N ∈ F.obj (dualNumber A)}

/-- Membership in the set of tangent matrices. -/
@[simp]
theorem mem_tangentMatrices {F : Subfunctor (latticeFunctor R n)} {A : CommAlgCat.{u} R}
    {Λ : (latticeFunctor R n).obj A} {N : Matrix (Fin n) (Fin n) A⸨X⸩} :
    N ∈ tangentMatrices F Λ ↔ latticeDeformation Λ N ∈ F.obj (dualNumber A) :=
  Iff.rfl

/-- The set of tangent matrices is monotone in the subfunctor. -/
theorem tangentMatrices_mono {F G : Subfunctor (latticeFunctor R n)} (h : F ≤ G)
    {A : CommAlgCat.{u} R} (Λ : (latticeFunctor R n).obj A) :
    tangentMatrices F Λ ⊆ tangentMatrices G Λ :=
  fun _ hN ↦ mem_tangentMatrices.mpr (h _ (mem_tangentMatrices.mp hN))

/-- A subfunctor with a tangent matrix at `Λ` contains `Λ`. -/
theorem mem_of_mem_tangentMatrices {F : Subfunctor (latticeFunctor R n)} {A : CommAlgCat.{u} R}
    {Λ : (latticeFunctor R n).obj A} {N : Matrix (Fin n) (Fin n) A⸨X⸩}
    (hN : N ∈ tangentMatrices F Λ) : Λ ∈ F.obj A := by
  rw [← latticeMap_latticeDeformation (Λ := Λ) (N := N)]
  exact F.map (dualNumberFst A) (mem_tangentMatrices.mp hN)

/-- Base change along `φ` maps the tangent matrices of `F` at `Λ` to those at the base change of
`Λ`. -/
theorem map_mem_tangentMatrices {F : Subfunctor (latticeFunctor R n)} {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) {Λ : (latticeFunctor R n).obj A} {N : Matrix (Fin n) (Fin n) A⸨X⸩}
    (hN : N ∈ tangentMatrices F Λ) : N.map (HahnSeries.mapRingHom φ.hom.toRingHom) ∈
      tangentMatrices F (latticeMap n φ Λ) := by
  rw [mem_tangentMatrices, ← latticeMap_dualNumberMap_latticeDeformation]
  exact F.map (dualNumberMap φ) (mem_tangentMatrices.mp hN)

/-- If translation by the image of `g` over the dual numbers preserves membership in `F`, then
conjugation by `g` identifies the tangent matrices of `F` at `Λ` with those at `g Λ`. -/
theorem conj_mem_tangentMatrices_smul_iff {F : Subfunctor (latticeFunctor R n)}
    {A : CommAlgCat.{u} R} {g : GL (Fin n) A⸨X⸩}
    (hF : ∀ Λ' : (latticeFunctor R n).obj (dualNumber A),
      GeneralLinearGroup.map (HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom) g • Λ' ∈
        F.obj (dualNumber A) ↔ Λ' ∈ F.obj (dualNumber A))
    {Λ : (latticeFunctor R n).obj A} {N : Matrix (Fin n) (Fin n) A⸨X⸩} :
    g.val * N * (g⁻¹ : GL (Fin n) A⸨X⸩).val ∈ tangentMatrices F (g • Λ) ↔
      N ∈ tangentMatrices F Λ := by
  rw [mem_tangentMatrices, latticeDeformation_smul, hF, mem_tangentMatrices]

/-! ### Tangent vectors of curves -/

/-- The matrices `N` for which `(1 + εN) Λ` is the value at `ε` of a curve in `F` through `Λ`. -/
def curveTangentMatrices (F : Subfunctor (latticeFunctor R n))
    (Λ : (latticeFunctor R n).obj (.of R R)) : Set (Matrix (Fin n) (Fin n) R⸨X⸩) :=
  {N | ∃ c : forget (CommAlgCat.{u} R) ⟶ latticeFunctor R n,
    (∀ (A : CommAlgCat.{u} R) (a : A), c.app A a ∈ F.obj A) ∧ c.app (.of R R) (0 : R) = Λ ∧
      c.app (dualNumber (.of R R)) (dualNumberEps _) = latticeDeformation Λ N}

/-- Membership in the set of tangent matrices of curves. -/
theorem mem_curveTangentMatrices {F : Subfunctor (latticeFunctor R n)}
    {Λ : (latticeFunctor R n).obj (.of R R)} {N : Matrix (Fin n) (Fin n) R⸨X⸩} :
    N ∈ curveTangentMatrices F Λ ↔ ∃ c : forget (CommAlgCat.{u} R) ⟶ latticeFunctor R n,
      (∀ (A : CommAlgCat.{u} R) (a : A), c.app A a ∈ F.obj A) ∧ c.app (.of R R) (0 : R) = Λ ∧
        c.app (dualNumber (.of R R)) (dualNumberEps _) = latticeDeformation Λ N :=
  Iff.rfl

/-- Tangent matrices of curves in `F` are tangent matrices of `F`. -/
theorem curveTangentMatrices_subset (F : Subfunctor (latticeFunctor R n))
    (Λ : (latticeFunctor R n).obj (.of R R)) : curveTangentMatrices F Λ ⊆ tangentMatrices F Λ :=
  fun _ ⟨_, hc, _, hN⟩ ↦ mem_tangentMatrices.mpr (hN ▸ hc _ _)

/-- The set of tangent matrices of curves is monotone in the subfunctor. -/
theorem curveTangentMatrices_mono {F G : Subfunctor (latticeFunctor R n)} (h : F ≤ G)
    (Λ : (latticeFunctor R n).obj (.of R R)) :
    curveTangentMatrices F Λ ⊆ curveTangentMatrices G Λ :=
  fun _ ⟨c, hc, h0, hN⟩ ↦ ⟨c, fun A a ↦ h _ (hc A a), h0, hN⟩

/-- On a reduced base, subfunctors with the same points on reduced algebras have the same tangent
matrices of curves through `Λ`. -/
theorem curveTangentMatrices_congr [IsReduced R] {F G : Subfunctor (latticeFunctor R n)}
    (h : ∀ (A : CommAlgCat.{u} R) [IsReduced A], F.obj A = G.obj A)
    (Λ : (latticeFunctor R n).obj (.of R R)) :
    curveTangentMatrices F Λ = curveTangentMatrices G Λ := by
  have : IsReduced (CommAlgCat.of R (Polynomial R)) := inferInstanceAs (IsReduced (Polynomial R))
  ext N
  refine exists_congr fun c ↦ and_congr_left' ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · exact app_mem_of_app_X_mem (h (.of R (Polynomial R)) ▸ hc _ _)
  · exact app_mem_of_app_X_mem ((h (.of R (Polynomial R))).symm ▸ hc _ _)

/-- A matrix which maps `Λ` to itself is the tangent matrix of the constant curve. -/
theorem mem_curveTangentMatrices_of_forall_mulVec_mem {F : Subfunctor (latticeFunctor R n)}
    {Λ : (latticeFunctor R n).obj (.of R R)} (hΛ : Λ ∈ F.obj _)
    {N : Matrix (Fin n) (Fin n) R⸨X⸩} (hN : ∀ v ∈ Λ, N *ᵥ v ∈ Λ) :
    N ∈ curveTangentMatrices F Λ := by
  refine ⟨constantCurve Λ, fun A _ ↦ ?_, ?_, ?_⟩
  · rw [constantCurve_app]
    exact F.map (CommAlgCat.ofHom (Algebra.ofId R A)) hΛ
  · have h : CommAlgCat.ofHom (Algebra.ofId R (CommAlgCat.of R R)) = 𝟙 (CommAlgCat.of R R) :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    rw [constantCurve_app, h]
    exact (latticeFunctor R n).map_id_apply _ Λ
  · have h : latticeDeformation Λ N = latticeDeformation Λ 0 :=
      latticeDeformation_eq_latticeDeformation_iff.mpr (by simpa using hN)
    rw [h, latticeDeformation_zero, constantCurve_app, latticeFunctor_map_apply]
    exact congrArg (latticeMap n · _) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- If translation by `g ∈ GLₙ(R⸨X⸩)` preserves `F`, then conjugation by `g` carries the tangent
matrices of curves in `F` through `Λ` to those of curves in `F` through `g Λ`. -/
theorem conj_mem_curveTangentMatrices_smul {F : Subfunctor (latticeFunctor R n)}
    {g : GL (Fin n) R⸨X⸩} (hF : ∀ (A : CommAlgCat.{u} R), ∀ Λ ∈ F.obj A,
      GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g • Λ ∈ F.obj A)
    {Λ : (latticeFunctor R n).obj (.of R R)} {N : Matrix (Fin n) (Fin n) R⸨X⸩}
    (hN : N ∈ curveTangentMatrices F Λ) :
    g.val * N * (g⁻¹ : GL (Fin n) R⸨X⸩).val ∈ curveTangentMatrices F (g • Λ) := by
  obtain ⟨c, hc, h0, hε⟩ := hN
  have happ (A : CommAlgCat.{u} R) (a : A) : (c ≫ latticeTranslation g).app A a =
      GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g • c.app A a := by
    rw [NatTrans.comp_app_apply, latticeTranslation_app]
  refine ⟨c ≫ latticeTranslation g, fun A a ↦ happ A a ▸ hF A _ (hc A a), ?_, ?_⟩
  · have hg : GeneralLinearGroup.map (HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R R)) g = g := by
      ext i j l
      simp
    rw [happ, h0]
    exact congrArg (· • Λ) hg
  · rw [happ, hε, latticeDeformation_smul, dualNumberInl_hom_toRingHom_eq_algebraMap]

/-- If translation by `g ∈ GLₙ(R⸨X⸩)` preserves `F`, then conjugation by `g` carries the span of the
tangent matrices of curves in `F` through `Λ` to the span for `g Λ`. -/
theorem conj_mem_span_curveTangentMatrices_smul {F : Subfunctor (latticeFunctor R n)}
    {g : GL (Fin n) R⸨X⸩} (hF : ∀ (A : CommAlgCat.{u} R), ∀ Λ ∈ F.obj A,
      GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g • Λ ∈ F.obj A)
    {Λ : (latticeFunctor R n).obj (.of R R)} {N : Matrix (Fin n) (Fin n) R⸨X⸩}
    (hN : N ∈ Submodule.span R (curveTangentMatrices F Λ)) :
    g.val * N * (g⁻¹ : GL (Fin n) R⸨X⸩).val ∈
      Submodule.span R (curveTangentMatrices F (g • Λ)) := by
  induction hN using Submodule.span_induction with
  | mem N hN => exact Submodule.subset_span (conj_mem_curveTangentMatrices_smul hF hN)
  | zero => simp
  | add N N' _ _ hN hN' => rw [mul_add, add_mul]; exact add_mem hN hN'
  | smul a N _ hN =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ a hN

end TauCeti.AffineGrassmannian

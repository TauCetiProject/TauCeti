/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Deformation
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Schubert.MinorBound
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Schubert.RootCurve
import TauCeti.Algebra.Order.BigOperators.Majorization.SubsetSum
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.Polynomial.Nilpotent

/-!
# Tangent vectors of curves in Schubert varieties of `GL_n`

Let `k` be a field, `μ : Fin n → ℤ`, and `Λ ⊆ k⸨X⸩ⁿ` a lattice in the bounded piece `Gr_{≤μ}` of
the lattice functor. The first-order deformations of `Λ` are the lattices `(1 + εN) Λ` over the dual
numbers, for matrices `N` over `k⸨X⸩`
(`TauCeti.AffineGrassmannian.exists_latticeDeformation_eq`). This file compares two sets of
matrices `N`:

* the *tangent matrices* of a subfunctor `F`, for which `(1 + εN) Λ` lies in `F`;
* the *tangent matrices of curves* in `F`, for which `(1 + εN) Λ` is the value at `ε` of a morphism
  from the affine line over `k` to `F` with value `Λ` at `0`.

The main theorem says that the tangent matrices of curves in `Gr_{≤μ}` through `Λ` span the space of
all tangent matrices at `Λ` of the subfunctor defined by the bound on minors
(`TauCeti.AffineGrassmannian.minorBoundedLatticeSubfunctor`). Consequently the tangent space at `Λ`
of any subfunctor which lies in the bound on minors, and has the same points as `Gr_{≤μ}` on reduced
test rings, is spanned by tangent vectors of curves, and it is the tangent space given by the bound
on minors. The field `k` is arbitrary; it may be finite, and its characteristic plays no role.

## The proof

The bound on minors gives linear conditions on `N`, one for each minor. By translation with the
positive loop group one may assume that `Λ = diag(X^λ) k⟦X⟧ⁿ` with `λ` monotone and majorized by
`μ`. Up to a matrix that preserves `Λ`, `N` is a finite sum of matrices with monomial entries
`c X^(-s)`. For `s ≤ 0` these are tangent vectors of curves in the orbit of the positive loop group.
Let `s > 0`.

* A monomial `X^(-s)` can only occur in the entry `(i, j)` with `i ≠ j` if `λ` stays majorized by
  `μ` after the amount `s` is moved from `λⱼ` to `λᵢ`. In this case `X^(-s) Eᵢⱼ` is the tangent
  vector of a root curve.
* For the diagonal entries, suppose that `λⱼ ≤ λᵢ` and that both `X^(-s) Eᵢⱼ` and `X^(-s) Eⱼᵢ` are
  tangent vectors of root curves. Conjugating the first one by the constant matrix `1 + Eⱼᵢ` gives
  `X^(-s) (Eᵢⱼ + Eⱼⱼ - Eᵢᵢ - Eⱼᵢ)`, so `X^(-s) (Eⱼⱼ - Eᵢᵢ)` lies in the span. The minors impose that
  the sum of the coefficients over certain subsets of the indices vanishes, and an exchange argument
  for subset sums (`TauCeti.sum_eq_zero_of_forall_lt_sum`) then writes the diagonal part as a
  combination of these matrices for adjacent indices.

## Main definitions

* `TauCeti.AffineGrassmannian.tangentMatrices F Λ`: the matrices `N` with `(1 + εN) Λ` in `F`.
* `TauCeti.AffineGrassmannian.curveTangentMatrices F Λ`: the matrices `N` such that `(1 + εN) Λ` is
  the value at `ε` of a curve in `F` through `Λ`.

## Main results

* `TauCeti.AffineGrassmannian.latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff`: the linear
  conditions on `N` given by the bound on minors.
* `TauCeti.AffineGrassmannian.span_curveTangentMatrices_schubertLatticeSubfunctor`: the tangent
  matrices of curves in `Gr_{≤μ}` span the tangent matrices of the bound on minors.
* `TauCeti.AffineGrassmannian.span_curveTangentMatrices_of_le`: the consequence for subfunctors
  between the two.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §§4.1–4.3, in particular Theorems 4.1.6, 4.2.3 and
  4.3.2 and Proposition 4.2.10. They treat more general groups and use formal curves; the argument
  for the diagonal part given here is specific to `GL_n`.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.ProjectiveLattice Finset
open TauCeti.LaurentSeries (lattice unitX)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {μ lam : Fin n → ℤ}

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

section MinorBound

variable {A : CommAlgCat.{u} R} {Λ : (latticeFunctor R n).obj A} {N : Matrix (Fin n) (Fin n) A⸨X⸩}

/-- **First-order deformations inside the bound on minors.** Let `Λ` satisfy the bound on minors
given by `μ`. Then `(1 + εN) Λ` satisfies it exactly when `N` satisfies one linear condition for
each minor of vectors `v₁, …, vᵣ` of `Λ`: the sum of the minors in which one vector `vₐ` is replaced
by `N vₐ` has the same bound on its order as the minor itself. -/
theorem latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff
    (hΛ : Λ ∈ (minorBoundedLatticeSubfunctor R n μ).obj A) :
    latticeDeformation Λ N ∈ (minorBoundedLatticeSubfunctor R n μ).obj _ ↔
      ∀ (r : ℕ) (m : ℤ), (∀ s : Finset (Fin n), #s = r → m ≤ ∑ i ∈ s, μ i) →
        ∀ (f : Fin r → Fin n) (v : Fin r → Fin n → A⸨X⸩), (∀ a, v a ∈ Λ) →
          ∑ a, ((of fun a b ↦ v a (f b)).updateRow a fun b ↦ (N *ᵥ v a) (f b)).det ∈
            lattice A A m := by
  have hΛ' := mem_minorBoundedLatticeSubfunctor.mp hΛ
  refine ⟨fun h r m hm f v hv ↦ ?_, fun h ↦ mem_minorBoundedLatticeSubfunctor.mpr
    ⟨fun r m hm f v hv ↦ ?_, ?_⟩⟩
  · have := (mem_minorBoundedLatticeSubfunctor.mp h).1 r m hm f _ fun a ↦
      dualSeries_mem_latticeDeformation (N := N) (hv a)
    exact (dualSeries_mem_lattice_iff.mp
      ((det_dualSeries (of fun a b ↦ v a (f b)) fun a b ↦ (N *ᵥ v a) (f b)) ▸ this)).2
  · refine det_mem_lattice_of_mem_span (fun w hw ↦ ?_) fun a ↦
      toSubmodule_latticeDeformation (Λ := Λ) (N := N) ▸ mem_toSubmodule.mpr (hv a)
    choose v hv hvw using hw
    obtain rfl : _ = w := funext hvw
    exact (det_dualSeries (of fun a b ↦ v a (f b)) fun a b ↦ (N *ᵥ v a) (f b)) ▸
      dualSeries_mem_lattice_iff.mpr ⟨hΛ'.1 r m hm f v hv, h r m hm f v hv⟩
  · -- The case of all `n` coordinates shows that the trace of `N` is a power series.
    have htr : detSpan Λ ≤ (Submodule.span A⟦X⟧ {HahnSeries.single (∑ i, μ i) (1 : A)}).comap
        (LinearMap.mulLeft A⟦X⟧ N.trace) := by
      refine detSpan_le.mpr fun v hv ↦ ?_
      have := h n _ (fun s hs ↦ by rw [(card_eq_iff_eq_univ s).mp (by simpa)]) id v hv
      rw [LaurentSeries.mem_lattice_iff_mem_span_singleton] at this
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      exact (sum_det_updateRow_mulVec (of v) N).subst this
    have h0 : -N.trace ∈ lattice A A 0 := by
      have h1 := LaurentSeries.mem_lattice_iff_mem_span_singleton.mpr (htr hΛ'.2)
      have h2 := LaurentSeries.mul_mem_lattice h1
        (LaurentSeries.single_mem_lattice (R := A) (le_refl (-∑ i, μ i)) (1 : A))
      simpa [mul_assoc] using h2
    have h1 : dualSeries (1 : A⸨X⸩) (-N.trace) ∈ lattice (dualNumber A) _ 0 :=
      dualSeries_mem_lattice_iff.mpr
        ⟨by simpa using LaurentSeries.single_mem_lattice (R := A) (le_refl 0) (1 : A), h0⟩
    obtain ⟨p, hp⟩ := LaurentSeries.mem_lattice_zero_iff.mp h1
    rw [latticeDeformation_def, mem_detSpan_smul, ← oneAddLoop_neg,
      GeneralLinearGroup.val_det_apply, det_oneAddLoop, trace_neg]
    have h2 : HahnSeries.single (∑ i, μ i) 1 ∈ detSpan (latticeMap n (toDualNumber A) Λ) :=
      (mem_minorBoundedLatticeSubfunctor.mp
        ((minorBoundedLatticeSubfunctor R n μ).map (toDualNumber A) hΛ)).2
    have h3 := Submodule.smul_mem _ p h2
    rw [Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap, hp] at h3
    simpa using h3

/-- **The tangent matrices of the minor bound form a submodule**: every linear combination of them
is again one. -/
theorem span_tangentMatrices_minorBoundedLatticeSubfunctor
    (hΛ : Λ ∈ (minorBoundedLatticeSubfunctor R n μ).obj A) :
    (Submodule.span A (tangentMatrices (minorBoundedLatticeSubfunctor R n μ) Λ) : Set _) =
      tangentMatrices (minorBoundedLatticeSubfunctor R n μ) Λ := by
  refine Set.Subset.antisymm (fun N hN ↦ ?_) Submodule.subset_span
  induction hN using Submodule.span_induction with
  | mem _ hN => exact hN
  | zero =>
    refine (latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff hΛ).mpr
      fun r m _ f v _ ↦ ?_
    rw [sum_eq_zero fun a _ ↦ det_eq_zero_of_row_eq_zero a fun b ↦ by simp]
    exact zero_mem _
  | add N N' _ _ hN hN' =>
    rw [mem_tangentMatrices, latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff hΛ]
      at hN hN' ⊢
    intro r m hm f v hv
    convert add_mem (hN r m hm f v hv) (hN' r m hm f v hv) using 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← det_updateRow_add]
    simp [add_mulVec, Pi.add_def]
  | smul c N _ hN =>
    rw [mem_tangentMatrices, latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff hΛ] at hN ⊢
    intro r m hm f v hv
    convert Submodule.smul_mem _ c (hN r m hm f v hv) using 1
    rw [smul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← HahnSeries.C_mul_eq_smul, ← det_updateRow_smul]
    congr 2
    ext1 b
    simp [smul_mulVec]

end MinorBound

/-! ### Tangent vectors of curves -/

section Curves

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

/-- A curve lies in `F` as soon as its value at the coordinate of the affine line does. -/
theorem curve_app_mem_of_X_mem {F : Subfunctor (latticeFunctor R n)}
    {c : forget (CommAlgCat.{u} R) ⟶ latticeFunctor R n}
    (hc : c.app (.of R (Polynomial R)) (Polynomial.X : Polynomial R) ∈ F.obj _)
    (A : CommAlgCat.{u} R) (a : A) : c.app A a ∈ F.obj A := by
  let φ : CommAlgCat.of R (Polynomial R) ⟶ A := CommAlgCat.ofHom (Polynomial.aeval a)
  have h := NatTrans.naturality_apply c φ (Polynomial.X : Polynomial R)
  have hX : (forget (CommAlgCat.{u} R)).map φ (Polynomial.X : Polynomial R) = a :=
    Polynomial.aeval_X a
  rw [hX] at h
  exact h ▸ F.map φ hc

/-- On a reduced base, subfunctors with the same points on reduced algebras contain the same
curves. -/
theorem curveTangentMatrices_congr [IsReduced R] {F G : Subfunctor (latticeFunctor R n)}
    (h : ∀ (A : CommAlgCat.{u} R) [IsReduced A], F.obj A = G.obj A)
    (Λ : (latticeFunctor R n).obj (.of R R)) :
    curveTangentMatrices F Λ = curveTangentMatrices G Λ := by
  have : IsReduced (CommAlgCat.of R (Polynomial R)) := inferInstanceAs (IsReduced (Polynomial R))
  ext N
  refine exists_congr fun c ↦ and_congr_left' ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · exact curve_app_mem_of_X_mem (h (.of R (Polynomial R)) ▸ hc _ _)
  · exact curve_app_mem_of_X_mem ((h (.of R (Polynomial R))).symm ▸ hc _ _)

/-- The constant curve in the lattice functor with value `Λ`. -/
noncomputable def constantCurve (Λ : (latticeFunctor R n).obj (.of R R)) :
    forget (CommAlgCat.{u} R) ⟶ latticeFunctor R n where
  app A := ↾fun _ ↦ latticeMap n (CommAlgCat.ofHom (Algebra.ofId R A)) Λ
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro _
    refine Eq.trans ?_ (latticeMap_comp n (CommAlgCat.ofHom (Algebra.ofId R A)) f Λ)
    exact congrArg (latticeMap n · Λ) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- The value of the constant curve on `A`-points is the base change of `Λ` to `A`. -/
@[simp]
theorem constantCurve_app (Λ : (latticeFunctor R n).obj (.of R R)) (A : CommAlgCat.{u} R) (a : A) :
    dsimp% (constantCurve Λ).app A a = latticeMap n (CommAlgCat.ofHom (Algebra.ofId R A)) Λ := (rfl)

/-- A matrix which maps `Λ` to itself is the tangent matrix of the constant curve. -/
theorem mem_curveTangentMatrices_of_forall_mulVec_mem {F : Subfunctor (latticeFunctor R n)}
    {Λ : (latticeFunctor R n).obj (.of R R)} (hΛ : Λ ∈ F.obj _)
    {N : Matrix (Fin n) (Fin n) R⸨X⸩} (hN : ∀ v ∈ Λ, N *ᵥ v ∈ Λ) :
    N ∈ curveTangentMatrices F Λ := by
  refine ⟨constantCurve Λ, fun A _ ↦ F.map (CommAlgCat.ofHom (Algebra.ofId R A)) hΛ, ?_, ?_⟩
  · have h : CommAlgCat.ofHom (Algebra.ofId R (CommAlgCat.of R R)) = 𝟙 (CommAlgCat.of R R) :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    exact (congrArg (latticeMap n · Λ) h).trans (latticeMap_id n Λ)
  · have h : latticeDeformation Λ N = latticeDeformation Λ 0 :=
      latticeDeformation_eq_latticeDeformation_iff.mpr (by simpa using hN)
    rw [h, latticeDeformation_zero, constantCurve_app]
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
  · rw [happ, hε, latticeDeformation_smul, toDualNumber_hom_toRingHom_eq_algebraMap]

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

/-- Conjugation by `g ∈ GLₙ(R⟦X⟧)` carries the span of the tangent matrices of curves in `Gr_{≤μ}`
through `Λ` to the span for `g Λ`. -/
theorem conj_mem_span_curveTangentMatrices_schubertLatticeSubfunctor (g : GL (Fin n) R⟦X⟧)
    {Λ : (latticeFunctor R n).obj (.of R R)} {N : Matrix (Fin n) (Fin n) R⸨X⸩}
    (hN : N ∈ Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ) Λ)) :
    (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g).val * N *
      ((GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g)⁻¹ : GL (Fin n) R⸨X⸩).val ∈
        Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
          (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g • Λ)) := by
  refine conj_mem_span_curveTangentMatrices_smul (fun A Λ hΛ ↦ ?_) hN
  rwa [LaurentSeries.map_mapRingHom_map_algebraMap, map_smul_mem_schubertLatticeSubfunctor_iff]

end Curves

/-! ### The lattices of diagonal cocharacters -/

section Diagonal

variable {A : CommAlgCat.{u} R} {N : Matrix (Fin n) (Fin n) A⸨X⸩}

/-- The lattice `diag(X^λ) A⟦X⟧ⁿ` as a point of the lattice functor. -/
private noncomputable abbrev diagPoint (A : CommAlgCat.{u} R) (lam : Fin n → ℤ) :
    (latticeFunctor R n).obj A :=
  diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧))

/-- A necessary condition for the deformation `(1 + εN) diag(X^λ) A⟦X⟧ⁿ` to satisfy the bound on
minors: choose the vectors `X^(λ j) eⱼ` for `j` in the image of `e` and the coordinates `f`. -/
private theorem sum_prod_mul_mem_lattice
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor R n μ) (diagPoint A lam))
    (hlam : Majorizes lam μ) {r : ℕ} {m : ℤ}
    (hm : ∀ s : Finset (Fin n), #s = r → m ≤ ∑ i ∈ s, μ i) {e f : Fin r → Fin n} {d : Fin r → A⸨X⸩}
    (hd : ∀ a b, (if f b = e a then HahnSeries.single (lam (e a)) 1 else 0) =
      if a = b then d a else 0) :
    ∑ a, (∏ b ∈ univ.erase a, d b) *
      (HahnSeries.single (lam (e a)) 1 * N (f a) (e a)) ∈ lattice A A m := by
  have h := (latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff
    (diagonal_mem_minorBoundedLatticeSubfunctor hlam)).mp hN r m hm f _
      fun a ↦ single_mem_diagonal_X lam (e a)
  have hP : (of fun a b ↦ (Pi.single (e a) (HahnSeries.single (lam (e a)) (1 : A)) :
      Fin n → A⸨X⸩) (f b)) = Matrix.diagonal d := by
    ext1 a b
    simpa [Matrix.diagonal_apply, Pi.single_apply] using hd a b
  have hsum := Matrix.sum_det_updateRow_eq_trace_adjugate_mul (Matrix.diagonal d)
    (of fun a b ↦ (N *ᵥ Pi.single (e a) (HahnSeries.single (lam (e a)) (1 : A))) (f b))
  rw [hP] at h
  convert h using 1
  refine Eq.trans ?_ hsum.symm
  simp [adjugate_diagonal, trace, mulVec_single, mul_comm]

/-- The condition on an entry `N i j` off the diagonal, for a subset that contains `j` and not `i`.
-/
private theorem mul_single_mem_lattice_of_ne
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor R n μ) (diagPoint A lam))
    (hlam : Majorizes lam μ) {i j : Fin n} {s : Finset (Fin n)} (hj : j ∈ s) (hi : i ∉ s) {m : ℤ}
    (hm : ∀ t : Finset (Fin n), #t = #s → m ≤ ∑ l ∈ t, μ l) :
    N i j * HahnSeries.single (∑ l ∈ s, lam l) 1 ∈ lattice A A m := by
  classical
  let e := s.equivFin.symm
  let a₀ := e.symm ⟨j, hj⟩
  have ha₀ : (e a₀ : Fin n) = j := by simp [a₀]
  have hne (b) : (e b : Fin n) ≠ i := fun h ↦ hi (h ▸ (e b).property)
  have key := sum_prod_mul_mem_lattice hN hlam hm (e := fun a ↦ (e a : Fin n))
    (f := fun b ↦ if b = a₀ then i else e b)
    (d := fun a ↦ if a = a₀ then 0 else HahnSeries.single (lam (e a)) 1) fun a b ↦ by
      by_cases hb : b = a₀
      · rcases eq_or_ne a a₀ with ha | ha <;> simp [hb, ha, (hne _).symm]
      · by_cases hab : a = b <;> simp [hb, hab, eq_comm]
  rw [sum_eq_single a₀ (fun a _ ha ↦ by
    rw [prod_eq_zero (mem_erase.mpr ⟨ha.symm, mem_univ _⟩) (by simp), zero_mul]) (by simp)] at key
  have hprod : ∏ b ∈ univ.erase a₀, (if b = a₀ then (0 : A⸨X⸩) else
      HahnSeries.single (lam (e b)) 1) = HahnSeries.single (∑ b ∈ univ.erase a₀, lam (e b)) 1 := by
    rw [prod_congr rfl fun b hb ↦ ite_eq_right (ne_of_mem_erase hb), HahnSeries.prod_single,
      prod_const_one]
  have hsum : ∑ b ∈ univ.erase a₀, lam (e b) + lam j = ∑ l ∈ s, lam l := by
    rw [← ha₀, sum_erase_add _ _ (mem_univ a₀), Equiv.sum_comp e fun i ↦ lam i, sum_coe_sort s lam]
  rw [hprod, ← mul_assoc, HahnSeries.single_mul_single, ha₀, hsum, mul_one] at key
  simpa [mul_comm] using key

/-- The condition on the diagonal entries of `N`, for each subset. -/
private theorem sum_mul_single_mem_lattice
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor R n μ) (diagPoint A lam))
    (hlam : Majorizes lam μ) {s : Finset (Fin n)} {m : ℤ}
    (hm : ∀ t : Finset (Fin n), #t = #s → m ≤ ∑ l ∈ t, μ l) :
    (∑ l ∈ s, N l l) * HahnSeries.single (∑ l ∈ s, lam l) 1 ∈ lattice A A m := by
  classical
  let e := s.equivFin.symm
  have key := sum_prod_mul_mem_lattice hN hlam hm (e := fun a ↦ (e a : Fin n))
    (f := fun a ↦ (e a : Fin n)) (d := fun a ↦ HahnSeries.single (lam (e a)) 1) fun a b ↦ by
      simp [eq_comm]
  simp only [← mul_assoc, HahnSeries.prod_single, prod_const_one,
    HahnSeries.single_mul_single, mul_one, sum_erase_add _ _ (mem_univ _)] at key
  rw [Equiv.sum_comp e fun i ↦ lam i, sum_coe_sort s lam, ← mul_sum,
    Equiv.sum_comp e fun i ↦ N i i, sum_coe_sort s fun i ↦ N i i, mul_comm] at key
  exact key

/-- If the bound of the two previous lemmas holds for `x`, a nonzero coefficient of `x` at `-l`
gives a subset sum of `μ`. -/
private theorem exists_sum_le_of_coeff_ne_zero {x : A⸨X⸩} {s : Finset (Fin n)} {l : ℤ}
    (h : ∀ m : ℤ, (∀ t : Finset (Fin n), #t = #s → m ≤ ∑ l ∈ t, μ l) →
      x * HahnSeries.single (∑ l ∈ s, lam l) 1 ∈ lattice A A m) (hx : x.coeff (-l) ≠ 0) :
    ∃ t : Finset (Fin n), #t = #s ∧ ∑ i ∈ t, μ i ≤ ∑ i ∈ s, lam i - l := by
  obtain ⟨t, ht, hle⟩ := exists_min_image (powersetCard #s univ) (fun t ↦ ∑ i ∈ t, μ i) ⟨s, by simp⟩
  refine ⟨t, by simpa using ht, le_of_not_gt fun hlt ↦ hx ?_⟩
  have := LaurentSeries.mem_lattice_iff.mp (h _ fun t' ht' ↦ hle t' (by simpa using ht')) _ hlt
  rw [sub_eq_neg_add, HahnSeries.coeff_mul_single_add, mul_one] at this
  exact this

end Diagonal

/-! ### Curves through the points of diagonal cocharacters over a field -/

section Field

variable {k : Type u} [Field k] {i j : Fin n}

/-- The span of the tangent matrices of curves in `Gr_{≤μ}` through `diag(X^λ) k⟦X⟧ⁿ`. -/
private noncomputable abbrev curveSpan (μ lam : Fin n → ℤ) :
    Submodule k (Matrix (Fin n) (Fin n) k⸨X⸩) :=
  Submodule.span k (curveTangentMatrices (schubertLatticeSubfunctor k n μ)
    (diagPoint (.of k k) lam))

/-- The lattice `diag(X^λ) A⟦X⟧ⁿ` lies in `Gr_{≤μ}` if `λ` is majorized by `μ`. -/
private theorem diagPoint_mem (hlam : Majorizes lam μ) (A : CommAlgCat.{u} R) :
    diagPoint A lam ∈ (schubertLatticeSubfunctor R n μ).obj A :=
  minorBoundedLatticeSubfunctor_le _ (diagonal_mem_minorBoundedLatticeSubfunctor hlam)

/-- A matrix which preserves `diag(X^λ) k⟦X⟧ⁿ` is a tangent matrix of a curve. -/
private theorem mem_curveSpan_of_forall_mem_lattice (hlam : Majorizes lam μ)
    {N : Matrix (Fin n) (Fin n) k⸨X⸩} (hN : ∀ i j, N i j ∈ lattice k k (lam i - lam j)) :
    N ∈ curveSpan (k := k) μ lam := by
  refine Submodule.subset_span (mem_curveTangentMatrices_of_forall_mulVec_mem
    (diagPoint_mem hlam _) fun v hv ↦ ?_)
  rw [mem_diagonal_X_iff] at hv ⊢
  intro i
  simp only [mulVec, dotProduct]
  exact sum_mem fun j _ ↦ by simpa using LaurentSeries.mul_mem_lattice (hN i j) (hv j)

/-- The value of the root curve through a diagonal lattice, as a translate of that lattice. -/
private theorem latticeRootCurve_diagonal_app (hij : i ≠ j) (m : ℤ) (A : CommAlgCat.{u} R) (a : A) :
    (latticeRootCurve (GeneralLinearGroup.diagonal fun l ↦ (unitX : R⸨X⸩ˣ) ^ lam l) hij m).app A a =
      transvectionUnit hij (HahnSeries.single (lam i - lam j - m) a) • diagPoint A lam := by
  rw [latticeRootCurve_app_apply, map_diagGL, diagPoint, ← diagGL_smul_standard, smul_smul,
    transvectionUnit_mul_diagGL]
  simp only [map_zpow, LaurentSeries.map_mapRingHom_unitX,
    LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX, ← _root_.zpow_neg,
    LaurentSeries.val_unitX_zpow, HahnSeries.single_mul_single, one_mul, mul_one]
  rw [show -lam i + (lam i - lam j - m) + lam j = -m by ring]

/-- **The root directions.** `X^(-s) Eᵢⱼ` is a tangent matrix of a curve if `λ` stays majorized by
`μ` when the amount `s` is moved from `λⱼ` to `λᵢ`. -/
private theorem single_mem_curveSpan (hlam : Majorizes lam μ) (hij : i ≠ j) {s : ℤ}
    (hs : s ≤ 0 ∨ Majorizes (robinHood lam j i s) μ) :
    Matrix.single i j (HahnSeries.single (-s) 1) ∈ curveSpan (k := k) μ lam := by
  rcases le_or_gt (s + lam i - lam j) 0 with hm | hm
  · refine mem_curveSpan_of_forall_mem_lattice hlam fun i' j' ↦ ?_
    by_cases h : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h
      simpa using LaurentSeries.single_mem_lattice (R := k) (by omega) (1 : k)
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
      exact zero_mem _
  · obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le hm.le
    have hms : lam i - lam j - (m : ℤ) = -s := by omega
    refine Submodule.subset_span ⟨latticeRootCurve
      (GeneralLinearGroup.diagonal fun l ↦ (unitX : k⸨X⸩ˣ) ^ lam l) hij m, fun A a ↦ ?_, ?_, ?_⟩
    · rcases le_or_gt s 0 with hs0 | hs0
      · -- The transvection lies in the positive loop group.
        obtain ⟨p, hp⟩ := LaurentSeries.mem_lattice_zero_iff.mp
          (LaurentSeries.single_mem_lattice (R := A) (neg_nonneg.mpr hs0) a)
        rw [latticeRootCurve_diagonal_app, hms, ← hp, ← _root_.LaurentSeries.coe_algebraMap,
          ← map_transvectionUnit, map_smul_mem_schubertLatticeSubfunctor_iff]
        exact diagPoint_mem hlam A
      · have hr : robinHood lam i j (m : ℤ) = robinHood lam j i s ∘ Equiv.swap i j := by
          rw [← hm']
          ext l
          rcases eq_or_ne l i with rfl | hli
          · simp only [robinHood_apply_left _ hij, Function.comp_apply, Equiv.swap_apply_left,
              robinHood_apply_left _ hij.symm]
            omega
          · rcases eq_or_ne l j with rfl | hlj
            · simp only [robinHood_apply_right _ hij, Function.comp_apply, Equiv.swap_apply_right,
                robinHood_apply_right _ hij.symm]
              omega
            · simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne]
        have := latticeRootCurve_app_mem_schubertLatticeSubfunctor (R := k) (lam := lam) (μ := μ) 1
          hij (m := m) (by omega)
          (by rw [hr, majorizes_comp_perm_left_iff]; exact hs.resolve_left hs0.not_ge) a
        simpa using this
    · rw [latticeRootCurve_diagonal_app, map_zero, transvectionUnit_zero, one_smul]
    · rw [latticeRootCurve_diagonal_app, hms, latticeDeformation_def, diagPoint,
        latticeMap_diagonal]
      congr 1
      ext1
      ext i' j' : 1
      rw [coe_transvectionUnit_eq_one_add_single, oneAddLoop_apply, dualSeries_eq_add_single_mul]
      rcases eq_or_ne i' j' with rfl | h'
      · have h : ¬(i = i' ∧ j = i') := fun h ↦ hij (h.1.trans h.2.symm)
        simp [h]
      · by_cases h : i = i' ∧ j = j' <;> simp [h, h']

/-- **The diagonal directions.** Conjugating `x Eᵢⱼ` by the constant matrix `1 + Eⱼᵢ`, which
preserves the lattice if `λⱼ ≤ λᵢ`, gives `x Eᵢⱼ + x (Eⱼⱼ - Eᵢᵢ) - x Eⱼᵢ`. So if both `x Eᵢⱼ` and
`x Eⱼᵢ` lie in the span, then `x (Eⱼⱼ - Eᵢᵢ)` does. -/
private theorem single_sub_single_mem_curveSpan (hij : i ≠ j) (hle : lam j ≤ lam i) {x : k⸨X⸩}
    (hx : Matrix.single i j x ∈ curveSpan (k := k) μ lam)
    (hx' : Matrix.single j i x ∈ curveSpan (k := k) μ lam) :
    Matrix.single j j x - Matrix.single i i x ∈ curveSpan (k := k) μ lam := by
  let g : GL (Fin n) k⟦X⟧ := transvectionUnit hij.symm 1
  let g' := GeneralLinearGroup.map (algebraMap k⟦X⟧ k⸨X⸩) g
  have hg' : g' = transvectionUnit hij.symm 1 := by
    simp [g', g]
  have hg'' : g'⁻¹ = transvectionUnit hij.symm (-1) := by
    rw [hg', transvectionUnit_inv]
  have hmem (c : k) {v : Fin n → k⸨X⸩} (hv : v ∈ diagPoint (R := k) (.of k k) lam) :
      (transvectionUnit hij.symm (HahnSeries.C c)).val *ᵥ v ∈
        diagPoint (R := k) (.of k k) lam := by
    rw [mem_diagonal_X_iff] at hv ⊢
    intro l
    rw [transvectionUnit_mulVec]
    rcases eq_or_ne l j with rfl | hl
    · rw [Function.update_self]
      have := LaurentSeries.mul_mem_lattice
        (LaurentSeries.single_mem_lattice (R := k) (le_refl 0) c)
        (LaurentSeries.lattice_antitone hle (hv i))
      rw [zero_add] at this
      exact add_mem (hv l) this
    · rw [Function.update_of_ne hl]
      exact hv l
  have hfix : g' • diagPoint (R := k) (.of k k) lam = diagPoint (.of k k) lam := by
    ext v
    rw [mem_GL_smul, hg'']
    refine ⟨fun h ↦ ?_, fun h ↦ by simpa using hmem (-1) h⟩
    have := hmem 1 h
    rwa [map_one, ← hg', ← hg'', mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mulVec] at this
  have key := conj_mem_span_curveTangentMatrices_schubertLatticeSubfunctor g hx
  rw [hfix] at key
  have hmat : Matrix.single j j x - Matrix.single i i x =
      g'.val * Matrix.single i j x * g'⁻¹.val - Matrix.single i j x + Matrix.single j i x := by
    rw [hg'', hg']
    simp only [coe_transvectionUnit_eq_one_add_single, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_same]
    simp only [mul_neg, mul_one, ← Matrix.single_neg]
    abel
  rw [hmat]
  exact add_mem (sub_mem key hx) hx'

/-- A decomposition of a vector `c` into differences of adjacent coordinate vectors gives one of the
diagonal matrix with the entries `X^l c`. -/
private theorem diagonal_single_eq_sum {l : ℤ} {c : Fin (n + 1) → k} {d : Fin n → k}
    (hc : c = ∑ r, (Pi.single r.castSucc (d r) - Pi.single r.succ (d r))) :
    Matrix.diagonal (fun i ↦ HahnSeries.single l (c i)) = ∑ r, d r •
      (Matrix.single r.castSucc r.castSucc (HahnSeries.single l (1 : k)) -
        Matrix.single r.succ r.succ (HahnSeries.single l 1)) := by
  let L : (Fin (n + 1) → k) →ₗ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k⸨X⸩ :=
    Matrix.diagonalLinearMap (Fin (n + 1)) k k⸨X⸩ ∘ₗ
      (HahnSeries.single.linearMap (R := k) l).compLeft (Fin (n + 1))
  have hL (i : Fin (n + 1)) (x : k) :
      L (Pi.single i x) = x • Matrix.single i i (HahnSeries.single l 1) := by
    have h : (fun j ↦ HahnSeries.single l ((Pi.single i x : Fin (n + 1) → k) j)) =
        Pi.single i (HahnSeries.single l x) := by
      ext1 j
      rcases eq_or_ne j i with rfl | hl <;> simp [*]
    refine (congrArg Matrix.diagonal h).trans ?_
    rw [Matrix.diagonal_single, Matrix.smul_single, ← hahnSeries_single_smul, smul_eq_mul, mul_one]
  refine (congrArg L hc).trans ?_
  simp only [map_sum, map_sub, hL, smul_sub]

/-- A diagonal matrix with entries `X^(-s) c` lies in the span of the tangent matrices of curves if
the sum of `c` vanishes on every subset for which the bound on minors requires it. -/
private theorem diagonal_mem_curveSpan (hlam : Majorizes lam μ) (hmono : Monotone lam) {s : ℤ}
    (hs : 0 < s) {c : Fin n → k}
    (hc : ∀ t : Finset (Fin n), (∀ t' : Finset (Fin n), #t' = #t →
      ∑ l ∈ t, lam l - s < ∑ l ∈ t', μ l) → ∑ l ∈ t, c l = 0) :
    Matrix.diagonal (fun l ↦ HahnSeries.single (-s) (c l)) ∈ curveSpan (k := k) μ lam := by
  obtain _ | n := n
  · rw [Subsingleton.elim (Matrix.diagonal _) 0]
    exact zero_mem _
  -- Adjacent transpositions for which the prefix sum of `c` is not zero give admissible directions.
  have key (r : Fin n) : prefixSum (r + 1) c • (Matrix.single r.castSucc r.castSucc
      (HahnSeries.single (-s) (1 : k)) - Matrix.single r.succ r.succ (HahnSeries.single (-s) 1)) ∈
        curveSpan (k := k) μ lam := by
    have hne : r.succ ≠ r.castSucc := Fin.castSucc_lt_succ.ne'
    have hle : lam r.castSucc ≤ lam r.succ := hmono Fin.castSucc_lt_succ.le
    by_cases h0 : prefixSum (r + 1) c = 0
    · simp [h0]
    have hrh : Majorizes (robinHood lam r.castSucc r.succ s) μ := by
      refine hlam.robinHood_of_forall_exists_sum_le hs.le fun t hj hi ↦ ?_
      by_contra! ht
      refine h0 (prefixSum_def (r + 1) c ▸ sum_eq_zero_of_forall_lt_sum hc (i := r.succ)
        (j := r.castSucc) (fun l hl ↦ hmono ?_) (fun l hl ↦ hmono ?_) hj hi ht)
      · simpa [Fin.le_def] using hl
      · simpa [Fin.le_def, Nat.lt_succ_iff] using hl
    refine Submodule.smul_mem _ _ (single_sub_single_mem_curveSpan hne hle ?_ ?_)
    · exact single_mem_curveSpan hlam hne (.inr hrh)
    · refine single_mem_curveSpan hlam hne.symm (.inr (Majorizes.trans ?_ hrh))
      have := majorizes_robinHood_right (x := robinHood lam r.succ r.castSucc s) (i := r.castSucc)
        (j := r.succ) (δ := s + s) (by omega) (by
          rw [robinHood_apply_left _ hne, robinHood_apply_right _ hne]; omega)
      convert this using 1
      simp only [robinHood_def, Pi.single_add]
      abel
  -- Summation by parts.
  have hsum : ∑ l, c l = 0 := by
    refine hc univ fun t ht ↦ ?_
    rw [(card_eq_iff_eq_univ t).mp (by simpa using ht), hlam.sum]
    omega
  have hdecomp : c = ∑ r : Fin n, (Pi.single r.castSucc (prefixSum (r + 1) c) -
      Pi.single r.succ (prefixSum (r + 1) c)) := by
    refine eq_of_sum_eq_of_forall_prefixSum_eq ?_ fun m ↦ ?_
    · simp [hsum, sum_comm (s := univ (α := Fin (n + 1)))]
    · rw [prefixSum_sum_single_castSucc_sub_single_succ]
      simp [Fin.val_inj, filter_eq']
  rw [diagonal_single_eq_sum hdecomp]
  exact sum_mem fun r _ ↦ key r

/-- The case of the lattice `diag(X^λ) k⟦X⟧ⁿ` with `λ` monotone. -/
private theorem mem_curveSpan (hlam : Majorizes lam μ) (hmono : Monotone lam)
    {N : Matrix (Fin n) (Fin n) k⸨X⸩}
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor k n μ) (diagPoint (.of k k) lam)) :
    N ∈ curveSpan (k := k) μ lam := by
  -- Remove a part of large order, and split the rest into monomials.
  obtain ⟨a, ha⟩ := LaurentSeries.exists_forall_mem_lattice k fun p : Fin n × Fin n ↦ N p.1 p.2
  obtain ⟨b, hb⟩ := Finite.bddAbove_range fun p : Fin n × Fin n ↦ lam p.1 - lam p.2
  have hhigh : N - ∑ l ∈ Ico a b, N.map (fun x ↦ HahnSeries.single l (x.coeff l)) ∈
      curveSpan (k := k) μ lam :=
    mem_curveSpan_of_forall_mem_lattice hlam fun i j ↦ by
      have := LaurentSeries.sub_sum_single_mem_lattice (ha (i, j)) b
      rw [Matrix.sub_apply, Matrix.sum_apply]
      exact LaurentSeries.lattice_antitone (hb ⟨(i, j), rfl⟩) this
  rw [← sub_add_cancel N (∑ l ∈ Ico a b, N.map (fun x ↦ HahnSeries.single l (x.coeff l)))]
  refine add_mem hhigh (sum_mem fun l _ ↦ ?_)
  obtain ⟨s, rfl⟩ : ∃ s, l = -s := ⟨-l, by simp⟩
  -- Split the coefficient matrix into its diagonal and its entries off the diagonal.
  have hsplit : N.map (fun x ↦ HahnSeries.single (-s) (x.coeff (-s))) =
      Matrix.diagonal (fun i ↦ HahnSeries.single (-s) ((N i i).coeff (-s))) +
        ∑ i, ∑ j, if i = j then 0 else
          Matrix.single i j (HahnSeries.single (-s) ((N i j).coeff (-s))) := by
    ext i' j' : 2
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply]
    rw [sum_eq_single i' (fun i _ hi ↦ sum_eq_zero fun j _ ↦ by split_ifs <;> simp [hi]) (by simp),
      sum_eq_single j' (fun j _ hj ↦ by split_ifs <;> simp [hj]) (by simp)]
    split_ifs with h
    · simp [h]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hsplit]
  refine add_mem ?_ (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_)
  · rcases le_or_gt s 0 with hs | hs
    · refine mem_curveSpan_of_forall_mem_lattice hlam fun i j ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · simpa using LaurentSeries.single_mem_lattice (R := k) (by omega) _
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact zero_mem _
    · refine diagonal_mem_curveSpan hlam hmono hs fun t ht ↦ ?_
      by_contra hne
      obtain ⟨t', ht', hle⟩ := exists_sum_le_of_coeff_ne_zero (A := .of k k) (l := s)
        (fun m hm ↦ sum_mul_single_mem_lattice hN hlam hm) (by rwa [HahnSeries.coeff_sum])
      exact (ht t' ht').not_ge hle
  · split_ifs with hij
    · exact zero_mem _
    by_cases h0 : (N i j).coeff (-s) = 0
    · simp [h0]
    have hdir := single_mem_curveSpan (k := k) hlam hij (s := s) <|
      (le_or_gt s 0).imp_right fun hs ↦
        hlam.robinHood_of_forall_exists_sum_le hs.le fun t hj hi ↦
          exists_sum_le_of_coeff_ne_zero (A := .of k k)
            (fun m hm ↦ mul_single_mem_lattice_of_ne hN hlam hj hi hm) h0
    simpa only [Matrix.smul_single, ← hahnSeries_single_smul, smul_eq_mul, mul_one] using
      Submodule.smul_mem _ ((N i j).coeff (-s)) hdir

/-- **Curves in `Gr_{≤μ}` span the tangent space given by the bound on minors.** Let `Λ` be a point
of `Gr_{≤μ}` over a field `k`. The matrices `N` for which `(1 + εN) Λ` satisfies the bound on minors
are exactly the linear combinations of tangent matrices of curves in `Gr_{≤μ}` through `Λ`. -/
theorem span_curveTangentMatrices_schubertLatticeSubfunctor
    {Λ : (latticeFunctor k n).obj (.of k k)}
    (hΛ : Λ ∈ (schubertLatticeSubfunctor k n μ).obj (.of k k)) :
    (Submodule.span k (curveTangentMatrices (schubertLatticeSubfunctor k n μ) Λ) : Set _) =
      tangentMatrices (minorBoundedLatticeSubfunctor k n μ) Λ := by
  have hΛ' :=
    mem_minorBoundedLatticeSubfunctor_iff_mem_schubertLatticeSubfunctor_of_isReduced.mpr hΛ
  apply Set.Subset.antisymm
  · rw [← span_tangentMatrices_minorBoundedLatticeSubfunctor hΛ', SetLike.coe_subset_coe,
      curveTangentMatrices_congr (G := minorBoundedLatticeSubfunctor k n μ) fun A _ ↦
        Set.ext fun _ ↦
          mem_minorBoundedLatticeSubfunctor_iff_mem_schubertLatticeSubfunctor_of_isReduced.symm]
    exact Submodule.span_mono (curveTangentMatrices_subset _ Λ)
  · -- Translate `Λ` to a diagonal lattice with monotone exponents.
    obtain ⟨ν, hν⟩ := exists_mem_schubertCellLatticeSubfunctor Λ
    have hνμ := (mem_schubertLatticeSubfunctor_iff_majorizes hν).mp hΛ
    rw [← schubertCellLatticeSubfunctor_comp_perm (Tuple.sort ν),
      mem_schubertCellLatticeSubfunctor_iff_exists_smul_diagonal] at hν
    obtain ⟨g, rfl⟩ := hν
    intro N hN
    let g' := GeneralLinearGroup.map (algebraMap k⟦X⟧ k⸨X⸩) g
    have hN' : N = g'.val * (g'⁻¹.val * N * g'.val) * g'⁻¹.val := by
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    rw [hN', mem_tangentMatrices, latticeDeformation_smul,
      LaurentSeries.map_mapRingHom_map_algebraMap,
      map_smul_mem_minorBoundedLatticeSubfunctor_iff] at hN
    rw [hN']
    exact conj_mem_span_curveTangentMatrices_schubertLatticeSubfunctor g <|
      mem_curveSpan (majorizes_comp_perm_left_iff _ |>.mpr hνμ) (Tuple.monotone_sort ν) hN

/-- **The curve-spanning theorem for subfunctors.** Let `F` be a subfunctor of the lattice functor
over a field `k` which lies in the bound on minors given by `μ` and has the same points as `Gr_{≤μ}`
on reduced algebras. At every `k`-point `Λ` of `F`, the tangent matrices of curves in `F` through
`Λ` span the same space as all tangent matrices of `F`, and this space consists of the tangent
matrices of the bound on minors. -/
theorem span_curveTangentMatrices_of_le {F : Subfunctor (latticeFunctor k n)}
    (hF : F ≤ minorBoundedLatticeSubfunctor k n μ)
    (hred : ∀ (A : CommAlgCat.{u} k) [IsReduced A],
      F.obj A = (schubertLatticeSubfunctor k n μ).obj A)
    {Λ : (latticeFunctor k n).obj (.of k k)} (hΛ : Λ ∈ F.obj (.of k k)) :
    Submodule.span k (curveTangentMatrices F Λ) = Submodule.span k (tangentMatrices F Λ) ∧
      (Submodule.span k (tangentMatrices F Λ) : Set _) =
        tangentMatrices (minorBoundedLatticeSubfunctor k n μ) Λ := by
  have hΛ' : Λ ∈ (minorBoundedLatticeSubfunctor k n μ).obj (.of k k) := hF _ hΛ
  have h := span_curveTangentMatrices_schubertLatticeSubfunctor
    (mem_minorBoundedLatticeSubfunctor_iff_mem_schubertLatticeSubfunctor_of_isReduced.mp hΛ')
  rw [← curveTangentMatrices_congr hred] at h
  have hle : Submodule.span k (curveTangentMatrices F Λ) ≤ Submodule.span k (tangentMatrices F Λ) :=
    Submodule.span_mono (curveTangentMatrices_subset F Λ)
  have hge : Submodule.span k (tangentMatrices F Λ) ≤ Submodule.span k (curveTangentMatrices F Λ) :=
    Submodule.span_le.mpr fun N hN ↦ h.symm ▸ hF _ hN
  have heq := le_antisymm hle hge
  exact ⟨heq, heq ▸ h⟩

end Field

end TauCeti.AffineGrassmannian

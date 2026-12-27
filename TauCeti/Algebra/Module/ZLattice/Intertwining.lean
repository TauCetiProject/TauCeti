/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Complex
import TauCeti.LinearAlgebra.Trace.RestrictScalars

/-!
# Intertwining analytic and integral representations of complex tori

In complex coordinates given by a basis `e`, the columns of the period matrix are the
coordinates of an integral basis `b` of the lattice. The equation `κ P = P' ρ` says exactly
that the complex map with matrix `κ` induces the lattice map with matrix `ρ`. This works
between different tori and requires no polarization. For endomorphisms the integral trace
is twice the real part of the analytic trace.

The normalized block convention follows Masser and Zannier, *Abelian varieties isogenous
to no Jacobian*, §4, equation (21) and Lemma 4.1.
-/

public section

open Module Matrix

namespace Submodule

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
  {K : Type*} [CommRing K] [Module K E] [Module K F]
  {ι ι' κ κ' : Type*} [Fintype ι'] [Fintype κ] [Finite κ']
  [DecidableEq κ]

private theorem col_toMatrix_mul_periodMatrix (v : ι → E) (e : Basis κ K E)
    (d : Basis κ' K F) (f : E →ₗ[K] F) (j : ι) :
    (LinearMap.toMatrix e d f * e.toMatrix v).col j = d.repr (f (v j)) := by
  have hv : (e.toMatrix v).col j = e.repr (v j) := e.toMatrix_transpose_apply v j
  rw [Matrix.col_mul_eq_mulVec_col, hv, LinearMap.toMatrix_mulVec_repr]

/-- Columnwise period test. The column of the integral matrix gives the coordinates
of the image of the corresponding source generator in the target lattice basis. -/
theorem mul_periodMatrix_eq_iff (M : Submodule ℤ F) (v : ι → E)
    (c : Basis ι' ℤ M) (e : Basis κ K E) (d : Basis κ' K F)
    (f : E →ₗ[K] F) (ρ : Matrix ι' ι ℤ) :
    LinearMap.toMatrix e d f * e.toMatrix v =
      d.toMatrix (M.subtype ∘ c) * ρ.map (Int.castRingHom K) ↔
      ∀ j, f (v j) = (c.equivFun.symm (ρ.col j) : F) := by
  have left (i : κ') (j : ι) :
      (LinearMap.toMatrix e d f * e.toMatrix v) i j = d.repr (f (v j)) i :=
    congrFun (col_toMatrix_mul_periodMatrix v e d f j) i
  have right (i : κ') (j : ι) :
      (d.toMatrix (M.subtype ∘ c) * ρ.map (Int.castRingHom K)) i j =
        d.repr (c.equivFun.symm (ρ.col j) : F) i := by
    simp [Matrix.mul_apply, Basis.toMatrix_apply, Basis.equivFun_symm_apply,
      map_zsmul, mul_comm, zsmul_eq_mul]
  constructor
  · intro h j
    apply d.repr.injective
    ext i
    exact (left i j).symm.trans ((congrArg (fun A => A i j) h).trans (right i j))
  · intro h
    ext i j
    rw [left, right, h]

/-- The period equation characterizes agreement of a linear map with an integral map on
the source subgroup. Neither subgroup has to be discrete or span its ambient space. -/
theorem toMatrix_mul_periodMatrix_eq_iff [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    (b : Basis ι ℤ L) (c : Basis ι' ℤ M) (e : Basis κ K E) (d : Basis κ' K F)
    (f : E →ₗ[K] F) (u : L →ₗ[ℤ] M) :
    LinearMap.toMatrix e d f * e.toMatrix (L.subtype ∘ b) =
      d.toMatrix (M.subtype ∘ c) * (LinearMap.toMatrix b c u).map (Int.castRingHom K) ↔
      ∀ x : L, f x = (u x : F) := by
  simp only [M.mul_periodMatrix_eq_iff (L.subtype ∘ b) c e d, Function.comp_apply, subtype_apply]
  have col (j : ι) : (LinearMap.toMatrix b c u).col j = c.equivFun (u (b j)) :=
    LinearMap.toMatrix_transpose_apply b c u j
  simp only [col, LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    have hu : (f.restrictScalars ℤ).comp L.subtype = M.subtype.comp u := b.ext h
    exact fun x => DFunLike.congr_fun hu x
  · exact fun h j => h (b j)

/-- A linear map carries the source subgroup into the target exactly when its matrix
satisfies the period equation for a unique integral matrix. -/
theorem mapsTo_iff_existsUnique_mul_periodMatrix_eq
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    (b : Basis ι ℤ L) (c : Basis ι' ℤ M) (e : Basis κ K E) (d : Basis κ' K F)
    (f : E →ₗ[K] F) :
    Set.MapsTo f L M ↔ ∃! ρ : Matrix ι' ι ℤ,
      LinearMap.toMatrix e d f * e.toMatrix (L.subtype ∘ b) =
        d.toMatrix (M.subtype ∘ c) * ρ.map (Int.castRingHom K) := by
  simp only [M.mul_periodMatrix_eq_iff (L.subtype ∘ b) c e d, Function.comp_apply, subtype_apply]
  constructor
  · intro h
    have hmap : ∀ x ∈ L, (f.restrictScalars ℤ) x ∈ M := fun _ hx => h hx
    let u : L →ₗ[ℤ] M := (f.restrictScalars ℤ).restrict hmap
    have hu (x : L) : (u x : F) = f x :=
      (LinearMap.coe_restrict_apply hmap x).trans (LinearMap.restrictScalars_apply ℤ f x)
    refine ⟨c.toMatrix (u ∘ b), ?_, ?_⟩
    · intro j
      have hc : (c.toMatrix (u ∘ b)).col j = c.equivFun (u (b j)) :=
        c.toMatrix_transpose_apply (u ∘ b) j
      rw [hc, LinearEquiv.symm_apply_apply, hu]
    · intro ρ hρ
      ext i j
      have he : c.equivFun.symm (ρ.col j) = u (b j) :=
        Subtype.ext ((hρ j).symm.trans (hu (b j)).symm)
      exact congrFun (c.equivFun.symm_apply_eq.mp he) i
  · rintro ⟨ρ, hρ, _⟩
    have hle : L ≤ M.comap (f.restrictScalars ℤ) := by
      rw [← Submodule.comap_subtype_eq_top, Submodule.eq_top_iff_forall_basis_mem b]
      intro j
      rw [mem_comap, mem_comap, LinearMap.restrictScalars_apply, coe_subtype, hρ]
      exact (c.equivFun.symm (ρ.col j)).property
    exact fun _ hx => hle hx

/-- If the source subgroup spans, an integral matrix can correspond to at most one
analytic map. In particular this applies to full period lattices. -/
theorem eq_of_mul_periodMatrix_eq (L : Submodule ℤ E) (b : Basis ι ℤ L)
    (e : Basis κ K E) (d : Basis κ' K F) (hL : span K (L : Set E) = ⊤)
    {f g : E →ₗ[K] F} (h : LinearMap.toMatrix e d f * e.toMatrix (L.subtype ∘ b) =
      LinearMap.toMatrix e d g * e.toMatrix (L.subtype ∘ b)) : f = g := by
  apply LinearMap.ext_on hL
  have hfg : (f.restrictScalars ℤ).comp L.subtype = (g.restrictScalars ℤ).comp L.subtype := by
    apply b.ext
    intro j
    apply d.repr.injective
    ext i
    have hc := congrArg (fun A => Matrix.col A j) h
    rw [col_toMatrix_mul_periodMatrix, col_toMatrix_mul_periodMatrix] at hc
    exact congrFun hc i
  exact fun x hx => DFunLike.congr_fun hfg ⟨x, hx⟩

end Submodule

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- For a full lattice in a complex vector space, the trace of the integral matrix is
twice the real part of the trace of the analytic matrix. -/
theorem trace_toMatrix_eq_two_mul_re_of_periodMatrix (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) (e : Basis κ ℂ E)
    (f : E →ₗ[ℂ] E) (u : L →ₗ[ℤ] L)
    (h : LinearMap.toMatrix e e f * e.toMatrix (L.subtype ∘ b) =
      e.toMatrix (L.subtype ∘ b) * (LinearMap.toMatrix b b u).map (Int.castRingHom ℂ)) :
    ((LinearMap.toMatrix b b u).trace : ℝ) = 2 * (LinearMap.toMatrix e e f).trace.re := by
  have hf := (L.toMatrix_mul_periodMatrix_eq_iff L b b e e f u).mp h
  have := Module.Finite.of_basis e
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [← LinearMap.trace_eq_matrix_trace ℂ e, ← Algebra.trace_complex_apply,
    ← LinearMap.trace_restrictScalars, LinearMap.trace_eq_matrix_trace ℝ (b.ofZLatticeBasis ℝ L)]
  refine (AddMonoidHom.map_trace (Int.castRingHom ℝ) (LinearMap.toMatrix b b u)).trans ?_
  apply congrArg Matrix.trace
  ext i j
  simp [LinearMap.toMatrix_apply, hf]

end Submodule

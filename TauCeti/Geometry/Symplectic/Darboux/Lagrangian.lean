/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.LinearAlgebra.Dual.Basis

/-!
# Darboux coordinates adapted to a Lagrangian splitting

Let `(V, ω)` be a finite-dimensional symplectic vector space and `V = L ⊕ W` a splitting into a
Lagrangian subspace `L` and an isotropic complement `W`. For a basis `b` of `L` there are Darboux
coordinates `e : V ≃ ℂ^ι`, a linear symplectomorphism onto `ℂ^ι` with the form `Im ⟪·, ·⟫`, in
which `e (x + w)` has real parts the coordinates of `x` in `b` and imaginary parts the pairings
`ω(b j, w)` (`TauCeti.SymplecticForm.exists_isSymplectomorphism_apply_add_eq`). So `L` becomes
`ℝ^ι` and `W` becomes `i ℝ^ι`.

The proof checks that these coordinates are injective on `L × W` and carry `ω` to `Im ⟪·, ·⟫`,
and extends them to `V` by Witt's extension theorem
(`TauCeti.SymplecticForm.exists_isSymplectomorphism_extend_of_injective`).

## Main results

* `TauCeti.SymplecticForm.exists_isSymplectomorphism_apply_add_eq`: Darboux coordinates adapted to
  a Lagrangian splitting and a basis of the Lagrangian subspace.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.3 (Lagrangian subspaces and symplectic bases).
-/

public section

noncomputable section

open Module

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V} {L W : Submodule ℝ V}
  {ι : Type*}

/-- The coordinates of `x + w ∈ L ⊕ W` adapted to a basis `b` of `L`: the vector of `ℂ^ι` whose
real parts are the coordinates of `x` in `b` and whose imaginary parts are the pairings
`ω(b j, w)`. -/
private def coord (ω : SymplecticForm V) (b : Basis ι ℝ L) :
    L × W →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun p := WithLp.toLp 2 fun j ↦ ⟨b.repr p.1 j, ω (b j) p.2⟩
  map_add' p q := PiLp.ext fun j ↦ Complex.ext (by simp) (by simp)
  map_smul' c p := PiLp.ext fun j ↦ Complex.ext (by simp) (by simp)

private theorem coord_apply (b : Basis ι ℝ L) (p : L × W) (j : ι) :
    coord ω b p j = ⟨b.repr p.1 j, ω (b j) p.2⟩ :=
  (rfl)

/-- The coordinates carry `ω` to `Im ⟪·, ·⟫`. -/
private theorem im_inner_coord [Fintype ι] (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W)
    (b : Basis ι ℝ L) (p q : L × W) :
    (inner ℂ (coord ω b p) (coord ω b q)).im = ω ((p.1 : V) + p.2) ((q.1 : V) + q.2) := by
  -- The left side is `∑ⱼ xⱼ ω(b j, w') - ∑ⱼ ω(b j, w) x'ⱼ = ω(x, w') - ω(x', w)`.
  have hl : (inner ℂ (coord ω b p) (coord ω b q)).im =
      ∑ j, b.repr p.1 j * (ω.toBilinForm.flip q.2 ∘ₗ L.subtype) (b j) -
        ∑ j, b.repr q.1 j * (ω.toBilinForm.flip p.2 ∘ₗ L.subtype) (b j) := by
    simp only [PiLp.inner_apply, Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coord_apply, RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      LinearMap.BilinForm.flip_apply]
    ring
  rw [hl, b.sum_repr_mul_apply, b.sum_repr_mul_apply]
  have h₁ : ω p.1 q.1 = 0 := hL.symplecticForm_apply_eq_zero p.1.property q.1.property
  have h₂ : ω p.2 q.2 = 0 := isIsotropic_iff.1 hW _ p.2.property _ q.2.property
  have h₃ : ω p.2 q.1 = -ω q.1 p.2 := (ω.neg_eq _ _).symm
  simp only [map_add, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.subtype_apply, LinearMap.BilinForm.flip_apply] at h₁ h₂ h₃ ⊢
  linear_combination -h₁ - h₂ - h₃

/-- The coordinates are injective: a vector `w ∈ W` with `ω(b j, w) = 0` for all `j` is
`ω`-orthogonal to `L = L^ω`, so lies in `L ∩ W = 0`. -/
private theorem coord_injective (hL : ω.IsLagrangian L) (hLW : IsCompl L W) (b : Basis ι ℝ L) :
    Function.Injective (coord ω b : L × W →ₗ[ℝ] EuclideanSpace ℂ ι) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨x, w⟩ h ↦ ?_
  have hre (j : ι) : b.repr x j = 0 := by
    simpa [coord_apply] using congrArg (fun v : EuclideanSpace ℂ ι ↦ (v j).re) h
  have him (j : ι) : ω (b j) w = 0 := by
    simpa [coord_apply] using congrArg (fun v : EuclideanSpace ℂ ι ↦ (v j).im) h
  have hx : x = 0 := b.repr.injective (Finsupp.ext fun j ↦ by simp [hre j])
  -- The functional `ω(·, w)` on `L` vanishes on the basis `b`, hence on `L`.
  have hwb : ω.toBilinForm.flip (w : V) ∘ₗ L.subtype = 0 :=
    b.ext fun j ↦ by simpa using him j
  have hwL : (w : V) ∈ L :=
    isCoisotropic_iff.1 hL.isCoisotropic _ (mem_orthogonal_iff.2 fun y hy ↦ by
      simpa using LinearMap.congr_fun hwb ⟨y, hy⟩)
  have hw : w = 0 := Subtype.ext ((Submodule.disjoint_def.1 hLW.disjoint) _ hwL w.property)
  simp [hx, hw]

/-- **Darboux coordinates adapted to a Lagrangian splitting.** For a Lagrangian subspace `L` with
an isotropic complement `W` and a basis `b` of `L`, some linear symplectomorphism
`e : (V, ω) ≃ (ℂ^ι, Im ⟪·, ·⟫)` sends `x + w`, for `x ∈ L` and `w ∈ W`, to the vector with real
parts the coordinates of `x` in `b` and imaginary parts the pairings `ω(b j, w)`. -/
theorem exists_isSymplectomorphism_apply_add_eq [Fintype ι] [FiniteDimensional ℝ V]
    (hL : ω.IsLagrangian L) (hW : ω.IsIsotropic W) (hLW : IsCompl L W) (b : Basis ι ℝ L) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℂ ι, IsSymplectomorphism ω (imInnerSymplecticForm _) e ∧
      ∀ (x : L) (w : W) (j : ι), e ((x : V) + w) j = ⟨b.repr x j, ω (b j) w⟩ := by
  have hdim : finrank ℝ V = finrank ℝ (EuclideanSpace ℂ ι) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, ← finrank_eq_card_basis b,
      hL.two_mul_finrank]
  obtain ⟨e, he, hef⟩ := exists_isSymplectomorphism_extend_of_injective ω
    (imInnerSymplecticForm _) hdim (g := (Submodule.prodEquivOfIsCompl L W hLW).toLinearMap)
    (f := coord ω b) (Submodule.prodEquivOfIsCompl L W hLW).injective
    (coord_injective hL hLW b) fun p q ↦ by
      rw [imInnerSymplecticForm_apply, im_inner_coord hL hW]
      simp
  exact ⟨e, he, fun x w j ↦ by simpa [coord_apply] using congrArg (· j) (hef (x, w))⟩

end TauCeti.SymplecticForm

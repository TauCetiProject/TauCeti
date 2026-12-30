/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.AdaptedBasis

import Mathlib.LinearAlgebra.Basis.Bilinear
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Skew lattice data from the coordinates of an adapted basis

Fix a basis `e : I → N` of a lattice. A skew lattice datum on `N` for which `e` is adapted is
the same thing as a set `S` of unfrozen indices, positive integer weights `w i`, and a rational
skew-symmetric array `ω i j = {eᵢ, eⱼ}` such that `ω i j * w j` is an integer whenever `i` or
`j` lies in `S`. Indeed `N_uf` is spanned by the `eᵢ` with `i ∈ S`, and `N°` by the `w i • eᵢ`.

`TauCeti.SkewLatticeDatum.ofBasis` constructs the datum from these coordinates, and
`TauCeti.SkewLatticeDatum.AdaptedBasis.ofBasis` its adapted basis.
`TauCeti.SkewLatticeDatum.AdaptedBasis.ofBasis_basis_eq` shows that every datum with an adapted
basis arises in this way. Consequently two data with adapted bases are isomorphic as soon as
their coordinates agree after a relabelling (`TauCeti.SkewLatticeDatum.AdaptedBasis.datumEquiv`);
in particular a datum with an adapted basis is isomorphic to its free model on `I → ℤ`
(`TauCeti.SkewLatticeDatum.AdaptedBasis.freeModelEquiv`). The entries of `ω` between frozen
indices and the frozen weights are part of the coordinates.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1 and Appendix A.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum

variable {N I : Type*} [AddCommGroup N]

section OfBasis

variable (b : Module.Basis I ℤ N) (S : Set I) (w : I → ℕ) (ω : I → I → ℚ)

/-- The bilinear form with prescribed values on pairs of basis vectors. -/
private def basisForm : N →ₗ[ℤ] N →ₗ[ℤ] ℚ :=
  b.constr ℤ fun i ↦ b.constr ℤ (ω i)

@[simp]
private theorem basisForm_basis (i j : I) : basisForm b ω (b i) (b j) = ω i j := by
  simp [basisForm, Module.Basis.constr_basis]

private theorem basisForm_skew (hskew : ∀ i j, ω i j = -ω j i) (x y : N) :
    basisForm b ω x y = -basisForm b ω y x := by
  have h : basisForm b ω = -(basisForm b ω).flip :=
    LinearMap.ext_basis b b fun i j ↦ by simpa using hskew i j
  exact LinearMap.congr_fun₂ h x y

/-- If `basisForm b ω` is integral on two families of vectors, it is integral on their spans. -/
private theorem basisForm_den_eq_one {s t : Set N}
    (h : ∀ x ∈ s, ∀ y ∈ t, (basisForm b ω x y).den = 1) {x y : N}
    (hx : x ∈ Submodule.span ℤ s) (hy : y ∈ Submodule.span ℤ t) :
    (basisForm b ω x y).den = 1 := by
  obtain ⟨n, hn⟩ := LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (LinearMap.range (Int.castAddHom ℚ).toIntLinearMap) s t (basisForm b ω)
    (fun x hx y hy ↦ ⟨_, Rat.intCast_num_of_den_eq_one (h x hx y hy)⟩) x y hx hy
  rw [← hn]
  exact Rat.den_intCast n

private theorem basisForm_basis_nsmul (i j : I) :
    basisForm b ω (b i) (w j • b j) = ω i j * w j := by
  rw [map_nsmul, basisForm_basis, nsmul_eq_mul, mul_comm]

variable [Module.Finite ℤ N] [Module.Free ℤ N] (hw : ∀ i, 0 < w i) (hskew : ∀ i j, ω i j = -ω j i)
  (hint : ∀ i j, i ∈ S ∨ j ∈ S → (ω i j * w j).den = 1)

/-- The skew lattice datum on `N` with coordinates `(S, w, ω)` in a basis `b`: the unfrozen
sublattice is spanned by the `b i` with `i ∈ S`, the dual sublattice by the `w i • b i`, and the
form takes the value `ω i j` on `b i` and `b j`. -/
def ofBasis : SkewLatticeDatum N where
  unfrozen := Submodule.span ℤ (b '' S)
  unfrozen_saturated := Submodule.isClosed_saturation_iff.mpr fun _ hc _ hx ↦
    (b.smul_mem_span_image_iff hc.1).mp hx
  dualSublattice := Submodule.span ℤ (Set.range fun i ↦ w i • b i)
  dualSublattice_finiteIndex :=
    have := Module.Finite.finite_basis b
    b.finiteIndex_span_range_nsmul w fun i ↦ (hw i).ne'
  form := basisForm b ω
  form_skew := basisForm_skew b ω hskew
  form_unfrozen_dualSublattice_den_eq_one := basisForm_den_eq_one b ω <| by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, rfl⟩
    rw [basisForm_basis_nsmul]
    exact hint i j (.inl hi)
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} hy :=
    basisForm_den_eq_one b ω (s := Set.range b) (t := (fun i ↦ w i • b i) '' S) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, hj, rfl⟩
      rw [basisForm_basis_nsmul]
      exact hint i j (.inr hj)) (b.mem_span x) (by
      simpa only [natCast_zsmul] using (b.span_image_inf_span_range_smul S fun i ↦ (w i : ℤ)).le
        (by simpa only [natCast_zsmul] using hy))

theorem ofBasis_unfrozen :
    (ofBasis b S w ω hw hskew hint).unfrozen = Submodule.span ℤ (b '' S) := (rfl)

theorem ofBasis_dualSublattice :
    (ofBasis b S w ω hw hskew hint).dualSublattice =
      Submodule.span ℤ (Set.range fun i ↦ w i • b i) := (rfl)

-- Not a `simp` lemma: `simpNF` rewrites with the hypothesis `hskew`, which loops.
/-- The form of `ofBasis` has the prescribed values on the basis. -/
theorem ofBasis_form_basis (i j : I) :
    (ofBasis b S w ω hw hskew hint).form (b i) (b j) = ω i j :=
  basisForm_basis b ω i j

namespace AdaptedBasis

/-- The basis used to construct `SkewLatticeDatum.ofBasis` is adapted to it. -/
def ofBasis : (SkewLatticeDatum.ofBasis b S w ω hw hskew hint).AdaptedBasis I where
  basis := b
  unfrozenIndex := S
  span_unfrozen := (ofBasis_unfrozen b S w ω hw hskew hint).symm
  weight := w
  weight_pos := hw
  span_dualSublattice := (ofBasis_dualSublattice b S w ω hw hskew hint).symm

@[simp]
theorem ofBasis_basis : (ofBasis b S w ω hw hskew hint).basis = b := (rfl)

@[simp]
theorem ofBasis_unfrozenIndex : (ofBasis b S w ω hw hskew hint).unfrozenIndex = S := (rfl)

@[simp]
theorem ofBasis_weight : (ofBasis b S w ω hw hskew hint).weight = w := (rfl)

end AdaptedBasis

end OfBasis

namespace AdaptedBasis

variable [Module.Finite ℤ N] [Module.Free ℤ N] {d : SkewLatticeDatum N} (B : d.AdaptedBasis I)

/-- A skew lattice datum is recovered from its coordinates in any adapted basis. -/
theorem ofBasis_basis_eq :
    SkewLatticeDatum.ofBasis B.basis B.unfrozenIndex B.weight
      (fun i j ↦ d.form (B.basis i) (B.basis j)) B.weight_pos
      (fun _ _ ↦ d.form_skew _ _) (fun _ _ ↦ B.form_basis_mul_weight_den_eq_one) = d :=
  SkewLatticeDatum.ext B.span_unfrozen B.span_dualSublattice
    (LinearMap.ext_basis B.basis B.basis fun _ _ ↦ ofBasis_form_basis ..)

section DatumEquiv

variable {N' I' : Type*} [AddCommGroup N'] [Module.Finite ℤ N'] [Module.Free ℤ N']
  {d' : SkewLatticeDatum N'} (B' : d'.AdaptedBasis I') (e : I ≃ I')

variable (hS : ∀ i, e i ∈ B'.unfrozenIndex ↔ i ∈ B.unfrozenIndex)
  (hw : ∀ i, B'.weight (e i) = B.weight i)
  (hω : ∀ i j, d'.form (B'.basis (e i)) (B'.basis (e j)) = d.form (B.basis i) (B.basis j))

/-- Skew lattice data whose coordinates in adapted bases correspond under a relabelling are
isomorphic, by the linear equivalence carrying one basis to the other. -/
def datumEquiv : d.Equiv d' where
  toLinearEquiv := B.basis.equiv B'.basis e
  map_unfrozen_iff x := by
    rw [B'.mem_unfrozen_iff, B.mem_unfrozen_iff, ← e.forall_congr_right]
    simp [Module.Basis.repr_equiv_apply, hS]
  map_dualSublattice_iff x := by
    rw [B'.mem_dualSublattice_iff, B.mem_dualSublattice_iff, ← e.forall_congr_right]
    simp [Module.Basis.repr_equiv_apply, hw]
  map_form x y := by
    have h : d'.form.compl₁₂ (B.basis.equiv B'.basis e).toLinearMap
        (B.basis.equiv B'.basis e).toLinearMap = d.form :=
      LinearMap.ext_basis B.basis B.basis fun i j ↦ by simpa using hω i j
    exact LinearMap.congr_fun₂ h x y

/-- The isomorphism carries each basis vector to the relabelled one. -/
@[simp]
theorem datumEquiv_basis (i : I) :
    B.datumEquiv B' e hS hw hω (B.basis i) = B'.basis (e i) :=
  B.basis.equiv_apply i B'.basis e

/-- The isomorphism preserves coordinates, up to the relabelling. -/
@[simp]
theorem repr_datumEquiv_apply (x : N) (i : I) :
    B'.basis.repr (B.datumEquiv B' e hS hw hω x) (e i) = B.basis.repr x i := by
  rw [datumEquiv, ← Equiv.toLinearEquiv_apply, Module.Basis.repr_equiv_apply,
    Finsupp.equivMapDomain_apply, _root_.Equiv.symm_apply_apply]

end DatumEquiv

section FreeModel

variable [Finite I]

/-- The *free model* of a skew lattice datum with an adapted basis: the datum on `I → ℤ` with
the same coordinates in the standard basis. -/
def freeModel : SkewLatticeDatum (I → ℤ) :=
  SkewLatticeDatum.ofBasis (Pi.basisFun ℤ I) B.unfrozenIndex B.weight
    (fun i j ↦ d.form (B.basis i) (B.basis j)) B.weight_pos
    (fun _ _ ↦ d.form_skew _ _) (fun _ _ ↦ B.form_basis_mul_weight_den_eq_one)

/-- The standard basis of the free model, as an adapted basis. -/
def freeModelBasis : B.freeModel.AdaptedBasis I :=
  AdaptedBasis.ofBasis _ _ _ _ _ _ _

@[simp]
theorem freeModelBasis_basis : B.freeModelBasis.basis = Pi.basisFun ℤ I := (rfl)

@[simp]
theorem freeModelBasis_unfrozenIndex : B.freeModelBasis.unfrozenIndex = B.unfrozenIndex := (rfl)

@[simp]
theorem freeModelBasis_weight : B.freeModelBasis.weight = B.weight := (rfl)

private theorem freeModel_form_basisFun (i j : I) :
    B.freeModel.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) =
      d.form (B.basis i) (B.basis j) :=
  ofBasis_form_basis ..

/-- The form of the free model has the same values on the standard basis as the original form
on the adapted basis. -/
@[simp]
theorem freeModel_form_single [DecidableEq I] (i j : I) :
    B.freeModel.form (Pi.single i 1) (Pi.single j 1) = d.form (B.basis i) (B.basis j) := by
  simpa only [Pi.basisFun_apply] using B.freeModel_form_basisFun i j

/-- An adapted basis identifies its skew lattice datum with the free model on `I → ℤ`. -/
def freeModelEquiv : d.Equiv B.freeModel :=
  B.datumEquiv B.freeModelBasis (.refl I) (fun _ ↦ Iff.rfl) (fun _ ↦ rfl) (fun _ _ ↦ by
    simp only [freeModelBasis_basis, _root_.Equiv.refl_apply, freeModel_form_basisFun])

/-- The identification with the free model takes coordinates in the adapted basis. -/
@[simp]
theorem freeModelEquiv_apply (x : N) (i : I) : B.freeModelEquiv x i = B.basis.repr x i := by
  rw [freeModelEquiv]
  simpa using B.repr_datumEquiv_apply B.freeModelBasis (.refl I) _ _ _ x i

end FreeModel

end AdaptedBasis

end TauCeti.SkewLatticeDatum

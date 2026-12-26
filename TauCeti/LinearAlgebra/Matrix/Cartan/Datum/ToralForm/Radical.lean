/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Central
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.ToralForm

/-!
# The radical of a toral form of a Cartan datum

A toral form of a Cartan datum is a symmetric integer form `B` on the coweight lattice `Y` with
`B(dᵢhᵢ, y) = N⟨αᵢ, y⟩` (`TauCeti.CartanDatum.ToralForm`). Its radical
`R = {y | B(y, z) = 0 for all z}` is `LinearMap.ker T.form`. It is the radical of the toral
bicharacter `t^B` for `t` of infinite order, and so controls the radical of the pairing of the
Borel subalgebras of the quantized enveloping algebra.

The radical consists of central coweights, those on which every root vanishes, and meets the span
of the simple coroots only in zero. Beyond this it depends on the choice of `B`. For finitely many
simple roots, some toral form has all central coweights in its radical if and only if the Cartan
matrix is nonsingular. For `GL₂` this is the form `(y₁ - y₂)(z₁ - z₂)` of scale `2`, up to a
multiple, while the trace form `y₁z₁ + y₂z₂` is a toral form with zero radical.

## Main results

* `TauCeti.CartanDatum.ToralForm.ker_form_le_centralCoweights`: the radical is central.
* `TauCeti.CartanDatum.ToralForm.disjoint_ker_form_span_coroot`: the radical meets the coroot
  lattice in zero.
* `TauCeti.CartanDatum.ToralForm.setOf_bichar_eq_one`: for `t` of infinite order the radical is
  the set of `y` with `t^B(y, ·) = 1`.
* `TauCeti.CartanDatum.exists_toralForm_ker_eq_centralCoweights_iff`: the radical of some toral
  form is the lattice of central coweights if and only if the Cartan matrix is nonsingular.
* `TauCeti.CartanDatum.exists_toralForm_glTwo_ker_eq_bot`: `GL₂` also has a nondegenerate toral
  form.
-/

public section

open scoped Matrix

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

namespace ToralForm

variable (T : D.ToralForm)

/-- **The radical of a toral form is central**: every root vanishes on it. -/
theorem ker_form_le_centralCoweights : LinearMap.ker T.form ≤ D.centralCoweights := by
  intro y hy
  rw [mem_centralCoweights]
  intro i
  have h := T.form_simpleTorus_right i y
  rw [LinearMap.mem_ker.mp hy, LinearMap.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast T.scale_pos.ne')

/-- For `t` of infinite order, the toral bicharacter `t^B(y, ·)` is trivial exactly when `y` lies
in the radical of the form. -/
theorem setOf_bichar_eq_one {M : Type*} [CommMonoid M] {t : Mˣ} (ht : ¬IsOfFinOrder t) :
    {y | T.bichar t y = 1} = (LinearMap.ker T.form : Set Y) := by
  ext y
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, ← T.forall_bichar_eq_one_iff ht, AddChar.ext_iff]
  simp

/-- **The radical of a toral form meets the coroot lattice in zero**: `B(hᵢ, ·)` is a nonzero
rational multiple of `αᵢ`, and the roots are linearly independent. -/
theorem disjoint_ker_form_span_coroot :
    Disjoint (LinearMap.ker T.form) (Submodule.span ℤ (Set.range D.coroot)) := by
  -- On the span of the `dᵢhᵢ` the form is `N` times the pairing with the independent `αᵢ`.
  have hli : LinearIndependent ℤ (T.form ∘ D.simpleTorus) := by
    have h := (D.linearIndependent_root.map' D.pairing (LinearMap.ker_eq_bot.2
      (LinearMap.IsPerfPair.bijective_left D.pairing).injective)).smul_of_isRightRegular
        (w := fun _ => (T.scale : ℤ)) fun _ =>
          (IsRegular.of_ne_zero (Int.natCast_ne_zero.2 T.scale_pos.ne')).right
    convert h using 1
    ext i y
    simp
  have hdisj := Submodule.range_ker_disjoint hli
  rw [Submodule.disjoint_def] at hdisj ⊢
  intro y hy hspan
  -- A nonzero multiple of an element of the coroot lattice is a combination of the `dᵢhᵢ`.
  obtain ⟨m, hm, hmy⟩ : ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ Submodule.span ℤ (Set.range D.simpleTorus) := by
    clear hy
    induction hspan using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact ⟨D.symmetrizer i, by exact_mod_cast (D.symmetrizer_pos i).ne',
        Submodule.subset_span ⟨i, by simp [simpleTorus_def]⟩⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨m, hm, hy⟩ := hy
      obtain ⟨n, hn, hz⟩ := hz
      refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
      rw [smul_add, mul_smul, mul_smul, smul_comm m n y]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hz)
    | smul a y _ hy =>
      obtain ⟨m, hm, hy⟩ := hy
      exact ⟨m, hm, by rw [smul_comm]; exact Submodule.smul_mem _ _ hy⟩
  have h0 : m • y = 0 := hdisj _ hmy (Submodule.smul_mem _ _ hy)
  refine (LinearMap.IsPerfPair.bijective_right D.pairing).injective (LinearMap.ext fun x => ?_)
  have h := congrArg (D.pairing x) h0
  rw [map_smul, map_zero, smul_eq_mul] at h
  simpa using (mul_eq_zero.mp h).resolve_left hm

end ToralForm

section Nonsingular

variable (D) [Fintype ι] [DecidableEq ι]

/-- The projection of the coweights to the coroot lattice along the central coweights, multiplied
by the determinant of the Cartan matrix. -/
private noncomputable def corootProj : Y →ₗ[ℤ] Y :=
  Fintype.linearCombination ℤ D.coroot ∘ₗ Matrix.cramer D.cartanᵀ ∘ₗ
    LinearMap.pi fun i => D.pairing (D.root i)

private theorem pairing_root_corootProj (j : ι) (y : Y) :
    D.pairing (D.root j) (corootProj D y) = D.cartan.det * D.pairing (D.root j) y := by
  simp only [corootProj, LinearMap.comp_apply, Fintype.linearCombination_apply]
  rw [D.pairing_root_sum_smul_coroot, Matrix.mulVec_cramer, Matrix.det_transpose]
  simp

private theorem corootProj_simpleTorus (i : ι) :
    corootProj D (D.simpleTorus i) = D.cartan.det • D.simpleTorus i := by
  have h : (LinearMap.pi fun j => D.pairing (D.root j)) (D.coroot i) = D.cartan i :=
    funext fun j => by simp
  rw [simpleTorus_def, map_nsmul, corootProj, LinearMap.comp_apply, LinearMap.comp_apply, h,
    Matrix.cramer_transpose_row_self, Fintype.linearCombination_apply_single, smul_comm]

/-- If the Cartan matrix is nonsingular, any toral form acquires the central coweights as its
radical after composing both arguments with the projection to the coroots along them. -/
private theorem exists_toralForm_ker_eq_centralCoweights (hdet : D.cartan.det ≠ 0) :
    ∃ T : D.ToralForm, LinearMap.ker T.form = D.centralCoweights := by
  obtain ⟨T⟩ : Nonempty D.ToralForm := inferInstance
  let P := corootProj D
  let T' : D.ToralForm :=
    { form := T.form.compl₁₂ P P
      scale := D.cartan.det.natAbs ^ 2 * T.scale
      scale_pos := Nat.mul_pos (pow_pos (Int.natAbs_pos.2 hdet) 2) T.scale_pos
      isSymm := ⟨fun y z => by simpa using T.isSymm.eq (P y) (P z)⟩
      form_simpleTorus i y := by
        have h : T.form (P (D.simpleTorus i)) (P y) =
            D.cartan.det * (T.scale * (D.cartan.det * D.pairing (D.root i) y)) := by
          simp [P, corootProj_simpleTorus, pairing_root_corootProj]
        rw [LinearMap.compl₁₂_apply, h, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
        ring }
  refine ⟨T', le_antisymm T'.ker_form_le_centralCoweights fun y hy => ?_⟩
  have hP : P y = 0 := by
    have h : (LinearMap.pi fun j => D.pairing (D.root j)) y = 0 :=
      funext fun j => D.mem_centralCoweights.mp hy j
    simp only [P, corootProj, LinearMap.comp_apply, h, map_zero]
  ext z
  simp [T', hP]

/-- **The radical of a toral form can be all of the central coweights exactly when the Cartan matrix
is nonsingular.** For a singular matrix, some nonzero combination of the simple coroots is central,
and such a combination is never in the radical. -/
theorem exists_toralForm_ker_eq_centralCoweights_iff :
    (∃ T : D.ToralForm, LinearMap.ker T.form = D.centralCoweights) ↔ D.cartan.det ≠ 0 := by
  refine ⟨fun ⟨T, hT⟩ hdet => ?_, exists_toralForm_ker_eq_centralCoweights D⟩
  rw [← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨c, hc, hAc⟩ := hdet
  have hcentral : ∑ i, c i • D.coroot i ∈ D.centralCoweights :=
    D.mem_centralCoweights.mpr fun j => by
      rw [D.pairing_root_sum_smul_coroot, hAc, Pi.zero_apply]
  have h0 := Submodule.disjoint_def.mp T.disjoint_ker_form_span_coroot _ (hT ▸ hcentral)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  exact hc (funext (Fintype.linearIndependent_iff.mp D.linearIndependent_coroot c h0))

end Nonsingular

/-- The trace form `y₁z₁ + y₂z₂` is a toral form of `GL₂` with zero radical. So the central
coweights `ℤ(1, 1)` need not lie in the radical of a toral form. -/
theorem exists_toralForm_glTwo_ker_eq_bot :
    ∃ T : glTwo.ToralForm, LinearMap.ker T.form = ⊥ := by
  refine ⟨⟨dotProductBilin ℤ ℤ, 1, one_pos, ⟨fun y z => ?_⟩, fun i y => ?_⟩, ?_⟩
  · simp [dotProduct_comm]
  · simp
  · refine LinearMap.ker_eq_bot'.mpr fun y hy => funext fun i => ?_
    simpa using LinearMap.congr_fun hy (Pi.single i 1)

end TauCeti.CartanDatum

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Charpoly.Spectral.Split
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Sums of generalized eigenspaces of a real endomorphism

Let `f` be an endomorphism of a real vector space `V` and `s` a set of complex numbers. The
subspace `LinearMap.spectralSubspace f s` of `V` consists of the vectors `v` for which `1 ⊗ v` lies
in the sum of the generalized eigenspaces of the complexification `f ⊗ ℂ` for the eigenvalues in
`s`. It is the real form of that sum: for `s` stable under conjugation it is the sum of the real
generalized eigenspaces of `f` for the eigenvalues in `s`, two conjugate eigenvalues contributing
together.

If `V` is finite-dimensional and membership in `s` is invariant under conjugation on the roots of
the characteristic polynomial, then `V` is the direct sum of the subspaces of `s` and of its
complement (`LinearMap.isCompl_spectralSubspace_compl`), and the characteristic roots of `f` on
the subspace of `s` are those of `f` that lie in `s`, with multiplicity
(`LinearMap.aroots_charpoly_restrict_spectralSubspace`). In particular, when no characteristic
root has modulus `1`, the subspaces of the roots of modulus `< 1` and `> 1` are complementary
(`LinearMap.isCompl_spectralSubspace_norm_lt_one`), and an invertible `f` maps each of its
subspaces onto itself (`LinearMap.map_spectralSubspace_eq`). These are the subspaces of
`LinearMap.exists_isCompl_restrict_aroots_of_conj_invariant`; indeed any two complementary
invariant subspaces on which the characteristic roots lie in disjoint sets `s` and `t` are the
subspaces of `s` and `t` (`LinearMap.eq_spectralSubspace_of_isCompl`).

A complex eigenvalue `z = a + b i` is seen on real vectors as a pair `u`, `v`, not both zero, with
`f u = a u - b v` and `f v = b u + a v`
(`LinearMap.exists_apply_eq_re_smul_sub_im_smul_of_mem_aroots`).
-/

public section

open Module Polynomial
open scoped TensorProduct

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The sum of the generalized eigenspaces of a real endomorphism `f` for the complex eigenvalues
in `s`: the real vectors `v` for which `1 ⊗ v` lies in the sum of the generalized eigenspaces of the
complexification of `f` for the eigenvalues in `s`. -/
noncomputable def spectralSubspace (f : End ℝ V) (s : Set ℂ) : Submodule ℝ V :=
  ((⨆ z ∈ s, End.maxGenEigenspace (f.baseChange ℂ) z).restrictScalars ℝ).comap
    (TensorProduct.mk ℝ ℂ V 1)

theorem mem_spectralSubspace {f : End ℝ V} {s : Set ℂ} {v : V} :
    v ∈ f.spectralSubspace s ↔
      (1 : ℂ) ⊗ₜ[ℝ] v ∈ ⨆ z ∈ s, End.maxGenEigenspace (f.baseChange ℂ) z :=
  Iff.rfl

/-- The subspaces `spectralSubspace f s` increase with `s`. -/
theorem spectralSubspace_mono (f : End ℝ V) {s t : Set ℂ} (h : s ⊆ t) :
    f.spectralSubspace s ≤ f.spectralSubspace t :=
  fun _ hv ↦ mem_spectralSubspace.2
    (le_iff_mem_imp_mem.1 (biSup_mono h) (mem_spectralSubspace.1 hv))

/-- The subspace `spectralSubspace f s` is invariant under `f`. -/
theorem apply_mem_spectralSubspace (f : End ℝ V) (s : Set ℂ) {v : V}
    (hv : v ∈ f.spectralSubspace s) : f v ∈ f.spectralSubspace s := by
  rw [mem_spectralSubspace] at hv ⊢
  rw [← LinearMap.baseChange_tmul]
  have hle : ⨆ z ∈ s, End.maxGenEigenspace (f.baseChange ℂ) z ≤
      (⨆ z ∈ s, End.maxGenEigenspace (f.baseChange ℂ) z).comap (f.baseChange ℂ) :=
    iSup₂_le fun z hz x hx ↦ Submodule.mem_iSup_of_mem z <| Submodule.mem_iSup_of_mem hz <|
      End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) z hx
  exact hle hv

/-- A real eigenvector with eigenvalue in `s` lies in `spectralSubspace f s`. -/
theorem mem_spectralSubspace_of_apply_eq_smul {f : End ℝ V} {s : Set ℂ} {v : V} {μ : ℝ}
    (hμ : (μ : ℂ) ∈ s) (hv : f v = μ • v) : v ∈ f.spectralSubspace s := by
  refine mem_spectralSubspace.2 (Submodule.mem_iSup_of_mem (μ : ℂ) <|
    Submodule.mem_iSup_of_mem hμ <| End.mem_maxGenEigenspace _ _ _ |>.2 ⟨1, ?_⟩)
  simp [hv, TensorProduct.smul_tmul', Complex.real_smul]

/-- The subspaces of disjoint sets of eigenvalues meet only in zero. -/
theorem disjoint_spectralSubspace (f : End ℝ V) {s t : Set ℂ} (h : Disjoint s t) :
    Disjoint (f.spectralSubspace s) (f.spectralSubspace t) := by
  refine Submodule.disjoint_def.2 fun v hs ht ↦ ?_
  have h0 := Submodule.disjoint_def.1
    ((End.independent_maxGenEigenspace (f.baseChange ℂ)).disjoint_biSup_biSup h) _
    (mem_spectralSubspace.1 hs) (mem_spectralSubspace.1 ht)
  exact Module.Flat.tensorProduct_mk_injective (R := ℝ) (S := ℂ) V (by simpa using h0)

variable [FiniteDimensional ℝ V]

/-- An invariant subspace on which all the characteristic roots of `f` lie in `s` is contained in
`spectralSubspace f s`. -/
theorem le_spectralSubspace (f : End ℝ V) {s : Set ℂ} {U : Submodule ℝ V}
    (hU : ∀ x ∈ U, f x ∈ U) (hs : ∀ z ∈ (f.restrict hU).charpoly.aroots ℂ, z ∈ s) :
    U ≤ f.spectralSubspace s := by
  intro v hv
  let g := (f.restrict hU).baseChange ℂ
  -- The complexified inclusion carries generalized eigenspaces of `f|U` to those of `f`.
  let ι := U.subtype.baseChange ℂ
  have hι : ι ∘ₗ g = f.baseChange ℂ ∘ₗ ι := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    rfl
  have hmap (z : ℂ) : (End.maxGenEigenspace g z).map ι ≤
      End.maxGenEigenspace (f.baseChange ℂ) z := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    have hcomm : (f.baseChange ℂ - z • 1) ∘ₗ ι = ι ∘ₗ (g - z • 1) := by
      rw [sub_comp, comp_sub, hι]
      ext x
      simp
    rw [End.mem_maxGenEigenspace]
    exact ⟨k, by rw [← comp_apply, Module.End.commute_pow_left_of_commute hcomm, comp_apply, hk,
      map_zero]⟩
  have htop : (⨆ z, End.maxGenEigenspace g z) = ⊤ := End.iSup_maxGenEigenspace_eq_top g
  have hmem : (1 : ℂ) ⊗ₜ[ℝ] v = ι ((1 : ℂ) ⊗ₜ[ℝ] (⟨v, hv⟩ : U)) := by simp [ι]
  rw [mem_spectralSubspace, hmem]
  have hle : (⨆ z, End.maxGenEigenspace g z).map ι ≤
      ⨆ z ∈ s, End.maxGenEigenspace (f.baseChange ℂ) z := by
    rw [Submodule.map_iSup]
    refine iSup_le fun z ↦ ?_
    by_cases hz : z ∈ s
    · exact (hmap z).trans (le_iSup₂_of_le z hz le_rfl)
    · have hbot : End.maxGenEigenspace g z = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
        by_contra hx0
        obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
        refine hz (hs z ((End.hasEigenvalue_baseChange_iff _).1
          (End.hasEigenvalue_of_hasGenEigenvalue (k := k) ((Submodule.ne_bot_iff _).2
            ⟨x, End.mem_genEigenspace_nat.2 hk, hx0⟩))))
      simp [hbot]
  exact hle (Submodule.mem_map_of_mem (htop ▸ Submodule.mem_top))

/-- If `V` is the direct sum of invariant subspaces `U` and `W`, and the characteristic roots of
`f` on `U` lie in `s` and those on `W` in a disjoint set `t`, then `U` is the subspace of `s`. -/
theorem eq_spectralSubspace_of_isCompl (f : End ℝ V) {s t : Set ℂ} (hst : Disjoint s t)
    {U W : Submodule ℝ V} (hUW : IsCompl U W) (hU : ∀ x ∈ U, f x ∈ U) (hW : ∀ x ∈ W, f x ∈ W)
    (hs : ∀ z ∈ (f.restrict hU).charpoly.aroots ℂ, z ∈ s)
    (ht : ∀ z ∈ (f.restrict hW).charpoly.aroots ℂ, z ∈ t) : U = f.spectralSubspace s :=
  eq_of_le_of_inf_le_of_le_sup (z := W) (f.le_spectralSubspace hU hs)
    (((f.disjoint_spectralSubspace hst).mono_right (f.le_spectralSubspace hW ht)).le_bot.trans
      bot_le) (hUW.sup_eq_top ▸ le_top)

/-- **The spectral decomposition of a real endomorphism.** If membership in `s` and in `t` is
complementary on the characteristic roots of `f`, and membership in `s` is invariant under
conjugation on them, then `V` is the direct sum of the subspaces of `s` and `t`. -/
theorem isCompl_spectralSubspace (f : End ℝ V) {s t : Set ℂ} (hst : Disjoint s t)
    (h : ∀ z ∈ f.charpoly.aroots ℂ, z ∈ s ∨ z ∈ t)
    (hconj : ∀ z ∈ f.charpoly.aroots ℂ, starRingEnd ℂ z ∈ s ↔ z ∈ s) :
    IsCompl (f.spectralSubspace s) (f.spectralSubspace t) := by
  classical
  obtain ⟨U, W, hUW, hU, hW, hs, ht⟩ :=
    f.exists_isCompl_restrict_aroots_of_conj_invariant (· ∈ s) hconj
  have hs' : ∀ z ∈ (f.restrict hU).charpoly.aroots ℂ, z ∈ s := fun z hz ↦ by
    rw [hs, Multiset.mem_filter] at hz
    exact hz.2
  have ht' : ∀ z ∈ (f.restrict hW).charpoly.aroots ℂ, z ∈ t := fun z hz ↦ by
    rw [ht, Multiset.mem_filter] at hz
    exact (h z hz.1).resolve_left hz.2
  rwa [← f.eq_spectralSubspace_of_isCompl hst hUW hU hW hs' ht',
    ← f.eq_spectralSubspace_of_isCompl hst.symm hUW.symm hW hU ht' hs']

/-- The subspaces of a set `s`, invariant under conjugation on the characteristic roots of `f`, and
of its complement are complementary. -/
theorem isCompl_spectralSubspace_compl (f : End ℝ V) {s : Set ℂ}
    (hconj : ∀ z ∈ f.charpoly.aroots ℂ, starRingEnd ℂ z ∈ s ↔ z ∈ s) :
    IsCompl (f.spectralSubspace s) (f.spectralSubspace sᶜ) :=
  f.isCompl_spectralSubspace disjoint_compl_right (fun z _ ↦ em (z ∈ s)) hconj

/-- If no characteristic root of `f` has modulus `1`, the subspaces of the roots of modulus `< 1`
and of the roots of modulus `> 1` are complementary. -/
theorem isCompl_spectralSubspace_norm_lt_one (f : End ℝ V)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    IsCompl (f.spectralSubspace {z | ‖z‖ < 1}) (f.spectralSubspace {z | 1 < ‖z‖}) :=
  f.isCompl_spectralSubspace
    (Set.disjoint_left.2 fun _ h h' ↦ lt_asymm (Set.mem_ofPred.1 h) (Set.mem_ofPred.1 h'))
    (fun z hz ↦ lt_or_gt_of_ne (hf z hz)) fun z _ ↦ by simp

/-- An invertible linear map carries each of its spectral subspaces onto itself. -/
theorem map_spectralSubspace_eq {f g : End ℝ V} (hfg : f * g = 1) (s : Set ℂ) :
    (f.spectralSubspace s).map f = f.spectralSubspace s := by
  have hinj : Function.Injective f := Function.LeftInverse.injective (g := g)
    (LinearMap.congr_fun (mul_eq_one_comm.1 hfg))
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hinj _)).symm
  rintro _ ⟨x, hx, rfl⟩
  exact f.apply_mem_spectralSubspace s hx

open Classical in
/-- The characteristic roots of `f` on `spectralSubspace f s` are those of `f` that lie in `s`,
with multiplicity, when membership in `s` is invariant under conjugation on the characteristic
roots. -/
theorem aroots_charpoly_restrict_spectralSubspace (f : End ℝ V) {s : Set ℂ}
    (hconj : ∀ z ∈ f.charpoly.aroots ℂ, starRingEnd ℂ z ∈ s ↔ z ∈ s) :
    (f.restrict fun _ ↦ f.apply_mem_spectralSubspace s).charpoly.aroots ℂ =
      (f.charpoly.aroots ℂ).filter (· ∈ s) := by
  obtain ⟨U, W, hUW, hU, hW, hs, ht⟩ :=
    f.exists_isCompl_restrict_aroots_of_conj_invariant (· ∈ s) hconj
  obtain rfl := f.eq_spectralSubspace_of_isCompl (t := sᶜ) disjoint_compl_right hUW hU hW
    (fun z hz ↦ by rw [hs, Multiset.mem_filter] at hz; exact hz.2)
    (fun z hz ↦ by rw [ht, Multiset.mem_filter] at hz; exact hz.2)
  exact hs

/-- **A complex eigenvalue on real vectors.** For a root `z` of the characteristic polynomial of a
real endomorphism `f`, some vectors `u`, `v`, not both zero, satisfy `f u = (re z) u - (im z) v` and
`f v = (im z) u + (re z) v`. They are the real and imaginary parts of an eigenvector of the
complexification of `f` for the eigenvalue `z`. -/
theorem exists_apply_eq_re_smul_sub_im_smul_of_mem_aroots (f : End ℝ V) {z : ℂ}
    (hz : z ∈ f.charpoly.aroots ℂ) :
    ∃ u v : V, (u ≠ 0 ∨ v ≠ 0) ∧ f u = z.re • u - z.im • v ∧ f v = z.im • u + z.re • v := by
  obtain ⟨w, hw⟩ := ((End.hasEigenvalue_baseChange_iff f).2 hz).exists_hasEigenvector
  obtain ⟨u, v, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul w
  have h := hw.apply_eq_smul
  rw [TauCeti.smul_one_tmul_add_I_tmul, map_add, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, TauCeti.one_tmul_add_I_tmul_inj] at h
  refine ⟨u, v, ?_, h.1, by rw [h.2, add_comm]⟩
  by_contra! h0
  exact hw.2 (by simp [h0.1, h0.2])

end LinearMap

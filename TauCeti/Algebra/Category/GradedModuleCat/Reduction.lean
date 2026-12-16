/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Detecting graded isomorphisms modulo positive-degree scalars

A graded map between bounded-below modules, with projective target, is an isomorphism if
and only if its reduction modulo positive-degree scalars is bijective. The source need not
be projective or finitely generated. Surjectivity alone is detected without projectivity.

This criterion applies to comparisons from scalar extensions of a degree-zero fibre to a
projective graded module: after choosing homogeneous lifts of the fibre, it suffices to
check the comparison on that fibre. In particular it is the isomorphism step in extending
a projective graded deformation from its homogeneous specialization.

On a bounded-below graded module, `isIso_of_sub_id_mem_positive_smul_top` shows that an
endomorphism congruent to the identity modulo positive-degree scalars is an isomorphism,
without any projectivity assumption. This criterion is used in the uniqueness of minimal
resolutions.

The reduction is a map of modules over the base ring. No assumption that the positive-degree
part is an ideal, or that the scalar grading vanishes in negative degrees, is needed.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Section 20
  (Theorem 20.2 and Lemma 20.3), for the projective Nakayama argument.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe v uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {M N : GradedModuleCat.{v} 𝒜}

/-- The map induced by a graded morphism after quotienting both modules by the action of
positive-degree scalars. -/
def positiveReduction (f : M ⟶ N) :
    (M ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) →ₗ[k]
      (N ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N)) :=
  Submodule.mapQ _ _ (f.hom.restrictScalars k)
    (fun _ hx ↦ Submodule.map_mem_smul_top _ f.hom hx)

/-- Reduction sends the class of an element to the class of its image. -/
@[simp]
theorem positiveReduction_mk (f : M ⟶ N) (x : M) :
    positiveReduction f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f.hom x) :=
  Submodule.mapQ_apply _ _ _ x

/-- Reduction preserves identity morphisms. -/
@[simp]
theorem positiveReduction_id (M : GradedModuleCat.{v} 𝒜) :
    positiveReduction (𝟙 M) = LinearMap.id := by
  ext x
  simp

/-- Reduction preserves composition of graded morphisms. -/
@[simp]
theorem positiveReduction_comp {L : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) (g : N ⟶ L) :
    positiveReduction (f ≫ g) = (positiveReduction g).comp (positiveReduction f) := by
  ext x
  simp

/-- Reduction preserves surjectivity, without boundedness assumptions. -/
theorem positiveReduction_surjective (f : M ⟶ N) (hf : Function.Surjective f.hom) :
    Function.Surjective (positiveReduction f) :=
  Submodule.mapQ_surjective _ _ (f.hom.restrictScalars k) _ hf

/-- Reduction of an isomorphism is bijective, without boundedness or projectivity assumptions. -/
theorem bijective_positiveReduction_of_isIso (f : M ⟶ N) [IsIso f] :
    Function.Bijective (positiveReduction f) := by
  constructor
  · apply Function.LeftInverse.injective (g := positiveReduction (inv f))
    intro x
    rw [← LinearMap.comp_apply, ← positiveReduction_comp, IsIso.hom_inv_id, positiveReduction_id,
      LinearMap.id_apply]
  · exact positiveReduction_surjective f ((isIso_iff_bijective f).mp inferInstance).2

/-- A graded map to a bounded-below module is surjective exactly when its reduction modulo
positive-degree scalars is surjective. -/
theorem surjective_positiveReduction_iff {b : ℤ}
    (hb : ∀ p < b, N.grading.piece p = ⊥) (f : M ⟶ N) :
    Function.Surjective (positiveReduction f) ↔ Function.Surjective f.hom := by
  constructor
  · intro hf
    apply LinearMap.range_eq_top.mp
    apply InternalGrading.eq_top_of_piece_le_sup_positive_smul_top 𝒜 _
      f.isHomogeneous.isHomogeneous_range b hb
    intro p y _
    obtain ⟨x, hx⟩ := hf (Submodule.Quotient.mk y)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    have hxy : y - f.hom x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k N) := by
      exact (Submodule.Quotient.eq _).mp (by simpa using hx.symm)
    exact Submodule.mem_sup.mpr ⟨f.hom x, LinearMap.mem_range_self _ x,
      y - f.hom x, hxy, by abel⟩
  · exact positiveReduction_surjective f

/-- A split surjection from a bounded-below graded module is an isomorphism if its reduction
modulo positive-degree scalars is injective. The section need not preserve the grading. -/
theorem isIso_of_injective_positiveReduction {bM : ℤ}
    (hM : ∀ p < bM, M.grading.piece p = ⊥) (f : M ⟶ N) {σ : N →ₗ[A] M}
    (hσ : f.hom.comp σ = LinearMap.id) (hf : Function.Injective (positiveReduction f)) :
    IsIso f := by
  let π : M →ₗ[A] kernelObj f :=
    LinearMap.codRestrict (LinearMap.ker f.hom) (LinearMap.id - σ.comp f.hom) fun y ↦ by
      have hy : f.hom (σ (f.hom y)) = f.hom y := by
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
          LinearMap.congr_fun hσ (f.hom y)
      simpa [LinearMap.mem_ker, sub_eq_zero] using hy.symm
  have hker_top :
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k (kernelObj f)) = ⊤ := by
    refine top_unique fun z _ ↦ ?_
    have hz : z.val ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      apply hf
      simp
    have hπz : π z.val = z := Subtype.ext (by simp [π])
    exact hπz ▸ Submodule.map_mem_smul_top _ π hz
  have hker_below : ∀ p < bM, (kernelObj f).grading.piece p = ⊥ :=
    fun p hp ↦ M.grading.ker_piece_eq_bot f.isHomogeneous (hM p hp)
  let _ := (kernelObj f).gradedSMul
  have : Subsingleton (kernelObj f) :=
    InternalGrading.subsingleton_of_positive_smul_top_eq_top 𝒜 bM hker_below hker_top
  exact (isIso_iff_bijective f).mpr
    ⟨LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton,
      fun y ↦ ⟨σ y, by simpa using LinearMap.congr_fun hσ y⟩⟩

/-- For a graded map between bounded-below modules with projective target, bijectivity
modulo positive-degree scalars detects an isomorphism. -/
theorem isIso_of_bijective_positiveReduction [Projective N] {bM bN : ℤ}
    (hM : ∀ p < bM, M.grading.piece p = ⊥)
    (hN : ∀ p < bN, N.grading.piece p = ⊥) (f : M ⟶ N)
    (hf : Function.Bijective (positiveReduction f)) : IsIso f := by
  have : Epi f := (epi_iff_surjective f).mpr
    ((surjective_positiveReduction_iff hN f).mp hf.2)
  apply isIso_of_injective_positiveReduction hM f (σ := (Projective.factorThru (𝟙 N) f).hom)
    _ hf.1
  rw [← hom_comp, Projective.factorThru_comp, hom_id]

/-- For bounded-below graded modules with projective target, isomorphisms are characterized
by bijective reduction modulo positive-degree scalars. -/
theorem isIso_iff_bijective_positiveReduction [Projective N] {bM bN : ℤ}
    (hM : ∀ p < bM, M.grading.piece p = ⊥)
    (hN : ∀ p < bN, N.grading.piece p = ⊥) (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective (positiveReduction f) := by
  exact ⟨fun _ ↦ bijective_positiveReduction_of_isIso f,
    isIso_of_bijective_positiveReduction hM hN f⟩

private theorem pow_sub_id_eq_zero_of_mem_piece {b : ℤ}
    (hb : ∀ p < b, M.grading.piece p = ⊥) (f : M ⟶ M)
    (hf : ∀ x : M, f.hom x - x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    (n : ℕ) : ∀ p < b + n, ∀ x ∈ M.grading.piece p, ((f - 𝟙 M).hom ^ n) x = 0 := by
  induction n with
  | zero =>
    intro p hp x hx
    have hx0 : x = 0 := by simpa [hb p (by simpa using hp)] using hx
    simp [hx0]
  | succ n ih =>
    intro p hp x hx
    have hmem := InternalGrading.decompose_mem_of_mem_positive_smul_top 𝒜
      (LinearMap.ker ((f - 𝟙 M).hom ^ n)) (p := p)
      (fun q hq y hy ↦ ih q (by push_cast at hp ⊢; omega) y hy) (hf x)
    rw [DirectSum.decompose_of_mem_same M.grading.piece
      (sub_mem (map_mem f hx) hx)] at hmem
    simpa only [Module.End.iterate_succ, LinearMap.comp_apply, LinearMap.mem_ker, hom_sub,
      hom_id, LinearMap.sub_apply, LinearMap.id_apply] using hmem

/-- On a bounded-below graded module, an endomorphism congruent to the identity modulo
positive-degree scalars is an isomorphism. -/
theorem isIso_of_sub_id_mem_positive_smul_top
    {P : GradedModuleCat.{v} 𝒜} {b : ℤ} (hb : ∀ p < b, P.grading.piece p = ⊥)
    {f : P ⟶ P}
    (hf : ∀ x : P, f.hom x - x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k P)) :
    IsIso f := by
  have hred : positiveReduction f = LinearMap.id := by
    ext x
    simpa using (Submodule.Quotient.eq _).mpr (hf x)
  have hsurj : Function.Surjective f.hom := (surjective_positiveReduction_iff hb f).mp (by
    rw [hred]
    exact Function.surjective_id)
  have hzero : ∀ n : ℕ, ∀ x : P, f.hom x = 0 → ((f - 𝟙 P).hom ^ n) x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x _ hx; simpa using hx
    | succ n ih =>
      intro x hx hn
      have hgx : (f - 𝟙 P).hom x = -x := by simp [hom_sub, hx]
      have hx' := ih ((f - 𝟙 P).hom x) (by rw [hgx, map_neg, hx, neg_zero]) (by
        simpa only [Module.End.iterate_succ, LinearMap.comp_apply] using hn)
      rw [hgx] at hx'
      exact neg_eq_zero.mp hx'
  apply (isIso_iff_bijective f).mpr
  refine ⟨LinearMap.ker_eq_bot.mp ?_, hsurj⟩
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  classical
  rw [← DirectSum.sum_support_decompose P.grading.piece x]
  apply Finset.sum_eq_zero
  intro p _
  apply hzero ((p - b).toNat + 1) _
  · simpa [LinearMap.mem_ker] using f.isHomogeneous.isHomogeneous_ker p hx
  · exact pow_sub_id_eq_zero_of_mem_piece hb f hf _ p (by omega) _
      (DirectSum.decompose P.grading.piece x p).property

end TauCeti.GradedModuleCat

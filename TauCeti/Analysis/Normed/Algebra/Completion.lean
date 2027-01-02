/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# Algebraic comparison with a metric completion

An isometric algebra homomorphism with dense range into a complete normed algebra identifies
that algebra with the metric completion of its source. The comparison extends the given map
and preserves distances. This allows completion comparisons for dense subalgebras and their
presentation quotients to share the same construction.

The construction factors the one used for the Monsky–Washnitzer algebra in
`TauCeti.RingTheory.Dagger.Completion`.

The file also records that the completion of a seminormed algebra, commutative or not, is a
normed algebra (`UniformSpace.Completion.instNormedAlgebraOfSeminormedRing`), and that the spectrum
of an element can only shrink in the completion (`UniformSpace.Completion.spectrum_coe_subset`).
-/

public section

noncomputable section

open UniformSpace

/-- **The completion of a seminormed algebra is a normed algebra.** Mathlib provides this for
commutative rings only; the scalar action is the one of the completed normed space. -/
instance UniformSpace.Completion.instNormedAlgebraOfSeminormedRing {𝕜 R : Type*}
    [NormedField 𝕜] [SeminormedRing R] [NormedAlgebra 𝕜 R] : NormedAlgebra 𝕜 (Completion R) where
  norm_smul_le := norm_smul_le

/-- The spectrum of an element of a seminormed algebra contains its spectrum in the completion. -/
theorem UniformSpace.Completion.spectrum_coe_subset (𝕜 : Type*) {R : Type*} [NormedField 𝕜]
    [SeminormedRing R] [NormedAlgebra 𝕜 R] (a : R) :
    spectrum 𝕜 (a : Completion R) ⊆ spectrum 𝕜 a :=
  let f : R →ₐ[𝕜] Completion R :=
    { Completion.coeRingHom with commutes' r := (Completion.algebraMap_def _ _ r).symm }
  -- `f` is the coercion, by the definition of `UniformSpace.Completion.coeRingHom`.
  have hf : f a = (a : Completion R) := rfl
  hf ▸ AlgHom.spectrum_apply_subset f a

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [SeminormedRing A] [NormedRing B]
  [Algebra R A] [Algebra R B] [UniformContinuousConstSMul R A] [CompleteSpace B]

/-- An isometric algebra homomorphism with dense range identifies the metric completion of
its source with its complete target. -/
def completionAlgEquiv (f : A →ₐ[R] B) (hf : Isometry f) (hd : DenseRange f) :
    Completion A ≃ₐ[R] B :=
  let g : Completion A →ₐ[R] B :=
    { __ := Completion.extensionHom f.toRingHom hf.continuous
      commutes' r :=
        (Completion.extensionHom_coe _ hf.continuous (algebraMap R A r)).trans (f.commutes r) }
  have hg : Isometry g := hf.completion_extension
  have hgd : DenseRange g := hd.mono <| by
    rintro _ ⟨a, rfl⟩
    exact ⟨(a : Completion A), Completion.extensionHom_coe _ hf.continuous a⟩
  AlgEquiv.ofBijective g ⟨hg.injective, fun b ↦ by
    have hb := hgd b
    rwa [hg.isClosedEmbedding.isClosed_range.closure_eq] at hb⟩

/-- The completion comparison extends the original algebra homomorphism. -/
@[simp]
theorem completionAlgEquiv_coe (f : A →ₐ[R] B) (hf : Isometry f) (hd : DenseRange f) (a : A) :
    f.completionAlgEquiv hf hd (a : Completion A) = f a :=
  Completion.extensionHom_coe _ hf.continuous a

/-- The inverse comparison sends the image of an element to its completion class. -/
@[simp]
theorem completionAlgEquiv_symm_apply (f : A →ₐ[R] B) (hf : Isometry f) (hd : DenseRange f)
    (a : A) : (f.completionAlgEquiv hf hd).symm (f a) = (a : Completion A) := by
  rw [← completionAlgEquiv_coe f hf hd, AlgEquiv.symm_apply_apply]

/-- The algebraic completion comparison preserves distances. -/
theorem isometry_completionAlgEquiv (f : A →ₐ[R] B) (hf : Isometry f) (hd : DenseRange f) :
    Isometry (f.completionAlgEquiv hf hd) :=
  hf.completion_extension

/-- The algebraic completion comparison preserves norms. -/
@[simp]
theorem norm_completionAlgEquiv (f : A →ₐ[R] B) (hf : Isometry f) (hd : DenseRange f)
    (x : Completion A) : ‖f.completionAlgEquiv hf hd x‖ = ‖x‖ :=
  (AddMonoidHomClass.isometry_iff_norm _).mp (isometry_completionAlgEquiv f hf hd) x

end AlgHom

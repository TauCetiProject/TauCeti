/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.Sheaf.Cohomology

/-!
# The de Rham theorem: sheaf cohomology of the constant sheaf

Let `M` be a finite-dimensional, Hausdorff and `σ`-compact smooth manifold, possibly with boundary
or corners. De Rham cohomology is the cohomology of the constant sheaf: for every `n`,

`Hⁿ_dR(M) ≃ Hⁿ(M, ℝ)` and `Hⁿ_dR(M; ℂ) ≃ Hⁿ(M, ℂ)`,

where the right-hand sides are the cohomology `CategoryTheory.Sheaf.H` of the constant sheaves with
values `ℝ` and `ℂ`. The equivalences send the de Rham class of a closed form to its class
`TauCeti.SmoothForm.sheafClass`, given by the resolution of the constant sheaf by the sheaves of
smooth forms.

They are natural in smooth maps, and they agree along the inclusion of real into complex
coefficients. The cohomology of a sheaf of abelian groups is an abelian group, so the equivalences
are stated as additive. They are compatible with scalars in the following sense: the action of a
real or complex number on de Rham cohomology corresponds to the map on sheaf cohomology induced by
multiplication by that number on the constant sheaf.

## Main declarations

* `TauCeti.deRhamCohomology.sheafCohomologyEquiv`: **the de Rham theorem** `Hⁿ_dR(M) ≃ Hⁿ(M, ℝ)`.
* `TauCeti.complexDeRhamCohomology.sheafCohomologyEquiv`: the de Rham theorem
  `Hⁿ_dR(M; ℂ) ≃ Hⁿ(M, ℂ)` with complex coefficients.
* `TauCeti.deRhamCohomology.sheafCohomologyEquiv_map`,
  `TauCeti.complexDeRhamCohomology.sheafCohomologyEquiv_map`: naturality in smooth maps.
* `TauCeti.deRhamCohomology.sheafCohomologyEquiv_smul`,
  `TauCeti.complexDeRhamCohomology.sheafCohomologyEquiv_smul`: compatibility with scalars.
* `TauCeti.complexDeRhamCohomology.sheafCohomologyEquiv_ofReal`: compatibility with the inclusion of
  real into complex coefficients.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Sections 8 and 14.
* Frank W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer, 1983, Chapter 5, §5.28–5.36.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Classes of the kernel of the exterior derivative

The class maps on `TauCeti.closedForms` and `TauCeti.complexClosedForms`, read on the kernel of
`TauCeti.mextDerivₗ`, in the form `TauCeti.SmoothForm.sheafClassEquiv` needs. -/

section KerClass

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

namespace deRhamCohomology

/-- The de Rham class of an element of the kernel of the exterior derivative. -/
private def kerClass (n : ℕ) :
    LinearMap.ker (mextDerivₗ I n : SmoothForm I M ℝ n →ₗ[ℝ] SmoothForm I M ℝ (n + 1)) →+
      deRhamCohomology I M n :=
  AddMonoidHom.mk'
    (fun φ ↦ mk I n ⟨φ.val, (mem_closedForms_iff_mextDerivₗ_eq_zero I _).2 φ.property⟩)
    fun _ _ ↦ by simp only [Submodule.coe_add, ← map_add, AddMemClass.mk_add_mk]

private theorem kerClass_apply (n : ℕ)
    (φ : LinearMap.ker (mextDerivₗ I n : SmoothForm I M ℝ n →ₗ[ℝ] SmoothForm I M ℝ (n + 1))) :
    kerClass I n φ = mk I n ⟨φ.val, (mem_closedForms_iff_mextDerivₗ_eq_zero I _).2 φ.property⟩ :=
  rfl

private theorem kerClass_surjective (n : ℕ) : Function.Surjective (kerClass I (M := M) n) :=
  fun x ↦ by
    obtain ⟨φ, rfl⟩ := mk_surjective I n x
    exact ⟨⟨φ.val, (mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 φ.property⟩, kerClass_apply I n _⟩

private theorem kerClass_zero_eq_zero_iff
    (φ : LinearMap.ker (mextDerivₗ I 0 : SmoothForm I M ℝ 0 →ₗ[ℝ] SmoothForm I M ℝ (0 + 1))) :
    kerClass I 0 φ = 0 ↔ φ.val = 0 := by
  rw [kerClass_apply, mk_eq_zero_iff, exactForms_zero, Submodule.mem_bot]

private theorem kerClass_succ_eq_zero_iff (n : ℕ) (φ : LinearMap.ker
      (mextDerivₗ I (n + 1) : SmoothForm I M ℝ (n + 1) →ₗ[ℝ] SmoothForm I M ℝ (n + 1 + 1))) :
    kerClass I (n + 1) φ = 0 ↔ ∃ ψ : SmoothForm I M ℝ n, mextDerivₗ I n ψ = φ.val := by
  rw [kerClass_apply, mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range]

end deRhamCohomology

namespace complexDeRhamCohomology

/-- The complex de Rham class of an element of the kernel of the exterior derivative. -/
private def kerClass (n : ℕ) :
    LinearMap.ker (mextDerivₗ I n : SmoothForm I M ℂ n →ₗ[ℝ] SmoothForm I M ℂ (n + 1)) →+
      complexDeRhamCohomology I M n :=
  AddMonoidHom.mk' (fun φ ↦ mk I n ⟨φ.val, (mem_complexClosedForms I _).2 φ.property⟩)
    fun _ _ ↦ by simp only [Submodule.coe_add, ← map_add, AddMemClass.mk_add_mk]

private theorem kerClass_apply (n : ℕ)
    (φ : LinearMap.ker (mextDerivₗ I n : SmoothForm I M ℂ n →ₗ[ℝ] SmoothForm I M ℂ (n + 1))) :
    kerClass I n φ = mk I n ⟨φ.val, (mem_complexClosedForms I _).2 φ.property⟩ :=
  rfl

private theorem kerClass_surjective (n : ℕ) : Function.Surjective (kerClass I (M := M) n) :=
  fun x ↦ by
    obtain ⟨φ, rfl⟩ := mk_surjective I n x
    exact ⟨⟨φ.val, (mem_complexClosedForms I _).1 φ.property⟩, kerClass_apply I n _⟩

private theorem kerClass_zero_eq_zero_iff
    (φ : LinearMap.ker (mextDerivₗ I 0 : SmoothForm I M ℂ 0 →ₗ[ℝ] SmoothForm I M ℂ (0 + 1))) :
    kerClass I 0 φ = 0 ↔ φ.val = 0 := by
  rw [kerClass_apply, mk_eq_zero_iff, complexExactForms_zero, Submodule.mem_bot]

private theorem kerClass_succ_eq_zero_iff (n : ℕ) (φ : LinearMap.ker
      (mextDerivₗ I (n + 1) : SmoothForm I M ℂ (n + 1) →ₗ[ℝ] SmoothForm I M ℂ (n + 1 + 1))) :
    kerClass I (n + 1) φ = 0 ↔ ∃ ψ : SmoothForm I M ℂ n, mextDerivₗ I n ψ = φ.val := by
  rw [kerClass_apply, mk_eq_zero_iff, complexExactForms_succ, LinearMap.mem_range]
  simp only [complexMextDerivₗ_apply]

end complexDeRhamCohomology

end KerClass

/-! ### The de Rham theorem -/

section DeRham

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

section Equiv

variable [HasSheafify (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0})]

namespace deRhamCohomology

/-- **The de Rham theorem.** On a finite-dimensional, Hausdorff and `σ`-compact smooth manifold `M`,
possibly with boundary or corners, de Rham cohomology is the cohomology of the constant sheaf `ℝ`:
`Hⁿ_dR(M) ≃ Hⁿ(M, ℝ)` for every `n`. The equivalence sends the de Rham class of a closed form to its
class `TauCeti.SmoothForm.sheafClass` in sheaf cohomology. -/
def sheafCohomologyEquiv (n : ℕ) : deRhamCohomology I M n ≃+
    Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of ℝ)) n :=
  SmoothForm.sheafClassEquiv I M ℝ (kerClass I) (kerClass_surjective I)
    (kerClass_zero_eq_zero_iff I) (kerClass_succ_eq_zero_iff I) n

/-- `TauCeti.deRhamCohomology.sheafCohomologyEquiv` sends the de Rham class of a closed form to its
class in sheaf cohomology. -/
@[simp]
theorem sheafCohomologyEquiv_mk (n : ℕ) (φ : closedForms I M n) :
    sheafCohomologyEquiv I n (mk I n φ) = SmoothForm.sheafClass I M ℝ n
      ⟨φ.val, (mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 φ.property⟩ := by
  rw [sheafCohomologyEquiv, ← SmoothForm.sheafClassEquiv_apply I M ℝ (kerClass I)
    (kerClass_surjective I) (kerClass_zero_eq_zero_iff I) (kerClass_succ_eq_zero_iff I),
    kerClass_apply]

/-- The inverse of `TauCeti.deRhamCohomology.sheafCohomologyEquiv` sends the class of a closed form
in sheaf cohomology to its de Rham class. -/
@[simp]
theorem sheafCohomologyEquiv_symm_sheafClass (n : ℕ)
    (φ : LinearMap.ker (mextDerivₗ I n : SmoothForm I M ℝ n →ₗ[ℝ] SmoothForm I M ℝ (n + 1))) :
    (sheafCohomologyEquiv I n).symm (SmoothForm.sheafClass I M ℝ n φ) =
      mk I n ⟨φ.val, (mem_closedForms_iff_mextDerivₗ_eq_zero I _).2 φ.property⟩ := by
  rw [AddEquiv.symm_apply_eq, sheafCohomologyEquiv_mk]

/-- Under the de Rham theorem, multiplication by a real number `r` on de Rham cohomology is the map
on sheaf cohomology induced by multiplication by `r` on the constant sheaf. -/
theorem sheafCohomologyEquiv_smul (n : ℕ) (r : ℝ) (c : deRhamCohomology I M n) :
    sheafCohomologyEquiv I n (r • c) = Sheaf.H.map
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom ℝ r))) n (sheafCohomologyEquiv I n c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective I n c
  rw [← map_smul, sheafCohomologyEquiv_mk, sheafCohomologyEquiv_mk]
  exact SmoothForm.sheafClass_smul I M r _

end deRhamCohomology

namespace complexDeRhamCohomology

/-- **The de Rham theorem with complex coefficients.** On a finite-dimensional, Hausdorff and
`σ`-compact smooth manifold `M`, possibly with boundary or corners, de Rham cohomology with complex
coefficients is the cohomology of the constant sheaf `ℂ`: `Hⁿ_dR(M; ℂ) ≃ Hⁿ(M, ℂ)` for every `n`.
The equivalence sends the de Rham class of a closed complex-valued form to its class
`TauCeti.SmoothForm.sheafClass` in sheaf cohomology. -/
def sheafCohomologyEquiv (n : ℕ) : complexDeRhamCohomology I M n ≃+
    Sheaf.H ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of ℂ)) n :=
  SmoothForm.sheafClassEquiv I M ℂ (kerClass I) (kerClass_surjective I)
    (kerClass_zero_eq_zero_iff I) (kerClass_succ_eq_zero_iff I) n

/-- `TauCeti.complexDeRhamCohomology.sheafCohomologyEquiv` sends the de Rham class of a closed
complex-valued form to its class in sheaf cohomology. -/
@[simp]
theorem sheafCohomologyEquiv_mk (n : ℕ) (φ : complexClosedForms I M n) :
    sheafCohomologyEquiv I n (mk I n φ) =
      SmoothForm.sheafClass I M ℂ n ⟨φ.val, (mem_complexClosedForms I _).1 φ.property⟩ := by
  rw [sheafCohomologyEquiv, ← SmoothForm.sheafClassEquiv_apply I M ℂ (kerClass I)
    (kerClass_surjective I) (kerClass_zero_eq_zero_iff I) (kerClass_succ_eq_zero_iff I),
    kerClass_apply]

/-- The inverse of `TauCeti.complexDeRhamCohomology.sheafCohomologyEquiv` sends the class of a
closed complex-valued form in sheaf cohomology to its de Rham class. -/
@[simp]
theorem sheafCohomologyEquiv_symm_sheafClass (n : ℕ)
    (φ : LinearMap.ker (mextDerivₗ I n : SmoothForm I M ℂ n →ₗ[ℝ] SmoothForm I M ℂ (n + 1))) :
    (sheafCohomologyEquiv I n).symm (SmoothForm.sheafClass I M ℂ n φ) =
      mk I n ⟨φ.val, (mem_complexClosedForms I _).2 φ.property⟩ := by
  rw [AddEquiv.symm_apply_eq, sheafCohomologyEquiv_mk]

/-- Under the de Rham theorem with complex coefficients, multiplication by a complex number `z` on
de Rham cohomology is the map on sheaf cohomology induced by multiplication by `z` on the constant
sheaf. -/
theorem sheafCohomologyEquiv_smul (n : ℕ) (z : ℂ) (c : complexDeRhamCohomology I M n) :
    sheafCohomologyEquiv I n (z • c) = Sheaf.H.map
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom ℂ z))) n (sheafCohomologyEquiv I n c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective I n c
  rw [← map_smul, sheafCohomologyEquiv_mk, sheafCohomologyEquiv_mk]
  exact SmoothForm.sheafClass_smul I M z _

/-- The comparisons with real and with complex coefficients agree: including real into complex de
Rham cohomology is the map `Hⁿ(M, ℝ) → Hⁿ(M, ℂ)` induced by the inclusion of constants. -/
theorem sheafCohomologyEquiv_ofReal (n : ℕ) (c : deRhamCohomology I M n) :
    sheafCohomologyEquiv I n (ofReal I n c) = Sheaf.H.map
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom (Complex.ofRealCLM : ℝ →+ ℂ))) n
          (deRhamCohomology.sheafCohomologyEquiv I n c) := by
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I n c
  rw [ofReal_mk, sheafCohomologyEquiv_mk, deRhamCohomology.sheafCohomologyEquiv_mk]
  simp only [closedForms.coe_ofReal]
  exact SmoothForm.sheafClass_mapCoeff I M Complex.ofRealCLM
    ((mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 α.property)

end complexDeRhamCohomology

end Equiv

/-! ### Naturality of the de Rham theorem in smooth maps -/

variable {I} {E' : Type} {H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **The de Rham theorem is natural in smooth maps**: the pullback of de Rham classes along a
smooth map `f : M → N` corresponds to the pullback `f^* : Hⁿ(N, ℝ) → Hⁿ(M, ℝ)` on sheaf
cohomology. -/
theorem deRhamCohomology.sheafCohomologyEquiv_map {f : M → N} (hf : ContMDiff I I' ∞ f) (n : ℕ)
    (c : deRhamCohomology I' N n) :
    sheafCohomologyEquiv I n (map f hf n c) =
      (TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComap
        ((TopCat.ofHom ⟨f, hf.continuous⟩).constantSheafComap (AddCommGrpCat.of ℝ)) n
        (sheafCohomologyEquiv I' n c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective I' n c
  rw [map_mk, sheafCohomologyEquiv_mk, sheafCohomologyEquiv_mk]
  simp only [closedForms.coe_mpullback]
  exact SmoothForm.sheafClass_mpullback hf
    ((mem_closedForms_iff_mextDerivₗ_eq_zero I' _).1 φ.property)

/-- **The de Rham theorem with complex coefficients is natural in smooth maps**: the pullback of
complex de Rham classes along a smooth map `f : M → N` corresponds to the pullback
`f^* : Hⁿ(N, ℂ) → Hⁿ(M, ℂ)` on sheaf cohomology. -/
theorem complexDeRhamCohomology.sheafCohomologyEquiv_map {f : M → N} (hf : ContMDiff I I' ∞ f)
    (n : ℕ) (c : complexDeRhamCohomology I' N n) :
    sheafCohomologyEquiv I n (map f hf n c) =
      (TopCat.ofHom ⟨f, hf.continuous⟩).cohomologyComap
        ((TopCat.ofHom ⟨f, hf.continuous⟩).constantSheafComap (AddCommGrpCat.of ℂ)) n
        (sheafCohomologyEquiv I' n c) := by
  obtain ⟨φ, rfl⟩ := mk_surjective I' n c
  rw [map_mk, sheafCohomologyEquiv_mk, sheafCohomologyEquiv_mk]
  simp only [complexClosedForms.coe_mpullback]
  exact SmoothForm.sheafClass_mpullback hf ((mem_complexClosedForms I' _).1 φ.property)

end DeRham

end TauCeti

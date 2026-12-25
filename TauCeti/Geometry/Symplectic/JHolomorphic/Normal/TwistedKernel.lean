/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.SignTwisted
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Algebra.Order.Ring.Square

/-!
# Twisted kernels of the normal operator of a torus on its double covers

Let `C = ℂ ⧸ Λ` be an embedded pseudoholomorphic torus in a symplectic four-manifold. In a
`Λ`-periodic unitary frame of its normal line, the normal Cauchy–Riemann operator of `C` reads
`D v = ∂bar v + ν v + μ conj v` with `Λ`-periodic coefficients `ν` and `μ`. Its real-differentiable
solutions `v : ℂ → ℂ` form the real subspace `TauCeti.cauchyRiemannKernel ν μ`. In Taubes's count of
pseudoholomorphic curves, a square-zero torus is labelled by its normal operator twisted by each of
its four real flat sign lines `χ : Λ → ZMod 2`: the operator `D` acting on the maps twisted by `χ`
(`TauCeti.signTwisted`), with `v (z + ω) = (-1) ^ χ ω v z`. Its double covers carry the multiply
covered tori.

Translations by `Λ` preserve the solutions (`TauCeti.translate_mem_cauchyRiemannKernel`) and
their `C¹` elements (`TauCeti.contDiffCauchyRiemannKernel`,
`TauCeti.translate_mem_contDiffCauchyRiemannKernel`). So the splitting of twisted maps on double
covers of `TauCeti.Algebra.Module.SignTwisted` applies to them. For a nonzero sign character `ι`,
defining the double cover `ℂ ⧸ ker ι` of `C`, and every sign character `χ`:

* the solutions on the double cover twisted by the restriction of `χ` are the sums of solutions on
  `C` twisted by `χ` and by `χ + ι`
  (`TauCeti.signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_sup`);
  together with `TauCeti.disjoint_signTwisted_add` this sum is direct, so the kernel of the twisted
  operator of the double cover is the direct sum of the kernels of two twisted operators of `C`;
* hence the twisted operator of the double cover has no kernel exactly when the operators of `C`
  twisted by `χ` and by `χ + ι` have none
  (`TauCeti.signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff`);
* the untwisted operator on the four-fold cover cut out by `ι` and a second sign character `κ` not
  vanishing on `ker ι`, which is `ℂ ⧸ 2Λ` for a lattice, has no kernel exactly when none of the four
  twisted operators of `C` has
  (`TauCeti.signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff`).

So for the sign characters of a double cover of `C` that are restrictions of sign characters of
`C`, whether the twisted operators have kernels is decided by the twisted operators of `C`. The
kernels here are those of `D` on real-differentiable maps of the plane; the Fredholm realizations,
the determinant lines and their orientations, which give the labels themselves, are separate.

An affine change of variable `z ↦ b + a z` carries the solutions for `ν` and `μ` to the solutions
for the coefficients `conj a ν (b + a z)` and `conj a μ (b + a z)`
(`TauCeti.comp_affine_mem_cauchyRiemannKernel`,
`TauCeti.comp_affine_mem_contDiffCauchyRiemannKernel`).

Every other sign character `φ` of `ker ι` has `φ (ω₀ + ω₀) = 1` for `ι ω₀ = 1`
(`AddMonoidHom.exists_domRestrict_ker_eq_iff_zmod_two`), and the translation by `ω₀` squares to
`-1` on the solutions twisted by `φ` (`TauCeti.signTwistedTranslate_mul_self`). So these solutions
carry a complex structure and form a real space of even dimension
(`TauCeti.even_finrank_signTwisted_domRestrict_ker_inf_cauchyRiemannKernel`; an
infinite-dimensional space has `finrank` zero). The Fredholm realizations of these twists have
kernels of even dimension on the double cover, and on every finite cover
(`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

open ComplexConjugate

namespace TauCeti

/-- The **solutions of the normal Cauchy–Riemann equation** `D v = ∂bar v + ν v + μ conj v = 0`:
the real-differentiable maps `v : ℂ → ℂ` on the plane with `∂bar v + ν v + μ conj v = 0`, for
arbitrary coefficients `ν` and `μ`. It is a real subspace, since `D` is real linear. For
`Λ`-periodic `ν` and `μ`, its intersection with `TauCeti.signTwisted ℝ Λ.subtype χ` is the kernel
of the normal operator of the torus `ℂ ⧸ Λ` twisted by `χ`. -/
def cauchyRiemannKernel (ν μ : ℂ → ℂ) : Submodule ℝ (ℂ → ℂ) where
  carrier := {v | Differentiable ℝ v ∧
    ∀ z, conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0}
  add_mem' {v w} hv hw := ⟨hv.1.add hw.1, fun z ↦ by
    rw [conjWirtingerDeriv_add (hv.1 z) (hw.1 z), add_apply, Pi.add_apply,
      map_add]
    linear_combination hv.2 z + hw.2 z⟩
  zero_mem' := ⟨differentiable_const 0, fun z ↦ by
    simp [Pi.zero_def]⟩
  smul_mem' c v hv := ⟨hv.1.const_smul c, fun z ↦ by
    have hcv : c • v = (c : ℂ) • v := funext fun _ ↦ (Complex.coe_smul _ _).symm
    rw [hcv, conjWirtingerDeriv_const_smul, smul_apply, Pi.smul_apply]
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    linear_combination (c : ℂ) * hv.2 z⟩

variable {ν μ : ℂ → ℂ} {v : ℂ → ℂ}

@[simp]
theorem mem_cauchyRiemannKernel : v ∈ cauchyRiemannKernel ν μ ↔ Differentiable ℝ v ∧
    ∀ z, conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0 :=
  Iff.rfl

/-- **Translation invariance.** If the coefficients `ν` and `μ` are invariant under the
translation by `ω`, then so is the kernel of `D`. -/
theorem translate_mem_cauchyRiemannKernel {ω : ℂ} (hν : ∀ z, ν (z + ω) = ν z)
    (hμ : ∀ z, μ (z + ω) = μ z) (hv : v ∈ cauchyRiemannKernel ν μ) :
    (fun z ↦ v (z + ω)) ∈ cauchyRiemannKernel ν μ := by
  refine ⟨hv.1.comp (differentiable_id.add_const ω), fun z ↦ ?_⟩
  rw [conjWirtingerDeriv_comp_add_right, ← hν z, ← hμ z]
  exact hv.2 (z + ω)

/-- **Affine change of variable.** If `v` solves `∂bar v + ν v + μ conj v = 0`, then
`z ↦ v (b + a z)` solves the equation with the coefficients `conj a ν (b + a z)` and
`conj a μ (b + a z)`, since `∂bar` of the composite is `conj a` times `∂bar v` at `b + a z`. -/
theorem comp_affine_mem_cauchyRiemannKernel {a b : ℂ} (hv : v ∈ cauchyRiemannKernel ν μ) :
    (fun z ↦ v (b + a * z)) ∈
      cauchyRiemannKernel (fun z ↦ conj a * ν (b + a * z)) (fun z ↦ conj a * μ (b + a * z)) := by
  obtain ⟨hvd, hv⟩ := hv
  have hd (z : ℂ) : HasDerivAt (fun z : ℂ ↦ b + a * z) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_add b
  refine ⟨fun z ↦ (hvd _).comp z ((hd z).differentiableAt.restrictScalars ℝ), fun z ↦ ?_⟩
  have h : conjWirtingerDeriv (fun z ↦ v (b + a * z)) z 1 =
      conj a * conjWirtingerDeriv v (b + a * z) 1 := by
    have h := conjWirtingerDeriv_comp_eq_conj_smul (hvd _) (hd z)
    rw [Function.comp_def] at h
    rw [h, smul_apply, smul_eq_mul]
  rw [h]
  linear_combination conj a * hv (b + a * z)

/-- The **`C¹` solutions of the normal Cauchy–Riemann equation**
`∂bar v + ν v + μ conj v = 0` on the plane: the continuously differentiable elements of
`TauCeti.cauchyRiemannKernel ν μ`. Lifts of sections of the trivial line over a torus `ℂ ⧸ Λ` in the
kernel of a Fredholm realization of the operator are exactly its `Λ`-periodic elements
(`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`). -/
def contDiffCauchyRiemannKernel (ν μ : ℂ → ℂ) : Submodule ℝ (ℂ → ℂ) where
  carrier := {v | v ∈ cauchyRiemannKernel ν μ ∧ ContDiff ℝ 1 v}
  add_mem' hv hw := ⟨add_mem hv.1 hw.1, hv.2.add hw.2⟩
  zero_mem' := ⟨zero_mem _, contDiff_zero_fun⟩
  smul_mem' c _ hv := ⟨Submodule.smul_mem _ c hv.1, hv.2.const_smul c⟩

@[simp]
theorem mem_contDiffCauchyRiemannKernel :
    v ∈ contDiffCauchyRiemannKernel ν μ ↔ v ∈ cauchyRiemannKernel ν μ ∧ ContDiff ℝ 1 v :=
  Iff.rfl

/-- **Translation invariance.** If the coefficients `ν` and `μ` are invariant under the
translation by `a`, then so are the `C¹` solutions of `D`. -/
theorem translate_mem_contDiffCauchyRiemannKernel {a : ℂ} (hν : ∀ z, ν (z + a) = ν z)
    (hμ : ∀ z, μ (z + a) = μ z) (hv : v ∈ contDiffCauchyRiemannKernel ν μ) :
    (fun z ↦ v (z + a)) ∈ contDiffCauchyRiemannKernel ν μ :=
  ⟨translate_mem_cauchyRiemannKernel hν hμ hv.1, hv.2.comp (contDiff_id.add contDiff_const)⟩

/-- **Affine change of variable.** If `v` is a `C¹` solution of `∂bar v + ν v + μ conj v = 0`,
then `z ↦ v (b + a z)` is a `C¹` solution of the equation with the coefficients
`conj a ν (b + a z)` and `conj a μ (b + a z)`. -/
theorem comp_affine_mem_contDiffCauchyRiemannKernel {a b : ℂ}
    (hv : v ∈ contDiffCauchyRiemannKernel ν μ) :
    (fun z ↦ v (b + a * z)) ∈ contDiffCauchyRiemannKernel (fun z ↦ conj a * ν (b + a * z))
      (fun z ↦ conj a * μ (b + a * z)) :=
  ⟨comp_affine_mem_cauchyRiemannKernel hv.1,
    hv.2.comp (contDiff_const.add (contDiff_const.mul contDiff_id))⟩

/-- The `C¹` solutions of an operator whose coefficients are lifted from `ℂ ⧸ Λ` are invariant
under the translations by `Λ`. -/
theorem translate_mem_contDiffCauchyRiemannKernel_quotientMk {Λ : AddSubgroup ℂ}
    (ν μ : ℂ ⧸ Λ → ℂ) (g : Λ) {v : ℂ → ℂ}
    (hv : v ∈ contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) :
    (fun z ↦ v (z + Λ.subtype g)) ∈
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) :=
  translate_mem_contDiffCauchyRiemannKernel
    (fun z ↦ by rw [AddSubgroup.coe_subtype, QuotientAddGroup.mk_add_of_mem z g.property])
    (fun z ↦ by rw [AddSubgroup.coe_subtype, QuotientAddGroup.mk_add_of_mem z g.property]) hv

variable {Λ : AddSubgroup ℂ} {ι χ κ : Λ →+ ZMod 2}

/-- **Twisted solutions on a double cover.** For `Λ`-periodic coefficients and a sign character
`ι`, the solutions of `D v = 0` twisted along `ker ι` by the restriction of `χ` are the
sums of solutions twisted by `χ` and by `χ + ι` along `Λ`. -/
theorem signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_sup
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z) :
    signTwisted ℝ (Λ.subtype.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓ cauchyRiemannKernel ν μ =
      signTwisted ℝ Λ.subtype χ ⊓ cauchyRiemannKernel ν μ ⊔
        signTwisted ℝ Λ.subtype (χ + ι) ⊓ cauchyRiemannKernel ν μ :=
  signTwisted_domRestrict_ker_inf_eq_sup fun ω _ ↦
    translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)

/-- **Nondegeneracy on a double cover.** For `Λ`-periodic coefficients and a sign character `ι`,
the operator `D` twisted along `ker ι` by the restriction of `χ` has no nonzero
solution exactly when `D` twisted by `χ` and `D` twisted by `χ + ι` have none. -/
theorem signTwisted_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z) :
    signTwisted ℝ (Λ.subtype.domRestrict ι.ker) (χ.domRestrict ι.ker) ⊓
        cauchyRiemannKernel ν μ = ⊥ ↔
      signTwisted ℝ Λ.subtype χ ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
        signTwisted ℝ Λ.subtype (χ + ι) ⊓ cauchyRiemannKernel ν μ = ⊥ :=
  signTwisted_domRestrict_ker_inf_eq_bot_iff fun ω _ ↦
    translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)

/-- **Nondegeneracy on the four-fold cover.** For `Λ`-periodic coefficients and sign characters
`ι` and `κ`, the operator `D` on the cover cut out by the kernel of the restriction of `κ` to
`ker ι` has no nonzero periodic solution exactly when none of the four operators of the torus
twisted by `0`, `ι`, `κ` and `κ + ι` has a nonzero solution. When `ι ≠ 0` and `κ` does not vanish
on `ker ι`, for a lattice `Λ` of rank two, these are its four sign characters and the cover is
`ℂ ⧸ 2Λ`. -/
theorem signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_cauchyRiemannKernel_eq_bot_iff
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z) :
    signTwisted ℝ ((Λ.subtype.domRestrict ι.ker).domRestrict (κ.domRestrict ι.ker).ker) 0 ⊓
        cauchyRiemannKernel ν μ = ⊥ ↔
      signTwisted ℝ Λ.subtype 0 ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
        signTwisted ℝ Λ.subtype ι ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
          signTwisted ℝ Λ.subtype κ ⊓ cauchyRiemannKernel ν μ = ⊥ ∧
            signTwisted ℝ Λ.subtype (κ + ι) ⊓ cauchyRiemannKernel ν μ = ⊥ :=
  signTwisted_zero_domRestrict_ker_domRestrict_ker_inf_eq_bot_iff fun ω _ ↦
    translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)

/-- **Even dimension for sign characters of a double cover not pulled back from the torus.** For
`Λ`-periodic coefficients, a sign character `ι` of `Λ` and a sign character `φ` of `ker ι` that is
not the restriction of a sign character of `Λ`, the solutions of `D v = 0` twisted along `ker ι` by
`φ` form a real space of even dimension: the translation by any `ω₀ ∈ Λ` with `ι ω₀ = 1` is a
complex structure on it (`TauCeti.signTwistedTranslate_mul_self`). (An infinite-dimensional space
has `finrank` zero.) -/
theorem even_finrank_signTwisted_domRestrict_ker_inf_cauchyRiemannKernel {φ : ι.ker →+ ZMod 2}
    (hν : ∀ ω ∈ Λ, ∀ z, ν (z + ω) = ν z) (hμ : ∀ ω ∈ Λ, ∀ z, μ (z + ω) = μ z)
    (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict ι.ker ≠ φ) :
    Even (Module.finrank ℝ
      ↥(signTwisted ℝ (Λ.subtype.domRestrict ι.ker) φ ⊓ cauchyRiemannKernel ν μ)) :=
  even_finrank_signTwisted_domRestrict_ker_inf not_isSquare_neg_one
    (fun ω _ ↦ translate_mem_cauchyRiemannKernel (hν ω ω.property) (hμ ω ω.property)) hφ

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.QuasiReflection
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Cut Levi elements fix functions invariant under the unipotent radicals

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames
(`TauCeti.FramedHermitianSpace`) and `D` a rational isotropic splitting of `V` over `V₀` along one
hyperbolic plane. For a set `S` of finite places stable under conjugation, the **cut** of an
element of the adelic unitary group `G(V)` along `S` is the element with the same components at
the places of `S` and `1` at all other places, archimedean or finite
(`TauCeti.finiteAdelicUnitaryGroup.cut`).

Let `f` be a function on `G(V)` that left translation by the adelic unipotent elements of `D` and
of the swapped splitting `D.swap` leaves unchanged. Then for every rational point `γ` of `U(V₀)`
there is `t ∈ GL_1(E)` such that left translation by the cut along `S` of the Levi element
`m(t, γ)` leaves `f` unchanged. The cut of an adelic unipotent element is again one
(`TauCeti.IsotropicSplitting.cut_finitePart_adelicUnipotent`), the Levi element of a
quasi-reflection is a product of rational unipotent elements of `D` and `D.swap`
(`TauCeti.IsotropicSplitting.exists_levi_quasiReflection_eq`), and quasi-reflections generate
`U(V₀)(E)` (`Matrix.unitaryGroupOf.eq_top_of_quasiReflection_mem`).

## Main results

* `TauCeti.IsotropicSplitting.val_unipotent_smul_smul`: cutting a unipotent element `n(c, b)` along
  a self-adjoint idempotent scalar `e` gives `n(e c, e b)`.
* `TauCeti.IsotropicSplitting.cut_finitePart_adelicUnipotent`: the cut along `S` of an adelic
  unipotent element is an adelic unipotent element.
* `TauCeti.IsotropicSplitting.exists_forall_apply_cut_levi_mul_eq`: cut rational Levi elements fix
  every function invariant under the unipotent elements of `D` and `D.swap`.

## Attribution

Adapted from `New.Exchange.exists_torus_mul_rational_fixes` in
`src/Lib/SiegelWeil/Formula/StrongApproximation.lean` and `New.Exchange.closurePart` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the invariance is assumed under the
radicals of all splittings and the torus part is adelic; here only `D` and `D.swap` are used and
the torus part is rational.

## References

* M. Kneser, *Starke Approximation in algebraischen Gruppen I*, J. reine angew. Math. 218 (1965).
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

/-! ### Cutting unipotent elements along an idempotent -/

section Idempotent

variable {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] {j : Rˣ}
  (hj : star (j : R) = -j) {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}

/-- **Cutting a unipotent element along an idempotent.** For a self-adjoint idempotent `e`, the
unipotent element `n(e c, e b)` is `e n(c, b) + (1 - e) 1`. -/
theorem val_unipotent_smul_smul (D : IsotropicSplitting A A₀ p) {e : R} (he : IsIdempotentElem e)
    (hse : star e = e) (c : Matrix n₀ p R) (b : Matrix p p R) :
    ((D.unipotent hj (e • c) (e • b) : GL n R) : Matrix n n R) =
      e • ((D.unipotent hj c b : GL n R) : Matrix n n R) + (1 - e) • 1 := by
  simp only [val_unipotent, conjTranspose_smul, hse, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    he.eq, Matrix.mul_add, Matrix.add_mul, smul_add]
  module

end Idempotent

/-! ### Cut Levi elements -/

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {j : Eˣ} (hj : star (j : E) = -j)

/-- **The cut of an adelic unipotent element** along a conjugation-stable set `S` of finite places
is the adelic unipotent element with archimedean parameters `0` and finite parameters multiplied by
the indicator `e_S` of `S`. -/
theorem cut_finitePart_adelicUnipotent {p : Type*} [Fintype p] [DecidableEq p]
    (D : IsotropicSplitting V.gram V₀.gram p) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : conjPlace ⁻¹' S = S) (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.cut E n S hS
        (adelicUnitaryGroup.finitePart E s (D.adelicUnipotent hj c b))) =
      D.adelicUnipotent hj (0, FiniteAdeleRing.indicatorOne (K := E) S • c.2)
        (0, FiniteAdeleRing.indicatorOne (K := E) S • b.2) := by
  refine Subtype.ext (Prod.ext ?_ (Units.ext ?_))
  · simp [unipotent_zero_zero]
  · rw [adelicUnitaryGroup.coe_ofFinite, finiteAdelicUnitaryGroup.val_cut,
      adelicUnitaryGroup.coe_finitePart, adelicUnipotent_snd, adelicUnipotent_snd,
      val_unipotent_smul_smul _ _ (FiniteAdeleRing.isIdempotentElem_indicatorOne S)
        (by rw [FiniteAdeleRing.star_indicatorOne, hS])]

/-- **Cut Levi elements fix functions invariant under the unipotent radicals.** Let `D` split a
hyperbolic plane off `V` with complement `V₀`, and let `f` be a function on `G(V)` such that left
translation by the adelic unipotent elements of `D` and of `D.swap` leaves `f` unchanged. Then for
every conjugation-stable set `S` of finite places and every rational point `γ` of `U(V₀)` there is
`t ∈ GL_1(E)` such that left translation by the cut along `S` of the Levi element `m(t, γ)` leaves
`f` unchanged. -/
theorem exists_forall_apply_cut_levi_mul_eq (D : IsotropicSplitting V.gram V₀.gram Unit)
    {X : Type*} {f : adelicUnitaryGroup E s → X}
    (hf : ∀ c b g, f (D.adelicUnipotent hj c b * g) = f g)
    (hf' : ∀ c b g, f (D.swap.adelicUnipotent hj c b * g) = f g)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (γ : unitaryGroupOf V₀.gram) :
    ∃ t : GL Unit E, ∀ g, f (adelicUnitaryGroup.ofFinite E s
      (finiteAdelicUnitaryGroup.cut E n S hS (V.finiteRationalEmbedding (D.levi (t, γ)))) * g) =
        f g := by
  -- The elements of `G(V)` by which left translation fixes `f`.
  let fix : Subgroup (adelicUnitaryGroup E s) :=
    { carrier := {x | ∀ g, f (x * g) = f g}
      mul_mem' := fun ha hb g ↦ by rw [mul_assoc, ha, hb]
      one_mem' := fun g ↦ by rw [one_mul]
      inv_mem' := fun ha g ↦ by rw [← ha, mul_inv_cancel_left] }
  -- Cutting rational points along `S`.
  let φ : unitaryGroupOf V.gram →* adelicUnitaryGroup E s :=
    (adelicUnitaryGroup.ofFinite E s).comp
      ((finiteAdelicUnitaryGroup.cut E n S hS).comp V.finiteRationalEmbedding)
  -- Cut rational unipotent elements of `D` and `D.swap` fix `f`.
  have hmem (D' : IsotropicSplitting V.gram V₀.gram Unit)
      (hD' : ∀ c b g, f (D'.adelicUnipotent hj c b * g) = f g) (c : Matrix n₀ Unit E)
      (b : Matrix Unit Unit E) : D'.unipotent hj c b ∈ fix.comap φ := by
    simp only [Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply, φ,
      ← FramedHermitianSpace.finitePart_rationalEmbedding,
      ← adelicUnipotent_eq_rationalEmbedding, cut_finitePart_adelicUnipotent]
    exact hD' _ _
  -- The rational points of `U(V₀)` with a Levi lift whose cut fixes `f` form a subgroup containing
  -- the quasi-reflections, so they are all of `U(V₀)`.
  let Γ : Subgroup (unitaryGroupOf V₀.gram) := ((fix.comap φ).comap D.levi).map (MonoidHom.snd ..)
  have hΓ : Γ = ⊤ := by
    refine unitaryGroupOf.eq_top_of_quasiReflection_mem
      (TauCeti.NumberField.IsCMField.exists_star_ne_self (K := E)) D.isHermitian_core
      V₀.isUnit_gram fun v σ hσ ↦ ?_
    obtain ⟨t, c, c₁, c₃, b, b₁, b₂, b₃, h⟩ := D.exists_levi_quasiReflection_eq hj v σ hσ
    refine ⟨(t, _), ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, h]
    exact mul_mem (mul_mem (mul_mem (hmem D hf c b) (hmem D.swap hf' c₁ b₁)) (hmem D hf 0 b₂))
      (hmem D.swap hf' c₃ b₃)
  obtain ⟨⟨t, γ'⟩, ht, rfl⟩ := hΓ ▸ Subgroup.mem_top γ
  exact ⟨t, ht⟩

end IsotropicSplitting

end TauCeti

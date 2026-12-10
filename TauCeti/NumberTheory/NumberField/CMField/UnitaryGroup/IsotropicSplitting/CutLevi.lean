/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Support
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.QuasiReflection

/-!
# Rational Levi lifts whose cuts fix functions invariant under the unipotent radicals

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames
(`TauCeti.FramedHermitianSpace`) and `D` a rational isotropic splitting of `V` over `V₀` along one
hyperbolic plane. For a set `S` of finite places stable under conjugation, the **cut**
`TauCeti.adelicUnitaryGroup.cut E s S hS g` of an element `g` of the adelic unitary group `G(V)`
along `S` is the element with the same components at the places of `S` and `1` at all other
places, archimedean or finite.

Let `f` be a function on `G(V)` that left translation by the finite adelic unipotent elements of
`D` and of the swapped splitting `D.swap`, those with archimedean parameters `0`, leaves
unchanged. Then every rational point `γ` of `U(V₀)` has a rational Levi lift `m(t, γ)`, with
`t ∈ GL_1(E)` depending on `f`, such that for every such `S` left translation by the cut of
`m(t, γ)` along `S` leaves `f` unchanged. The cut of an adelic unipotent element is a finite one
(`TauCeti.IsotropicSplitting.cut_adelicUnipotent`), so the elements of `U(V)(E)` whose cuts fix `f`
form a subgroup containing the rational unipotent elements of `D` and of `D.swap`; every element
of `U(V₀)(E)` has a Levi lift in such a subgroup
(`TauCeti.IsotropicSplitting.exists_levi_mem_of_unipotent_mem`, by Witt's theorem).

## Main results

* `TauCeti.IsotropicSplitting.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq`: for each
  function `f` invariant under the finite adelic unipotent elements of `D` and `D.swap` and each
  rational point `γ` of `U(V₀)`, there is a rational Levi lift `m(t, γ)` that fixes `f` after every
  conjugation-stable cut.

## Attribution

Adapted from `New.Exchange.exists_torus_mul_rational_fixes` in
`src/Lib/SiegelWeil/Formula/StrongApproximation.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the invariance is assumed under the
radicals of all splittings and the torus part is adelic; here only the finite adelic unipotent
elements of `D` and `D.swap` are used and the torus part is rational and independent of the cut.

## References

* M. Kneser, *Starke Approximation in algebraischen Gruppen I*, J. reine angew. Math. 218 (1965).
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {j : Eˣ} (hj : star (j : E) = -j)

/-- **Rational Levi lifts whose cuts fix functions invariant under the unipotent radicals.** Let
`D` split a hyperbolic plane off `V` with complement `V₀`, and let `f` be a function on `G(V)` such
that left translation by the finite adelic unipotent elements of `D` and of `D.swap`, those with
archimedean parameters `0`, leaves `f` unchanged. Then every rational point `γ` of `U(V₀)` has a
Levi lift `m(t, γ)`, with `t ∈ GL_1(E)`, such that for every conjugation-stable set `S` of finite
places left translation by the cut of `m(t, γ)` along `S` leaves `f` unchanged. -/
theorem exists_forall_apply_cut_rationalEmbedding_levi_mul_eq
    (D : IsotropicSplitting V.gram V₀.gram Unit) {X : Type*} {f : adelicUnitaryGroup E s → X}
    (hf : ∀ c b g, f (D.adelicUnipotent hj (0, c) (0, b) * g) = f g)
    (hf' : ∀ c b g, f (D.swap.adelicUnipotent hj (0, c) (0, b) * g) = f g)
    (γ : unitaryGroupOf V₀.gram) :
    ∃ t : GL Unit E, ∀ (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) g,
      f (adelicUnitaryGroup.cut E s S hS (V.rationalEmbedding (D.levi (t, γ))) * g) = f g := by
  -- Left translation by `x` is the action of `DomMulAct.mk x` on `f` by precomposition. As `mk`
  -- reverses products, `x ↦ op (mk x)` is a homomorphism to `(DomMulAct G(V))ᵐᵒᵖ`.
  let opMk : adelicUnitaryGroup E s →* (DomMulAct (adelicUnitaryGroup E s))ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (DomMulAct.mk x)
      map_one' := by rw [DomMulAct.mk_one, MulOpposite.op_one]
      map_mul' := fun a b ↦ by rw [DomMulAct.mk_mul, MulOpposite.op_mul] }
  -- The elements of `G(V)` by which left translation fixes `f`: the preimage of the stabilizer of
  -- `f` in `DomMulAct G(V)`.
  let fix : Subgroup (adelicUnitaryGroup E s) :=
    (MulAction.stabilizer (DomMulAct (adelicUnitaryGroup E s)) f).op.comap opMk
  have mem_fix {x : adelicUnitaryGroup E s} : x ∈ fix ↔ ∀ g, f (x * g) = f g := by
    simp only [fix, opMk, Subgroup.mem_comap, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.mem_op,
      MulOpposite.unop_op, MulAction.mem_stabilizer_iff, funext_iff, DomMulAct.smul_apply,
      Equiv.symm_apply_apply, smul_eq_mul]
  -- Cutting rational points along `S`.
  let φ (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) :
      unitaryGroupOf V.gram →* adelicUnitaryGroup E s :=
    (adelicUnitaryGroup.cut E s S hS).comp V.rationalEmbedding
  -- The rational points whose cuts along every `S` fix `f`.
  let H : Subgroup (unitaryGroupOf V.gram) := ⨅ (S) (hS : conjPlace ⁻¹' S = S), fix.comap (φ S hS)
  -- Rational unipotent elements of `D` and `D.swap` lie in `H`: their cuts are finite adelic
  -- unipotent elements.
  have hmem (D' : IsotropicSplitting V.gram V₀.gram Unit)
      (hD' : ∀ c b g, f (D'.adelicUnipotent hj (0, c) (0, b) * g) = f g) (c : Matrix n₀ Unit E)
      (b : Matrix Unit Unit E) : D'.unipotent hj c b ∈ H := by
    simp only [H, Subgroup.mem_iInf, Subgroup.mem_comap, mem_fix]
    intro S hS
    simp only [φ, MonoidHom.comp_apply, ← adelicUnipotent_eq_rationalEmbedding,
      cut_adelicUnipotent]
    exact hD' _ _
  obtain ⟨t, ht⟩ := D.exists_levi_mem_of_unipotent_mem hj (hmem D hf) (hmem D.swap hf') γ
  refine ⟨t, fun S hS ↦ ?_⟩
  simp only [H, Subgroup.mem_iInf, Subgroup.mem_comap, mem_fix] at ht
  simpa only [φ, MonoidHom.comp_apply] using ht S hS

end IsotropicSplitting

end TauCeti

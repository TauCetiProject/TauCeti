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
hyperbolic plane. For a set `S` of finite places stable under conjugation, the **cut** of an
element of the adelic unitary group `G(V)` along `S` is the element with the same components at
the places of `S` and `1` at all other places, archimedean or finite: the composition of
`TauCeti.adelicUnitaryGroup.finitePart`, `TauCeti.finiteAdelicUnitaryGroup.cut` and
`TauCeti.adelicUnitaryGroup.ofFinite`.

Let `f` be a function on `G(V)` that left translation by the adelic unipotent elements of `D` and
of the swapped splitting `D.swap` leaves unchanged. Then every rational point `γ` of `U(V₀)` has a
rational Levi lift `m(t, γ)`, with `t ∈ GL_1(E)`, such that for every such `S` left translation by
the cut of `m(t, γ)` along `S` leaves `f` unchanged. The cut of an adelic unipotent element is
again one (`TauCeti.IsotropicSplitting.ofFinite_cut_finitePart_adelicUnipotent`), so the elements
of `U(V)(E)` whose cuts fix `f` form a subgroup containing the rational unipotent elements of `D`
and of `D.swap`; every element of `U(V₀)(E)` has a Levi lift in such a subgroup
(`TauCeti.IsotropicSplitting.exists_levi_mem_of_unipotent_mem`, by Witt's theorem).

## Main results

* `TauCeti.IsotropicSplitting.exists_forall_apply_ofFinite_cut_finiteRationalEmbedding_levi_mul_eq`:
  every rational point `γ` of `U(V₀)` has a rational Levi lift whose cuts fix every function
  invariant under the unipotent elements of `D` and `D.swap`.

## Attribution

Adapted from `New.Exchange.exists_torus_mul_rational_fixes` in
`src/Lib/SiegelWeil/Formula/StrongApproximation.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the invariance is assumed under the
radicals of all splittings and the torus part is adelic; here only `D` and `D.swap` are used and
the torus part is rational and independent of the cut.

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
that left translation by the adelic unipotent elements of `D` and of `D.swap` leaves `f` unchanged.
Then every rational point `γ` of `U(V₀)` has a Levi lift `m(t, γ)`, with `t ∈ GL_1(E)`, such that
for every conjugation-stable set `S` of finite places left translation by the cut of `m(t, γ)`
along `S` leaves `f` unchanged. -/
theorem exists_forall_apply_ofFinite_cut_finiteRationalEmbedding_levi_mul_eq
    (D : IsotropicSplitting V.gram V₀.gram Unit) {X : Type*} {f : adelicUnitaryGroup E s → X}
    (hf : ∀ c b g, f (D.adelicUnipotent hj c b * g) = f g)
    (hf' : ∀ c b g, f (D.swap.adelicUnipotent hj c b * g) = f g) (γ : unitaryGroupOf V₀.gram) :
    ∃ t : GL Unit E, ∀ (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) g,
      f (adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.cut E n S hS (V.finiteRationalEmbedding (D.levi (t, γ)))) * g) =
        f g := by
  -- The elements of `G(V)` by which left translation fixes `f`.
  let fix : Subgroup (adelicUnitaryGroup E s) :=
    (MulAction.stabilizer (DomMulAct (adelicUnitaryGroup E s)) f).unop
  -- `x ∈ fix` unfolds to `DomMulAct.mk x • f = f` (`Subgroup.mem_unop`), and
  -- `(DomMulAct.mk x • f) g = f (x * g)` (`DomMulAct.smul_apply`).
  have mem_fix {x : adelicUnitaryGroup E s} : x ∈ fix ↔ ∀ g, f (x * g) = f g :=
    (MulAction.mem_stabilizer_iff (a := f) (g := DomMulAct.mk x)).trans
      funext_iff
  -- Cutting rational points along `S`.
  let φ (S : Set (HeightOneSpectrum (𝓞 E))) (hS : conjPlace ⁻¹' S = S) :
      unitaryGroupOf V.gram →* adelicUnitaryGroup E s :=
    (adelicUnitaryGroup.ofFinite E s).comp
      ((finiteAdelicUnitaryGroup.cut E n S hS).comp V.finiteRationalEmbedding)
  -- The rational points whose cuts along every `S` fix `f`.
  let H : Subgroup (unitaryGroupOf V.gram) := ⨅ (S) (hS : conjPlace ⁻¹' S = S), fix.comap (φ S hS)
  -- Rational unipotent elements of `D` and `D.swap` lie in `H`.
  have hmem (D' : IsotropicSplitting V.gram V₀.gram Unit)
      (hD' : ∀ c b g, f (D'.adelicUnipotent hj c b * g) = f g) (c : Matrix n₀ Unit E)
      (b : Matrix Unit Unit E) : D'.unipotent hj c b ∈ H := by
    simp only [H, Subgroup.mem_iInf, Subgroup.mem_comap, mem_fix]
    intro S hS
    simp only [φ, MonoidHom.coe_comp, Function.comp_apply,
      ← FramedHermitianSpace.finitePart_rationalEmbedding, ← adelicUnipotent_eq_rationalEmbedding,
      ofFinite_cut_finitePart_adelicUnipotent]
    exact hD' _ _
  obtain ⟨t, ht⟩ := D.exists_levi_mem_of_unipotent_mem hj
    (TauCeti.NumberField.IsCMField.exists_star_ne_self (K := E)) (hmem D hf) (hmem D.swap hf') γ
  refine ⟨t, fun S hS ↦ ?_⟩
  simp only [H, Subgroup.mem_iInf, Subgroup.mem_comap, mem_fix] at ht
  exact ht S hS

end IsotropicSplitting

end TauCeti

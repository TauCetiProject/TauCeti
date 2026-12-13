/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.HomCoordinate
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
import TauCeti.Algebra.Category.GradedModuleCat.Connected
import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The basis `[A]` of `K₀^gr(proj A)` over a connected graded algebra

Let `k` be a field and `A` a `k`-algebra with a nonnegative grading `𝒜 : ℤ → Submodule k A`
which is **connected**: its degree-zero piece is the line `k · 1`. The algebra need not be
finite-dimensional; the polynomial ring `k[x]` with `x` in degree one is the motivating example.

Every finitely generated graded `A`-module whose underlying module is projective is graded free,
`P ≅ ⨁ⱼ A{dⱼ}` for finitely many degrees `dⱼ` (`TauCeti.GradedModuleCat.exists_nonempty_iso_free`).
Consequently the class `[A]` of the regular module is a basis of the Laurent Grothendieck group
`K₀^gr(proj A)` over `ℤ[q,q⁻¹]` (`TauCeti.connectedProjectiveBasis`): it spans because
`[⨁ⱼ A{dⱼ}] = (∑ⱼ q^{dⱼ}) [A]`, and it is free because the graded Hom-dimension functional of
the residue field `A / A₊`, `TauCeti.gradedHomShiftCoordinate`, takes the value `1` on it. This is
the projective basis in which the Betti Poincaré series of graded modules over `A` are read off,
for algebras that are not finite-dimensional and to which
`TauCeti.gradedIdempotentProjectiveBasis` does not apply.

## Main results

* `TauCeti.span_singleton_of_gradedIdempotentProjective_one_eq_top`: the singleton `{[A]}` spans
  `K₀^gr(proj A)` over `ℤ[q,q⁻¹]`.
* `TauCeti.connectedProjectiveBasis` and `TauCeti.connectedProjectiveBasis_apply`: the basis `[A]`
  of `K₀^gr(proj A)` over `ℤ[q,q⁻¹]`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded
  Nakayama arguments and graded free modules.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory LaurentPolynomial
open _root_.DirectSum

universe uk uA

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (hneg : ∀ p < 0, 𝒜 p = ⊥) (h₀ : 𝒜 0 ≤ k ∙ (1 : A))

include hneg h₀

omit hneg h₀ in
/-- The regular graded module is a finite graded projective. -/
private theorem gradedFiniteProjectiveModules_regular :
    gradedFiniteProjectiveModules 𝒜 (GradedModuleCat.regular (𝒜 := 𝒜)) :=
  gradedFiniteProjectiveModules_iff.2
    ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩

omit hneg h₀ in
/-- The regular module and the idempotent projective `A · 1` have the same class. -/
private theorem laurentK0_of_regular :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        ⟨GradedModuleCat.regular (𝒜 := 𝒜), gradedFiniteProjectiveModules_regular⟩ =
      LaurentK0.of.{uA} _ (gradedIdempotentProjective IsIdempotentElem.one
        (SetLike.one_mem_graded 𝒜)) :=
  LaurentK0.of_congr.{uA} _
    (ObjectProperty.isoMk _ GradedModuleCat.regularIsoGradedIdempotentProjectiveOne)

/-- **The class `[A]` spans `K₀^gr(proj A)`** over `ℤ[q,q⁻¹]`, for a connected graded algebra:
every finite graded projective is graded free, and `[⨁ⱼ A{dⱼ}] = (∑ⱼ q^{dⱼ}) [A]`. -/
theorem span_singleton_of_gradedIdempotentProjective_one_eq_top :
    Submodule.span (LaurentPolynomial ℤ)
        {LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜))} = ⊤ := by
  set G := Submodule.span (LaurentPolynomial ℤ)
    {LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
      (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜))}
  have hR := gradedFiniteProjectiveModules_regular (𝒜 := 𝒜)
  -- the class of every object lies in the span of `[A]`
  have hobj (M : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) M ∈ G := by
    obtain ⟨hfin, hproj⟩ := gradedFiniteProjectiveModules_iff.1 M.property
    obtain ⟨I, _, d, ⟨e⟩⟩ := M.obj.exists_nonempty_iso_free hneg h₀
    have hfree := gradedFiniteProjectiveModules_directSumObj.{uA, uk, uA}
      (fun j => (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj (d j))
      (fun j => gradedFiniteProjectiveModules_shiftObj hR (d j))
    rw [LaurentK0.of_congr.{uA} _ (ObjectProperty.isoMk _ e :
        M ≅ ⟨GradedModuleCat.free 𝒜 d, hfree⟩),
      laurentK0_projective_of_directSumObj.{uA, uk, uA} _
        fun j => gradedFiniteProjectiveModules_shiftObj hR (d j)]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [laurentK0_projective_of_shiftObj ⟨_, hR⟩ (d j), laurentK0_of_regular]
    exact G.smul_mem _ (Submodule.subset_span rfl)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨x, rfl⟩ :=
    (LaurentK0.ofExactK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)).surjective x
  induction x using ExactK0.induction_on with
  | zero => simp
  | of M => simpa using hobj M
  | add x y hx hy => simpa using G.add_mem hx hy
  | neg x hx => simpa using G.neg_mem hx

omit h₀ in
/-- The residue field `A / A₊` of a connected graded algebra is one-dimensional. -/
private theorem finrank_gradedPositiveMulQuotient_one [Nontrivial A]
    (hspan : 𝒜 0 ≤ Submodule.span k (Set.range fun _ : Unit => (1 : A))) :
    Module.finrank k (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)) = 1 :=
  finrank_gradedIdempotentHead (I := Unit) (e := fun _ => (1 : A)) hneg
    (CompleteOrthogonalIdempotents.unique_iff.2 rfl).toOrthogonalIdempotents
    (fun _ => SetLike.one_mem_graded 𝒜) hspan () one_ne_zero

omit h₀ in
/-- The graded Hom-dimension functional of the residue field `A / A₊` takes the value `1` on the
class `[A]`. -/
private theorem gradedHomShiftCoordinate_of_gradedIdempotentProjective_one [Nontrivial A]
    (hspan : 𝒜 0 ≤ Submodule.span k (Set.range fun _ : Unit => (1 : A)))
    [Module.Finite k (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜))] :
    gradedHomShiftCoordinate (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜))
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜))) = 1 := by
  rw [gradedHomShiftCoordinate_gradedIdempotentProjective]
  convert map_one (invert (R := ℤ))
  ext p
  rw [GradedModuleCat.coeff_smulGradedDimension, one_smul, coeff_one]
  split_ifs with hp
  · subst hp
    rw [gradedPositiveMulQuotient_piece_zero_eq_top hneg IsIdempotentElem.one, finrank_top,
      finrank_gradedPositiveMulQuotient_one hneg hspan, Nat.cast_one]
  · rw [gradedPositiveMulQuotient_piece_eq_bot hneg IsIdempotentElem.one _ hp, finrank_bot,
      Nat.cast_zero]

/-- The class `[A]` is linearly independent over `ℤ[q,q⁻¹]`: the graded Hom-dimension functional
of the residue field `A / A₊` takes the value `1` on it. -/
private theorem linearIndependent_gradedIdempotentProjective_one [Nontrivial A] :
    LinearIndependent (LaurentPolynomial ℤ) fun _ : Unit =>
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜)) := by
  have hspan : 𝒜 0 ≤ Submodule.span k (Set.range fun _ : Unit => (1 : A)) := by
    rwa [Set.range_const]
  have := Module.finite_of_finrank_eq_succ (finrank_gradedPositiveMulQuotient_one hneg hspan)
  refine LinearIndependent.of_comp
    (gradedHomShiftCoordinate (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜))) ?_
  convert (Module.Basis.singleton Unit (LaurentPolynomial ℤ)).linearIndependent using 1
  funext i
  rw [Function.comp_apply, Module.Basis.singleton_apply]
  exact gradedHomShiftCoordinate_of_gradedIdempotentProjective_one hneg hspan

/-- **The basis `[A]` of `K₀^gr(proj A)`** over `ℤ[q,q⁻¹]`, for a nontrivial nonnegatively graded
algebra over a field whose degree-zero piece is `k · 1`. The algebra need not be
finite-dimensional. Its unique vector is the class of the regular module, as the graded ideal
`A · 1` (`TauCeti.connectedProjectiveBasis_apply`). -/
def connectedProjectiveBasis [Nontrivial A] :
    Module.Basis Unit (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)) :=
  Module.Basis.mk (linearIndependent_gradedIdempotentProjective_one hneg h₀)
    (by rw [Set.range_const, span_singleton_of_gradedIdempotentProjective_one_eq_top hneg h₀])

/-- The vector of `TauCeti.connectedProjectiveBasis` is the class `[A]` of the regular module, as
the graded ideal generated by `1`. -/
@[simp]
theorem connectedProjectiveBasis_apply [Nontrivial A] (i : Unit) :
    connectedProjectiveBasis hneg h₀ i =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜)) :=
  Module.Basis.mk_apply _ _ i

end TauCeti

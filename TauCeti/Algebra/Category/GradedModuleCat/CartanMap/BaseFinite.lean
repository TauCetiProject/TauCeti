/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.FiniteLength
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension

/-!
# Simple classes and graded dimensions in `G₀^gr(fdmod A)`

Let `A` be an algebra over a field `k` with homogeneous pieces `𝒜 : ℤ → Submodule k A`. The
finite-dimensional graded `A`-modules form the full subcategory `TauCeti.gradedBaseFiniteModules`,
whose Laurent Grothendieck group `G₀^gr(fdmod A)` is a module over `ℤ[q,q⁻¹]` with
`[M{d}] = qᵈ [M]`. Unlike `TauCeti.Algebra.Category.GradedModuleCat.CartanMap.SimpleBasis`, which
treats finitely generated modules over a finite-dimensional algebra, `A` may be
infinite-dimensional here, as for a polynomial ring, a nilHecke algebra or a quiver Hecke algebra.

A finite-dimensional graded module has a filtration by graded submodules with simple
subquotients. So if every finite-dimensional graded simple is a shift of a member of a family
`S`, the classes `[Sᵢ]` span `G₀^gr(fdmod A)` over `ℤ[q,q⁻¹]`. For an idempotent `e` of degree
zero, the graded dimension of `e • M` is additive on short exact sequences and is multiplied by
`qᵈ` under the shift by `d`, so it is a `ℤ[q,q⁻¹]`-linear coordinate on `G₀^gr(fdmod A)`; for
`e = 1` it is the graded dimension. Classes with diagonal idempotent coordinates, nonzero on the
diagonal, are linearly independent.

## Main definitions

* `TauCeti.gradedBaseFiniteIdempotentCoordinate`: the coordinate `[M] ↦ gdim(e • M)` on
  `G₀^gr(fdmod A)`.

## Main results

* `TauCeti.span_range_laurentK0_baseFinite_eq_top`: the classes of a family of graded simples
  that is exhaustive up to shift span `G₀^gr(fdmod A)`.
* `TauCeti.gradedBaseFiniteIdempotentCoordinate_of`: the idempotent coordinate of `[M]` is the
  graded dimension of `e • M`.
* `TauCeti.linearIndependent_laurentK0_baseFinite_of_smulGradedDimension`: classes with
  diagonal idempotent coordinates, nonzero on the diagonal, are linearly independent.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3, for graded modules and their degree shifts.

The corresponding results for finitely generated modules over a finite-dimensional algebra,
`TauCeti.span_range_laurentK0_of_eq_top`, `TauCeti.gradedIdempotentCoordinate` and
`TauCeti.linearIndependent_laurentK0_of_smulGradedDimension`, are obtained from these through
`TauCeti.gradedFiniteModulesLaurentK0EquivBaseFinite`.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe uk uA uI

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} {I : Type uI}

/-! ### Spanning -/

section Span

variable (S : I → (gradedBaseFiniteModules 𝒜).FullSubcategory)

/-- A finite-dimensional graded module which is neither zero nor simple has a nonzero proper graded
submodule `Y` with quotient `C`, so `[M] = [Y] + [C]` with both `Y` and `C` of smaller
dimension. -/
private theorem exists_laurentK0_baseFinite_eq_add
    (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) (hM : ¬IsZero M.obj)
    (hs : ¬Simple M.obj) :
    ∃ Y C : (gradedBaseFiniteModules 𝒜).FullSubcategory,
      Module.finrank k Y.obj < Module.finrank k M.obj ∧
        Module.finrank k C.obj < Module.finrank k M.obj ∧
          LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M =
            LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) Y +
              LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) C := by
  obtain ⟨Y, f, hf, hYfinite, hCfinite, -, -, hYdim, hCdim⟩ :=
    M.obj.exists_mono_cokernel_finrank_lt hM hs
  let T : ShortComplex (gradedBaseFiniteModules 𝒜).FullSubcategory :=
    ShortComplex.mk (X₁ := ⟨Y, gradedBaseFiniteModules_iff.2 hYfinite⟩)
      (X₃ := ⟨GradedModuleCat.cokernelObj f, gradedBaseFiniteModules_iff.2 hCfinite⟩)
      (ObjectProperty.homMk f) (ObjectProperty.homMk (GradedModuleCat.cokernelπ f))
      ((gradedBaseFiniteModules 𝒜).ι.map_injective (by simp))
  have hT : (gradedBaseFiniteModulesExactStructure 𝒜).Conflation T :=
    (gradedBaseFiniteModulesExactStructure_conflation_iff T).2
      (GradedModuleCat.shortExact_cokernelπ f)
  exact ⟨T.X₁, T.X₃, hYdim, hCdim, LaurentK0.of_conflation.{uA} _ hT⟩

/-- **The classes of an exhaustive family of graded simples span `G₀^gr(fdmod A)`** over
`ℤ[q,q⁻¹]`: if every finite-dimensional simple graded module is isomorphic to a shift `Sᵢ{d}` of
a member of the family, the classes `[Sᵢ]` span the graded Grothendieck group of
finite-dimensional graded modules. -/
theorem span_range_laurentK0_baseFinite_eq_top
    (hS : ∀ M : (gradedBaseFiniteModules 𝒜).FullSubcategory, Simple M.obj →
      ∃ i d, Nonempty (M.obj ≅ (S i).obj.shiftObj d)) :
    Submodule.span (LaurentPolynomial ℤ)
        (Set.range fun i => LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i)) =
      ⊤ := by
  set G := Submodule.span (LaurentPolynomial ℤ)
    (Set.range fun i => LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i))
  -- The class of every finite-dimensional graded module lies in `G`, by strong induction on its
  -- dimension.
  have hmem (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) :
      LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M ∈ G := by
    induction hn : Module.finrank k M.obj using Nat.strong_induction_on generalizing M with
    | _ n ih =>
    -- A zero module has zero class.
    by_cases hM : IsZero M.obj
    · have hM' : IsZero M :=
        IsZero.of_full_of_faithful_of_isZero (gradedBaseFiniteModules 𝒜).ι M hM
      rw [← LaurentK0.ofExactK0_exactK0_of.{uA}, ExactK0.of_eq_zero_of_isZero.{uA} hM', map_zero]
      exact G.zero_mem
    -- A simple module is a shift `Sᵢ{d}`, with class `qᵈ [Sᵢ]`.
    by_cases hs : Simple M.obj
    · obtain ⟨i, d, ⟨e⟩⟩ := hS M hs
      rw [LaurentK0.of_congr.{uA} _ (ObjectProperty.isoMk _ e :
          M ≅ ⟨(S i).obj.shiftObj d, gradedBaseFiniteModules_shiftObj (S i).property d⟩),
        laurentK0_baseFinite_of_shiftObj]
      exact G.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    -- Otherwise the class splits into two classes of smaller dimension.
    obtain ⟨Y, C, hY, hC, h⟩ := exists_laurentK0_baseFinite_eq_add M hM hs
    rw [h]
    exact G.add_mem (ih _ (hn ▸ hY) Y rfl) (ih _ (hn ▸ hC) C rfl)
  refine top_unique fun x _ => ?_
  clear ‹x ∈ ⊤›
  obtain ⟨x, rfl⟩ :=
    (LaurentK0.ofExactK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜)).surjective x
  induction x using ExactK0.induction_on with
  | zero => simp
  | of M => simpa using hmem M
  | add x y hx hy => simpa using Submodule.add_mem _ hx hy
  | neg x hx => simpa using Submodule.neg_mem _ hx

end Span

/-! ### Idempotent coordinates -/

section Coordinate

variable {e : A}

/-- The graded dimension of `e • M` as a shift-compatible invariant of finite-dimensional graded
modules. -/
private def baseFiniteSmulGradedDimensionInvariant (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) :
    GradedExactStructure.ShiftInvariant (gradedBaseFiniteModulesExactStructure 𝒜)
      (laurentTAut ℤ (LaurentPolynomial ℤ)) where
  obj M := M.obj.smulGradedDimension e
  map_conflation S hS := by
    rw [gradedBaseFiniteModulesExactStructure_conflation_iff] at hS
    have : Module.Finite k (S.map (gradedBaseFiniteModules 𝒜).ι).X₁ :=
      inferInstanceAs (Module.Finite k S.X₁.obj)
    have : Module.Finite k (S.map (gradedBaseFiniteModules 𝒜).ι).X₂ :=
      inferInstanceAs (Module.Finite k S.X₂.obj)
    have : Module.Finite k (S.map (gradedBaseFiniteModules 𝒜).ι).X₃ :=
      inferInstanceAs (Module.Finite k S.X₃.obj)
    exact GradedModuleCat.smulGradedDimension_shortExact he he₀ hS
  map_shift M := by
    -- The restricted shift agrees with the ambient shift `M ↦ M{1}` up to isomorphism.
    have : Module.Finite k
        (((gradedBaseFiniteModules 𝒜).ι ⋙ (GradedModuleCat.shift 𝒜).functor).obj M) :=
      inferInstanceAs (Module.Finite k M.obj)
    have : Module.Finite k
        (((gradedBaseFiniteModulesExactStructure 𝒜).shift.functor ⋙
          (gradedBaseFiniteModules 𝒜).ι).obj M) :=
      inferInstanceAs
        (Module.Finite k ((gradedBaseFiniteModulesExactStructure 𝒜).shift.functor.obj M).obj)
    refine (GradedModuleCat.smulGradedDimension_congr e
      ((gradedBaseFiniteModulesExactStructureShiftFunctorCompιIso (𝒜 := 𝒜)).app M)).trans ?_
    rw [laurentTAut_apply, smul_eq_mul]
    exact M.obj.smulGradedDimension_shiftObj e 1

/-- **The idempotent coordinate on `G₀^gr(fdmod A)`**: the `ℤ[q,q⁻¹]`-linear map sending the
class of a finite-dimensional graded module `M` to the graded dimension `∑ₚ dim_k(e • Mₚ) qᵖ` of
`e • M`, for an idempotent `e` of degree zero. For `e = 1` it is the graded dimension. -/
def gradedBaseFiniteIdempotentCoordinate (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) :
    LaurentK0.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) →ₗ[LaurentPolynomial ℤ]
      LaurentPolynomial ℤ :=
  LaurentK0.lift _ (baseFiniteSmulGradedDimensionInvariant he he₀)

/-- The idempotent coordinate of the class `[M]` is the graded dimension of `e • M`. -/
@[simp]
theorem gradedBaseFiniteIdempotentCoordinate_of (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0)
    (M : (gradedBaseFiniteModules 𝒜).FullSubcategory) :
    gradedBaseFiniteIdempotentCoordinate he he₀
        (LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) M) =
      M.obj.smulGradedDimension e :=
  LaurentK0.lift_of.{uA} _ M

/-- **Classes with diagonal idempotent coordinates are linearly independent** in
`G₀^gr(fdmod A)`: if the graded dimension of `eᵢ • Sⱼ` is nonzero for `i = j` and `0` otherwise,
for degree-zero idempotents `eᵢ`, the classes `[Sⱼ]` are linearly independent over
`ℤ[q,q⁻¹]`. -/
theorem linearIndependent_laurentK0_baseFinite_of_smulGradedDimension {e : I → A}
    (he : ∀ i, IsIdempotentElem (e i)) (he₀ : ∀ i, e i ∈ 𝒜 0)
    (S : I → (gradedBaseFiniteModules 𝒜).FullSubcategory)
    (hne : Pairwise fun i j => (S j).obj.smulGradedDimension (e i) = 0)
    (hself : ∀ i, (S i).obj.smulGradedDimension (e i) ≠ 0) :
    LinearIndependent (LaurentPolynomial ℤ) fun i =>
      LaurentK0.of.{uA} (gradedBaseFiniteModulesExactStructure 𝒜) (S i) := by
  refine linearIndependent_iff'.2 fun s g hrel i hi => ?_
  have h := congr(gradedBaseFiniteIdempotentCoordinate (he i) (he₀ i) $hrel)
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hji => by simp [hne hji.symm])
    (fun hi' => absurd hi hi')] at h
  simpa [hself i] using h

end Coordinate

end TauCeti
